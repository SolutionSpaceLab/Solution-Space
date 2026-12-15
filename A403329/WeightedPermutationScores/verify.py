# SPDX-License-Identifier: MIT
"""Rebuild the weighted permutation proofs with Lean 4.19.0, one module at a time."""
import argparse
import ctypes
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = "A403329TheoremA"
CHECKS = re.compile(r"^#print axioms (\S+)", re.M)
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def source_order():
    """Postorder of the local import graph, starting with the public statements."""
    names = []
    visited = set()

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        code = (SOURCES / (module + ".lean")).read_text("utf-8-sig")
        for dep in re.findall(r"^import (A403329\w*)", code, re.M):
            visit(dep)
        names.append(module)

    visit(ENTRY)
    return names


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def environment(build):
    # Only external mathlib objects are shared. All local modules come from build.
    roots = [MATHLIB, *sorted((MATHLIB / ".lake/packages").iterdir())]
    paths = [build]
    if AUX_LIB is not None:
        paths.append(AUX_LIB)
    paths.extend(r / ".lake/build/lib/lean" for r in roots)
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                LEAN_SRC_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
                RAYON_NUM_THREADS="1", TEMP=str(build), TMP=str(build))


def free_mib():
    # 64-byte Windows MEMORYSTATUSEX. The third 64-bit word is ullAvailPhys.
    buf = (ctypes.c_ulonglong * 8)()
    buf[0] = ctypes.sizeof(buf)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(buf)):
        raise ctypes.WinError()
    return buf[2] // 2**20


def busy():
    listing = subprocess.check_output(["tasklist", "/FO", "CSV", "/NH"])
    names = {line.split(b'",', 1)[0].strip(b'"').lower() for line in listing.splitlines()}
    return names.intersection({b"lean.exe", b"lake.exe", b"blender.exe"})


def run_one(build, args, log):
    if os.name != "nt":
        with log.open("wb") as stream:
            result = subprocess.run(args, cwd=build, env=environment(build),
                                    stdout=stream, stderr=subprocess.STDOUT)
        report = log.read_text("utf-8")
        if result.returncode:
            print(report)
            raise SystemExit(result.returncode)
        return report

    stable = 0
    for _ in range(50):
        stable = stable + 1 if free_mib() >= 3000 else 0
        if stable >= 4:
            if not busy():
                break
            stable = 0
        time.sleep(1)
    else:
        raise SystemExit("Paused for system load. Resume when memory and CPU are available.")
    print(" ".join(map(str, args)), flush=True)
    minimum = free_mib()
    with log.open("wb") as stream, subprocess.Popen(
        args, cwd=build, env=environment(build), stdout=stream, stderr=subprocess.STDOUT,
        creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS,
    ) as child:
        try:
            # Windows hard maximum for the resident working set, in bytes.
            ok = ctypes.windll.kernel32.SetProcessWorkingSetSizeEx(
                ctypes.c_void_p(int(child._handle)), 2**20, 1120 * 2**20, 4)
            if not ok and child.poll() is None:
                raise ctypes.WinError()
            while child.poll() is None:
                minimum = min(minimum, free_mib())
                if minimum < 1024:
                    raise SystemExit("Paused because available memory dropped below 1 GiB.")
                try:
                    child.wait(timeout=0.3)
                except subprocess.TimeoutExpired:
                    continue
        finally:
            if child.poll() is None:
                child.terminate()
                child.wait()
            print(f"Minimum sampled system memory available: {minimum} MiB", flush=True)
    report = log.read_text(encoding="utf-8")
    if child.returncode:
        print(report)
        raise SystemExit(child.returncode)
    log.with_suffix(".mib").write_text(str(minimum), encoding="ascii")
    return report


def audit(source, report):
    code = source.read_text("utf-8-sig")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|sorryAx)\b", code):
        raise ValueError(f"Unexpected proof command in {source.name}")
    if re.search(r"warning:|error:|sorryAx", report):
        raise ValueError(f"Review compiler output for {source.name}")
    declared = CHECKS.findall(code)
    recorded = dict(REPORT.findall(report))
    for name in declared:
        full = "A403329Cofinite." + name
        if f"'{full}' does not depend on any axioms" in report:
            continue
        if full not in recorded:
            raise ValueError(f"Missing axiom report for {full}")
        extras = set(recorded[full].split(", ")) - STANDARD
        if extras:
            raise ValueError(f"Unexpected axioms for {full}: {extras}")
    return len(declared)


def proof_record(source, obj, log):
    return " ".join(checksum(path) for path in (source, obj, log))


def verify(build):
    modules = source_order()
    print(f"Build directory: {build}", flush=True)
    lines = [f"{ENTRY}, Lean 4.19.0 / mathlib v4.19.0, lean -j1 -s8192",
             "Each entry records SHA-256 of source, object, log, in that order."]
    count = 0
    compiling = False
    for index, module in enumerate(modules, start=1):
        source = SOURCES / (module + ".lean")
        local = build / source.name
        obj = local.with_suffix(".olean")
        log = local.with_suffix(".log")
        stamp = local.with_suffix(".ok")
        if stamp.exists():
            if compiling or proof_record(local, obj, log) != stamp.read_text("ascii"):
                raise ValueError(f"Checkpoint changed: {module}")
            report = log.read_text("utf-8")
        else:
            compiling = True
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            shutil.copyfile(source, local)
            report = run_one(build, [LEAN, "-j1", "-s8192", "-o", obj.name, source.name], log)
        if source.read_bytes() != local.read_bytes() or not obj.stat().st_size:
            raise ValueError(f"Inconsistent output for {module}")
        count += audit(source, report)
        record = proof_record(source, obj, log)
        if not stamp.exists():
            stamp.write_text(record, encoding="ascii")
        lines.extend(["", module, record, report.rstrip()])
    summary = f"PASS {len(modules)} modules, {count} axiom reports"
    lines.extend(["", summary])
    (build / "verification.log").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(summary, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Serial Lean verifier for A403329 Theorem A")
    parser.add_argument("--lean", type=Path, required=True, help="Path to Lean 4.19.0 executable")
    parser.add_argument("--mathlib", type=Path, required=True, help="Mathlib v4.19.0 checkout with build cache")
    parser.add_argument("--aux-lib", type=Path, help="Optional additional mathlib object directory")
    parser.add_argument("--resume", type=Path, help="An interrupted build directory printed on startup")
    args = parser.parse_args()
    LEAN = args.lean.resolve(strict=True)
    MATHLIB = args.mathlib.resolve(strict=True)
    AUX_LIB = args.aux_lib.resolve(strict=True) if args.aux_lib else None
    version = subprocess.check_output([LEAN, "--version"], text=True)
    if not re.search(r"version 4\.19\.0\b", version):
        raise SystemExit(f"Expected Lean 4.19.0, got {version.strip()}")
    if args.resume is None:
        folder = Path(tempfile.mkdtemp(prefix="a403329-lean-"))
        (folder / "build.id").write_text(ENTRY, encoding="ascii")
    else:
        folder = args.resume.resolve(strict=True)
        if (folder / "build.id").read_text("ascii") != ENTRY:
            raise ValueError("Choose a directory created by this verifier")
    verify(folder)
