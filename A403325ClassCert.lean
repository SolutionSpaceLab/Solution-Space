import A403325

/-!
Finite certificates for the first-deviation classes in A403325Classes.
The subdivision into batches permits parallel elaboration of native_decide.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

namespace Classes

def change (n i j : ℕ) := alternating n (Equiv.swap i (i+2) j)
def changed (n i : ℕ) := code 1 (qn n) (change n i)
def xc (n i : ℕ) := initial (changed n i) n n
def yc (n : ℕ) := initial (alt n 1) n n

def classBox (n j : ℕ) : Bool :=
  let r := if j=0 then 3/2 * qn n else qn n
  let t := if j=0 then xc n 0 else yc n
  cover (finiteTest n r t) 55 1
    (readSeq ((List.range (n+1)).map (botSeq n j)))
    (readSeq ((List.range (n+1)).map (topSeq n j)))

def boundary (n : ℕ) :=
  if n ≤ 11 then 7 else if n ≤ 12 then 5 else if n ≤ 14 then 4
  else if n ≤ 17 then 3 else if n ≤ 28 then 2 else 1

def rowCheck (n i : ℕ) (y : ℚ) : Bool :=
  let v := readSeq (table 1 (fun g => dot (changed n i) g) n)
  let q := qn n
  decide (0 < v 1 ∧ 0 < v 2 - 1 + 6*q*v 1 ∧
    (∀ k < n-2, max 0 (1-v 2) < v (k+3) - v (k+1)) ∧
    (i+3 < n → v n < xc n (i+1)) ∧
    (if i+1 < boundary n then v n < y else y < v n))

def classCheck (n : ℕ) : Bool :=
  let y := yc n
  decide (fibTab (dn n 3) n < y ∧ initial (alt n 2) n n < y) &&
  (List.range 3).all (classBox n) &&
  (List.range (n-2)).all (fun i => rowCheck n i y)

private theorem batch33 : ∀ n < 33, 11 ≤ n → classCheck n = true := by native_decide

private theorem batch44 : ∀ n < 44, 33 ≤ n → classCheck n = true := by native_decide

private theorem batch53 : ∀ n < 53, 44 ≤ n → classCheck n = true := by native_decide

private theorem batch60 : ∀ n < 60, 53 ≤ n → classCheck n = true := by native_decide

private theorem batch66 : ∀ n < 66, 60 ≤ n → classCheck n = true := by native_decide

private theorem batch71 : ∀ n < 71, 66 ≤ n → classCheck n = true := by native_decide

private theorem batch76 : ∀ n < 76, 71 ≤ n → classCheck n = true := by native_decide

private theorem batch80 : ∀ n < 80, 76 ≤ n → classCheck n = true := by native_decide

theorem class_pass : ∀ n < 80, 11 ≤ n → classCheck n = true := by
  intro n hn h
  by_cases t : n < 33
  · exact batch33 n t (by omega)
  by_cases t : n < 44
  · exact batch44 n t (by omega)
  by_cases t : n < 53
  · exact batch53 n t (by omega)
  by_cases t : n < 60
  · exact batch60 n t (by omega)
  by_cases t : n < 66
  · exact batch66 n t (by omega)
  by_cases t : n < 71
  · exact batch71 n t (by omega)
  by_cases t : n < 76
  · exact batch76 n t (by omega)
  exact batch80 n hn (by omega)

end Classes

end A403325
end
