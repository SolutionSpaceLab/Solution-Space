import A403329CofiniteTable
import A403329CofiniteBits
namespace A403329Cofinite.C
set_option Elab.async false
set_option maxHeartbeats 1500000
theorem seed0 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,-1,3,4] [(-252,-243),(-241,-234)] :=
  seed (alph := [0,1,4,8,9,10,11,12]) rfl rfl s7955 (by decide +kernel) hw

theorem seed1 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,0,1,4] [(-251,-245)] :=
  seed (alph := [0,1,5,6,9,10,11,12]) rfl rfl s7779 (by decide +kernel) hw

theorem seed2 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,1,2,3] [(-241,-235),(-233,-227)] :=
  seed (alph := [0,1,6,7,8,10,11,12]) rfl rfl s7619 (by decide +kernel) hw

theorem seed3 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,1,2,4] [(-240,-225)] :=
  seed (alph := [0,1,6,7,9,10,11,12]) rfl rfl s7875 (by decide +kernel) hw

theorem seed4 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,1,3,4] [(-239,-218)] :=
  seed (alph := [0,1,6,8,9,10,11,12]) rfl rfl s8003 (by decide +kernel) hw

theorem seed5 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-4,2,3,4] [(-232,-209)] :=
  seed (alph := [0,1,7,8,9,10,11,12]) rfl rfl s8067 (by decide +kernel) hw

theorem seed6 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,-2,3,4] [(-244,-241),(-239,-232)] :=
  seed (alph := [0,2,3,8,9,10,11,12]) rfl rfl s7949 (by decide +kernel) hw

theorem seed7 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,-1,1,4] [(-237,-233)] :=
  seed (alph := [0,2,4,6,9,10,11,12]) rfl rfl s7765 (by decide +kernel) hw

theorem seed8 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,-1,2,4] [(-235,-232),(-230,-222)] :=
  seed (alph := [0,2,4,7,9,10,11,12]) rfl rfl s7829 (by decide +kernel) hw

theorem seed9 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,-1,3,4] [(-237,-227),(-224,-213)] :=
  seed (alph := [0,2,4,8,9,10,11,12]) rfl rfl s7957 (by decide +kernel) hw

theorem seed10 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,0,1,4] [(-235,-222)] :=
  seed (alph := [0,2,5,6,9,10,11,12]) rfl rfl s7781 (by decide +kernel) hw

theorem seed11 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,0,2,3] [(-232,-219)] :=
  seed (alph := [0,2,5,7,8,10,11,12]) rfl rfl s7589 (by decide +kernel) hw

theorem seed12 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,0,2,4] [(-232,-229),(-227,-225),(-222,-212)] :=
  seed (alph := [0,2,5,7,9,10,11,12]) rfl rfl s7845 (by decide +kernel) hw

theorem seed13 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,0,3,4] [(-231,-224),(-218,-217),(-216,-201),(-172,-164)] :=
  seed (alph := [0,2,5,8,9,10,11,12]) rfl rfl s7973 (by decide +kernel) hw

theorem seed14 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,1,2,3] [(-228,-227),(-225,-219),(-217,-215),(-213,-205),(-203,-183)] :=
  seed (alph := [0,2,6,7,8,10,11,12]) rfl rfl s7621 (by decide +kernel) hw

theorem seed15 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,1,2,4] [(-224,-213),(-212,-209),(-207,-192),(-156,-153)] :=
  seed (alph := [0,2,6,7,9,10,11,12]) rfl rfl s7877 (by decide +kernel) hw

theorem seed16 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,1,3,4] [(-223,-215),(-213,-188),(-169,-168),(-156,-151)] :=
  seed (alph := [0,2,6,8,9,10,11,12]) rfl rfl s8005 (by decide +kernel) hw

theorem seed17 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-3,2,3,4] [(-218,-188),(-178,-129)] :=
  seed (alph := [0,2,7,8,9,10,11,12]) rfl rfl s8069 (by decide +kernel) hw

theorem seed18 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,-1,1,4] [(-222,-208),(-207,-204)] :=
  seed (alph := [0,3,4,6,9,10,11,12]) rfl rfl s7769 (by decide +kernel) hw

theorem seed19 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,-1,2,3] [(-225,-224)] :=
  seed (alph := [0,3,4,7,8,10,11,12]) rfl rfl s7577 (by decide +kernel) hw

theorem seed20 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,-1,2,4] [(-225,-217),(-216,-197),(-183,-182)] :=
  seed (alph := [0,3,4,7,9,10,11,12]) rfl rfl s7833 (by decide +kernel) hw

theorem seed21 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,-1,3,4] [(-223,-216),(-215,-209),(-204,-194),(-193,-182),(-169,-161)] :=
  seed (alph := [0,3,4,8,9,10,11,12]) rfl rfl s7961 (by decide +kernel) hw

theorem seed22 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,1,2] [(-225,-223),(-222,-209)] :=
  seed (alph := [0,3,5,6,7,10,11,12]) rfl rfl s7401 (by decide +kernel) hw

theorem seed23 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,1,3] [(-214,-212),(-210,-200)] :=
  seed (alph := [0,3,5,6,8,10,11,12]) rfl rfl s7529 (by decide +kernel) hw

theorem seed24 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,1,4] [(-221,-220),(-219,-208),(-206,-194)] :=
  seed (alph := [0,3,5,6,9,10,11,12]) rfl rfl s7785 (by decide +kernel) hw

theorem seed25 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,2,3] [(-217,-199),(-179,-166)] :=
  seed (alph := [0,3,5,7,8,10,11,12]) rfl rfl s7593 (by decide +kernel) hw

theorem seed26 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,2,4] [(-217,-209),(-206,-201),(-200,-195),(-181,-172)] :=
  seed (alph := [0,3,5,7,9,10,11,12]) rfl rfl s7849 (by decide +kernel) hw

theorem seed27 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,0,3,4] [(-215,-203),(-202,-141)] :=
  seed (alph := [0,3,5,8,9,10,11,12]) rfl rfl s7977 (by decide +kernel) hw

theorem seed28 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,1,2,3] [(-213,-211),(-209,-203),(-201,-199),(-197,-177),(-175,-162),(-161,-156)] :=
  seed (alph := [0,3,6,7,8,10,11,12]) rfl rfl s7625 (by decide +kernel) hw

theorem seed29 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,1,2,4] [(-211,-209),(-208,-197),(-196,-193),(-191,-165),(-157,-156),(-146,-145),(-143,-142)] :=
  seed (alph := [0,3,6,7,9,10,11,12]) rfl rfl s7881 (by decide +kernel) hw

theorem seed30 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,1,3,4] [(-209,-208),(-207,-199),(-197,-174),(-168,-124)] :=
  seed (alph := [0,3,6,8,9,10,11,12]) rfl rfl s8009 (by decide +kernel) hw

theorem seed31 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-2,2,3,4] [(-203,-111)] :=
  seed (alph := [0,3,7,8,9,10,11,12]) rfl rfl s8073 (by decide +kernel) hw

theorem seed32 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,1,2] [(-210,-184)] :=
  seed (alph := [0,4,5,6,7,10,11,12]) rfl rfl s7409 (by decide +kernel) hw

theorem seed33 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,1,3] [(-202,-196),(-194,-182)] :=
  seed (alph := [0,4,5,6,8,10,11,12]) rfl rfl s7537 (by decide +kernel) hw

theorem seed34 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,1,4] [(-207,-169),(-164,-161)] :=
  seed (alph := [0,4,5,6,9,10,11,12]) rfl rfl s7793 (by decide +kernel) hw

theorem seed35 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,2,3] [(-201,-185),(-184,-151)] :=
  seed (alph := [0,4,5,7,8,10,11,12]) rfl rfl s7601 (by decide +kernel) hw

theorem seed36 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,2,4] [(-203,-185),(-184,-160),(-158,-155),(-137,-135)] :=
  seed (alph := [0,4,5,7,9,10,11,12]) rfl rfl s7857 (by decide +kernel) hw

theorem seed37 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,0,3,4] [(-201,-127)] :=
  seed (alph := [0,4,5,8,9,10,11,12]) rfl rfl s7985 (by decide +kernel) hw

theorem seed38 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,1,2,3] [(-199,-195),(-193,-187),(-185,-147)] :=
  seed (alph := [0,4,6,7,8,10,11,12]) rfl rfl s7633 (by decide +kernel) hw

theorem seed39 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,1,2,4] [(-196,-193),(-192,-146),(-145,-128)] :=
  seed (alph := [0,4,6,7,9,10,11,12]) rfl rfl s7889 (by decide +kernel) hw

theorem seed40 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,1,3,4] [(-193,-192),(-191,-130),(-129,-117)] :=
  seed (alph := [0,4,6,8,9,10,11,12]) rfl rfl s8017 (by decide +kernel) hw

theorem seed41 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,-1,2,3,4] [(-189,-130),(-129,-93)] :=
  seed (alph := [0,4,7,8,9,10,11,12]) rfl rfl s8081 (by decide +kernel) hw

theorem seed42 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,0,1,2,3] [(-184,-179),(-177,-171),(-169,-135)] :=
  seed (alph := [0,5,6,7,8,10,11,12]) rfl rfl s7649 (by decide +kernel) hw

theorem seed43 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,0,1,2,4] [(-182,-100)] :=
  seed (alph := [0,5,6,7,9,10,11,12]) rfl rfl s7905 (by decide +kernel) hw

theorem seed44 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,0,1,3,4] [(-180,-179),(-177,-97)] :=
  seed (alph := [0,5,6,8,9,10,11,12]) rfl rfl s8033 (by decide +kernel) hw

theorem seed45 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,0,2,3,4] [(-174,-87)] :=
  seed (alph := [0,5,7,8,9,10,11,12]) rfl rfl s8097 (by decide +kernel) hw

theorem seed46 {w : Weights} (hw : Initial w) :
    Covers w 8 [-5,1,2,3,4] [(-160,-73)] :=
  seed (alph := [0,6,7,8,9,10,11,12]) rfl rfl s8129 (by decide +kernel) hw

theorem seed47 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,-2,3,4] [(-212,-182)] :=
  seed (alph := [1,2,3,8,9,10,11,12]) rfl rfl s7950 (by decide +kernel) hw

theorem seed48 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,-1,1,4] [(-205,-190)] :=
  seed (alph := [1,2,4,6,9,10,11,12]) rfl rfl s7766 (by decide +kernel) hw

theorem seed49 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,-1,2,4] [(-203,-200),(-198,-178)] :=
  seed (alph := [1,2,4,7,9,10,11,12]) rfl rfl s7830 (by decide +kernel) hw

theorem seed50 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,-1,3,4] [(-205,-195),(-192,-178),(-177,-170)] :=
  seed (alph := [1,2,4,8,9,10,11,12]) rfl rfl s7958 (by decide +kernel) hw

theorem seed51 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,0,1,2] [(-204,-193),(-192,-191)] :=
  seed (alph := [1,2,5,6,7,10,11,12]) rfl rfl s7398 (by decide +kernel) hw

theorem seed52 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,0,1,4] [(-203,-178)] :=
  seed (alph := [1,2,5,6,9,10,11,12]) rfl rfl s7782 (by decide +kernel) hw

theorem seed53 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,0,2,3] [(-200,-182)] :=
  seed (alph := [1,2,5,7,8,10,11,12]) rfl rfl s7590 (by decide +kernel) hw

theorem seed54 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,0,2,4] [(-200,-193),(-190,-180)] :=
  seed (alph := [1,2,5,7,9,10,11,12]) rfl rfl s7846 (by decide +kernel) hw

theorem seed55 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,0,3,4] [(-199,-187),(-186,-159),(-141,-132)] :=
  seed (alph := [1,2,5,8,9,10,11,12]) rfl rfl s7974 (by decide +kernel) hw

theorem seed56 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,1,2,3] [(-196,-195),(-193,-187),(-185,-153),(-151,-150)] :=
  seed (alph := [1,2,6,7,8,10,11,12]) rfl rfl s7622 (by decide +kernel) hw

theorem seed57 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,1,2,4] [(-192,-160),(-124,-121)] :=
  seed (alph := [1,2,6,7,9,10,11,12]) rfl rfl s7878 (by decide +kernel) hw

theorem seed58 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,1,3,4] [(-191,-154),(-137,-136),(-124,-123),(-122,-119)] :=
  seed (alph := [1,2,6,8,9,10,11,12]) rfl rfl s8006 (by decide +kernel) hw

theorem seed59 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-3,2,3,4] [(-186,-97)] :=
  seed (alph := [1,2,7,8,9,10,11,12]) rfl rfl s8070 (by decide +kernel) hw

theorem seed60 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,-1,1,4] [(-190,-176),(-175,-159)] :=
  seed (alph := [1,3,4,6,9,10,11,12]) rfl rfl s7770 (by decide +kernel) hw

theorem seed61 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,-1,2,3] [(-193,-192)] :=
  seed (alph := [1,3,4,7,8,10,11,12]) rfl rfl s7578 (by decide +kernel) hw

theorem seed62 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,-1,2,4] [(-193,-185),(-184,-161),(-153,-147)] :=
  seed (alph := [1,3,4,7,9,10,11,12]) rfl rfl s7834 (by decide +kernel) hw

theorem seed63 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,-1,3,4] [(-191,-184),(-183,-177),(-172,-162),(-161,-120)] :=
  seed (alph := [1,3,4,8,9,10,11,12]) rfl rfl s7962 (by decide +kernel) hw

theorem seed64 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,1,2] [(-193,-191),(-190,-177)] :=
  seed (alph := [1,3,5,6,7,10,11,12]) rfl rfl s7402 (by decide +kernel) hw

theorem seed65 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,1,3] [(-182,-180),(-178,-168)] :=
  seed (alph := [1,3,5,6,8,10,11,12]) rfl rfl s7530 (by decide +kernel) hw

theorem seed66 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,1,4] [(-189,-188),(-187,-176),(-174,-149)] :=
  seed (alph := [1,3,5,6,9,10,11,12]) rfl rfl s7786 (by decide +kernel) hw

theorem seed67 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,2,3] [(-185,-162),(-151,-134)] :=
  seed (alph := [1,3,5,7,8,10,11,12]) rfl rfl s7594 (by decide +kernel) hw

theorem seed68 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,2,4] [(-185,-177),(-174,-169),(-168,-160),(-159,-153),(-150,-140)] :=
  seed (alph := [1,3,5,7,9,10,11,12]) rfl rfl s7850 (by decide +kernel) hw

theorem seed69 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,0,3,4] [(-183,-171),(-170,-109)] :=
  seed (alph := [1,3,5,8,9,10,11,12]) rfl rfl s7978 (by decide +kernel) hw

theorem seed70 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,1,2,3] [(-181,-179),(-177,-171),(-169,-167),(-165,-123)] :=
  seed (alph := [1,3,6,7,8,10,11,12]) rfl rfl s7626 (by decide +kernel) hw

theorem seed71 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,1,2,4] [(-179,-177),(-176,-165),(-164,-161),(-159,-129),(-125,-123),(-114,-110)] :=
  seed (alph := [1,3,6,7,9,10,11,12]) rfl rfl s7882 (by decide +kernel) hw

theorem seed72 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,1,3,4] [(-177,-176),(-175,-167),(-165,-92)] :=
  seed (alph := [1,3,6,8,9,10,11,12]) rfl rfl s8010 (by decide +kernel) hw

theorem seed73 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-2,2,3,4] [(-171,-79)] :=
  seed (alph := [1,3,7,8,9,10,11,12]) rfl rfl s8074 (by decide +kernel) hw

theorem seed74 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,1,2] [(-178,-149)] :=
  seed (alph := [1,4,5,6,7,10,11,12]) rfl rfl s7410 (by decide +kernel) hw

theorem seed75 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,1,3] [(-170,-164),(-162,-149)] :=
  seed (alph := [1,4,5,6,8,10,11,12]) rfl rfl s7538 (by decide +kernel) hw

theorem seed76 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,1,4] [(-175,-135),(-132,-129),(-123,-94)] :=
  seed (alph := [1,4,5,6,9,10,11,12]) rfl rfl s7794 (by decide +kernel) hw

theorem seed77 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,2,3] [(-169,-153),(-152,-116),(-112,-111)] :=
  seed (alph := [1,4,5,7,8,10,11,12]) rfl rfl s7602 (by decide +kernel) hw

theorem seed78 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,2,4] [(-171,-153),(-152,-123),(-118,-116),(-115,-108),(-106,-99),(-98,-97)] :=
  seed (alph := [1,4,5,7,9,10,11,12]) rfl rfl s7858 (by decide +kernel) hw

theorem seed79 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,0,3,4] [(-169,-93),(-92,-74)] :=
  seed (alph := [1,4,5,8,9,10,11,12]) rfl rfl s7986 (by decide +kernel) hw

theorem seed80 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,1,2,3] [(-167,-163),(-161,-155),(-153,-115),(-114,-107),(-105,-99),(-87,-85)] :=
  seed (alph := [1,4,6,7,8,10,11,12]) rfl rfl s7634 (by decide +kernel) hw

theorem seed81 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,1,2,4] [(-164,-161),(-160,-88),(-83,-82),(-44,-30)] :=
  seed (alph := [1,4,6,7,9,10,11,12]) rfl rfl s7890 (by decide +kernel) hw

theorem seed82 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,1,3,4] [(-161,-160),(-159,-78),(-72,-71),(-60,-40)] :=
  seed (alph := [1,4,6,8,9,10,11,12]) rfl rfl s8018 (by decide +kernel) hw

theorem seed83 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,-1,2,3,4] [(-157,-61),(-28,-6),(-5,-4)] :=
  seed (alph := [1,4,7,8,9,10,11,12]) rfl rfl s8082 (by decide +kernel) hw

theorem seed84 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,0,1,2,3] [(-152,-147),(-145,-139),(-137,-103),(-89,-63),(-62,-60),(-59,-57),(-55,-54)] :=
  seed (alph := [1,5,6,7,8,10,11,12]) rfl rfl s7650 (by decide +kernel) hw

theorem seed85 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,0,1,2,4] [(-150,-32),(-31,-30),(-27,-21)] :=
  seed (alph := [1,5,6,7,9,10,11,12]) rfl rfl s7906 (by decide +kernel) hw

theorem seed86 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,0,1,3,4] [(-148,-147),(-145,-47),(5,16),(17,19),(20,21)] :=
  seed (alph := [1,5,6,8,9,10,11,12]) rfl rfl s8034 (by decide +kernel) hw

theorem seed87 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,0,2,3,4] [(-142,-41),(-21,-11),(-10,-9),(6,21),(22,23)] :=
  seed (alph := [1,5,7,8,9,10,11,12]) rfl rfl s8098 (by decide +kernel) hw

theorem seed88 {w : Weights} (hw : Initial w) :
    Covers w 8 [-4,1,2,3,4] [(-128,-41),(-40,70)] :=
  seed (alph := [1,6,7,8,9,10,11,12]) rfl rfl s8130 (by decide +kernel) hw

theorem seed89 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,-1,0,4] [(-154,-149)] :=
  seed (alph := [2,3,4,5,9,10,11,12]) rfl rfl s7740 (by decide +kernel) hw

theorem seed90 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,-1,1,4] [(-158,-137)] :=
  seed (alph := [2,3,4,6,9,10,11,12]) rfl rfl s7772 (by decide +kernel) hw

theorem seed91 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,-1,2,3] [(-161,-155),(-153,-150),(-149,-148)] :=
  seed (alph := [2,3,4,7,8,10,11,12]) rfl rfl s7580 (by decide +kernel) hw

theorem seed92 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,-1,2,4] [(-161,-118)] :=
  seed (alph := [2,3,4,7,9,10,11,12]) rfl rfl s7836 (by decide +kernel) hw

theorem seed93 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,-1,3,4] [(-159,-145),(-144,-130),(-129,-97)] :=
  seed (alph := [2,3,4,8,9,10,11,12]) rfl rfl s7964 (by decide +kernel) hw

theorem seed94 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,1,2] [(-161,-159),(-158,-145)] :=
  seed (alph := [2,3,5,6,7,10,11,12]) rfl rfl s7404 (by decide +kernel) hw

theorem seed95 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,1,3] [(-150,-148),(-146,-136)] :=
  seed (alph := [2,3,5,6,8,10,11,12]) rfl rfl s7532 (by decide +kernel) hw

theorem seed96 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,1,4] [(-157,-156),(-155,-144),(-142,-118)] :=
  seed (alph := [2,3,5,6,9,10,11,12]) rfl rfl s7788 (by decide +kernel) hw

theorem seed97 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,2,3] [(-153,-102),(-87,-84)] :=
  seed (alph := [2,3,5,7,8,10,11,12]) rfl rfl s7596 (by decide +kernel) hw

theorem seed98 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,2,4] [(-153,-145),(-142,-128),(-127,-107)] :=
  seed (alph := [2,3,5,7,9,10,11,12]) rfl rfl s7852 (by decide +kernel) hw

theorem seed99 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,0,3,4] [(-151,-139),(-138,-65)] :=
  seed (alph := [2,3,5,8,9,10,11,12]) rfl rfl s7980 (by decide +kernel) hw

theorem seed100 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,1,2,3] [(-149,-147),(-145,-139),(-137,-84)] :=
  seed (alph := [2,3,6,7,8,10,11,12]) rfl rfl s7628 (by decide +kernel) hw

theorem seed101 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,1,2,4] [(-147,-145),(-144,-96),(-93,-91),(-83,-78),(-60,-57)] :=
  seed (alph := [2,3,6,7,9,10,11,12]) rfl rfl s7884 (by decide +kernel) hw

theorem seed102 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,1,3,4] [(-145,-144),(-143,-55),(-52,-33),(-32,-31)] :=
  seed (alph := [2,3,6,8,9,10,11,12]) rfl rfl s8012 (by decide +kernel) hw

theorem seed103 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-2,2,3,4] [(-139,-33),(-20,-1)] :=
  seed (alph := [2,3,7,8,9,10,11,12]) rfl rfl s8076 (by decide +kernel) hw

theorem seed104 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,1,2] [(-146,-120)] :=
  seed (alph := [2,4,5,6,7,10,11,12]) rfl rfl s7412 (by decide +kernel) hw

theorem seed105 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,1,3] [(-138,-132),(-130,-115)] :=
  seed (alph := [2,4,5,6,8,10,11,12]) rfl rfl s7540 (by decide +kernel) hw

theorem seed106 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,1,4] [(-143,-73),(-71,-70)] :=
  seed (alph := [2,4,5,6,9,10,11,12]) rfl rfl s7796 (by decide +kernel) hw

theorem seed107 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,2,3] [(-137,-121),(-120,-84)] :=
  seed (alph := [2,4,5,7,8,10,11,12]) rfl rfl s7604 (by decide +kernel) hw

theorem seed108 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,2,4] [(-139,-121),(-120,-59)] :=
  seed (alph := [2,4,5,7,9,10,11,12]) rfl rfl s7860 (by decide +kernel) hw

theorem seed109 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,0,3,4] [(-137,-50),(-48,-36)] :=
  seed (alph := [2,4,5,8,9,10,11,12]) rfl rfl s7988 (by decide +kernel) hw

theorem seed110 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,1,2,3] [(-135,-131),(-129,-123),(-121,-49)] :=
  seed (alph := [2,4,6,7,8,10,11,12]) rfl rfl s7636 (by decide +kernel) hw

theorem seed111 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,1,2,4] [(-132,-129),(-128,-58),(-56,-53),(-43,-9)] :=
  seed (alph := [2,4,6,7,9,10,11,12]) rfl rfl s7892 (by decide +kernel) hw

theorem seed112 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,1,3,4] [(-129,-128),(-127,-52),(-47,-18),(19,23)] :=
  seed (alph := [2,4,6,8,9,10,11,12]) rfl rfl s8020 (by decide +kernel) hw

theorem seed113 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,-1,2,3,4] [(-125,42)] :=
  seed (alph := [2,4,7,8,9,10,11,12]) rfl rfl s8084 (by decide +kernel) hw

theorem seed114 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,0,1,2,3] [(-120,-115),(-113,-107),(-105,-71),(-68,-18),(-17,-15)] :=
  seed (alph := [2,5,6,7,8,10,11,12]) rfl rfl s7652 (by decide +kernel) hw

theorem seed115 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,0,1,2,4] [(-118,9)] :=
  seed (alph := [2,5,6,7,9,10,11,12]) rfl rfl s7908 (by decide +kernel) hw

theorem seed116 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,0,1,3,4] [(-116,-115),(-113,-7),(-6,-5),(4,9),(20,41)] :=
  seed (alph := [2,5,6,8,9,10,11,12]) rfl rfl s8036 (by decide +kernel) hw

theorem seed117 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,0,2,3,4] [(-110,-20),(-18,81)] :=
  seed (alph := [2,5,7,8,9,10,11,12]) rfl rfl s8100 (by decide +kernel) hw

theorem seed118 {w : Weights} (hw : Initial w) :
    Covers w 8 [-3,1,2,3,4] [(-96,109),(116,117)] :=
  seed (alph := [2,6,7,8,9,10,11,12]) rfl rfl s8132 (by decide +kernel) hw

theorem seed119 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,1,2] [(-114,-79)] :=
  seed (alph := [3,4,5,6,7,10,11,12]) rfl rfl s7416 (by decide +kernel) hw

theorem seed120 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,1,3] [(-106,-100),(-98,-83),(-82,-72),(-71,-70),(-68,-67)] :=
  seed (alph := [3,4,5,6,8,10,11,12]) rfl rfl s7544 (by decide +kernel) hw

theorem seed121 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,1,4] [(-111,-36)] :=
  seed (alph := [3,4,5,6,9,10,11,12]) rfl rfl s7800 (by decide +kernel) hw

theorem seed122 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,2,3] [(-105,-38)] :=
  seed (alph := [3,4,5,7,8,10,11,12]) rfl rfl s7608 (by decide +kernel) hw

theorem seed123 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,2,4] [(-107,-32),(-23,-22)] :=
  seed (alph := [3,4,5,7,9,10,11,12]) rfl rfl s7864 (by decide +kernel) hw

theorem seed124 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,0,3,4] [(-105,-13),(-9,-1),(38,43)] :=
  seed (alph := [3,4,5,8,9,10,11,12]) rfl rfl s7992 (by decide +kernel) hw

theorem seed125 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,1,2,3] [(-103,-99),(-97,-91),(-89,-34),(-33,-27),(-24,-20)] :=
  seed (alph := [3,4,6,7,8,10,11,12]) rfl rfl s7640 (by decide +kernel) hw

theorem seed126 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,1,2,4] [(-100,-97),(-96,20)] :=
  seed (alph := [3,4,6,7,9,10,11,12]) rfl rfl s7896 (by decide +kernel) hw

theorem seed127 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,1,3,4] [(-97,-96),(-95,13),(23,31),(34,56),(91,92)] :=
  seed (alph := [3,4,6,8,9,10,11,12]) rfl rfl s8024 (by decide +kernel) hw

theorem seed128 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,-1,2,3,4] [(-93,74),(98,104)] :=
  seed (alph := [3,4,7,8,9,10,11,12]) rfl rfl s8088 (by decide +kernel) hw

theorem seed129 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,0,1,2,3] [(-88,-83),(-81,-75),(-73,4),(10,47)] :=
  seed (alph := [3,5,6,7,8,10,11,12]) rfl rfl s7656 (by decide +kernel) hw

theorem seed130 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,0,1,2,4] [(-86,30),(63,83)] :=
  seed (alph := [3,5,6,7,9,10,11,12]) rfl rfl s7912 (by decide +kernel) hw

theorem seed131 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,0,1,3,4] [(-84,-83),(-81,72),(74,95)] :=
  seed (alph := [3,5,6,8,9,10,11,12]) rfl rfl s8040 (by decide +kernel) hw

theorem seed132 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,0,2,3,4] [(-78,96),(105,127)] :=
  seed (alph := [3,5,7,8,9,10,11,12]) rfl rfl s8104 (by decide +kernel) hw

theorem seed133 {w : Weights} (hw : Initial w) :
    Covers w 8 [-2,1,2,3,4] [(-64,148)] :=
  seed (alph := [3,6,7,8,9,10,11,12]) rfl rfl s8136 (by decide +kernel) hw

theorem seed134 {w : Weights} (hw : Initial w) :
    Covers w 8 [-1,0,1,2,3] [(-56,-51),(-49,-43),(-41,72)] :=
  seed (alph := [4,5,6,7,8,10,11,12]) rfl rfl s7664 (by decide +kernel) hw

theorem seed135 {w : Weights} (hw : Initial w) :
    Covers w 8 [-1,0,1,2,4] [(-54,57),(60,63),(78,104)] :=
  seed (alph := [4,5,6,7,9,10,11,12]) rfl rfl s7920 (by decide +kernel) hw

theorem seed136 {w : Weights} (hw : Initial w) :
    Covers w 8 [-1,0,1,3,4] [(-52,-51),(-49,134)] :=
  seed (alph := [4,5,6,8,9,10,11,12]) rfl rfl s8048 (by decide +kernel) hw

theorem seed137 {w : Weights} (hw : Initial w) :
    Covers w 8 [-1,0,2,3,4] [(-46,139)] :=
  seed (alph := [4,5,7,8,9,10,11,12]) rfl rfl s8112 (by decide +kernel) hw

theorem seed138 {w : Weights} (hw : Initial w) :
    Covers w 8 [-1,1,2,3,4] [(-32,162),(167,181)] :=
  seed (alph := [4,6,7,8,9,10,11,12]) rfl rfl s8144 (by decide +kernel) hw

theorem seed139 {w : Weights} (hw : Initial w) :
    Covers w 8 [0,1,2,3,4] [(0,192)] :=
  seed (alph := [5,6,7,8,9,10,11,12]) rfl rfl s8160 (by decide +kernel) hw

theorem initial {w : Weights} (hw : Initial w) : Valid Entry w 8 := by
  intro s cs row
  cases row with
  | r0 => exact seed0 hw
  | r1 => exact seed1 hw
  | r2 => exact seed2 hw
  | r3 => exact seed3 hw
  | r4 => exact seed4 hw
  | r5 => exact seed5 hw
  | r6 => exact seed6 hw
  | r7 => exact seed7 hw
  | r8 => exact seed8 hw
  | r9 => exact seed9 hw
  | r10 => exact seed10 hw
  | r11 => exact seed11 hw
  | r12 => exact seed12 hw
  | r13 => exact seed13 hw
  | r14 => exact seed14 hw
  | r15 => exact seed15 hw
  | r16 => exact seed16 hw
  | r17 => exact seed17 hw
  | r18 => exact seed18 hw
  | r19 => exact seed19 hw
  | r20 => exact seed20 hw
  | r21 => exact seed21 hw
  | r22 => exact seed22 hw
  | r23 => exact seed23 hw
  | r24 => exact seed24 hw
  | r25 => exact seed25 hw
  | r26 => exact seed26 hw
  | r27 => exact seed27 hw
  | r28 => exact seed28 hw
  | r29 => exact seed29 hw
  | r30 => exact seed30 hw
  | r31 => exact seed31 hw
  | r32 => exact seed32 hw
  | r33 => exact seed33 hw
  | r34 => exact seed34 hw
  | r35 => exact seed35 hw
  | r36 => exact seed36 hw
  | r37 => exact seed37 hw
  | r38 => exact seed38 hw
  | r39 => exact seed39 hw
  | r40 => exact seed40 hw
  | r41 => exact seed41 hw
  | r42 => exact seed42 hw
  | r43 => exact seed43 hw
  | r44 => exact seed44 hw
  | r45 => exact seed45 hw
  | r46 => exact seed46 hw
  | r47 => exact seed47 hw
  | r48 => exact seed48 hw
  | r49 => exact seed49 hw
  | r50 => exact seed50 hw
  | r51 => exact seed51 hw
  | r52 => exact seed52 hw
  | r53 => exact seed53 hw
  | r54 => exact seed54 hw
  | r55 => exact seed55 hw
  | r56 => exact seed56 hw
  | r57 => exact seed57 hw
  | r58 => exact seed58 hw
  | r59 => exact seed59 hw
  | r60 => exact seed60 hw
  | r61 => exact seed61 hw
  | r62 => exact seed62 hw
  | r63 => exact seed63 hw
  | r64 => exact seed64 hw
  | r65 => exact seed65 hw
  | r66 => exact seed66 hw
  | r67 => exact seed67 hw
  | r68 => exact seed68 hw
  | r69 => exact seed69 hw
  | r70 => exact seed70 hw
  | r71 => exact seed71 hw
  | r72 => exact seed72 hw
  | r73 => exact seed73 hw
  | r74 => exact seed74 hw
  | r75 => exact seed75 hw
  | r76 => exact seed76 hw
  | r77 => exact seed77 hw
  | r78 => exact seed78 hw
  | r79 => exact seed79 hw
  | r80 => exact seed80 hw
  | r81 => exact seed81 hw
  | r82 => exact seed82 hw
  | r83 => exact seed83 hw
  | r84 => exact seed84 hw
  | r85 => exact seed85 hw
  | r86 => exact seed86 hw
  | r87 => exact seed87 hw
  | r88 => exact seed88 hw
  | r89 => exact seed89 hw
  | r90 => exact seed90 hw
  | r91 => exact seed91 hw
  | r92 => exact seed92 hw
  | r93 => exact seed93 hw
  | r94 => exact seed94 hw
  | r95 => exact seed95 hw
  | r96 => exact seed96 hw
  | r97 => exact seed97 hw
  | r98 => exact seed98 hw
  | r99 => exact seed99 hw
  | r100 => exact seed100 hw
  | r101 => exact seed101 hw
  | r102 => exact seed102 hw
  | r103 => exact seed103 hw
  | r104 => exact seed104 hw
  | r105 => exact seed105 hw
  | r106 => exact seed106 hw
  | r107 => exact seed107 hw
  | r108 => exact seed108 hw
  | r109 => exact seed109 hw
  | r110 => exact seed110 hw
  | r111 => exact seed111 hw
  | r112 => exact seed112 hw
  | r113 => exact seed113 hw
  | r114 => exact seed114 hw
  | r115 => exact seed115 hw
  | r116 => exact seed116 hw
  | r117 => exact seed117 hw
  | r118 => exact seed118 hw
  | r119 => exact seed119 hw
  | r120 => exact seed120 hw
  | r121 => exact seed121 hw
  | r122 => exact seed122 hw
  | r123 => exact seed123 hw
  | r124 => exact seed124 hw
  | r125 => exact seed125 hw
  | r126 => exact seed126 hw
  | r127 => exact seed127 hw
  | r128 => exact seed128 hw
  | r129 => exact seed129 hw
  | r130 => exact seed130 hw
  | r131 => exact seed131 hw
  | r132 => exact seed132 hw
  | r133 => exact seed133 hw
  | r134 => exact seed134 hw
  | r135 => exact seed135 hw
  | r136 => exact seed136 hw
  | r137 => exact seed137 hw
  | r138 => exact seed138 hw
  | r139 => exact seed139 hw

end A403329Cofinite.C
