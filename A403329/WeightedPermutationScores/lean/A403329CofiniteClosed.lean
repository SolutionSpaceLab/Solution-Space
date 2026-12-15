import A403329CofiniteTable
namespace A403329Cofinite.C
set_option Elab.async false
set_option maxHeartbeats 1500000
theorem closed0 : Closed Entry [-5,-4,-1,3,4] [(-252,-243),(-241,-234)] :=
  closeRow (addEdge (-5) Entry.r31 rfl (by decide +kernel)
    (stop Entry [-5,-4,-1,3,4]))
    [[(44,[(0,-243)])],[(44,[(0,-234)])]] (by decide +kernel) (by decide +kernel)

theorem closed1 : Closed Entry [-5,-4,0,1,4] [(-251,-245)] :=
  closeRow (addEdge (-5) Entry.r37 rfl (by decide +kernel)
    (stop Entry [-5,-4,0,1,4]))
    [[(44,[(0,-245)])]] (by decide +kernel) (by decide +kernel)

theorem closed2 : Closed Entry [-5,-4,1,2,3] [(-241,-235),(-233,-227)] :=
  closeRow (addEdge (-5) Entry.r43 rfl (by decide +kernel)
    (stop Entry [-5,-4,1,2,3]))
    [[(44,[(0,-235)])],[(44,[(0,-227)])]] (by decide +kernel) (by decide +kernel)

theorem closed3 : Closed Entry [-5,-4,1,2,4] [(-240,-225)] :=
  closeRow (addEdge (-5) Entry.r44 rfl (by decide +kernel)
    (stop Entry [-5,-4,1,2,4]))
    [[(44,[(1,-225)])]] (by decide +kernel) (by decide +kernel)

theorem closed4 : Closed Entry [-5,-4,1,3,4] [(-239,-218)] :=
  closeRow (addEdge (-5) Entry.r45 rfl (by decide +kernel)
    (stop Entry [-5,-4,1,3,4]))
    [[(44,[(0,-218)])]] (by decide +kernel) (by decide +kernel)

theorem closed5 : Closed Entry [-5,-4,2,3,4] [(-232,-209)] :=
  closeRow (addEdge (-5) Entry.r46 rfl (by decide +kernel)
    (stop Entry [-5,-4,2,3,4]))
    [[(44,[(0,-209)])]] (by decide +kernel) (by decide +kernel)

theorem closed6 : Closed Entry [-5,-3,-2,3,4] [(-244,-241),(-239,-232)] :=
  closeRow (addEdge (-5) Entry.r59 rfl (by decide +kernel)
    (stop Entry [-5,-3,-2,3,4]))
    [[(44,[(0,-241)])],[(44,[(0,-232)])]] (by decide +kernel) (by decide +kernel)

theorem closed7 : Closed Entry [-5,-3,-1,1,4] [(-237,-233)] :=
  closeRow (addEdge (-5) Entry.r69 rfl (by decide +kernel)
    (stop Entry [-5,-3,-1,1,4]))
    [[(44,[(1,-233)])]] (by decide +kernel) (by decide +kernel)

theorem closed8 : Closed Entry [-5,-3,-1,2,4] [(-235,-232),(-230,-222)] :=
  closeRow (addEdge (-5) Entry.r72 rfl (by decide +kernel)
    (stop Entry [-5,-3,-1,2,4]))
    [[(44,[(2,-232)])],[(44,[(2,-222)])]] (by decide +kernel) (by decide +kernel)

theorem closed9 : Closed Entry [-5,-3,-1,3,4] [(-237,-227),(-224,-213)] :=
  closeRow (addEdge (-5) Entry.r73 rfl (by decide +kernel)
    (stop Entry [-5,-3,-1,3,4]))
    [[(44,[(0,-227)])],[(44,[(0,-213)])]] (by decide +kernel) (by decide +kernel)

theorem closed10 : Closed Entry [-5,-3,0,1,4] [(-235,-222)] :=
  closeRow (addEdge (-5) Entry.r79 rfl (by decide +kernel)
    (stop Entry [-5,-3,0,1,4]))
    [[(44,[(0,-222)])]] (by decide +kernel) (by decide +kernel)

theorem closed11 : Closed Entry [-5,-3,0,2,3] [(-232,-219)] :=
  closeRow (addEdge (-5) Entry.r81 rfl (by decide +kernel)
    (stop Entry [-5,-3,0,2,3]))
    [[(44,[(1,-219)])]] (by decide +kernel) (by decide +kernel)

theorem closed12 : Closed Entry [-5,-3,0,2,4] [(-232,-229),(-227,-225),(-222,-212)] :=
  closeRow (addEdge (-5) Entry.r82 rfl (by decide +kernel)
    (stop Entry [-5,-3,0,2,4]))
    [[(44,[(1,-229)])],[(44,[(1,-225)])],[(44,[(1,-212)])]] (by decide +kernel) (by decide +kernel)

theorem closed13 : Closed Entry [-5,-3,0,3,4] [(-231,-224),(-218,-217),(-216,-201),(-172,-164)] :=
  closeRow (addEdge (-5) Entry.r83 rfl (by decide +kernel)
    (stop Entry [-5,-3,0,3,4]))
    [[(44,[(0,-224)])],[(44,[(0,-217)])],[(44,[(0,-201)])],[(44,[(1,-164)])]] (by decide +kernel) (by decide +kernel)

theorem closed14 : Closed Entry [-5,-3,1,2,3] [(-228,-227),(-225,-219),(-217,-215),(-213,-205),(-203,-183)] :=
  closeRow (addEdge (-5) Entry.r85 rfl (by decide +kernel)
    (stop Entry [-5,-3,1,2,3]))
    [[(44,[(0,-227)])],[(44,[(0,-219)])],[(44,[(0,-215)])],[(44,[(0,-205)])],[(44,[(0,-183)])]] (by decide +kernel) (by decide +kernel)

theorem closed15 : Closed Entry [-5,-3,1,2,4] [(-224,-213),(-212,-209),(-207,-192),(-156,-153)] :=
  closeRow (addEdge (-5) Entry.r86 rfl (by decide +kernel)
    (stop Entry [-5,-3,1,2,4]))
    [[(44,[(1,-213)])],[(44,[(1,-209)])],[(44,[(1,-192)])],[(44,[(2,-153)])]] (by decide +kernel) (by decide +kernel)

theorem closed16 : Closed Entry [-5,-3,1,3,4] [(-223,-215),(-213,-188),(-169,-168),(-156,-151)] :=
  closeRow (addEdge (-5) Entry.r87 rfl (by decide +kernel)
    (stop Entry [-5,-3,1,3,4]))
    [[(44,[(0,-215)])],[(44,[(0,-188)])],[(44,[(1,-168)])],[(44,[(3,-151)])]] (by decide +kernel) (by decide +kernel)

theorem closed17 : Closed Entry [-5,-3,2,3,4] [(-218,-188),(-178,-129)] :=
  closeRow (addEdge (-5) Entry.r88 rfl (by decide +kernel)
    (stop Entry [-5,-3,2,3,4]))
    [[(44,[(0,-188)])],[(44,[(1,-129)])]] (by decide +kernel) (by decide +kernel)

theorem closed18 : Closed Entry [-5,-2,-1,1,4] [(-222,-208),(-207,-204)] :=
  closeRow (addEdge (-5) Entry.r99 rfl (by decide +kernel)
    (stop Entry [-5,-2,-1,1,4]))
    [[(44,[(1,-208)])],[(44,[(1,-204)])]] (by decide +kernel) (by decide +kernel)

theorem closed19 : Closed Entry [-5,-2,-1,2,3] [(-225,-224)] :=
  closeRow (addEdge (-5) Entry.r101 rfl (by decide +kernel)
    (stop Entry [-5,-2,-1,2,3]))
    [[(44,[(1,-224)])]] (by decide +kernel) (by decide +kernel)

theorem closed20 : Closed Entry [-5,-2,-1,2,4] [(-225,-217),(-216,-197),(-183,-182)] :=
  closeRow (addEdge (-5) Entry.r102 rfl (by decide +kernel)
    (stop Entry [-5,-2,-1,2,4]))
    [[(44,[(1,-217)])],[(44,[(1,-197)])],[(44,[(2,-182)])]] (by decide +kernel) (by decide +kernel)

theorem closed21 : Closed Entry [-5,-2,-1,3,4] [(-223,-216),(-215,-209),(-204,-194),(-193,-182),(-169,-161)] :=
  closeRow (addEdge (-5) Entry.r103 rfl (by decide +kernel)
    (stop Entry [-5,-2,-1,3,4]))
    [[(44,[(0,-216)])],[(44,[(0,-209)])],[(44,[(0,-194)])],[(44,[(0,-182)])],[(44,[(1,-161)])]] (by decide +kernel) (by decide +kernel)

theorem closed22 : Closed Entry [-5,-2,0,1,2] [(-225,-223),(-222,-209)] :=
  closeRow (addEdge (-5) Entry.r106 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,1,2]))
    [[(44,[(0,-223)])],[(44,[(0,-209)])]] (by decide +kernel) (by decide +kernel)

theorem closed23 : Closed Entry [-5,-2,0,1,3] [(-214,-212),(-210,-200)] :=
  closeRow (addEdge (-5) Entry.r108 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,1,3]))
    [[(44,[(1,-212)])],[(44,[(1,-200)])]] (by decide +kernel) (by decide +kernel)

theorem closed24 : Closed Entry [-5,-2,0,1,4] [(-221,-220),(-219,-208),(-206,-194)] :=
  closeRow (addEdge (-5) Entry.r109 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,1,4]))
    [[(44,[(0,-220)])],[(44,[(0,-208)])],[(44,[(0,-194)])]] (by decide +kernel) (by decide +kernel)

theorem closed25 : Closed Entry [-5,-2,0,2,3] [(-217,-199),(-179,-166)] :=
  closeRow (addEdge (-5) Entry.r111 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,2,3]))
    [[(44,[(1,-199)])],[(44,[(3,-166)])]] (by decide +kernel) (by decide +kernel)

theorem closed26 : Closed Entry [-5,-2,0,2,4] [(-217,-209),(-206,-201),(-200,-195),(-181,-172)] :=
  closeRow (addEdge (-5) Entry.r112 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,2,4]))
    [[(44,[(1,-209)])],[(44,[(1,-201)])],[(44,[(1,-195)])],[(44,[(2,-172)])]] (by decide +kernel) (by decide +kernel)

theorem closed27 : Closed Entry [-5,-2,0,3,4] [(-215,-203),(-202,-141)] :=
  closeRow (addEdge (-5) Entry.r113 rfl (by decide +kernel)
    (stop Entry [-5,-2,0,3,4]))
    [[(44,[(0,-203)])],[(44,[(0,-141)])]] (by decide +kernel) (by decide +kernel)

theorem closed28 : Closed Entry [-5,-2,1,2,3] [(-213,-211),(-209,-203),(-201,-199),(-197,-177),(-175,-162),(-161,-156)] :=
  closeRow (addEdge (-5) Entry.r115 rfl (by decide +kernel)
    (stop Entry [-5,-2,1,2,3]))
    [[(44,[(0,-211)])],[(44,[(0,-203)])],[(44,[(0,-199)])],[(44,[(0,-177)])],[(44,[(0,-162)])],[(44,[(0,-156)])]] (by decide +kernel) (by decide +kernel)

theorem closed29 : Closed Entry [-5,-2,1,2,4] [(-211,-209),(-208,-197),(-196,-193),(-191,-165),(-157,-156),(-146,-145),(-143,-142)] :=
  closeRow (addEdge (-5) Entry.r116 rfl (by decide +kernel)
    (stop Entry [-5,-2,1,2,4]))
    [[(44,[(1,-209)])],[(44,[(1,-197)])],[(44,[(1,-193)])],[(44,[(1,-165)])],[(44,[(3,-156)])],[(44,[(4,-145)])],[(44,[(4,-142)])]] (by decide +kernel) (by decide +kernel)

theorem closed30 : Closed Entry [-5,-2,1,3,4] [(-209,-208),(-207,-199),(-197,-174),(-168,-124)] :=
  closeRow (addEdge (-5) Entry.r117 rfl (by decide +kernel)
    (stop Entry [-5,-2,1,3,4]))
    [[(44,[(0,-208)])],[(44,[(0,-199)])],[(44,[(0,-174)])],[(44,[(1,-124)])]] (by decide +kernel) (by decide +kernel)

theorem closed31 : Closed Entry [-5,-2,2,3,4] [(-203,-111)] :=
  closeRow (addEdge (-5) Entry.r118 rfl (by decide +kernel)
    (stop Entry [-5,-2,2,3,4]))
    [[(44,[(0,-111)])]] (by decide +kernel) (by decide +kernel)

theorem closed32 : Closed Entry [-5,-1,0,1,2] [(-210,-184)] :=
  closeRow (addEdge (-5) Entry.r121 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,1,2]))
    [[(44,[(0,-184)])]] (by decide +kernel) (by decide +kernel)

theorem closed33 : Closed Entry [-5,-1,0,1,3] [(-202,-196),(-194,-182)] :=
  closeRow (addEdge (-5) Entry.r123 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,1,3]))
    [[(44,[(0,-196)])],[(44,[(0,-182)])]] (by decide +kernel) (by decide +kernel)

theorem closed34 : Closed Entry [-5,-1,0,1,4] [(-207,-169),(-164,-161)] :=
  closeRow (addEdge (-5) Entry.r124 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,1,4]))
    [[(44,[(0,-169)])],[(44,[(1,-161)])]] (by decide +kernel) (by decide +kernel)

theorem closed35 : Closed Entry [-5,-1,0,2,3] [(-201,-185),(-184,-151)] :=
  closeRow (addEdge (-5) Entry.r126 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,2,3]))
    [[(44,[(1,-185)])],[(44,[(1,-151)])]] (by decide +kernel) (by decide +kernel)

theorem closed36 : Closed Entry [-5,-1,0,2,4] [(-203,-185),(-184,-160),(-158,-155),(-137,-135)] :=
  closeRow (addEdge (-5) Entry.r127 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,2,4]))
    [[(44,[(1,-185)])],[(44,[(1,-160)])],[(44,[(1,-155)])],[(44,[(3,-135)])]] (by decide +kernel) (by decide +kernel)

theorem closed37 : Closed Entry [-5,-1,0,3,4] [(-201,-127)] :=
  closeRow (addEdge (-5) Entry.r128 rfl (by decide +kernel)
    (stop Entry [-5,-1,0,3,4]))
    [[(44,[(0,-127)])]] (by decide +kernel) (by decide +kernel)

theorem closed38 : Closed Entry [-5,-1,1,2,3] [(-199,-195),(-193,-187),(-185,-147)] :=
  closeRow (addEdge (-5) Entry.r130 rfl (by decide +kernel)
    (stop Entry [-5,-1,1,2,3]))
    [[(44,[(0,-195)])],[(44,[(0,-187)])],[(44,[(0,-147)])]] (by decide +kernel) (by decide +kernel)

theorem closed39 : Closed Entry [-5,-1,1,2,4] [(-196,-193),(-192,-146),(-145,-128)] :=
  closeRow (addEdge (-5) Entry.r131 rfl (by decide +kernel)
    (stop Entry [-5,-1,1,2,4]))
    [[(44,[(1,-193)])],[(44,[(1,-146)])],[(44,[(1,-128)])]] (by decide +kernel) (by decide +kernel)

theorem closed40 : Closed Entry [-5,-1,1,3,4] [(-193,-192),(-191,-130),(-129,-117)] :=
  closeRow (addEdge (-5) Entry.r132 rfl (by decide +kernel)
    (stop Entry [-5,-1,1,3,4]))
    [[(44,[(0,-192)])],[(44,[(0,-130)])],[(44,[(0,-117)])]] (by decide +kernel) (by decide +kernel)

theorem closed41 : Closed Entry [-5,-1,2,3,4] [(-189,-130),(-129,-93)] :=
  closeRow (addEdge (-5) Entry.r133 rfl (by decide +kernel)
    (stop Entry [-5,-1,2,3,4]))
    [[(44,[(0,-130)])],[(44,[(0,-93)])]] (by decide +kernel) (by decide +kernel)

theorem closed42 : Closed Entry [-5,0,1,2,3] [(-184,-179),(-177,-171),(-169,-135)] :=
  closeRow (addEdge (-5) Entry.r135 rfl (by decide +kernel)
    (stop Entry [-5,0,1,2,3]))
    [[(44,[(0,-179)])],[(44,[(0,-171)])],[(44,[(0,-135)])]] (by decide +kernel) (by decide +kernel)

theorem closed43 : Closed Entry [-5,0,1,2,4] [(-182,-100)] :=
  closeRow (addEdge (-5) Entry.r136 rfl (by decide +kernel)
    (stop Entry [-5,0,1,2,4]))
    [[(44,[(1,-100)])]] (by decide +kernel) (by decide +kernel)

theorem closed44 : Closed Entry [-5,0,1,3,4] [(-180,-179),(-177,-97)] :=
  closeRow (addEdge (-5) Entry.r137 rfl (by decide +kernel)
    (stop Entry [-5,0,1,3,4]))
    [[(44,[(0,-179)])],[(44,[(0,-97)])]] (by decide +kernel) (by decide +kernel)

theorem closed45 : Closed Entry [-5,0,2,3,4] [(-174,-87)] :=
  closeRow (addEdge (-5) Entry.r138 rfl (by decide +kernel)
    (stop Entry [-5,0,2,3,4]))
    [[(44,[(0,-87)])]] (by decide +kernel) (by decide +kernel)

theorem closed46 : Closed Entry [-5,1,2,3,4] [(-160,-73)] :=
  closeRow (addEdge (-5) Entry.r139 rfl (by decide +kernel)
    (stop Entry [-5,1,2,3,4]))
    [[(44,[(0,-73)])]] (by decide +kernel) (by decide +kernel)

theorem closed47 : Closed Entry [-4,-3,-2,3,4] [(-212,-182)] :=
  closeRow (addEdge (-4) Entry.r59 rfl (by decide +kernel)
    (addEdge (-3) Entry.r17 rfl (by decide +kernel)
    (addEdge (-2) Entry.r5 rfl (by decide +kernel)
    (stop Entry [-4,-3,-2,3,4]))))
    [[(36,[(0,-193),(2,-182)]),(44,[(0,-182)])]] (by decide +kernel) (by decide +kernel)

theorem closed48 : Closed Entry [-4,-3,-1,1,4] [(-205,-190)] :=
  closeRow (addEdge (-4) Entry.r69 rfl (by decide +kernel)
    (addEdge (-3) Entry.r27 rfl (by decide +kernel)
    (stop Entry [-4,-3,-1,1,4])))
    [[(38,[(1,-201),(3,-190)]),(44,[(1,-190)])]] (by decide +kernel) (by decide +kernel)

theorem closed49 : Closed Entry [-4,-3,-1,2,4] [(-203,-200),(-198,-178)] :=
  closeRow (addEdge (-4) Entry.r72 rfl (by decide +kernel)
    (addEdge (-3) Entry.r30 rfl (by decide +kernel)
    (addEdge (-1) Entry.r4 rfl (by decide +kernel)
    (stop Entry [-4,-3,-1,2,4]))))
    [[(44,[(2,-200)])],[(32,[(6,-179),(7,-178)]),(37,[(2,-186),(6,-178)]),(44,[(2,-178)])]] (by decide +kernel) (by decide +kernel)

theorem closed50 : Closed Entry [-4,-3,-1,3,4] [(-205,-195),(-192,-178),(-177,-170)] :=
  closeRow (addEdge (-4) Entry.r73 rfl (by decide +kernel)
    (addEdge (-3) Entry.r31 rfl (by decide +kernel)
    (addEdge (-1) Entry.r5 rfl (by decide +kernel)
    (stop Entry [-4,-3,-1,3,4]))))
    [[(44,[(0,-195)])],[(44,[(0,-181),(1,-178)])],[(44,[(1,-170)])]] (by decide +kernel) (by decide +kernel)

theorem closed51 : Closed Entry [-4,-3,0,1,2] [(-204,-193),(-192,-191)] :=
  closeRow (addEdge (-4) Entry.r76 rfl (by decide +kernel)
    (addEdge (-3) Entry.r34 rfl (by decide +kernel)
    (addEdge 0 Entry.r1 rfl (by decide +kernel)
    (stop Entry [-4,-3,0,1,2]))))
    [[(32,[(2,-193)]),(33,[(3,-202),(2,-193)]),(34,[(3,-199),(2,-193)]),(36,[(3,-196),(2,-193)]),(38,[(3,-193)]),(39,[(0,-200),(3,-193)]),(40,[(0,-198),(3,-193)]),(41,[(0,-196),(3,-193)]),(42,[(0,-194),(3,-193)]),(44,[(0,-193)])],[(38,[(2,-191)]),(43,[(3,-191)]),(44,[(0,-191)])]] (by decide +kernel) (by decide +kernel)

theorem closed52 : Closed Entry [-4,-3,0,1,4] [(-203,-178)] :=
  closeRow (addEdge (-4) Entry.r79 rfl (by decide +kernel)
    (addEdge (-3) Entry.r37 rfl (by decide +kernel)
    (addEdge 1 Entry.r0 rfl (by decide +kernel)
    (stop Entry [-4,-3,0,1,4]))))
    [[(34,[(2,-181),(1,-178)]),(44,[(0,-183),(2,-178)])]] (by decide +kernel) (by decide +kernel)

theorem closed53 : Closed Entry [-4,-3,0,2,3] [(-200,-182)] :=
  closeRow (addEdge (-4) Entry.r81 rfl (by decide +kernel)
    (addEdge (-3) Entry.r39 rfl (by decide +kernel)
    (addEdge 0 Entry.r3 rfl (by decide +kernel)
    (stop Entry [-4,-3,0,2,3]))))
    [[(31,[(1,-187),(6,-182)]),(32,[(1,-185),(6,-182)]),(33,[(1,-183),(6,-182)]),(44,[(1,-182)])]] (by decide +kernel) (by decide +kernel)

theorem closed54 : Closed Entry [-4,-3,0,2,4] [(-200,-193),(-190,-180)] :=
  closeRow (addEdge (-4) Entry.r82 rfl (by decide +kernel)
    (addEdge (-3) Entry.r40 rfl (by decide +kernel)
    (addEdge 0 Entry.r4 rfl (by decide +kernel)
    (addEdge 2 Entry.r0 rfl (by decide +kernel)
    (stop Entry [-4,-3,0,2,4])))))
    [[(44,[(1,-193)])],[(44,[(1,-180)])]] (by decide +kernel) (by decide +kernel)

theorem closed55 : Closed Entry [-4,-3,0,3,4] [(-199,-187),(-186,-159),(-141,-132)] :=
  closeRow (addEdge (-4) Entry.r83 rfl (by decide +kernel)
    (addEdge (-3) Entry.r41 rfl (by decide +kernel)
    (addEdge 0 Entry.r5 rfl (by decide +kernel)
    (addEdge 3 Entry.r0 rfl (by decide +kernel)
    (stop Entry [-4,-3,0,3,4])))))
    [[(44,[(0,-187)])],[(35,[(0,-169),(4,-159)]),(38,[(0,-163),(4,-159)]),(39,[(0,-161),(4,-159)]),(40,[(0,-160),(4,-159)]),(44,[(0,-159)])],[(43,[(1,-132)]),(44,[(4,-140),(1,-132)])]] (by decide +kernel) (by decide +kernel)

theorem closed56 : Closed Entry [-4,-3,1,2,3] [(-196,-195),(-193,-187),(-185,-153),(-151,-150)] :=
  closeRow (addEdge (-4) Entry.r85 rfl (by decide +kernel)
    (addEdge (-3) Entry.r43 rfl (by decide +kernel)
    (addEdge 1 Entry.r3 rfl (by decide +kernel)
    (addEdge 3 Entry.r1 rfl (by decide +kernel)
    (stop Entry [-4,-3,1,2,3])))))
    [[(44,[(0,-195)])],[(44,[(0,-187)])],[(44,[(0,-153)])],[(44,[(0,-150)])]] (by decide +kernel) (by decide +kernel)

theorem closed57 : Closed Entry [-4,-3,1,2,4] [(-192,-160),(-124,-121)] :=
  closeRow (addEdge (-4) Entry.r86 rfl (by decide +kernel)
    (addEdge (-3) Entry.r44 rfl (by decide +kernel)
    (addEdge 1 Entry.r4 rfl (by decide +kernel)
    (addEdge 4 Entry.r1 rfl (by decide +kernel)
    (stop Entry [-4,-3,1,2,4])))))
    [[(44,[(1,-160)])],[(44,[(2,-121)])]] (by decide +kernel) (by decide +kernel)

theorem closed58 : Closed Entry [-4,-3,1,3,4] [(-191,-154),(-137,-136),(-124,-123),(-122,-119)] :=
  closeRow (addEdge (-4) Entry.r87 rfl (by decide +kernel)
    (addEdge (-3) Entry.r45 rfl (by decide +kernel)
    (addEdge 1 Entry.r5 rfl (by decide +kernel)
    (stop Entry [-4,-3,1,3,4]))))
    [[(44,[(0,-156),(5,-154)])],[(44,[(1,-136)])],[(44,[(3,-123)])],[(44,[(3,-119)])]] (by decide +kernel) (by decide +kernel)

theorem closed59 : Closed Entry [-4,-3,2,3,4] [(-186,-97)] :=
  closeRow (addEdge (-4) Entry.r88 rfl (by decide +kernel)
    (addEdge (-3) Entry.r46 rfl (by decide +kernel)
    (addEdge 2 Entry.r5 rfl (by decide +kernel)
    (addEdge 3 Entry.r4 rfl (by decide +kernel)
    (addEdge 4 Entry.r3 rfl (by decide +kernel)
    (addEdge 5 Entry.r2 rfl (by decide +kernel)
    (stop Entry [-4,-3,2,3,4])))))))
    [[(44,[(0,-156),(2,-145),(1,-97)])]] (by decide +kernel) (by decide +kernel)

theorem closed60 : Closed Entry [-4,-2,-1,1,4] [(-190,-176),(-175,-159)] :=
  closeRow (addEdge (-4) Entry.r99 rfl (by decide +kernel)
    (addEdge (-2) Entry.r27 rfl (by decide +kernel)
    (addEdge (-1) Entry.r13 rfl (by decide +kernel)
    (addEdge 1 Entry.r6 rfl (by decide +kernel)
    (stop Entry [-4,-2,-1,1,4])))))
    [[(44,[(1,-176)])],[(37,[(1,-172),(3,-159)]),(40,[(1,-164),(3,-159)]),(41,[(1,-161),(3,-159)]),(42,[(1,-160),(3,-159)]),(44,[(1,-159)])]] (by decide +kernel) (by decide +kernel)

theorem closed61 : Closed Entry [-4,-2,-1,2,3] [(-193,-192)] :=
  closeRow (addEdge (-4) Entry.r101 rfl (by decide +kernel)
    (addEdge (-2) Entry.r29 rfl (by decide +kernel)
    (addEdge (-1) Entry.r15 rfl (by decide +kernel)
    (stop Entry [-4,-2,-1,2,3]))))
    [[(44,[(1,-192)])]] (by decide +kernel) (by decide +kernel)

theorem closed62 : Closed Entry [-4,-2,-1,2,4] [(-193,-185),(-184,-161),(-153,-147)] :=
  closeRow (addEdge (-4) Entry.r102 rfl (by decide +kernel)
    (addEdge (-2) Entry.r30 rfl (by decide +kernel)
    (addEdge (-1) Entry.r16 rfl (by decide +kernel)
    (addEdge 2 Entry.r6 rfl (by decide +kernel)
    (stop Entry [-4,-2,-1,2,4])))))
    [[(44,[(1,-185)])],[(33,[(1,-165),(7,-161)]),(34,[(1,-162),(7,-161)]),(44,[(1,-161)])],[(39,[(2,-150),(7,-147)]),(41,[(2,-147)]),(44,[(6,-149),(2,-147)])]] (by decide +kernel) (by decide +kernel)

theorem closed63 : Closed Entry [-4,-2,-1,3,4] [(-191,-184),(-183,-177),(-172,-162),(-161,-120)] :=
  closeRow (addEdge (-4) Entry.r103 rfl (by decide +kernel)
    (addEdge (-2) Entry.r31 rfl (by decide +kernel)
    (addEdge (-1) Entry.r17 rfl (by decide +kernel)
    (addEdge 3 Entry.r6 rfl (by decide +kernel)
    (stop Entry [-4,-2,-1,3,4])))))
    [[(44,[(0,-184)])],[(44,[(0,-177)])],[(44,[(0,-162)])],[(36,[(2,-138),(1,-129),(4,-120)]),(37,[(2,-126),(4,-120)]),(38,[(2,-124),(4,-120)]),(39,[(2,-123),(4,-120)]),(40,[(2,-121),(4,-120)]),(44,[(0,-145),(2,-120)])]] (by decide +kernel) (by decide +kernel)

theorem closed64 : Closed Entry [-4,-2,0,1,2] [(-193,-191),(-190,-177)] :=
  closeRow (addEdge (-4) Entry.r106 rfl (by decide +kernel)
    (addEdge (-2) Entry.r34 rfl (by decide +kernel)
    (addEdge 0 Entry.r10 rfl (by decide +kernel)
    (addEdge 1 Entry.r7 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,1,2])))))
    [[(44,[(0,-191)])],[(44,[(0,-177)])]] (by decide +kernel) (by decide +kernel)

theorem closed65 : Closed Entry [-4,-2,0,1,3] [(-182,-180),(-178,-168)] :=
  closeRow (addEdge (-4) Entry.r108 rfl (by decide +kernel)
    (addEdge (-2) Entry.r36 rfl (by decide +kernel)
    (addEdge 0 Entry.r12 rfl (by decide +kernel)
    (addEdge 1 Entry.r8 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,1,3])))))
    [[(44,[(1,-180)])],[(44,[(1,-168)])]] (by decide +kernel) (by decide +kernel)

theorem closed66 : Closed Entry [-4,-2,0,1,4] [(-189,-188),(-187,-176),(-174,-149)] :=
  closeRow (addEdge (-4) Entry.r109 rfl (by decide +kernel)
    (addEdge (-2) Entry.r37 rfl (by decide +kernel)
    (addEdge 0 Entry.r13 rfl (by decide +kernel)
    (addEdge 1 Entry.r9 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,1,4])))))
    [[(44,[(0,-188)])],[(44,[(0,-176)])],[(41,[(0,-162),(2,-149)]),(44,[(0,-153),(2,-149)])]] (by decide +kernel) (by decide +kernel)

theorem closed67 : Closed Entry [-4,-2,0,2,3] [(-185,-162),(-151,-134)] :=
  closeRow (addEdge (-4) Entry.r111 rfl (by decide +kernel)
    (addEdge (-2) Entry.r39 rfl (by decide +kernel)
    (addEdge 0 Entry.r15 rfl (by decide +kernel)
    (addEdge 2 Entry.r8 rfl (by decide +kernel)
    (addEdge 3 Entry.r7 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,2,3]))))))
    [[(37,[(1,-167),(5,-162)]),(44,[(1,-162)])],[(37,[(3,-134)]),(44,[(5,-143),(3,-134)])]] (by decide +kernel) (by decide +kernel)

theorem closed68 : Closed Entry [-4,-2,0,2,4] [(-185,-177),(-174,-169),(-168,-160),(-159,-153),(-150,-140)] :=
  closeRow (addEdge (-4) Entry.r112 rfl (by decide +kernel)
    (addEdge (-2) Entry.r40 rfl (by decide +kernel)
    (addEdge 0 Entry.r16 rfl (by decide +kernel)
    (addEdge 2 Entry.r9 rfl (by decide +kernel)
    (addEdge 4 Entry.r7 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,2,4]))))))
    [[(44,[(1,-177)])],[(44,[(1,-169)])],[(38,[(1,-163),(5,-160)]),(44,[(1,-160)])],[(40,[(5,-153)]),(42,[(1,-154),(5,-153)]),(44,[(1,-153)])],[(42,[(2,-140)]),(44,[(5,-140)])]] (by decide +kernel) (by decide +kernel)

theorem closed69 : Closed Entry [-4,-2,0,3,4] [(-183,-171),(-170,-109)] :=
  closeRow (addEdge (-4) Entry.r113 rfl (by decide +kernel)
    (addEdge (-2) Entry.r41 rfl (by decide +kernel)
    (addEdge 0 Entry.r17 rfl (by decide +kernel)
    (addEdge 3 Entry.r9 rfl (by decide +kernel)
    (addEdge 4 Entry.r8 rfl (by decide +kernel)
    (stop Entry [-4,-2,0,3,4]))))))
    [[(44,[(0,-171)])],[(44,[(0,-109)])]] (by decide +kernel) (by decide +kernel)

theorem closed70 : Closed Entry [-4,-2,1,2,3] [(-181,-179),(-177,-171),(-169,-167),(-165,-123)] :=
  closeRow (addEdge (-4) Entry.r115 rfl (by decide +kernel)
    (addEdge (-2) Entry.r43 rfl (by decide +kernel)
    (addEdge 1 Entry.r15 rfl (by decide +kernel)
    (addEdge 2 Entry.r12 rfl (by decide +kernel)
    (addEdge 3 Entry.r10 rfl (by decide +kernel)
    (stop Entry [-4,-2,1,2,3]))))))
    [[(44,[(0,-179)])],[(44,[(0,-171)])],[(44,[(0,-167)])],[(36,[(0,-123)]),(44,[(0,-124),(1,-123)])]] (by decide +kernel) (by decide +kernel)

theorem closed71 : Closed Entry [-4,-2,1,2,4] [(-179,-177),(-176,-165),(-164,-161),(-159,-129),(-125,-123),(-114,-110)] :=
  closeRow (addEdge (-4) Entry.r116 rfl (by decide +kernel)
    (addEdge (-2) Entry.r44 rfl (by decide +kernel)
    (addEdge 1 Entry.r16 rfl (by decide +kernel)
    (addEdge 2 Entry.r13 rfl (by decide +kernel)
    (addEdge 4 Entry.r10 rfl (by decide +kernel)
    (stop Entry [-4,-2,1,2,4]))))))
    [[(44,[(1,-177)])],[(44,[(1,-165)])],[(44,[(1,-161)])],[(44,[(1,-133),(6,-129)])],[(36,[(3,-123)]),(44,[(6,-123)])],[(44,[(4,-110)])]] (by decide +kernel) (by decide +kernel)

theorem closed72 : Closed Entry [-4,-2,1,3,4] [(-177,-176),(-175,-167),(-165,-92)] :=
  closeRow (addEdge (-4) Entry.r117 rfl (by decide +kernel)
    (addEdge (-2) Entry.r45 rfl (by decide +kernel)
    (addEdge 1 Entry.r17 rfl (by decide +kernel)
    (addEdge 3 Entry.r13 rfl (by decide +kernel)
    (addEdge 4 Entry.r12 rfl (by decide +kernel)
    (addEdge 5 Entry.r11 rfl (by decide +kernel)
    (stop Entry [-4,-2,1,3,4])))))))
    [[(44,[(0,-176)])],[(44,[(0,-167)])],[(44,[(0,-142),(2,-122),(1,-92)])]] (by decide +kernel) (by decide +kernel)

theorem closed73 : Closed Entry [-4,-2,2,3,4] [(-171,-79)] :=
  closeRow (addEdge (-4) Entry.r118 rfl (by decide +kernel)
    (addEdge (-2) Entry.r46 rfl (by decide +kernel)
    (addEdge 2 Entry.r17 rfl (by decide +kernel)
    (addEdge 3 Entry.r16 rfl (by decide +kernel)
    (addEdge 4 Entry.r15 rfl (by decide +kernel)
    (addEdge 5 Entry.r14 rfl (by decide +kernel)
    (stop Entry [-4,-2,2,3,4])))))))
    [[(44,[(0,-79)])]] (by decide +kernel) (by decide +kernel)

theorem closed74 : Closed Entry [-4,-1,0,1,2] [(-178,-149)] :=
  closeRow (addEdge (-4) Entry.r121 rfl (by decide +kernel)
    (addEdge (-1) Entry.r34 rfl (by decide +kernel)
    (addEdge 0 Entry.r24 rfl (by decide +kernel)
    (addEdge 1 Entry.r18 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,1,2])))))
    [[(34,[(0,-152),(1,-149)]),(35,[(0,-150),(1,-149)]),(44,[(0,-149)])]] (by decide +kernel) (by decide +kernel)

theorem closed75 : Closed Entry [-4,-1,0,1,3] [(-170,-164),(-162,-149)] :=
  closeRow (addEdge (-4) Entry.r123 rfl (by decide +kernel)
    (addEdge (-1) Entry.r36 rfl (by decide +kernel)
    (addEdge 0 Entry.r26 rfl (by decide +kernel)
    (addEdge 1 Entry.r20 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,1,3])))))
    [[(44,[(0,-164)])],[(31,[(0,-150),(3,-149)]),(44,[(0,-149)])]] (by decide +kernel) (by decide +kernel)

theorem closed76 : Closed Entry [-4,-1,0,1,4] [(-175,-135),(-132,-129),(-123,-94)] :=
  closeRow (addEdge (-4) Entry.r124 rfl (by decide +kernel)
    (addEdge (-1) Entry.r37 rfl (by decide +kernel)
    (addEdge 0 Entry.r27 rfl (by decide +kernel)
    (addEdge 1 Entry.r21 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,1,4])))))
    [[(38,[(0,-137),(3,-135)]),(44,[(0,-135)])],[(44,[(1,-129)])],[(34,[(3,-117),(5,-94)]),(37,[(3,-107),(5,-94)]),(40,[(3,-101),(5,-94)]),(42,[(3,-96),(5,-94)]),(44,[(3,-94)])]] (by decide +kernel) (by decide +kernel)

theorem closed77 : Closed Entry [-4,-1,0,2,3] [(-169,-153),(-152,-116),(-112,-111)] :=
  closeRow (addEdge (-4) Entry.r126 rfl (by decide +kernel)
    (addEdge (-1) Entry.r39 rfl (by decide +kernel)
    (addEdge 0 Entry.r29 rfl (by decide +kernel)
    (addEdge 2 Entry.r20 rfl (by decide +kernel)
    (addEdge 3 Entry.r18 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,2,3]))))))
    [[(44,[(1,-153)])],[(33,[(1,-116)]),(34,[(1,-117),(4,-116)]),(35,[(1,-117),(6,-116)]),(44,[(1,-119),(3,-116)])],[(34,[(8,-111)]),(36,[(4,-111)]),(37,[(6,-111)]),(44,[(3,-111)])]] (by decide +kernel) (by decide +kernel)

theorem closed78 : Closed Entry [-4,-1,0,2,4] [(-171,-153),(-152,-123),(-118,-116),(-115,-108),(-106,-99),(-98,-97)] :=
  closeRow (addEdge (-4) Entry.r127 rfl (by decide +kernel)
    (addEdge (-1) Entry.r40 rfl (by decide +kernel)
    (addEdge 0 Entry.r30 rfl (by decide +kernel)
    (addEdge 2 Entry.r21 rfl (by decide +kernel)
    (addEdge 4 Entry.r18 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,2,4]))))))
    [[(44,[(1,-153)])],[(44,[(1,-123)])],[(33,[(10,-116)]),(44,[(6,-116)])],[(31,[(7,-110),(2,-108)]),(33,[(10,-113),(2,-110),(7,-108)]),(35,[(6,-111),(10,-108)]),(44,[(6,-108)])],[(31,[(11,-99)]),(38,[(3,-99)]),(39,[(3,-100),(10,-99)]),(44,[(6,-99)])],[(36,[(3,-97)]),(40,[(10,-97)]),(44,[(6,-97)])]] (by decide +kernel) (by decide +kernel)

theorem closed79 : Closed Entry [-4,-1,0,3,4] [(-169,-93),(-92,-74)] :=
  closeRow (addEdge (-4) Entry.r128 rfl (by decide +kernel)
    (addEdge (-1) Entry.r41 rfl (by decide +kernel)
    (addEdge 0 Entry.r31 rfl (by decide +kernel)
    (addEdge 3 Entry.r21 rfl (by decide +kernel)
    (addEdge 4 Entry.r20 rfl (by decide +kernel)
    (addEdge 5 Entry.r19 rfl (by decide +kernel)
    (stop Entry [-4,-1,0,3,4])))))))
    [[(43,[(0,-94),(4,-93)]),(44,[(0,-95),(2,-93)])],[(44,[(4,-74)])]] (by decide +kernel) (by decide +kernel)

theorem closed80 : Closed Entry [-4,-1,1,2,3] [(-167,-163),(-161,-155),(-153,-115),(-114,-107),(-105,-99),(-87,-85)] :=
  closeRow (addEdge (-4) Entry.r130 rfl (by decide +kernel)
    (addEdge (-1) Entry.r43 rfl (by decide +kernel)
    (addEdge 1 Entry.r29 rfl (by decide +kernel)
    (addEdge 2 Entry.r26 rfl (by decide +kernel)
    (addEdge 3 Entry.r24 rfl (by decide +kernel)
    (addEdge 5 Entry.r22 rfl (by decide +kernel)
    (stop Entry [-4,-1,1,2,3])))))))
    [[(44,[(0,-163)])],[(44,[(0,-155)])],[(44,[(0,-115)])],[(44,[(2,-107)])],[(44,[(2,-99)])],[(32,[(6,-85)]),(38,[(1,-85)]),(44,[(2,-85)])]] (by decide +kernel) (by decide +kernel)

theorem closed81 : Closed Entry [-4,-1,1,2,4] [(-164,-161),(-160,-88),(-83,-82),(-44,-30)] :=
  closeRow (addEdge (-4) Entry.r131 rfl (by decide +kernel)
    (addEdge (-1) Entry.r44 rfl (by decide +kernel)
    (addEdge 1 Entry.r30 rfl (by decide +kernel)
    (addEdge 2 Entry.r27 rfl (by decide +kernel)
    (addEdge 4 Entry.r24 rfl (by decide +kernel)
    (addEdge 5 Entry.r23 rfl (by decide +kernel)
    (stop Entry [-4,-1,1,2,4])))))))
    [[(44,[(1,-161)])],[(36,[(1,-88)]),(44,[(1,-96),(4,-88)])],[(31,[(1,-82)]),(34,[(7,-82)]),(41,[(2,-82)]),(44,[(4,-82)])],[(37,[(10,-30)]),(40,[(8,-36),(10,-30)]),(44,[(8,-30)])]] (by decide +kernel) (by decide +kernel)

theorem closed82 : Closed Entry [-4,-1,1,3,4] [(-161,-160),(-159,-78),(-72,-71),(-60,-40)] :=
  closeRow (addEdge (-4) Entry.r132 rfl (by decide +kernel)
    (addEdge (-1) Entry.r45 rfl (by decide +kernel)
    (addEdge 1 Entry.r31 rfl (by decide +kernel)
    (addEdge 3 Entry.r27 rfl (by decide +kernel)
    (addEdge 4 Entry.r26 rfl (by decide +kernel)
    (addEdge 5 Entry.r25 rfl (by decide +kernel)
    (stop Entry [-4,-1,1,3,4])))))))
    [[(44,[(0,-160)])],[(38,[(0,-78)]),(44,[(0,-85),(2,-78)])],[(39,[(3,-71)]),(44,[(1,-71)])],[(31,[(3,-42),(4,-40)]),(44,[(3,-40)])]] (by decide +kernel) (by decide +kernel)

theorem closed83 : Closed Entry [-4,-1,2,3,4] [(-157,-61),(-28,-6),(-5,-4)] :=
  closeRow (addEdge (-4) Entry.r133 rfl (by decide +kernel)
    (addEdge (-1) Entry.r46 rfl (by decide +kernel)
    (addEdge 2 Entry.r31 rfl (by decide +kernel)
    (addEdge 3 Entry.r30 rfl (by decide +kernel)
    (addEdge 4 Entry.r29 rfl (by decide +kernel)
    (addEdge 5 Entry.r28 rfl (by decide +kernel)
    (stop Entry [-4,-1,2,3,4])))))))
    [[(44,[(0,-61)])],[(31,[(2,-10),(6,-6)]),(32,[(2,-8),(6,-6)]),(44,[(2,-6)])],[(33,[(6,-4)]),(44,[(2,-4)])]] (by decide +kernel) (by decide +kernel)

theorem closed84 : Closed Entry [-4,0,1,2,3] [(-152,-147),(-145,-139),(-137,-103),(-89,-63),(-62,-60),(-59,-57),(-55,-54)] :=
  closeRow (addEdge (-4) Entry.r135 rfl (by decide +kernel)
    (addEdge 0 Entry.r43 rfl (by decide +kernel)
    (addEdge 1 Entry.r39 rfl (by decide +kernel)
    (addEdge 2 Entry.r36 rfl (by decide +kernel)
    (addEdge 3 Entry.r34 rfl (by decide +kernel)
    (addEdge 5 Entry.r32 rfl (by decide +kernel)
    (stop Entry [-4,0,1,2,3])))))))
    [[(44,[(0,-147)])],[(44,[(0,-139)])],[(44,[(0,-103)])],[(32,[(3,-67),(2,-63)]),(40,[(3,-63)]),(44,[(2,-81),(3,-63)])],[(32,[(7,-60)]),(40,[(5,-60)]),(44,[(3,-60)])],[(31,[(6,-57)]),(33,[(7,-57)]),(42,[(5,-57)]),(44,[(3,-57)])],[(33,[(6,-54)]),(34,[(7,-54)]),(44,[(5,-54)])]] (by decide +kernel) (by decide +kernel)

theorem closed85 : Closed Entry [-4,0,1,2,4] [(-150,-32),(-31,-30),(-27,-21)] :=
  closeRow (addEdge (-4) Entry.r136 rfl (by decide +kernel)
    (addEdge 0 Entry.r44 rfl (by decide +kernel)
    (addEdge 1 Entry.r40 rfl (by decide +kernel)
    (addEdge 2 Entry.r37 rfl (by decide +kernel)
    (addEdge 4 Entry.r34 rfl (by decide +kernel)
    (addEdge 5 Entry.r33 rfl (by decide +kernel)
    (stop Entry [-4,0,1,2,4])))))))
    [[(34,[(1,-50),(7,-32)]),(36,[(1,-54),(5,-45),(7,-32)]),(38,[(1,-58),(5,-41),(7,-32)]),(39,[(1,-60),(5,-37),(7,-32)]),(40,[(1,-61),(5,-35),(7,-32)]),(41,[(1,-63),(3,-49),(5,-33),(7,-32)]),(44,[(1,-68),(3,-48),(5,-32)])],[(42,[(7,-30)]),(44,[(5,-30)])],[(44,[(7,-21)])]] (by decide +kernel) (by decide +kernel)

theorem closed86 : Closed Entry [-4,0,1,3,4] [(-148,-147),(-145,-47),(5,16),(17,19),(20,21)] :=
  closeRow (addEdge (-4) Entry.r137 rfl (by decide +kernel)
    (addEdge 0 Entry.r45 rfl (by decide +kernel)
    (addEdge 1 Entry.r41 rfl (by decide +kernel)
    (addEdge 3 Entry.r37 rfl (by decide +kernel)
    (addEdge 4 Entry.r36 rfl (by decide +kernel)
    (addEdge 5 Entry.r35 rfl (by decide +kernel)
    (stop Entry [-4,0,1,3,4])))))))
    [[(44,[(0,-147)])],[(34,[(0,-47)]),(44,[(0,-65),(1,-52),(2,-47)])],[(31,[(4,11),(6,16)]),(32,[(4,14),(6,16)]),(44,[(4,16)])],[(33,[(6,19)]),(44,[(4,19)])],[(34,[(6,21)]),(44,[(4,21)])]] (by decide +kernel) (by decide +kernel)

theorem closed87 : Closed Entry [-4,0,2,3,4] [(-142,-41),(-21,-11),(-10,-9),(6,21),(22,23)] :=
  closeRow (addEdge (-4) Entry.r138 rfl (by decide +kernel)
    (addEdge 0 Entry.r46 rfl (by decide +kernel)
    (addEdge 2 Entry.r41 rfl (by decide +kernel)
    (addEdge 3 Entry.r40 rfl (by decide +kernel)
    (addEdge 4 Entry.r39 rfl (by decide +kernel)
    (addEdge 5 Entry.r38 rfl (by decide +kernel)
    (stop Entry [-4,0,2,3,4])))))))
    [[(37,[(0,-41)]),(44,[(0,-55),(2,-41)])],[(32,[(6,-11)]),(33,[(3,-18),(6,-11)]),(34,[(3,-15),(6,-11)]),(35,[(3,-13),(6,-11)]),(44,[(3,-11)])],[(36,[(6,-9)]),(44,[(3,-9)])],[(32,[(6,9),(9,21)]),(33,[(6,14),(9,21)]),(34,[(6,17),(9,21)]),(35,[(6,19),(9,21)]),(44,[(4,10),(6,21)])],[(36,[(9,23)]),(44,[(6,23)])]] (by decide +kernel) (by decide +kernel)

theorem closed88 : Closed Entry [-4,1,2,3,4] [(-128,-41),(-40,70)] :=
  closeRow (addEdge (-4) Entry.r139 rfl (by decide +kernel)
    (addEdge 1 Entry.r46 rfl (by decide +kernel)
    (addEdge 2 Entry.r45 rfl (by decide +kernel)
    (addEdge 3 Entry.r44 rfl (by decide +kernel)
    (addEdge 4 Entry.r43 rfl (by decide +kernel)
    (addEdge 5 Entry.r42 rfl (by decide +kernel)
    (stop Entry [-4,1,2,3,4])))))))
    [[(44,[(0,-41)])],[(34,[(0,-16),(2,6),(4,31),(5,61),(8,70)]),(37,[(1,-11),(2,12),(4,38),(5,69),(8,70)]),(42,[(1,-8),(2,16),(4,43),(5,70)]),(44,[(1,-3),(2,22),(4,49),(5,70)])]] (by decide +kernel) (by decide +kernel)

theorem closed89 : Closed Entry [-3,-2,-1,0,4] [(-154,-149)] :=
  closeRow (addEdge (-3) Entry.r93 rfl (by decide +kernel)
    (addEdge (-2) Entry.r63 rfl (by decide +kernel)
    (addEdge (-1) Entry.r50 rfl (by decide +kernel)
    (addEdge 0 Entry.r47 rfl (by decide +kernel)
    (stop Entry [-3,-2,-1,0,4])))))
    [[(35,[(6,-149)]),(36,[(2,-152),(6,-149)]),(37,[(2,-150),(6,-149)]),(44,[(2,-149)])]] (by decide +kernel) (by decide +kernel)

theorem closed90 : Closed Entry [-3,-2,-1,1,4] [(-158,-137)] :=
  closeRow (addEdge (-3) Entry.r99 rfl (by decide +kernel)
    (addEdge (-2) Entry.r69 rfl (by decide +kernel)
    (addEdge (-1) Entry.r55 rfl (by decide +kernel)
    (addEdge 1 Entry.r47 rfl (by decide +kernel)
    (stop Entry [-3,-2,-1,1,4])))))
    [[(44,[(1,-140),(3,-137)])]] (by decide +kernel) (by decide +kernel)

theorem closed91 : Closed Entry [-3,-2,-1,2,3] [(-161,-155),(-153,-150),(-149,-148)] :=
  closeRow (addEdge (-3) Entry.r101 rfl (by decide +kernel)
    (addEdge (-2) Entry.r71 rfl (by decide +kernel)
    (addEdge (-1) Entry.r57 rfl (by decide +kernel)
    (stop Entry [-3,-2,-1,2,3]))))
    [[(33,[(1,-160),(8,-155)]),(44,[(1,-155)])],[(35,[(8,-150)]),(36,[(1,-151),(8,-150)]),(44,[(1,-150)])],[(32,[(11,-148)]),(37,[(8,-148)]),(44,[(1,-148)])]] (by decide +kernel) (by decide +kernel)

theorem closed92 : Closed Entry [-3,-2,-1,2,4] [(-161,-118)] :=
  closeRow (addEdge (-3) Entry.r102 rfl (by decide +kernel)
    (addEdge (-2) Entry.r72 rfl (by decide +kernel)
    (addEdge (-1) Entry.r58 rfl (by decide +kernel)
    (addEdge 2 Entry.r47 rfl (by decide +kernel)
    (stop Entry [-3,-2,-1,2,4])))))
    [[(34,[(6,-126),(2,-118)]),(44,[(1,-129),(6,-119),(2,-118)])]] (by decide +kernel) (by decide +kernel)

theorem closed93 : Closed Entry [-3,-2,-1,3,4] [(-159,-145),(-144,-130),(-129,-97)] :=
  closeRow (addEdge (-3) Entry.r103 rfl (by decide +kernel)
    (addEdge (-2) Entry.r73 rfl (by decide +kernel)
    (addEdge (-1) Entry.r59 rfl (by decide +kernel)
    (addEdge 3 Entry.r47 rfl (by decide +kernel)
    (stop Entry [-3,-2,-1,3,4])))))
    [[(44,[(0,-145)])],[(44,[(0,-130)])],[(43,[(2,-117),(3,-97)]),(44,[(2,-101),(3,-97)])]] (by decide +kernel) (by decide +kernel)

theorem closed94 : Closed Entry [-3,-2,0,1,2] [(-161,-159),(-158,-145)] :=
  closeRow (addEdge (-3) Entry.r106 rfl (by decide +kernel)
    (addEdge (-2) Entry.r76 rfl (by decide +kernel)
    (addEdge 0 Entry.r52 rfl (by decide +kernel)
    (addEdge 1 Entry.r48 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,1,2])))))
    [[(44,[(0,-159)])],[(44,[(0,-145)])]] (by decide +kernel) (by decide +kernel)

theorem closed95 : Closed Entry [-3,-2,0,1,3] [(-150,-148),(-146,-136)] :=
  closeRow (addEdge (-3) Entry.r108 rfl (by decide +kernel)
    (addEdge (-2) Entry.r78 rfl (by decide +kernel)
    (addEdge 0 Entry.r54 rfl (by decide +kernel)
    (addEdge 1 Entry.r49 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,1,3])))))
    [[(44,[(1,-148)])],[(44,[(1,-136)])]] (by decide +kernel) (by decide +kernel)

theorem closed96 : Closed Entry [-3,-2,0,1,4] [(-157,-156),(-155,-144),(-142,-118)] :=
  closeRow (addEdge (-3) Entry.r109 rfl (by decide +kernel)
    (addEdge (-2) Entry.r79 rfl (by decide +kernel)
    (addEdge 0 Entry.r55 rfl (by decide +kernel)
    (addEdge 1 Entry.r50 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,1,4])))))
    [[(44,[(0,-156)])],[(44,[(0,-144)])],[(32,[(2,-126),(1,-120),(3,-118)]),(33,[(2,-123),(1,-119),(4,-118)]),(38,[(2,-121),(1,-118)]),(44,[(0,-123),(2,-118)])]] (by decide +kernel) (by decide +kernel)

theorem closed97 : Closed Entry [-3,-2,0,2,3] [(-153,-102),(-87,-84)] :=
  closeRow (addEdge (-3) Entry.r111 rfl (by decide +kernel)
    (addEdge (-2) Entry.r81 rfl (by decide +kernel)
    (addEdge 0 Entry.r57 rfl (by decide +kernel)
    (addEdge 2 Entry.r49 rfl (by decide +kernel)
    (addEdge 3 Entry.r48 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,2,3]))))))
    [[(31,[(5,-123),(3,-102)]),(34,[(5,-121),(3,-102)]),(43,[(1,-131),(5,-116),(3,-102)]),(44,[(1,-123),(5,-105),(3,-102)])],[(38,[(7,-84)]),(41,[(8,-85),(7,-84)]),(44,[(8,-84)])]] (by decide +kernel) (by decide +kernel)

theorem closed98 : Closed Entry [-3,-2,0,2,4] [(-153,-145),(-142,-128),(-127,-107)] :=
  closeRow (addEdge (-3) Entry.r112 rfl (by decide +kernel)
    (addEdge (-2) Entry.r82 rfl (by decide +kernel)
    (addEdge 0 Entry.r58 rfl (by decide +kernel)
    (addEdge 2 Entry.r50 rfl (by decide +kernel)
    (addEdge 4 Entry.r48 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,2,4]))))))
    [[(44,[(1,-145)])],[(44,[(1,-131),(5,-128)])],[(35,[(5,-116),(2,-108),(8,-107)]),(44,[(5,-109),(2,-107)])]] (by decide +kernel) (by decide +kernel)

theorem closed99 : Closed Entry [-3,-2,0,3,4] [(-151,-139),(-138,-65)] :=
  closeRow (addEdge (-3) Entry.r113 rfl (by decide +kernel)
    (addEdge (-2) Entry.r83 rfl (by decide +kernel)
    (addEdge 0 Entry.r59 rfl (by decide +kernel)
    (addEdge 3 Entry.r50 rfl (by decide +kernel)
    (addEdge 4 Entry.r49 rfl (by decide +kernel)
    (stop Entry [-3,-2,0,3,4]))))))
    [[(44,[(0,-139)])],[(44,[(0,-77),(4,-65)])]] (by decide +kernel) (by decide +kernel)

theorem closed100 : Closed Entry [-3,-2,1,2,3] [(-149,-147),(-145,-139),(-137,-84)] :=
  closeRow (addEdge (-3) Entry.r115 rfl (by decide +kernel)
    (addEdge (-2) Entry.r85 rfl (by decide +kernel)
    (addEdge 1 Entry.r57 rfl (by decide +kernel)
    (addEdge 2 Entry.r54 rfl (by decide +kernel)
    (addEdge 3 Entry.r52 rfl (by decide +kernel)
    (addEdge 5 Entry.r51 rfl (by decide +kernel)
    (stop Entry [-3,-2,1,2,3])))))))
    [[(44,[(0,-147)])],[(44,[(0,-139)])],[(32,[(1,-86),(4,-84)]),(44,[(0,-92),(1,-84)])]] (by decide +kernel) (by decide +kernel)

theorem closed101 : Closed Entry [-3,-2,1,2,4] [(-147,-145),(-144,-96),(-93,-91),(-83,-78),(-60,-57)] :=
  closeRow (addEdge (-3) Entry.r116 rfl (by decide +kernel)
    (addEdge (-2) Entry.r86 rfl (by decide +kernel)
    (addEdge 1 Entry.r58 rfl (by decide +kernel)
    (addEdge 2 Entry.r55 rfl (by decide +kernel)
    (addEdge 4 Entry.r52 rfl (by decide +kernel)
    (stop Entry [-3,-2,1,2,4]))))))
    [[(44,[(1,-145)])],[(44,[(1,-101),(6,-96)])],[(36,[(3,-91)]),(44,[(6,-91)])],[(33,[(10,-78)]),(44,[(4,-78)])],[(44,[(7,-57)])]] (by decide +kernel) (by decide +kernel)

theorem closed102 : Closed Entry [-3,-2,1,3,4] [(-145,-144),(-143,-55),(-52,-33),(-32,-31)] :=
  closeRow (addEdge (-3) Entry.r117 rfl (by decide +kernel)
    (addEdge (-2) Entry.r87 rfl (by decide +kernel)
    (addEdge 1 Entry.r59 rfl (by decide +kernel)
    (addEdge 3 Entry.r55 rfl (by decide +kernel)
    (addEdge 4 Entry.r54 rfl (by decide +kernel)
    (addEdge 5 Entry.r53 rfl (by decide +kernel)
    (stop Entry [-3,-2,1,3,4])))))))
    [[(44,[(0,-144)])],[(44,[(0,-110),(2,-92),(1,-60),(5,-55)])],[(44,[(7,-33)])],[(31,[(8,-31)]),(44,[(7,-31)])]] (by decide +kernel) (by decide +kernel)

theorem closed103 : Closed Entry [-3,-2,2,3,4] [(-139,-33),(-20,-1)] :=
  closeRow (addEdge (-3) Entry.r118 rfl (by decide +kernel)
    (addEdge (-2) Entry.r88 rfl (by decide +kernel)
    (addEdge 2 Entry.r59 rfl (by decide +kernel)
    (addEdge 3 Entry.r58 rfl (by decide +kernel)
    (addEdge 4 Entry.r57 rfl (by decide +kernel)
    (addEdge 5 Entry.r56 rfl (by decide +kernel)
    (stop Entry [-3,-2,2,3,4])))))))
    [[(44,[(0,-47),(3,-33)])],[(44,[(4,-1)])]] (by decide +kernel) (by decide +kernel)

theorem closed104 : Closed Entry [-3,-1,0,1,2] [(-146,-120)] :=
  closeRow (addEdge (-3) Entry.r121 rfl (by decide +kernel)
    (addEdge (-1) Entry.r76 rfl (by decide +kernel)
    (addEdge 0 Entry.r66 rfl (by decide +kernel)
    (addEdge 1 Entry.r60 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,1,2])))))
    [[(44,[(0,-120)])]] (by decide +kernel) (by decide +kernel)

theorem closed105 : Closed Entry [-3,-1,0,1,3] [(-138,-132),(-130,-115)] :=
  closeRow (addEdge (-3) Entry.r123 rfl (by decide +kernel)
    (addEdge (-1) Entry.r78 rfl (by decide +kernel)
    (addEdge 0 Entry.r68 rfl (by decide +kernel)
    (addEdge 1 Entry.r62 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,1,3])))))
    [[(44,[(0,-132)])],[(35,[(0,-118),(3,-115)]),(44,[(0,-115)])]] (by decide +kernel) (by decide +kernel)

theorem closed106 : Closed Entry [-3,-1,0,1,4] [(-143,-73),(-71,-70)] :=
  closeRow (addEdge (-3) Entry.r124 rfl (by decide +kernel)
    (addEdge (-1) Entry.r79 rfl (by decide +kernel)
    (addEdge 0 Entry.r69 rfl (by decide +kernel)
    (addEdge 1 Entry.r63 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,1,4])))))
    [[(36,[(0,-105),(3,-94),(6,-73)]),(40,[(0,-104),(3,-84),(6,-73)]),(43,[(0,-103),(3,-79),(6,-73)]),(44,[(0,-103),(3,-76),(6,-73)])],[(31,[(10,-70)]),(33,[(2,-70)]),(44,[(6,-70)])]] (by decide +kernel) (by decide +kernel)

theorem closed107 : Closed Entry [-3,-1,0,2,3] [(-137,-121),(-120,-84)] :=
  closeRow (addEdge (-3) Entry.r126 rfl (by decide +kernel)
    (addEdge (-1) Entry.r81 rfl (by decide +kernel)
    (addEdge 0 Entry.r71 rfl (by decide +kernel)
    (addEdge 2 Entry.r62 rfl (by decide +kernel)
    (addEdge 3 Entry.r60 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,2,3]))))))
    [[(44,[(1,-121)])],[(33,[(1,-84)]),(36,[(1,-85),(9,-84)]),(44,[(1,-87),(3,-84)])]] (by decide +kernel) (by decide +kernel)

theorem closed108 : Closed Entry [-3,-1,0,2,4] [(-139,-121),(-120,-59)] :=
  closeRow (addEdge (-3) Entry.r127 rfl (by decide +kernel)
    (addEdge (-1) Entry.r82 rfl (by decide +kernel)
    (addEdge 0 Entry.r72 rfl (by decide +kernel)
    (addEdge 2 Entry.r63 rfl (by decide +kernel)
    (addEdge 4 Entry.r60 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,2,4]))))))
    [[(44,[(1,-121)])],[(39,[(1,-90),(6,-84),(11,-62),(8,-59)]),(44,[(1,-91),(6,-72),(11,-59)])]] (by decide +kernel) (by decide +kernel)

theorem closed109 : Closed Entry [-3,-1,0,3,4] [(-137,-50),(-48,-36)] :=
  closeRow (addEdge (-3) Entry.r128 rfl (by decide +kernel)
    (addEdge (-1) Entry.r83 rfl (by decide +kernel)
    (addEdge 0 Entry.r73 rfl (by decide +kernel)
    (addEdge 3 Entry.r63 rfl (by decide +kernel)
    (addEdge 4 Entry.r62 rfl (by decide +kernel)
    (addEdge 5 Entry.r61 rfl (by decide +kernel)
    (stop Entry [-3,-1,0,3,4])))))))
    [[(32,[(0,-50)]),(44,[(0,-63),(5,-50)])],[(35,[(3,-36)]),(40,[(5,-46),(3,-36)]),(44,[(5,-40),(3,-36)])]] (by decide +kernel) (by decide +kernel)

theorem closed110 : Closed Entry [-3,-1,1,2,3] [(-135,-131),(-129,-123),(-121,-49)] :=
  closeRow (addEdge (-3) Entry.r130 rfl (by decide +kernel)
    (addEdge (-1) Entry.r85 rfl (by decide +kernel)
    (addEdge 1 Entry.r71 rfl (by decide +kernel)
    (addEdge 2 Entry.r68 rfl (by decide +kernel)
    (addEdge 3 Entry.r66 rfl (by decide +kernel)
    (addEdge 5 Entry.r64 rfl (by decide +kernel)
    (stop Entry [-3,-1,1,2,3])))))))
    [[(44,[(0,-131)])],[(44,[(0,-123)])],[(35,[(0,-79),(2,-54),(1,-49)]),(38,[(0,-81),(2,-51),(8,-49)]),(44,[(0,-83),(2,-49)])]] (by decide +kernel) (by decide +kernel)

theorem closed111 : Closed Entry [-3,-1,1,2,4] [(-132,-129),(-128,-58),(-56,-53),(-43,-9)] :=
  closeRow (addEdge (-3) Entry.r131 rfl (by decide +kernel)
    (addEdge (-1) Entry.r86 rfl (by decide +kernel)
    (addEdge 1 Entry.r72 rfl (by decide +kernel)
    (addEdge 2 Entry.r69 rfl (by decide +kernel)
    (addEdge 4 Entry.r66 rfl (by decide +kernel)
    (addEdge 5 Entry.r65 rfl (by decide +kernel)
    (stop Entry [-3,-1,1,2,4])))))))
    [[(44,[(1,-129)])],[(37,[(1,-58)]),(44,[(1,-64),(4,-58)])],[(37,[(10,-53)]),(44,[(2,-53)])],[(36,[(10,-30),(12,-9)]),(40,[(10,-20),(12,-9)]),(43,[(10,-14),(12,-9)]),(44,[(10,-11),(12,-9)])]] (by decide +kernel) (by decide +kernel)

theorem closed112 : Closed Entry [-3,-1,1,3,4] [(-129,-128),(-127,-52),(-47,-18),(19,23)] :=
  closeRow (addEdge (-3) Entry.r132 rfl (by decide +kernel)
    (addEdge (-1) Entry.r87 rfl (by decide +kernel)
    (addEdge 1 Entry.r73 rfl (by decide +kernel)
    (addEdge 3 Entry.r69 rfl (by decide +kernel)
    (addEdge 4 Entry.r68 rfl (by decide +kernel)
    (addEdge 5 Entry.r67 rfl (by decide +kernel)
    (stop Entry [-3,-1,1,3,4])))))))
    [[(44,[(0,-128)])],[(43,[(0,-52)]),(44,[(0,-53),(2,-52)])],[(32,[(7,-21),(1,-18)]),(43,[(7,-18)]),(44,[(1,-39),(7,-18)])],[(44,[(9,23)])]] (by decide +kernel) (by decide +kernel)

theorem closed113 : Closed Entry [-3,-1,2,3,4] [(-125,42)] :=
  closeRow (addEdge (-3) Entry.r133 rfl (by decide +kernel)
    (addEdge (-1) Entry.r88 rfl (by decide +kernel)
    (addEdge 2 Entry.r73 rfl (by decide +kernel)
    (addEdge 3 Entry.r72 rfl (by decide +kernel)
    (addEdge 4 Entry.r71 rfl (by decide +kernel)
    (addEdge 5 Entry.r70 rfl (by decide +kernel)
    (stop Entry [-3,-1,2,3,4])))))))
    [[(33,[(0,-7),(3,11),(6,34),(10,42)]),(36,[(0,-14),(3,16),(6,40),(10,42)]),(43,[(0,-28),(2,0),(3,20),(6,42)]),(44,[(0,-29),(2,-1),(3,27),(6,42)])]] (by decide +kernel) (by decide +kernel)

theorem closed114 : Closed Entry [-3,0,1,2,3] [(-120,-115),(-113,-107),(-105,-71),(-68,-18),(-17,-15)] :=
  closeRow (addEdge (-3) Entry.r135 rfl (by decide +kernel)
    (addEdge 0 Entry.r85 rfl (by decide +kernel)
    (addEdge 1 Entry.r81 rfl (by decide +kernel)
    (addEdge 2 Entry.r78 rfl (by decide +kernel)
    (addEdge 3 Entry.r76 rfl (by decide +kernel)
    (addEdge 5 Entry.r74 rfl (by decide +kernel)
    (stop Entry [-3,0,1,2,3])))))))
    [[(44,[(0,-115)])],[(44,[(0,-107)])],[(44,[(0,-71)])],[(35,[(3,-22),(11,-18)]),(36,[(3,-19),(11,-18)]),(44,[(3,-18)])],[(31,[(5,-15)]),(33,[(11,-16),(5,-15)]),(37,[(11,-15)]),(38,[(7,-16),(11,-15)]),(44,[(7,-15)])]] (by decide +kernel) (by decide +kernel)

theorem closed115 : Closed Entry [-3,0,1,2,4] [(-118,9)] :=
  closeRow (addEdge (-3) Entry.r136 rfl (by decide +kernel)
    (addEdge 0 Entry.r86 rfl (by decide +kernel)
    (addEdge 1 Entry.r82 rfl (by decide +kernel)
    (addEdge 2 Entry.r79 rfl (by decide +kernel)
    (addEdge 4 Entry.r76 rfl (by decide +kernel)
    (addEdge 5 Entry.r75 rfl (by decide +kernel)
    (stop Entry [-3,0,1,2,4])))))))
    [[(35,[(1,-20),(11,2),(10,5),(4,9)]),(43,[(1,-34),(8,-13),(11,9)]),(44,[(1,-36),(8,-5),(11,9)])]] (by decide +kernel) (by decide +kernel)

theorem closed116 : Closed Entry [-3,0,1,3,4] [(-116,-115),(-113,-7),(-6,-5),(4,9),(20,41)] :=
  closeRow (addEdge (-3) Entry.r137 rfl (by decide +kernel)
    (addEdge 0 Entry.r87 rfl (by decide +kernel)
    (addEdge 1 Entry.r83 rfl (by decide +kernel)
    (addEdge 3 Entry.r79 rfl (by decide +kernel)
    (addEdge 4 Entry.r78 rfl (by decide +kernel)
    (addEdge 5 Entry.r77 rfl (by decide +kernel)
    (stop Entry [-3,0,1,3,4])))))))
    [[(44,[(0,-115)])],[(32,[(0,-10),(2,-8),(9,-7)]),(44,[(0,-33),(6,-7)])],[(33,[(9,-5)]),(44,[(6,-5)])],[(44,[(4,9)])],[(32,[(9,34),(12,41)]),(33,[(9,37),(12,41)]),(34,[(9,39),(12,41)]),(44,[(9,41)])]] (by decide +kernel) (by decide +kernel)

theorem closed117 : Closed Entry [-3,0,2,3,4] [(-110,-20),(-18,81)] :=
  closeRow (addEdge (-3) Entry.r138 rfl (by decide +kernel)
    (addEdge 0 Entry.r88 rfl (by decide +kernel)
    (addEdge 2 Entry.r83 rfl (by decide +kernel)
    (addEdge 3 Entry.r82 rfl (by decide +kernel)
    (addEdge 4 Entry.r81 rfl (by decide +kernel)
    (addEdge 5 Entry.r80 rfl (by decide +kernel)
    (stop Entry [-3,0,2,3,4])))))))
    [[(42,[(0,-20)]),(44,[(0,-23),(2,-20)])],[(33,[(3,42),(12,69),(17,81)]),(35,[(3,40),(12,74),(17,81)]),(36,[(3,38),(8,51),(12,77),(17,81)]),(37,[(3,37),(8,52),(12,79),(17,81)]),(38,[(3,36),(8,53),(12,80),(17,81)]),(44,[(3,31),(8,54),(5,60),(12,81)])]] (by decide +kernel) (by decide +kernel)

theorem closed118 : Closed Entry [-3,1,2,3,4] [(-96,109),(116,117)] :=
  closeRow (addEdge (-3) Entry.r139 rfl (by decide +kernel)
    (addEdge 1 Entry.r88 rfl (by decide +kernel)
    (addEdge 2 Entry.r87 rfl (by decide +kernel)
    (addEdge 3 Entry.r86 rfl (by decide +kernel)
    (addEdge 4 Entry.r85 rfl (by decide +kernel)
    (addEdge 5 Entry.r84 rfl (by decide +kernel)
    (stop Entry [-3,1,2,3,4])))))))
    [[(32,[(0,24),(2,75),(13,106),(19,109)]),(34,[(0,16),(2,73),(13,108),(19,109)]),(44,[(0,-9),(1,7),(3,39),(9,68),(13,109)])],[(40,[(19,117)]),(44,[(15,117)])]] (by decide +kernel) (by decide +kernel)

theorem closed119 : Closed Entry [-2,-1,0,1,2] [(-114,-79)] :=
  closeRow (addEdge (-2) Entry.r121 rfl (by decide +kernel)
    (addEdge (-1) Entry.r106 rfl (by decide +kernel)
    (addEdge 0 Entry.r96 rfl (by decide +kernel)
    (addEdge 1 Entry.r90 rfl (by decide +kernel)
    (addEdge 2 Entry.r89 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,1,2]))))))
    [[(35,[(0,-88),(1,-81),(5,-79)]),(44,[(0,-85),(1,-79)])]] (by decide +kernel) (by decide +kernel)

theorem closed120 : Closed Entry [-2,-1,0,1,3] [(-106,-100),(-98,-83),(-82,-72),(-71,-70),(-68,-67)] :=
  closeRow (addEdge (-2) Entry.r123 rfl (by decide +kernel)
    (addEdge (-1) Entry.r108 rfl (by decide +kernel)
    (addEdge 0 Entry.r98 rfl (by decide +kernel)
    (addEdge 1 Entry.r92 rfl (by decide +kernel)
    (addEdge 3 Entry.r89 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,1,3]))))))
    [[(44,[(0,-100)])],[(44,[(0,-86),(3,-83)])],[(44,[(3,-72)])],[(31,[(7,-70)]),(35,[(6,-70)]),(44,[(3,-70)])],[(32,[(7,-67)]),(37,[(6,-67)]),(44,[(3,-67)])]] (by decide +kernel) (by decide +kernel)

theorem closed121 : Closed Entry [-2,-1,0,1,4] [(-111,-36)] :=
  closeRow (addEdge (-2) Entry.r124 rfl (by decide +kernel)
    (addEdge (-1) Entry.r109 rfl (by decide +kernel)
    (addEdge 0 Entry.r99 rfl (by decide +kernel)
    (addEdge 1 Entry.r93 rfl (by decide +kernel)
    (addEdge 4 Entry.r89 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,1,4]))))))
    [[(33,[(3,-66),(6,-44),(9,-36)]),(35,[(0,-72),(6,-40),(9,-36)]),(36,[(0,-72),(6,-38),(9,-36)]),(37,[(0,-72),(6,-37),(9,-36)]),(44,[(0,-72),(3,-60),(6,-36)])]] (by decide +kernel) (by decide +kernel)

theorem closed122 : Closed Entry [-2,-1,0,2,3] [(-105,-38)] :=
  closeRow (addEdge (-2) Entry.r126 rfl (by decide +kernel)
    (addEdge (-1) Entry.r111 rfl (by decide +kernel)
    (addEdge 0 Entry.r101 rfl (by decide +kernel)
    (addEdge 2 Entry.r92 rfl (by decide +kernel)
    (addEdge 3 Entry.r90 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,2,3]))))))
    [[(39,[(1,-54),(5,-38)]),(44,[(1,-55),(7,-50),(5,-38)])]] (by decide +kernel) (by decide +kernel)

theorem closed123 : Closed Entry [-2,-1,0,2,4] [(-107,-32),(-23,-22)] :=
  closeRow (addEdge (-2) Entry.r127 rfl (by decide +kernel)
    (addEdge (-1) Entry.r112 rfl (by decide +kernel)
    (addEdge 0 Entry.r102 rfl (by decide +kernel)
    (addEdge 2 Entry.r93 rfl (by decide +kernel)
    (addEdge 4 Entry.r90 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,2,4]))))))
    [[(35,[(1,-57),(10,-37),(3,-32)]),(44,[(1,-59),(10,-32)])],[(44,[(11,-22)])]] (by decide +kernel) (by decide +kernel)

theorem closed124 : Closed Entry [-2,-1,0,3,4] [(-105,-13),(-9,-1),(38,43)] :=
  closeRow (addEdge (-2) Entry.r128 rfl (by decide +kernel)
    (addEdge (-1) Entry.r113 rfl (by decide +kernel)
    (addEdge 0 Entry.r103 rfl (by decide +kernel)
    (addEdge 3 Entry.r93 rfl (by decide +kernel)
    (addEdge 4 Entry.r92 rfl (by decide +kernel)
    (addEdge 5 Entry.r91 rfl (by decide +kernel)
    (stop Entry [-2,-1,0,3,4])))))))
    [[(44,[(0,-31),(2,-13)])],[(44,[(4,-1)])],[(35,[(8,43)]),(36,[(7,40),(8,43)]),(37,[(7,42),(8,43)]),(44,[(7,43)])]] (by decide +kernel) (by decide +kernel)

theorem closed125 : Closed Entry [-2,-1,1,2,3] [(-103,-99),(-97,-91),(-89,-34),(-33,-27),(-24,-20)] :=
  closeRow (addEdge (-2) Entry.r130 rfl (by decide +kernel)
    (addEdge (-1) Entry.r115 rfl (by decide +kernel)
    (addEdge 1 Entry.r101 rfl (by decide +kernel)
    (addEdge 2 Entry.r98 rfl (by decide +kernel)
    (addEdge 3 Entry.r96 rfl (by decide +kernel)
    (addEdge 5 Entry.r94 rfl (by decide +kernel)
    (stop Entry [-2,-1,1,2,3])))))))
    [[(44,[(0,-99)])],[(44,[(0,-91)])],[(44,[(0,-51),(2,-34)])],[(36,[(2,-27)]),(44,[(4,-27)])],[(32,[(9,-22),(1,-20)]),(37,[(1,-20)]),(44,[(4,-20)])]] (by decide +kernel) (by decide +kernel)

theorem closed126 : Closed Entry [-2,-1,1,2,4] [(-100,-97),(-96,20)] :=
  closeRow (addEdge (-2) Entry.r131 rfl (by decide +kernel)
    (addEdge (-1) Entry.r116 rfl (by decide +kernel)
    (addEdge 1 Entry.r102 rfl (by decide +kernel)
    (addEdge 2 Entry.r99 rfl (by decide +kernel)
    (addEdge 4 Entry.r96 rfl (by decide +kernel)
    (addEdge 5 Entry.r95 rfl (by decide +kernel)
    (stop Entry [-2,-1,1,2,4])))))))
    [[(44,[(1,-97)])],[(40,[(1,-28),(9,-5),(13,20)]),(44,[(1,-32),(9,4),(13,20)])]] (by decide +kernel) (by decide +kernel)

theorem closed127 : Closed Entry [-2,-1,1,3,4] [(-97,-96),(-95,13),(23,31),(34,56),(91,92)] :=
  closeRow (addEdge (-2) Entry.r132 rfl (by decide +kernel)
    (addEdge (-1) Entry.r117 rfl (by decide +kernel)
    (addEdge 1 Entry.r103 rfl (by decide +kernel)
    (addEdge 3 Entry.r99 rfl (by decide +kernel)
    (addEdge 4 Entry.r98 rfl (by decide +kernel)
    (addEdge 5 Entry.r97 rfl (by decide +kernel)
    (stop Entry [-2,-1,1,3,4])))))))
    [[(44,[(0,-96)])],[(36,[(0,-11),(3,13)]),(44,[(0,-21),(4,13)])],[(44,[(5,31)])],[(33,[(7,52),(10,56)]),(44,[(7,56)])],[(44,[(11,92)])]] (by decide +kernel) (by decide +kernel)

theorem closed128 : Closed Entry [-2,-1,2,3,4] [(-93,74),(98,104)] :=
  closeRow (addEdge (-2) Entry.r133 rfl (by decide +kernel)
    (addEdge (-1) Entry.r118 rfl (by decide +kernel)
    (addEdge 2 Entry.r103 rfl (by decide +kernel)
    (addEdge 3 Entry.r102 rfl (by decide +kernel)
    (addEdge 4 Entry.r101 rfl (by decide +kernel)
    (addEdge 5 Entry.r100 rfl (by decide +kernel)
    (stop Entry [-2,-1,2,3,4])))))))
    [[(32,[(0,28),(6,59),(10,64),(7,74)]),(37,[(0,16),(3,43),(6,61),(10,68),(7,74)]),(44,[(0,3),(3,46),(6,66),(10,74)])],[(44,[(16,104)])]] (by decide +kernel) (by decide +kernel)

theorem closed129 : Closed Entry [-2,0,1,2,3] [(-88,-83),(-81,-75),(-73,4),(10,47)] :=
  closeRow (addEdge (-2) Entry.r135 rfl (by decide +kernel)
    (addEdge 0 Entry.r115 rfl (by decide +kernel)
    (addEdge 1 Entry.r111 rfl (by decide +kernel)
    (addEdge 2 Entry.r108 rfl (by decide +kernel)
    (addEdge 3 Entry.r106 rfl (by decide +kernel)
    (addEdge 5 Entry.r104 rfl (by decide +kernel)
    (stop Entry [-2,0,1,2,3])))))))
    [[(44,[(0,-83)])],[(44,[(0,-75)])],[(44,[(0,-39),(3,4)])],[(40,[(9,24),(7,26),(10,47)]),(44,[(9,34),(10,47)])]] (by decide +kernel) (by decide +kernel)

theorem closed130 : Closed Entry [-2,0,1,2,4] [(-86,30),(63,83)] :=
  closeRow (addEdge (-2) Entry.r136 rfl (by decide +kernel)
    (addEdge 0 Entry.r116 rfl (by decide +kernel)
    (addEdge 1 Entry.r112 rfl (by decide +kernel)
    (addEdge 2 Entry.r109 rfl (by decide +kernel)
    (addEdge 4 Entry.r106 rfl (by decide +kernel)
    (addEdge 5 Entry.r105 rfl (by decide +kernel)
    (stop Entry [-2,0,1,2,4])))))))
    [[(42,[(1,-1),(11,30)]),(44,[(1,-4),(8,7),(11,30)])],[(32,[(13,79),(16,83)]),(33,[(13,82),(16,83)]),(44,[(13,83)])]] (by decide +kernel) (by decide +kernel)

theorem closed131 : Closed Entry [-2,0,1,3,4] [(-84,-83),(-81,72),(74,95)] :=
  closeRow (addEdge (-2) Entry.r137 rfl (by decide +kernel)
    (addEdge 0 Entry.r117 rfl (by decide +kernel)
    (addEdge 1 Entry.r113 rfl (by decide +kernel)
    (addEdge 3 Entry.r109 rfl (by decide +kernel)
    (addEdge 4 Entry.r108 rfl (by decide +kernel)
    (addEdge 5 Entry.r107 rfl (by decide +kernel)
    (stop Entry [-2,0,1,3,4])))))))
    [[(44,[(0,-83)])],[(36,[(0,13),(3,55),(4,62),(7,72)]),(40,[(0,5),(3,53),(4,68),(7,72)]),(42,[(0,2),(3,52),(4,71),(7,72)]),(44,[(0,-1),(3,51),(4,72)])],[(33,[(7,88),(9,95)]),(35,[(7,92),(9,95)]),(36,[(7,94),(9,95)]),(44,[(7,95)])]] (by decide +kernel) (by decide +kernel)

theorem closed132 : Closed Entry [-2,0,2,3,4] [(-78,96),(105,127)] :=
  closeRow (addEdge (-2) Entry.r138 rfl (by decide +kernel)
    (addEdge 0 Entry.r118 rfl (by decide +kernel)
    (addEdge 2 Entry.r113 rfl (by decide +kernel)
    (addEdge 3 Entry.r112 rfl (by decide +kernel)
    (addEdge 4 Entry.r111 rfl (by decide +kernel)
    (addEdge 5 Entry.r110 rfl (by decide +kernel)
    (stop Entry [-2,0,2,3,4])))))))
    [[(34,[(0,31),(4,88),(10,89),(15,96)]),(36,[(0,26),(4,87),(10,93),(15,96)]),(37,[(0,23),(4,86),(10,95),(15,96)]),(44,[(0,9),(4,83),(10,96)])],[(44,[(15,127)])]] (by decide +kernel) (by decide +kernel)

theorem closed133 : Closed Entry [-2,1,2,3,4] [(-64,148)] :=
  closeRow (addEdge (-2) Entry.r139 rfl (by decide +kernel)
    (addEdge 1 Entry.r118 rfl (by decide +kernel)
    (addEdge 2 Entry.r117 rfl (by decide +kernel)
    (addEdge 3 Entry.r116 rfl (by decide +kernel)
    (addEdge 4 Entry.r115 rfl (by decide +kernel)
    (addEdge 5 Entry.r114 rfl (by decide +kernel)
    (stop Entry [-2,1,2,3,4])))))))
    [[(44,[(0,23),(1,81),(10,132),(14,148)])]] (by decide +kernel) (by decide +kernel)

theorem closed134 : Closed Entry [-1,0,1,2,3] [(-56,-51),(-49,-43),(-41,72)] :=
  closeRow (addEdge (-1) Entry.r135 rfl (by decide +kernel)
    (addEdge 0 Entry.r130 rfl (by decide +kernel)
    (addEdge 1 Entry.r126 rfl (by decide +kernel)
    (addEdge 2 Entry.r123 rfl (by decide +kernel)
    (addEdge 3 Entry.r121 rfl (by decide +kernel)
    (addEdge 5 Entry.r119 rfl (by decide +kernel)
    (stop Entry [-1,0,1,2,3])))))))
    [[(44,[(0,-51)])],[(44,[(0,-43)])],[(41,[(3,14),(7,42),(9,72)]),(44,[(0,-7),(6,41),(7,48),(9,72)])]] (by decide +kernel) (by decide +kernel)

theorem closed135 : Closed Entry [-1,0,1,2,4] [(-54,57),(60,63),(78,104)] :=
  closeRow (addEdge (-1) Entry.r136 rfl (by decide +kernel)
    (addEdge 0 Entry.r131 rfl (by decide +kernel)
    (addEdge 1 Entry.r127 rfl (by decide +kernel)
    (addEdge 2 Entry.r124 rfl (by decide +kernel)
    (addEdge 4 Entry.r121 rfl (by decide +kernel)
    (addEdge 5 Entry.r120 rfl (by decide +kernel)
    (stop Entry [-1,0,1,2,4])))))))
    [[(44,[(1,28),(10,55),(8,57)])],[(44,[(11,63)])],[(44,[(13,104)])]] (by decide +kernel) (by decide +kernel)

theorem closed136 : Closed Entry [-1,0,1,3,4] [(-52,-51),(-49,134)] :=
  closeRow (addEdge (-1) Entry.r137 rfl (by decide +kernel)
    (addEdge 0 Entry.r132 rfl (by decide +kernel)
    (addEdge 1 Entry.r128 rfl (by decide +kernel)
    (addEdge 3 Entry.r124 rfl (by decide +kernel)
    (addEdge 4 Entry.r123 rfl (by decide +kernel)
    (addEdge 5 Entry.r122 rfl (by decide +kernel)
    (stop Entry [-1,0,1,3,4])))))))
    [[(44,[(0,-51)])],[(38,[(0,41),(5,87),(8,106),(10,134)]),(42,[(0,34),(3,67),(5,89),(8,111),(10,134)]),(43,[(0,32),(3,66),(5,89),(8,112),(10,134)]),(44,[(0,31),(3,65),(5,89),(8,113),(10,134)])]] (by decide +kernel) (by decide +kernel)

theorem closed137 : Closed Entry [-1,0,2,3,4] [(-46,139)] :=
  closeRow (addEdge (-1) Entry.r138 rfl (by decide +kernel)
    (addEdge 0 Entry.r133 rfl (by decide +kernel)
    (addEdge 2 Entry.r128 rfl (by decide +kernel)
    (addEdge 3 Entry.r127 rfl (by decide +kernel)
    (addEdge 4 Entry.r126 rfl (by decide +kernel)
    (addEdge 5 Entry.r125 rfl (by decide +kernel)
    (stop Entry [-1,0,2,3,4])))))))
    [[(36,[(0,58),(3,105),(11,139)]),(44,[(0,41),(3,97),(11,137),(14,139)])]] (by decide +kernel) (by decide +kernel)

theorem closed138 : Closed Entry [-1,1,2,3,4] [(-32,162),(167,181)] :=
  closeRow (addEdge (-1) Entry.r139 rfl (by decide +kernel)
    (addEdge 1 Entry.r133 rfl (by decide +kernel)
    (addEdge 2 Entry.r132 rfl (by decide +kernel)
    (addEdge 3 Entry.r131 rfl (by decide +kernel)
    (addEdge 4 Entry.r130 rfl (by decide +kernel)
    (addEdge 5 Entry.r129 rfl (by decide +kernel)
    (stop Entry [-1,1,2,3,4])))))))
    [[(40,[(0,64),(5,132),(11,162)]),(44,[(0,55),(2,107),(7,141),(11,161),(8,162)])],[(44,[(12,181)])]] (by decide +kernel) (by decide +kernel)

theorem closed139 : Closed Entry [0,1,2,3,4] [(0,192)] :=
  closeRow (addEdge 0 Entry.r139 rfl (by decide +kernel)
    (addEdge 1 Entry.r138 rfl (by decide +kernel)
    (addEdge 2 Entry.r137 rfl (by decide +kernel)
    (addEdge 3 Entry.r136 rfl (by decide +kernel)
    (addEdge 4 Entry.r135 rfl (by decide +kernel)
    (addEdge 5 Entry.r134 rfl (by decide +kernel)
    (stop Entry [0,1,2,3,4])))))))
    [[(44,[(0,87),(5,156),(11,192)])]] (by decide +kernel) (by decide +kernel)

theorem closed : ∀ s cs, Entry s cs → Closed Entry s cs := by
  intro s cs row
  cases row with
  | r0 => exact closed0
  | r1 => exact closed1
  | r2 => exact closed2
  | r3 => exact closed3
  | r4 => exact closed4
  | r5 => exact closed5
  | r6 => exact closed6
  | r7 => exact closed7
  | r8 => exact closed8
  | r9 => exact closed9
  | r10 => exact closed10
  | r11 => exact closed11
  | r12 => exact closed12
  | r13 => exact closed13
  | r14 => exact closed14
  | r15 => exact closed15
  | r16 => exact closed16
  | r17 => exact closed17
  | r18 => exact closed18
  | r19 => exact closed19
  | r20 => exact closed20
  | r21 => exact closed21
  | r22 => exact closed22
  | r23 => exact closed23
  | r24 => exact closed24
  | r25 => exact closed25
  | r26 => exact closed26
  | r27 => exact closed27
  | r28 => exact closed28
  | r29 => exact closed29
  | r30 => exact closed30
  | r31 => exact closed31
  | r32 => exact closed32
  | r33 => exact closed33
  | r34 => exact closed34
  | r35 => exact closed35
  | r36 => exact closed36
  | r37 => exact closed37
  | r38 => exact closed38
  | r39 => exact closed39
  | r40 => exact closed40
  | r41 => exact closed41
  | r42 => exact closed42
  | r43 => exact closed43
  | r44 => exact closed44
  | r45 => exact closed45
  | r46 => exact closed46
  | r47 => exact closed47
  | r48 => exact closed48
  | r49 => exact closed49
  | r50 => exact closed50
  | r51 => exact closed51
  | r52 => exact closed52
  | r53 => exact closed53
  | r54 => exact closed54
  | r55 => exact closed55
  | r56 => exact closed56
  | r57 => exact closed57
  | r58 => exact closed58
  | r59 => exact closed59
  | r60 => exact closed60
  | r61 => exact closed61
  | r62 => exact closed62
  | r63 => exact closed63
  | r64 => exact closed64
  | r65 => exact closed65
  | r66 => exact closed66
  | r67 => exact closed67
  | r68 => exact closed68
  | r69 => exact closed69
  | r70 => exact closed70
  | r71 => exact closed71
  | r72 => exact closed72
  | r73 => exact closed73
  | r74 => exact closed74
  | r75 => exact closed75
  | r76 => exact closed76
  | r77 => exact closed77
  | r78 => exact closed78
  | r79 => exact closed79
  | r80 => exact closed80
  | r81 => exact closed81
  | r82 => exact closed82
  | r83 => exact closed83
  | r84 => exact closed84
  | r85 => exact closed85
  | r86 => exact closed86
  | r87 => exact closed87
  | r88 => exact closed88
  | r89 => exact closed89
  | r90 => exact closed90
  | r91 => exact closed91
  | r92 => exact closed92
  | r93 => exact closed93
  | r94 => exact closed94
  | r95 => exact closed95
  | r96 => exact closed96
  | r97 => exact closed97
  | r98 => exact closed98
  | r99 => exact closed99
  | r100 => exact closed100
  | r101 => exact closed101
  | r102 => exact closed102
  | r103 => exact closed103
  | r104 => exact closed104
  | r105 => exact closed105
  | r106 => exact closed106
  | r107 => exact closed107
  | r108 => exact closed108
  | r109 => exact closed109
  | r110 => exact closed110
  | r111 => exact closed111
  | r112 => exact closed112
  | r113 => exact closed113
  | r114 => exact closed114
  | r115 => exact closed115
  | r116 => exact closed116
  | r117 => exact closed117
  | r118 => exact closed118
  | r119 => exact closed119
  | r120 => exact closed120
  | r121 => exact closed121
  | r122 => exact closed122
  | r123 => exact closed123
  | r124 => exact closed124
  | r125 => exact closed125
  | r126 => exact closed126
  | r127 => exact closed127
  | r128 => exact closed128
  | r129 => exact closed129
  | r130 => exact closed130
  | r131 => exact closed131
  | r132 => exact closed132
  | r133 => exact closed133
  | r134 => exact closed134
  | r135 => exact closed135
  | r136 => exact closed136
  | r137 => exact closed137
  | r138 => exact closed138
  | r139 => exact closed139

end A403329Cofinite.C
