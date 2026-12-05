module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertYZPart20

/-!
# Auxiliary Certificate Subtrees (Part 21) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1008 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-11), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (6, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1009 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-9), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1010 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, 1, (-1)⟩),
    (2, .pos ⟨(-10), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1012 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-12), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (8, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1014 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (3, .nonneg ⟨5, 1, (-1)⟩), (2, .pos ⟨(-8), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1019 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (6, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1071 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-11), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1072 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-9), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1073 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, 1, (-1)⟩),
    (2, .pos ⟨(-10), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1074 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-12), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (9, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1075 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, 1, (-1)⟩),
    (2, .pos ⟨(-8), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1076 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-3), 2, (-1)⟩),
    (1, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1077 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1078 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-11), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .nonneg ⟨7, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1079 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-1)⟩), (1, .pos ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1080 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 1, (-1)⟩), (1, .pos ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1081 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, 1, (-1)⟩), (1, .pos ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1082 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-5), (-1), 1⟩), (1, .pos ⟨7, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1083 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-6), 2, (-1)⟩), (5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (1, .nonneg ⟨7, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1084 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, 0, (-1)⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1085 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨7, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1086 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨5, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1087 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨6, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1088 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (2, .nonneg ⟨11, 0, (-1)⟩), (3, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1089 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨1, 0, 0⟩), (2, .pos ⟨6, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1090 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨(-3), (-1), 1⟩), (2, .nonneg ⟨9, 0, (-1)⟩),
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1091 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨1, 0, 0⟩), (2, .pos ⟨5, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1092 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨10, 0, (-1)⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (2, .pos ⟨(-3), (-1), 1⟩),
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1093 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨7, (-1), 0⟩),
    (3, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1094 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨12, 0, (-1)⟩),
    (5, .pos ⟨(-5), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1095 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (2, .nonneg ⟨4, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1096 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, 0, (-1)⟩), (1, .pos ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1097 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (1, .pos ⟨7, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1098 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (1, .nonneg ⟨7, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1099 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1100 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (2, .pos ⟨4, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1101 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-7), (-1), 1⟩), (2, .nonneg ⟨11, 0, (-1)⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1102 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨9, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1103 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), (-1), 1⟩), (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨10, 0, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n82_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk741
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk517
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1007, yz_fk37, yz_fk49, yz_fk744
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1008
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1009
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1010
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk1012
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1013, yz_fk199, yz_fk1014
          ],
        yz_eP 0 [yz_fk755], yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1016],
        yz_eP 0 [yz_fk1016], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1017],
        yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk980], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk773],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1019], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n82 : BndCert :=
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n82_leaf1
  yz_n81)

/-- Defining equation for `yz_n82`. -/
lemma yz_n82_def : yz_n82 =
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n82_leaf1
  yz_n81) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n83_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk1007, yz_fk37, yz_fk49, yz_fk922
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1071
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1072
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk1073
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk1074
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1013, yz_fk199, yz_fk1075
          ],
        yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970],
        yz_eP 0 [yz_fk463], yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eN (-1), yz_eP 0 [yz_fk973],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk463], yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eP 0 [yz_fk973],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk1016], yz_eP 0 [yz_fk1016], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1017], yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk1076], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk980],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk942], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1018],
        yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk778], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1077], yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n83 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n82
  yz_n83_leaf2)

/-- Defining equation for `yz_n83`. -/
lemma yz_n83_def : yz_n83 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n82
  yz_n83_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n84 : BndCert :=
  (.branch (.pos ⟨0, (-5), 3⟩)
    yz_n77
    yz_n83)

/-- Defining equation for `yz_n84`. -/
lemma yz_n84_def : yz_n84 =
  (.branch (.pos ⟨0, (-5), 3⟩)
    yz_n77
    yz_n83) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n85_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk947, yz_fk40, yz_fk49, yz_fk948
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk947, yz_fk40, yz_fk49, yz_fk948
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk1078
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1079
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk969], yz_eN (-1), yz_eP 0 [yz_fk970],
        yz_eP 0 [yz_fk971], yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eN (-1), yz_eP 0 [yz_fk973],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1080], yz_eP 0 [yz_fk971], yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1081],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1080],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk1082], yz_eP 0 [yz_fk1082], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eN (-1), yz_eP 0 [yz_fk980], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk980], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk997],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983],
        yz_eP 0 [yz_fk983], yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1080], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1083], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1084]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n85_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk1085, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk1086, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1079
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk1087, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1011, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1015],
        yz_eP 0 [yz_fk1015], yz_eP 0 [yz_fk969], yz_eN (-1),
        yz_eP 0 [yz_fk970], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk969],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1081],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1080],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk1082], yz_eP 0 [yz_fk1082], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1017], yz_eP 0 [yz_fk1017], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1088], yz_eP 0 [yz_fk978], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk1089], yz_eP 0 [yz_fk1089],
        yz_eP 0 [yz_fk980], yz_eN (-1), yz_eP 0 [yz_fk1090],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1018], yz_eP 0 [yz_fk1018],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1),
        yz_eP 0 [yz_fk1080], yz_eN (-1), yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983],
        yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eP 0 [yz_fk1091],
        yz_eP 0 [yz_fk1091], yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk1092], yz_eP 0 [yz_fk778], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1093], yz_eP 0 [yz_fk1093],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1094], yz_eP 0 [yz_fk1084]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n85 : BndCert :=
  (.branch (.pos ⟨0, (-5), 3⟩)
  yz_n85_leaf1
  yz_n85_leaf2)

/-- Defining equation for `yz_n85`. -/
lemma yz_n85_def : yz_n85 =
  (.branch (.pos ⟨0, (-5), 3⟩)
  yz_n85_leaf1
  yz_n85_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n86_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1079
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk1095, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk1096, yz_fk199, yz_fk1097
          ],
        yz_e0, yz_eN (-1), yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk969],
        yz_eN (-1), yz_eP 0 [yz_fk970], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1),
        yz_eP 0 [yz_fk1098], yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk969], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eP 0 [yz_fk1099], yz_eN (-1),
        yz_eP 0 [yz_fk1081], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eP 0 [yz_fk973],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eN (-1), yz_eP 0 [yz_fk1098], yz_eN (-1),
        yz_eP 0 [yz_fk1080], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk1082], yz_eP 0 [yz_fk1082],
        yz_eN (-1), yz_eP 0 [yz_fk1098], yz_eP 0 [yz_fk1100],
        yz_eP 0 [yz_fk1100], yz_eP 0 [yz_fk1098], yz_eN (-1),
        yz_eP 0 [yz_fk1101], yz_eP 0 [yz_fk978], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eN (-1), yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk980], yz_eN (-1), yz_eP 0 [yz_fk1102],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk189], yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983],
        yz_eP 0 [yz_fk983], yz_eN (-1), yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1080], yz_eN (-1),
        yz_eP 0 [yz_fk1103], yz_eP 0 [yz_fk778], yz_eN (-1),
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1084]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n86 : BndCert :=
  (.branch (.nonneg ⟨7, 1, (-1)⟩)
  yz_n85
  yz_n86_leaf2)

/-- Defining equation for `yz_n86`. -/
lemma yz_n86_def : yz_n86 =
  (.branch (.nonneg ⟨7, 1, (-1)⟩)
  yz_n85
  yz_n86_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n87 : BndCert :=
  (.branch (.nonneg ⟨5, 1, (-1)⟩)
    yz_n84
    yz_n86)

/-- Defining equation for `yz_n87`. -/
lemma yz_n87_def : yz_n87 =
  (.branch (.nonneg ⟨5, 1, (-1)⟩)
    yz_n84
    yz_n86) := rfl

end Papers.arxiv_2410_15329
