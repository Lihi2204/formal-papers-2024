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

public import Papers.arxiv_2410_15329.CertXYPart27

/-!
# Auxiliary Certificate Subtrees (Part 28) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1041 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-3), 0⟩), (1, .nonneg ⟨1, 3, (-3)⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1042 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (2, .pos ⟨1, 0, 0⟩), (5, .pos ⟨5, (-3), 0⟩),
    (15, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1043 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (1, .pos ⟨5, (-3), 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1044 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-3), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1045 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1046 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-4), 0, 2⟩), (2, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1047 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-5), (-1), 3⟩), (3, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1048 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-3), (-1)⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1049 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 3, 0⟩), (1, .pos ⟨(-1), (-3), 3⟩), (3, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1050 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-3), 1⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1051 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (6, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1052 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1053 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1054 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (6, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1055 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-9), 7⟩), (3, .nonneg ⟨(-5), 3, 0⟩),
    (7, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1056 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨0, (-7), 5⟩), (7, .nonneg ⟨(-5), 3, 0⟩),
    (15, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1057 : List (ℕ × LinAtom) :=
  [
    (18, .nonneg ⟨2, 0, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (8, .nonneg ⟨(-5), 3, 0⟩),
    (3, .nonneg ⟨0, (-8), 6⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1058 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-6), 4⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (4, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1059 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), (-2), 3⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (9, .nonneg ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1060 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1061 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-6), 0, 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1062 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨6, (-1), (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1063 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨3, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1064 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1065 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, (-5), 3⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1066 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1067 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1068 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-5), 3⟩),
    (3, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1069 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1070 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, (-6), 4⟩), (4, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1071 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨6, (-6), 1⟩), (5, .nonneg ⟨(-2), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1072 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨(-6), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1073 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1074 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨6, (-1), (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1075 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨9, (-3), (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1076 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1077 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩), (1, .pos ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1078 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, 0, (-3)⟩), (3, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1079 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩),
    (3, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1080 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, (-4), 0⟩), (4, .pos ⟨1, 1, (-1)⟩), (4, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1081 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-2), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1082 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1083 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1084 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1085 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-9), (-1), 3⟩), (2, .pos ⟨3, (-1), 0⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1086 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (1, .pos ⟨3, (-1), 0⟩),
    (2, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n82_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk991
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk992
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk993
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk995, xy_fk71, xy_fk28, xy_fk996
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk994, xy_fk40, xy_fk997, xy_fk388
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk992
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1000
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk1041, xy_fk813
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk1042
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk71], xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk860],
        xy_eP 0 [xy_fk861], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk1043], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1044],
        xy_eP 0 [xy_fk1044], xy_eP 0 [xy_fk71], xy_eN (-1),
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk798], xy_eN (-1), xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1046], xy_eP 0 [xy_fk1046],
        xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk63],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk817],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1047],
        xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1014],
        xy_eP 0 [xy_fk1014]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n82_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk1015, xy_fk475
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk476
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk992
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk479
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk965
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk1048
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk771, xy_fk28, xy_fk993
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk995, xy_fk71, xy_fk28, xy_fk996
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk994, xy_fk40, xy_fk997, xy_fk388
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk1049
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk992
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1050
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1000
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1050
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk1051, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk970, xy_fk291, xy_fk1052
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk483], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1),
        xy_eP 0 [xy_fk1053], xy_eP 0 [xy_fk71], xy_eP 0 [xy_fk973],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk974],
        xy_eP 0 [xy_fk974], xy_eN (-1), xy_eP 0 [xy_fk1053],
        xy_eP 0 [xy_fk1054], xy_eP 0 [xy_fk1054], xy_eP 0 [xy_fk1053],
        xy_eP 0 [xy_fk1055], xy_eP 0 [xy_fk1056], xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1049],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1057], xy_eP 0 [xy_fk1058],
        xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk486],
        xy_eP 0 [xy_fk980], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk487],
        xy_eP 0 [xy_fk981], xy_eP 0 [xy_fk1050], xy_eP 0 [xy_fk1050],
        xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk71],
        xy_eN (-1), xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045],
        xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk1045], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk798], xy_eP 0 [xy_fk490],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk1059], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1046],
        xy_eP 0 [xy_fk1046], xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk992],
        xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1047], xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013],
        xy_eP 0 [xy_fk1014], xy_eP 0 [xy_fk1014]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n82 : BndCert :=
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n82_leaf1
  xy_n82_leaf2)

/-- Defining equation for `xy_n82`. -/
lemma xy_n82_def : xy_n82 =
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n82_leaf1
  xy_n82_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n83 : BndCert :=
  (.branch (.pos ⟨(-2), 0, 1⟩)
    xy_n81
    xy_n82)

/-- Defining equation for `xy_n83`. -/
lemma xy_n83_def : xy_n83 =
  (.branch (.pos ⟨(-2), 0, 1⟩)
    xy_n81
    xy_n82) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n84_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk46, xy_fk34, xy_fk706
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk71, xy_fk707
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1060, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk1061, xy_fk71, xy_fk28, xy_fk996
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk1061, xy_fk33, xy_fk1018, xy_fk1062
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk47, xy_fk40, xy_fk997, xy_fk388
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk992
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1063
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1000
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1063
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1064, xy_fk291, xy_fk1065
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk44], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1060], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1060], xy_eP 0 [xy_fk1066], xy_eP 0 [xy_fk71],
        xy_eP 0 [xy_fk1067], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1068], xy_eP 0 [xy_fk1068], xy_eP 0 [xy_fk1060],
        xy_eP 0 [xy_fk1066], xy_eP 0 [xy_fk1069], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1066], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk1070],
        xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk718],
        xy_eP 0 [xy_fk1071], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk992],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk43], xy_eP 0 [xy_fk43],
        xy_eP 0 [xy_fk1063], xy_eP 0 [xy_fk1063], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk71], xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eN (-1), xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1010],
        xy_eP 0 [xy_fk1011], xy_eP 0 [xy_fk1011], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1072], xy_eP 0 [xy_fk1072], xy_eP 0 [xy_fk1073],
        xy_eP 0 [xy_fk1073], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1000],
        xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk63],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1074], xy_eN (-1), xy_eP 0 [xy_fk1013],
        xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1014], xy_eP 0 [xy_fk1014]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n84_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk46, xy_fk34, xy_fk706
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk71, xy_fk707
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk71, xy_fk1075
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk1060, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk1076, xy_fk37, xy_fk1077, xy_fk1076, xy_fk28, xy_fk1078
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk999, xy_fk1079
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk881, xy_fk4, xy_fk18, xy_fk992
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk790, xy_fk18, xy_fk1063
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1000
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk35, xy_fk790, xy_fk18, xy_fk1063
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1064, xy_fk291, xy_fk1065
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk44], xy_eP 0 [xy_fk772], xy_eN (-1),
        xy_eP 0 [xy_fk1060], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eP 0 [xy_fk1060], xy_eP 0 [xy_fk1066], xy_eP 0 [xy_fk71],
        xy_eP 0 [xy_fk1067], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk1068], xy_eP 0 [xy_fk1068], xy_eP 0 [xy_fk1060],
        xy_eP 0 [xy_fk1066], xy_eP 0 [xy_fk1069], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk1066], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk1070],
        xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk718],
        xy_eP 0 [xy_fk1071], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1080],
        xy_eP 0 [xy_fk42], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk992],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk43], xy_eP 0 [xy_fk43],
        xy_eP 0 [xy_fk1063], xy_eP 0 [xy_fk1063], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk71], xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eN (-1), xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1010],
        xy_eP 0 [xy_fk1011], xy_eP 0 [xy_fk1011], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk1072], xy_eP 0 [xy_fk1072], xy_eP 0 [xy_fk1073],
        xy_eP 0 [xy_fk1073], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk723],
        xy_eP 0 [xy_fk1081], xy_eP 0 [xy_fk1082], xy_eP 0 [xy_fk1082],
        xy_eP 0 [xy_fk1083], xy_eP 0 [xy_fk1083], xy_eP 0 [xy_fk1084],
        xy_eP 0 [xy_fk1084], xy_eN (-1), xy_eP 0 [xy_fk1085], xy_eN (-1),
        xy_eP 0 [xy_fk1086], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n84 : BndCert :=
  (.branch (.pos ⟨3, 0, (-1)⟩)
  xy_n84_leaf1
  xy_n84_leaf2)

/-- Defining equation for `xy_n84`. -/
lemma xy_n84_def : xy_n84 =
  (.branch (.pos ⟨3, 0, (-1)⟩)
  xy_n84_leaf1
  xy_n84_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n85 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
    xy_n83
    xy_n84)

/-- Defining equation for `xy_n85`. -/
lemma xy_n85_def : xy_n85 =
  (.branch (.pos ⟨2, (-1), 0⟩)
    xy_n83
    xy_n84) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n86 : BndCert :=
  (.branch (.pos ⟨2, 0, (-1)⟩)
    xy_n78
    xy_n85)

/-- Defining equation for `xy_n86`. -/
lemma xy_n86_def : xy_n86 =
  (.branch (.pos ⟨2, 0, (-1)⟩)
    xy_n78
    xy_n85) := rfl

end Papers.arxiv_2410_15329
