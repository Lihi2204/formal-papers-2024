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

public import Papers.arxiv_2410_15329.CertXYPart26

/-!
# Auxiliary Certificate Subtrees (Part 27) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk991 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk992 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk993 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨4, (-1), (-2)⟩),
    (2, .nonneg ⟨(-2), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk994 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk995 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (2, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨(-6), 0, 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk996 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨8, 0, (-4)⟩), (4, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk997 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk998 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (1, .nonneg ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk999 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1000 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1001 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (8, .pos ⟨5, (-3), 0⟩), (12, .nonneg ⟨(-5), (-1), 3⟩),
    (9, .pos ⟨2, 4, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1002 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-5), (-1), 3⟩), (1, .nonneg ⟨1, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1003 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (2, .pos ⟨1, 0, 0⟩), (10, .pos ⟨2, (-1), 0⟩),
    (5, .nonneg ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1004 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨5, (-3), 0⟩), (9, .pos ⟨1, 2, (-2)⟩),
    (6, .nonneg ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1005 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-5), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1006 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 2, (-1)⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1007 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1008 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨5, (-3), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1009 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-2), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1010 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1011 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .pos ⟨3, (-1), 0⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1012 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1013 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1014 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1015 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1016 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-2), (-1)⟩), (1, .nonneg ⟨(-5), 3, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1017 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨7, (-3), (-1)⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1018 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1019 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨6, (-1), (-2)⟩), (6, .nonneg ⟨(-5), (-1), 3⟩),
    (5, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1020 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨11, 0, (-5)⟩), (15, .nonneg ⟨(-5), (-1), 3⟩),
    (5, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1021 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 4, (-4)⟩), (1, .pos ⟨1, 0, 0⟩), (8, .pos ⟨2, (-1), 0⟩),
    (4, .nonneg ⟨(-5), (-1), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1022 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1023 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, (-7), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 1, (-1)⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1024 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨6, (-1), (-2)⟩), (6, .nonneg ⟨(-5), (-1), 3⟩),
    (5, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1025 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨5, (-3), 0⟩), (1, .nonneg ⟨1, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1026 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (15, .pos ⟨(-2), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨5, (-3), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1027 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (3, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1028 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨5, 1, (-3)⟩), (1, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨(-3), (-1), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1029 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (3, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1030 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (3, .pos ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1031 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (3, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1032 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨5, 1, (-3)⟩), (9, .nonneg ⟨1, (-4), 2⟩), (11, .pos ⟨1, 0, 0⟩),
    (10, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1033 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (5, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-5), 3⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1034 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (9, .nonneg ⟨2, (-3), 1⟩), (7, .pos ⟨1, 0, 0⟩),
    (8, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1035 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨5, 1, (-3)⟩), (5, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨0, (-7), 5⟩),
    (16, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1036 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨5, 1, (-3)⟩), (2, .nonneg ⟨(-5), 3, 0⟩), (1, .nonneg ⟨0, (-8), 6⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1037 : List (ℕ × LinAtom) :=
  [
    (12, .pos ⟨5, 1, (-3)⟩), (10, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨0, (-6), 4⟩),
    (14, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1038 : List (ℕ × LinAtom) :=
  [
    (9, .nonneg ⟨6, (-6), 1⟩), (3, .pos ⟨5, 1, (-3)⟩), (16, .pos ⟨1, 0, 0⟩),
    (17, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1039 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (10, .pos ⟨1, 0, 0⟩), (9, .nonneg ⟨5, (-5), 1⟩),
    (14, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1040 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨5, 1, (-3)⟩), (9, .nonneg ⟨7, (-7), 1⟩), (22, .pos ⟨1, 0, 0⟩),
    (20, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n79_leaf1 : BndCert :=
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
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk994, xy_fk40, xy_fk997, xy_fk998
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk999, xy_fk998
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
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
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk1001
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk1002, xy_fk813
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
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk1003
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
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1004],
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk1005], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1008],
        xy_eP 0 [xy_fk1008], xy_eP 0 [xy_fk71], xy_eN (-1),
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eN (-1), xy_eP 0 [xy_fk1009],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1010],
        xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1011], xy_eP 0 [xy_fk1011],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk798], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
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
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1000],
        xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk63],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013],
        xy_eP 0 [xy_fk1014], xy_eP 0 [xy_fk1014]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n79_leaf2 : BndCert :=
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
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk1016
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk1017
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
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk995, xy_fk33, xy_fk1018, xy_fk1019
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk995, xy_fk33, xy_fk1018, xy_fk1020
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk994, xy_fk40, xy_fk997, xy_fk388
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk994,
            xy_fk33, xy_fk28, xy_fk994, xy_fk40, xy_fk997, xy_fk998
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk6, xy_fk800, xy_fk28, xy_fk992
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk35, xy_fk800, xy_fk999, xy_fk998
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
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
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk1002, xy_fk813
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
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk1003
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk970, xy_fk291, xy_fk1021
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk483], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk71], xy_eP 0 [xy_fk973], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk772],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk974], xy_eP 0 [xy_fk974],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1022], xy_eP 0 [xy_fk791],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk1005],
        xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk486],
        xy_eP 0 [xy_fk980], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk487],
        xy_eP 0 [xy_fk981], xy_eP 0 [xy_fk488], xy_eP 0 [xy_fk1023],
        xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk71],
        xy_eN (-1), xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eN (-1),
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1011],
        xy_eP 0 [xy_fk1011], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk798],
        xy_eP 0 [xy_fk490], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901],
        xy_eP 0 [xy_fk790], xy_eN (-1), xy_eP 0 [xy_fk992],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012], xy_eP 0 [xy_fk1012],
        xy_eP 0 [xy_fk1012], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk992],
        xy_eP 0 [xy_fk817], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1024],
        xy_eN (-1), xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013],
        xy_eP 0 [xy_fk1014], xy_eP 0 [xy_fk1014]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n79 : BndCert :=
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n79_leaf1
  xy_n79_leaf2)

/-- Defining equation for `xy_n79`. -/
lemma xy_n79_def : xy_n79 =
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n79_leaf1
  xy_n79_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n80_leaf1 : BndCert :=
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
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk1025, xy_fk813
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
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk1026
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
        xy_eP 0 [xy_fk1027], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1008],
        xy_eP 0 [xy_fk1008], xy_eP 0 [xy_fk71], xy_eN (-1),
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eN (-1), xy_eP 0 [xy_fk1009],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk1010],
        xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1011], xy_eP 0 [xy_fk1011],
        xy_eN (-1), xy_eP 0 [xy_fk998], xy_eN (-1), xy_eP 0 [xy_fk1028],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk798], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk901], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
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
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk998],
        xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk63],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk817],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk998],
        xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1014],
        xy_eP 0 [xy_fk1014]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n80_leaf2 : BndCert :=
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
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk71, xy_fk1017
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk1029, xy_fk291, xy_fk1030
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk483], xy_eP 0 [xy_fk772], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783], xy_eN (-1),
        xy_eP 0 [xy_fk1031], xy_eP 0 [xy_fk71], xy_eP 0 [xy_fk1032],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk1033],
        xy_eP 0 [xy_fk1033], xy_eN (-1), xy_eP 0 [xy_fk1031],
        xy_eP 0 [xy_fk1034], xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk1031],
        xy_eN (-1), xy_eP 0 [xy_fk1035], xy_eP 0 [xy_fk789],
        xy_eP 0 [xy_fk999], xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk1036], xy_eP 0 [xy_fk1037],
        xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk486],
        xy_eP 0 [xy_fk1038], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk1006], xy_eP 0 [xy_fk1006],
        xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk487],
        xy_eP 0 [xy_fk1039], xy_eP 0 [xy_fk488], xy_eP 0 [xy_fk1040],
        xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk1007], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk71],
        xy_eN (-1), xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eN (-1),
        xy_eP 0 [xy_fk1009], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1010], xy_eP 0 [xy_fk1011],
        xy_eP 0 [xy_fk1011], xy_eN (-1), xy_eP 0 [xy_fk998], xy_eN (-1),
        xy_eP 0 [xy_fk1028], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk798], xy_eP 0 [xy_fk490], xy_eP 0 [xy_fk790],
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
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk998],
        xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk1000], xy_eP 0 [xy_fk63],
        xy_eP 0 [xy_fk63], xy_eP 0 [xy_fk992], xy_eP 0 [xy_fk817],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk998],
        xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1013], xy_eP 0 [xy_fk1014],
        xy_eP 0 [xy_fk1014]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n80 : BndCert :=
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n80_leaf1
  xy_n80_leaf2)

/-- Defining equation for `xy_n80`. -/
lemma xy_n80_def : xy_n80 =
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n80_leaf1
  xy_n80_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n81 : BndCert :=
  (.branch (.nonneg ⟨(-5), (-1), 3⟩)
    xy_n79
    xy_n80)

/-- Defining equation for `xy_n81`. -/
lemma xy_n81_def : xy_n81 =
  (.branch (.nonneg ⟨(-5), (-1), 3⟩)
    xy_n79
    xy_n80) := rfl

end Papers.arxiv_2410_15329
