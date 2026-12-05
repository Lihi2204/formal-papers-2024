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

public import Papers.arxiv_2410_15329.CertXYPart13

/-!
# Auxiliary Certificate Subtrees (Part 14) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk492 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (2, .nonneg ⟨(-1), 3, (-1)⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk493 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨4, (-3), 0⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk494 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨6, (-5), 0⟩),
    (5, .nonneg ⟨(-1), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk495 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨7, (-3), (-1)⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk496 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 3, (-1)⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk497 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-1), 3, (-1)⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk498 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (7, .nonneg ⟨(-1), 3, (-1)⟩),
    (3, .nonneg ⟨9, (-7), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk499 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (2, .nonneg ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk500 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 3, (-1)⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk501 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨6, (-5), 0⟩),
    (5, .nonneg ⟨(-1), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk502 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨4, (-3), 0⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk503 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk504 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨0, 3, (-1)⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk505 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨7, (-5), 0⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk506 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨8, (-6), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk507 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨6, (-4), 0⟩), (2, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk508 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨4, (-3), 0⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk509 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk510 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk511 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨13, 0, (-3)⟩), (9, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk512 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (2, .pos ⟨6, (-5), 0⟩),
    (5, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk513 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨7, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk514 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨1, 2, (-1)⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk515 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-5), 0⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk516 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨1, (-3), 1⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨4, 2, (-2)⟩),
    (2, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk517 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk518 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨3, (-2), 0⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk519 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨2, 1, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-3), (-1), 1⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk520 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨9, (-7), 0⟩),
    (7, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk521 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨7, (-5), 0⟩), (5, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk522 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨8, (-6), 0⟩),
    (3, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk523 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨6, (-4), 0⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk524 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨6, (-5), 0⟩),
    (5, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk525 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨1, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk526 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨4, (-3), 0⟩), (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk527 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk528 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨4, (-3), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk529 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨6, (-5), 0⟩),
    (5, .pos ⟨(-1), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk530 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨7, (-3), (-1)⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk531 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk532 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk533 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk534 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (2, .pos ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk535 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨9, (-7), 0⟩),
    (7, .pos ⟨(-1), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk536 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨8, (-6), 0⟩), (2, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk537 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk538 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨6, (-5), 0⟩),
    (5, .pos ⟨(-1), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk539 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨4, (-3), 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n38_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk492
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk141
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk445, xy_fk446, xy_fk40, xy_fk445, xy_fk493
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk494
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk425
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk495
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk496, xy_fk28, xy_fk392
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk496, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk427
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk392
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk427
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk392
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk430
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk418
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk392],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk109],
        xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk497], xy_eP 0 [xy_fk392],
        xy_eP 0 [xy_fk392], xy_eP 0 [xy_fk420], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk498], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk499], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk409], xy_eP 0 [xy_fk409],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk500],
        xy_eP 0 [xy_fk501], xy_eN (-1), xy_eP 0 [xy_fk95], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk497],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk502], xy_eP 0 [xy_fk436],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk438], xy_eP 0 [xy_fk438],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n38 : BndCert :=
  (.branch (.pos ⟨1, (-3), 1⟩)
  xy_n37
  xy_n38_leaf2)

/-- Defining equation for `xy_n38`. -/
lemma xy_n38_def : xy_n38 =
  (.branch (.pos ⟨1, (-3), 1⟩)
  xy_n37
  xy_n38_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n39_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk441, xy_fk0, xy_fk244, xy_fk503
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk504
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk505
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk506
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk507
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk141
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk445, xy_fk446, xy_fk40, xy_fk445, xy_fk508
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk445, xy_fk509, xy_fk33, xy_fk510, xy_fk511
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk512
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk425
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk513
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk514, xy_fk515
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk514, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk516
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk517, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk516
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk430
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk517, xy_fk196, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk518], xy_eP 0 [xy_fk397],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk519],
        xy_eP 0 [xy_fk519], xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk520], xy_eN (-1),
        xy_eP 0 [xy_fk521], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk522], xy_eN (-1),
        xy_eP 0 [xy_fk523], xy_eN (-1), xy_eP 0 [xy_fk405],
        xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk409],
        xy_eP 0 [xy_fk409], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk461], xy_eP 0 [xy_fk524], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk525], xy_eP 0 [xy_fk525], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk526],
        xy_eP 0 [xy_fk436], xy_eN (-1), xy_eP 0 [xy_fk144],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk438],
        xy_eP 0 [xy_fk438], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n39 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n38
  xy_n39_leaf2)

/-- Defining equation for `xy_n39`. -/
lemma xy_n39_def : xy_n39 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n38
  xy_n39_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n40_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk527
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk445, xy_fk446, xy_fk40, xy_fk445, xy_fk528
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk529
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk425
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk530
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk531, xy_fk28, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk531, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk532, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk532, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk135], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk98], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk533], xy_eP 0 [xy_fk533],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk534], xy_eP 0 [xy_fk135], xy_eP 0 [xy_fk135],
        xy_eP 0 [xy_fk145], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk535], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk536], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk409],
        xy_eP 0 [xy_fk409], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk537], xy_eP 0 [xy_fk538], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk532], xy_eP 0 [xy_fk141], xy_eN (-1),
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk533], xy_eP 0 [xy_fk533],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk534], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk539],
        xy_eP 0 [xy_fk436], xy_eP 0 [xy_fk533], xy_eP 0 [xy_fk533],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk438],
        xy_eP 0 [xy_fk438], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n40 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n39
  xy_n40_leaf2)

/-- Defining equation for `xy_n40`. -/
lemma xy_n40_def : xy_n40 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n39
  xy_n40_leaf2) := rfl

end Papers.arxiv_2410_15329
