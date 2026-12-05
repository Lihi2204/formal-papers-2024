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

public import Papers.arxiv_2410_15329.CertXYPart10

/-!
# Auxiliary Certificate Subtrees (Part 11) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk11 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-3), 0⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk424 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-3), 0⟩), (1, .nonneg ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk425 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, (-2), (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk426 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 2, (-1)⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk427 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨5, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk428 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk429 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk430 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 0, 1⟩), (2, .nonneg ⟨1, (-3), 1⟩), (3, .pos ⟨3, 2, (-2)⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk431 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk432 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk433 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 2, (-1)⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk434 : List (ℕ × LinAtom) := [(1, .pos ⟨5, (-3), 0⟩), (1, .pos ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk435 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 2, (-1)⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk436 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-2), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk437 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk438 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk439 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨2, 1, (-1)⟩), (1, .nonneg ⟨(-9), (-1), 3⟩), (1, .pos ⟨1, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk440 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-1)⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk441 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (3, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk442 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨10, 0, (-3)⟩), (1, .nonneg ⟨(-4), 3, 0⟩), (3, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk443 : List (ℕ × LinAtom) :=
  [(7, .nonneg ⟨(-4), 3, 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨9, (-7), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk444 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-4), 3, 0⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk445 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk446 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk447 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 3, 0⟩), (1, .pos ⟨4, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk448 : List (ℕ × LinAtom) :=
  [(5, .nonneg ⟨(-4), 3, 0⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨6, (-5), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk449 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨(-4), 3, 0⟩), (1, .pos ⟨7, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk450 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 2, (-2)⟩), (2, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk451 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 3, 0⟩), (3, .pos ⟨1, 2, (-1)⟩), (1, .pos ⟨1, (-9), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk452 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 3, 0⟩), (1, .nonneg ⟨1, (-9), 3⟩), (3, .pos ⟨1, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk453 : List (ℕ × LinAtom) :=
  [(7, .nonneg ⟨(-4), 3, 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨9, (-7), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk454 : List (ℕ × LinAtom) :=
  [(5, .nonneg ⟨(-4), 3, 0⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨6, (-5), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk455 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨4, (-3), 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk456 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨4, (-3), 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk457 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, (-3), 0⟩), (1, .nonneg ⟨(-6), (-1), 2⟩), (2, .pos ⟨1, 2, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n30_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk441, xy_fk0, xy_fk244, xy_fk442
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk443
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk374
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk444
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
            xy_fk33, xy_fk445, xy_fk446, xy_fk40, xy_fk445, xy_fk447
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk448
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
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk449
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk426, xy_fk28, xy_fk378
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk450
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk392, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk450
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk430
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk392, xy_fk196, xy_fk18, xy_fk451
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk392, xy_fk196, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk397],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk429],
        xy_eP 0 [xy_fk429], xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433], xy_eP 0 [xy_fk452],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk453], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk434], xy_eP 0 [xy_fk434], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk409], xy_eP 0 [xy_fk409], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk435], xy_eP 0 [xy_fk454],
        xy_eN (-1), xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eN (-1), xy_eP 0 [xy_fk436], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk438], xy_eP 0 [xy_fk438], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n30_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk374
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk426, xy_fk28, xy_fk378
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk450
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk455, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk455, xy_fk24, xy_fk41, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk392, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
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
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk450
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
            xy_fk103, xy_fk18, xy_fk392, xy_fk196, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk397],
        xy_eP 0 [xy_fk456], xy_eP 0 [xy_fk456], xy_eN (-1),
        xy_eP 0 [xy_fk98], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk429], xy_eP 0 [xy_fk429], xy_eP 0 [xy_fk110],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk434],
        xy_eP 0 [xy_fk434], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405],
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
        xy_eP 0 [xy_fk435], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eN (-1), xy_eP 0 [xy_fk436],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk438], xy_eP 0 [xy_fk438],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk457],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n30 : BndCert :=
  (.branch (.nonneg ⟨(-4), 3, 0⟩)
  xy_n30_leaf1
  xy_n30_leaf2)

/-- Defining equation for `xy_n30`. -/
lemma xy_n30_def : xy_n30 =
  (.branch (.nonneg ⟨(-4), 3, 0⟩)
  xy_n30_leaf1
  xy_n30_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n31_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk374
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk426, xy_fk28, xy_fk378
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk428, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk428, xy_fk24, xy_fk41, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk392, xy_fk216
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk429, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk429, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk430
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk392, xy_fk196, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk397],
        xy_eP 0 [xy_fk431], xy_eP 0 [xy_fk431], xy_eP 0 [xy_fk432],
        xy_eP 0 [xy_fk432], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk434],
        xy_eP 0 [xy_fk434], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405],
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
        xy_eP 0 [xy_fk435], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk433],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eN (-1), xy_eP 0 [xy_fk436],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk438], xy_eP 0 [xy_fk438],
        xy_eN (-1), xy_eP 0 [xy_fk439], xy_eN (-1), xy_eP 0 [xy_fk440],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n31 : BndCert :=
  (.branch (.pos ⟨2, 1, (-1)⟩)
  xy_n31_leaf1
  xy_n30)

/-- Defining equation for `xy_n31`. -/
lemma xy_n31_def : xy_n31 =
  (.branch (.pos ⟨2, 1, (-1)⟩)
  xy_n31_leaf1
  xy_n30) := rfl

end Papers.arxiv_2410_15329
