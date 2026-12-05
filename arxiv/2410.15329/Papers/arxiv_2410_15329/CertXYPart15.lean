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

public import Papers.arxiv_2410_15329.CertXYPart14

/-!
# Auxiliary Certificate Subtrees (Part 15) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk540 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk541 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk542 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk543 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), 0, 1⟩), (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩),
    (1, .pos ⟨5, 3, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk544 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk545 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk546 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (3, .pos ⟨3, 2, (-2)⟩),
    (1, .pos ⟨1, 0, 0⟩), (6, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk547 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk548 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk549 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk550 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 0, (-1)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk551 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk552 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk553 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨8, (-6), 0⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk554 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨6, (-5), 0⟩), (5, .pos ⟨(-1), 3, (-1)⟩),
    (5, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk555 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-3), (-1)⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk556 : List (ℕ × LinAtom) :=
  [
    (9, .nonneg ⟨3, 0, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-1), 3, (-1)⟩),
    (5, .nonneg ⟨(-3), 0, 1⟩), (3, .nonneg ⟨(-3), (-5), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk557 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨9, (-7), 0⟩), (7, .pos ⟨(-1), 3, (-1)⟩),
    (7, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk558 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, (-6), 0⟩), (2, .pos ⟨(-1), 3, (-1)⟩), (2, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk559 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨6, (-5), 0⟩), (5, .pos ⟨(-1), 3, (-1)⟩),
    (5, .nonneg ⟨(-3), 0, 1⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n41_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk540, xy_fk26, xy_fk34, xy_fk374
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
            xy_fk40, xy_fk37, xy_fk38, xy_fk541, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk543
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk544, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk544, xy_fk24, xy_fk41, xy_fk97
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk545, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk545, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk543
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk546
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk395, xy_fk198
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk396], xy_eP 0 [xy_fk397],
        xy_eP 0 [xy_fk547], xy_eP 0 [xy_fk547], xy_eP 0 [xy_fk548],
        xy_eP 0 [xy_fk548], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk549], xy_eP 0 [xy_fk549], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk550], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk551],
        xy_eP 0 [xy_fk551], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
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
        xy_eP 0 [xy_fk552], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk542],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk549], xy_eP 0 [xy_fk549],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk550],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n41_leaf2 : BndCert :=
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
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk553
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk554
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
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk555
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk541, xy_fk28, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk541, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk545, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk545, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk542, xy_fk40, xy_fk96, xy_fk97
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
        xy_eP 0 [xy_fk548], xy_eP 0 [xy_fk548], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk549], xy_eP 0 [xy_fk549],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk556], xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk550], xy_eP 0 [xy_fk135], xy_eP 0 [xy_fk135],
        xy_eP 0 [xy_fk145], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk557], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk558], xy_eN (-1), xy_eN (-1),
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
        xy_eP 0 [xy_fk552], xy_eP 0 [xy_fk559], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk542], xy_eP 0 [xy_fk141], xy_eN (-1),
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk549], xy_eP 0 [xy_fk549],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk556], xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk550], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445],
        xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk445], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n41 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n41_leaf1
  xy_n41_leaf2)

/-- Defining equation for `xy_n41`. -/
lemma xy_n41_def : xy_n41 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n41_leaf1
  xy_n41_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n42 : BndCert :=
  (.branch (.pos ⟨(-3), 0, 1⟩)
    xy_n40
    xy_n41)

/-- Defining equation for `xy_n42`. -/
lemma xy_n42_def : xy_n42 =
  (.branch (.pos ⟨(-3), 0, 1⟩)
    xy_n40
    xy_n41) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n43 : BndCert :=
  (.branch (.pos ⟨3, 0, (-1)⟩)
    xy_n29
    xy_n42)

/-- Defining equation for `xy_n43`. -/
lemma xy_n43_def : xy_n43 =
  (.branch (.pos ⟨3, 0, (-1)⟩)
    xy_n29
    xy_n42) := rfl

end Papers.arxiv_2410_15329
