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

public import Papers.arxiv_2410_15329.CertXYPart18

/-!
# Auxiliary Certificate Subtrees (Part 19) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk606 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (4, .pos ⟨7, (-5), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk607 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨1, 3, (-1)⟩),
    (2, .pos ⟨8, (-6), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk608 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨6, (-4), 0⟩), (1, .pos ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk609 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (4, .pos ⟨4, (-3), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk611 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .pos ⟨6, (-5), 0⟩),
    (5, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk619 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨1, 3, (-1)⟩), (2, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk620 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨9, (-7), 0⟩),
    (7, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk621 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (4, .nonneg ⟨7, (-5), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk622 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨8, (-6), 0⟩),
    (3, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk623 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .nonneg ⟨6, (-4), 0⟩), (1, .pos ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk624 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk626 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨6, (-5), 0⟩),
    (5, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk627 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨4, (-3), 0⟩), (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk646 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (4, .pos ⟨7, (-5), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk647 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨1, 3, (-1)⟩),
    (2, .pos ⟨8, (-6), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk648 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨6, (-4), 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk649 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (4, .pos ⟨4, (-3), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk650 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .pos ⟨6, (-5), 0⟩),
    (5, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk651 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 6, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk652 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .nonneg ⟨1, 3, (-1)⟩), (2, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk653 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨9, (-7), 0⟩),
    (7, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk654 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (4, .nonneg ⟨7, (-5), 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk655 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨8, (-6), 0⟩),
    (3, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk656 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-7), 1, 1⟩), (6, .pos ⟨1, 0, 0⟩), (4, .nonneg ⟨6, (-5), 0⟩),
    (5, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk657 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨4, (-3), 0⟩), (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk658 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-1), (-3), 1⟩), (3, .pos ⟨7, (-1), (-1)⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk659 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-3), 1⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk660 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-3), 1⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk661 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-1), (-3), 1⟩), (3, .pos ⟨7, (-1), (-1)⟩),
    (4, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n51_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk560, xy_fk9, xy_fk89, xy_fk242
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk594
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk606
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
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk607
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk608
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk609
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk597
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk611
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk566
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk567
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk515
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk111
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk612, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk612, xy_fk96, xy_fk236
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk612, xy_fk209, xy_fk226, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk613, xy_fk226, xy_fk614
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk615], xy_eP 0 [xy_fk616],
        xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk616], xy_eP 0 [xy_fk617],
        xy_eP 0 [xy_fk618], xy_eP 0 [xy_fk619], xy_eP 0 [xy_fk232],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk612],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk620], xy_eN (-1),
        xy_eP 0 [xy_fk621], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk622], xy_eN (-1),
        xy_eP 0 [xy_fk623], xy_eN (-1), xy_eP 0 [xy_fk405],
        xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eN (-1),
        xy_eP 0 [xy_fk624], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk625], xy_eP 0 [xy_fk626], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk627],
        xy_eP 0 [xy_fk628], xy_eN (-1), xy_eP 0 [xy_fk233],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk629],
        xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n51 : BndCert :=
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n51_leaf1
  xy_n50)

/-- Defining equation for `xy_n51`. -/
lemma xy_n51_def : xy_n51 =
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n51_leaf1
  xy_n50) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n52_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk560, xy_fk9, xy_fk89, xy_fk242
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk594
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk646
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
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk647
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk648
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk649
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk597
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk650
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk566
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk567
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk515
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk111
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk612
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk613, xy_fk226, xy_fk614
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk613, xy_fk226, xy_fk651
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk615], xy_eP 0 [xy_fk616],
        xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk616], xy_eP 0 [xy_fk617],
        xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk652], xy_eP 0 [xy_fk232],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk612],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk653], xy_eN (-1),
        xy_eP 0 [xy_fk654], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk655], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk408], xy_eN (-1), xy_eP 0 [xy_fk624],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk625],
        xy_eP 0 [xy_fk656], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk573],
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk210],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk233],
        xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk657],
        xy_eP 0 [xy_fk628], xy_eN (-1), xy_eP 0 [xy_fk233],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk629],
        xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n52_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk599, xy_fk0, xy_fk244, xy_fk600
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk658, xy_fk26, xy_fk34, xy_fk374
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
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk566
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk567
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk515
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk209, xy_fk568, xy_fk111
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk659, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk659, xy_fk24, xy_fk41, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk612
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk613, xy_fk226, xy_fk614
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk613, xy_fk226, xy_fk651
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk615], xy_eP 0 [xy_fk616],
        xy_eP 0 [xy_fk210], xy_eP 0 [xy_fk616], xy_eP 0 [xy_fk617],
        xy_eP 0 [xy_fk612], xy_eN (-1), xy_eP 0 [xy_fk232],
        xy_eP 0 [xy_fk660], xy_eP 0 [xy_fk660], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk233], xy_eP 0 [xy_fk612],
        xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk661],
        xy_eP 0 [xy_fk661], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405],
        xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk605],
        xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk625], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk612],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eN (-1), xy_eP 0 [xy_fk628], xy_eN (-1), xy_eP 0 [xy_fk233],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk629],
        xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n52 : BndCert :=
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n52_leaf1
  xy_n52_leaf2)

/-- Defining equation for `xy_n52`. -/
lemma xy_n52_def : xy_n52 =
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n52_leaf1
  xy_n52_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n53 : BndCert :=
  (.branch (.pos ⟨1, 3, (-1)⟩)
    xy_n51
    xy_n52)

/-- Defining equation for `xy_n53`. -/
lemma xy_n53_def : xy_n53 =
  (.branch (.pos ⟨1, 3, (-1)⟩)
    xy_n51
    xy_n52) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n54 : BndCert :=
  (.branch (.pos ⟨(-1), (-3), 1⟩)
    xy_n48
    xy_n53)

/-- Defining equation for `xy_n54`. -/
lemma xy_n54_def : xy_n54 =
  (.branch (.pos ⟨(-1), (-3), 1⟩)
    xy_n48
    xy_n53) := rfl

end Papers.arxiv_2410_15329
