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

public import Papers.arxiv_2410_15329.CertXYPart16

/-!
# Auxiliary Certificate Subtrees (Part 17) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk582 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk583 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-5), (-1), 1⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk584 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-7), 1⟩),
    (1, .pos ⟨3, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk585 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-7), 1⟩), (1, .pos ⟨3, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk586 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 6, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk587 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-7), 1⟩),
    (1, .pos ⟨3, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk588 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, (-7), 1⟩), (1, .pos ⟨3, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk589 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-7), 1⟩),
    (1, .pos ⟨3, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk590 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk591 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 3, (-1)⟩),
    (1, .nonneg ⟨(-1), (-6), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk592 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-7), (-1), 1⟩), (1, .pos ⟨3, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk593 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-5), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk594 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk595 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨5, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk596 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨0, (-3), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk597 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨13, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk598 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨5, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk599 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk600 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨10, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨(-3), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk601 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨7, (-1), (-1)⟩), (3, .pos ⟨(-1), (-3), 1⟩),
    (4, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk602 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (2, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk603 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-1), (-3), 1⟩), (2, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk604 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨7, (-1), (-1)⟩), (3, .pos ⟨(-1), (-3), 1⟩),
    (4, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk605 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n46_leaf1 : BndCert :=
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
        xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk595, xy_fk33, xy_fk596, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk595, xy_fk33, xy_fk596, xy_fk597
          ],
        xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk217
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk585
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk586
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk587], xy_eP 0 [xy_fk588],
        xy_eP 0 [xy_fk589], xy_eP 0 [xy_fk588], xy_eN (-1),
        xy_eP 0 [xy_fk217], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk589],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk569],
        xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405],
        xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eN (-1),
        xy_eP 0 [xy_fk130], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk591], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk589], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk569], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk569],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk598],
        xy_eP 0 [xy_fk598], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n46_leaf2 : BndCert :=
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
            xy_fk9, xy_fk34, xy_fk601, xy_fk26, xy_fk34, xy_fk374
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk602, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk602, xy_fk24, xy_fk41, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk217
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk585
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk586
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk587], xy_eP 0 [xy_fk588],
        xy_eP 0 [xy_fk589], xy_eP 0 [xy_fk588], xy_eN (-1),
        xy_eP 0 [xy_fk217], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk603],
        xy_eP 0 [xy_fk603], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk589], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk569], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk604], xy_eP 0 [xy_fk604],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk605],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk591],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk573],
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk589],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk569],
        xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk569], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk598], xy_eP 0 [xy_fk598],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n46 : BndCert :=
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n46_leaf1
  xy_n46_leaf2)

/-- Defining equation for `xy_n46`. -/
lemma xy_n46_def : xy_n46 =
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
  xy_n46_leaf1
  xy_n46_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n47_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk560, xy_fk9, xy_fk89, xy_fk582
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk130
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk583
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk130
          ],
        xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk582
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk130
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk217
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk130
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk8, xy_fk218, xy_fk219
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk35, xy_fk209, xy_fk210, xy_fk211
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk585
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk209, xy_fk218, xy_fk32, xy_fk584, xy_fk226, xy_fk586
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk587], xy_eP 0 [xy_fk588],
        xy_eP 0 [xy_fk589], xy_eP 0 [xy_fk588], xy_eN (-1),
        xy_eP 0 [xy_fk217], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk589],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk569],
        xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk405],
        xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk590],
        xy_eP 0 [xy_fk590], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk591], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk589], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk569], xy_eP 0 [xy_fk217], xy_eP 0 [xy_fk217],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk569],
        xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437], xy_eN (-1),
        xy_eP 0 [xy_fk592], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk593], xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n47 : BndCert :=
  (.branch (.nonneg ⟨(-5), (-1), 1⟩)
  xy_n47_leaf1
  xy_n46)

/-- Defining equation for `xy_n47`. -/
lemma xy_n47_def : xy_n47 =
  (.branch (.nonneg ⟨(-5), (-1), 1⟩)
  xy_n47_leaf1
  xy_n46) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n48 : BndCert :=
  (.branch (.nonneg ⟨(-3), (-3), 1⟩)
    xy_n45
    xy_n47)

/-- Defining equation for `xy_n48`. -/
lemma xy_n48_def : xy_n48 =
  (.branch (.nonneg ⟨(-3), (-3), 1⟩)
    xy_n45
    xy_n47) := rfl

end Papers.arxiv_2410_15329
