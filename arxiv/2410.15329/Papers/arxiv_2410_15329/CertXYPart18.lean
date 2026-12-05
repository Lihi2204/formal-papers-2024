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

public import Papers.arxiv_2410_15329.CertXYPart17

/-!
# Auxiliary Certificate Subtrees (Part 18) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk610 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 0, 1⟩), (3, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk612 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-3), 1⟩), (1, .pos ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk613 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk614 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk615 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩),
    (1, .pos ⟨0, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk616 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, (-7), 1⟩),
    (1, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk617 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨1, 3, (-1)⟩),
    (1, .nonneg ⟨0, (-13), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk618 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-10), 2⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (2, .nonneg ⟨1, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk625 : List (ℕ × LinAtom) :=
  [(5, .nonneg ⟨1, 3, (-1)⟩), (3, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-1), (-6), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk628 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-2), 1⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk629 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk630 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk631 : List (ℕ × LinAtom) := [(1, .pos ⟨3, (-2), 0⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk632 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 1⟩), (2, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk633 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (7, .nonneg ⟨(-3), 2, 0⟩), (2, .pos ⟨9, (-7), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk634 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨7, (-5), 0⟩), (1, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk635 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨8, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk636 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, (-4), 0⟩), (2, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk637 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨13, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-3), (-1), 1⟩),
    (3, .nonneg ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk638 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (2, .pos ⟨6, (-5), 0⟩), (5, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk639 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨9, (-7), 0⟩), (7, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk640 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨7, (-5), 0⟩), (1, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk641 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨8, (-6), 0⟩), (3, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk642 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨6, (-5), 0⟩), (5, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk643 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨4, (-3), 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk644 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-3), (-1), 1⟩), (4, .nonneg ⟨(-5), 3, 0⟩),
    (3, .pos ⟨9, (-3), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk645 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨13, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-3), (-1), 1⟩),
    (1, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n49_leaf1 : BndCert :=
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
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk612, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk630, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk630, xy_fk24, xy_fk41, xy_fk97
          ],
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
        xy_eP 0 [xy_fk618], xy_eN (-1), xy_eP 0 [xy_fk232],
        xy_eP 0 [xy_fk631], xy_eP 0 [xy_fk631], xy_eN (-1),
        xy_eP 0 [xy_fk612], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk210],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk233], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67],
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
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk605],
        xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk625], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eN (-1),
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
@[expose] def xy_n49_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk599, xy_fk0, xy_fk244, xy_fk600
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk632
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk633
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk424, xy_fk26, xy_fk34, xy_fk374
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk634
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
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk635
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk636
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
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk455
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk637
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk638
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
        xy_eP 0 [xy_fk618], xy_eP 0 [xy_fk630], xy_eP 0 [xy_fk232],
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
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk639], xy_eN (-1),
        xy_eP 0 [xy_fk640], xy_eN (-1), xy_eP 0 [xy_fk434],
        xy_eP 0 [xy_fk434], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk641], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk625], xy_eP 0 [xy_fk642],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk643], xy_eP 0 [xy_fk628], xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n49 : BndCert :=
  (.branch (.pos ⟨3, (-2), 0⟩)
  xy_n49_leaf1
  xy_n49_leaf2)

/-- Defining equation for `xy_n49`. -/
lemma xy_n49_def : xy_n49 =
  (.branch (.pos ⟨3, (-2), 0⟩)
  xy_n49_leaf1
  xy_n49_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n50_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk599, xy_fk0, xy_fk244, xy_fk600
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk644
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk475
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
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk476
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk376, xy_fk26, xy_fk6, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk477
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
            xy_fk33, xy_fk564, xy_fk446, xy_fk40, xy_fk564, xy_fk478
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk564, xy_fk610, xy_fk33, xy_fk596, xy_fk645
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk11, xy_fk37, xy_fk479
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
        xy_eP 0 [xy_fk618], xy_eP 0 [xy_fk483], xy_eP 0 [xy_fk232],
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
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk424],
        xy_eP 0 [xy_fk424], xy_eP 0 [xy_fk486], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk487], xy_eN (-1), xy_eP 0 [xy_fk488], xy_eN (-1),
        xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk605], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk625], xy_eP 0 [xy_fk490],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk573], xy_eP 0 [xy_fk573],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk210], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk233], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk491], xy_eP 0 [xy_fk628], xy_eN (-1),
        xy_eP 0 [xy_fk233], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk629], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53], xy_eP 0 [xy_fk53],
        xy_eP 0 [xy_fk53]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n50 : BndCert :=
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n49
  xy_n50_leaf2)

/-- Defining equation for `xy_n50`. -/
lemma xy_n50_def : xy_n50 =
  (.branch (.pos ⟨5, (-3), 0⟩)
  xy_n49
  xy_n50_leaf2) := rfl

end Papers.arxiv_2410_15329
