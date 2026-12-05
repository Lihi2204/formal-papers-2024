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

public import Papers.arxiv_2410_15329.CertXYPart5

/-!
# Auxiliary Certificate Subtrees (Part 6) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk286 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk287 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 5, (-3)⟩), (2, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk288 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, 3, (-3)⟩), (3, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk289 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-3), 1⟩), (1, .pos ⟨0, 5, (-3)⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk290 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk291 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨0, 4, (-4)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk292 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 4, (-4)⟩), (3, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk293 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 5, (-3)⟩), (2, .pos ⟨3, (-1), 0⟩), (3, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk294 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨0, 5, (-3)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk295 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩), (1, .nonneg ⟨(-3), (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk296 : List (ℕ × LinAtom) := [(1, .pos ⟨0, (-5), 3⟩), (1, .pos ⟨0, 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk297 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨0, 5, (-3)⟩), (2, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk298 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk299 : List (ℕ × LinAtom) :=
  [(4, .nonneg ⟨0, (-2), 1⟩), (1, .pos ⟨0, 5, (-3)⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk300 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk301 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨10, 0, (-3)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk302 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (15, .pos ⟨(-3), 3, (-1)⟩),
    (4, .pos ⟨11, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk303 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk304 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk305 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-3), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk306 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨2, (-3), 1⟩),
    (3, .pos ⟨(-3), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk307 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .pos ⟨3, 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk308 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk309 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨7, (-1), (-1)⟩), (3, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk310 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨7, (-1), (-1)⟩), (6, .pos ⟨(-3), 3, (-1)⟩),
    (1, .nonneg ⟨(-3), (-5), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk311 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (5, .pos ⟨7, (-1), (-1)⟩),
    (12, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨0, (-11), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk312 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨7, (-1), (-1)⟩),
    (3, .pos ⟨(-3), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk313 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-5), 3⟩), (1, .pos ⟨7, (-1), (-1)⟩), (2, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk314 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (15, .pos ⟨(-3), 3, (-1)⟩),
    (4, .nonneg ⟨11, (-5), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk315 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-2), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n15_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk301
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk248, xy_fk34, xy_fk302
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk248, xy_fk34, xy_fk249
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk250
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk251
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk253
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk303, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk286, xy_fk132, xy_fk28, xy_fk256
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk304, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk304, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk305
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk305
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk306
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk307
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk99], xy_eN (-1),
        xy_eP 0 [xy_fk303], xy_eP 0 [xy_fk308], xy_eP 0 [xy_fk308],
        xy_eP 0 [xy_fk303], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk309], xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk310], xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk113], xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk99],
        xy_eP 0 [xy_fk262], xy_eP 0 [xy_fk311], xy_eP 0 [xy_fk303],
        xy_eN (-1), xy_eP 0 [xy_fk312], xy_eP 0 [xy_fk313],
        xy_eP 0 [xy_fk290], xy_eP 0 [xy_fk290], xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk265], xy_eP 0 [xy_fk314],
        xy_eN (-1), xy_eP 0 [xy_fk266], xy_eN (-1), xy_eP 0 [xy_fk267],
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk305],
        xy_eP 0 [xy_fk305], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1), xy_eP 0 [xy_fk315],
        xy_eN (-1), xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk270], xy_eP 0 [xy_fk270],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk310], xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk300], xy_eP 0 [xy_fk300],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk126], xy_eP 0 [xy_fk273],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk274],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk275], xy_eP 0 [xy_fk275],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n15_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk301
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk248, xy_fk34, xy_fk249
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk250
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk251
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk253
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk286, xy_fk132, xy_fk28, xy_fk256
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk99], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk98], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk113], xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk99],
        xy_eP 0 [xy_fk262], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk290], xy_eP 0 [xy_fk290],
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk265],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266], xy_eN (-1),
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk268], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk303],
        xy_eP 0 [xy_fk303], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk270], xy_eP 0 [xy_fk270], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk113], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk300],
        xy_eP 0 [xy_fk300], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk126],
        xy_eP 0 [xy_fk273], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk275],
        xy_eP 0 [xy_fk275], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n15 : BndCert :=
  (.branch (.pos ⟨(-3), 3, (-1)⟩)
  xy_n15_leaf1
  xy_n15_leaf2)

/-- Defining equation for `xy_n15`. -/
lemma xy_n15_def : xy_n15 =
  (.branch (.pos ⟨(-3), 3, (-1)⟩)
  xy_n15_leaf1
  xy_n15_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n16_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk248, xy_fk34, xy_fk249
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk250
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk247, xy_fk9, xy_fk109, xy_fk251
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk253
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk246, xy_fk26, xy_fk252, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk286, xy_fk132, xy_fk28, xy_fk256
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk287, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk287, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk289
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk290, xy_fk291, xy_fk292
          ],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk99], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk293], xy_eP 0 [xy_fk293], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk294], xy_eP 0 [xy_fk261],
        xy_eN (-1), xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk295],
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113], xy_eP 0 [xy_fk99],
        xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk296], xy_eP 0 [xy_fk296],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk297], xy_eP 0 [xy_fk298],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264],
        xy_eP 0 [xy_fk265], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266],
        xy_eN (-1), xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk268],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk100], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1),
        xy_eP 0 [xy_fk299], xy_eN (-1), xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk270],
        xy_eP 0 [xy_fk270], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk295], xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk113], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk300],
        xy_eP 0 [xy_fk300], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk126],
        xy_eP 0 [xy_fk273], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk275],
        xy_eP 0 [xy_fk275], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n16 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  xy_n16_leaf1
  xy_n15)

/-- Defining equation for `xy_n16`. -/
lemma xy_n16_def : xy_n16 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  xy_n16_leaf1
  xy_n15) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n17 : BndCert :=
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
    xy_n14
    xy_n16)

/-- Defining equation for `xy_n17`. -/
lemma xy_n17_def : xy_n17 =
  (.branch (.nonneg ⟨(-7), 1, 1⟩)
    xy_n14
    xy_n16) := rfl

end Papers.arxiv_2410_15329
