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

public import Papers.arxiv_2410_15329.CertXYPart6

/-!
# Auxiliary Certificate Subtrees (Part 7) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk316 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk317 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk318 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk319 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 5, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk320 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-7), 1⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk321 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩),
    (2, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk322 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk323 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk324 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 3, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨(-7), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk325 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨1, (-6), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk326 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 3, (-1)⟩), (1, .nonneg ⟨(-5), (-1), 1⟩), (2, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk327 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, (-3), 0⟩), (3, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk328 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk329 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk330 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk331 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨10, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), (-1), 1⟩),
    (3, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk332 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨3, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk333 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk334 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨3, (-3), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk335 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-3), 1⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk336 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk337 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-3), (-5), 3⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk338 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨3, 1, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, (-11), 5⟩),
    (6, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk339 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨2, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk340 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-3), 0⟩), (3, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk341 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨0, (-2), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk342 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk343 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk344 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk345 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-2), 0⟩), (2, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk346 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (3, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk347 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨1, 5, (-3)⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk348 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-3), (-1), 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, 5, (-3)⟩),
    (2, .nonneg ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk349 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk350 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (1, .nonneg ⟨(-3), (-1), 1⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n18_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk316
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk317, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk317, xy_fk141
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk316
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk316
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk194, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk142
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk318, xy_fk319
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk320],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk143],
        xy_eP 0 [xy_fk143], xy_eP 0 [xy_fk261], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk321], xy_eP 0 [xy_fk321],
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk265],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266], xy_eN (-1),
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk268], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk322], xy_eP 0 [xy_fk322],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk269], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk323], xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk126],
        xy_eP 0 [xy_fk273], xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eN (-1),
        xy_eP 0 [xy_fk324], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk323], xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n18_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk316
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk317, xy_fk193
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk316
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk316
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk135
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk141, xy_fk18, xy_fk102
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk142
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk318, xy_fk325
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk318, xy_fk319
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk135],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk98], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk143], xy_eP 0 [xy_fk143],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eP 0 [xy_fk141],
        xy_eN (-1), xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk135],
        xy_eP 0 [xy_fk135], xy_eP 0 [xy_fk145], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk321],
        xy_eP 0 [xy_fk321], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264],
        xy_eP 0 [xy_fk265], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266],
        xy_eN (-1), xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk268],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk322], xy_eP 0 [xy_fk322], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk269], xy_eN (-1), xy_eP 0 [xy_fk326],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk323], xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eP 0 [xy_fk141],
        xy_eN (-1), xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk149],
        xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk126], xy_eP 0 [xy_fk273],
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eP 0 [xy_fk274],
        xy_eP 0 [xy_fk274], xy_eN (-1), xy_eP 0 [xy_fk324],
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk323], xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n18 : BndCert :=
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n18_leaf1
  xy_n18_leaf2)

/-- Defining equation for `xy_n18`. -/
lemma xy_n18_def : xy_n18 =
  (.branch (.nonneg ⟨1, (-3), 1⟩)
  xy_n18_leaf1
  xy_n18_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n19 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
    xy_n17
    xy_n18)

/-- Defining equation for `xy_n19`. -/
lemma xy_n19_def : xy_n19 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
    xy_n17
    xy_n18) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n20_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk327
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk328
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk330, xy_fk0, xy_fk244, xy_fk328
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk330, xy_fk0, xy_fk244, xy_fk331
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk332, xy_fk93, xy_fk94
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk328
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk328
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk333, xy_fk33, xy_fk260, xy_fk328
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk334
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk334
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk335
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk99], xy_eN (-1),
        xy_eP 0 [xy_fk332], xy_eP 0 [xy_fk336], xy_eP 0 [xy_fk98],
        xy_eP 0 [xy_fk332], xy_eN (-1), xy_eP 0 [xy_fk109], xy_eN (-1),
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk337], xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113],
        xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk262],
        xy_eP 0 [xy_fk338], xy_eP 0 [xy_fk332], xy_eN (-1),
        xy_eP 0 [xy_fk339], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk334], xy_eP 0 [xy_fk334],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk100], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk340], xy_eP 0 [xy_fk341], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk342], xy_eP 0 [xy_fk342], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk343], xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk337], xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk343], xy_eN (-1), xy_eP 0 [xy_fk126],
        xy_eP 0 [xy_fk273], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk344],
        xy_eP 0 [xy_fk344], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk343],
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n20_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk327
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk328
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk328
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk95
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk328
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk4, xy_fk139, xy_fk345
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk9, xy_fk90, xy_fk329
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk136
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk142
          ],
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk346, xy_fk347
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk320],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk336], xy_eP 0 [xy_fk98],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk143], xy_eP 0 [xy_fk143],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk144], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk95], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk348],
        xy_eP 0 [xy_fk348], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246], xy_eP 0 [xy_fk246],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146],
        xy_eP 0 [xy_fk268], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk349], xy_eP 0 [xy_fk349], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk340], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk269],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk350], xy_eP 0 [xy_fk350], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk149],
        xy_eP 0 [xy_fk149], xy_eP 0 [xy_fk126], xy_eP 0 [xy_fk273],
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk144], xy_eP 0 [xy_fk274],
        xy_eP 0 [xy_fk274], xy_eN (-1), xy_eP 0 [xy_fk324],
        xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk95], xy_eP 0 [xy_fk343], xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n20 : BndCert :=
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n20_leaf1
  xy_n20_leaf2)

/-- Defining equation for `xy_n20`. -/
lemma xy_n20_def : xy_n20 =
  (.branch (.pos ⟨3, 1, (-1)⟩)
  xy_n20_leaf1
  xy_n20_leaf2) := rfl

end Papers.arxiv_2410_15329
