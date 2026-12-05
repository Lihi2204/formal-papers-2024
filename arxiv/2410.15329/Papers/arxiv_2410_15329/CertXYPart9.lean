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

public import Papers.arxiv_2410_15329.CertXYPart8

/-!
# Auxiliary Certificate Subtrees (Part 9) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk368 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (1, .nonneg ⟨3, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk369 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨6, (-6), 1⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk370 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, (-7), 1⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk371 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩), (2, .nonneg ⟨3, (-1), 0⟩),
    (1, .nonneg ⟨(-7), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk372 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk373 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk374 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk375 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk376 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 2, 0⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk377 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk378 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩),
    (1, .pos ⟨4, (-1), (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk379 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk380 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 3, (-3)⟩), (1, .nonneg ⟨(-5), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk381 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 2⟩), (2, .pos ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk382 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨9, (-1), (-3)⟩), (1, .nonneg ⟨(-5), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk383 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨8, 0, (-4)⟩), (4, .pos ⟨(-1), 1, 0⟩), (4, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk384 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk385 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨(-1), 1, 0⟩), (3, .pos ⟨6, (-1), (-2)⟩),
    (2, .nonneg ⟨(-5), (-3), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk386 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨1, 0, 0⟩), (15, .pos ⟨(-1), 1, 0⟩), (3, .pos ⟨11, 0, (-5)⟩),
    (5, .nonneg ⟨(-5), (-3), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk387 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk388 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-2), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk389 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 1, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (3, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk390 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk391 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-6), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk392 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-3), 1⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk393 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk394 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨3, 2, (-2)⟩), (2, .nonneg ⟨(-5), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk395 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (1, .nonneg ⟨0, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk396 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, 3, (-1)⟩), (1, .nonneg ⟨2, (-5), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk397 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-7), 1⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk398 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨(-3), 2, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk399 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk400 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 0, (-1)⟩), (2, .pos ⟨(-3), (-1), 1⟩), (1, .pos ⟨0, 3, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk401 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨3, 0, (-1)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-2), (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk402 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk403 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk404 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-2), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk405 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk406 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .pos ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk407 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk408 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk409 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (3, .pos ⟨2, (-1), 0⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk410 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk411 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨9, (-1), (-3)⟩), (1, .nonneg ⟨(-5), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk412 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨6, (-1), (-2)⟩),
    (2, .nonneg ⟨(-5), (-3), 3⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk413 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk414 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk415 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-9), 3⟩), (1, .pos ⟨5, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk416 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, 3, (-3)⟩), (1, .nonneg ⟨(-3), (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk417 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-9), 3⟩), (6, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨5, 3, (-3)⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n24_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk351
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk86, xy_fk131, xy_fk6, xy_fk353
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk193
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk205, xy_fk206
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk351
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk86, xy_fk131, xy_fk6, xy_fk353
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
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk351
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk40, xy_fk354, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk354, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk235, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk86, xy_fk137, xy_fk41, xy_fk212
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk35, xy_fk24, xy_fk215, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk354, xy_fk119
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk235, xy_fk96, xy_fk236
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218],
        xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk218],
        xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk107], xy_eP 0 [xy_fk368],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk235],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk238], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk353], xy_eP 0 [xy_fk353], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk369],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266], xy_eN (-1),
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk370], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk221], xy_eP 0 [xy_fk221],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk269], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk222], xy_eP 0 [xy_fk222],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk238], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk131],
        xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk353],
        xy_eP 0 [xy_fk353], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk271], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk355], xy_eP 0 [xy_fk355], xy_eP 0 [xy_fk126],
        xy_eN (-1), xy_eP 0 [xy_fk131], xy_eP 0 [xy_fk239],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eN (-1),
        xy_eP 0 [xy_fk371], xy_eP 0 [xy_fk353], xy_eP 0 [xy_fk353],
        xy_eP 0 [xy_fk364], xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n24 : BndCert :=
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n23
  xy_n24_leaf2)

/-- Defining equation for `xy_n24`. -/
lemma xy_n24_def : xy_n24 =
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n23
  xy_n24_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n25 : BndCert :=
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n21
    xy_n24)

/-- Defining equation for `xy_n25`. -/
lemma xy_n25_def : xy_n25 =
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n21
    xy_n24) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n26 : BndCert :=
  (.branch (.pos ⟨(-3), 1, 0⟩)
    xy_n13
    xy_n25)

/-- Defining equation for `xy_n26`. -/
lemma xy_n26_def : xy_n26 =
  (.branch (.pos ⟨(-3), 1, 0⟩)
    xy_n13
    xy_n25) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n27_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk373, xy_fk26, xy_fk34, xy_fk374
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk58, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk380
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk381, xy_fk109, xy_fk28, xy_fk382
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk381, xy_fk109, xy_fk28, xy_fk383
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk381, xy_fk33, xy_fk384, xy_fk385
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk381, xy_fk33, xy_fk384, xy_fk386
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk47, xy_fk40, xy_fk387, xy_fk388
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk47, xy_fk40, xy_fk387, xy_fk389
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk390, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk390, xy_fk24, xy_fk41, xy_fk97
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
            xy_fk4, xy_fk41, xy_fk393, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk393, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk380
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk394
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
        xy_eP 0 [xy_fk398], xy_eP 0 [xy_fk398], xy_eP 0 [xy_fk399],
        xy_eP 0 [xy_fk399], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk400], xy_eP 0 [xy_fk400], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk401], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk402],
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk403],
        xy_eP 0 [xy_fk403], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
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
        xy_eP 0 [xy_fk410], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk379],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk110],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk400], xy_eP 0 [xy_fk400],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk401],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk97], xy_eN (-1),
        xy_eP 0 [xy_fk411], xy_eN (-1), xy_eP 0 [xy_fk412], xy_eN (-1),
        xy_eP 0 [xy_fk413], xy_eP 0 [xy_fk413], xy_eP 0 [xy_fk414],
        xy_eP 0 [xy_fk414]])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n27_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk373, xy_fk26, xy_fk34, xy_fk374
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk376, xy_fk40, xy_fk109, xy_fk216
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk38, xy_fk58, xy_fk28, xy_fk378
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk381, xy_fk109, xy_fk28, xy_fk383
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk47, xy_fk40, xy_fk387, xy_fk388
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk47, xy_fk40, xy_fk387, xy_fk389
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk390, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk390, xy_fk24, xy_fk41, xy_fk97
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
            xy_fk4, xy_fk41, xy_fk393, xy_fk4, xy_fk18, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk393, xy_fk4, xy_fk18, xy_fk288
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk379, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk392, xy_fk196, xy_fk18, xy_fk415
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
        xy_eP 0 [xy_fk398], xy_eP 0 [xy_fk398], xy_eP 0 [xy_fk399],
        xy_eP 0 [xy_fk399], xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141],
        xy_eP 0 [xy_fk109], xy_eN (-1), xy_eP 0 [xy_fk110], xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk400], xy_eP 0 [xy_fk400], xy_eN (-1),
        xy_eP 0 [xy_fk416], xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk401],
        xy_eP 0 [xy_fk417], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk141], xy_eP 0 [xy_fk141], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk402], xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk403], xy_eP 0 [xy_fk403], xy_eN (-1), xy_eN (-1),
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
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk410], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk379], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk110], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk400],
        xy_eP 0 [xy_fk400], xy_eN (-1), xy_eP 0 [xy_fk416],
        xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk401], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk97], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk413],
        xy_eP 0 [xy_fk413], xy_eP 0 [xy_fk414], xy_eP 0 [xy_fk414]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n27 : BndCert :=
  (.branch (.nonneg ⟨(-5), (-3), 3⟩)
  xy_n27_leaf1
  xy_n27_leaf2)

/-- Defining equation for `xy_n27`. -/
lemma xy_n27_def : xy_n27 =
  (.branch (.nonneg ⟨(-5), (-3), 3⟩)
  xy_n27_leaf1
  xy_n27_leaf2) := rfl

end Papers.arxiv_2410_15329
