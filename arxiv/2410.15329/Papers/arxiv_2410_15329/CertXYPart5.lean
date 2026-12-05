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

public import Papers.arxiv_2410_15329.CertXYPart4

/-!
# Auxiliary Certificate Subtrees (Part 5) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk241 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 1, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk242 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 1⟩), (1, .pos ⟨7, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk243 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk244 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk245 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨10, 0, (-3)⟩), (3, .nonneg ⟨(-7), 1, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk246 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk247 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 2, 0⟩), (2, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk248 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk249 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨6, (-2), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk250 : List (ℕ × LinAtom) := [(1, .pos ⟨8, (-4), 0⟩), (4, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk251 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk252 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk253 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨7, (-5), 0⟩), (5, .pos ⟨(-2), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk254 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-6), 1, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk255 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-1)⟩), (1, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk256 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨7, 0, (-3)⟩),
    (3, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk257 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk258 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, (-3), 0⟩), (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk259 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk260 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨6, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk261 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 3, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk262 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨1, (-6), 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk263 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk264 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-5), 0⟩), (5, .pos ⟨(-2), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk265 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨6, (-6), 1⟩), (3, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk266 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨8, (-4), 0⟩), (4, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk267 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-2), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk268 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨7, (-7), 1⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk269 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk270 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk271 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-6), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk272 : List (ℕ × LinAtom) := [(1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨5, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk273 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-2), 1⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk274 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk275 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨3, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk276 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨13, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk277 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨10, 0, (-2)⟩), (2, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk278 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨5, 3, (-3)⟩),
    (3, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk279 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 2, (-2)⟩), (2, .pos ⟨3, (-1), 0⟩), (2, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk280 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨3, (-1), 0⟩), (1, .pos ⟨3, 2, (-2)⟩),
    (2, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk281 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 5, (-3)⟩), (5, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk282 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨1, (-6), 2⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk283 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (1, .pos ⟨3, (-1), 0⟩), (1, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk284 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 5, (-3)⟩), (5, .pos ⟨3, (-1), 0⟩), (3, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk285 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩), (1, .nonneg ⟨(-5), 0, 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n14_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk245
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk255, xy_fk132, xy_fk28, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk255, xy_fk132, xy_fk28, xy_fk256
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk258
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk259, xy_fk33, xy_fk260, xy_fk242
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk117],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk265], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk266], xy_eN (-1), xy_eP 0 [xy_fk267],
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk146],
        xy_eP 0 [xy_fk268], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1), xy_eN (-1),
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
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eP 0 [xy_fk272], xy_eP 0 [xy_fk272],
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
@[expose] def xy_n14_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk241, xy_fk9, xy_fk89, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk243, xy_fk0, xy_fk244, xy_fk245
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
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk132, xy_fk37, xy_fk254, xy_fk131, xy_fk37, xy_fk242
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
            xy_fk33, xy_fk133, xy_fk257, xy_fk40, xy_fk133, xy_fk242
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk259, xy_fk33, xy_fk260, xy_fk242
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk259, xy_fk33, xy_fk260, xy_fk276
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk133, xy_fk86, xy_fk95, xy_fk260, xy_fk277
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk97
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk278
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk279
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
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
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk95, xy_fk40, xy_fk96, xy_fk278
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk99
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk90, xy_fk35, xy_fk98, xy_fk96, xy_fk279
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk100, xy_fk18, xy_fk102
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk35, xy_fk103, xy_fk104, xy_fk280
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk103, xy_fk18, xy_fk32, xy_fk196, xy_fk281, xy_fk282
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106],
        xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk106], xy_eP 0 [xy_fk107],
        xy_eP 0 [xy_fk99], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk98], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk283],
        xy_eP 0 [xy_fk283], xy_eP 0 [xy_fk261], xy_eN (-1),
        xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk100], xy_eN (-1), xy_eP 0 [xy_fk109],
        xy_eP 0 [xy_fk113], xy_eP 0 [xy_fk99], xy_eP 0 [xy_fk99],
        xy_eP 0 [xy_fk262], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk284], xy_eP 0 [xy_fk284],
        xy_eP 0 [xy_fk117], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk263],
        xy_eP 0 [xy_fk263], xy_eP 0 [xy_fk264], xy_eP 0 [xy_fk265],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk266], xy_eN (-1),
        xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk267], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk119], xy_eP 0 [xy_fk119],
        xy_eP 0 [xy_fk146], xy_eP 0 [xy_fk268], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk100], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87],
        xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eP 0 [xy_fk87], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk100], xy_eP 0 [xy_fk269],
        xy_eP 0 [xy_fk269], xy_eP 0 [xy_fk270], xy_eP 0 [xy_fk270],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk285], xy_eN (-1),
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk261], xy_eN (-1), xy_eP 0 [xy_fk100],
        xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk100],
        xy_eN (-1), xy_eP 0 [xy_fk109], xy_eP 0 [xy_fk113], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk271],
        xy_eP 0 [xy_fk271], xy_eN (-1), xy_eP 0 [xy_fk95],
        xy_eP 0 [xy_fk255], xy_eP 0 [xy_fk255], xy_eP 0 [xy_fk126],
        xy_eP 0 [xy_fk273], xy_eP 0 [xy_fk111], xy_eP 0 [xy_fk111],
        xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk274], xy_eP 0 [xy_fk275],
        xy_eP 0 [xy_fk275], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk285],
        xy_eN (-1), xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129],
        xy_eP 0 [xy_fk129], xy_eP 0 [xy_fk129]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n14 : BndCert :=
  (.branch (.pos ⟨5, 0, (-1)⟩)
  xy_n14_leaf1
  xy_n14_leaf2)

/-- Defining equation for `xy_n14`. -/
lemma xy_n14_def : xy_n14 =
  (.branch (.pos ⟨5, 0, (-1)⟩)
  xy_n14_leaf1
  xy_n14_leaf2) := rfl

end Papers.arxiv_2410_15329
