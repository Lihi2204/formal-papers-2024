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

public import Papers.arxiv_2410_15329.CertYZPart2

/-!
# Auxiliary Certificate Subtrees (Part 3) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk146 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨4, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk166 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, 1, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk193 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨4, 0, (-3)⟩), (3, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk241 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-8), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk242 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 1, 1⟩), (1, .pos ⟨(-9), 3, (-1)⟩), (4, .pos ⟨0, (-1), 1⟩),
    (4, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk243 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-10), 2, 0⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk244 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-6), 2, (-1)⟩), (1, .pos ⟨(-7), 1, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk245 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨4, 0, (-1)⟩),
    (1, .pos ⟨(-13), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk246 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk247 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩),
    (1, .nonneg ⟨(-5), 0, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk248 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 0, 1⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk249 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk250 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 0, 1⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk251 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk252 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩), (1, .nonneg ⟨4, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk253 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk254 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 1, 1⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩), (4, .pos ⟨0, (-1), 1⟩),
    (4, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk255 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-6), 2, (-1)⟩), (1, .pos ⟨(-7), 1, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩), (3, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk256 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-7), 1, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk257 : List (ℕ × LinAtom) :=
  [(7, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk258 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk259 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk260 : List (ℕ × LinAtom) :=
  [(5, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-5), 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk261 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨9, 1, (-3)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk262 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk263 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk264 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨8, 0, (-2)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk265 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨9, 1, (-3)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk266 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-2)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk267 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨7, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk268 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨4, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk269 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨5, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk270 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨6, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk271 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨6, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk272 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨5, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk273 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨4, 0, (-1)⟩), (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk274 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 3, (-3)⟩), (3, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk275 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, 4, (-4)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk276 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨1, 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk277 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨1, 5, (-5)⟩), (5, .nonneg ⟨(-1), (-2), 2⟩), (3, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk278 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk279 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-11), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk280 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-13), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk281 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨6, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk282 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk283 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-14), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk284 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk285 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-10), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk286 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-12), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk287 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .nonneg ⟨7, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk288 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-8), 1, 0⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n16_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk241
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk242
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk243
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk244
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk221, yz_fk245
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk119, yz_fk246, yz_fk159
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk241
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk24, yz_fk247, yz_fk166
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170],
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk177], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eN (-1),
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181], yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk248], yz_eP 0 [yz_fk248],
        yz_eP 0 [yz_fk249], yz_eP 0 [yz_fk184], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk250],
        yz_eP 0 [yz_fk250], yz_eP 0 [yz_fk251], yz_eP 0 [yz_fk187],
        yz_eP 0 [yz_fk187], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178],
        yz_eN (-1), yz_eP 0 [yz_fk190], yz_eP 0 [yz_fk225],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1),
        yz_eP 0 [yz_fk156], yz_eP 0 [yz_fk252], yz_eP 0 [yz_fk252],
        yz_eP 0 [yz_fk253], yz_eP 0 [yz_fk193], yz_eP 0 [yz_fk254],
        yz_eN (-1), yz_eP 0 [yz_fk255], yz_eP 0 [yz_fk156],
        yz_eP 0 [yz_fk198], yz_eP 0 [yz_fk198], yz_eP 0 [yz_fk220]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n16 : BndCert :=
  (.branch (.pos ⟨(-4), 0, 1⟩)
  yz_n15
  yz_n16_leaf2)

/-- Defining equation for `yz_n16`. -/
lemma yz_n16_def : yz_n16 =
  (.branch (.pos ⟨(-4), 0, 1⟩)
  yz_n15
  yz_n16_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n17_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk258, yz_fk114, yz_fk199, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk261
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk262, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk263], yz_eP 0 [yz_fk263], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk177], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk265], yz_eP 0 [yz_fk266],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk269], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264],
        yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk273], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eN (-1),
        yz_eN (-1), yz_eN (-1)])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n17_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk256, yz_fk47, yz_fk199, yz_fk257
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk258, yz_fk114, yz_fk199, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk274
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk261
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk262, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eP 0 [yz_fk275],
        yz_eP 0 [yz_fk276], yz_eP 0 [yz_fk276], yz_eP 0 [yz_fk170],
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk277],
        yz_eP 0 [yz_fk274], yz_eP 0 [yz_fk274], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176],
        yz_eP 0 [yz_fk177], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179],
        yz_eP 0 [yz_fk180], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk265], yz_eP 0 [yz_fk266],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk269], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264],
        yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk273], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eN (-1),
        yz_eN (-1), yz_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n17 : BndCert :=
  (.branch (.pos ⟨1, 2, (-2)⟩)
  yz_n17_leaf1
  yz_n17_leaf2)

/-- Defining equation for `yz_n17`. -/
lemma yz_n17_def : yz_n17 =
  (.branch (.pos ⟨1, 2, (-2)⟩)
  yz_n17_leaf1
  yz_n17_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n18_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk278, yz_fk199, yz_fk279
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk258, yz_fk114, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk258, yz_fk114, yz_fk199, yz_fk280
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk0, yz_fk281, yz_fk199, yz_fk282
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk161, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk157
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk119, yz_fk58, yz_fk30
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk259, yz_fk2, yz_fk199, yz_fk283
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk284, yz_fk199, yz_fk285
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk261
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk167, yz_fk168, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk262, yz_fk126, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk262, yz_fk126, yz_fk199, yz_fk286
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk126, yz_fk58, yz_fk46, yz_fk287, yz_fk199, yz_fk288
          ],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk170],
        yz_eP 0 [yz_fk170], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk116], yz_eP 0 [yz_fk116],
        yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk176], yz_eP 0 [yz_fk177],
        yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk179], yz_eP 0 [yz_fk180],
        yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk265], yz_eP 0 [yz_fk266], yz_eP 0 [yz_fk267],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk181], yz_eP 0 [yz_fk181],
        yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk269], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk187], yz_eP 0 [yz_fk187], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk188], yz_eP 0 [yz_fk188],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk178], yz_eP 0 [yz_fk264],
        yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk271], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk273], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk256]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n18 : BndCert :=
  (.branch (.pos ⟨(-7), 1, 0⟩)
  yz_n17
  yz_n18_leaf2)

/-- Defining equation for `yz_n18`. -/
lemma yz_n18_def : yz_n18 =
  (.branch (.pos ⟨(-7), 1, 0⟩)
  yz_n17
  yz_n18_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n19 : BndCert :=
  (.branch (.pos ⟨7, (-1), 0⟩)
    yz_n16
    yz_n18)

/-- Defining equation for `yz_n19`. -/
lemma yz_n19_def : yz_n19 =
  (.branch (.pos ⟨7, (-1), 0⟩)
    yz_n16
    yz_n18) := rfl

end Papers.arxiv_2410_15329
