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

public import Papers.arxiv_2410_15329.CertYZPart8

/-!
# Auxiliary Certificate Subtrees (Part 9) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk13 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-3), 0⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk516 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨0, 9, (-7)⟩), (7, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (8, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk517 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk518 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 8, (-6)⟩), (2, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk519 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk520 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨(-5), 5, (-1)⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk521 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨(-7), 5, 0⟩), (3, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk522 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨(-4), 4, (-1)⟩),
    (3, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk523 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨5, 3, (-5)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk524 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (3, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨4, 2, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk525 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk526 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (8, .nonneg ⟨5, 0, (-3)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk528 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, 9, (-7)⟩), (7, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (8, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk529 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (8, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨1, 4, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk530 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 2, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk531 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 8, (-6)⟩), (2, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk532 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, 5, (-5)⟩), (2, .nonneg ⟨1, (-5), 3⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk533 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨2, 4, (-4)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk534 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨5, 3, (-5)⟩), (1, .nonneg ⟨1, (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk535 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (4, .nonneg ⟨4, 2, (-4)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk536 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨2, 1, (-2)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk537 : List (ℕ × LinAtom) :=
  [
    (15, .pos ⟨(-3), 1, 1⟩), (8, .pos ⟨5, 0, (-3)⟩), (3, .nonneg ⟨1, (-5), 3⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk538 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-5), 5, (-1)⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk539 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩),
    (3, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk553 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, 8, (-6)⟩), (3, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk554 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-1), 4, (-2)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk555 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (8, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨(-7), 7, (-1)⟩), (24, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk556 : List (ℕ × LinAtom) :=
  [
    (18, .pos ⟨2, 0, (-1)⟩), (6, .nonneg ⟨0, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩),
    (5, .pos ⟨(-8), 6, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk557 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨2, 0, (-1)⟩), (1, .pos ⟨(-6), 6, (-1)⟩), (1, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk558 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 5, 0⟩),
    (3, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk559 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 0⟩),
    (9, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk560 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (3, .pos ⟨2, 0, (-1)⟩), (1, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk561 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-9), 7, 0⟩), (7, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 0, 0⟩),
    (21, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk562 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk563 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-6), 5, 0⟩), (3, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk564 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (14, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨4, 2, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk565 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨1, 2, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk566 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 8, (-6)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk567 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨3, 5, (-5)⟩), (2, .nonneg ⟨0, (-5), 3⟩),
    (6, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk568 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (8, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨2, 4, (-4)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk569 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 4, (-2)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk570 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨4, 2, (-4)⟩), (4, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (14, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk571 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨5, 0, (-3)⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk572 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 1⟩), (8, .nonneg ⟨0, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (5, .nonneg ⟨(-7), 7, (-1)⟩), (24, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk573 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, (-1), 1⟩), (3, .pos ⟨2, 0, (-1)⟩),
    (1, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk574 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (3, .pos ⟨2, 0, (-1)⟩), (1, .nonneg ⟨0, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk575 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (7, .pos ⟨1, 0, 0⟩), (9, .pos ⟨2, 0, (-1)⟩),
    (5, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n35_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk516
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk517
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk97
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk421, yz_fk409, yz_fk51, yz_fk518
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk97
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk99, yz_fk49, yz_fk424
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk520
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk521
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk425, yz_fk522
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk78, yz_fk370, yz_fk371
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk496
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk78, yz_fk76, yz_fk497, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk498
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk92, yz_fk49, yz_fk523
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk92, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk524
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk525
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk499
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk78, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk78, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk526, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk528], yz_eP 0 [yz_fk529],
        yz_eP 0 [yz_fk530], yz_eP 0 [yz_fk530], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk531], yz_eP 0 [yz_fk532],
        yz_eP 0 [yz_fk525], yz_eP 0 [yz_fk525], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk533], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk96],
        yz_eP 0 [yz_fk96], yz_eP 0 [yz_fk88], yz_eP 0 [yz_fk88],
        yz_eP 0 [yz_fk502], yz_eP 0 [yz_fk503], yz_eP 0 [yz_fk534],
        yz_eN (-1), yz_eP 0 [yz_fk535], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk536],
        yz_eP 0 [yz_fk536], yz_eP 0 [yz_fk537], yz_eP 0 [yz_fk537],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk509], yz_eP 0 [yz_fk509],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eP 0 [yz_fk510], yz_eP 0 [yz_fk509],
        yz_eP 0 [yz_fk509], yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk512], yz_eP 0 [yz_fk97],
        yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk538],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk539], yz_eP 0 [yz_fk513], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk98], yz_eP 0 [yz_fk98], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n35 : BndCert :=
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n35_leaf1
  yz_n34)

/-- Defining equation for `yz_n35`. -/
lemma yz_n35_def : yz_n35 =
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n35_leaf1
  yz_n34) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n36 : BndCert :=
  (.branch (.pos ⟨(-3), 2, 0⟩)
    yz_n33
    yz_n35)

/-- Defining equation for `yz_n36`. -/
lemma yz_n36_def : yz_n36 =
  (.branch (.pos ⟨(-3), 2, 0⟩)
    yz_n33
    yz_n35) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n37_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk86
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk366, yz_fk90, yz_fk49, yz_fk443
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk421, yz_fk409, yz_fk51, yz_fk553
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk86
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk554
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk95, yz_fk49, yz_fk555
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk95, yz_fk49, yz_fk449
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk451
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk556
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk557
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk558
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk559, yz_fk560
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk559, yz_fk561
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk78, yz_fk370, yz_fk371
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk496
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk78, yz_fk76, yz_fk497, yz_fk30
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk498
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk413, yz_fk24, yz_fk562, yz_fk458
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk13, yz_fk2, yz_fk519, yz_fk563
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk92, yz_fk49, yz_fk459
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk92, yz_fk49, yz_fk163
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk564
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk460
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk499
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk78, yz_fk24, yz_fk380, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk78, yz_fk24, yz_fk380, yz_fk500
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk94, yz_fk380, yz_fk527
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk84],
        yz_eP 0 [yz_fk565], yz_eP 0 [yz_fk565], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk463],
        yz_eN (-1), yz_eP 0 [yz_fk566], yz_eP 0 [yz_fk465],
        yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk460], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eP 0 [yz_fk567], yz_eN (-1),
        yz_eP 0 [yz_fk568], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk463], yz_eN (-1), yz_eP 0 [yz_fk569],
        yz_eP 0 [yz_fk469], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk470], yz_eP 0 [yz_fk470],
        yz_eP 0 [yz_fk88], yz_eP 0 [yz_fk88], yz_eP 0 [yz_fk502],
        yz_eP 0 [yz_fk503], yz_eP 0 [yz_fk471], yz_eN (-1),
        yz_eP 0 [yz_fk570], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk89], yz_eP 0 [yz_fk89],
        yz_eP 0 [yz_fk571], yz_eP 0 [yz_fk571], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk509], yz_eP 0 [yz_fk509], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk472],
        yz_eP 0 [yz_fk510], yz_eP 0 [yz_fk509], yz_eP 0 [yz_fk509],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511],
        yz_eP 0 [yz_fk512], yz_eP 0 [yz_fk86], yz_eP 0 [yz_fk397],
        yz_eP 0 [yz_fk572], yz_eN (-1), yz_eP 0 [yz_fk474],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk573], yz_eN (-1),
        yz_eP 0 [yz_fk574], yz_eP 0 [yz_fk513], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk575], yz_eP 0 [yz_fk575], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n37 : BndCert :=
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n36
  yz_n37_leaf2)

/-- Defining equation for `yz_n37`. -/
lemma yz_n37_def : yz_n37 =
  (.branch (.pos ⟨0, 5, (-3)⟩)
  yz_n36
  yz_n37_leaf2) := rfl

end Papers.arxiv_2410_15329
