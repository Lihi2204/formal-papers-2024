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

public import Papers.arxiv_2410_15329.CertYZPart9

/-!
# Auxiliary Certificate Subtrees (Part 10) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk576 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-7), 7, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk577 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, (-1), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-6), 4, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk578 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-8), 6, 0⟩),
    (9, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk579 : List (ℕ × LinAtom) :=
  [
    (8, .pos ⟨(-6), 6, (-1)⟩), (7, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (13, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk580 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-1), (-1)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk581 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨1, (-5), 3⟩), (6, .pos ⟨1, 0, 0⟩), (7, .pos ⟨3, (-1), (-1)⟩),
    (8, .pos ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk582 : List (ℕ × LinAtom) :=
  [
    (8, .pos ⟨(-9), 7, 0⟩), (7, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (21, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk583 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk584 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-2), 2, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk585 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-5), 1, 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk586 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨(-3), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk587 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), (-1), 3⟩), (1, .pos ⟨5, 1, (-5)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk588 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨1, 6, (-6)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨(-3), (-1), 3⟩),
    (3, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk589 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨1, 5, (-5)⟩), (5, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (10, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk590 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (1, .pos ⟨3, 1, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk591 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, 1, (-5)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk592 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .pos ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨8, 0, (-6)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk593 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨6, 1, (-6)⟩), (5, .pos ⟨(-3), (-1), 3⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk594 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), (-1), 3⟩), (2, .nonneg ⟨4, 1, (-4)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk595 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-1), 1, 0⟩), (7, .pos ⟨(-3), (-1), 3⟩),
    (3, .nonneg ⟨9, 0, (-7)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk596 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, (-1), (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk597 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨6, 0, (-5)⟩), (2, .pos ⟨1, 0, 0⟩), (5, .pos ⟨(-3), (-1), 3⟩),
    (5, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk598 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-7), 7, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk599 : List (ℕ × LinAtom) :=
  [
    (7, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩), (13, .pos ⟨3, (-1), (-1)⟩),
    (8, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk600 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨1, (-5), 3⟩), (6, .pos ⟨1, 0, 0⟩), (7, .pos ⟨3, (-1), (-1)⟩),
    (8, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk601 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (2, .nonneg ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-7), 7, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk602 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-5), 5, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk603 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-3), (-1), 3⟩), (9, .nonneg ⟨5, (-3), (-1)⟩),
    (5, .pos ⟨(-8), 6, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk604 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-6), 6, (-1)⟩), (1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩),
    (2, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk605 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩),
    (2, .pos ⟨(-7), 5, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk606 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-3), (-1), 3⟩), (11, .nonneg ⟨5, (-3), (-1)⟩),
    (10, .pos ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk607 : List (ℕ × LinAtom) :=
  [
    (10, .pos ⟨(-9), 7, 0⟩), (6, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-3), (-1), 3⟩),
    (21, .nonneg ⟨5, (-3), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk608 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-5), 3, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk609 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-4), 2, 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk610 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩), (2, .pos ⟨(-6), 5, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk611 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), (-1), 2⟩), (1, .nonneg ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk612 : List (ℕ × LinAtom) :=
  [(5, .pos ⟨(-3), (-1), 3⟩), (2, .pos ⟨6, 1, (-6)⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk613 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩),
    (2, .pos ⟨(-1), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk614 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), (-1), 3⟩), (2, .pos ⟨4, 1, (-4)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk615 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, 6, (-6)⟩), (2, .pos ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, (-3), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk616 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk617 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 5, (-5)⟩), (2, .pos ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk618 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (14, .pos ⟨(-3), (-1), 3⟩), (7, .nonneg ⟨5, (-3), (-1)⟩),
    (5, .nonneg ⟨1, 7, (-7)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk619 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), (-1), 2⟩), (1, .nonneg ⟨5, (-3), (-1)⟩), (1, .pos ⟨(-1), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk620 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-5), 0, 3⟩), (1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩),
    (2, .pos ⟨(-1), 5, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk621 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (2, .nonneg ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-7), 7, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk622 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 5, (-1)⟩), (1, .nonneg ⟨5, (-3), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk623 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), (-1), 3⟩), (3, .nonneg ⟨5, (-3), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩),
    (2, .nonneg ⟨(-6), 6, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk624 : List (ℕ × LinAtom) :=
  [
    (6, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-3), (-1), 3⟩), (11, .nonneg ⟨5, (-3), (-1)⟩),
    (10, .nonneg ⟨(-4), 4, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk625 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-3), (-1), 3⟩), (1, .pos ⟨(-5), 3, 1⟩), (2, .nonneg ⟨7, 0, (-5)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk626 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), (-1), 3⟩), (2, .nonneg ⟨4, (-1), (-2)⟩), (1, .pos ⟨(-5), 3, 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n38_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk81, yz_fk49, yz_fk601
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk81, yz_fk49, yz_fk577
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk602
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk603
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk604
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk605
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk606
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk607
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk76, yz_fk583, yz_fk608
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk496
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk609
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk76, yz_fk583, yz_fk608
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk498
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk585
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk562, yz_fk13, yz_fk2, yz_fk519, yz_fk610
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk586, yz_fk49, yz_fk163
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk587
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk611, yz_fk39, yz_fk379, yz_fk612
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk611, yz_fk39, yz_fk379, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk39, yz_fk613, yz_fk614
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk615], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk616],
        yz_eP 0 [yz_fk616], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk617], yz_eN (-1), yz_eP 0 [yz_fk618],
        yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171],
        yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk72],
        yz_eP 0 [yz_fk590], yz_eP 0 [yz_fk590], yz_eP 0 [yz_fk591],
        yz_eP 0 [yz_fk592], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk593],
        yz_eN (-1), yz_eP 0 [yz_fk594], yz_eP 0 [yz_fk595],
        yz_eP 0 [yz_fk619], yz_eP 0 [yz_fk619], yz_eN (-1),
        yz_eP 0 [yz_fk596], yz_eP 0 [yz_fk620], yz_eP 0 [yz_fk620],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk596], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk597],
        yz_eP 0 [yz_fk73], yz_eP 0 [yz_fk397], yz_eP 0 [yz_fk621],
        yz_eN (-1), yz_eP 0 [yz_fk622], yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk623], yz_eN (-1), yz_eP 0 [yz_fk624], yz_eN (-1),
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk75],
        yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n38_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk81, yz_fk49, yz_fk577
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk496
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk498
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk585
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk586, yz_fk49, yz_fk163
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk587
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk616], yz_eP 0 [yz_fk616],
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
        yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk72],
        yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk590], yz_eP 0 [yz_fk590],
        yz_eP 0 [yz_fk591], yz_eP 0 [yz_fk592], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk593], yz_eP 0 [yz_fk625], yz_eP 0 [yz_fk594],
        yz_eP 0 [yz_fk595], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk596], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eN (-1), yz_eP 0 [yz_fk626], yz_eN (-1),
        yz_eP 0 [yz_fk596], yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk597],
        yz_eP 0 [yz_fk73], yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk608], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n38 : BndCert :=
  (.branch (.nonneg ⟨5, (-3), (-1)⟩)
  yz_n38_leaf1
  yz_n38_leaf2)

/-- Defining equation for `yz_n38`. -/
lemma yz_n38_def : yz_n38 =
  (.branch (.nonneg ⟨5, (-3), (-1)⟩)
  yz_n38_leaf1
  yz_n38_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n39_leaf1 : BndCert :=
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
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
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
            yz_fk1, yz_fk49, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk40, yz_fk445, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk81, yz_fk49, yz_fk576
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk81, yz_fk49, yz_fk577
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk520
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk578
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk369
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk37, yz_fk51, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk579
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk521
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk581
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk582
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk14, yz_fk495, yz_fk496
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk11, yz_fk76, yz_fk583, yz_fk584
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk498
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk495, yz_fk0, yz_fk15, yz_fk497, yz_fk585
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk586, yz_fk49, yz_fk163
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk160, yz_fk24, yz_fk7, yz_fk525
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk587
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk528], yz_eP 0 [yz_fk529],
        yz_eN (-1), yz_eP 0 [yz_fk588], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk531], yz_eP 0 [yz_fk589],
        yz_eP 0 [yz_fk525], yz_eP 0 [yz_fk525], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk172], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk590],
        yz_eP 0 [yz_fk590], yz_eP 0 [yz_fk591], yz_eP 0 [yz_fk592],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk593], yz_eN (-1),
        yz_eP 0 [yz_fk594], yz_eP 0 [yz_fk595], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk596], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk596], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk597],
        yz_eP 0 [yz_fk73], yz_eP 0 [yz_fk397], yz_eP 0 [yz_fk598],
        yz_eN (-1), yz_eP 0 [yz_fk538], yz_eN (-1), yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk599], yz_eN (-1), yz_eP 0 [yz_fk600], yz_eN (-1),
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk75],
        yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n39 : BndCert :=
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n39_leaf1
  yz_n38)

/-- Defining equation for `yz_n39`. -/
lemma yz_n39_def : yz_n39 =
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n39_leaf1
  yz_n38) := rfl

end Papers.arxiv_2410_15329
