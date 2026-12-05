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

public import Papers.arxiv_2410_15329.CertYZPart10

/-!
# Auxiliary Certificate Subtrees (Part 11) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk10 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-1), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk627 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, (-3), (-1)⟩), (2, .pos ⟨(-8), 6, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk628 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨5, (-3), (-1)⟩), (4, .pos ⟨(-7), 5, 0⟩),
    (5, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk629 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, (-3), (-1)⟩), (4, .pos ⟨(-4), 4, (-1)⟩),
    (7, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk630 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-9), 7, 0⟩), (1, .pos ⟨1, 0, 0⟩), (7, .nonneg ⟨5, (-3), (-1)⟩),
    (7, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk631 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-3)⟩), (1, .nonneg ⟨(-3), (-1), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk632 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), (-1), 2⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk633 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (3, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨0, 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk634 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk635 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-3)⟩), (2, .pos ⟨(-2), (-1), 2⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk636 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 0, 3⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk637 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨5, (-3), (-1)⟩), (4, .nonneg ⟨(-4), 4, (-1)⟩),
    (7, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk638 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨(-5), 3, 1⟩),
    (35, .pos ⟨0, (-1), 1⟩), (5, .pos ⟨7, 1, (-7)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk639 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 3, 1⟩), (4, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨5, 1, (-5)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk640 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-3)⟩), (2, .pos ⟨6, 1, (-6)⟩), (3, .pos ⟨(-5), 3, 1⟩),
    (12, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk641 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨(-5), 3, 1⟩),
    (35, .pos ⟨0, (-1), 1⟩), (5, .nonneg ⟨7, 1, (-7)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk642 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 3, 1⟩), (4, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨5, 1, (-5)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk643 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-3)⟩), (2, .nonneg ⟨6, 1, (-6)⟩), (3, .pos ⟨(-5), 3, 1⟩),
    (12, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk644 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 3, 1⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨5, (-1), (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk645 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-3)⟩), (2, .nonneg ⟨6, 0, (-5)⟩), (3, .pos ⟨(-5), 3, 1⟩),
    (10, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk646 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-3), (-1), 3⟩), (1, .pos ⟨5, 1, (-5)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk647 : List (ℕ × LinAtom) :=
  [(5, .nonneg ⟨(-3), (-1), 3⟩), (2, .pos ⟨6, 1, (-6)⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk648 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-5), 0, 3⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk649 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), (-1), 3⟩), (2, .pos ⟨4, 1, (-4)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk650 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, 1, (-5)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk651 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨8, 0, (-6)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk652 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨6, 1, (-6)⟩), (5, .nonneg ⟨(-3), (-1), 3⟩), (3, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk653 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-3), (-1), 3⟩), (2, .nonneg ⟨4, 1, (-4)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk654 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-1), 1, 0⟩), (7, .nonneg ⟨(-3), (-1), 3⟩),
    (3, .nonneg ⟨9, 0, (-7)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk655 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-3), (-1), 3⟩), (1, .nonneg ⟨5, (-1), (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk656 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨6, 0, (-5)⟩), (2, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-3), (-1), 3⟩),
    (5, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n40_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk10, yz_fk40, yz_fk160, yz_fk586
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk602
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk519, yz_fk627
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk628
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk629
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk580, yz_fk630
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk631, yz_fk39, yz_fk49, yz_fk498
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk632, yz_fk39, yz_fk379, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk633],
        yz_eP 0 [yz_fk633], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk634], yz_eP 0 [yz_fk634], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk72], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk586], yz_eP 0 [yz_fk586],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk635],
        yz_eP 0 [yz_fk635], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk636],
        yz_eP 0 [yz_fk636], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eN (-1), yz_eP 0 [yz_fk73],
        yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk622],
        yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk637], yz_eN (-1), yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n40_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk10, yz_fk40, yz_fk160, yz_fk586
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk631, yz_fk39, yz_fk49, yz_fk638
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk631, yz_fk39, yz_fk49, yz_fk498
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk639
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
            yz_fk24, yz_fk379, yz_fk632, yz_fk39, yz_fk379, yz_fk640
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk632, yz_fk39, yz_fk379, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk633],
        yz_eP 0 [yz_fk633], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk634], yz_eP 0 [yz_fk634], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk641], yz_eN (-1),
        yz_eP 0 [yz_fk642], yz_eN (-1), yz_eP 0 [yz_fk586],
        yz_eP 0 [yz_fk586], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk504],
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk643], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk635], yz_eP 0 [yz_fk635], yz_eN (-1),
        yz_eP 0 [yz_fk644], yz_eP 0 [yz_fk636], yz_eP 0 [yz_fk636],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk644], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk645],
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
@[expose] def yz_n40 : BndCert :=
  (.branch (.nonneg ⟨5, (-3), (-1)⟩)
  yz_n40_leaf1
  yz_n40_leaf2)

/-- Defining equation for `yz_n40`. -/
lemma yz_n40_def : yz_n40 =
  (.branch (.nonneg ⟨5, (-3), (-1)⟩)
  yz_n40_leaf1
  yz_n40_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n41_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk366,
            yz_fk40, yz_fk48, yz_fk367, yz_fk40, yz_fk49, yz_fk73
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk40, yz_fk51, yz_fk10, yz_fk40, yz_fk160, yz_fk586
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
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
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk51, yz_fk39, yz_fk497, yz_fk646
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
            yz_fk24, yz_fk379, yz_fk632, yz_fk39, yz_fk379, yz_fk647
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk632, yz_fk39, yz_fk379, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk379, yz_fk46, yz_fk39, yz_fk648, yz_fk649
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk633],
        yz_eP 0 [yz_fk633], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk172], yz_eP 0 [yz_fk172],
        yz_eP 0 [yz_fk634], yz_eP 0 [yz_fk634], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk173],
        yz_eP 0 [yz_fk173], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk171], yz_eP 0 [yz_fk171],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk175], yz_eP 0 [yz_fk175],
        yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk72], yz_eP 0 [yz_fk631],
        yz_eP 0 [yz_fk631], yz_eP 0 [yz_fk650], yz_eP 0 [yz_fk651],
        yz_eP 0 [yz_fk586], yz_eP 0 [yz_fk586], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk504], yz_eP 0 [yz_fk652],
        yz_eN (-1), yz_eP 0 [yz_fk653], yz_eP 0 [yz_fk654],
        yz_eP 0 [yz_fk635], yz_eP 0 [yz_fk635], yz_eN (-1),
        yz_eP 0 [yz_fk655], yz_eP 0 [yz_fk636], yz_eP 0 [yz_fk636],
        yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk655], yz_eP 0 [yz_fk394],
        yz_eP 0 [yz_fk394], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk511], yz_eP 0 [yz_fk656],
        yz_eP 0 [yz_fk73], yz_eP 0 [yz_fk397], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk75], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n41 : BndCert :=
  (.branch (.pos ⟨3, 1, (-3)⟩)
  yz_n40
  yz_n41_leaf2)

/-- Defining equation for `yz_n41`. -/
lemma yz_n41_def : yz_n41 =
  (.branch (.pos ⟨3, 1, (-3)⟩)
  yz_n40
  yz_n41_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n42 : BndCert :=
  (.branch (.pos ⟨(-3), (-1), 3⟩)
    yz_n39
    yz_n41)

/-- Defining equation for `yz_n42`. -/
lemma yz_n42_def : yz_n42 =
  (.branch (.pos ⟨(-3), (-1), 3⟩)
    yz_n39
    yz_n41) := rfl

end Papers.arxiv_2410_15329
