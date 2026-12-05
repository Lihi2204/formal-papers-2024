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

public import Papers.arxiv_2410_15329.CertYZPart17

/-!
# Auxiliary Certificate Subtrees (Part 18) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk741 : List (ℕ × LinAtom) :=
  [
    (8, .pos ⟨(-3), 1, 0⟩), (3, .pos ⟨0, 9, (-7)⟩), (7, .nonneg ⟨1, (-5), 3⟩),
    (17, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk742 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-2), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk744 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk745 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨(-9), 3, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk746 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-10), 2, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk747 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩),
    (4, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk748 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩),
    (8, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk750 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-11), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩),
    (12, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk751 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨(-6), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk752 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-3), 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk755 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, 9, (-7)⟩), (8, .pos ⟨(-3), 1, 0⟩), (7, .nonneg ⟨1, (-5), 3⟩),
    (17, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk759 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-3), 1, 0⟩), (2, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨3, 2, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk762 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨5, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk767 : List (ℕ × LinAtom) :=
  [
    (7, .pos ⟨(-3), 1, 0⟩), (2, .nonneg ⟨1, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨6, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk768 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (1, .nonneg ⟨1, (-5), 3⟩),
    (1, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk770 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .nonneg ⟨(-3), 2, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk771 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-6), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk773 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk777 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (2, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk779 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-9), 3, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk780 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-6), 2, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩),
    (8, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk781 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (4, .pos ⟨1, 0, 0⟩),
    (2, .pos ⟨(-7), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk782 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨0, 9, (-7)⟩), (14, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩),
    (3, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk783 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-7), 2, 0⟩), (1, .pos ⟨(-1), 5, (-3)⟩), (3, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk784 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-5), 5, (-3)⟩), (3, .pos ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk785 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-8), 2, 0⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk786 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 0, 1⟩), (3, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-9), 3, (-1)⟩),
    (3, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk787 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (1, .pos ⟨(-10), 2, 0⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk788 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-7), 1, 0⟩), (6, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk789 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨(-6), 2, (-1)⟩), (4, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk790 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-13), 3, 0⟩),
    (3, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk791 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-11), 1, 0⟩), (14, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk793 : List (ℕ × LinAtom) :=
  [
    (12, .nonneg ⟨(-6), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (4, .pos ⟨0, 5, (-3)⟩),
    (5, .pos ⟨(-1), 5, (-3)⟩), (15, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk795 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-6), 1, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk796 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨(-3), 2, (-1)⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk797 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, 9, (-7)⟩), (14, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩),
    (3, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk798 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), (-1), 1⟩), (1, .pos ⟨(-1), 5, (-3)⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk799 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-7), 0, 1⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk800 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨(-4), 1, 0⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk801 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-3), 2, (-1)⟩), (1, .nonneg ⟨5, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk802 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (4, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-6), 1, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk803 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (3, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨(-5), 5, (-3)⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk804 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (12, .pos ⟨(-6), 0, 1⟩), (4, .pos ⟨0, 5, (-3)⟩),
    (5, .pos ⟨(-1), 5, (-3)⟩), (15, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk805 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-5), 1, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk806 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨(-3), 0, 1⟩), (3, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-9), 3, (-1)⟩),
    (3, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk807 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨(-6), 2, (-1)⟩), (4, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk808 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (6, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-7), 1, 0⟩),
    (1, .nonneg ⟨5, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk916 : List (ℕ × LinAtom) :=
  [(6, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-13), 1, 0⟩), (1, .nonneg ⟨7, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk917 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨6, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk918 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, 0, (-1)⟩),
    (1, .pos ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk919 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, 9, (-7)⟩), (2, .nonneg ⟨7, (-1), 0⟩), (7, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk920 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 9, (-7)⟩), (2, .nonneg ⟨7, (-1), 0⟩), (7, .pos ⟨(-2), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk921 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-7), 1, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩), (1, .nonneg ⟨9, 0, (-1)⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n70_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk279
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk916
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk917, yz_fk199, yz_fk282
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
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
            yz_fk2, yz_fk58, yz_fk52, yz_fk918, yz_fk199, yz_fk285
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk286
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk287, yz_fk199, yz_fk288
          ],
        yz_eN (-1), yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk823],
        yz_eP 0 [yz_fk823], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk895],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk896], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk256]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n70_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk919
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk279
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk30
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk258, yz_fk53, yz_fk199, yz_fk916
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk917, yz_fk199, yz_fk282
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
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
            yz_fk2, yz_fk58, yz_fk52, yz_fk918, yz_fk199, yz_fk285
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk12
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk262, yz_fk122, yz_fk199, yz_fk286
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk287, yz_fk199, yz_fk288
          ],
        yz_eP 0 [yz_fk920], yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384],
        yz_eP 0 [yz_fk758], yz_eN (-1), yz_eP 0 [yz_fk912], yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eN (-1), yz_eP 0 [yz_fk828], yz_eN (-1), yz_eP 0 [yz_fk913],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk914], yz_eP 0 [yz_fk914],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk828], yz_eN (-1), yz_eP 0 [yz_fk913],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk895], yz_eP 0 [yz_fk267],
        yz_eP 0 [yz_fk267], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk268], yz_eP 0 [yz_fk268], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk896], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk270], yz_eP 0 [yz_fk270], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk921], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk897], yz_eP 0 [yz_fk897], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk272], yz_eP 0 [yz_fk272], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk778], yz_eN (-1), yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk221], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk256]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n70 : BndCert :=
  (.branch (.nonneg ⟨2, 1, (-1)⟩)
  yz_n70_leaf1
  yz_n70_leaf2)

/-- Defining equation for `yz_n70`. -/
lemma yz_n70_def : yz_n70 =
  (.branch (.nonneg ⟨2, 1, (-1)⟩)
  yz_n70_leaf1
  yz_n70_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n71 : BndCert :=
  (.branch (.pos ⟨(-7), 1, 0⟩)
    yz_n69
    yz_n70)

/-- Defining equation for `yz_n71`. -/
lemma yz_n71_def : yz_n71 =
  (.branch (.pos ⟨(-7), 1, 0⟩)
    yz_n69
    yz_n70) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n72 : BndCert :=
  (.branch (.pos ⟨7, (-1), 0⟩)
    yz_n63
    yz_n71)

/-- Defining equation for `yz_n72`. -/
lemma yz_n72_def : yz_n72 =
  (.branch (.pos ⟨7, (-1), 0⟩)
    yz_n63
    yz_n71) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n73_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk782
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk783
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk784
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk315
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk785
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk786
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk787
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk788, yz_fk789
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk788, yz_fk790
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk791
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk793, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk785
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk795, yz_fk796
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk797],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1), yz_eP 0 [yz_fk765],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk798], yz_eP 0 [yz_fk798],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk799], yz_eP 0 [yz_fk799],
        yz_eP 0 [yz_fk800], yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk801], yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk802], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk803], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk804],
        yz_eP 0 [yz_fk804], yz_eP 0 [yz_fk805], yz_eP 0 [yz_fk778],
        yz_eP 0 [yz_fk806], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk807],
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eP 0 [yz_fk808]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n73 : BndCert :=
  (.branch (.nonneg ⟨5, (-3), 1⟩)
  yz_n73_leaf1
  yz_n72)

/-- Defining equation for `yz_n73`. -/
lemma yz_n73_def : yz_n73 =
  (.branch (.nonneg ⟨5, (-3), 1⟩)
  yz_n73_leaf1
  yz_n72) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n74_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk741
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk517
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk742, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk742, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk744
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk745
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk746
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk747, yz_fk748
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk750
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk751, yz_fk752
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk755],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758],
        yz_eN (-1), yz_eP 0 [yz_fk759], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk762], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk762], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eN (-1),
        yz_eP 0 [yz_fk767], yz_eP 0 [yz_fk768], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk770], yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk771], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk773], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk777], yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk779],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk780], yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk781]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n74 : BndCert :=
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n74_leaf1
  yz_n73)

/-- Defining equation for `yz_n74`. -/
lemma yz_n74_def : yz_n74 =
  (.branch (.nonneg ⟨1, (-5), 3⟩)
  yz_n74_leaf1
  yz_n73) := rfl

end Papers.arxiv_2410_15329
