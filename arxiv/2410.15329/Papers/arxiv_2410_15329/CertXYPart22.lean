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

public import Papers.arxiv_2410_15329.CertXYPart21

/-!
# Auxiliary Certificate Subtrees (Part 22) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk10 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨1, (-1), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk753 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (3, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk754 : List (ℕ × LinAtom) :=
  [
    (9, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨13, 0, (-3)⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk755 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-2), 1, 0⟩), (5, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (1, .nonneg ⟨3, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk756 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨7, (-7), 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨0, 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk757 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 0, 1⟩), (3, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk758 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-3), (-2), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (1, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk759 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-7), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 3, (-1)⟩),
    (3, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk760 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (3, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk761 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-5), 3, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk762 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨3, (-1), (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk763 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 3, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk764 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-4), 0, 2⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk765 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨2, 0, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk766 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (5, .nonneg ⟨(-5), 3, 1⟩), (4, .pos ⟨6, 0, (-5)⟩),
    (15, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk767 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-1), 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk768 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk769 : List (ℕ × LinAtom) :=
  [
    (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨3, (-3), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk770 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, (-1), (-3)⟩), (1, .nonneg ⟨(-5), 3, 1⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk771 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk772 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk773 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 0, 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk774 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨4, 0, (-4)⟩), (4, .pos ⟨0, (-1), 1⟩), (4, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk775 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 2, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk776 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨1, 1, (-1)⟩), (1, .nonneg ⟨0, (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk777 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk778 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-2), 2⟩), (1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk779 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-5), 3, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk780 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk781 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .nonneg ⟨2, (-5), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk782 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk783 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-2), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk784 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨1, (-5), 3⟩), (1, .nonneg ⟨(-5), 3, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk785 : List (ℕ × LinAtom) :=
  [
    (10, .pos ⟨5, 0, (-3)⟩), (9, .nonneg ⟨1, (-4), 2⟩), (1, .pos ⟨1, 0, 0⟩),
    (12, .nonneg ⟨(-5), 3, 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk786 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-3)⟩), (5, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-5), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk787 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-1), (-2), 2⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk788 : List (ℕ × LinAtom) :=
  [
    (5, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨5, 0, (-3)⟩), (3, .nonneg ⟨(-5), 3, 1⟩),
    (2, .nonneg ⟨0, (-7), 5⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk789 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (2, .nonneg ⟨1, 1, (-1)⟩), (1, .pos ⟨0, (-4), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk790 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk791 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-5), 3⟩), (2, .pos ⟨(-1), 1, 0⟩), (3, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk792 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨5, 0, (-3)⟩), (2, .nonneg ⟨(-5), 3, 1⟩), (1, .nonneg ⟨0, (-6), 4⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk793 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-1), 1⟩), (3, .pos ⟨3, (-1), (-1)⟩),
    (2, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk794 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk795 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 2, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk796 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-4), 2, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk797 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 3, (-1)⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk798 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), (-2), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk799 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨5, 0, (-3)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-3), (-2), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk800 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), (-2), 2⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk801 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk802 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨2, 1, (-2)⟩), (1, .nonneg ⟨(-4), (-2), 4⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk803 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), (-3), 5⟩), (2, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨(-5), 3, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk804 : List (ℕ × LinAtom) := [(1, .pos ⟨(-4), 0, 2⟩), (2, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk805 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (1, .pos ⟨(-2), (-1), 2⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk806 : List (ℕ × LinAtom) := [(1, .pos ⟨(-5), 0, 3⟩), (1, .pos ⟨5, 0, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk807 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 3, 1⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨5, (-1), (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk808 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), (-1), 2⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨4, (-1), (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk809 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨9, 0, (-7)⟩), (7, .nonneg ⟨(-2), (-1), 2⟩), (3, .pos ⟨1, 0, 0⟩),
    (7, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk810 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨8, 0, (-6)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk811 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk812 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨5, 0, (-3)⟩), (1, .nonneg ⟨1, 3, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk813 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 0, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk814 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨1, 5, (-5)⟩), (15, .nonneg ⟨(-2), (-1), 2⟩), (5, .pos ⟨5, 0, (-3)⟩),
    (2, .pos ⟨1, 0, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk815 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 4, (-4)⟩), (2, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨3, (-1), (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk816 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), (-1), 2⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk817 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-2), (-3), 2⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩),
    (2, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk818 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨2, 1, (-2)⟩)]

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n62_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk86,
            xy_fk0, xy_fk89, xy_fk560, xy_fk9, xy_fk89, xy_fk738
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk46, xy_fk34, xy_fk706
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk707
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk473, xy_fk9, xy_fk109, xy_fk708
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk709
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk372,
            xy_fk9, xy_fk34, xy_fk372, xy_fk26, xy_fk375, xy_fk67
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk35, xy_fk26, xy_fk377, xy_fk710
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
            xy_fk33, xy_fk711, xy_fk446, xy_fk40, xy_fk711, xy_fk712
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk711, xy_fk446, xy_fk40, xy_fk711, xy_fk738
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk711, xy_fk86, xy_fk40, xy_fk740, xy_fk43
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk711, xy_fk753, xy_fk33, xy_fk732, xy_fk738
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk86,
            xy_fk33, xy_fk711, xy_fk753, xy_fk33, xy_fk732, xy_fk754
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk740, xy_fk43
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
            xy_fk4, xy_fk41, xy_fk86, xy_fk45, xy_fk41, xy_fk741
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
            xy_fk40, xy_fk90, xy_fk86, xy_fk40, xy_fk740, xy_fk43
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
        xy_eP 0 [xy_fk218], xy_eP 0 [xy_fk44], xy_eP 0 [xy_fk755],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk235],
        xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk206], xy_eP 0 [xy_fk220],
        xy_eP 0 [xy_fk220], xy_eP 0 [xy_fk238], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk742], xy_eP 0 [xy_fk742], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk103],
        xy_eP 0 [xy_fk103], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk717],
        xy_eP 0 [xy_fk717], xy_eP 0 [xy_fk718], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk404],
        xy_eP 0 [xy_fk404], xy_eP 0 [xy_fk97], xy_eP 0 [xy_fk97],
        xy_eP 0 [xy_fk43], xy_eP 0 [xy_fk43], xy_eP 0 [xy_fk720],
        xy_eP 0 [xy_fk756], xy_eP 0 [xy_fk405], xy_eP 0 [xy_fk405],
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk406], xy_eP 0 [xy_fk406],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407], xy_eP 0 [xy_fk407],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk408],
        xy_eP 0 [xy_fk408], xy_eP 0 [xy_fk757], xy_eP 0 [xy_fk757],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk743],
        xy_eP 0 [xy_fk743], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125], xy_eP 0 [xy_fk125],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk38],
        xy_eP 0 [xy_fk38], xy_eP 0 [xy_fk238], xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk239], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk742], xy_eP 0 [xy_fk742], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132], xy_eP 0 [xy_fk132],
        xy_eP 0 [xy_fk723], xy_eP 0 [xy_fk758], xy_eN (-1),
        xy_eP 0 [xy_fk239], xy_eP 0 [xy_fk437], xy_eP 0 [xy_fk437],
        xy_eP 0 [xy_fk759], xy_eP 0 [xy_fk759], xy_eP 0 [xy_fk742],
        xy_eP 0 [xy_fk742], xy_eP 0 [xy_fk752], xy_eN (-1),
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk67],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726],
        xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726],
        xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726],
        xy_eP 0 [xy_fk726], xy_eP 0 [xy_fk726]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n62 : BndCert :=
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n61
  xy_n62_leaf2)

/-- Defining equation for `xy_n62`. -/
lemma xy_n62_def : xy_n62 =
  (.branch (.pos ⟨0, (-3), 1⟩)
  xy_n61
  xy_n62_leaf2) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n63 : BndCert :=
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n60
    xy_n62)

/-- Defining equation for `xy_n63`. -/
lemma xy_n63_def : xy_n63 =
  (.branch (.pos ⟨0, 3, (-1)⟩)
    xy_n60
    xy_n62) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n64 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
    xy_n59
    xy_n63)

/-- Defining equation for `xy_n64`. -/
lemma xy_n64_def : xy_n64 =
  (.branch (.pos ⟨2, (-1), 0⟩)
    xy_n59
    xy_n63) := rfl

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n65 : BndCert :=
  (.branch (.pos ⟨(-2), 1, 0⟩)
    xy_n26
    xy_n64)

/-- Defining equation for `xy_n65`. -/
lemma xy_n65_def : xy_n65 =
  (.branch (.pos ⟨(-2), 1, 0⟩)
    xy_n26
    xy_n64) := rfl

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n66_leaf1 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk760, xy_fk26, xy_fk34, xy_fk761
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk761
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk766
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk761
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk770
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk770
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk770
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk778, xy_fk777, xy_fk291, xy_fk21
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk84, xy_fk291, xy_fk779
          ],
        xy_e0, xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk782],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eP 0 [xy_fk784], xy_eN (-1), xy_eP 0 [xy_fk785],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk786],
        xy_eP 0 [xy_fk786], xy_eN (-1), xy_eP 0 [xy_fk784],
        xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk787], xy_eP 0 [xy_fk784],
        xy_eN (-1), xy_eP 0 [xy_fk788], xy_eP 0 [xy_fk789], xy_eN (-1),
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790],
        xy_eN (-1), xy_eP 0 [xy_fk792], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795],
        xy_eP 0 [xy_fk795], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eN (-1), xy_eP 0 [xy_fk802], xy_eN (-1),
        xy_eP 0 [xy_fk803], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk805], xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk807], xy_eN (-1)])

/-- Auxiliary leaf subtree for `CertSwapXY`. -/
@[expose] def xy_n66_leaf2 : BndCert :=
  (.leaf [] [
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk760, xy_fk26, xy_fk34, xy_fk761
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk761
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk246,
            xy_fk9, xy_fk34, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42, xy_fk9, xy_fk93, xy_fk763
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk764, xy_fk0, xy_fk765, xy_fk766
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk761
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73, xy_fk9, xy_fk74, xy_fk762
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk61, xy_fk9, xy_fk767, xy_fk768
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73, xy_fk40, xy_fk28, xy_fk770
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk75, xy_fk771, xy_fk28, xy_fk808
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk769
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk73, xy_fk40, xy_fk28, xy_fk770
          ],
        xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk770
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk773,
            xy_fk33, xy_fk28, xy_fk81, xy_fk33, xy_fk774, xy_fk809
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk764, xy_fk42, xy_fk774, xy_fk810
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk775, xy_fk24, xy_fk41, xy_fk391
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk10, xy_fk18, xy_fk811
          ],
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk800, xy_fk40, xy_fk812, xy_fk813
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk772
          ],
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk42, xy_fk776, xy_fk291, xy_fk814
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0,
        xy_eP 1
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk777, xy_fk18, xy_fk32, xy_fk84, xy_fk291, xy_fk815
          ],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780], xy_eP 0 [xy_fk780],
        xy_eP 0 [xy_fk781], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk782],
        xy_eP 0 [xy_fk782], xy_eP 0 [xy_fk783], xy_eP 0 [xy_fk783],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk785],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk772], xy_eP 0 [xy_fk786],
        xy_eP 0 [xy_fk786], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk791], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk789], xy_eP 0 [xy_fk816], xy_eP 0 [xy_fk790],
        xy_eP 0 [xy_fk791], xy_eP 0 [xy_fk790], xy_eN (-1),
        xy_eP 0 [xy_fk85], xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk793], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk795], xy_eP 0 [xy_fk795],
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eN (-1), xy_eP 0 [xy_fk796], xy_eP 0 [xy_fk796],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk797],
        xy_eP 0 [xy_fk797], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118], xy_eP 0 [xy_fk118],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-1),
        xy_eN (-1), xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eN (-1), xy_eN (-1), xy_eP 0 [xy_fk798],
        xy_eN (-1), xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk790], xy_eP 0 [xy_fk799], xy_eP 0 [xy_fk800],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90], xy_eP 0 [xy_fk90],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801], xy_eP 0 [xy_fk801],
        xy_eP 0 [xy_fk801], xy_eN (-1), xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk803], xy_eP 0 [xy_fk804], xy_eP 0 [xy_fk804],
        xy_eP 0 [xy_fk811], xy_eP 0 [xy_fk811], xy_eN (-1), xy_eN (-1),
        xy_eP 0 [xy_fk800], xy_eP 0 [xy_fk817], xy_eP 0 [xy_fk794],
        xy_eP 0 [xy_fk794], xy_eP 0 [xy_fk806], xy_eP 0 [xy_fk806],
        xy_eP 0 [xy_fk818], xy_eP 0 [xy_fk818], xy_eP 0 [xy_fk807],
        xy_eN (-1)])

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n66 : BndCert :=
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n66_leaf1
  xy_n66_leaf2)

/-- Defining equation for `xy_n66`. -/
lemma xy_n66_def : xy_n66 =
  (.branch (.pos ⟨2, 1, (-2)⟩)
  xy_n66_leaf1
  xy_n66_leaf2) := rfl

end Papers.arxiv_2410_15329
