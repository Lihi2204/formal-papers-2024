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

public import Papers.arxiv_2410_15329.PolyhedralCert

/-!
# Auxiliary Certificate Subtrees (Part 1) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Zero-bound leaf entry abbreviation for `CertSwapYZ`. -/
abbrev yz_e0 : ActiveEntry := ⟨0, []⟩
/-- Unpruned leaf entry abbreviation for `CertSwapYZ`. -/
abbrev yz_eN (q : ℤ) : ActiveEntry := ⟨q, []⟩
/-- Farkas-pruned leaf entry abbreviation for `CertSwapYZ`. -/
abbrev yz_eP (q : ℤ) (ps : List (List (ℕ × LinAtom))) : ActiveEntry := ⟨q, ps⟩

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk0 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-1), 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk2 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk3 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk5 : List (ℕ × LinAtom) := [(1, .pos ⟨0, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk7 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk11 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk12 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk24 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, 0, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk28 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, (-2)⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk30 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk40 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 2, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk46 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-1), 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk47 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 0, (-1)⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk48 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-1), 0, 0⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk49 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-2), 0, 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk50 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk51 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk52 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk53 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk54 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk55 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk56 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk57 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-2), 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk58 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-4), 0, 0⟩), (4, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk59 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 1, 0⟩), (3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk60 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 2, (-2)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk61 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk62 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-1), 1⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk63 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-1), (-1), 1⟩),
    (1, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk64 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk65 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk66 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk67 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-2), 2, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk68 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk69 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk70 : List (ℕ × LinAtom) := [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk71 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-2), 0⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk72 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-1), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk73 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk74 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 2, (-1)⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk75 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-1), (-1)⟩), (3, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk76 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 0, (-2)⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk77 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk78 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk79 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk80 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk81 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk82 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk83 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .nonneg ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk84 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨0, 5, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk85 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (3, .pos ⟨1, 1, (-1)⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk86 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨(-3), 3, (-1)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk87 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (9, .pos ⟨1, 1, (-1)⟩),
    (2, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk88 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .pos ⟨3, 1, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk89 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨2, 1, (-2)⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩),
    (7, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk90 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (3, .nonneg ⟨1, 2, (-2)⟩), (1, .pos ⟨1, 0, 0⟩),
    (4, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk91 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩),
    (1, .nonneg ⟨1, 3, (-3)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk92 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk93 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨1, 0, 0⟩), (7, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨2, 1, (-2)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk94 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-3)⟩), (1, .nonneg ⟨0, (-5), 3⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk95 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 1⟩), (2, .nonneg ⟨0, (-5), 3⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩),
    (6, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk96 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-2), 0⟩), (1, .pos ⟨(-3), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk97 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk98 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨3, (-2), 0⟩), (2, .pos ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk99 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (2, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk100 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk101 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, (-3), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩), (1, .pos ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk102 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-3), 0⟩), (1, .pos ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk103 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-3), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk104 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-3)⟩), (3, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-5), 3, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk105 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk106 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, 1, (-3)⟩),
    (1, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk107 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-2)⟩), (2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk108 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .nonneg ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk109 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk110 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 0, 1⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨2, 1, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk111 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-3)⟩), (3, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk112 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk113 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk114 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk115 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk116 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨3, 1, (-3)⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk117 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-6), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk118 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-2), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk119 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨4, 0, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk120 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (2, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨2, 1, (-2)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk121 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-2), 1, 0⟩),
    (3, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk122 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk123 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-2), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩),
    (1, .pos ⟨0, (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk124 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-1), 0⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk125 : List (ℕ × LinAtom) := [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk126 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .nonneg ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk127 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-1), 0⟩), (1, .pos ⟨(-7), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk128 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, (-1), 0⟩), (1, .pos ⟨(-5), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk129 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-1), 0⟩), (1, .pos ⟨(-6), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk130 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk131 : List (ℕ × LinAtom) := [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨3, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk132 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨5, 0, (-1)⟩), (1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk133 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-5), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .nonneg ⟨4, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n0 : BndCert :=
  (.branch (.nonneg ⟨2, (-1), 0⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk53], yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk54
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk57
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk51
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk59
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eN (-6), yz_eP 0 [yz_fk60], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk63], yz_eP 0 [yz_fk64],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk65],
        yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk66], yz_eP 0 [yz_fk52], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk65], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk50]])
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51],
        yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eP 0 [yz_fk68],
        yz_eP 0 [yz_fk53], yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk51
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eP 0 [yz_fk60],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk69],
        yz_eP 0 [yz_fk69], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk65],
        yz_eN (-6), yz_eN (-6), yz_eN (-6)]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n1 : BndCert :=
  (.branch (.nonneg ⟨5, (-3), 0⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk102
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk103, yz_fk28
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk88
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk92], yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]])
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk88
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk92], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk104],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n2 : BndCert :=
  (.branch (.nonneg ⟨3, (-3), 1⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk100
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk101
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk88
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk92], yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk78], yz_eP 0 [yz_fk82],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]])
    yz_n1)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n3 : BndCert :=
  (.branch (.nonneg ⟨3, (-2), 0⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk96
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk97
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk98
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk88
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk92], yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk99], yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]])
    yz_n2)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n4 : BndCert :=
  (.branch (.nonneg ⟨0, (-5), 3⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk83,
            yz_fk40, yz_fk48, yz_fk84
          ],
        yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk85
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk86
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk87
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk88
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk79, yz_fk89
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eP 0 [yz_fk90],
        yz_eN (-6), yz_eP 0 [yz_fk91], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk92], yz_eN (-6), yz_eP 0 [yz_fk93], yz_eP 0 [yz_fk94],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk95], yz_eN (-6), yz_eP 0 [yz_fk67], yz_eP 0 [yz_fk78],
        yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]])
    yz_n3)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n5 : BndCert :=
  (.branch (.nonneg ⟨3, (-1), (-1)⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk72
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk73
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk75
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk77, yz_fk28
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk76, yz_fk77, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk79, yz_fk78
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk81], yz_eN (-6), yz_eP 0 [yz_fk67],
        yz_eN (-6), yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk82], yz_eP 0 [yz_fk50]])
    yz_n4)

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n6 : BndCert :=
  (.branch (.nonneg ⟨2, 0, (-1)⟩)
    yz_n5
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk50],
        yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52],
        yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk82], yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk55
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk74
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk82, yz_fk58, yz_fk105
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk106
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk24, yz_fk79, yz_fk107
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk108], yz_eP 0 [yz_fk109], yz_eP 0 [yz_fk110],
        yz_eP 0 [yz_fk111], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6),
        yz_eP 0 [yz_fk112], yz_eP 0 [yz_fk80], yz_eP 0 [yz_fk80],
        yz_eP 0 [yz_fk52], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk67],
        yz_eP 0 [yz_fk112], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk50]]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n7 : BndCert :=
  (.branch (.nonneg ⟨3, 0, (-1)⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113],
        yz_e0, yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk114], yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk115
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk116
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk117
          ],
        yz_e0, yz_e0, yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk118],
        yz_eP 0 [yz_fk119], yz_eP 0 [yz_fk120], yz_eP 0 [yz_fk121],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk122],
        yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk123],
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk113]])
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113],
        yz_e0, yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk122], yz_eP 0 [yz_fk114], yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk115
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk116
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk117
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk124
          ],
        yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk61],
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk118], yz_eP 0 [yz_fk119],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eN (-6),
        yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk123], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk113]]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n8 : BndCert :=
  (.branch (.nonneg ⟨5, (-1), 0⟩)
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_e0, yz_e0, yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk114], yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk30
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk127
          ],
        yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk114, yz_fk58, yz_fk128
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk116
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk129
          ],
        yz_e0, yz_e0, yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk118],
        yz_eP 0 [yz_fk119], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eN (-6), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eN (-6),
        yz_eN (-6), yz_eN (-6)])
    (.leaf [] [
        yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
        yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
        yz_e0, yz_e0, yz_e0, yz_eN (-36), yz_eN (-36), yz_eN (-36),
        yz_eP 0 [yz_fk126], yz_eP 0 [yz_fk114], yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk30
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk127
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk116
          ],
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk51,
            yz_fk24, yz_fk49, yz_fk12
          ],
        yz_e0, yz_e0,
        yz_eP 6
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
        yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk61], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk118],
        yz_eP 0 [yz_fk119], yz_eP 0 [yz_fk130], yz_eP 0 [yz_fk130],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk132],
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk133]]))

end Papers.arxiv_2410_15329
