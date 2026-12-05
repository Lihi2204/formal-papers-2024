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
# Auxiliary Certificate Subtrees (Part 1) for `CertXY`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapXY`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Zero-bound leaf entry abbreviation for `CertSwapXY`. -/
abbrev xy_e0 : ActiveEntry := ⟨0, []⟩
/-- Unpruned leaf entry abbreviation for `CertSwapXY`. -/
abbrev xy_eN (q : ℤ) : ActiveEntry := ⟨q, []⟩
/-- Farkas-pruned leaf entry abbreviation for `CertSwapXY`. -/
abbrev xy_eP (q : ℤ) (ps : List (List (ℕ × LinAtom))) : ActiveEntry := ⟨q, ps⟩

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk0 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-1), 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk1 : List (ℕ × LinAtom) := [(1, .pos ⟨1, (-1), 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk2 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk4 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨1, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk6 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk7 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, (-2), 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk9 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk14 : List (ℕ × LinAtom) :=
  [
    (3, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, 0, (-3)⟩),
    (3, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk16 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-3), 0⟩), (3, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk17 : List (ℕ × LinAtom) := [(1, .pos ⟨2, (-2), 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk18 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 2, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk21 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, (-1), (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk28 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨2, 0, (-2)⟩), (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk32 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-1), 0, 0⟩), (1, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk33 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-1), 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk34 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 0, (-1)⟩),
    (1, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk35 : List (ℕ × LinAtom) := [(1, .nonneg ⟨(-2), 0, 0⟩), (2, .pos ⟨1, 0, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk36 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk37 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, 0, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk38 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk39 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk40 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-2), 0⟩), (2, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk41 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, 1, (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk42 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk43 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨4, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk44 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk45 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨3, (-2), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk46 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨5, (-3), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk47 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk48 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-3), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk49 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk50 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, (-1), 0⟩), (1, .nonneg ⟨1, 1, (-1)⟩), (1, .nonneg ⟨(-3), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk51 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk52 : List (ℕ × LinAtom) := [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk53 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk54 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨5, 0, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .nonneg ⟨(-1), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk55 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 2, (-2)⟩), (2, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk56 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (3, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk57 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 0, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (1, .nonneg ⟨(-1), (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk58 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, 0, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk59 : List (ℕ × LinAtom) := [(1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨3, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk60 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk61 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 0, (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk62 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-3), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk63 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨4, 0, (-2)⟩), (2, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk64 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, (-3), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk65 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk66 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨1, (-3), 1⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk67 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), (-1), 1⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk68 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨0, (-4), 2⟩), (2, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk69 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-2), 1⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk70 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-3), (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .pos ⟨1, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk71 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-2), 0, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk72 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩),
    (1, .nonneg ⟨(-3), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk73 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨3, (-1), (-1)⟩), (1, .nonneg ⟨(-3), 1, 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk74 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨0, (-1), 1⟩), (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨0, 0, (-2)⟩),
    (2, .pos ⟨(-1), 1, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk75 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk76 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨0, (-1), 1⟩), (1, .nonneg ⟨(-3), 0, 1⟩), (1, .pos ⟨2, 0, (-1)⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk77 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨0, (-1), 1⟩),
    (1, .pos ⟨2, 0, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk78 : List (ℕ × LinAtom) := [(1, .pos ⟨(-2), 0, 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk79 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk80 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 0, 1⟩), (1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨2, 0, (-1)⟩),
    (1, .pos ⟨1, 1, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk81 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨(-5), 0, 3⟩), (1, .pos ⟨5, 0, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk82 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (2, .nonneg ⟨(-5), 0, 3⟩), (3, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk83 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (1, .nonneg ⟨(-1), (-3), 3⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk84 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨0, (-5), 3⟩), (1, .pos ⟨5, 0, (-3)⟩), (5, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_fk85 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 3, (-3)⟩), (3, .nonneg ⟨(-2), (-1), 2⟩), (1, .pos ⟨5, 0, (-3)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n0 : BndCert :=
  (.branch (.nonneg ⟨(-3), 0, 1⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk36],
        xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42],
        xy_eN (-36), xy_eN (-36), xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk48,
            xy_fk9, xy_fk34, xy_fk49
          ],
        xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk49
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk40, xy_fk50, xy_fk17
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk40, xy_fk50, xy_fk17
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk42], xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51], xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk52], xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk47],
        xy_eP 0 [xy_fk47]])
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk36],
        xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42],
        xy_eP 0 [xy_fk53], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eN (-36), xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk48,
            xy_fk9, xy_fk34, xy_fk49
          ],
        xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38,
            xy_fk40, xy_fk37, xy_fk49
          ],
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk49
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk47,
            xy_fk33, xy_fk28, xy_fk54
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk53, xy_fk18, xy_fk55
          ],
        xy_eP 0 [xy_fk56], xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk57],
        xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk42], xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk51], xy_eP 0 [xy_fk51],
        xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36],
        xy_eP 0 [xy_fk58], xy_eP 0 [xy_fk57], xy_eP 0 [xy_fk52],
        xy_eP 0 [xy_fk52], xy_eP 0 [xy_fk59], xy_eP 0 [xy_fk59],
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk60], xy_eN (-6)]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n1 : BndCert :=
  (.branch (.nonneg ⟨(-2), 1, 0⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk36],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk38],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk39],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42],
        xy_eN (-36), xy_eN (-36), xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk43
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk35,
            xy_fk9, xy_fk6, xy_fk42
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk35,
            xy_fk4, xy_fk41, xy_fk44
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eN (-6), xy_eP 0 [xy_fk45], xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk46], xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk36], xy_eP 0 [xy_fk38],
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk39],
        xy_eP 0 [xy_fk39]])
    xy_n0)

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n2 : BndCert :=
  (.branch (.nonneg ⟨(-1), (-3), 3⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_e0, xy_eP 0 [xy_fk62], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eP 0 [xy_fk42], xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk14
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk21
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk83
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk62, xy_fk18, xy_fk64
          ],
        xy_e0, xy_eP 0 [xy_fk65], xy_eN (-6), xy_eP 0 [xy_fk66],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk66], xy_eP 0 [xy_fk84],
        xy_eP 0 [xy_fk68], xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk69],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk80], xy_eP 0 [xy_fk80], xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eN (-6)])
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_e0, xy_eP 0 [xy_fk62], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eP 0 [xy_fk42], xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk14
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk62, xy_fk18, xy_fk64
          ],
        xy_e0, xy_eP 0 [xy_fk65], xy_eN (-6), xy_eP 0 [xy_fk66],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk66], xy_eP 0 [xy_fk84],
        xy_eP 0 [xy_fk68], xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk78],
        xy_eP 0 [xy_fk78], xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk69],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk80], xy_eP 0 [xy_fk80], xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eP 0 [xy_fk85]]))

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n3 : BndCert :=
  (.branch (.nonneg ⟨(-5), 0, 3⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_e0, xy_eP 0 [xy_fk62], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eP 0 [xy_fk42], xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk14
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk76,
            xy_fk33, xy_fk28, xy_fk81
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk21
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk82
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk62, xy_fk18, xy_fk64
          ],
        xy_e0, xy_eP 0 [xy_fk65], xy_eN (-6), xy_eP 0 [xy_fk66],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk66], xy_eN (-6), xy_eP 0 [xy_fk68],
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk77],
        xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-6),
        xy_eN (-6), xy_eP 0 [xy_fk69], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk80], xy_eP 0 [xy_fk80], xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eN (-6)])
    xy_n2)

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n4 : BndCert :=
  (.branch (.nonneg ⟨(-3), 1, 1⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_e0, xy_eP 0 [xy_fk62], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eP 0 [xy_fk42], xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk72,
            xy_fk9, xy_fk34, xy_fk73
          ],
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk73
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61,
            xy_fk0, xy_fk74, xy_fk14
          ],
        xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk16
          ],
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk75,
            xy_fk40, xy_fk37, xy_fk73
          ],
        xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk76,
            xy_fk33, xy_fk28, xy_fk73
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk62, xy_fk18, xy_fk64
          ],
        xy_e0, xy_eP 0 [xy_fk65], xy_eN (-6), xy_eP 0 [xy_fk66],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk66], xy_eN (-6), xy_eP 0 [xy_fk68],
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk77],
        xy_eP 0 [xy_fk77], xy_eP 0 [xy_fk78], xy_eP 0 [xy_fk78], xy_eN (-6),
        xy_eN (-6), xy_eP 0 [xy_fk69], xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk79],
        xy_eP 0 [xy_fk79], xy_eP 0 [xy_fk80], xy_eP 0 [xy_fk80], xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eN (-6)])
    xy_n3)

/-- Auxiliary branch-and-bound certificate data for `CertSwapXY`. -/
@[expose] def xy_n5 : BndCert :=
  (.branch (.nonneg ⟨(-2), 0, 1⟩)
    (.leaf [] [
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk1],
        xy_eP 216 [xy_fk32, xy_fk33, xy_fk34, xy_fk2], xy_eN (-216), xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk0, xy_fk34, xy_fk61],
        xy_e0, xy_e0,
        xy_eP 36 [xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk7],
        xy_e0, xy_eP 0 [xy_fk62], xy_eN (-36), xy_eN (-36), xy_eN (-36),
        xy_eP 0 [xy_fk42], xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk35, xy_fk33, xy_fk37, xy_fk35,
            xy_fk42, xy_fk28, xy_fk63
          ],
        xy_e0, xy_e0, xy_e0, xy_e0, xy_e0, xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk42,
            xy_fk40, xy_fk18, xy_fk21
          ],
        xy_e0,
        xy_eP 6
          [
            xy_fk32, xy_fk33, xy_fk34, xy_fk32, xy_fk40, xy_fk41, xy_fk32,
            xy_fk62, xy_fk18, xy_fk64
          ],
        xy_e0, xy_eP 0 [xy_fk65], xy_eN (-6), xy_eP 0 [xy_fk66],
        xy_eP 0 [xy_fk67], xy_eP 0 [xy_fk66], xy_eN (-6), xy_eP 0 [xy_fk68],
        xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6), xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk42], xy_eP 0 [xy_fk61],
        xy_eP 0 [xy_fk61], xy_eP 0 [xy_fk69], xy_eP 0 [xy_fk67], xy_eN (-6),
        xy_eN (-6), xy_eN (-6), xy_eP 0 [xy_fk70], xy_eN (-6), xy_eN (-6),
        xy_eP 0 [xy_fk71], xy_eN (-6)])
    xy_n4)

end Papers.arxiv_2410_15329
