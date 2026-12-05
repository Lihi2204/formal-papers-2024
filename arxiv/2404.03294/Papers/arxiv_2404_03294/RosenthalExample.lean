module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Papers.arxiv_2404_03294.Semirings

/-!
# Rosenthal Semiring and Cryptographic Attack Verification

Formalizes the Section 4.1 cryptographic attack benchmark of *On the solutions of linear systems
over additively idempotent semirings* (`arXiv:2404.03294v1`) with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `RosenthalSemiring`, `rosenthalSemiring_not_comm`, `not_forall_mul_comm_rosenthalSemiring`,
  `mem_center_rosenthalSemiring_iff`.
- `rosenthalM1`, `rosenthalM2`, `rosenthalS`, `rosenthalA`.
- `rosenthalRowExps`, `rosenthalColExps`, `rosenthalLeftFactor`, `rosenthalRightFactor`.
- `rosenthal_factor_mul_eq_A`, `rosenthal_double_sum_eq_A`.

## Source correspondence

- `Fuzzy.tex` (Section 4.1, lines 737–919): semiring tables
  (`740–763`), matrices `M₁, M₂, S, A` (`768–870`), attack polynomial `F(X, Z, Y)` (`875–919`).
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-! ### The 6-Element Rosenthal Semiring -/

/-- The 6-element finite non-commutative additively idempotent semiring `{0, 1, 2, 3, 4, 5}`
used in Section 4.1 of `arXiv:2404.03294v1` (originally from Rosenthal). -/
@[ext]
structure RosenthalSemiring where
  /-- Underlying residue class in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq, Fintype

/-- Addition lookup table for `RosenthalSemiring` as a flat 36-element array. -/
@[expose] def rosenthalAddTable : Array (Fin 6) := #[
  0,1,2,3,4,5, 1,1,1,1,1,5, 2,1,2,1,2,5, 3,1,1,3,3,5, 4,1,2,3,4,5, 5,5,5,5,5,5 ]

/-- Multiplication lookup table for `RosenthalSemiring` as a flat 36-element array. -/
@[expose] def rosenthalMulTable : Array (Fin 6) := #[
  0,0,0,0,0,0, 0,1,2,3,4,5, 0,2,2,0,0,5, 0,3,4,3,4,3, 0,4,4,0,0,3, 0,5,2,5,2,5 ]

/-- Addition lookup on `Fin 6` via `rosenthalAddTable`. -/
@[expose] def rosenthalAddFin (a b : Fin 6) : Fin 6 :=
  rosenthalAddTable.toList[6 * a.1 + b.1]!

/-- Multiplication lookup on `Fin 6` via `rosenthalMulTable`. -/
@[expose] def rosenthalMulFin (a b : Fin 6) : Fin 6 :=
  rosenthalMulTable.toList[6 * a.1 + b.1]!

/-- Natural number cast lookup for `RosenthalSemiring` (`0 ↦ 0`, `n + 1 ↦ 1`). -/
@[expose] def rosenthalOfNat (n : ℕ) : RosenthalSemiring :=
  ⟨if n = 0 then 0 else 1⟩

instance : Zero RosenthalSemiring := ⟨⟨0⟩⟩
instance : One RosenthalSemiring := ⟨⟨1⟩⟩
instance : Add RosenthalSemiring := ⟨fun a b ↦ ⟨rosenthalAddFin a.val b.val⟩⟩
instance : Mul RosenthalSemiring := ⟨fun a b ↦ ⟨rosenthalMulFin a.val b.val⟩⟩
instance : NatCast RosenthalSemiring := ⟨rosenthalOfNat⟩

instance : Semiring RosenthalSemiring where
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y z : Fin 6, rosenthalAddFin (rosenthalAddFin x y) z =
      rosenthalAddFin x (rosenthalAddFin y z)) a b c)
  zero_add := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalAddFin 0 x = x) a)
  add_zero := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalAddFin x 0 = x) a)
  nsmul := nsmulRec
  add_comm := fun ⟨a⟩ ⟨b⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y : Fin 6, rosenthalAddFin x y = rosenthalAddFin y x) a b)
  left_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y z : Fin 6, rosenthalMulFin x (rosenthalAddFin y z) =
      rosenthalAddFin (rosenthalMulFin x y) (rosenthalMulFin x z)) a b c)
  right_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y z : Fin 6, rosenthalMulFin (rosenthalAddFin x y) z =
      rosenthalAddFin (rosenthalMulFin x z) (rosenthalMulFin y z)) a b c)
  zero_mul := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalMulFin 0 x = 0) a)
  mul_zero := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalMulFin x 0 = 0) a)
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y z : Fin 6, rosenthalMulFin (rosenthalMulFin x y) z =
      rosenthalMulFin x (rosenthalMulFin y z)) a b c)
  one_mul := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalMulFin 1 x = x) a)
  mul_one := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalMulFin x 1 = x) a)
  natCast_zero := rfl
  natCast_succ n := by cases n <;> rfl
  npow := npowRec

instance : IsAddIdempotent RosenthalSemiring where
  add_idem := fun ⟨a⟩ ↦ congrArg RosenthalSemiring.mk
    ((by decide : ∀ x : Fin 6, rosenthalAddFin x x = x) a)

/-- Explicit witness of non-commutativity in `RosenthalSemiring`: `2 * 3 ≠ 3 * 2`. -/
theorem rosenthalSemiring_not_comm : (⟨2⟩ : RosenthalSemiring) * ⟨3⟩ ≠ ⟨3⟩ * ⟨2⟩ := by decide

/-- `RosenthalSemiring` is not commutative. -/
theorem not_forall_mul_comm_rosenthalSemiring : ¬ ∀ a b : RosenthalSemiring, a * b = b * a :=
  fun h ↦ rosenthalSemiring_not_comm (h ⟨2⟩ ⟨3⟩)

/-- The center of `RosenthalSemiring` consists precisely of `0` and `1`. -/
theorem mem_center_rosenthalSemiring_iff (c : RosenthalSemiring) :
    c ∈ Subsemiring.center RosenthalSemiring ↔ c = 0 ∨ c = 1 := by
  rw [Subsemiring.mem_center_iff]; rcases c with ⟨c⟩
  have h1 : (∀ g : RosenthalSemiring, g * ⟨c⟩ = ⟨c⟩ * g) ↔
      ∀ g : Fin 6, rosenthalMulFin g c = rosenthalMulFin c g :=
    ⟨fun hg g ↦ congrArg RosenthalSemiring.val (hg ⟨g⟩),
      fun hg ⟨g⟩ ↦ congrArg RosenthalSemiring.mk (hg g)⟩
  have h2 : ∀ x : Fin 6,
      (∀ g : Fin 6, rosenthalMulFin g x = rosenthalMulFin x g) ↔ x = 0 ∨ x = 1 := by decide
  rw [h1, h2 c]; simp only [RosenthalSemiring.ext_iff]; rfl

/-! ### Concrete 20 × 20 Matrices -/

/-- Flat 400-element entry array for `M₁`. -/
def rosenthalM1Arr : Array (Fin 6) := #[
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,1,0, 0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1, 0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0 ]

/-- Flat 400-element entry array for `M₂`. -/
def rosenthalM2Arr : Array (Fin 6) := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0, 0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0, 0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0 ]

/-- Flat 400-element entry array for `S`. -/
def rosenthalSArr : Array (Fin 6) := #[
  0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0, 0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,2,0,0, 0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,
  0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1, 0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1, 0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0, 0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0 ]

/-- Flat 400-element entry array for `A`. -/
def rosenthalAArr : Array (Fin 6) := #[
  0,1,2,2,2,0,2,4,0,2,2,2,2,4,2,4,0,2,0,0, 1,2,1,1,2,1,1,1,1,1,1,1,1,4,2,1,1,2,1,4,
  1,2,1,1,2,1,1,1,1,1,1,1,1,4,2,1,1,2,1,4, 1,2,1,1,2,1,1,1,1,1,1,1,1,4,2,1,1,2,1,4,
  1,2,1,1,2,1,1,1,1,1,1,1,1,4,2,1,1,2,1,4, 1,2,2,1,1,1,2,1,0,2,2,2,5,1,2,1,1,1,1,1,
  1,2,1,1,1,1,1,2,0,2,2,1,5,1,1,2,1,1,1,1, 1,2,1,1,1,1,1,2,0,2,2,2,1,4,1,1,1,1,1,1,
  0,2,2,2,2,4,2,4,2,2,1,1,2,0,2,0,0,2,0,0, 0,2,2,2,2,4,2,4,2,2,2,1,2,0,2,2,0,2,0,0,
  0,2,2,2,2,0,2,0,2,2,2,2,2,0,2,2,0,2,0,0, 0,2,2,1,2,4,2,4,0,1,1,1,1,4,2,1,0,2,0,0,
  0,2,2,2,2,4,2,4,2,1,1,1,2,4,2,1,0,2,0,0, 1,2,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,
  1,2,1,1,1,1,1,1,1,2,1,1,5,1,1,1,1,1,1,1, 1,2,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,
  1,2,1,1,1,1,1,1,1,1,1,1,5,1,2,1,1,1,1,1, 1,2,1,1,1,1,1,4,0,2,2,1,5,1,1,4,1,1,1,1,
  1,2,1,1,1,1,1,1,1,2,1,2,5,1,1,1,1,1,1,1, 1,2,1,1,1,1,1,1,0,2,2,1,5,1,1,1,1,1,1,1 ]

/-- Convert a flat 400-element `Array (Fin 6)` to a `20 × 20` matrix over `RosenthalSemiring`. -/
def matOfFlatArray (arr : Array (Fin 6)) : Matrix (Fin 20) (Fin 20) RosenthalSemiring :=
  Matrix.of (fun i j : Fin 20 ↦ ⟨arr[20 * i.1 + j.1]!⟩)

/-- Public `20 × 20` matrix `M₁` from Section 4.1 of `arXiv:2404.03294v1`. -/
def rosenthalM1 : Matrix (Fin 20) (Fin 20) RosenthalSemiring := matOfFlatArray rosenthalM1Arr

/-- Public `20 × 20` matrix `M₂` from Section 4.1 of `arXiv:2404.03294v1`. -/
def rosenthalM2 : Matrix (Fin 20) (Fin 20) RosenthalSemiring := matOfFlatArray rosenthalM2Arr

/-- Public `20 × 20` matrix `S` from Section 4.1 of `arXiv:2404.03294v1`. -/
def rosenthalS : Matrix (Fin 20) (Fin 20) RosenthalSemiring := matOfFlatArray rosenthalSArr

/-- Exchanged `20 × 20` matrix `A` from Section 4.1 of `arXiv:2404.03294v1`. -/
def rosenthalA : Matrix (Fin 20) (Fin 20) RosenthalSemiring := matOfFlatArray rosenthalAArr

/-! ### Attack Polynomial Verification -/

/-- Exponent support `{1, 2, 3, 4, 6, 7, 9}` on the left (`X^i`). -/
def rosenthalRowExps : Finset ℕ := {1, 2, 3, 4, 6, 7, 9}

/-- Exponent support `{0, 5} ∪ [7, 50]` on the right (`Y^j`). -/
def rosenthalColExps : Finset ℕ := insert 0 (insert 5 (Finset.Icc 7 50))

/-- Left polynomial factor `∑ i ∈ rosenthalRowExps, M₁^i`. -/
def rosenthalLeftFactor : Matrix (Fin 20) (Fin 20) RosenthalSemiring :=
  ∑ i ∈ rosenthalRowExps, rosenthalM1 ^ i

/-- Right polynomial factor `∑ j ∈ rosenthalColExps, M₂^j`. -/
def rosenthalRightFactor : Matrix (Fin 20) (Fin 20) RosenthalSemiring :=
  ∑ j ∈ rosenthalColExps, rosenthalM2 ^ j

private def add6 (a b : Fin 6) : Fin 6 :=
  match a.1, b.1 with
  | 0, _ => b | _, 0 => a | 5, _ => 5 | _, 5 => 5 | 1, _ => 1 | _, 1 => 1
  | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 2 | 3, 2 => 1 | 3, 3 => 3 | 3, 4 => 3
  | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 4 | _, _ => 0

private def mul6 (a b : Fin 6) : Fin 6 :=
  match a.1, b.1 with
  | 0, _ => 0 | _, 0 => 0 | 1, _ => b | _, 1 => a
  | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 5
  | 3, 2 => 4 | 3, 3 => 3 | 3, 4 => 4 | 3, 5 => 3
  | 4, 2 => 4 | 4, 3 => 0 | 4, 4 => 0 | 4, 5 => 3
  | 5, 2 => 2 | 5, 3 => 5 | 5, 4 => 2 | 5, 5 => 5 | _, _ => 0

private def rowMulSparse : List (Fin 6) → List (List (Fin 6)) → List (Fin 6)
  | ⟨0, _⟩ :: xs, _ :: rs => rowMulSparse xs rs
  | ⟨1, _⟩ :: xs, r :: rs => List.zipWith add6 r (rowMulSparse xs rs)
  | x :: xs, r :: rs => List.zipWith (fun u v ↦ add6 (mul6 x u) v) r (rowMulSparse xs rs)
  | _, _ => List.replicate 20 0

private def mulMatSparse (A B : List (List (Fin 6))) : List (List (Fin 6)) :=
  A.map (fun row ↦ rowMulSparse row B)

private def addMat6 (A B : List (List (Fin 6))) : List (List (Fin 6)) :=
  List.zipWith (List.zipWith add6) A B

private def matPow6 (M : List (List (Fin 6))) : ℕ → List (List (Fin 6))
  | 0 => List.ofFn (fun i : Fin 20 ↦ List.ofFn (fun j : Fin 20 ↦ if i = j then 1 else 0))
  | 1 => M
  | n + 2 => mulMatSparse M (matPow6 M (n + 1))

private def sumPows6 (M : List (List (Fin 6))) : List ℕ → List (List (Fin 6))
  | [] => List.replicate 20 (List.replicate 20 0)
  | [k] => matPow6 M k
  | k :: ks => addMat6 (matPow6 M k) (sumPows6 M ks)

private def chunk20Aux : ℕ → List (Fin 6) → List (List (Fin 6))
  | 0, _ => []
  | n + 1, xs => xs.take 20 :: chunk20Aux n (xs.drop 20)

private def m1Mat6 : List (List (Fin 6)) := chunk20Aux 20 rosenthalM1Arr.toList
private def m2Mat6 : List (List (Fin 6)) := chunk20Aux 20 rosenthalM2Arr.toList
private def sMat6 : List (List (Fin 6)) := chunk20Aux 20 rosenthalSArr.toList
private def aMat6 : List (List (Fin 6)) := chunk20Aux 20 rosenthalAArr.toList

private def leftMat6 : List (List (Fin 6)) := sumPows6 m1Mat6 [1, 2, 3, 4, 6, 7, 9]
private def s7Mat6 : List (List (Fin 6)) := sumPows6 m2Mat6 [7, 8, 9, 10, 11, 12, 13]
private def rightMat6 : List (List (Fin 6)) :=
  addMat6 (matPow6 m2Mat6 0) (addMat6 (matPow6 m2Mat6 5) s7Mat6)

private theorem add_eq_add6 (a b : RosenthalSemiring) : a + b = ⟨add6 a.val b.val⟩ :=
  congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y : Fin 6, add6 x y = rosenthalAddFin x y) a.val b.val).symm

private theorem mul_eq_mul6 (a b : RosenthalSemiring) : a * b = ⟨mul6 a.val b.val⟩ :=
  congrArg RosenthalSemiring.mk
    ((by decide : ∀ x y : Fin 6, mul6 x y = rosenthalMulFin x y) a.val b.val).symm

private def toMat (L : List (List (Fin 6))) : Matrix (Fin 20) (Fin 20) RosenthalSemiring :=
  Matrix.of (fun i j : Fin 20 ↦ ⟨(L.getD i.1 []).getD j.1 0⟩)

private def isMat20 (L : List (List (Fin 6))) : Prop :=
  L.length = 20 ∧ ∀ r ∈ L, r.length = 20

private theorem getD_chunk20Aux :
    ∀ (n : ℕ) (xs : List (Fin 6)) (i j : ℕ), i < n → j < 20 →
      ((chunk20Aux n xs).getD i []).getD j 0 = xs.getD (20 * i + j) 0
  | 0, _, _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | n + 1, xs, 0, j, _, hj => by
    simp only [chunk20Aux, List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), ← List.getD_eq_getElem?_getD]
  | n + 1, xs, i + 1, j, hi, hj => by
    simp only [chunk20Aux, List.getD_cons_succ]
    rw [getD_chunk20Aux n (xs.drop 20) i j (Nat.succ_lt_succ_iff.mp hi) hj,
      List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1; omega

private theorem toMat_chunk20_eq (arr : Array (Fin 6)) :
    toMat (chunk20Aux 20 arr.toList) = matOfFlatArray arr := by
  ext i j
  simp only [toMat, matOfFlatArray, Matrix.of_apply]
  rw [getD_chunk20Aux 20 arr.toList i.1 j.1 i.2 j.2]
  simp only [Array.getElem!_eq_getD, Array.getD, List.getD_eq_getElem?_getD]
  congr 2
  split_ifs with h
  · have h' : 20 * i.1 + j.1 < arr.toList.length := by simpa using h
    rw [List.getElem?_eq_getElem h', Option.getD_some]; rfl
  · have h' : arr.toList.length ≤ 20 * i.1 + j.1 := by simpa using Nat.le_of_not_lt h
    rw [List.getElem?_eq_none h', Option.getD_none]; rfl

private theorem getD_zipWith {α β γ : Type} (f : α → β → γ) (da : α) (db : β) (dc : γ)
    (xs : List α) (ys : List β) (k : ℕ) (hk1 : k < xs.length) (hk2 : k < ys.length) :
    (List.zipWith f xs ys).getD k dc = f (xs.getD k da) (ys.getD k db) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]; rfl

private theorem getD_map {α β : Type} (f : α → β) (da : α) (db : β)
    (xs : List α) (k : ℕ) (hk : k < xs.length) :
    (xs.map f).getD k db = f (xs.getD k da) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl

private theorem getD_row_length {L : List (List (Fin 6))} (hL : isMat20 L) (i : Fin 20) :
    (L.getD i.1 []).length = 20 := by
  have hi : i.1 < L.length := by rw [hL.1]; exact i.2
  exact hL.2 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp)

private theorem isMat20_addMat6 {A B : List (List (Fin 6))} (hA : isMat20 A) (hB : isMat20 B) :
    isMat20 (addMat6 A B) := by
  refine ⟨by rw [addMat6, List.length_zipWith, hA.1, hB.1, min_self], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
  have hk' : k < A.length ∧ k < B.length := by
    rw [addMat6, List.length_zipWith] at hk
    exact ⟨lt_of_lt_of_le hk (Nat.min_le_left _ _), lt_of_lt_of_le hk (Nat.min_le_right _ _)⟩
  simp only [addMat6, List.getElem_zipWith, List.length_zipWith]
  rw [hA.2 _ (List.getElem_mem hk'.1), hB.2 _ (List.getElem_mem hk'.2), min_self]

private theorem toMat_addMat6 {A B : List (List (Fin 6))} (hA : isMat20 A) (hB : isMat20 B) :
    toMat (addMat6 A B) = toMat A + toMat B := by
  ext i j
  simp only [Matrix.add_apply, toMat, Matrix.of_apply, add_eq_add6]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  have hiB : i.1 < B.length := by rw [hB.1]; exact i.2
  have hjA : j.1 < (A.getD i.1 []).length := by rw [getD_row_length hA i]; exact j.2
  have hjB : j.1 < (B.getD i.1 []).length := by rw [getD_row_length hB i]; exact j.2
  rw [addMat6, getD_zipWith (List.zipWith add6) [] [] [] A B i.1 hiA hiB,
    getD_zipWith add6 0 0 0 (A.getD i.1 []) (B.getD i.1 []) j.1 hjA hjB]

private theorem length_rowMulSparse :
    ∀ (xs : List (Fin 6)) (rs : List (List (Fin 6))),
      (∀ r ∈ rs, r.length = 20) → (rowMulSparse xs rs).length = 20
  | [], _, _ => by simp [rowMulSparse]
  | _ :: _, [], _ => by simp [rowMulSparse]
  | ⟨0, _⟩ :: xs, _ :: rs, hrs =>
    length_rowMulSparse xs rs (fun r hr ↦ hrs r (List.mem_cons_of_mem _ hr))
  | ⟨1, _⟩ :: xs, r :: rs, hrs => by
    have hr20 := hrs r List.mem_cons_self
    have ih := length_rowMulSparse xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    simp only [rowMulSparse]; rw [List.length_zipWith, hr20, ih, min_self]
  | ⟨_ + 2, _⟩ :: xs, r :: rs, hrs => by
    have hr20 := hrs r List.mem_cons_self
    have ih := length_rowMulSparse xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    simp only [rowMulSparse]; rw [List.length_zipWith, hr20, ih, min_self]

private theorem isMat20_mulMatSparse {A B : List (List (Fin 6))} (hA : isMat20 A)
    (hB : isMat20 B) : isMat20 (mulMatSparse A B) := by
  refine ⟨by rw [mulMatSparse, List.length_map, hA.1], fun r hr ↦ ?_⟩
  rcases List.mem_map.mp hr with ⟨row, _, rfl⟩
  exact length_rowMulSparse row B hB.2

private def dotRows : List (Fin 6) → List (List (Fin 6)) → Fin 20 → RosenthalSemiring
  | x :: xs, r :: rs, j => ⟨x⟩ * ⟨r.getD j.1 0⟩ + dotRows xs rs j
  | _, _, _ => 0

private theorem getD_rowMulSparse (j : Fin 20) :
    ∀ (xs : List (Fin 6)) (rs : List (List (Fin 6))),
      (∀ r ∈ rs, r.length = 20) →
      (rowMulSparse xs rs).getD j.1 0 = (dotRows xs rs j).val
  | [], _, _ => by
    simp only [rowMulSparse, dotRows, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, j.2, ↓reduceIte, Option.getD_some]; rfl
  | _ :: _, [], _ => by
    simp only [rowMulSparse, dotRows, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, j.2, ↓reduceIte, Option.getD_some]; rfl
  | ⟨0, hlt⟩ :: xs, r :: rs, hrs => by
    have ih := getD_rowMulSparse j xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    have h0 : (⟨⟨0, hlt⟩⟩ : RosenthalSemiring) = 0 := rfl
    simp only [rowMulSparse, dotRows]
    rw [ih, h0, zero_mul, zero_add]
  | ⟨1, hlt⟩ :: xs, r :: rs, hrs => by
    have hr20 := hrs r List.mem_cons_self
    have ih := getD_rowMulSparse j xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    have hlen := length_rowMulSparse xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    have ho : (⟨⟨1, hlt⟩⟩ : RosenthalSemiring) = 1 := rfl
    simp only [rowMulSparse, dotRows]
    rw [getD_zipWith add6 0 0 0 r (rowMulSparse xs rs) j.1 (by omega) (by omega), ih]
    have h1 : (1 : RosenthalSemiring) * ⟨r.getD j.1 0⟩ + dotRows xs rs j =
        ⟨add6 (r.getD j.1 0) (dotRows xs rs j).val⟩ := by rw [one_mul, add_eq_add6]
    rw [ho]
    exact congrArg RosenthalSemiring.val h1.symm
  | ⟨_ + 2, _⟩ :: xs, r :: rs, hrs => by
    have hr20 := hrs r List.mem_cons_self
    have ih := getD_rowMulSparse j xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    have hlen := length_rowMulSparse xs rs (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr'))
    simp only [rowMulSparse, dotRows]
    rw [getD_zipWith _ 0 0 0 r (rowMulSparse xs rs) j.1 (by omega) (by omega), ih,
      add_eq_add6, mul_eq_mul6]

private theorem dotRows_eq_sum (j : Fin 20) :
    ∀ (n : ℕ) (xs : List (Fin 6)) (rs : List (List (Fin 6))),
      xs.length = n → rs.length = n →
      dotRows xs rs j = ∑ k : Fin n, ⟨xs.getD k.1 0⟩ * ⟨(rs.getD k.1 []).getD j.1 0⟩
  | 0, [], [], _, _ => rfl
  | n + 1, x :: xs, r :: rs, hxs, hrs => by
    have ih := dotRows_eq_sum j n xs rs (by simpa using hxs) (by simpa using hrs)
    rw [dotRows, ih, Fin.sum_univ_succ]; rfl

private theorem toMat_mulMatSparse {A B : List (List (Fin 6))} (hA : isMat20 A) (hB : isMat20 B) :
    toMat (mulMatSparse A B) = toMat A * toMat B := by
  ext i j
  simp only [Matrix.mul_apply, toMat, Matrix.of_apply]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  rw [mulMatSparse, getD_map _ [] [] A i.1 hiA, getD_rowMulSparse j (A.getD i.1 []) B hB.2,
    dotRows_eq_sum j 20 (A.getD i.1 []) B (getD_row_length hA i) hB.1]

private theorem isMat20_matPow6 {M : List (List (Fin 6))} (hM : isMat20 M) :
    ∀ k : ℕ, isMat20 (matPow6 M k)
  | 0 => ⟨by simp [matPow6], fun r hr ↦ by rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; simp⟩
  | 1 => hM
  | n + 2 => isMat20_mulMatSparse hM (isMat20_matPow6 hM (n + 1))

private theorem toMat_matPow6 {M : List (List (Fin 6))} (hM : isMat20 M) :
    ∀ k : ℕ, toMat (matPow6 M k) = (toMat M) ^ k
  | 0 => by
    ext i j
    simp only [toMat, Matrix.of_apply, pow_zero, Matrix.one_apply, matPow6]
    have h1 : (List.ofFn fun i : Fin 20 ↦ List.ofFn fun j : Fin 20 ↦
        if i = j then (1 : Fin 6) else 0).getD i.1 [] =
        List.ofFn fun j : Fin 20 ↦ if i = j then (1 : Fin 6) else 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [i.2, ↓reduceDIte, Option.getD_some]
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [j.2, ↓reduceDIte, Option.getD_some]
    split_ifs <;> rfl
  | 1 => by simp [matPow6]
  | n + 2 => by
    rw [matPow6, toMat_mulMatSparse hM (isMat20_matPow6 hM (n + 1)),
      toMat_matPow6 hM (n + 1), ← pow_succ']

private theorem isMat20_sumPows6 {M : List (List (Fin 6))} (hM : isMat20 M) :
    ∀ ks : List ℕ, isMat20 (sumPows6 M ks)
  | [] => ⟨by simp [sumPows6], fun r hr ↦ by
    have := List.eq_of_mem_replicate hr; simp [this]⟩
  | [k] => isMat20_matPow6 hM k
  | k :: k' :: ks => isMat20_addMat6 (isMat20_matPow6 hM k) (isMat20_sumPows6 hM (k' :: ks))

private theorem toMat_sumPows6 {M : List (List (Fin 6))} (hM : isMat20 M) :
    ∀ (k : ℕ) (ks : List ℕ), toMat (sumPows6 M (k :: ks)) =
      (toMat M) ^ k + (ks.map (fun m ↦ (toMat M) ^ m)).sum
  | k, [] => by simp [sumPows6, toMat_matPow6 hM k]
  | k, k' :: ks => by
    have ih := toMat_sumPows6 hM k' ks
    have hadd := toMat_addMat6 (isMat20_matPow6 hM k) (isMat20_sumPows6 hM (k' :: ks))
    change toMat (addMat6 (matPow6 M k) (sumPows6 M (k' :: ks))) = _
    rw [hadd, toMat_matPow6 hM k, ih]
    rfl

private theorem isMat20_of_all {L : List (List (Fin 6))}
    (h1 : L.length = 20) (h2 : L.all (fun r ↦ r.length == 20) = true) : isMat20 L :=
  ⟨h1, fun r hr ↦ by simpa using (List.all_eq_true.mp h2 r hr)⟩

private theorem m1_isMat20 : isMat20 m1Mat6 := isMat20_of_all (by decide) (by decide)
private theorem m2_isMat20 : isMat20 m2Mat6 := isMat20_of_all (by decide) (by decide)
private theorem s_isMat20 : isMat20 sMat6 := isMat20_of_all (by decide) (by decide)

private theorem toMat_leftMat6 : toMat leftMat6 = rosenthalLeftFactor := by
  have hm1 : toMat m1Mat6 = rosenthalM1 := toMat_chunk20_eq rosenthalM1Arr
  rw [leftMat6, toMat_sumPows6 m1_isMat20 1 [2, 3, 4, 6, 7, 9], hm1]
  simp only [rosenthalLeftFactor, rosenthalRowExps, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

private theorem add_sum_mem_idem {ι M : Type*} [AddCommMonoid M]
    (hadd : ∀ a : M, a + a = a) {s : Finset ι} {f : ι → M} {i : ι} (hi : i ∈ s) :
    (∑ k ∈ s, f k) + f i = ∑ k ∈ s, f k := by
  classical
  rw [← Finset.add_sum_erase s f hi, add_comm (f i), add_assoc, hadd (f i), add_comm]

private theorem mat_add_idem (X : Matrix (Fin 20) (Fin 20) RosenthalSemiring) : X + X = X :=
  Matrix.ext fun i j ↦ IsAddIdempotent.add_idem (X i j)

private theorem toMat_rightMat6 : toMat rightMat6 = rosenthalRightFactor := by
  have hm2 : toMat m2Mat6 = rosenthalM2 := toMat_chunk20_eq rosenthalM2Arr
  have hs7_20 : isMat20 s7Mat6 := isMat20_sumPows6 m2_isMat20 _
  let S7 : Matrix (Fin 20) (Fin 20) RosenthalSemiring := ∑ j ∈ Finset.Icc 7 13, rosenthalM2 ^ j
  have hS7_eq : toMat s7Mat6 = S7 := by
    rw [s7Mat6, toMat_sumPows6 m2_isMat20 7 [8, 9, 10, 11, 12, 13], hm2]
    have hIcc : Finset.Icc 7 13 = {7, 8, 9, 10, 11, 12, 13} := by decide
    simp only [S7, hIcc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
  have hS7_absorb : S7 + S7 * rosenthalM2 = S7 := by
    have hdec : addMat6 s7Mat6 (mulMatSparse s7Mat6 m2Mat6) = s7Mat6 := by decide
    have hmat := congrArg toMat hdec
    rw [toMat_addMat6 hs7_20 (isMat20_mulMatSparse hs7_20 m2_isMat20),
      toMat_mulMatSparse hs7_20 m2_isMat20, hS7_eq, hm2] at hmat
    exact hmat
  have hpow_le : ∀ k : ℕ, 7 ≤ k → S7 + rosenthalM2 ^ k = S7 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk13 : k + 1 ≤ 13
      · exact add_sum_mem_idem mat_add_idem (Finset.mem_Icc.mpr ⟨hk, hk13⟩)
      · have hmul : (S7 + rosenthalM2 ^ k) * rosenthalM2 = S7 * rosenthalM2 :=
          congrArg (· * rosenthalM2) (ih (by omega))
        rw [add_mul, ← pow_succ] at hmul
        rw [← hS7_absorb, add_assoc, hmul, hS7_absorb]
  have hIcc50 : ∑ j ∈ Finset.Icc 7 50, rosenthalM2 ^ j = S7 := by
    have hsplit : Finset.Icc 7 50 = Finset.Icc 7 13 ∪ Finset.Icc 14 50 := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 7 13) (Finset.Icc 14 50) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∀ (t : Finset ℕ), (∀ k ∈ t, 7 ≤ k) → S7 + ∑ k ∈ t, rosenthalM2 ^ k = S7 := by
      intro t ht; classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, ← add_assoc, hpow_le a (ht a (Finset.mem_insert_self a s)),
          ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))]
    exact htail (Finset.Icc 14 50) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
  rw [rightMat6, toMat_addMat6 (isMat20_matPow6 m2_isMat20 0)
      (isMat20_addMat6 (isMat20_matPow6 m2_isMat20 5) hs7_20),
    toMat_addMat6 (isMat20_matPow6 m2_isMat20 5) hs7_20,
    toMat_matPow6 m2_isMat20 0, toMat_matPow6 m2_isMat20 5, hm2, hS7_eq,
    rosenthalRightFactor, rosenthalColExps, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), hIcc50]

/-- Factorization identity `rosenthalLeftFactor * rosenthalS * rosenthalRightFactor = rosenthalA`
from Section 4.1 of `arXiv:2404.03294v1`. -/
theorem rosenthal_factor_mul_eq_A :
    rosenthalLeftFactor * rosenthalS * rosenthalRightFactor = rosenthalA := by
  have hs : toMat sMat6 = rosenthalS := toMat_chunk20_eq rosenthalSArr
  have ha : toMat aMat6 = rosenthalA := toMat_chunk20_eq rosenthalAArr
  have hL : isMat20 leftMat6 := isMat20_sumPows6 m1_isMat20 _
  have hR : isMat20 rightMat6 := isMat20_addMat6 (isMat20_matPow6 m2_isMat20 0)
    (isMat20_addMat6 (isMat20_matPow6 m2_isMat20 5) (isMat20_sumPows6 m2_isMat20 _))
  have hdec : mulMatSparse (mulMatSparse leftMat6 sMat6) rightMat6 = aMat6 := by decide
  have hmat := congrArg toMat hdec
  rw [toMat_mulMatSparse (isMat20_mulMatSparse hL s_isMat20) hR,
    toMat_mulMatSparse hL s_isMat20, toMat_leftMat6, hs, toMat_rightMat6, ha] at hmat
  exact hmat

/-- Expanded attack polynomial identity `F[M₁, S, M₂] = A` from Section 4.1 of
`arXiv:2404.03294v1`. -/
theorem rosenthal_double_sum_eq_A :
    (∑ i ∈ rosenthalRowExps, ∑ j ∈ rosenthalColExps,
      rosenthalM1 ^ i * rosenthalS * rosenthalM2 ^ j) = rosenthalA := by
  calc
    (∑ i ∈ rosenthalRowExps, ∑ j ∈ rosenthalColExps,
        rosenthalM1 ^ i * rosenthalS * rosenthalM2 ^ j)
        = ∑ i ∈ rosenthalRowExps,
            (rosenthalM1 ^ i * rosenthalS) * ∑ j ∈ rosenthalColExps, rosenthalM2 ^ j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Matrix.mul_sum]
    _ = (∑ i ∈ rosenthalRowExps, rosenthalM1 ^ i * rosenthalS) * rosenthalRightFactor := by
          rw [← Matrix.sum_mul, rosenthalRightFactor]
    _ = rosenthalLeftFactor * rosenthalS * rosenthalRightFactor := by
          rw [← Matrix.sum_mul, rosenthalLeftFactor]
    _ = rosenthalA := rosenthal_factor_mul_eq_A

end Papers.arxiv_2404_03294
