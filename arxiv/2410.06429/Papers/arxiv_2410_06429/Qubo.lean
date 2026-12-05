module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Edgar Mencia, "A QUBO
   Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game", arXiv:2410.06429,
   https://arxiv.org/abs/2410.06429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core QUBO Formulation Framework

This module defines genuine Quadratic Unconstrained Binary Optimization (QUBO) objectives over a
finite variable index set `ι` as quadratic forms `xᵀ Q x + c` using Mathlib's `Matrix ι ι ℝ`,
along with the primitive QUBO building blocks used throughout `arXiv:2410.06429`
("A QUBO Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game"):

* Exact region count penalties `(q - ∑_{u ∈ R} x_u)²` (Sec. 2.2, 2.3.1, 2.3.3, 3.2, 3.3.3).
* Consecutive-two region count (fractional) penalties `(v + 1/2 - ∑_{u ∈ R} x_u)²` with sharp
  minimum `1/4` (Sec. 2.3.4, 2.4.2, 2.5, 3.2, 3.3.2, 3.3.4).
* Unified single/consecutive region penalties `(q + t/2 - ∑_{u ∈ R} x_u)²` (Sec. 2.3.4, 2.4).
* Pairwise attack / threat penalties `∑_u ∑_{v ∈ D u} x_u x_v` (Sec. 2.2, 2.3.2, 2.4.2, 2.5, 2.6).
* Linear piece-counting / weighted objectives `-∑_u w_u x_u` (Sec. 2.6).
* Pairwise equality (`=`) and cross (`x`) penalties (Sec. 3.2).
* Affine binary substitution (`x_i = const`, `x_i = y_k`, `x_i = 1 - y_k`), closing `QuboForm`
  under variable elimination from initial conditions and equality/cross constraints.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_06429

noncomputable section

/-- Map a Boolean binary variable to `{0, 1} ⊆ ℝ`. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

@[simp]
theorem bit_false : bit false = 0 := by simp [bit]

@[simp]
theorem bit_true : bit true = 1 := by simp [bit]

/-- `bit b` is always nonnegative. -/
theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by
  cases b <;> norm_num [bit]

/-- `bit b` is at most `1`. -/
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> norm_num [bit]

/-- Binary idempotence: `x² = x` for `x ∈ {0, 1}`. -/
@[simp]
theorem bit_mul_self (b : Bool) : bit b * bit b = bit b := by
  cases b <;> norm_num [bit]

/-- Binary idempotence in power form: `x^2 = x`. -/
@[simp]
theorem bit_sq (b : Bool) : bit b ^ 2 = bit b := by
  rw [sq, bit_mul_self]

/-- Boolean negation corresponds to `1 - x` on `{0, 1}`. -/
@[simp]
theorem bit_not (b : Bool) : bit (!b) = 1 - bit b := by
  cases b <;> norm_num [bit]

/-- `bit b = 1` iff `b = true`. -/
@[simp]
theorem bit_eq_one_iff (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> norm_num [bit]

/-- `bit b = 0` iff `b = false`. -/
@[simp]
theorem bit_eq_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by
  cases b <;> norm_num [bit]

/-- A real-valued vector is binary if every entry is `0` or `1`. -/
def IsBinary {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i, v i = 0 ∨ v i = 1

/-- Convert a Boolean assignment `x : ι → Bool` into a binary real vector `ι → ℝ`. -/
def bitVec {ι : Type*} (x : ι → Bool) : ι → ℝ := fun i ↦ bit (x i)

/-- Every `bitVec x` is a binary vector. -/
theorem isBinary_bitVec {ι : Type*} (x : ι → Bool) : IsBinary (bitVec x) := by
  intro i
  cases h : x i <;> simp [bitVec, h]

/-- Every binary real vector arises as `bitVec x` for a unique Boolean assignment `x`. -/
theorem exists_bitVec_of_isBinary {ι : Type*} {v : ι → ℝ} (hv : IsBinary v) :
    ∃ x : ι → Bool, bitVec x = v := by
  classical
  refine ⟨fun i ↦ decide (v i = 1), funext fun i ↦ ?_⟩
  rcases hv i with h0 | h1
  · simp [bitVec, h0]
  · simp [bitVec, h1]

/-- Number of `true` entries of `x` in a finite set `R`. -/
@[expose]
def countTrue {ι : Type*} (R : Finset ι) (x : ι → Bool) : ℕ :=
  (R.filter fun i ↦ x i = true).card

/-- Cardinality of filtered `true` entries equals `countTrue`. -/
theorem countTrue_eq_card_filter {ι : Type*} (R : Finset ι) (x : ι → Bool) :
    countTrue R x = (R.filter fun i ↦ x i = true).card := rfl

/-- `countTrue R x ≤ 1` iff any two `true` elements in `R` are equal. -/
theorem countTrue_le_one_iff {ι : Type*} (R : Finset ι) (x : ι → Bool) :
    countTrue R x ≤ 1 ↔ ∀ a ∈ R, ∀ b ∈ R, x a = true → x b = true → a = b := by
  unfold countTrue
  rw [Finset.card_le_one]
  constructor
  · intro h a ha b hb hxa hxb
    exact h a (Finset.mem_filter.mpr ⟨ha, hxa⟩) b (Finset.mem_filter.mpr ⟨hb, hxb⟩)
  · intro h a ha b hb
    exact h a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- Partitioning a finset `S` by a key function `f` decomposes `countTrue S x` as a sum over fibers.
-/
theorem sum_countTrue_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (x : α → Bool) :
    ∑ b ∈ S.image f, countTrue (S.filter fun a ↦ f a = b) x = countTrue S x := by
  classical
  unfold countTrue
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b, _, ⟨haS, _⟩, hxa⟩; exact ⟨haS, hxa⟩
    · rintro ⟨haS, hxa⟩; exact ⟨f a, ⟨a, haS, rfl⟩, ⟨haS, rfl⟩, hxa⟩
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.1.2.symm.trans ha₂.1.2)

/-- The sum of `bit (x i)` over `R` equals the cast of `countTrue R x`. -/
theorem sum_bit_eq_countTrue {ι : Type*} (R : Finset ι) (x : ι → Bool) :
    ∑ i ∈ R, bit (x i) = (countTrue R x : ℝ) := by
  unfold countTrue
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [bit]

/-- Number of `true` entries of `x` on a finite index set `ι`. -/
@[expose]
def totalTrue {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  countTrue Finset.univ x

/-- Cardinality of all `true` entries equals `totalTrue`. -/
theorem totalTrue_eq_card_filter {ι : Type*} [Fintype ι] (x : ι → Bool) :
    totalTrue x = (Finset.univ.filter fun i ↦ x i = true).card := rfl

/-- The sum of `bit (x i)` over all `i : ι` equals `(totalTrue x : ℝ)`. -/
theorem sum_bit_univ_eq_totalTrue {ι : Type*} [Fintype ι] (x : ι → Bool) :
    ∑ i : ι, bit (x i) = (totalTrue x : ℝ) :=
  sum_bit_eq_countTrue Finset.univ x

/-- A Quadratic Unconstrained Binary Optimization (QUBO) objective on variable set `ι`,
represented by an interaction matrix `coeff : Matrix ι ι ℝ` and constant offset `offset : ℝ`,
evaluating on binary assignments `x : ι → Bool` as `xᵀ · coeff · x + offset`. -/
@[ext]
structure QuboForm (ι : Type*) where
  /-- Quadratic interaction matrix (linear terms lie on the diagonal since `xᵢ² = xᵢ`). -/
  coeff : Matrix ι ι ℝ
  /-- Constant energy offset. -/
  offset : ℝ

namespace QuboForm

variable {ι : Type*}

/-- Evaluate a QUBO objective on a binary assignment `x : ι → Bool`. -/
def eval [Fintype ι] (Q : QuboForm ι) (x : ι → Bool) : ℝ :=
  dotProduct (bitVec x) (Matrix.mulVec Q.coeff (bitVec x)) + Q.offset

/-- Expanded double-sum formula for `QuboForm.eval`. -/
theorem eval_eq_sum [Fintype ι] (Q : QuboForm ι) (x : ι → Bool) :
    Q.eval x = (∑ i : ι, ∑ j : ι, Q.coeff i j * bit (x i) * bit (x j)) + Q.offset := by
  unfold eval dotProduct Matrix.mulVec bitVec
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

instance : Zero (QuboForm ι) := ⟨⟨0, 0⟩⟩
instance : Add (QuboForm ι) := ⟨fun Q₁ Q₂ ↦ ⟨Q₁.coeff + Q₂.coeff, Q₁.offset + Q₂.offset⟩⟩
instance : SMul ℝ (QuboForm ι) := ⟨fun a Q ↦ ⟨a • Q.coeff, a * Q.offset⟩⟩

@[simp]
theorem zero_coeff : (0 : QuboForm ι).coeff = 0 := rfl

@[simp]
theorem zero_offset : (0 : QuboForm ι).offset = 0 := rfl

@[simp]
theorem add_coeff (Q₁ Q₂ : QuboForm ι) : (Q₁ + Q₂).coeff = Q₁.coeff + Q₂.coeff := rfl

@[simp]
theorem add_offset (Q₁ Q₂ : QuboForm ι) : (Q₁ + Q₂).offset = Q₁.offset + Q₂.offset := rfl

@[simp]
theorem smul_coeff (a : ℝ) (Q : QuboForm ι) : (a • Q).coeff = a • Q.coeff := rfl

@[simp]
theorem smul_offset (a : ℝ) (Q : QuboForm ι) : (a • Q).offset = a * Q.offset := rfl

instance : AddCommMonoid (QuboForm ι) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := nsmulRec

@[simp]
theorem eval_zero [Fintype ι] (x : ι → Bool) : (0 : QuboForm ι).eval x = 0 := by
  simp [eval_eq_sum]

@[simp]
theorem eval_add [Fintype ι] (Q₁ Q₂ : QuboForm ι) (x : ι → Bool) :
    (Q₁ + Q₂).eval x = Q₁.eval x + Q₂.eval x := by
  simp only [eval_eq_sum, add_coeff, add_offset, Matrix.add_apply]
  have h1 : ∀ i j : ι, (Q₁.coeff i j + Q₂.coeff i j) * bit (x i) * bit (x j) =
      Q₁.coeff i j * bit (x i) * bit (x j) + Q₂.coeff i j * bit (x i) * bit (x j) := by
    intro i j; ring
  simp only [h1, Finset.sum_add_distrib]
  ring

@[simp]
theorem eval_smul [Fintype ι] (a : ℝ) (Q : QuboForm ι) (x : ι → Bool) :
    (a • Q).eval x = a * Q.eval x := by
  simp only [eval_eq_sum, smul_coeff, smul_offset, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ i j : ι, a * Q.coeff i j * bit (x i) * bit (x j) =
      a * (Q.coeff i j * bit (x i) * bit (x j)) := by
    intro i j; ring
  simp only [h1, ← Finset.mul_sum]
  ring

/-- Evaluation commutes with finite sums of QUBO objectives. -/
theorem eval_sum [Fintype ι] {α : Type*} (s : Finset α) (F : α → QuboForm ι) (x : ι → Bool) :
    (∑ k ∈ s, F k).eval x = ∑ k ∈ s, (F k).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Build a QUBO objective from a linear weight vector `ℓ`, quadratic matrix `A`, and offset `c`:
on binary inputs `x`, `xᵢ² = xᵢ` folds linear weights into the diagonal `A + diagonal ℓ`. -/
def ofLinearQuad [DecidableEq ι] (ℓ : ι → ℝ) (A : Matrix ι ι ℝ) (c : ℝ) : QuboForm ι where
  coeff := A + Matrix.diagonal ℓ
  offset := c

/-- Evaluating `ofLinearQuad ℓ A c` gives `c + ∑ i, ℓ i * x i + ∑ i, ∑ j, A i j * x i * x j`. -/
theorem eval_ofLinearQuad [Fintype ι] [DecidableEq ι] (ℓ : ι → ℝ) (A : Matrix ι ι ℝ) (c : ℝ)
    (x : ι → Bool) :
    (ofLinearQuad ℓ A c).eval x =
      (∑ i : ι, ∑ j : ι, A i j * bit (x i) * bit (x j)) +
        (∑ i : ι, ℓ i * bit (x i)) + c := by
  rw [eval_eq_sum]
  simp only [ofLinearQuad, Matrix.add_apply]
  have hsplit : ∀ i j : ι,
      (A i j + Matrix.diagonal ℓ i j) * bit (x i) * bit (x j) =
        A i j * bit (x i) * bit (x j) + Matrix.diagonal ℓ i j * bit (x i) * bit (x j) := by
    intro i j; ring
  simp only [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ i : ι, ∑ j : ι, Matrix.diagonal ℓ i j * bit (x i) * bit (x j)) =
      ∑ i : ι, ℓ i * bit (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      rw [mul_assoc, bit_mul_self]
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne ℓ (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]

end QuboForm

/-! ### Primitive QUBO Building Blocks -/

section Primitives

variable {ι : Type*}

/-- Quadratic region-target QUBO `(target - ∑_{i ∈ R} x_i)²` (Eq. (1), (2), (5), (8), (11), (13)).
Expanded on binary variables: `target² + ∑_{i ∈ R} (1 - 2·target) x_i + ∑_{i,j ∈ R, i ≠ j} x_i x_j`.
-/
def regionTargetQubo [DecidableEq ι] (R : Finset ι) (target : ℝ) : QuboForm ι :=
  QuboForm.ofLinearQuad
    (fun i ↦ if i ∈ R then -2 * target else 0)
    (Matrix.of fun i j ↦ if i ∈ R ∧ j ∈ R then 1 else 0)
    (target ^ 2)

/-- `regionTargetQubo R target` evaluates exactly to `(target - ∑ i ∈ R, bit (x i)) ^ 2`. -/
theorem regionTargetQubo_eval [Fintype ι] [DecidableEq ι] (R : Finset ι) (target : ℝ)
    (x : ι → Bool) :
    (regionTargetQubo R target).eval x = (target - ∑ i ∈ R, bit (x i)) ^ 2 := by
  rw [regionTargetQubo, QuboForm.eval_ofLinearQuad]
  simp only [Matrix.of_apply]
  have hquad :
      (∑ i : ι, ∑ j : ι,
        (if i ∈ R ∧ j ∈ R then (1 : ℝ) else 0) * bit (x i) * bit (x j)) =
      (∑ i ∈ R, bit (x i)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    have hinner : ∀ i : ι,
        (∑ j : ι, (if i ∈ R ∧ j ∈ R then (1 : ℝ) else 0) * bit (x i) * bit (x j)) =
        if i ∈ R then bit (x i) * ∑ j ∈ R, bit (x j) else 0 := by
      intro i
      by_cases hi : i ∈ R
      · simp only [hi, true_and, ite_true]
        rw [Finset.mul_sum]
        have hflt : Finset.univ.filter (fun j ↦ j ∈ R) = R := by
          ext j; simp
        rw [← hflt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ R <;> simp [hj]
      · simp [hi]
    simp only [hinner]
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i ↦ i ∈ R) = R := by ext i; simp
    rw [hflt]
  have hlin : (∑ i : ι, (if i ∈ R then -2 * target else 0) * bit (x i)) =
      -2 * target * ∑ i ∈ R, bit (x i) := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : ι, (if i ∈ R then -2 * target else 0) * bit (x i) =
        if i ∈ R then -2 * target * bit (x i) else 0 := by
      intro i; by_cases hi : i ∈ R <;> simp [hi]
    simp only [h1, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i ↦ i ∈ R) = R := by ext i; simp
    rw [hflt]
  rw [hquad, hlin]
  ring

/-- `regionTargetQubo` is always nonnegative. -/
theorem regionTargetQubo_nonneg [Fintype ι] [DecidableEq ι] (R : Finset ι) (target : ℝ)
    (x : ι → Bool) :
    0 ≤ (regionTargetQubo R target).eval x := by
  rw [regionTargetQubo_eval]
  positivity

/-- Exact integer region-count QUBO `(q - ∑_{i ∈ R} x_i)²` vanishes iff `countTrue R x = q`. -/
theorem regionExactQubo_eq_zero_iff [Fintype ι] [DecidableEq ι] (R : Finset ι) (q : ℕ)
    (x : ι → Bool) :
    (regionTargetQubo R (q : ℝ)).eval x = 0 ↔ countTrue R x = q := by
  rw [regionTargetQubo_eval, sum_bit_eq_countTrue, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ Nat.cast_injective h.symm, fun h ↦ by rw [h]⟩

/-- Core half-integer square bound: for every integer count `s` and target `v`,
`((v : ℝ) + 1/2 - s)² ≥ 1/4`. -/
theorem half_shift_sq_ge_quarter (v s : ℕ) :
    (1 : ℝ) / 4 ≤ ((v : ℝ) + 1 / 2 - (s : ℝ)) ^ 2 := by
  have h : (1 : ℤ) ≤ (2 * ((v : ℤ) - (s : ℤ)) + 1) ^ 2 := by
    have hne : (2 * ((v : ℤ) - (s : ℤ)) + 1 : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℤ) < (2 * ((v : ℤ) - (s : ℤ)) + 1) ^ 2 := sq_pos_of_ne_zero hne
    omega
  have hR : (1 : ℝ) ≤ ((2 * ((v : ℤ) - (s : ℤ)) + 1 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast h
  have hid : ((v : ℝ) + 1 / 2 - (s : ℝ)) ^ 2 =
      (((2 * ((v : ℤ) - (s : ℤ)) + 1 : ℤ) : ℝ) ^ 2) / 4 := by
    push_cast
    ring
  linarith

/-- Core half-integer equality characterization:
`((v : ℝ) + 1/2 - s)² = 1/4` iff `s = v ∨ s = v + 1`. -/
theorem half_shift_sq_eq_quarter_iff (v s : ℕ) :
    ((v : ℝ) + 1 / 2 - (s : ℝ)) ^ 2 = 1 / 4 ↔ s = v ∨ s = v + 1 := by
  constructor
  · intro h
    have h1 : (2 * ((v : ℤ) - (s : ℤ)) + 1) ^ 2 = 1 := by
      have hR : ((2 * ((v : ℤ) - (s : ℤ)) + 1 : ℤ) : ℝ) ^ 2 = 1 := by
        push_cast
        linarith
      exact_mod_cast hR
    have h2 : (2 * ((v : ℤ) - (s : ℤ)) + 1 = 1) ∨ (2 * ((v : ℤ) - (s : ℤ)) + 1 = -1) :=
      sq_eq_one_iff.mp h1
    omega
  · rintro (rfl | rfl) <;> push_cast <;> ring

/-- Consecutive-two region count QUBO `(v + 1/2 - ∑_{i ∈ R} x_i)²` (Eq. (12)). -/
def regionConsecQubo [DecidableEq ι] (R : Finset ι) (v : ℕ) : QuboForm ι :=
  regionTargetQubo R ((v : ℝ) + 1 / 2)

/-- `regionConsecQubo R v` evaluates to `(v + 1/2 - ∑ i ∈ R, bit (x i))²`. -/
theorem regionConsecQubo_eval [Fintype ι] [DecidableEq ι] (R : Finset ι) (v : ℕ)
    (x : ι → Bool) :
    (regionConsecQubo R v).eval x = ((v : ℝ) + 1 / 2 - ∑ i ∈ R, bit (x i)) ^ 2 :=
  regionTargetQubo_eval R ((v : ℝ) + 1 / 2) x

/-- Lower bound for consecutive-two region QUBO: energy is at least `1/4`. -/
theorem regionConsecQubo_ge_quarter [Fintype ι] [DecidableEq ι] (R : Finset ι) (v : ℕ)
    (x : ι → Bool) :
    (1 : ℝ) / 4 ≤ (regionConsecQubo R v).eval x := by
  rw [regionConsecQubo_eval, sum_bit_eq_countTrue]
  exact half_shift_sq_ge_quarter v (countTrue R x)

/-- Exact characterization of the minimum energy `1/4` for `regionConsecQubo`:
achieved iff the region contains `v` or `v + 1` occupied cells. -/
theorem regionConsecQubo_eq_quarter_iff [Fintype ι] [DecidableEq ι] (R : Finset ι) (v : ℕ)
    (x : ι → Bool) :
    (regionConsecQubo R v).eval x = 1 / 4 ↔ countTrue R x = v ∨ countTrue R x = v + 1 := by
  rw [regionConsecQubo_eval, sum_bit_eq_countTrue]
  exact half_shift_sq_eq_quarter_iff v (countTrue R x)

/-- Unified single/consecutive region QUBO `(q + t/2 - ∑_{i ∈ R} x_i)²` (Sec. 2.3.4, Eq. (14)).
Here `t = false` imposes `countTrue R x = q` (min `0`) and `t = true` imposes
`countTrue R x ∈ {q, q + 1}` (min `1/4`). -/
def regionUnifiedQubo [DecidableEq ι] (R : Finset ι) (q : ℕ) (t : Bool) : QuboForm ι :=
  regionTargetQubo R ((q : ℝ) + bit t / 2)

/-- Evaluation formula for `regionUnifiedQubo`. -/
theorem regionUnifiedQubo_eval [Fintype ι] [DecidableEq ι] (R : Finset ι) (q : ℕ) (t : Bool)
    (x : ι → Bool) :
    (regionUnifiedQubo R q t).eval x = ((q : ℝ) + bit t / 2 - ∑ i ∈ R, bit (x i)) ^ 2 :=
  regionTargetQubo_eval R ((q : ℝ) + bit t / 2) x

/-- Minimum energy of a single unified region term: `0` if `t = false`, `1/4` if `t = true`. -/
def regionUnifiedMin (t : Bool) : ℝ := bit t / 4

/-- `regionUnifiedQubo` is always at least `regionUnifiedMin t`. -/
theorem regionUnifiedQubo_ge [Fintype ι] [DecidableEq ι] (R : Finset ι) (q : ℕ) (t : Bool)
    (x : ι → Bool) :
    regionUnifiedMin t ≤ (regionUnifiedQubo R q t).eval x := by
  cases t
  · simp only [regionUnifiedMin, regionUnifiedQubo, bit_false, zero_div, add_zero]
    exact regionTargetQubo_nonneg R (q : ℝ) x
  · simp only [regionUnifiedMin, regionUnifiedQubo, bit_true]
    exact regionConsecQubo_ge_quarter R q x

/-- `regionUnifiedQubo` achieves its minimum iff the exact (`t = false`) or consecutive-two
(`t = true`) region constraint holds. -/
theorem regionUnifiedQubo_eq_min_iff [Fintype ι] [DecidableEq ι] (R : Finset ι) (q : ℕ)
    (t : Bool) (x : ι → Bool) :
    (regionUnifiedQubo R q t).eval x = regionUnifiedMin t ↔
      (if t then countTrue R x = q ∨ countTrue R x = q + 1 else countTrue R x = q) := by
  cases t
  · simp only [regionUnifiedMin, regionUnifiedQubo, bit_false, zero_div, add_zero,
      Bool.false_eq_true, ite_false]
    exact regionExactQubo_eq_zero_iff R q x
  · simp only [regionUnifiedMin, regionUnifiedQubo, bit_true, ite_true]
    exact regionConsecQubo_eq_quarter_iff R q x

/-- Pairwise threat / attack QUBO `∑_u ∑_{v ∈ D u} x_u x_v` (Eq. (3), (7), (10), (19), (21)). -/
def attackQubo [DecidableEq ι] (D : ι → Finset ι) : QuboForm ι where
  coeff := Matrix.of fun u v ↦ if v ∈ D u then 1 else 0
  offset := 0

/-- `attackQubo D` evaluates to `∑ u, ∑ v ∈ D u, bit (x u) * bit (x v)`. -/
theorem attackQubo_eval [Fintype ι] [DecidableEq ι] (D : ι → Finset ι) (x : ι → Bool) :
    (attackQubo D).eval x = ∑ u : ι, ∑ v ∈ D u, bit (x u) * bit (x v) := by
  rw [QuboForm.eval_eq_sum]
  simp only [attackQubo, Matrix.of_apply, add_zero]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h1 : ∀ v : ι, (if v ∈ D u then (1 : ℝ) else 0) * bit (x u) * bit (x v) =
      if v ∈ D u then bit (x u) * bit (x v) else 0 := by
    intro v; by_cases hv : v ∈ D u <;> simp [hv]
  simp only [h1, ← Finset.sum_filter]
  have hflt : Finset.univ.filter (fun v ↦ v ∈ D u) = D u := by ext v; simp
  rw [hflt]

/-- `attackQubo D` is always nonnegative. -/
theorem attackQubo_nonneg [Fintype ι] [DecidableEq ι] (D : ι → Finset ι) (x : ι → Bool) :
    0 ≤ (attackQubo D).eval x := by
  rw [attackQubo_eval]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (bit_nonneg (x u)) (bit_nonneg (x v))

/-- `attackQubo D` vanishes iff no occupied cell `u` attacks an occupied cell `v ∈ D u`. -/
theorem attackQubo_eq_zero_iff [Fintype ι] [DecidableEq ι] (D : ι → Finset ι) (x : ι → Bool) :
    (attackQubo D).eval x = 0 ↔ ∀ u, ∀ v ∈ D u, x u = true → x v = false := by
  rw [attackQubo_eval]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (bit_nonneg (x u)) (bit_nonneg (x v)))]
  constructor
  · intro h u v hv hxu
    have hu := h u (Finset.mem_univ u)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
      mul_nonneg (bit_nonneg (x u)) (bit_nonneg (x w)))] at hu
    have huv := hu v hv
    rw [hxu, bit_true, one_mul, bit_eq_zero_iff] at huv
    exact huv
  · intro h u _
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    cases hxu : x u
    · simp
    · simp [h u v hv hxu]

/-- Pointwise algebraic identity relating the fractional soft-region term `(1/2 - ∑_{u ∈ R} x_u)²`
to the pairwise product penalty `∑_{u ∈ R} ∑_{v ∈ R \ {u}} x_u x_v` (Sec. 2.4.2):
the two objectives differ by the exact constant `1/4` on every binary configuration. -/
theorem softRegion_eq_pairwise_add_quarter [DecidableEq ι] (R : Finset ι) (x : ι → Bool) :
    ((1 : ℝ) / 2 - ∑ u ∈ R, bit (x u)) ^ 2 =
      (∑ u ∈ R, ∑ v ∈ R.erase u, bit (x u) * bit (x v)) + 1 / 4 := by
  have hsq : (∑ u ∈ R, bit (x u)) ^ 2 =
      (∑ u ∈ R, bit (x u)) + ∑ u ∈ R, ∑ v ∈ R.erase u, bit (x u) * bit (x v) := by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ u ∈ R,
        bit (x u) * ∑ v ∈ R, bit (x v) =
          bit (x u) + ∑ v ∈ R.erase u, bit (x u) * bit (x v) := by
      intro u hu
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, bit_mul_self]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  linarith [show ((1 : ℝ) / 2 - ∑ u ∈ R, bit (x u)) ^ 2 =
    1 / 4 - ∑ u ∈ R, bit (x u) + (∑ u ∈ R, bit (x u)) ^ 2 by ring]

/-- Weighted linear counting QUBO `-∑_u w_u x_u` (Sec. 2.6, Eq. (22)). -/
def linearNegWeightQubo [DecidableEq ι] (w : ι → ℝ) : QuboForm ι :=
  QuboForm.ofLinearQuad (fun u ↦ -w u) 0 0

/-- `linearNegWeightQubo w` evaluates to `-∑ u, w u * bit (x u)`. -/
theorem linearNegWeightQubo_eval [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (x : ι → Bool) :
    (linearNegWeightQubo w).eval x = -(∑ u : ι, w u * bit (x u)) := by
  rw [linearNegWeightQubo, QuboForm.eval_ofLinearQuad]
  simp [Finset.sum_neg_distrib]

private theorem sum_symmPair_matrix [Fintype ι] [DecidableEq ι] (c : ℝ) (u v : ι) (x : ι → Bool) :
    (∑ i : ι, ∑ j : ι,
      ((if i = u ∧ j = v then c else 0) + (if i = v ∧ j = u then c else 0)) *
        bit (x i) * bit (x j)) =
    2 * c * bit (x u) * bit (x v) := by
  have h1 : ∀ i j : ι,
      ((if i = u ∧ j = v then c else 0) + (if i = v ∧ j = u then c else 0)) *
        bit (x i) * bit (x j) =
      (if i = u ∧ j = v then c * bit (x i) * bit (x j) else 0) +
        (if i = v ∧ j = u then c * bit (x i) * bit (x j) else 0) := by
    intro i j; split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib]
  have hsingle : ∀ a b : ι,
      (∑ i : ι, ∑ j : ι, if i = a ∧ j = b then c * bit (x i) * bit (x j) else 0) =
      c * bit (x a) * bit (x b) := by
    intro a b
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsingle u v, hsingle v u]
  ring

/-- Equality constraint QUBO `x_u(1 - x_v) + (1 - x_u)x_v` (Sec. 3.2, Eq. (28)–(29)). -/
def equalPairQubo [DecidableEq ι] (u v : ι) : QuboForm ι :=
  QuboForm.ofLinearQuad
    (fun i ↦ (if i = u then 1 else 0) + (if i = v then 1 else 0))
    (Matrix.of fun i j ↦ (if i = u ∧ j = v then -1 else 0) + (if i = v ∧ j = u then -1 else 0))
    0

/-- `equalPairQubo u v` evaluates to `bit (x u) * (1 - bit (x v)) + (1 - bit (x u)) * bit (x v)`. -/
theorem equalPairQubo_eval [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (equalPairQubo u v).eval x =
      bit (x u) * (1 - bit (x v)) + (1 - bit (x u)) * bit (x v) := by
  rw [equalPairQubo, QuboForm.eval_ofLinearQuad]
  simp only [Matrix.of_apply]
  have hlin : (∑ i : ι, ((if i = u then (1 : ℝ) else 0) + (if i = v then 1 else 0)) * bit (x i)) =
      bit (x u) + bit (x v) := by
    have h1 : ∀ i : ι,
        ((if i = u then (1 : ℝ) else 0) + (if i = v then 1 else 0)) * bit (x i) =
          (if i = u then bit (x i) else 0) + (if i = v then bit (x i) else 0) := by
      intro i; split_ifs <;> ring
    simp [h1, Finset.sum_add_distrib]
  rw [hlin, sum_symmPair_matrix (-1) u v x]
  ring

/-- `equalPairQubo u v` equals `0` when `x u = x v` and `1` when `x u ≠ x v`. -/
theorem equalPairQubo_eval_eq_ite [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (equalPairQubo u v).eval x = if x u = x v then 0 else 1 := by
  rw [equalPairQubo_eval]
  cases x u <;> cases x v <;> norm_num [bit]

/-- `equalPairQubo u v` is always nonnegative. -/
theorem equalPairQubo_nonneg [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    0 ≤ (equalPairQubo u v).eval x := by
  rw [equalPairQubo_eval_eq_ite]
  split_ifs <;> norm_num

/-- `equalPairQubo u v` is nonnegative and vanishes iff `x u = x v`. -/
theorem equalPairQubo_eq_zero_iff [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (equalPairQubo u v).eval x = 0 ↔ x u = x v := by
  rw [equalPairQubo_eval_eq_ite]
  split_ifs with h <;> simp [h]

/-- Cross constraint QUBO `x_u x_v + (1 - x_u)(1 - x_v)` (Sec. 3.2, Eq. (30)–(31)). -/
def crossPairQubo [DecidableEq ι] (u v : ι) : QuboForm ι :=
  QuboForm.ofLinearQuad
    (fun i ↦ (if i = u then -1 else 0) + (if i = v then -1 else 0))
    (Matrix.of fun i j ↦ (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0))
    1

/-- `crossPairQubo u v` evaluates to `bit (x u) * bit (x v) + (1 - bit (x u)) * (1 - bit (x v))`. -/
theorem crossPairQubo_eval [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (crossPairQubo u v).eval x =
      bit (x u) * bit (x v) + (1 - bit (x u)) * (1 - bit (x v)) := by
  rw [crossPairQubo, QuboForm.eval_ofLinearQuad]
  simp only [Matrix.of_apply]
  have hlin : (∑ i : ι, ((if i = u then (-1 : ℝ) else 0) + (if i = v then -1 else 0)) * bit (x i)) =
      -bit (x u) - bit (x v) := by
    have h1 : ∀ i : ι,
        ((if i = u then (-1 : ℝ) else 0) + (if i = v then -1 else 0)) * bit (x i) =
          (if i = u then -bit (x i) else 0) + (if i = v then -bit (x i) else 0) := by
      intro i; split_ifs <;> ring
    simp [h1, Finset.sum_add_distrib]
    ring
  rw [hlin, sum_symmPair_matrix 1 u v x]
  ring

/-- `crossPairQubo u v` equals `0` when `x u ≠ x v` and `1` when `x u = x v`. -/
theorem crossPairQubo_eval_eq_ite [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (crossPairQubo u v).eval x = if x u ≠ x v then 0 else 1 := by
  rw [crossPairQubo_eval]
  cases x u <;> cases x v <;> norm_num [bit]

/-- `crossPairQubo u v` is always nonnegative. -/
theorem crossPairQubo_nonneg [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    0 ≤ (crossPairQubo u v).eval x := by
  rw [crossPairQubo_eval_eq_ite]
  split_ifs <;> norm_num

/-- `crossPairQubo u v` is nonnegative and vanishes iff `x u ≠ x v`. -/
theorem crossPairQubo_eq_zero_iff [Fintype ι] [DecidableEq ι] (u v : ι) (x : ι → Bool) :
    (crossPairQubo u v).eval x = 0 ↔ x u ≠ x v := by
  rw [crossPairQubo_eval_eq_ite]
  split_ifs with h <;> simp [h]

/-- For a symmetric irreflexive attack relation `D` on a linearly ordered index type,
summing only over ordered pairs `u < v` (`D' u = {v ∈ D u | u < v}`) vanishes iff no two
mutually attacking cells are simultaneously occupied (deduplicating symmetric pairs, Sec. 2.2,
2.5). -/
theorem attackQubo_upper_eq_zero_iff [Fintype ι] [LinearOrder ι]
    (D : ι → Finset ι) (hsymm : ∀ u v, v ∈ D u ↔ u ∈ D v) (hirr : ∀ u, u ∉ D u)
    (x : ι → Bool) :
    (attackQubo (fun u ↦ (D u).filter (fun v ↦ u < v))).eval x = 0 ↔
      ∀ u, ∀ v ∈ D u, x u = true → x v = false := by
  rw [attackQubo_eq_zero_iff]
  constructor
  · intro h u v hv hxu
    by_cases hlt : u < v
    · exact h u v (Finset.mem_filter.mpr ⟨hv, hlt⟩) hxu
    · have hne : u ≠ v := fun heq ↦ hirr u (heq ▸ hv)
      have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
      by_contra hxv
      have hxv' : x v = true := by cases h' : x v <;> simp_all
      have huf := h v u (Finset.mem_filter.mpr ⟨(hsymm u v).mp hv, hgt⟩) hxv'
      rw [hxu] at huf
      exact Bool.noConfusion huf
  · intro h u v hv hxu
    exact h u v (Finset.mem_filter.mp hv).1 hxu

end Primitives

/-! ### Rectangular Board Row & Column Helpers -/

section Board

/-- All cells in row `i` of an `N × M` board. -/
@[expose]
def rowCells (N M : ℕ) (i : Fin N) : Finset (Fin N × Fin M) :=
  Finset.univ.image fun j : Fin M ↦ (i, j)

/-- All cells in column `j` of an `N × M` board. -/
@[expose]
def colCells (N M : ℕ) (j : Fin M) : Finset (Fin N × Fin M) :=
  Finset.univ.image fun i : Fin N ↦ (i, j)

/-- Membership characterization for `rowCells`. -/
@[simp]
theorem mem_rowCells {N M : ℕ} {i : Fin N} {c : Fin N × Fin M} :
    c ∈ rowCells N M i ↔ c.1 = i := by
  simp only [rowCells, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ by rw [← hj], fun h ↦ ⟨c.2, Prod.ext h.symm rfl⟩⟩

/-- Membership characterization for `colCells`. -/
@[simp]
theorem mem_colCells {N M : ℕ} {j : Fin M} {c : Fin N × Fin M} :
    c ∈ colCells N M j ↔ c.2 = j := by
  simp only [colCells, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi], fun h ↦ ⟨c.1, Prod.ext rfl h.symm⟩⟩

/-- Sum of `bit (x (i, j))` across row `i` equals `∑ c ∈ rowCells N M i, bit (x c)`. -/
theorem sum_rowCells_bit {N M : ℕ} (x : Fin N × Fin M → Bool) (i : Fin N) :
    ∑ c ∈ rowCells N M i, bit (x c) = ∑ j : Fin M, bit (x (i, j)) := by
  rw [rowCells, Finset.sum_image]
  intro a _ b _ hab
  exact congrArg Prod.snd hab

/-- Sum of `bit (x (i, j))` down column `j` equals `∑ c ∈ colCells N M j, bit (x c)`. -/
theorem sum_colCells_bit {N M : ℕ} (x : Fin N × Fin M → Bool) (j : Fin M) :
    ∑ c ∈ colCells N M j, bit (x c) = ∑ i : Fin N, bit (x (i, j)) := by
  rw [colCells, Finset.sum_image]
  intro a _ b _ hab
  exact congrArg Prod.fst hab

/-- Summing row counts across all rows yields the total number of occupied cells on the board. -/
theorem sum_countTrue_rowCells {N M : ℕ} (x : Fin N × Fin M → Bool) :
    ∑ i : Fin N, countTrue (rowCells N M i) x = totalTrue x := by
  have hR : ((∑ i : Fin N, countTrue (rowCells N M i) x : ℕ) : ℝ) = (totalTrue x : ℝ) := by
    rw [Nat.cast_sum, ← sum_bit_univ_eq_totalTrue]
    simp only [← sum_bit_eq_countTrue, sum_rowCells_bit]
    rw [← Fintype.sum_prod_type']
  exact Nat.cast_injective hR

/-- Summing column counts across all columns yields the total number of occupied cells. -/
theorem sum_countTrue_colCells {N M : ℕ} (x : Fin N × Fin M → Bool) :
    ∑ j : Fin M, countTrue (colCells N M j) x = totalTrue x := by
  have hR : ((∑ j : Fin M, countTrue (colCells N M j) x : ℕ) : ℝ) = (totalTrue x : ℝ) := by
    rw [Nat.cast_sum, ← sum_bit_univ_eq_totalTrue]
    simp only [← sum_bit_eq_countTrue, sum_colCells_bit]
    rw [← Fintype.sum_prod_type_right']
  exact Nat.cast_injective hR

/-- Generalized row-count QUBO `Q_r = ∑_{i=1}^N (r_i - ∑_{j=1}^M x_{ij})²` (Eq. (1), (8)). -/
def rowCountQubo (N M : ℕ) (r : Fin N → ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin N, regionTargetQubo (rowCells N M i) (r i : ℝ)

/-- Generalized column-count QUBO `Q_c = ∑_{j=1}^M (c_j - ∑_{i=1}^N x_{ij})²` (Eq. (2), (9)). -/
def colCountQubo (N M : ℕ) (c : Fin M → ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ j : Fin M, regionTargetQubo (colCells N M j) (c j : ℝ)

/-- Evaluation formula for `rowCountQubo`. -/
theorem rowCountQubo_eval (N M : ℕ) (r : Fin N → ℕ) (x : Fin N × Fin M → Bool) :
    (rowCountQubo N M r).eval x =
      ∑ i : Fin N, (regionTargetQubo (rowCells N M i) (r i : ℝ)).eval x := by
  rw [rowCountQubo, QuboForm.eval_sum]

/-- Evaluation formula for `colCountQubo`. -/
theorem colCountQubo_eval (N M : ℕ) (c : Fin M → ℕ) (x : Fin N × Fin M → Bool) :
    (colCountQubo N M c).eval x =
      ∑ j : Fin M, (regionTargetQubo (colCells N M j) (c j : ℝ)).eval x := by
  rw [colCountQubo, QuboForm.eval_sum]

/-- `rowCountQubo` is nonnegative and vanishes iff every row `i` has exactly `r i` ones. -/
theorem rowCountQubo_nonneg (N M : ℕ) (r : Fin N → ℕ) (x : Fin N × Fin M → Bool) :
    0 ≤ (rowCountQubo N M r).eval x := by
  rw [rowCountQubo, QuboForm.eval_sum]
  exact Finset.sum_nonneg fun i _ ↦ regionTargetQubo_nonneg _ _ _

/-- Zero-energy characterization of `rowCountQubo`. -/
theorem rowCountQubo_eq_zero_iff (N M : ℕ) (r : Fin N → ℕ) (x : Fin N × Fin M → Bool) :
    (rowCountQubo N M r).eval x = 0 ↔ ∀ i : Fin N, countTrue (rowCells N M i) x = r i := by
  rw [rowCountQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ regionTargetQubo_nonneg _ _ _]
  simp only [Finset.mem_univ, forall_const, regionExactQubo_eq_zero_iff]

/-- `colCountQubo` is always nonnegative. -/
theorem colCountQubo_nonneg (N M : ℕ) (c : Fin M → ℕ) (x : Fin N × Fin M → Bool) :
    0 ≤ (colCountQubo N M c).eval x := by
  rw [colCountQubo, QuboForm.eval_sum]
  exact Finset.sum_nonneg fun j _ ↦ regionTargetQubo_nonneg _ _ _

/-- Zero-energy characterization of `colCountQubo`. -/
theorem colCountQubo_eq_zero_iff (N M : ℕ) (c : Fin M → ℕ) (x : Fin N × Fin M → Bool) :
    (colCountQubo N M c).eval x = 0 ↔ ∀ j : Fin M, countTrue (colCells N M j) x = c j := by
  rw [colCountQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ regionTargetQubo_nonneg _ _ _]
  simp only [Finset.mem_univ, forall_const, regionExactQubo_eq_zero_iff]

end Board

/-! ### Affine Binary Variable Substitution (Variable Elimination Closure) -/

/-- An affine Boolean substitution for one variable in terms of reduced variables `κ`:
either fixed to a constant `b`, equal to `y k` (`flip = false`), or equal to `!y k`
(`flip = true`, i.e., `1 - y_k`). -/
inductive VarSubst (κ : Type*) where
  /-- Variable fixed to a constant Boolean value. -/
  | const (b : Bool)
  /-- Variable linked to reduced variable `k`, optionally negated (`1 - y_k`). -/
  | var (k : κ) (flip : Bool)
  deriving DecidableEq

namespace VarSubst

/-- Apply a substitution map `σ : ι → VarSubst κ` to a reduced assignment `y : κ → Bool`. -/
def apply {ι κ : Type*} (σ : ι → VarSubst κ) (y : κ → Bool) (i : ι) : Bool :=
  match σ i with
  | const b => b
  | var k false => y k
  | var k true => !(y k)

/-- Applying a constant substitution returns the fixed constant `b`. -/
theorem apply_const {ι κ : Type*} {σ : ι → VarSubst κ} {i : ι} {b : Bool}
    (h : σ i = const b) (y : κ → Bool) : apply σ y i = b := by
  simp [apply, h]

/-- Applying a variable substitution returns `xor flip (y k)`. -/
theorem apply_var {ι κ : Type*} {σ : ι → VarSubst κ} {i : ι} {k : κ} {flip : Bool}
    (h : σ i = var k flip) (y : κ → Bool) : apply σ y i = xor flip (y k) := by
  cases flip <;> simp [apply, h]

/-- Constant term `cᵢ` in the affine representation `bit (apply σ y i) = cᵢ + ∑_k aᵢₖ · bit (y k)`.
-/
def constPart {κ : Type*} : VarSubst κ → ℝ
  | const b => bit b
  | var _ false => 0
  | var _ true => 1

/-- Linear coefficient `aᵢₖ` in `bit (apply σ y i) = cᵢ + ∑_k aᵢₖ · bit (y k)`. -/
def linPart {κ : Type*} [DecidableEq κ] : VarSubst κ → κ → ℝ
  | const _, _ => 0
  | var k false, j => if j = k then 1 else 0
  | var k true, j => if j = k then -1 else 0

/-- Exact affine identity for `bit (apply σ y i)`. -/
theorem bit_apply_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : ι → VarSubst κ) (y : κ → Bool) (i : ι) :
    bit (apply σ y i) = constPart (σ i) + ∑ k : κ, linPart (σ i) k * bit (y k) := by
  unfold apply
  cases h : σ i with
  | const b => simp [constPart, linPart]
  | var k flip =>
    cases flip
    · simp [constPart, linPart]
    · simp [constPart, linPart]
      ring

end VarSubst

/-- Substituting `σ : ι → VarSubst κ` (constants, equalities, and negations `1 - y_k`) into any
`Q : QuboForm ι` produces a genuine reduced `QuboForm κ`. -/
def QuboForm.substitute {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (Q : QuboForm ι) (σ : ι → VarSubst κ) : QuboForm κ :=
  QuboForm.ofLinearQuad
    (fun k ↦ ∑ i : ι, ∑ j : ι,
      Q.coeff i j * (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
        VarSubst.linPart (σ i) k * VarSubst.constPart (σ j)))
    (Matrix.of fun k l ↦ ∑ i : ι, ∑ j : ι,
      Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l)
    ((∑ i : ι, ∑ j : ι, Q.coeff i j * VarSubst.constPart (σ i) * VarSubst.constPart (σ j)) +
      Q.offset)

/-- Variable elimination soundness: evaluating the substituted `QuboForm` on `y : κ → Bool`
equals evaluating the original `QuboForm` on `VarSubst.apply σ y`. -/
theorem QuboForm.eval_substitute {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : QuboForm ι) (σ : ι → VarSubst κ) (y : κ → Bool) :
    (Q.substitute σ).eval y = Q.eval (VarSubst.apply σ y) := by
  rw [QuboForm.substitute, QuboForm.eval_ofLinearQuad, QuboForm.eval_eq_sum]
  have hexpand :
      (∑ i : ι, ∑ j : ι,
        Q.coeff i j * bit (VarSubst.apply σ y i) * bit (VarSubst.apply σ y j)) =
      (∑ i : ι, ∑ j : ι, Q.coeff i j * VarSubst.constPart (σ i) * VarSubst.constPart (σ j)) +
      (∑ k : κ, (∑ i : ι, ∑ j : ι,
        Q.coeff i j * (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
          VarSubst.linPart (σ i) k * VarSubst.constPart (σ j))) * bit (y k)) +
      (∑ k : κ, ∑ l : κ, (∑ i : ι, ∑ j : ι,
        Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l) *
          bit (y k) * bit (y l)) := by
    have hterm : ∀ i j : ι,
        Q.coeff i j * bit (VarSubst.apply σ y i) * bit (VarSubst.apply σ y j) =
        Q.coeff i j * VarSubst.constPart (σ i) * VarSubst.constPart (σ j) +
        (∑ k : κ, Q.coeff i j *
          (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
            VarSubst.linPart (σ i) k * VarSubst.constPart (σ j)) * bit (y k)) +
        (∑ k : κ, ∑ l : κ,
          Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
            bit (y k) * bit (y l)) := by
      intro i j
      rw [VarSubst.bit_apply_eq σ y i, VarSubst.bit_apply_eq σ y j]
      set ci := VarSubst.constPart (σ i)
      set cj := VarSubst.constPart (σ j)
      set Li := fun k ↦ VarSubst.linPart (σ i) k * bit (y k)
      set Lj := fun l ↦ VarSubst.linPart (σ j) l * bit (y l)
      have hmul : (∑ k : κ, Li k) * (∑ l : κ, Lj l) = ∑ k : κ, ∑ l : κ, Li k * Lj l := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      have hq : Q.coeff i j * (ci + ∑ k : κ, Li k) * (cj + ∑ l : κ, Lj l) =
          Q.coeff i j * ci * cj +
          Q.coeff i j * (ci * ∑ k : κ, Lj k + (∑ k : κ, Li k) * cj) +
          Q.coeff i j * ((∑ k : κ, Li k) * (∑ l : κ, Lj l)) := by ring
      rw [hq, hmul]
      congr 1
      · congr 1
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Li, Lj]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Li, Lj]
        ring
    simp only [hterm, Finset.sum_add_distrib]
    congr 1
    · congr 1
      calc
        (∑ i : ι, ∑ j : ι, ∑ k : κ, Q.coeff i j *
            (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
              VarSubst.linPart (σ i) k * VarSubst.constPart (σ j)) * bit (y k))
          = ∑ i : ι, ∑ k : κ, ∑ j : ι, Q.coeff i j *
              (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
                VarSubst.linPart (σ i) k * VarSubst.constPart (σ j)) * bit (y k) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, Q.coeff i j *
              (VarSubst.constPart (σ i) * VarSubst.linPart (σ j) k +
                VarSubst.linPart (σ i) k * VarSubst.constPart (σ j)) * bit (y k) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
    · have hswap1 :
          (∑ i : ι, ∑ j : ι, ∑ k : κ, ∑ l : κ,
            Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
              bit (y k) * bit (y l)) =
          ∑ k : κ, ∑ l : κ, ∑ i : ι, ∑ j : ι,
            Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
              bit (y k) * bit (y l) := by
        calc
          _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, ∑ l : κ,
                Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
                  bit (y k) * bit (y l) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, ∑ l : κ,
                Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
                  bit (y k) * bit (y l) := Finset.sum_comm
          _ = ∑ k : κ, ∑ i : ι, ∑ l : κ, ∑ j : ι,
                Q.coeff i j * VarSubst.linPart (σ i) k * VarSubst.linPart (σ j) l *
                  bit (y k) * bit (y l) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
  rw [hexpand]
  simp only [Matrix.of_apply]
  ring

end

end Papers.arxiv_2410_06429

end
