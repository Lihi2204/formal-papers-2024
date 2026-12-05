module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Unconstrained Binary Optimization (QUBO) Foundations

This module formalizes the QUBO definitions and basic properties from Section 2 (`sec:qvrp_prelim`)
of Friedrich Wagner and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle
Routing* (`arXiv:2412.15665`, `main.tex:275-311`).

## Main definitions

* `bitVal`: coercion from `Bool` to `{0, 1} ⊆ ℝ`.
* `bitVec`: coercion from a binary assignment `x : ι → Bool` to `ι → ℝ`.
* `quboEval`: the quadratic objective `xᵀ Q x` for `Q : Matrix ι ι ℝ` and `x : ι → Bool`
  (`eq:qubo`).
* `upperTriangularize`: conversion of an arbitrary matrix `Q : Matrix (Fin N) (Fin N) ℝ` to an
  upper-triangular matrix with identical binary quadratic form.
* `quboNumQuad`: number of nonzero strictly upper-triangular entries of `Q`.
* `quboDensity`: QUBO matrix density `ρ(Q) ∈ [0, 1]` (`eq:def_density`).

## Main results

* `quboEval_upperTriangularize`: restricting to upper-triangular matrices is without loss of
  generality on `{0, 1}^N`.
* `quboEval_add_diagonal`: linear terms on `{0, 1}^N` can be absorbed into the diagonal of `Q`
  since `xᵢ² = xᵢ`.
* `quboDensity_nonneg` and `quboDensity_le_one`: `ρ(Q) ∈ [0, 1]`.
* `exists_penalty_exact`: for a penalized objective `C₁(x) + P * C₂(x)` on a finite domain with
  `C₂ ≥ 0` and at least one feasible point (`C₂(x) = 0`), every sufficiently large `P > 0` ensures
  that all global minimizers are feasible and minimize `C₁` over the feasible set
  (`eq:qubo_costfunction`).
-/

public section

namespace Papers.arxiv_2412_15665

/-- Real value `0` or `1` associated with a Boolean decision variable. -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Real-valued `{0, 1}` vector associated with a Boolean assignment `x : ι → Bool`. -/
def bitVec {ι : Type*} (x : ι → Bool) : ι → ℝ :=
  fun i ↦ bitVal (x i)

@[simp]
theorem bitVal_false : bitVal false = 0 := by rfl

@[simp]
theorem bitVal_true : bitVal true = 1 := by rfl

@[simp]
theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> simp [bitVal]

@[simp]
theorem bitVal_sq (b : Bool) : bitVal b ^ 2 = bitVal b := by
  rw [sq, bitVal_mul_self]

theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by
  cases b <;> norm_num [bitVal]

theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> norm_num [bitVal]

theorem bitVal_eq_natCast (b : Bool) : bitVal b = (b.toNat : ℝ) := by
  cases b <;> simp [bitVal]

theorem bitVal_eq_intCast (b : Bool) : bitVal b = (b.toNat : ℤ) := by
  cases b <;> simp [bitVal]

@[simp]
theorem bitVec_apply {ι : Type*} (x : ι → Bool) (i : ι) : bitVec x i = bitVal (x i) := by rfl

/-- Evaluation of a QUBO objective `xᵀ Q x` on a binary vector `x : ι → Bool` (`eq:qubo`). -/
def quboEval {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → Bool) : ℝ :=
  dotProduct (bitVec x) (Matrix.mulVec Q (bitVec x))

theorem quboEval_eq_sum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → Bool) :
    quboEval Q x = ∑ i : ι, ∑ j : ι, Q i j * bitVal (x i) * bitVal (x j) := by
  simp only [quboEval, dotProduct, Matrix.mulVec, bitVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem quboEval_add {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ) (x : ι → Bool) :
    quboEval (Q₁ + Q₂) x = quboEval Q₁ x + quboEval Q₂ x := by
  simp only [quboEval_eq_sum, Matrix.add_apply]
  simp_rw [add_mul, Finset.sum_add_distrib]

theorem quboEval_smul {ι : Type*} [Fintype ι] (c : ℝ) (Q : Matrix ι ι ℝ) (x : ι → Bool) :
    quboEval (c • Q) x = c * quboEval Q x := by
  simp only [quboEval_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Adding a linear term `∑ i, c i * xᵢ` to a QUBO is equivalent to adding `Matrix.diagonal c`
because `xᵢ² = xᵢ` for `xᵢ ∈ {0, 1}` (`main.tex:283-284`). -/
theorem quboEval_add_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : ι → Bool) :
    quboEval (Q + Matrix.diagonal c) x = quboEval Q x + ∑ i : ι, c i * bitVal (x i) := by
  rw [quboEval_add, quboEval_eq_sum (Matrix.diagonal c) x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal, mul_assoc]
  · intro j _ hji
    simp [Matrix.diagonal, Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Upper-triangular representative of a real matrix `Q : Matrix (Fin N) (Fin N) ℝ`, placing
`Q i j + Q j i` at `(i, j)` for `i < j`, `Q i i` on the diagonal, and `0` below the diagonal. -/
def upperTriangularize {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i < j then Q i j + Q j i
    else if i = j then Q i i
    else 0

/-- Predicate asserting that `Q` is upper-triangular (`Q i j = 0` whenever `j < i`). -/
def IsUpperTriangular {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, j < i → Q i j = 0

theorem isUpperTriangular_iff {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    IsUpperTriangular Q ↔ ∀ i j : Fin N, j < i → Q i j = 0 := by rfl

theorem upperTriangularize_isUpperTriangular {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    IsUpperTriangular (upperTriangularize Q) := by
  intro i j hji
  simp [upperTriangularize, not_lt.mpr (le_of_lt hji), ne_of_gt hji]

theorem upperTriangularize_apply_of_lt {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : i < j) : upperTriangularize Q i j = Q i j + Q j i := by
  simp [upperTriangularize, hij]

/-- Without loss of generality, every QUBO matrix can be assumed upper-triangular
(`main.tex:282`). -/
theorem quboEval_upperTriangularize {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Bool) :
    quboEval (upperTriangularize Q) x = quboEval Q x := by
  rw [quboEval_eq_sum, quboEval_eq_sum]
  have hsplit : ∀ (f : Fin N → Fin N → ℝ),
      ∑ i : Fin N, ∑ j : Fin N, f i j =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (f i j + f j i)) +
          ∑ i : Fin N, f i i := by
    intro f
    have h1 : ∀ i : Fin N, ∑ j : Fin N, f i j =
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) + f i i := by
      intro i
      have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin N ↦ i < j))
          (Finset.univ.filter (fun j : Fin N ↦ j < i)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact lt_asymm h1 h2
      have hdisj2 : Disjoint
          (Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin N ↦ j < i)) {i} := by
        rw [Finset.disjoint_singleton_right]
        simp
      have hunion : (Finset.univ.filter (fun j : Fin N ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin N ↦ j < i)) ∪ {i} = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f j i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
  rw [hsplit, hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hnot : ¬ j < i := lt_asymm hij
    have hne : j ≠ i := ne_of_gt hij
    simp only [upperTriangularize, Matrix.of_apply, hij, ite_true, hnot, hne, ite_false,
      zero_mul, add_zero]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [upperTriangularize, Matrix.of_apply, lt_irrefl, ite_false, ite_true]

/-- Number of nonzero strictly upper-triangular (quadratic) entries of `Q` (`eq:def_density`). -/
noncomputable def quboNumQuad {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin N × Fin N)).filter
    fun p ↦ p.1 < p.2 ∧ Q p.1 p.2 ≠ 0).card

/-- Density `ρ(Q)` of an upper-triangular QUBO matrix `Q` (`eq:def_density`, `main.tex:290`). -/
noncomputable def quboDensity {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (quboNumQuad Q : ℝ) / ((N.choose 2 : ℕ) : ℝ)

theorem quboDensity_eq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quboDensity Q = (quboNumQuad Q : ℝ) / ((N.choose 2 : ℕ) : ℝ) := by rfl

theorem card_le_quboNumQuad {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N × Fin N)) (hS : ∀ p ∈ S, p.1 < p.2 ∧ Q p.1 p.2 ≠ 0) :
    S.card ≤ quboNumQuad Q := by
  classical
  unfold quboNumQuad
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ p, hS p hp⟩

theorem card_strictUpperPairs (N : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).card = N.choose 2 := by
  classical
  have hbij :
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq]; simp
      have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only at h1 h2 hmem1 hmem2
      ext <;> rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;>
        first | rfl | exact absurd h1 (lt_asymm h2) | exact absurd h1 (lt_irrefl _)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem quboNumQuad_le_choose {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quboNumQuad Q ≤ N.choose 2 := by
  classical
  rw [quboNumQuad, ← card_strictUpperPairs N]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

theorem quboNumQuad_le_card {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N × Fin N))
    (hS : ∀ i j : Fin N, i < j → Q i j ≠ 0 → (i, j) ∈ S) :
    quboNumQuad Q ≤ S.card := by
  classical
  rw [quboNumQuad]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact hS p.1 p.2 hp.2.1 hp.2.2

theorem quboDensity_nonneg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ quboDensity Q := by
  unfold quboDensity
  positivity

theorem quboDensity_le_one {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quboDensity Q ≤ 1 := by
  unfold quboDensity
  by_cases h0 : N.choose 2 = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (N.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast quboNumQuad_le_choose Q

/-- Penalized QUBO exactness principle (`eq:qubo_costfunction`, `main.tex:303-310`):
on a finite search space with nonnegative penalty `C₂` and at least one feasible point, there
exists `P₀ > 0` such that for all `P > P₀`, every global minimizer of `C₁ + P · C₂` is feasible
(`C₂ x = 0`) and minimizes `C₁` over all feasible points. -/
theorem exists_penalty_exact {α : Type*} [Finite α] (C₁ C₂ : α → ℝ)
    (hC₂_nonneg : ∀ x, 0 ≤ C₂ x) (hfeas : ∃ x, C₂ x = 0) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ P > P₀, ∀ x : α,
      (∀ y : α, C₁ x + P * C₂ x ≤ C₁ y + P * C₂ y) →
        C₂ x = 0 ∧ ∀ y : α, C₂ y = 0 → C₁ x ≤ C₁ y := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨x₀, hx₀⟩ := hfeas
  let infeas : Finset α := Finset.univ.filter fun y ↦ 0 < C₂ y
  by_cases hin : infeas.Nonempty
  · let ratio : α → ℝ := fun y ↦ (C₁ x₀ - C₁ y) / C₂ y
    let M : ℝ := (infeas.image ratio).max' (hin.image ratio)
    refine ⟨max 1 (M + 1), by positivity, fun P hP x hx ↦ ?_⟩
    have hP_gt : M < P := by
      have : M + 1 ≤ max 1 (M + 1) := le_max_right _ _
      linarith
    have hx_feas : C₂ x = 0 := by
      by_contra hne
      have hpos : 0 < C₂ x := lt_of_le_of_ne (hC₂_nonneg x) (Ne.symm hne)
      have hx_in : x ∈ infeas := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩
      have hleM : ratio x ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem ratio hx_in)
      have hltP : (C₁ x₀ - C₁ x) / C₂ x < P := lt_of_le_of_lt hleM hP_gt
      have hmul : C₁ x₀ - C₁ x < P * C₂ x := (div_lt_iff₀ hpos).mp hltP
      have hmin := hx x₀
      rw [hx₀, mul_zero, add_zero] at hmin
      linarith
    refine ⟨hx_feas, fun y hy ↦ ?_⟩
    have hmin := hx y
    rw [hx_feas, hy, mul_zero, add_zero, add_zero] at hmin
    exact hmin
  · refine ⟨1, zero_lt_one, fun P _ x hx ↦ ?_⟩
    have hx_feas : C₂ x = 0 := by
      by_contra hne
      have hpos : 0 < C₂ x := lt_of_le_of_ne (hC₂_nonneg x) (Ne.symm hne)
      exact hin ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩⟩
    refine ⟨hx_feas, fun y hy ↦ ?_⟩
    have hmin := hx y
    rw [hx_feas, hy, mul_zero, add_zero, add_zero] at hmin
    exact hmin

end Papers.arxiv_2412_15665
