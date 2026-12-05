module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Modified Gram–Schmidt Orthogonalization for Almost-Unitary Matrices

This module formalizes the quantitative modified Gram–Schmidt orthogonalization procedure and
matrix Neumann-series estimates used to approximate an almost-unitary `(2N + 1) × (2N + 1)`
truncation by a genuine unitary matrix while preserving off-diagonal decay.

## Main declarations

* `Papers.arxiv_2404_06999.norm_matrix_pow_apply_le`: Inductive entrywise bound
  `‖(E_mat ^ m) j k‖ ≤ (1 / 2) ^ (m - 1) * σ j k` under the discrete convolution condition
  `∑ l, σ j l * σ l k ≤ (1 / 2) * σ j k`.
* `Papers.arxiv_2404_06999.isUnit_one_add_of_conv_bound`: Invertibility of `1 + E_mat` via its
  convergent Neumann series.
* `Papers.arxiv_2404_06999.norm_one_add_inv_sub_ite_le`: Quantitative inverse estimate
  `‖(1 + E_mat)⁻¹ j k - δ_{jk}‖ ≤ 2 * σ j k`.
* `Papers.arxiv_2404_06999.abs_norm_sub_one_le_of_inner_sub_one_le`: Deviation bound
  `|‖v‖ - 1| ≤ σ₀` from `‖⟪v, v⟫_ℂ - 1‖ ≤ σ₀`.
* `Papers.arxiv_2404_06999.exists_orthogonal_unit_step`: Single-step modified Gram–Schmidt
  orthogonalization in a complex inner product space with explicit linear-combination and
  normalization bounds.
* `Papers.arxiv_2404_06999.gsCounterexampleVec`,
  `Papers.arxiv_2404_06999.gsCounterexampleSigma`,
  `Papers.arxiv_2404_06999.gsCounterexample_restricted_hypotheses`,
  `Papers.arxiv_2404_06999.not_lemma_gs_restricted_index`: Explicit counterexample in
  `EuclideanSpace ℂ (Fin 3)` demonstrating that restricting the Gram-matrix and convolution
  hypotheses to `{1, ..., s}` does not suffice for the single-step orthogonalization bound.
* `Papers.arxiv_2404_06999.SymmBox`: Symmetric integer index box `{-N, ..., N}`.
* `Papers.arxiv_2404_06999.exists_unitary_outsideIn_approx`: Outside-in modified Gram–Schmidt
  construction producing a unitary matrix `U ∈ U(2N + 1)` with entrywise error controlled by the
  column-Gram bounds `ε`.

## Source correspondence

* Equations `\label{aEe}`, and `\label{lem:GS}`:
  `norm_matrix_pow_apply_le`, `isUnit_one_add_of_conv_bound`, `norm_one_add_inv_sub_ite_le`,
  `abs_norm_sub_one_le_of_inner_sub_one_le`, and `exists_orthogonal_unit_step`.
* `\label{prop:U}` and equations `\label{um}`, `\label{U-N}`:
  `SymmBox` and `exists_unitary_outsideIn_approx`.

## Formalization Notes

* Index range in `\label{lem:GS}` (equation `\label{aEe}`): In the source statement of
  `\label{lem:GS}`, the Gram-error and convolution inequalities in `\label{aEe}` are stated for
  `j, k ∈ {1, ..., s}`. The source proof of `\label{lem:GS}` invokes these bounds at index
  `s + 1` as well (`|⟨a_k, a_{s+1}⟩| ≤ σ_{k, s+1}`,
  `∑_{k=1}^s σ_{jk} σ_{k, s+1} ≤ (1 / 2) σ_{j, s+1}`, and `|‖a_{s+1}‖ - 1| ≤ σ_{s+1, s+1}`).
  When `\label{aEe}` is imposed only for `j, k ∈ {1, ..., s}`, the conclusion fails, as witnessed
  on `EuclideanSpace ℂ (Fin 3)` by `not_lemma_gs_restricted_index`. Requiring the bounds for all
  `j, k ∈ {1, ..., s + 1}` (`Fin (s + 1)` in `exists_orthogonal_unit_step`) matches both the
  source proof and every invocation in `\label{prop:U}`.
-/

public section

namespace Papers.arxiv_2404_06999

open scoped InnerProductSpace Matrix

/-! ### Part 1: Matrix Neumann Series under Entrywise Convolution Bounds -/

private lemma tendsto_univ_sum {α : Type*} [Fintype α] (f : α → ℕ → ℂ) (g : α → ℂ)
    (hf : ∀ l, Filter.Tendsto (f l) Filter.atTop (nhds (g l))) :
    Filter.Tendsto (fun n ↦ ∑ l : α, f l n) Filter.atTop (nhds (∑ l : α, g l)) := by
  classical
  suffices ∀ s : Finset α,
      Filter.Tendsto (fun n ↦ ∑ l ∈ s, f l n) Filter.atTop (nhds (∑ l ∈ s, g l)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

section NeumannSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under an entrywise bound `‖E_mat j k‖ ≤ σ j k` and discrete sub-convolution
`∑ l, σ j l * σ l k ≤ (1 / 2) * σ j k`, positive powers of `E_mat` decay geometrically entrywise:
`‖(E_mat ^ m) j k‖ ≤ (1 / 2) ^ (m - 1) * σ j k` for all `m ≥ 1`. -/
theorem norm_matrix_pow_apply_le (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k)
    {m : ℕ} (hm : 1 ≤ m) (j k : ι) :
    ‖(E_mat ^ m) j k‖ ≤ (1 / 2 : ℝ) ^ (m - 1) * σ j k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n generalizing j k with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
    exact hE j k
  | succ n ih =>
    have hσ_nonneg : ∀ x y : ι, 0 ≤ σ x y := fun x y ↦ (norm_nonneg _).trans (hE x y)
    rw [pow_succ, Matrix.mul_apply]
    calc
      ‖∑ l : ι, (E_mat ^ (n + 1)) j l * E_mat l k‖
        ≤ ∑ l : ι, ‖(E_mat ^ (n + 1)) j l * E_mat l k‖ := norm_sum_le _ _
      _ = ∑ l : ι, ‖(E_mat ^ (n + 1)) j l‖ * ‖E_mat l k‖ := by
        refine Finset.sum_congr rfl fun l _ ↦ norm_mul _ _
      _ ≤ ∑ l : ι, ((1 / 2 : ℝ) ^ n * σ j l) * σ l k := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h1 := ih j l
        simp only [Nat.add_sub_cancel] at h1
        exact mul_le_mul h1 (hE l k) (norm_nonneg _)
          (mul_nonneg (by positivity) (hσ_nonneg j l))
      _ = (1 / 2 : ℝ) ^ n * ∑ l : ι, σ j l * σ l k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * σ j k) :=
        mul_le_mul_of_nonneg_left (hσ j k) (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1 + 1 - 1) * σ j k := by
        simp only [Nat.add_sub_cancel]
        ring

private lemma neg_matrix_pow_eq (E_mat : Matrix ι ι ℂ) (n : ℕ) :
    (-E_mat) ^ n = (-1 : ℂ) ^ n • (E_mat ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul]
    ext j k
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma norm_neg_matrix_pow_succ_le (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k)
    (m : ℕ) (j k : ι) :
    ‖((-E_mat) ^ (m + 1)) j k‖ ≤ (1 / 2 : ℝ) ^ m * σ j k := by
  rw [neg_matrix_pow_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  simpa using norm_matrix_pow_apply_le E_mat σ hE hσ (Nat.succ_le_succ (Nat.zero_le m)) j k

private lemma summable_neg_matrix_pow_succ (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k) (j k : ι) :
    Summable (fun m : ℕ ↦ ((-E_mat) ^ (m + 1)) j k) :=
  Summable.of_norm_bounded (summable_geometric_two.mul_right (σ j k))
    (fun m ↦ norm_neg_matrix_pow_succ_le E_mat σ hE hσ m j k)

private lemma summable_neg_matrix_pow (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k) (j k : ι) :
    Summable (fun m : ℕ ↦ ((-E_mat) ^ m) j k) :=
  (summable_nat_add_iff 1).mp (summable_neg_matrix_pow_succ E_mat σ hE hσ j k)

private noncomputable def neumannSeriesMatrix (E_mat : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j k ↦ ∑' m : ℕ, ((-E_mat) ^ m) j k

private lemma one_add_mul_partialSum (E_mat : Matrix ι ι ℂ) (n : ℕ) :
    (1 + E_mat) * (∑ m ∈ Finset.range n, (-E_mat) ^ m) = 1 - (-E_mat) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ']
    ext j k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply]
    have hmul : ∑ l : ι, E_mat j l * ((-E_mat) ^ n) l k =
        -∑ l : ι, (-E_mat j l) * ((-E_mat) ^ n) l k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul]
    ring

private lemma one_add_mul_neumannSeriesMatrix (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k) :
    (1 + E_mat) * neumannSeriesMatrix E_mat = 1 := by
  ext j k
  have h_tendsto_sum : ∀ l : ι, Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ((-E_mat) ^ m) l k)
      Filter.atTop (nhds (neumannSeriesMatrix E_mat l k)) := fun l ↦
    ((summable_neg_matrix_pow E_mat σ hE hσ l k).hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
  have h_lhs : Filter.Tendsto
      (fun n : ℕ ↦ ((1 + E_mat) * (∑ m ∈ Finset.range (n + 1), (-E_mat) ^ m)) j k)
      Filter.atTop (nhds (((1 + E_mat) * neumannSeriesMatrix E_mat) j k)) := by
    have h_eq : (fun n : ℕ ↦ ((1 + E_mat) * (∑ m ∈ Finset.range (n + 1), (-E_mat) ^ m)) j k) =
        fun n : ℕ ↦ ∑ l : ι, (1 + E_mat) j l *
          (∑ m ∈ Finset.range (n + 1), ((-E_mat) ^ m) l k) := by
      ext n
      simp only [Matrix.mul_apply, Matrix.sum_apply]
    rw [h_eq, Matrix.mul_apply]
    exact tendsto_univ_sum _ _ fun l ↦ (h_tendsto_sum l).const_mul ((1 + E_mat) j l)
  have h_pow_zero : Filter.Tendsto (fun n : ℕ ↦ ((-E_mat) ^ (n + 1)) j k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_geom : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * σ j k)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (σ j k)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_neg_matrix_pow_succ_le E_mat σ hE hσ n j k) h_geom
  have h_rhs : Filter.Tendsto
      (fun n : ℕ ↦ ((1 + E_mat) * (∑ m ∈ Finset.range (n + 1), (-E_mat) ^ m)) j k)
      Filter.atTop (nhds ((1 : Matrix ι ι ℂ) j k)) := by
    have h_eq : (fun n : ℕ ↦ ((1 + E_mat) * (∑ m ∈ Finset.range (n + 1), (-E_mat) ^ m)) j k) =
        fun n : ℕ ↦ (1 : Matrix ι ι ℂ) j k - ((-E_mat) ^ (n + 1)) j k := by
      ext n
      rw [one_add_mul_partialSum, Matrix.sub_apply]
    rw [h_eq]
    simpa using tendsto_const_nhds.sub h_pow_zero
  exact tendsto_nhds_unique h_lhs h_rhs

/-- If `‖E_mat j k‖ ≤ σ j k` and `∑ l, σ j l * σ l k ≤ (1 / 2) * σ j k` for all `j, k`, then
`1 + E_mat` is an invertible matrix (`IsUnit (1 + E_mat)`). -/
theorem isUnit_one_add_of_conv_bound (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k) :
    IsUnit (1 + E_mat) := by
  have hAB := one_add_mul_neumannSeriesMatrix E_mat σ hE hσ
  have hdet : (1 + E_mat).det * (neumannSeriesMatrix E_mat).det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  exact ⟨⟨(1 + E_mat).det, (neumannSeriesMatrix E_mat).det, hdet, by
    rw [mul_comm]; exact hdet⟩, rfl⟩

/-- Entrywise bound on the Neumann-series inverse `(1 + E_mat)⁻¹`: under `‖E_mat j k‖ ≤ σ j k`
and `∑ l, σ j l * σ l k ≤ (1 / 2) * σ j k`, every entry satisfies
`‖(1 + E_mat)⁻¹ j k - δ_{jk}‖ ≤ 2 * σ j k`. -/
theorem norm_one_add_inv_sub_ite_le (E_mat : Matrix ι ι ℂ) (σ : ι → ι → ℝ)
    (hE : ∀ j k : ι, ‖E_mat j k‖ ≤ σ j k)
    (hσ : ∀ j k : ι, ∑ l : ι, σ j l * σ l k ≤ (1 / 2 : ℝ) * σ j k)
    (j k : ι) :
    ‖(1 + E_mat)⁻¹ j k - if j = k then 1 else 0‖ ≤ 2 * σ j k := by
  have hAB := one_add_mul_neumannSeriesMatrix E_mat σ hE hσ
  have hinv : (1 + E_mat)⁻¹ = neumannSeriesMatrix E_mat := Matrix.inv_eq_right_inv hAB
  rw [hinv]
  have h_sum_split : neumannSeriesMatrix E_mat j k =
      (if j = k then 1 else 0) + ∑' m : ℕ, ((-E_mat) ^ (m + 1)) j k := by
    simp only [neumannSeriesMatrix, Matrix.of_apply]
    rw [(summable_neg_matrix_pow E_mat σ hE hσ j k).tsum_eq_zero_add]
    simp [Matrix.one_apply]
  rw [h_sum_split, add_sub_cancel_left]
  have h_summ_c := summable_neg_matrix_pow_succ E_mat σ hE hσ j k
  have h_summ_r : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * σ j k) :=
    summable_geometric_two.mul_right (σ j k)
  calc
    ‖∑' m : ℕ, ((-E_mat) ^ (m + 1)) j k‖
      ≤ ∑' m : ℕ, ‖((-E_mat) ^ (m + 1)) j k‖ := norm_tsum_le_tsum_norm h_summ_c.norm
    _ ≤ ∑' m : ℕ, ((1 / 2 : ℝ) ^ m * σ j k) :=
      h_summ_c.norm.tsum_le_tsum (fun m ↦ norm_neg_matrix_pow_succ_le E_mat σ hE hσ m j k) h_summ_r
    _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * σ j k := tsum_mul_right
    _ = 2 * σ j k := by rw [tsum_geometric_two]

end NeumannSeries

/-! ### Part 2: Repaired Single-Step Modified Gram–Schmidt Orthogonalization -/

section SingleStep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- If `‖⟪v, v⟫_ℂ - 1‖ ≤ σ₀` in a complex inner product space, then `|‖v‖ - 1| ≤ σ₀`. -/
theorem abs_norm_sub_one_le_of_inner_sub_one_le {v : V} {σ₀ : ℝ}
    (h : ‖⟪v, v⟫_ℂ - 1‖ ≤ σ₀) :
    |‖v‖ - 1| ≤ σ₀ := by
  have h_re : RCLike.re (⟪v, v⟫_ℂ - 1) = ‖v‖ ^ 2 - 1 := by
    rw [map_sub, inner_self_eq_norm_sq, RCLike.one_re]
  have h_sq : |‖v‖ ^ 2 - 1| ≤ σ₀ := by
    rw [← h_re]
    exact (RCLike.abs_re_le_norm _).trans h
  have h_pos : |‖v‖ + 1| = ‖v‖ + 1 := abs_of_nonneg (by linarith [norm_nonneg v])
  have h_fac : |‖v‖ ^ 2 - 1| = |‖v‖ - 1| * (‖v‖ + 1) := by
    have h_alg : ‖v‖ ^ 2 - 1 = (‖v‖ - 1) * (‖v‖ + 1) := by ring
    rw [h_alg, abs_mul, h_pos]
  have h_one_le : 1 ≤ ‖v‖ + 1 := by linarith [norm_nonneg v]
  calc
    |‖v‖ - 1| = |‖v‖ - 1| * 1 := (mul_one _).symm
    _ ≤ |‖v‖ - 1| * (‖v‖ + 1) :=
      mul_le_mul_of_nonneg_left h_one_le (abs_nonneg _)
    _ = |‖v‖ ^ 2 - 1| := h_fac.symm
    _ ≤ σ₀ := h_sq

/-- Single-step modified Gram–Schmidt orthogonalization: given linearly independent vectors
`a : Fin (s + 1) → V` whose full `(s + 1) × (s + 1)` Gram error `⟪a j, a k⟫_ℂ - δ_{jk}` is bounded
entrywise by `σ j k` satisfying `∑ l : Fin s, σ j l.castSucc * σ l.castSucc k ≤ (1 / 2) * σ j k`
for all `j, k : Fin (s + 1)`, there exist a unit vector `b`, a real normalization shift `σ'` with
`0 < 1 + σ'`, and coefficients `lam : Fin s → ℂ` making `b` orthogonal to `a 0, ..., a (s - 1)`
with quantitative bounds on `‖lam j‖` and `|σ'|`. -/
theorem exists_orthogonal_unit_step (s : ℕ) (a : Fin (s + 1) → V)
    (ha : LinearIndependent ℂ a) (σ : Fin (s + 1) → Fin (s + 1) → ℝ)
    (hE : ∀ j k : Fin (s + 1), ‖⟪a j, a k⟫_ℂ - if j = k then 1 else 0‖ ≤ σ j k)
    (hσ : ∀ j k : Fin (s + 1),
      ∑ l : Fin s, σ j l.castSucc * σ l.castSucc k ≤ (1 / 2 : ℝ) * σ j k) :
    ∃ (b : V) (σ' : ℝ) (lam : Fin s → ℂ),
      0 < 1 + σ' ∧
      b = ((1 + σ' : ℝ) : ℂ)⁻¹ •
        (a (Fin.last s) - ∑ j : Fin s, lam j • a j.castSucc) ∧
      ‖b‖ = 1 ∧
      (∀ j : Fin s, ⟪a j.castSucc, b⟫_ℂ = 0) ∧
      (∀ j : Fin s, ‖lam j‖ ≤ 2 * σ j.castSucc (Fin.last s)) ∧
      |σ'| ≤ σ (Fin.last s) (Fin.last s) +
        ∑ j : Fin s, 2 * σ j.castSucc (Fin.last s) * (1 + σ j.castSucc j.castSucc) := by
  have hσ_nonneg : ∀ j k : Fin (s + 1), 0 ≤ σ j k :=
    fun j k ↦ (norm_nonneg _).trans (hE j k)
  let E_mat : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.of fun j k ↦ ⟪a j.castSucc, a k.castSucc⟫_ℂ - if j = k then 1 else 0
  let σ_sub : Fin s → Fin s → ℝ := fun j k ↦ σ j.castSucc k.castSucc
  have hE_sub : ∀ j k : Fin s, ‖E_mat j k‖ ≤ σ_sub j k := by
    intro j k
    simpa [E_mat, σ_sub, Fin.castSucc_inj] using hE j.castSucc k.castSucc
  have hσ_sub : ∀ j k : Fin s, ∑ l : Fin s, σ_sub j l * σ_sub l k ≤ (1 / 2 : ℝ) * σ_sub j k :=
    fun j k ↦ hσ j.castSucc k.castSucc
  have hUnit : IsUnit (1 + E_mat) := isUnit_one_add_of_conv_bound E_mat σ_sub hE_sub hσ_sub
  have hInv_mul : (1 + E_mat) * (1 + E_mat)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + E_mat) ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  let μ : Fin s → ℂ := fun k ↦ ⟪a k.castSucc, a (Fin.last s)⟫_ℂ
  let lam : Fin s → ℂ := (1 + E_mat)⁻¹.mulVec μ
  have h_sys : ∀ k : Fin s, ∑ j : Fin s, ⟪a k.castSucc, a j.castSucc⟫_ℂ * lam j = μ k := by
    intro k
    have h_entry : ∀ x y : Fin s, (1 + E_mat) x y = ⟪a x.castSucc, a y.castSucc⟫_ℂ := by
      intro x y
      simp only [E_mat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_sub_cancel]
    calc
      ∑ j : Fin s, ⟪a k.castSucc, a j.castSucc⟫_ℂ * lam j
        = ∑ j : Fin s, (1 + E_mat) k j * lam j := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [h_entry]
      _ = ((1 + E_mat).mulVec lam) k := rfl
      _ = (((1 + E_mat) * (1 + E_mat)⁻¹).mulVec μ) k := by
          rw [Matrix.mulVec_mulVec]
      _ = μ k := by simp [hInv_mul]
  have hμ_le : ∀ k : Fin s, ‖μ k‖ ≤ σ k.castSucc (Fin.last s) := by
    intro k
    have hne : k.castSucc ≠ Fin.last s := Fin.castSucc_ne_last k
    simpa [μ, hne] using hE k.castSucc (Fin.last s)
  have hlam_le : ∀ j : Fin s, ‖lam j‖ ≤ 2 * σ j.castSucc (Fin.last s) := by
    intro j
    let R : Fin s → Fin s → ℂ :=
      fun x y ↦ (1 + E_mat)⁻¹ x y - if x = y then 1 else 0
    have hR_le : ∀ x y : Fin s, ‖R x y‖ ≤ 2 * σ x.castSucc y.castSucc :=
      fun x y ↦ norm_one_add_inv_sub_ite_le E_mat σ_sub hE_sub hσ_sub x y
    have hlam_split : lam j = μ j + ∑ k : Fin s, R j k * μ k := by
      change ∑ k : Fin s, (1 + E_mat)⁻¹ j k * μ k = μ j + ∑ k : Fin s, R j k * μ k
      have h_id : ∀ k : Fin s, (1 + E_mat)⁻¹ j k * μ k =
          (if j = k then μ k else 0) + R j k * μ k := by
        intro k
        simp only [R]
        split_ifs <;> ring
      simp_rw [h_id]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hlam_split]
    calc
      ‖μ j + ∑ k : Fin s, R j k * μ k‖
        ≤ ‖μ j‖ + ‖∑ k : Fin s, R j k * μ k‖ := norm_add_le _ _
      _ ≤ ‖μ j‖ + ∑ k : Fin s, ‖R j k * μ k‖ :=
          add_le_add_right (norm_sum_le _ _) _
      _ = ‖μ j‖ + ∑ k : Fin s, ‖R j k‖ * ‖μ k‖ := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
      _ ≤ σ j.castSucc (Fin.last s) +
            ∑ k : Fin s, (2 * σ j.castSucc k.castSucc) * σ k.castSucc (Fin.last s) := by
          refine add_le_add (hμ_le j) (Finset.sum_le_sum fun k _ ↦ ?_)
          exact mul_le_mul (hR_le j k) (hμ_le k) (norm_nonneg _)
            (mul_nonneg (by positivity) (hσ_nonneg _ _))
      _ = σ j.castSucc (Fin.last s) +
            2 * ∑ k : Fin s, σ j.castSucc k.castSucc * σ k.castSucc (Fin.last s) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ σ j.castSucc (Fin.last s) + 2 * ((1 / 2 : ℝ) * σ j.castSucc (Fin.last s)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hσ j.castSucc (Fin.last s)) (by positivity))
            _
      _ = 2 * σ j.castSucc (Fin.last s) := by ring
  let b' : V := a (Fin.last s) - ∑ j : Fin s, lam j • a j.castSucc
  have hb'_ne : b' ≠ 0 := by
    intro hb'0
    let c : Fin (s + 1) → ℂ :=
      Fin.snoc (fun j : Fin s ↦ -lam j) 1
    have hc_sum : ∑ i : Fin (s + 1), c i • a i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, Finset.sum_neg_distrib, one_smul]
      rw [add_comm, ← sub_eq_add_neg]
      exact hb'0
    have hc_zero := Fintype.linearIndependent_iff.mp ha c hc_sum (Fin.last s)
    simp [c] at hc_zero
  have hb'_pos : 0 < ‖b'‖ := norm_pos_iff.mpr hb'_ne
  let σ' : ℝ := ‖b'‖ - 1
  have h1σ'_eq : 1 + σ' = ‖b'‖ := by ring
  have h1σ'_pos : 0 < 1 + σ' := by rw [h1σ'_eq]; exact hb'_pos
  let b : V := ((1 + σ' : ℝ) : ℂ)⁻¹ • b'
  refine ⟨b, σ', lam, h1σ'_pos, rfl, ?_, ?_, hlam_le, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1σ'_pos,
      h1σ'_eq, inv_mul_cancel₀ hb'_pos.ne']
  · intro k
    have hb'_orth : ⟪a k.castSucc, b'⟫_ℂ = 0 := by
      simp only [b', inner_sub_right, inner_sum, inner_smul_right]
      have hcomm : ∑ j : Fin s, lam j * ⟪a k.castSucc, a j.castSucc⟫_ℂ =
          ∑ j : Fin s, ⟪a k.castSucc, a j.castSucc⟫_ℂ * lam j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, h_sys k]
      exact sub_self _
    rw [inner_smul_right, hb'_orth, mul_zero]
  · have ha_norm : ∀ i : Fin (s + 1), |‖a i‖ - 1| ≤ σ i i := by
      intro i
      apply abs_norm_sub_one_le_of_inner_sub_one_le
      simpa using hE i i
    have ha_le : ∀ j : Fin s, ‖a j.castSucc‖ ≤ 1 + σ j.castSucc j.castSucc := by
      intro j
      have h := (le_abs_self _).trans (ha_norm j.castSucc)
      linarith
    have h_diff : |‖b'‖ - ‖a (Fin.last s)‖| ≤
        ∑ j : Fin s, 2 * σ j.castSucc (Fin.last s) * (1 + σ j.castSucc j.castSucc) := by
      calc
        |‖b'‖ - ‖a (Fin.last s)‖|
          ≤ ‖b' - a (Fin.last s)‖ := abs_norm_sub_norm_le _ _
        _ = ‖∑ j : Fin s, lam j • a j.castSucc‖ := by
            simp only [b', sub_sub_cancel_left, norm_neg]
        _ ≤ ∑ j : Fin s, ‖lam j • a j.castSucc‖ := norm_sum_le _ _
        _ = ∑ j : Fin s, ‖lam j‖ * ‖a j.castSucc‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
        _ ≤ ∑ j : Fin s, 2 * σ j.castSucc (Fin.last s) * (1 + σ j.castSucc j.castSucc) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul (hlam_le j) (ha_le j) (norm_nonneg _)
              (mul_nonneg (by positivity) (hσ_nonneg _ _))
    have h_split : σ' = (‖b'‖ - ‖a (Fin.last s)‖) + (‖a (Fin.last s)‖ - 1) := by
      simp only [σ']
      ring
    calc
      |σ'| ≤ |‖b'‖ - ‖a (Fin.last s)‖| + |‖a (Fin.last s)‖ - 1| := by
        rw [h_split]
        exact abs_add_le _ _
      _ ≤ (∑ j : Fin s, 2 * σ j.castSucc (Fin.last s) * (1 + σ j.castSucc j.castSucc)) +
            σ (Fin.last s) (Fin.last s) :=
        add_le_add h_diff (ha_norm (Fin.last s))
      _ = σ (Fin.last s) (Fin.last s) +
            ∑ j : Fin s, 2 * σ j.castSucc (Fin.last s) * (1 + σ j.castSucc j.castSucc) :=
        add_comm _ _

end SingleStep

/-! ### Part 3: Counterexample to the Index-Restricted Gram–Schmidt Statement -/

section Counterexample

/-- Explicit linearly independent triple in `EuclideanSpace ℂ (Fin 3)` whose first two vectors are
orthonormal while the third has nonzero inner product with the first. -/
noncomputable def gsCounterexampleVec : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => (2 : ℂ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1

/-- Zero error matrix `σ = 0` paired with `gsCounterexampleVec`. -/
def gsCounterexampleSigma : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0

@[simp, grind =]
theorem gsCounterexampleVec_zero :
    gsCounterexampleVec 0 = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem gsCounterexampleVec_one :
    gsCounterexampleVec 1 = EuclideanSpace.single 1 1 := by rfl

@[simp, grind =]
theorem gsCounterexampleVec_two :
    gsCounterexampleVec 2 =
      (2 : ℂ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1 := by rfl

@[simp, grind =]
theorem gsCounterexampleSigma_apply (j k : Fin 3) :
    gsCounterexampleSigma j k = 0 := by rfl

private lemma inner_single_one (i j : Fin 3) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j

private lemma gsCounterexampleVec_linearIndependent :
    LinearIndependent ℂ gsCounterexampleVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinner : ∀ m : Fin 3,
      ⟪EuclideanSpace.single m (1 : ℂ), ∑ i : Fin 3, c i • gsCounterexampleVec i⟫_ℂ = 0 := by
    intro m
    rw [hc, inner_zero_right]
  have h1 : c 1 = 0 := by
    have h := hinner 1
    rw [Fin.sum_univ_three] at h
    simp only [gsCounterexampleVec_zero, gsCounterexampleVec_one, gsCounterexampleVec_two,
      inner_add_right, inner_smul_right, inner_single_one] at h
    simpa using h
  have h2 : c 2 = 0 := by
    have h := hinner 2
    rw [Fin.sum_univ_three] at h
    simp only [gsCounterexampleVec_zero, gsCounterexampleVec_one, gsCounterexampleVec_two,
      inner_add_right, inner_smul_right, inner_single_one] at h
    simpa using h
  have h0 : c 0 = 0 := by
    have h := hinner 0
    rw [Fin.sum_univ_three] at h
    simp only [gsCounterexampleVec_zero, gsCounterexampleVec_one, gsCounterexampleVec_two,
      inner_add_right, inner_smul_right, inner_single_one, h2] at h
    simpa using h
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Explicit verification on `gsCounterexampleVec` and `gsCounterexampleSigma` (`s = 2` in
`EuclideanSpace ℂ (Fin 3)`): the vectors are linearly independent and satisfy the Gram-error and
convolution bounds for all `j, k : Fin 2`, yet no `(b, σ', lam)` satisfies the orthogonalization
conclusion. -/
theorem gsCounterexample_restricted_hypotheses :
    LinearIndependent ℂ gsCounterexampleVec ∧
    (∀ j k : Fin 2,
      ‖⟪gsCounterexampleVec j.castSucc, gsCounterexampleVec k.castSucc⟫_ℂ -
        if j = k then 1 else 0‖ ≤ gsCounterexampleSigma j.castSucc k.castSucc) ∧
    (∀ j k : Fin 2,
      ∑ l : Fin 2, gsCounterexampleSigma j.castSucc l.castSucc *
        gsCounterexampleSigma l.castSucc k.castSucc ≤
        (1 / 2 : ℝ) * gsCounterexampleSigma j.castSucc k.castSucc) ∧
    ¬ ∃ (b : EuclideanSpace ℂ (Fin 3)) (σ' : ℝ) (lam : Fin 2 → ℂ),
        b = ((1 + σ' : ℝ) : ℂ)⁻¹ •
          (gsCounterexampleVec (Fin.last 2) -
            ∑ j : Fin 2, lam j • gsCounterexampleVec j.castSucc) ∧
        ‖b‖ = 1 ∧
        (∀ j : Fin 2, ⟪gsCounterexampleVec j.castSucc, b⟫_ℂ = 0) ∧
        (∀ j : Fin 2,
          ‖lam j‖ ≤ 2 * gsCounterexampleSigma j.castSucc (Fin.last 2)) ∧
        |σ'| ≤ gsCounterexampleSigma (Fin.last 2) (Fin.last 2) +
          ∑ j : Fin 2, 2 * gsCounterexampleSigma j.castSucc (Fin.last 2) *
            (1 + gsCounterexampleSigma j.castSucc j.castSucc) := by
  refine ⟨gsCounterexampleVec_linearIndependent, ?_, ?_, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [gsCounterexampleVec, inner_single_one]
  · intro j k
    simp
  · rintro ⟨b, σ', lam, hb_eq, hb_norm, hb_orth, hlam, _⟩
    have hlam0 : lam 0 = 0 := by
      have h0 := hlam 0
      simp only [gsCounterexampleSigma_apply, mul_zero, norm_le_zero_iff] at h0
      exact h0
    have horth0 := hb_orth 0
    have h_inner_b' :
        ⟪gsCounterexampleVec (0 : Fin 2).castSucc,
          gsCounterexampleVec (Fin.last 2) -
            ∑ j : Fin 2, lam j • gsCounterexampleVec j.castSucc⟫_ℂ = 2 := by
      rw [Fin.sum_univ_two]
      change ⟪gsCounterexampleVec 0,
        gsCounterexampleVec 2 - (lam 0 • gsCounterexampleVec 0 + lam 1 • gsCounterexampleVec 1)⟫_ℂ =
        2
      simp only [hlam0, zero_smul, zero_add, gsCounterexampleVec_zero, gsCounterexampleVec_one,
        gsCounterexampleVec_two, inner_sub_right, inner_add_right, inner_smul_right,
        inner_single_one]
      norm_num
    rw [hb_eq, inner_smul_right, h_inner_b'] at horth0
    have hinv0 : ((1 + σ' : ℝ) : ℂ)⁻¹ = 0 := by
      rcases mul_eq_zero.mp horth0 with h | h
      · exact h
      · norm_num at h
    rw [hb_eq, hinv0, zero_smul, norm_zero] at hb_norm
    norm_num at hb_norm

/-- Refutation of the single-step modified Gram–Schmidt bound on `EuclideanSpace ℂ (Fin 3)` when
the Gram-matrix and convolution bounds are assumed only for `j, k ∈ Fin 2` rather than all
`j, k ∈ Fin 3`. -/
theorem not_lemma_gs_restricted_index :
    ¬ ∀ (a : Fin 3 → EuclideanSpace ℂ (Fin 3)) (σ : Fin 3 → Fin 3 → ℝ),
      LinearIndependent ℂ a →
      (∀ j k : Fin 2,
        ‖⟪a j.castSucc, a k.castSucc⟫_ℂ - if j = k then 1 else 0‖ ≤
          σ j.castSucc k.castSucc) →
      (∀ j k : Fin 2,
        ∑ l : Fin 2, σ j.castSucc l.castSucc * σ l.castSucc k.castSucc ≤
          (1 / 2 : ℝ) * σ j.castSucc k.castSucc) →
      ∃ (b : EuclideanSpace ℂ (Fin 3)) (σ' : ℝ) (lam : Fin 2 → ℂ),
        b = ((1 + σ' : ℝ) : ℂ)⁻¹ •
          (a (Fin.last 2) - ∑ j : Fin 2, lam j • a j.castSucc) ∧
        ‖b‖ = 1 ∧
        (∀ j : Fin 2, ⟪a j.castSucc, b⟫_ℂ = 0) ∧
        (∀ j : Fin 2, ‖lam j‖ ≤ 2 * σ j.castSucc (Fin.last 2)) ∧
        |σ'| ≤ σ (Fin.last 2) (Fin.last 2) +
          ∑ j : Fin 2, 2 * σ j.castSucc (Fin.last 2) * (1 + σ j.castSucc j.castSucc) := by
  intro hAll
  obtain ⟨hli, hE, hσ, hNo⟩ := gsCounterexample_restricted_hypotheses
  exact hNo (hAll gsCounterexampleVec gsCounterexampleSigma hli hE hσ)

end Counterexample

/-! ### Part 4: Outside-In Modified Gram–Schmidt Unitary Approximation -/

section OutsideIn

/-- Symmetric integer box `{-N, ..., N}` of cardinality `2 * N + 1`. -/
abbrev SymmBox (N : ℕ) : Type := {k : ℤ // |k| ≤ (N : ℤ)}

/-- Finite-type instance on `SymmBox N` via `Finset.Icc (-N) N`. -/
scoped instance instFintypeSymmBox (N : ℕ) : Fintype (SymmBox N) :=
  @Fintype.ofFinset ℤ {k : ℤ | |k| ≤ (N : ℤ)} (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k ↦ by
    rw [Finset.mem_Icc, Set.mem_ofPred_eq, abs_le]

private def outsideInRank {N : ℕ} (k : SymmBox N) : ℕ :=
  2 * (N - (k : ℤ).natAbs) + if (k : ℤ) < 0 then 1 else 0

private lemma outsideInRank_lt {N : ℕ} (k : SymmBox N) :
    outsideInRank k < 2 * N + 1 := by
  have hk : ((k : ℤ).natAbs : ℤ) ≤ (N : ℤ) := (Int.abs_eq_natAbs (k : ℤ)) ▸ k.2
  unfold outsideInRank
  split_ifs with hneg <;> omega

private def outsideInOfFin {N : ℕ} (i : Fin (2 * N + 1)) : SymmBox N :=
  ⟨if i.1 % 2 = 0 then ((N - i.1 / 2 : ℕ) : ℤ) else -((N - i.1 / 2 : ℕ) : ℤ), by
    have hi := i.2
    rw [abs_le]
    split_ifs <;> omega⟩

private def outsideInEquiv (N : ℕ) : SymmBox N ≃ Fin (2 * N + 1) where
  toFun k := ⟨outsideInRank k, outsideInRank_lt k⟩
  invFun := outsideInOfFin
  left_inv k := by
    ext
    have hk : ((k : ℤ).natAbs : ℤ) ≤ (N : ℤ) := (Int.abs_eq_natAbs (k : ℤ)) ▸ k.2
    simp only [outsideInOfFin, outsideInRank]
    split_ifs <;> omega
  right_inv i := by
    ext
    have hi := i.2
    simp only [outsideInOfFin, outsideInRank]
    split_ifs <;> omega

private lemma outsideInRank_lt_iff {N : ℕ} (m l : SymmBox N) :
    outsideInRank m < outsideInRank l ↔
      -|(m : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(m : ℤ)| ∧ l ≠ m := by
  have hm : ((m : ℤ).natAbs : ℤ) ≤ (N : ℤ) := (Int.abs_eq_natAbs (m : ℤ)) ▸ m.2
  have hl : ((l : ℤ).natAbs : ℤ) ≤ (N : ℤ) := (Int.abs_eq_natAbs (l : ℤ)) ▸ l.2
  rw [Int.abs_eq_natAbs (m : ℤ), ne_eq, Subtype.ext_iff]
  unfold outsideInRank
  split_ifs <;> omega

private noncomputable def matrixCol {N : ℕ} (W : Matrix (SymmBox N) (SymmBox N) ℂ)
    (k : SymmBox N) : EuclideanSpace ℂ (SymmBox N) :=
  WithLp.toLp 2 fun j ↦ W j k

private lemma proj_matrixCol {N : ℕ} (W : Matrix (SymmBox N) (SymmBox N) ℂ)
    (j k : SymmBox N) :
    (EuclideanSpace.projₗ j) (matrixCol W k) = W j k := rfl

private lemma inner_matrixCol {N : ℕ} (W : Matrix (SymmBox N) (SymmBox N) ℂ)
    (j k : SymmBox N) :
    ⟪matrixCol W j, matrixCol W k⟫_ℂ = (Wᴴ * W) j k := by
  simp only [matrixCol, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma linearIndependent_matrixCol {N : ℕ} (W : Matrix (SymmBox N) (SymmBox N) ℂ)
    (ε : SymmBox N → SymmBox N → ℝ)
    (hGram : ∀ j k : SymmBox N, ‖(Wᴴ * W) j k - if j = k then 1 else 0‖ ≤ ε j k)
    (hConv : ∀ j k : SymmBox N, ∑ l : SymmBox N, ε j l * ε l k ≤ (1 / 2 : ℝ) * ε j k) :
    LinearIndependent ℂ (matrixCol W) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hWc : W.mulVec c = 0 := by
    ext j
    have hj : (EuclideanSpace.projₗ j) (∑ k : SymmBox N, c k • matrixCol W k) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hj
    simp only [map_smul, proj_matrixCol, smul_eq_mul] at hj
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← hj]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let E_mat : Matrix (SymmBox N) (SymmBox N) ℂ :=
    Matrix.of fun j k ↦ (Wᴴ * W) j k - if j = k then 1 else 0
  have hUnit : IsUnit (1 + E_mat) := isUnit_one_add_of_conv_bound E_mat ε hGram hConv
  have hEq : 1 + E_mat = Wᴴ * W := by
    ext j k
    simp only [E_mat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_sub_cancel]
  rw [hEq] at hUnit
  have hInv : (Wᴴ * W)⁻¹ * (Wᴴ * W) = 1 :=
    Matrix.nonsing_inv_mul (Wᴴ * W) ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hc0 : c = 0 := by
    calc
      c = ((1 : Matrix (SymmBox N) (SymmBox N) ℂ)).mulVec c := (Matrix.one_mulVec c).symm
      _ = ((Wᴴ * W)⁻¹ * (Wᴴ * W)).mulVec c := by rw [hInv]
      _ = (Wᴴ * W)⁻¹.mulVec (Wᴴ.mulVec (W.mulVec c)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by simp [hWc]
  intro k
  exact congr_fun hc0 k

/-- Tail index map for column `m` in the outside-in ordering: maps `p.castSucc` (`p : Fin s`) to
the `(p + 1)`-st element after `m`, and maps `Fin.last s` to `m` itself. -/
private def tailIndex {N : ℕ} (m : SymmBox N) :
    Fin (2 * N - outsideInRank m + 1) → SymmBox N :=
  Fin.snoc
    (fun p : Fin (2 * N - outsideInRank m) ↦
      (outsideInEquiv N).symm ⟨outsideInRank m + 1 + p.1, by
        have hm := outsideInRank_lt m
        have hp := p.2
        omega⟩)
    m

private lemma tailIndex_last {N : ℕ} (m : SymmBox N) :
    tailIndex m (Fin.last (2 * N - outsideInRank m)) = m := by
  simp [tailIndex]

private lemma outsideInRank_tailIndex_castSucc {N : ℕ} (m : SymmBox N)
    (p : Fin (2 * N - outsideInRank m)) :
    outsideInRank (tailIndex m p.castSucc) = outsideInRank m + 1 + p.1 := by
  have h := (outsideInEquiv N).apply_symm_apply ⟨outsideInRank m + 1 + p.1, by
    have hm := outsideInRank_lt m
    have hp := p.2
    omega⟩
  simpa [tailIndex, outsideInEquiv] using congr_arg Fin.val h

private lemma tailIndex_injective {N : ℕ} (m : SymmBox N) :
    Function.Injective (tailIndex m) := by
  intro x y hxy
  have hx_cases := Fin.eq_castSucc_or_eq_last x
  have hy_cases := Fin.eq_castSucc_or_eq_last y
  rcases hx_cases with ⟨px, rfl⟩ | rfl <;> rcases hy_cases with ⟨py, rfl⟩ | rfl
  · have hrank := congr_arg outsideInRank hxy
    rw [outsideInRank_tailIndex_castSucc, outsideInRank_tailIndex_castSucc] at hrank
    congr 1
    ext
    omega
  · have hrank := congr_arg outsideInRank hxy
    rw [outsideInRank_tailIndex_castSucc, tailIndex_last] at hrank
    omega
  · have hrank := congr_arg outsideInRank hxy
    rw [outsideInRank_tailIndex_castSucc, tailIndex_last] at hrank
    omega
  · rfl

private def tailSubtypeEquiv {N : ℕ} (m : SymmBox N) :
    Fin (2 * N - outsideInRank m) ≃
      {l : SymmBox N // -|(m : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(m : ℤ)| ∧ l ≠ m} where
  toFun p := ⟨tailIndex m p.castSucc, by
    rw [← outsideInRank_lt_iff, outsideInRank_tailIndex_castSucc]
    omega⟩
  invFun l := ⟨outsideInRank l.1 - (outsideInRank m + 1), by
    have hl_lt := outsideInRank_lt l.1
    have hml := (outsideInRank_lt_iff m l.1).mpr l.2
    omega⟩
  left_inv p := by
    ext
    simp only [outsideInRank_tailIndex_castSucc]
    omega
  right_inv l := by
    ext1
    have hml := (outsideInRank_lt_iff m l.1).mpr l.2
    have hl_lt := outsideInRank_lt l.1
    have h_rank_eq : outsideInRank m + 1 + (outsideInRank l.1 - (outsideInRank m + 1)) =
        outsideInRank l.1 := by omega
    apply (outsideInEquiv N).injective
    ext
    change outsideInRank (tailIndex m _) = outsideInRank l.1
    rw [outsideInRank_tailIndex_castSucc]
    exact h_rank_eq

private lemma sum_tailIndex_eq_sum_ite {N : ℕ} {M : Type*} [AddCommMonoid M]
    (m : SymmBox N) (f : SymmBox N → M) :
    ∑ p : Fin (2 * N - outsideInRank m), f (tailIndex m p.castSucc) =
      ∑ l : SymmBox N,
        if -|(m : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(m : ℤ)| ∧ l ≠ m then f l else 0 := by
  let P : SymmBox N → Prop :=
    fun l ↦ -|(m : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(m : ℤ)| ∧ l ≠ m
  have h1 : ∑ p : Fin (2 * N - outsideInRank m), f (tailIndex m p.castSucc) =
      ∑ l : {l : SymmBox N // P l}, f l.1 :=
    Equiv.sum_comp (tailSubtypeEquiv m) (fun l ↦ f l.1)
  have h2 : ∑ l ∈ Finset.univ.filter P, f l = ∑ l : {l : SymmBox N // P l}, f l.1 :=
    Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) f
  rw [h1, ← h2, Finset.sum_filter]

private lemma outsideIn_diag_coeff_le {N : ℕ} (ε : SymmBox N → SymmBox N → ℝ)
    (hε_nonneg : ∀ j k : SymmBox N, 0 ≤ ε j k)
    (hDiag : ∀ k : SymmBox N, ε k k ≤ 1 / 6)
    (k : SymmBox N) {s_val : ℝ}
    (hs : s_val ≤ ε k k + ∑ l : SymmBox N,
      if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
        2 * ε l k * (1 + ε l l)
      else 0) :
    (3 / 2 : ℝ) * s_val ≤
      4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0 := by
  let P : SymmBox N → Prop :=
    fun l ↦ -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k
  calc
    (3 / 2 : ℝ) * s_val
      ≤ (3 / 2 : ℝ) * (ε k k + ∑ l : SymmBox N,
          if P l then 2 * ε l k * (1 + ε l l) else 0) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (3 / 2 : ℝ) * ε k k +
          ∑ l : SymmBox N, if P l then 3 * ε l k * (1 + ε l l) else 0 := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
    _ ≤ (3 / 2 : ℝ) * ε k k +
          ∑ l : SymmBox N, if P l then (7 / 2 : ℝ) * ε l k else 0 := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
        split_ifs with hP
        · have hdl := hDiag l
          have hεl := hε_nonneg l k
          nlinarith
        · rfl
    _ = ∑ l : SymmBox N,
          ((if l = k then (3 / 2 : ℝ) * ε k k else 0) +
            (if P l then (7 / 2 : ℝ) * ε l k else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
    _ ≤ ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then 4 * ε l k else 0 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hεl := hε_nonneg l k
        by_cases hlk : l = k
        · subst hlk
          have hnotP : ¬ P l := fun hP ↦ hP.2.2 rfl
          simp only [↓reduceIte, hnotP, le_refl]
          linarith
        · by_cases hP : P l
          · have habs : |(l : ℤ)| ≤ |(k : ℤ)| := abs_le.mpr ⟨hP.1, hP.2.1.le⟩
            simp only [hlk, ↓reduceIte, hP, habs]
            linarith
          · simp only [hlk, ↓reduceIte, hP, add_zero]
            split_ifs <;> positivity
    _ = 4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring

private lemma outsideIn_step_exists {N : ℕ}
    (W : Matrix (SymmBox N) (SymmBox N) ℂ) (ε : SymmBox N → SymmBox N → ℝ)
    (hGram : ∀ j k : SymmBox N, ‖(Wᴴ * W) j k - if j = k then 1 else 0‖ ≤ ε j k)
    (hConv : ∀ j k : SymmBox N, ∑ l : SymmBox N, ε j l * ε l k ≤ (1 / 2 : ℝ) * ε j k)
    (m : SymmBox N) :
    ∃ (u : EuclideanSpace ℂ (SymmBox N)) (σ' : ℝ)
      (lam : Fin (2 * N - outsideInRank m) → ℂ),
      0 < 1 + σ' ∧
      u = ((1 + σ' : ℝ) : ℂ)⁻¹ •
        (matrixCol W m -
          ∑ p : Fin (2 * N - outsideInRank m),
            lam p • matrixCol W (tailIndex m p.castSucc)) ∧
      ‖u‖ = 1 ∧
      (∀ p : Fin (2 * N - outsideInRank m),
        ⟪matrixCol W (tailIndex m p.castSucc), u⟫_ℂ = 0) ∧
      (∀ p : Fin (2 * N - outsideInRank m),
        ‖lam p‖ ≤ 2 * ε (tailIndex m p.castSucc) m) ∧
      |σ'| ≤ ε m m +
        ∑ p : Fin (2 * N - outsideInRank m),
          2 * ε (tailIndex m p.castSucc) m *
            (1 + ε (tailIndex m p.castSucc) (tailIndex m p.castSucc)) := by
  have hε_nonneg : ∀ j k : SymmBox N, 0 ≤ ε j k :=
    fun j k ↦ (norm_nonneg _).trans (hGram j k)
  have h_li_all : LinearIndependent ℂ (matrixCol W) :=
    linearIndependent_matrixCol W ε hGram hConv
  let s := 2 * N - outsideInRank m
  let a : Fin (s + 1) → EuclideanSpace ℂ (SymmBox N) := matrixCol W ∘ tailIndex m
  let σ_m : Fin (s + 1) → Fin (s + 1) → ℝ :=
    fun x y ↦ ε (tailIndex m x) (tailIndex m y)
  have ha : LinearIndependent ℂ a := h_li_all.comp (tailIndex m) (tailIndex_injective m)
  have hE_m : ∀ x y : Fin (s + 1), ‖⟪a x, a y⟫_ℂ - if x = y then 1 else 0‖ ≤ σ_m x y := by
    intro x y
    have hinj : (x = y) ↔ (tailIndex m x = tailIndex m y) :=
      (tailIndex_injective m).eq_iff.symm
    simp only [a, Function.comp_apply, inner_matrixCol, hinj, σ_m]
    exact hGram (tailIndex m x) (tailIndex m y)
  have hσ_m : ∀ x y : Fin (s + 1),
      ∑ p : Fin s, σ_m x p.castSucc * σ_m p.castSucc y ≤ (1 / 2 : ℝ) * σ_m x y := by
    intro x y
    have hinj_cast : Function.Injective (fun p : Fin s ↦ tailIndex m p.castSucc) :=
      fun p₁ p₂ hp ↦ Fin.castSucc_inj.mp (tailIndex_injective m hp)
    calc
      ∑ p : Fin s, σ_m x p.castSucc * σ_m p.castSucc y
        = ∑ l ∈ Finset.univ.map ⟨fun p : Fin s ↦ tailIndex m p.castSucc, hinj_cast⟩,
            ε (tailIndex m x) l * ε l (tailIndex m y) := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ∑ l : SymmBox N, ε (tailIndex m x) l * ε l (tailIndex m y) :=
          Finset.sum_le_univ_sum_of_nonneg fun l ↦
            mul_nonneg (hε_nonneg _ _) (hε_nonneg _ _)
      _ ≤ (1 / 2 : ℝ) * σ_m x y := hConv (tailIndex m x) (tailIndex m y)
  obtain ⟨u, σ', lam, hpos, hu, hnorm, horth, hlam, hσ'⟩ :=
    exists_orthogonal_unit_step s a ha σ_m hE_m hσ_m
  simp only [s, a, σ_m, Function.comp_apply, tailIndex_last] at hu horth hlam hσ'
  exact ⟨u, σ', lam, hpos, hu, hnorm, horth, hlam, hσ'⟩

/-- Outside-in modified Gram–Schmidt unitary approximation: if the `(2N + 1) × (2N + 1)` matrix `W`
has column-Gram error `‖(Wᴴ * W) j k - δ_{jk}‖ ≤ ε j k` where `ε` satisfies the discrete
sub-convolution bound `∑ l, ε j l * ε l k ≤ (1 / 2) * ε j k`, the diagonal bound `ε k k ≤ 1 / 6`,
and the tail-sum bound `≤ 1 / 3`, then there exists a unitary matrix
`U ∈ Matrix.unitaryGroup (SymmBox N) ℂ` approximating `W` entrywise with explicit column-error
weights. -/
theorem exists_unitary_outsideIn_approx (N : ℕ)
    (W : Matrix (SymmBox N) (SymmBox N) ℂ) (ε : SymmBox N → SymmBox N → ℝ)
    (hGram : ∀ j k : SymmBox N, ‖(Wᴴ * W) j k - if j = k then 1 else 0‖ ≤ ε j k)
    (hConv : ∀ j k : SymmBox N, ∑ l : SymmBox N, ε j l * ε l k ≤ (1 / 2 : ℝ) * ε j k)
    (hDiag : ∀ k : SymmBox N, ε k k ≤ 1 / 6)
    (hSum : ∀ k : SymmBox N,
      ε k k + ∑ j : SymmBox N,
        (if -|(k : ℤ)| ≤ (j : ℤ) ∧ (j : ℤ) < |(k : ℤ)| ∧ j ≠ k then
          2 * ε j k * (1 + ε j j)
        else 0) ≤ 1 / 3) :
    ∃ U : Matrix.unitaryGroup (SymmBox N) ℂ,
      ∀ j k : SymmBox N,
        ‖(U : Matrix (SymmBox N) (SymmBox N) ℂ) j k - W j k‖ ≤
          (4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0) * ‖W j k‖ +
          ∑ l : SymmBox N,
            if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
              4 * ε l k * ‖W j l‖
            else 0 := by
  have hε_nonneg : ∀ j k : SymmBox N, 0 ≤ ε j k :=
    fun j k ↦ (norm_nonneg _).trans (hGram j k)
  choose u σ' lam h1σ'_pos hu_eq hu_norm hu_orth hlam_le hσ'_le using
    outsideIn_step_exists W ε hGram hConv
  have hu_orth_tail : ∀ m l : SymmBox N, outsideInRank m < outsideInRank l →
      ⟪matrixCol W l, u m⟫_ℂ = 0 := by
    intro m l hml
    have hl_prop : -|(m : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(m : ℤ)| ∧ l ≠ m :=
      (outsideInRank_lt_iff m l).mp hml
    let p : Fin (2 * N - outsideInRank m) := (tailSubtypeEquiv m).symm ⟨l, hl_prop⟩
    have hp_eq : tailIndex m p.castSucc = l :=
      congr_arg Subtype.val ((tailSubtypeEquiv m).apply_symm_apply ⟨l, hl_prop⟩)
    rw [← hp_eq]
    exact hu_orth m p
  have hu_pair_orth : ∀ m₁ m₂ : SymmBox N, outsideInRank m₁ < outsideInRank m₂ →
      ⟪u m₁, u m₂⟫_ℂ = 0 := by
    intro m₁ m₂ hlt
    have hw_orth : ∀ l : SymmBox N, outsideInRank m₁ < outsideInRank l →
        ⟪u m₁, matrixCol W l⟫_ℂ = 0 := by
      intro l hl
      rw [← inner_conj_symm, hu_orth_tail m₁ l hl, map_zero]
    rw [hu_eq m₂, inner_smul_right, inner_sub_right, inner_sum]
    have h_head : ⟪u m₁, matrixCol W m₂⟫_ℂ = 0 := hw_orth m₂ hlt
    have h_tail : ∑ p : Fin (2 * N - outsideInRank m₂),
        ⟪u m₁, lam m₂ p • matrixCol W (tailIndex m₂ p.castSucc)⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [inner_smul_right, hw_orth (tailIndex m₂ p.castSucc)]
      · exact mul_zero _
      · rw [outsideInRank_tailIndex_castSucc]
        omega
    rw [h_head, h_tail, sub_zero, mul_zero]
  let U_mat : Matrix (SymmBox N) (SymmBox N) ℂ :=
    Matrix.of fun j k ↦ (EuclideanSpace.projₗ j) (u k)
  have hU_gram : U_matᴴ * U_mat = 1 := by
    ext m₁ m₂
    have h_inner_eq : (U_matᴴ * U_mat) m₁ m₂ = ⟪u m₁, u m₂⟫_ℂ := by
      simp only [U_mat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [h_inner_eq, Matrix.one_apply]
    split_ifs with h_eq
    · subst h_eq
      rw [inner_self_eq_norm_sq_to_K, hu_norm m₁]
      simp
    · have h_rank_ne : outsideInRank m₁ ≠ outsideInRank m₂ := by
        intro hr
        apply h_eq
        exact (outsideInEquiv N).injective (Fin.ext hr)
      rcases lt_or_gt_of_ne h_rank_ne with hlt | hgt
      · exact hu_pair_orth m₁ m₂ hlt
      · rw [← inner_conj_symm, hu_pair_orth m₂ m₁ hgt, map_zero]
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (SymmBox N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact hU_gram
  refine ⟨⟨U_mat, hU_mem⟩, ?_⟩
  intro j k
  have hσ'_sum : |σ' k| ≤ ε k k + ∑ l : SymmBox N,
      if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
        2 * ε l k * (1 + ε l l)
      else 0 := by
    have h1 := hσ'_le k
    rwa [sum_tailIndex_eq_sum_ite k (fun l ↦ 2 * ε l k * (1 + ε l l))] at h1
  have hσ'_third : |σ' k| ≤ 1 / 3 := hσ'_sum.trans (hSum k)
  have h1σ'_two_thirds : (2 / 3 : ℝ) ≤ 1 + σ' k := by
    have := neg_le_of_abs_le hσ'_third
    linarith
  have h_inv_le : (1 + σ' k)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (h1σ'_pos k) (by positivity)]
    linarith
  have h_inv_sub_one : ‖((1 + σ' k : ℝ) : ℂ)⁻¹ - 1‖ ≤ (3 / 2 : ℝ) * |σ' k| := by
    have h_cast : ((1 + σ' k : ℝ) : ℂ)⁻¹ - 1 = ((((1 + σ' k)⁻¹ - 1 : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [h_cast, Complex.norm_real, Real.norm_eq_abs]
    have h_alg : (1 + σ' k)⁻¹ - 1 = -σ' k * (1 + σ' k)⁻¹ := by
      have hne : (1 + σ' k) ≠ 0 := (h1σ'_pos k).ne'
      field_simp [hne]
      ring
    rw [h_alg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (h1σ'_pos k))]
    calc
      |σ' k| * (1 + σ' k)⁻¹ ≤ |σ' k| * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h_inv_le (abs_nonneg _)
      _ = (3 / 2 : ℝ) * |σ' k| := mul_comm _ _
  have h_diag_coeff : (3 / 2 : ℝ) * |σ' k| ≤
      4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0 :=
    outsideIn_diag_coeff_le ε hε_nonneg hDiag k hσ'_sum
  have hUjk_eq : U_mat j k - W j k =
      (((1 + σ' k : ℝ) : ℂ)⁻¹ - 1) * W j k -
        ∑ p : Fin (2 * N - outsideInRank k),
          (((1 + σ' k : ℝ) : ℂ)⁻¹ * lam k p) * W j (tailIndex k p.castSucc) := by
    have huk := congr_arg (EuclideanSpace.projₗ j) (hu_eq k)
    rw [map_smul, map_sub, map_sum] at huk
    simp only [map_smul, proj_matrixCol, smul_eq_mul] at huk
    simp only [U_mat, Matrix.of_apply]
    rw [huk, mul_sub, Finset.mul_sum]
    have h_sum_assoc :
        ∑ x : Fin (2 * N - outsideInRank k),
          ((1 + σ' k : ℝ) : ℂ)⁻¹ * (lam k x * W j (tailIndex k x.castSucc)) =
        ∑ x : Fin (2 * N - outsideInRank k),
          (((1 + σ' k : ℝ) : ℂ)⁻¹ * lam k x) * W j (tailIndex k x.castSucc) :=
      Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    rw [h_sum_assoc]
    ring
  change ‖U_mat j k - W j k‖ ≤ _
  rw [hUjk_eq]
  calc
    ‖(((1 + σ' k : ℝ) : ℂ)⁻¹ - 1) * W j k -
        ∑ p : Fin (2 * N - outsideInRank k),
          (((1 + σ' k : ℝ) : ℂ)⁻¹ * lam k p) * W j (tailIndex k p.castSucc)‖
      ≤ ‖(((1 + σ' k : ℝ) : ℂ)⁻¹ - 1) * W j k‖ +
          ‖∑ p : Fin (2 * N - outsideInRank k),
            (((1 + σ' k : ℝ) : ℂ)⁻¹ * lam k p) * W j (tailIndex k p.castSucc)‖ :=
        norm_sub_le _ _
    _ ≤ ‖((1 + σ' k : ℝ) : ℂ)⁻¹ - 1‖ * ‖W j k‖ +
          ∑ p : Fin (2 * N - outsideInRank k),
            ‖(((1 + σ' k : ℝ) : ℂ)⁻¹ * lam k p) * W j (tailIndex k p.castSucc)‖ := by
        rw [norm_mul]
        exact add_le_add_right (norm_sum_le _ _) _
    _ ≤ (4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0) * ‖W j k‖ +
          ∑ p : Fin (2 * N - outsideInRank k),
            4 * ε (tailIndex k p.castSucc) k * ‖W j (tailIndex k p.castSucc)‖ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (h_inv_sub_one.trans h_diag_coeff) (norm_nonneg _)) ?_
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (h1σ'_pos k)]
        have h_coeff : (1 + σ' k)⁻¹ * ‖lam k p‖ ≤ 4 * ε (tailIndex k p.castSucc) k := by
          have hlamp := hlam_le k p
          have hεp := hε_nonneg (tailIndex k p.castSucc) k
          calc
            (1 + σ' k)⁻¹ * ‖lam k p‖
              ≤ (3 / 2 : ℝ) * (2 * ε (tailIndex k p.castSucc) k) :=
                mul_le_mul h_inv_le hlamp (norm_nonneg _) (by positivity)
            _ = 3 * ε (tailIndex k p.castSucc) k := by ring
            _ ≤ 4 * ε (tailIndex k p.castSucc) k := by linarith
        exact mul_le_mul_of_nonneg_right h_coeff (norm_nonneg _)
    _ = (4 * ∑ l : SymmBox N, if |(l : ℤ)| ≤ |(k : ℤ)| then ε l k else 0) * ‖W j k‖ +
          ∑ l : SymmBox N,
            if -|(k : ℤ)| ≤ (l : ℤ) ∧ (l : ℤ) < |(k : ℤ)| ∧ l ≠ k then
              4 * ε l k * ‖W j l‖
            else 0 := by
        congr 1
        exact sum_tailIndex_eq_sum_ite k (fun l ↦ 4 * ε l k * ‖W j l‖)

end OutsideIn

end Papers.arxiv_2404_06999
