module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costy Kodsi, Dimosthenis Pasadakis,
   "Nonlinear PageRank Problem for Local Graph Partitioning", arXiv:2409.01834,
   https://arxiv.org/abs/2409.01834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01834.Preliminaries
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear PageRank Operator, Strict Diagonal Dominance, and Cut-Weight Bounds

This module formalizes Section 3 (`sec:pr`) of Kodsi and Pasadakis, *Nonlinear PageRank Problem
for Local Graph Partitioning* (`arXiv:2409.01834`):

1. **Teleportation vector and PageRank formulations**:
   `teleportVec`, `pagerankMatrix`, `pagerankLinearOperator` (`T = β I + L D⁻¹`), and the
   equivalence between the eigenvector system `U x = x, qᵀ x = 1`, `(I - α Pᵀ) x = (1 - α) r`,
   and `(β I + L D⁻¹) x = β r` where `β = (1 - α) / α`.
2. **Invertibility and entrywise nonnegativity**:
   `isUnit_pagerankLinearOperator` and `pagerankLinearOperator_inv_nonneg`: for `β > 0` on a
   simple connected weighted graph with `E ≠ ∅`, `T` is invertible and `(T⁻¹)ᵢⱼ ≥ 0` everywhere,
   proved directly from strict column diagonal dominance of `T D = (β + 1) D - A` via the
   discrete maximum/minimum principle (without external axiomatization).
3. **Componentwise strict upper bound**:
   `pagerank_sol_nonneg`, `pagerank_sol_sum_eq_one`, and `pagerank_sol_lt_one`: every solution
   of `T x = β r` satisfies `0 ≤ x(v) < 1` for all `v ∈ V` and `∑ v, x(v) = 1`.
4. **Complement sum bound**:
   `pagerank_compl_sum_lt_cutWeight`: if `d(v) ≥ 1` for all `v`, `F` is a proper subset
   containing `s`, `x(u) ≤ ϑ` on `Fᶜ` (`ϑ > 0`), and `2 β ϑ ∑_{u∼v ∈ Fᶜ} w(u,v) ≤ w(∂(F))`,
   then `x[Fᶜ] < w(∂(F)) / β`.

## Main declarations

- `Papers.arxiv_2409_01834.teleportVec`, `Papers.arxiv_2409_01834.pagerankMatrix`,
  `Papers.arxiv_2409_01834.pagerankLinearOperator`,
  `Papers.arxiv_2409_01834.pagerankLinearOperator_mulVec_apply`
- `Papers.arxiv_2409_01834.pagerank_eig_iff_linear`,
  `Papers.arxiv_2409_01834.isUnit_pagerankLinearOperator`,
  `Papers.arxiv_2409_01834.pagerankLinearOperator_inv_nonneg`,
  `Papers.arxiv_2409_01834.pagerank_sol_lt_one`,
  `Papers.arxiv_2409_01834.pagerank_compl_sum_lt_cutWeight`

## Source correspondence

- `pr.tex`:
  - `\label{eq:eigpr}`, `\label{eq:lpr}`: `pagerank_eig_iff_linear`.
  - `\label{prop:lprexists}`: `isUnit_pagerankLinearOperator`,
    `pagerankLinearOperator_inv_nonneg`.
  - `\label{prop:max}`: `pagerank_sol_lt_one`.
  - `\label{prop:ineq}`: `pagerank_compl_sum_lt_cutWeight`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2409_01834

section PageRankOperators

variable {V : Type*} [DecidableEq V]

/-- Teleportation probability vector `r` concentrated at a starting vertex `s`: `r(s) = 1` and
`r(v) = 0` for `v ≠ s`. -/
def teleportVec (s : V) : V → ℝ := Pi.single s 1

/-- Definitional unfolding of `teleportVec`. -/
theorem teleportVec_def (s : V) : teleportVec s = Pi.single s (1 : ℝ) := rfl

@[simp, grind =]
theorem teleportVec_apply (s v : V) : teleportVec s v = if v = s then 1 else 0 := by
  simp [teleportVec_def, Pi.single_apply]

/-- Nonnegativity of `teleportVec`. -/
theorem teleportVec_nonneg (s v : V) : 0 ≤ teleportVec s v := by
  by_cases hv : v = s <;> simp [hv]

variable [Fintype V]

/-- Total sum `qᵀ r = 1` of `teleportVec`. -/
theorem sum_teleportVec (s : V) : ∑ v : V, teleportVec s v = 1 := by
  simp

/-- Google PageRank transition matrix `U = α Pᵀ + (1 - α) r qᵀ`. -/
noncomputable def pagerankMatrix (N : ElectricalNetwork.ResistorNetwork V) (α : ℝ) (s : V) :
    Matrix V V ℝ :=
  α • (transitionMatrix N)ᵀ + (1 - α) • Matrix.vecMulVec (teleportVec s) (onesVec V)

/-- Linear PageRank operator `T = β I + L D⁻¹`. -/
noncomputable def pagerankLinearOperator (N : ElectricalNetwork.ResistorNetwork V) (β : ℝ) :
    Matrix V V ℝ :=
  β • (1 : Matrix V V ℝ) + N.laplacianMatrix * (degreeMatrix N)⁻¹

/-- Definitional unfolding of `pagerankLinearOperator`. -/
theorem pagerankLinearOperator_def (N : ElectricalNetwork.ResistorNetwork V) (β : ℝ) :
    pagerankLinearOperator N β = β • (1 : Matrix V V ℝ) + N.laplacianMatrix * (degreeMatrix N)⁻¹ :=
  rfl

/-- Inverse of `degreeMatrix N` when every vertex has positive weighted degree. -/
theorem degreeMatrix_inv_eq_diagonal (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) :
    (degreeMatrix N)⁻¹ = Matrix.diagonal (fun v ↦ (weightedDegree N v)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [degreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv; simp [(hdeg u).ne']
  · simp [huv]

/-- Invertibility of `degreeMatrix N` when every vertex has positive weighted degree. -/
theorem isUnit_degreeMatrix (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) :
    IsUnit (degreeMatrix N) := by
  rw [degreeMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hdeg v).ne')

/-- Coordinate action of `T = β I + L D⁻¹`:
`(T x)(v) = (β + 1) x(v) - ∑_{u} (w(u, v) / d(u)) x(u)`. -/
theorem pagerankLinearOperator_mulVec_apply (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) (β : ℝ) (x : V → ℝ) (v : V) :
    (pagerankLinearOperator N β *ᵥ x) v =
      (β + 1) * x v - ∑ u : V, (N.conductance u v / weightedDegree N u) * x u := by
  rw [pagerankLinearOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    laplacianMatrix_eq_degreeMatrix_sub_adjacencyMatrix, Matrix.sub_mul, Matrix.sub_mulVec,
    degreeMatrix_inv_eq_diagonal N hdeg]
  have hDD : (degreeMatrix N * Matrix.diagonal fun v ↦ (weightedDegree N v)⁻¹) = 1 := by
    rw [degreeMatrix_def, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [(hdeg a).ne']
    · simp [hab]
  rw [hDD, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hDx : (Matrix.diagonal fun w ↦ (weightedDegree N w)⁻¹) *ᵥ x =
      fun u ↦ (weightedDegree N u)⁻¹ * x u := by
    ext u
    rw [Matrix.mulVec_diagonal]
  rw [hDx]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Matrix.mulVec, dotProduct, adjacencyMatrix_apply, div_eq_mul_inv]
  have hsum : (∑ x_1 : V, N.conductance v x_1 * ((weightedDegree N x_1)⁻¹ * x x_1)) =
      ∑ u : V, N.conductance u v * (weightedDegree N u)⁻¹ * x u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [N.conductance_symm v u]
    ring
  rw [hsum]
  ring

/-- Equivalence of the three linear PageRank formulations (`eq:eigpr`, `(I - α Pᵀ) x = (1 - α) r`,
and `eq:lpr`) when `α ∈ (0, 1)` and `β = (1 - α) / α`. -/
theorem pagerank_eig_iff_linear (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s : V) (x : V → ℝ) :
    (pagerankMatrix N α s *ᵥ x = x ∧ (onesVec V ⬝ᵥ x) = 1) ↔
      pagerankLinearOperator N ((1 - α) / α) *ᵥ x = ((1 - α) / α) • teleportVec s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hU_mul : ∀ v : V, (pagerankMatrix N α s *ᵥ x) v =
      α * (∑ u : V, (N.conductance u v / weightedDegree N u) * x u) +
        (1 - α) * teleportVec s v * (onesVec V ⬝ᵥ x) := by
    intro v
    rw [pagerankMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, transitionMatrix_def,
      degreeMatrix_inv_eq_diagonal N hdeg, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    have hDx : (Matrix.diagonal fun w ↦ (weightedDegree N w)⁻¹)ᵀ *ᵥ x =
        fun u ↦ (weightedDegree N u)⁻¹ * x u := by
      ext u
      rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    have hA : ((adjacencyMatrix N)ᵀ *ᵥ ((Matrix.diagonal fun w ↦ (weightedDegree N w)⁻¹)ᵀ *ᵥ x)) v =
        ∑ u : V, (N.conductance u v / weightedDegree N u) * x u := by
      rw [hDx]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjacencyMatrix_apply,
        div_eq_mul_inv]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    have hV : (Matrix.vecMulVec (teleportVec s) (onesVec V) *ᵥ x) v =
        teleportVec s v * (onesVec V ⬝ᵥ x) := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [hA, hV]
    ring
  have hT_mul : ∀ v : V, (pagerankLinearOperator N ((1 - α) / α) *ᵥ x) v =
      (1 / α) * x v - ∑ u : V, (N.conductance u v / weightedDegree N u) * x u := by
    intro v
    rw [pagerankLinearOperator_mulVec_apply N hdeg]
    have hcoeff : (1 - α) / α + 1 = 1 / α := by field_simp [hα0.ne']; ring
    rw [hcoeff]
  refine ⟨fun ⟨hUx, hqx⟩ ↦ ?_, fun hTx ↦ ?_⟩
  · ext v
    have hUv := congrFun hUx v
    rw [hU_mul v, hqx, mul_one] at hUv
    rw [hT_mul v, Pi.smul_apply, smul_eq_mul]
    have hclear : x v = α * (∑ u : V, (N.conductance u v / weightedDegree N u) * x u) +
        (1 - α) * teleportVec s v := hUv.symm
    have hdiv := congrArg (fun t ↦ t / α) hclear
    field_simp [hα0.ne'] at hdiv ⊢
    linarith
  · have hsum_one : onesVec V ⬝ᵥ x = 1 := by
      have hsumT : ∑ v : V, (pagerankLinearOperator N ((1 - α) / α) *ᵥ x) v =
          ∑ v : V, (((1 - α) / α) • teleportVec s) v :=
        Finset.sum_congr rfl fun v _ ↦ congrFun hTx v
      simp_rw [hT_mul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_teleportVec, mul_one,
        Finset.sum_sub_distrib, ← Finset.mul_sum] at hsumT
      have hdouble : (∑ v : V, ∑ u : V, (N.conductance u v / weightedDegree N u) * x u) =
          ∑ u : V, x u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hfact : (∑ v : V, (N.conductance u v / weightedDegree N u) * x u) =
            (x u / weightedDegree N u) * ∑ v : V, N.conductance v u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [N.conductance_symm u v]
          ring
        rw [hfact, ← weightedDegree_def N u, div_mul_cancel₀ _ (hdeg u).ne']
      rw [hdouble] at hsumT
      have hbal : ((1 - α) / α) * (∑ v : V, x v) = (1 - α) / α := by
        calc ((1 - α) / α) * (∑ v : V, x v)
            = (1 / α) * (∑ v : V, x v) - ∑ u : V, x u := by field_simp [hα0.ne']
          _ = (1 - α) / α := hsumT
      have hne : (1 - α) / α ≠ 0 := (div_pos h1α hα0).ne'
      have hxsum : ∑ v : V, x v = 1 := mul_left_cancel₀ hne (hbal.trans (mul_one _).symm)
      simpa [dotProduct, onesVec_apply] using hxsum
    refine ⟨funext fun v ↦ ?_, hsum_one⟩
    have hTv := congrFun hTx v
    rw [hT_mul v, Pi.smul_apply, smul_eq_mul] at hTv
    rw [hU_mul v, hsum_one, mul_one]
    have hmulα := congrArg (fun t ↦ α * t) hTv
    field_simp [hα0.ne'] at hmulα ⊢
    linarith

/-- **Proposition 3.1 (`prop:lprexists`) — part 1**: For `β > 0` and strictly positive vertex
degrees, `T = β I + L D⁻¹` is strictly diagonally dominant on the right by `D` (`T D = (β+1) D - A`)
and therefore invertible (`IsUnit T`). -/
theorem isUnit_pagerankLinearOperator (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) {β : ℝ} (hβ : 0 < β) :
    IsUnit (pagerankLinearOperator N β) := by
  have hker : ∀ x : V → ℝ, pagerankLinearOperator N β *ᵥ x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hne_exists : ∃ v : V, x v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hVne : (Finset.univ : Finset V).Nonempty :=
      let ⟨v, _⟩ := hne_exists; ⟨v, Finset.mem_univ v⟩
    obtain ⟨v₀, _, hv₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ |x v / weightedDegree N v|) hVne
    let y : V → ℝ := fun v ↦ x v / weightedDegree N v
    have hy_max : ∀ v : V, |y v| ≤ |y v₀| := fun v ↦ hv₀_max v (Finset.mem_univ v)
    have hy₀_pos : 0 < |y v₀| := by
      obtain ⟨v₁, hv₁⟩ := hne_exists
      have hpos : 0 < |y v₁| := abs_pos.mpr (div_ne_zero hv₁ (hdeg v₁).ne')
      exact lt_of_lt_of_le hpos (hy_max v₁)
    have hx_eq : ∀ u : V, x u = weightedDegree N u * y u := fun u ↦ by
      simp [y, mul_div_cancel₀ _ (hdeg u).ne']
    have hsum_eq : (β + 1) * x v₀ = ∑ u : V, (N.conductance u v₀ / weightedDegree N u) * x u := by
      have h0 := congrFun hx v₀
      rw [pagerankLinearOperator_mulVec_apply N hdeg] at h0
      exact sub_eq_zero.mp h0
    have hbd : (β + 1) * |x v₀| ≤ ∑ u : V, N.conductance u v₀ * |y v₀| := by
      calc (β + 1) * |x v₀|
          = |(β + 1) * x v₀| := by rw [abs_mul, abs_of_pos (show 0 < β + 1 by linarith)]
        _ = |∑ u : V, (N.conductance u v₀ / weightedDegree N u) * x u| := by rw [hsum_eq]
        _ ≤ ∑ u : V, |(N.conductance u v₀ / weightedDegree N u) * x u| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : V, N.conductance u v₀ * |y u| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [abs_mul, abs_div, div_mul_eq_mul_div, mul_div_assoc, ← abs_div,
              abs_of_nonneg (N.conductance_nonneg u v₀)]
        _ ≤ ∑ u : V, N.conductance u v₀ * |y v₀| := by
            refine Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (hy_max u) (N.conductance_nonneg u v₀)
    rw [← Finset.sum_mul, ← weightedDegree_def N v₀] at hbd
    have hleft : (β + 1) * |x v₀| = (β + 1) * weightedDegree N v₀ * |y v₀| := by
      rw [hx_eq v₀, abs_mul, abs_of_pos (hdeg v₀)]
      ring
    rw [hleft] at hbd
    have hcontra : (β + 1) * weightedDegree N v₀ ≤ weightedDegree N v₀ :=
      le_of_mul_le_mul_right hbd hy₀_pos
    nlinarith [hdeg v₀]
  have hinj : Function.Injective (pagerankLinearOperator N β).mulVec := fun u v huv ↦
    sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

/-- **Proposition 3.1 (`prop:lprexists`) — part 2**: For `β > 0` and strictly positive vertex
degrees, `T⁻¹` has all entries nonnegative (`(T⁻¹)ᵢⱼ ≥ 0`), proved via the discrete minimum
principle for `T x ≥ 0 → x ≥ 0`. -/
theorem pagerankLinearOperator_inv_nonneg (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) {β : ℝ} (hβ : 0 < β) (i j : V) :
    0 ≤ (pagerankLinearOperator N β)⁻¹ i j := by
  have hunit := isUnit_pagerankLinearOperator N hdeg hβ
  have hmonotone : ∀ b : V → ℝ, (∀ v : V, 0 ≤ b v) →
      ∀ v : V, 0 ≤ ((pagerankLinearOperator N β)⁻¹ *ᵥ b) v := by
    intro b hb
    let x := (pagerankLinearOperator N β)⁻¹ *ᵥ b
    have hTx : pagerankLinearOperator N β *ᵥ x = b := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    by_contra hneg
    push Not at hneg
    obtain ⟨v₁, hv₁⟩ := hneg
    have hVne : (Finset.univ : Finset V).Nonempty := ⟨v₁, Finset.mem_univ v₁⟩
    obtain ⟨v₀, _, hv₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun v ↦ x v / weightedDegree N v) hVne
    let y : V → ℝ := fun v ↦ x v / weightedDegree N v
    have hy₀_neg : y v₀ < 0 := lt_of_le_of_lt (hv₀_min v₁ (Finset.mem_univ v₁))
      (div_neg_of_neg_of_pos hv₁ (hdeg v₁))
    have hTv₀ : 0 ≤ (pagerankLinearOperator N β *ᵥ x) v₀ := by rw [hTx]; exact hb v₀
    rw [pagerankLinearOperator_mulVec_apply N hdeg] at hTv₀
    have hsum_ge : ∑ u : V, (N.conductance u v₀ / weightedDegree N u) * x u ≥
        weightedDegree N v₀ * y v₀ := by
      calc ∑ u : V, (N.conductance u v₀ / weightedDegree N u) * x u
          = ∑ u : V, N.conductance u v₀ * y u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [y]; ring
        _ ≥ ∑ u : V, N.conductance u v₀ * y v₀ := by
            refine Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (hv₀_min u (Finset.mem_univ u)) (N.conductance_nonneg u v₀)
        _ = weightedDegree N v₀ * y v₀ := by rw [← Finset.sum_mul, ← weightedDegree_def]
    have hx₀_eq : x v₀ = weightedDegree N v₀ * y v₀ := by
      simp [y, mul_div_cancel₀ _ (hdeg v₀).ne']
    have hneg_term : β * weightedDegree N v₀ * y v₀ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hβ (hdeg v₀)) hy₀_neg
    have hsub_le : (β + 1) * x v₀ - ∑ u : V, (N.conductance u v₀ / weightedDegree N u) * x u ≤
        β * weightedDegree N v₀ * y v₀ := by
      rw [hx₀_eq]
      linarith
    exact not_lt.mpr (hTv₀.trans hsub_le) hneg_term
  have hcol := hmonotone (Pi.single j (1 : ℝ)) (fun v ↦ by
    by_cases hv : v = j <;> simp [hv]) i
  simpa [Matrix.mulVec_single] using hcol

/-- **Proposition 3.2 (`prop:max`) — nonnegativity**: Every solution `x` of `T x = β r` satisfies
`x(v) ≥ 0` for all `v ∈ V`. -/
theorem pagerank_sol_nonneg (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) {β : ℝ} (hβ : 0 < β) (s : V) {x : V → ℝ}
    (hx : pagerankLinearOperator N β *ᵥ x = β • teleportVec s) (v : V) :
    0 ≤ x v := by
  have hunit := isUnit_pagerankLinearOperator N hdeg hβ
  have hx_eq : x = (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) := by
    calc x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((pagerankLinearOperator N β)⁻¹ * pagerankLinearOperator N β) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      _ = (pagerankLinearOperator N β)⁻¹ *ᵥ (β • teleportVec s) := by
          rw [← Matrix.mulVec_mulVec, hx]
  rw [hx_eq, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  exact mul_nonneg (pagerankLinearOperator_inv_nonneg N hdeg hβ v u)
    (mul_nonneg hβ.le (teleportVec_nonneg s u))

/-- **Proposition 3.2 (`prop:max`) — unit mass**: Every solution `x` of `T x = β r` satisfies
`x[V] = ∑_{v ∈ V} x(v) = 1`. -/
theorem pagerank_sol_sum_eq_one (N : ElectricalNetwork.ResistorNetwork V)
    (hdeg : ∀ v : V, 0 < weightedDegree N v) {β : ℝ} (hβ : 0 < β) (s : V) {x : V → ℝ}
    (hx : pagerankLinearOperator N β *ᵥ x = β • teleportVec s) :
    ∑ v : V, x v = 1 := by
  have hsum : ∑ v : V, (pagerankLinearOperator N β *ᵥ x) v =
      ∑ v : V, (β • teleportVec s) v := Finset.sum_congr rfl fun v _ ↦ congrFun hx v
  simp_rw [pagerankLinearOperator_mulVec_apply N hdeg, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, sum_teleportVec, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hdouble : (∑ v : V, ∑ u : V, (N.conductance u v / weightedDegree N u) * x u) =
      ∑ u : V, x u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfact : (∑ v : V, (N.conductance u v / weightedDegree N u) * x u) =
        (x u / weightedDegree N u) * ∑ v : V, N.conductance v u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [N.conductance_symm u v]
      ring
    rw [hfact, ← weightedDegree_def N u, div_mul_cancel₀ _ (hdeg u).ne']
  rw [hdouble] at hsum
  have hbal : β * (∑ v : V, x v) = β := by linarith
  exact mul_left_cancel₀ hβ.ne' (hbal.trans (mul_one β).symm)

/-- **Proposition 3.2 (`prop:max`)**: On a connected weighted graph with `E ≠ ∅` and `β > 0`,
every solution `x` of `T x = β r` satisfies `x(v) < 1` for all `v ∈ V`. -/
theorem pagerank_sol_lt_one (N : ElectricalNetwork.ResistorNetwork V)
    (hconn : N.Connected) (hedge : N.supportGraph.edgeSet.Nonempty) {β : ℝ} (hβ : 0 < β)
    (s : V) {x : V → ℝ} (hx : pagerankLinearOperator N β *ᵥ x = β • teleportVec s) (v : V) :
    x v < 1 := by
  have hdeg : ∀ u : V, 0 < weightedDegree N u := weightedDegree_pos_of_connected N hconn hedge
  have hnonneg : ∀ u : V, 0 ≤ x u := pagerank_sol_nonneg N hdeg hβ s hx
  have hsum1 : ∑ u : V, x u = 1 := pagerank_sol_sum_eq_one N hdeg hβ s hx
  have hle1 : x v ≤ 1 := by
    rw [← hsum1]
    exact Finset.single_le_sum (fun u _ ↦ hnonneg u) (Finset.mem_univ v)
  by_contra hnot
  have hxv1 : x v = 1 := le_antisymm hle1 (not_lt.mp hnot)
  have hother0 : ∀ u : V, u ≠ v → x u = 0 := by
    intro u huv
    have hpair : x v + x u ≤ 1 := by
      rw [← hsum1]
      exact Finset.add_le_sum (fun w _ ↦ hnonneg w) (Finset.mem_univ v) (Finset.mem_univ u) huv.symm
    linarith [hnonneg u]
  have hTv := congrFun hx v
  rw [pagerankLinearOperator_mulVec_apply N hdeg, hxv1, mul_one, Pi.smul_apply, smul_eq_mul,
    teleportVec_apply] at hTv
  have hsum_zero : (∑ u : V, (N.conductance u v / weightedDegree N u) * x u) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [N.conductance_self]
    · simp [hother0 u huv]
  rw [hsum_zero, sub_zero] at hTv
  by_cases hvs : v = s
  · simp [hvs] at hTv
  · simp [hvs] at hTv
    linarith

/-- **Proposition 3.3 (`prop:ineq`)**: Further to Proposition 3.2, assume `d(u) ≥ 1` for all
`u ∈ V`. Let `F` be a proper subset of `V` with `s ∈ F`. Suppose `ϑ > 0` satisfies `x(u) ≤ ϑ` for
all `u ∈ Fᶜ` and `2 β ϑ ∑_{u ∼ v, u, v ∈ Fᶜ} w(u, v) ≤ w(∂(F))` (where the internal sum counts
unordered edges `{u, v} ⊆ Fᶜ`, i.e., `(1/2) ∑_{u ∈ Fᶜ} ∑_{v ∈ Fᶜ} w(u, v)`). Then
`x[Fᶜ] < w(∂(F)) / β`. -/
theorem pagerank_compl_sum_lt_cutWeight (N : ElectricalNetwork.ResistorNetwork V)
    [DecidableRel N.supportGraph.Adj]
    (hconn : N.Connected) (hedge : N.supportGraph.edgeSet.Nonempty)
    (hdeg_ge : ∀ u : V, 1 ≤ weightedDegree N u) {β : ℝ} (hβ : 0 < β) (s : V)
    {x : V → ℝ} (hx : pagerankLinearOperator N β *ᵥ x = β • teleportVec s)
    {F : Finset V} (hFs : s ∈ F) (hFne : F ≠ Finset.univ)
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hx_le : ∀ u ∈ Fᶜ, x u ≤ ϑ)
    (hcond : β * ϑ * (∑ u ∈ Fᶜ, ∑ v ∈ Fᶜ, N.conductance u v) ≤ cutWeight N F) :
    vecSubsetSum x Fᶜ < cutWeight N F / β := by
  have hdeg_pos : ∀ u : V, 0 < weightedDegree N u := weightedDegree_pos_of_connected N hconn hedge
  have hlt1 : ∀ u : V, x u < 1 := pagerank_sol_lt_one N hconn hedge hβ s hx
  have hbd_ne : (edgeBoundary N.supportGraph F).Nonempty :=
    edgeBoundary_nonempty_of_connected N.supportGraph hconn ⟨s, hFs⟩ hFne
  have hrow : ∀ v ∈ Fᶜ,
      (β + 1) * x v = ∑ u : V, (N.conductance u v / weightedDegree N u) * x u := by
    intro v hv
    have hv_ne : v ≠ s := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hFs)
    have hTv := congrFun hx v
    rw [pagerankLinearOperator_mulVec_apply N hdeg_pos] at hTv
    simp only [Pi.smul_apply, smul_eq_mul, teleportVec_apply, hv_ne, ↓reduceIte, mul_zero] at hTv
    exact sub_eq_zero.mp hTv
  have hsum_x : (β + 1) * vecSubsetSum x Fᶜ =
      (∑ v ∈ Fᶜ, ∑ u ∈ Fᶜ, (N.conductance u v / weightedDegree N u) * x u) +
        ∑ v ∈ Fᶜ, ∑ u ∈ F, (N.conductance u v / weightedDegree N u) * x u := by
    rw [vecSubsetSum_def, Finset.mul_sum, Finset.sum_congr rfl hrow]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_compl_add_sum F]
  have h1 : (∑ v ∈ Fᶜ, ∑ u ∈ Fᶜ, (N.conductance u v / weightedDegree N u) * x u) ≤
      ϑ * ∑ u ∈ Fᶜ, ∑ v ∈ Fᶜ, N.conductance u v := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hdiv_le : N.conductance u v / weightedDegree N u ≤ N.conductance u v :=
      div_le_self (N.conductance_nonneg u v) (hdeg_ge u)
    calc (N.conductance u v / weightedDegree N u) * x u
        ≤ (N.conductance u v / weightedDegree N u) * ϑ :=
          mul_le_mul_of_nonneg_left (hx_le u hu)
            (div_nonneg (N.conductance_nonneg u v) (hdeg_pos u).le)
      _ ≤ N.conductance u v * ϑ := mul_le_mul_of_nonneg_right hdiv_le hϑ_pos.le
      _ = ϑ * N.conductance u v := mul_comm _ _
  have h2 : (∑ v ∈ Fᶜ, ∑ u ∈ F, (N.conductance u v / weightedDegree N u) * x u) <
      cutWeight N F := by
    rw [cutWeight_eq_sum_pairs, Finset.sum_comm]
    have hterm_le : ∀ u : V, ∀ v : V,
        (N.conductance u v / weightedDegree N u) * x u ≤ N.conductance u v := fun u v ↦ by
      calc (N.conductance u v / weightedDegree N u) * x u
          ≤ (N.conductance u v / weightedDegree N u) * 1 :=
            mul_le_mul_of_nonneg_left (hlt1 u).le
              (div_nonneg (N.conductance_nonneg u v) (hdeg_pos u).le)
        _ = N.conductance u v / weightedDegree N u := mul_one _
        _ ≤ N.conductance u v := div_le_self (N.conductance_nonneg u v) (hdeg_ge u)
    refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm_le u v) ?_
    have hwit : ∃ a ∈ F, ∃ b ∉ F, N.supportGraph.Adj a b := by
      obtain ⟨e, he⟩ := hbd_ne
      induction e using Sym2.ind with
      | _ a b =>
        rcases (mem_edgeBoundary_iff N.supportGraph F a b).mp he with
          ⟨hadj, ⟨haF, hbFc⟩ | ⟨hbF, haFc⟩⟩
        · exact ⟨a, haF, b, hbFc, hadj⟩
        · exact ⟨b, hbF, a, haFc, hadj.symm⟩
    obtain ⟨a, haF, b, hbFc, hadj⟩ := hwit
    have hb_mem : b ∈ Fᶜ := Finset.mem_compl.mpr hbFc
    refine ⟨a, haF, ?_⟩
    rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
    refine add_lt_add_of_lt_of_le ?_ (Finset.sum_le_sum fun v _ ↦ hterm_le a v)
    have hw_pos : 0 < N.conductance a b := hadj
    calc (N.conductance a b / weightedDegree N a) * x a
        < (N.conductance a b / weightedDegree N a) * 1 :=
          mul_lt_mul_of_pos_left (hlt1 a) (div_pos hw_pos (hdeg_pos a))
      _ = N.conductance a b / weightedDegree N a := mul_one _
      _ ≤ N.conductance a b := div_le_self hw_pos.le (hdeg_ge a)
  have hlt_tot : (β + 1) * vecSubsetSum x Fᶜ <
      ϑ * (∑ u ∈ Fᶜ, ∑ v ∈ Fᶜ, N.conductance u v) + cutWeight N F := by
    rw [hsum_x]
    exact add_lt_add_of_le_of_lt h1 h2
  have hmulβ : β * ((β + 1) * vecSubsetSum x Fᶜ) < (β + 1) * cutWeight N F := by
    calc β * ((β + 1) * vecSubsetSum x Fᶜ)
        < β * (ϑ * (∑ u ∈ Fᶜ, ∑ v ∈ Fᶜ, N.conductance u v) + cutWeight N F) :=
          mul_lt_mul_of_pos_left hlt_tot hβ
      _ = β * ϑ * (∑ u ∈ Fᶜ, ∑ v ∈ Fᶜ, N.conductance u v) + β * cutWeight N F := by ring
      _ ≤ cutWeight N F + β * cutWeight N F := add_le_add_left hcond _
      _ = (β + 1) * cutWeight N F := by ring
  have hβ_vec : β * vecSubsetSum x Fᶜ < cutWeight N F := by
    have hrearr : (β + 1) * (β * vecSubsetSum x Fᶜ) < (β + 1) * cutWeight N F := by linarith
    exact lt_of_mul_lt_mul_left hrearr (by linarith)
  exact (lt_div_iff₀' hβ).mpr hβ_vec

end PageRankOperators

end Papers.arxiv_2409_01834
