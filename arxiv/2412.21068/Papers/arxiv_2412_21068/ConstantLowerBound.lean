module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21068.Formulation
public import Papers.arxiv_2412_21068.ChebyshevOpt
public import Papers.arxiv_2412_21068.SpectralBlocks
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotic Constant-Stepsize Lower Bound for Primal–Dual LP

This module formalizes Section 3 and Section 4.1 (`prop_constant_lower_bound`) of
Yushun Zhang, Dmitry Rybin, and Zhi-Quan Luo,
"Finite Horizon Optimization: Framework and Applications" (`arXiv:2412.21068`):

1. **KKT Existence and SVD Spectral Helpers**:
   Existence of an equality-constrained KKT point from `b ∈ range A` and `c ∈ range Aᵀ`,
   instance condition number `condNumberM` and its monotonicity bounds on `[μ, L]`,
   nullspace orthogonality of the primal–dual eigenvectors, and exact KKT distance identities.
2. **Repaired Asymptotic Constant-Stepsize Lower Bound (`prop_constant_lower_bound`)**:
   Optimal constant stepsize `optConstStepsize β L = 2 / (β L^2)`, two-sided `C * ρ^T` and `ρ^T`
   bounds on the orthogonal-complement worst-case ratio `orthKerWorstRatio`, `1 / T`-normalized
   asymptotic convergence to the spectral radius, exact minimax characterization across all
   `σ(A) ⊆ [μ, L]`, and finite-horizon lower bounds `(933)` and repaired `(928)`.

## Main declarations

- `Papers.«arxiv-2412.21068».exists_isEqKKTSol_of_mem_range`,
  `Papers.«arxiv-2412.21068».eqKKTSet_nonempty_of_mem_range`,
  `Papers.«arxiv-2412.21068».dotProduct_eq_of_isEqKKTSol`,
  `Papers.«arxiv-2412.21068».condNumberM`,
  `Papers.«arxiv-2412.21068».eigvecMinus_orth_null`,
  `Papers.«arxiv-2412.21068».euclidDist_eqKKTSet_add_eigvecMinus`.
- `Papers.«arxiv-2412.21068».optConstStepsize`,
  `Papers.«arxiv-2412.21068».orthKerWorstRatio`,
  `Papers.«arxiv-2412.21068».rectDiagMatrix`,
  `Papers.«arxiv-2412.21068».rectDiagFullSVD`,
  `Papers.«arxiv-2412.21068».asympWorstRate`,
  `Papers.«arxiv-2412.21068».prop_constant_lower_bound_part_i`,
  `Papers.«arxiv-2412.21068».prop_constant_lower_bound_part_ii`,
  `Papers.«arxiv-2412.21068».prop_constant_lower_bound_worst_case`,
  `Papers.«arxiv-2412.21068».prop_constant_lower_bound`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{eq_lp_no_inequality}`, `\label{eq_primal_dual_no_projection}`):
    `exists_isEqKKTSol_of_mem_range`, `eqKKTSet_nonempty_of_mem_range`,
    `dotProduct_eq_of_isEqKKTSol`.
  - Section 3 & 4.1 (`\label{prop_constant_lower_bound}`,
    `\label{eq_def_optimal_constant_stepsize}`, `\label{eq_constant_step_rate}`,
    `\label{eq_constant_step_rate_kappa}`):
    `condNumberM`, `optConstStepsize`, `orthKerWorstRatio`, `asympWorstRate`,
    `prop_constant_lower_bound_part_i`, `prop_constant_lower_bound_part_ii`,
    `prop_constant_lower_bound_worst_case`, `prop_constant_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open scoped Matrix Matrix.Norms.L2Operator
open Filter Polynomial Real Set Topology

/-! ### 1. KKT Existence, Condition Number, and Orthogonal Distance Helpers -/

section KKTAndSVDHelpers

/-- Existence of an equality-constrained LP KKT point `(x₀, y₀)` whenever `b ∈ range(A *ᵥ ·)` and
`c ∈ range(Aᵀ *ᵥ ·)`. -/
theorem exists_isEqKKTSol_of_mem_range {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·)) :
    ∃ z₀ : (Fin n → ℝ) × (Fin m → ℝ), IsEqKKTSol c A b z₀.1 z₀.2 := by
  rcases hb with ⟨x₀, hx₀⟩
  rcases hc with ⟨u₀, hu₀⟩
  refine ⟨(x₀, -u₀), hx₀, ?_⟩
  change c + Aᵀ *ᵥ (-u₀) = 0
  have hu₀' : Aᵀ *ᵥ u₀ = c := hu₀
  rw [Matrix.mulVec_neg, hu₀', add_neg_cancel]

/-- Nonemptiness of the equality-constrained KKT solution set under `b ∈ range(A *ᵥ ·)` and
`c ∈ range(Aᵀ *ᵥ ·)`. -/
theorem eqKKTSet_nonempty_of_mem_range {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·)) :
    (eqKKTSet c A b).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := exists_isEqKKTSol_of_mem_range hb hc
  exact ⟨Sum.elim z₀.1 z₀.2, sum_elim_mem_eqKKTSet_iff.mpr hz₀⟩

/-- Objective invariance on the affine feasible set: if `c + Aᵀ y₀ = 0` and `A x₀ = b`, then
`c ⬝ᵥ x = c ⬝ᵥ x₀` for every feasible `x` (`A x = b`). -/
theorem dotProduct_eq_of_isEqKKTSol {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ x : Fin n → ℝ} {y₀ : Fin m → ℝ}
    (hkkt : IsEqKKTSol c A b x₀ y₀) (hx : A *ᵥ x = b) :
    c ⬝ᵥ x = c ⬝ᵥ x₀ := by
  have hc : c = -(Aᵀ *ᵥ y₀) := eq_neg_of_add_eq_zero_left hkkt.2
  have hadj : ∀ v : Fin n → ℝ, (Aᵀ *ᵥ y₀) ⬝ᵥ v = y₀ ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  calc c ⬝ᵥ x = -(Aᵀ *ᵥ y₀) ⬝ᵥ x := by rw [hc]
    _ = -(y₀ ⬝ᵥ (A *ᵥ x)) := by rw [neg_dotProduct, hadj]
    _ = -(y₀ ⬝ᵥ (A *ᵥ x₀)) := by rw [hx, hkkt.1]
    _ = -(Aᵀ *ᵥ y₀) ⬝ᵥ x₀ := by rw [neg_dotProduct, hadj]
    _ = c ⬝ᵥ x₀ := by rw [← hc]

/-- Condition number `κ(M) = λ₊(β, σ₁) / λ₋(β, σ₁)` of the nonzero spectrum of `updateM A β`,
where `σ₁ = svdSigma hm D ⟨0, hm_pos⟩` is the largest singular value of `A`. -/
noncomputable def condNumberM (β : ℝ) {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    (D : Matrix.FullSVD m n) : ℝ :=
  eigPlus β (svdSigma hm D ⟨0, hm_pos⟩) / eigMinus β (svdSigma hm D ⟨0, hm_pos⟩)

/-- Definitional expansion of `condNumberM`. -/
theorem condNumberM_def (β : ℝ) {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    (D : Matrix.FullSVD m n) :
    condNumberM β hm_pos hm D =
      eigPlus β (svdSigma hm D ⟨0, hm_pos⟩) / eigMinus β (svdSigma hm D ⟨0, hm_pos⟩) := rfl

/-- Antitone ordering `svdSigma hm D i ≤ svdSigma hm D ⟨0, hm_pos⟩` for all `i : Fin m`. -/
theorem svdSigma_le_zero {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    svdSigma hm D i ≤ svdSigma hm D ⟨0, hm_pos⟩ := by
  have hanti := hD.2.2.2.1
  exact hanti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

/-- Lower spectral bound `λ₋(β, σ₁) ≤ λ₋(β, σᵢ)` for every singular value index `i`. -/
theorem eigMinus_zero_le {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (i : Fin m) :
    eigMinus β (svdSigma hm D ⟨0, hm_pos⟩) ≤ eigMinus β (svdSigma hm D i) :=
  (strictAntiOn_eigMinus hμ hβ).antitoneOn (hσ i) (hσ ⟨0, hm_pos⟩)
    (svdSigma_le_zero hm_pos hm hD i)

/-- Upper spectral bound `λ₊(β, σᵢ) ≤ λ₊(β, σ₁)` for every singular value index `i`. -/
theorem eigPlus_le_zero {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (i : Fin m) :
    eigPlus β (svdSigma hm D i) ≤ eigPlus β (svdSigma hm D ⟨0, hm_pos⟩) :=
  (strictMonoOn_eigPlus hμ hβ).monotoneOn (hσ i) (hσ ⟨0, hm_pos⟩)
    (svdSigma_le_zero hm_pos hm hD i)

/-- Strict inequality `1 < condNumberM β hm_pos hm D` whenever `0 < μ ≤ σ₁` and `2 / μ < β`. -/
theorem one_lt_condNumberM {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    (D : Matrix.FullSVD m n) (hμ : 0 < μ) (hσ0 : μ ≤ svdSigma hm D ⟨0, hm_pos⟩) (hβ : 2 / μ < β) :
    1 < condNumberM β hm_pos hm D := by
  have hσ0_pos : 0 < svdSigma hm D ⟨0, hm_pos⟩ := lt_of_lt_of_le hμ hσ0
  have hβ0 : 2 / svdSigma hm D ⟨0, hm_pos⟩ < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hσ0) hβ
  rw [condNumberM_def, one_lt_div (eigMinus_pos hσ0_pos hβ0)]
  exact eigMinus_lt_eigPlus hσ0_pos hβ0

/-- Upper bound `condNumberM β hm_pos hm D ≤ eigPlus β L / eigMinus β L` when `σ₁ ∈ [μ, L]`. -/
theorem condNumberM_le_max {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (D : Matrix.FullSVD m n) (hμ : 0 < μ) (hσ0 : svdSigma hm D ⟨0, hm_pos⟩ ∈ Set.Icc μ L)
    (hβ : 2 / μ < β) :
    condNumberM β hm_pos hm D ≤ eigPlus β L / eigMinus β L := by
  have hL : 0 < L := lt_of_lt_of_le hμ hσ0.1 |>.trans_le hσ0.2
  have hβL : 2 / L < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ0.1.trans hσ0.2)) hβ
  have hp : eigPlus β (svdSigma hm D ⟨0, hm_pos⟩) ≤ eigPlus β L :=
    (strictMonoOn_eigPlus hμ hβ).monotoneOn hσ0.1 (hσ0.1.trans hσ0.2) hσ0.2
  have hm' : eigMinus β L ≤ eigMinus β (svdSigma hm D ⟨0, hm_pos⟩) :=
    (strictAntiOn_eigMinus hμ hβ).antitoneOn hσ0.1 (hσ0.1.trans hσ0.2) hσ0.2
  exact div_le_div₀ (eigPlus_pos hL hβL).le hp (eigMinus_pos hL hβL) hm'

private lemma vCol_dotProduct_self {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    vCol hm D i ⬝ᵥ vCol hm D i = 1 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  simpa [vCol_def, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using
    congrFun (congrFun hV (Fin.castLE hm i)) (Fin.castLE hm i)

private lemma vNullCol_dotProduct_vCol {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (j : Fin (n - m)) (i : Fin m) :
    vNullCol D j ⬝ᵥ vCol hm D i = 0 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hne : (⟨m + j.1, by omega⟩ : Fin n) ≠ Fin.castLE hm i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE] at hv
    omega
  simpa [vNullCol_def, vCol_def, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hne] using
    congrFun (congrFun hV ⟨m + j.1, by omega⟩) (Fin.castLE hm i)

private lemma svdBlockQ_col_inr_eq_nullvec {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (j : Fin (n - m)) :
    (svdBlockQ hm D).col (Sum.inr j) = nullvec D j := by
  ext (a | b) <;> simp [Matrix.col_apply, nullvec_def, vNullCol_def]

/-- Equivalence between `∀ w ∈ ker(updateM A β), w ⬝ᵥ v = 0` and orthogonality to the explicit
nullspace basis columns `(svdBlockQ hm D).col (Sum.inr j)`. -/
theorem vOrthKer_iff {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, 0 < svdSigma hm D i) (v : Fin n ⊕ Fin m → ℝ) :
    (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ↔
      ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 := by
  constructor
  · intro h j
    exact h _ ((updateM_mulVec_eq_zero_iff hm β hD hσ _).mpr fun p ↦ by
      have hQtQ := svdBlockQ_transpose_mul_self hm hD
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using
        congrFun (congrFun hQtQ (Sum.inl p)) (Sum.inr j))
  · intro h w hw
    have hw_eq := (updateM_mulVec_eq_zero_iff_sum_nullvec hm β hD hσ w).mp hw
    rw [hw_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, ← svdBlockQ_col_inr_eq_nullvec hm D j, h j, smul_zero]

/-- Nonvanishing of `eigvecPlus hm β D i`. -/
theorem eigvecPlus_ne_zero {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    eigvecPlus hm β D i ≠ 0 := by
  intro h0
  have h1 : (fun a : Fin n ↦ eigvecPlus hm β D i (Sum.inl a)) = 0 := by
    ext a; simp [h0]
  have hv : vCol hm D i = 0 := by simpa [eigvecPlus_def] using h1
  have hnorm := vCol_dotProduct_self hm hD i
  rw [hv, zero_dotProduct] at hnorm
  linarith

/-- Nonvanishing of `eigvecMinus hm β D i`. -/
theorem eigvecMinus_ne_zero {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    eigvecMinus hm β D i ≠ 0 := by
  intro h0
  have h1 : (fun a : Fin n ↦ eigvecMinus hm β D i (Sum.inl a)) = 0 := by
    ext a; simp [h0]
  have hv : vCol hm D i = 0 := by simpa [eigvecMinus_def] using h1
  have hnorm := vCol_dotProduct_self hm hD i
  rw [hv, zero_dotProduct] at hnorm
  linarith

/-- `eigvecPlus hm β D i` is orthogonal to every kernel column `(svdBlockQ hm D).col (Sum.inr j)`.
-/
theorem eigvecPlus_orth_null {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) (j : Fin (n - m)) :
    (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ eigvecPlus hm β D i = 0 := by
  rw [svdBlockQ_col_inr_eq_nullvec hm D j, nullvec_def, eigvecPlus_def]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  exact vNullCol_dotProduct_vCol hm hD j i

/-- `eigvecMinus hm β D i` is orthogonal to every kernel column `(svdBlockQ hm D).col (Sum.inr j)`.
-/
theorem eigvecMinus_orth_null {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) (j : Fin (n - m)) :
    (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ eigvecMinus hm β D i = 0 := by
  rw [svdBlockQ_col_inr_eq_nullvec hm D j, nullvec_def, eigvecMinus_def]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  exact vNullCol_dotProduct_vCol hm hD j i

/-- Exact KKT distance formula: for any KKT solution `z₀ = (x₀, y₀)` and any perturbation `v`
orthogonal to `ker(updateM A β)`, `euclidDist (v + Sum.elim x₀ y₀) (eqKKTSet c A b) =
euclidNorm v`. -/
theorem euclidDist_add_of_mem_eqKKTSet_of_orth_ker {m n : ℕ} (hm : m ≤ n) {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hσ : ∀ i : Fin m, 0 < svdSigma hm D i)
    {z₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2)
    (v : Fin n ⊕ Fin m → ℝ)
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    euclidDist (v + Sum.elim z₀.1 z₀.2) (eqKKTSet c A b) = euclidNorm v := by
  set z : (Fin n → ℝ) × (Fin m → ℝ) := (z₀.1 + v ∘ Sum.inl, z₀.2 + v ∘ Sum.inr)
  have hz : Sum.elim z.1 z.2 = v + Sum.elim z₀.1 z₀.2 := by
    ext (a | b') <;> simp [z, add_comm]
  rw [← hz]
  have hdist := euclidDist_eqKKTSet_eq hm hD hσ hkkt₀ z
  have hproj : kktClosestProj D z₀ z = z₀ := by
    rw [kktClosestProj_def]
    have hcoeff : ∀ j : Fin (n - m),
        vNullCol D j ⬝ᵥ (z.1 - z₀.1) = 0 := fun j ↦ by
      have hj := hv j
      rw [svdBlockQ_col_inr_eq_nullvec hm D j, nullvec_def] at hj
      simpa [z, dotProduct, Fintype.sum_sum_type, add_sub_cancel_left] using hj
    ext a
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hcoeff j]
    · rfl
  dsimp only at hdist
  simpa only [hz, hproj, add_sub_cancel_right] using hdist

/-- Preservation of orthogonality to the kernel columns under `orderedMatProd (fun t ↦ 1 - η t •
updateM A β)`. -/
theorem orderedMatProd_sub_smul_updateM_orth_null {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (η : Fin T → ℝ) {v : Fin n ⊕ Fin m → ℝ}
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    ∀ j : Fin (n - m),
      (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ
        ((orderedMatProd fun t ↦ 1 - η t • updateM A β) *ᵥ v) = 0 := by
  have hlam : orderedMatProd (fun t : Fin T ↦ 1 - η t • blockLambda β m n hm D.s) =
      Matrix.fromBlocks (blockDiag2x2 fun i : Fin m ↦ orderedMatProd fun t : Fin T ↦
        1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i))) 0 0 1 := by
    induction T with
    | zero => simp [orderedMatProd_zero, Matrix.fromBlocks_one]
    | succ T ih =>
      rw [orderedMatProd_succ, ih (fun t ↦ η t.castSucc)]
      have hrhs : (blockDiag2x2 fun i : Fin m ↦ orderedMatProd fun t : Fin (T + 1) ↦
          1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i))) =
          (blockDiag2x2 fun i : Fin m ↦
            1 - η ⟨T, Nat.lt_succ_self T⟩ • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i))) *
          (blockDiag2x2 fun i : Fin m ↦ orderedMatProd fun t : Fin T ↦
            1 - η t.castSucc • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i))) := by
        rw [← blockDiag2x2_mul]
        refine congrArg blockDiag2x2 (funext fun i ↦ ?_)
        exact orderedMatProd_succ _
      have hstep : 1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm D.s =
          Matrix.fromBlocks (blockDiag2x2 fun i : Fin m ↦
            1 - η ⟨T, Nat.lt_succ_self T⟩ • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)))
            0 0 1 := by
        rw [blockLambda_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
          Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
        congr 1
        · rw [← blockDiag2x2_one, ← blockDiag2x2_smul, ← sub_eq_add_neg, ← blockDiag2x2_sub]
        · simp
        · simp
        · simp
      rw [hstep, hrhs, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one]
  have hmul : (svdBlockQ hm D)ᵀ * (orderedMatProd fun t ↦ 1 - η t • updateM A β) =
      orderedMatProd (fun t ↦ 1 - η t • blockLambda β m n hm D.s) * (svdBlockQ hm D)ᵀ := by
    rw [orderedMatProd_sub_smul_updateM hm β hD η, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      svdBlockQ_transpose_mul_self hm hD, Matrix.one_mul]
  intro j
  have hrow : (((svdBlockQ hm D)ᵀ * orderedMatProd fun t ↦ 1 - η t • updateM A β) *ᵥ v)
      (Sum.inr j) = 0 := by
    rw [hmul, hlam, ← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inr, Function.comp_def, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
    exact (mem_ker_inr_svdBlockQ_iff hm D v).mpr hv j
  rw [← Matrix.mulVec_mulVec] at hrow
  simpa [Matrix.mulVec, dotProduct, Matrix.col_apply] using hrow

/-- Perturbing a KKT point `(x₀, y₀)` along `eigvecMinus hm β D i` gives an initial point outside
`eqKKTSet` with exact KKT distance `‖eigvecMinus hm β D i‖`. -/
theorem euclidDist_eqKKTSet_add_eigvecMinus {m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hσ : ∀ i : Fin m, 0 < svdSigma hm D i)
    {z₀ : (Fin n → ℝ) × (Fin m → ℝ)} (hkkt₀ : IsEqKKTSol c A b z₀.1 z₀.2) (i : Fin m) :
    let σ := svdSigma hm D i
    let z_init : (Fin n → ℝ) × (Fin m → ℝ) :=
      (z₀.1 + vCol hm D i, z₀.2 - (eigMinus β σ)⁻¹ • (A *ᵥ vCol hm D i))
    Sum.elim z_init.1 z_init.2 = Sum.elim z₀.1 z₀.2 + eigvecMinus hm β D i ∧
    euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) =
      euclidNorm (eigvecMinus hm β D i) ∧
    0 < euclidNorm (eigvecMinus hm β D i) ∧
    Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b := by
  dsimp only
  set σ := svdSigma hm D i
  set z_init : (Fin n → ℝ) × (Fin m → ℝ) :=
    (z₀.1 + vCol hm D i, z₀.2 - (eigMinus β σ)⁻¹ • (A *ᵥ vCol hm D i))
  have hAv : A *ᵥ vCol hm D i = σ • fun b' : Fin m ↦ D.U b' i := mulVec_vCol hm hD i
  have hsum : Sum.elim z_init.1 z_init.2 = Sum.elim z₀.1 z₀.2 + eigvecMinus hm β D i := by
    ext (a | b')
    · simp [z_init, eigvecMinus_def]
    · simp only [z_init, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, eigvecMinus_def, hAv, neg_div]
      ring
  have hdist : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) =
      euclidNorm (eigvecMinus hm β D i) := by
    rw [hsum, add_comm]
    exact euclidDist_add_of_mem_eqKKTSet_of_orth_ker hm hD hσ hkkt₀ _
      (eigvecMinus_orth_null hm β hD i)
  have hnorm_pos : 0 < euclidNorm (eigvecMinus hm β D i) :=
    lt_of_le_of_ne (euclidNorm_nonneg _)
      (fun h ↦ eigvecMinus_ne_zero hm β hD i (euclidNorm_eq_zero.mp h.symm))
  have hnot : Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b := fun hmem ↦ by
    have hle : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ≤ 0 := by
      simpa using euclidDist_le_of_mem (z := Sum.elim z_init.1 z_init.2) hmem
    linarith [hdist, hnorm_pos]
  exact ⟨hsum, hdist, hnorm_pos, hnot⟩

end KKTAndSVDHelpers

/-! ### 2. Asymptotic Constant-Stepsize Lower Bound (`prop_constant_lower_bound`) -/

section ConstantStepsizeLowerBound

/-- Repaired optimal constant stepsize `η^* = 2 / (λ₊(β, L) + λ₋(β, L)) = 2 / (β L^2)`. -/
noncomputable def optConstStepsize (β L : ℝ) : ℝ :=
  2 / (eigPlus β L + eigMinus β L)

/-- Definitional expansion of `optConstStepsize`. -/
theorem optConstStepsize_def (β L : ℝ) :
    optConstStepsize β L = 2 / (eigPlus β L + eigMinus β L) := rfl

/-- Closed form `optConstStepsize β L = 2 / (β L^2)`. -/
theorem optConstStepsize_eq (β L : ℝ) : optConstStepsize β L = 2 / (β * L ^ 2) := by
  rw [optConstStepsize_def, eigPlus_add_eigMinus]

/-- Scalar minimax identity on `{eigMinus β L, eigPlus β L}`: for `0 < μ ≤ L`, `2 / μ < β`,
and every `η : ℝ`, `max |1 - η λ₊(L)| |1 - η λ₋(L)| ≥ 1 - 2 / (κ_max + 1)`, with equality iff
`η = optConstStepsize β L`. -/
theorem max_abs_one_sub_eig_ge {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    (η : ℝ) :
    1 - 2 / (eigPlus β L / eigMinus β L + 1) ≤
      max |1 - η * eigPlus β L| |1 - η * eigMinus β L| ∧
    (max |1 - η * eigPlus β L| |1 - η * eigMinus β L| =
      1 - 2 / (eigPlus β L / eigMinus β L + 1) ↔ η = optConstStepsize β L) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  set a := eigMinus β L
  set b := eigPlus β L
  have ha : 0 < a := eigMinus_pos hL hβL
  have hab : a < b := eigMinus_lt_eigPlus hL hβL
  have hb : 0 < b := lt_trans ha hab
  have hrate : 1 - 2 / (b / a + 1) = (b - a) / (b + a) := by
    have hden : b + a ≠ 0 := by linarith
    field_simp [ha.ne', hden]
    ring
  rw [hrate]
  have hlb : (b - a) / (b + a) ≤ max |1 - η * b| |1 - η * a| := by
    set M := max |1 - η * b| |1 - η * a|
    have h1 : b * (1 - η * a) ≤ b * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_right _ _)) hb.le
    have h2 : a * -(1 - η * b) ≤ a * M :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_max_left _ _)) ha.le
    have hid : b - a = b * (1 - η * a) + a * -(1 - η * b) := by ring
    have hmul : b - a ≤ (b + a) * M := by linarith
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨hlb, ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩⟩
  · have hid : b - a = b * (1 - η * a) + a * -(1 - η * b) := by ring
    have h1 : b * (1 - η * a) ≤ b * ((b - a) / (b + a)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((le_max_right _ _).trans_eq hEq)) hb.le
    have h2 : a * -(1 - η * b) ≤ a * ((b - a) / (b + a)) :=
      mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans ((le_max_left _ _).trans_eq hEq)) ha.le
    have hsum : b * ((b - a) / (b + a)) + a * ((b - a) / (b + a)) = b - a := by
      field_simp [show b + a ≠ 0 by linarith]
    have heq1 : b * (1 - η * a) = b * ((b - a) / (b + a)) := by linarith
    have h1ma : 1 - η * a = (b - a) / (b + a) := mul_left_cancel₀ hb.ne' heq1
    have hηa : η * a = 2 * a / (b + a) := by
      have : 1 - (b - a) / (b + a) = 2 * a / (b + a) := by
        field_simp [show b + a ≠ 0 by linarith]; ring
      linarith
    exact mul_right_cancel₀ ha.ne' (by
      rw [hηa, optConstStepsize_def]; dsimp only [a, b]; field_simp [show b + a ≠ 0 by linarith])
  · subst hEq
    have hden : b + a ≠ 0 := by linarith
    have hplus : 1 - optConstStepsize β L * b = -((b - a) / (b + a)) := by
      rw [optConstStepsize_def]; change 1 - (2 / (b + a)) * b = -((b - a) / (b + a))
      field_simp [hden]; ring
    have hminus : 1 - optConstStepsize β L * a = (b - a) / (b + a) := by
      rw [optConstStepsize_def]; change 1 - (2 / (b + a)) * a = (b - a) / (b + a)
      field_simp [hden]; ring
    have hnn : 0 ≤ (b - a) / (b + a) := div_nonneg (sub_nonneg.mpr hab.le) (by linarith)
    change max |1 - optConstStepsize β L * b| |1 - optConstStepsize β L * a| = (b - a) / (b + a)
    rw [hplus, hminus, abs_neg, abs_of_nonneg hnn, max_self]

/-- Constant-schedule simplification `orderedMatProd (fun _ : Fin T ↦ M) = M ^ T`. -/
@[simp]
theorem orderedMatProd_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (T : ℕ) :
    orderedMatProd (fun _ : Fin T ↦ M) = M ^ T := by
  induction T with
  | zero => simp
  | succ T ih => rw [orderedMatProd_succ, ih, pow_succ']

/-- Constant-schedule simplification `deltaProd (fun _ : Fin T ↦ η) lam = (1 - η * lam) ^ T`. -/
theorem deltaProd_const (η lam : ℝ) (T : ℕ) :
    deltaProd (fun _ : Fin T ↦ η) lam = (1 - η * lam) ^ T := by
  simp

/-- Worst-case `T`-step contraction ratio of `(I - η M)^T` on the orthogonal complement of `ker(M)`.
-/
noncomputable def orthKerWorstRatio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β η : ℝ)
    (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n ⊕ Fin m → ℝ,
    v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
    r = euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) / euclidNorm v}

/-- Definitional expansion of `orthKerWorstRatio`. -/
theorem orthKerWorstRatio_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β η : ℝ) (T : ℕ) :
    orthKerWorstRatio A β η T =
      sSup {r : ℝ | ∃ v : Fin n ⊕ Fin m → ℝ,
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) / euclidNorm v} := rfl

private lemma orthKerWorstRatio_bddAbove {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : ℝ) (T : ℕ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := Finset.univ.sup' hne fun i ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
    ∀ r ∈ {r : ℝ | ∃ v : Fin n ⊕ Fin m → ℝ,
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) / euclidNorm v},
      r ≤ Real.sqrt (2 + 4 * gammaConst β μ) * ρ ^ T := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  set ρ : ℝ := Finset.univ.sup' hne fun i ↦
    max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
  rintro r ⟨v, hv_ne, hv_ker, rfl⟩
  have hv_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
    (vOrthKer_iff hm β hD (fun i ↦ lt_of_lt_of_le hμ (hσ i)) v).mp hv_ker
  have hbound := eq_gamma_upper_bound hm_pos hm hD hμ hσ hβ (fun _ : Fin T ↦ η) v hv_null
  rw [orderedMatProd_const] at hbound
  have hsup_eq : (Finset.univ.sup' hne fun i ↦
      max |deltaProd (fun _ : Fin T ↦ η) (eigPlus β (svdSigma hm D i))|
        |deltaProd (fun _ : Fin T ↦ η) (eigMinus β (svdSigma hm D i))|) ≤ ρ ^ T := by
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [deltaProd_const, deltaProd_const, abs_pow, abs_pow]
    have hmax_le : max |1 - η * eigPlus β (svdSigma hm D i)|
        |1 - η * eigMinus β (svdSigma hm D i)| ≤ ρ :=
      Finset.le_sup' (f := fun k : Fin m ↦
        max |1 - η * eigPlus β (svdSigma hm D k)| |1 - η * eigMinus β (svdSigma hm D k)|)
        (Finset.mem_univ i)
    exact max_le
      (pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans hmax_le) T)
      (pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans hmax_le) T)
  have hnorm_pos : 0 < euclidNorm v :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
  have hmul : euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) ≤
      Real.sqrt (2 + 4 * gammaConst β μ) * ρ ^ T * euclidNorm v :=
    hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup_eq (Real.sqrt_nonneg _)) (euclidNorm_nonneg v))
  exact (div_le_iff₀ hnorm_pos).mpr hmul

/-- Upper bound `orthKerWorstRatio A β η T ≤ √(2 + 4 γ(β, μ)) * ρ(A, η)^T`. -/
theorem orthKerWorstRatio_upper_bound {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : ℝ) (T : ℕ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := Finset.univ.sup' hne fun i ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
    orthKerWorstRatio A β η T ≤ Real.sqrt (2 + 4 * gammaConst β μ) * ρ ^ T := by
  dsimp only
  have hv0 := eigvecPlus_ne_zero hm β hD ⟨0, hm_pos⟩
  have hv_ker : ∀ w : Fin n ⊕ Fin m → ℝ,
      updateM A β *ᵥ w = 0 → w ⬝ᵥ eigvecPlus hm β D ⟨0, hm_pos⟩ = 0 :=
    (vOrthKer_iff hm β hD (fun i ↦ lt_of_lt_of_le hμ (hσ i)) _).mpr
      (eigvecPlus_orth_null hm β hD ⟨0, hm_pos⟩)
  exact csSup_le ⟨_, eigvecPlus hm β D ⟨0, hm_pos⟩, hv0, hv_ker, rfl⟩
    (orthKerWorstRatio_bddAbove hm_pos hm hD hμ hσ hβ η T)

/-- Lower bound `ρ(A, η)^T ≤ orthKerWorstRatio A β η T` realized on an active eigenvector of
`updateM A β`. -/
theorem orthKerWorstRatio_lower_bound {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : ℝ) (T : ℕ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := Finset.univ.sup' hne fun i ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
    ρ ^ T ≤ orthKerWorstRatio A β η T := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  set ρ : ℝ := Finset.univ.sup' hne fun i ↦
    max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦
    max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
  have hσi : 0 < svdSigma hm D i₀ := lt_of_lt_of_le hμ (hσ i₀)
  have hβi : 2 / svdSigma hm D i₀ < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i₀)) hβ
  have hbdd : BddAbove {r : ℝ | ∃ v : Fin n ⊕ Fin m → ℝ,
      v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
      r = euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) / euclidNorm v} :=
    ⟨Real.sqrt (2 + 4 * gammaConst β μ) * ρ ^ T,
      orthKerWorstRatio_bddAbove hm_pos hm hD hμ hσ hβ η T⟩
  rcases le_total |1 - η * eigPlus β (svdSigma hm D i₀)|
      |1 - η * eigMinus β (svdSigma hm D i₀)| with hle | hle
  · have hρ : ρ = |1 - η * eigMinus β (svdSigma hm D i₀)| := hi₀.trans (max_eq_right hle)
    have hv_ne := eigvecMinus_ne_zero hm β hD i₀
    have hv_ker : ∀ w : Fin n ⊕ Fin m → ℝ,
        updateM A β *ᵥ w = 0 → w ⬝ᵥ eigvecMinus hm β D i₀ = 0 :=
      (vOrthKer_iff hm β hD (fun i ↦ lt_of_lt_of_le hμ (hσ i)) _).mpr
        (eigvecMinus_orth_null hm β hD i₀)
    have hnorm_pos : 0 < euclidNorm (eigvecMinus hm β D i₀) :=
      lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
    have hact := orderedMatProd_sub_smul_updateM_mulVec_eigvecMinus hm hD (fun _ : Fin T ↦ η)
      hσi hβi.le
    rw [orderedMatProd_const, deltaProd_const] at hact
    have hratio : ρ ^ T =
        euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ eigvecMinus hm β D i₀) /
          euclidNorm (eigvecMinus hm β D i₀) := by
      rw [hact, euclidNorm_smul, abs_pow, mul_div_cancel_right₀ _ hnorm_pos.ne', hρ]
    exact hratio ▸ le_csSup hbdd ⟨eigvecMinus hm β D i₀, hv_ne, hv_ker, rfl⟩
  · have hρ : ρ = |1 - η * eigPlus β (svdSigma hm D i₀)| := hi₀.trans (max_eq_left hle)
    have hv_ne := eigvecPlus_ne_zero hm β hD i₀
    have hv_ker : ∀ w : Fin n ⊕ Fin m → ℝ,
        updateM A β *ᵥ w = 0 → w ⬝ᵥ eigvecPlus hm β D i₀ = 0 :=
      (vOrthKer_iff hm β hD (fun i ↦ lt_of_lt_of_le hμ (hσ i)) _).mpr
        (eigvecPlus_orth_null hm β hD i₀)
    have hnorm_pos : 0 < euclidNorm (eigvecPlus hm β D i₀) :=
      lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
    have hact := orderedMatProd_sub_smul_updateM_mulVec_eigvecPlus hm hD (fun _ : Fin T ↦ η)
      hσi hβi.le
    rw [orderedMatProd_const, deltaProd_const] at hact
    have hratio : ρ ^ T =
        euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ eigvecPlus hm β D i₀) /
          euclidNorm (eigvecPlus hm β D i₀) := by
      rw [hact, euclidNorm_smul, abs_pow, mul_div_cancel_right₀ _ hnorm_pos.ne', hρ]
    exact hratio ▸ le_csSup hbdd ⟨eigvecPlus hm β D i₀, hv_ne, hv_ker, rfl⟩

/-- Equivalence between `orthKerWorstRatio` and the worst-case distance-to-`eqKKTSet` ratio over
`z_init ∉ eqKKTSet c A b`. -/
theorem distWorstRatio_eq_orthKerWorstRatio {m n : ℕ} (hm : m ≤ n) {β μ : ℝ}
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hμ : 0 < μ) (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·)) (η : ℝ) (T : ℕ) :
    sSup {r : ℝ | ∃ z_init : (Fin n → ℝ) × (Fin m → ℝ),
        Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b ∧
        let zT := primalDualIterNoProj c A b β (fun _ ↦ η) z_init T
        r = euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) /
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)} =
      orthKerWorstRatio A β η T := by
  obtain ⟨z₀, hkkt₀⟩ := exists_isEqKKTSol_of_mem_range hb hc
  have hσ_pos : ∀ i : Fin m, 0 < svdSigma hm D i := fun i ↦ lt_of_lt_of_le hμ (hσ i)
  have hset_eq : {r : ℝ | ∃ z_init : (Fin n → ℝ) × (Fin m → ℝ),
      Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b ∧
      let zT := primalDualIterNoProj c A b β (fun _ ↦ η) z_init T
      r = euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) /
        euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)} =
      {r : ℝ | ∃ v : Fin n ⊕ Fin m → ℝ,
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) / euclidNorm v} := by
    ext r; constructor
    · rintro ⟨z_init, hz_not, rfl⟩
      set z_star := kktClosestProj D z₀ z_init
      set v := Sum.elim z_init.1 z_init.2 - Sum.elim z_star.1 z_star.2
      have hkkt_star : IsEqKKTSol c A b z_star.1 z_star.2 :=
        kktClosestProj_isEqKKTSol hm hD hkkt₀ z_init
      have hv_ne : v ≠ 0 := fun h0 ↦ hz_not (by
        have heq : Sum.elim z_init.1 z_init.2 = Sum.elim z_star.1 z_star.2 := sub_eq_zero.mp h0
        rw [heq]; exact sum_elim_mem_eqKKTSet_iff.mpr hkkt_star)
      have hv_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
        kktClosestProj_sub_orth_null hm hD z₀ z_init
      have hv_ker := (vOrthKer_iff hm β hD hσ_pos v).mpr hv_null
      have hdist0 : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) = euclidNorm v :=
        euclidDist_eqKKTSet_eq hm hD hσ_pos hkkt₀ z_init
      have hzT := @primalDualIterNoProj_sub_kkt m n c A b β (fun _ ↦ η)
        z_star.1 z_star.2 hkkt_star z_init T
      rw [orderedMatProd_const] at hzT
      have hzT_eq : Sum.elim (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).1
          (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).2 =
          ((1 - η • updateM A β) ^ T) *ᵥ v + Sum.elim z_star.1 z_star.2 :=
        eq_add_of_sub_eq hzT
      have hΓ_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ
          (((1 - η • updateM A β) ^ T) *ᵥ v) = 0 := by
        simpa only [orderedMatProd_const] using
          orderedMatProd_sub_smul_updateM_orth_null hm β hD (fun _ : Fin T ↦ η) hv_null
      have hdistT : euclidDist (Sum.elim (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).1
          (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).2) (eqKKTSet c A b) =
          euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) := by
        rw [hzT_eq]
        exact euclidDist_add_of_mem_eqKKTSet_of_orth_ker hm hD hσ_pos hkkt_star _ hΓ_null
      exact ⟨v, hv_ne, hv_ker, by rw [hdist0, hdistT]⟩
    · rintro ⟨v, hv_ne, hv_ker, rfl⟩
      have hv_null := (vOrthKer_iff hm β hD hσ_pos v).mp hv_ker
      set z_init : (Fin n → ℝ) × (Fin m → ℝ) := (z₀.1 + v ∘ Sum.inl, z₀.2 + v ∘ Sum.inr)
      have hsum : Sum.elim z_init.1 z_init.2 = v + Sum.elim z₀.1 z₀.2 := by
        ext (a | b') <;> simp [z_init, add_comm]
      have hdist0 : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) = euclidNorm v := by
        rw [hsum]; exact euclidDist_add_of_mem_eqKKTSet_of_orth_ker hm hD hσ_pos hkkt₀ v hv_null
      have hnorm_pos : 0 < euclidNorm v :=
        lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
      have hz_not : Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b := fun hmem ↦ by
        have h0 : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ≤ 0 := by
          simpa using euclidDist_le_of_mem (z := Sum.elim z_init.1 z_init.2) hmem
        linarith [hdist0, hnorm_pos]
      have hzT := @primalDualIterNoProj_sub_kkt m n c A b β (fun _ ↦ η) z₀.1 z₀.2 hkkt₀ z_init T
      rw [orderedMatProd_const, hsum, add_sub_cancel_right] at hzT
      have hzT_eq : Sum.elim (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).1
          (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).2 =
          ((1 - η • updateM A β) ^ T) *ᵥ v + Sum.elim z₀.1 z₀.2 :=
        eq_add_of_sub_eq hzT
      have hΓ_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ
          (((1 - η • updateM A β) ^ T) *ᵥ v) = 0 := by
        simpa only [orderedMatProd_const] using
          orderedMatProd_sub_smul_updateM_orth_null hm β hD (fun _ : Fin T ↦ η) hv_null
      have hdistT : euclidDist (Sum.elim (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).1
          (primalDualIterNoProj c A b β (fun _ ↦ η) z_init T).2) (eqKKTSet c A b) =
          euclidNorm (((1 - η • updateM A β) ^ T) *ᵥ v) := by
        rw [hzT_eq]
        exact euclidDist_add_of_mem_eqKKTSet_of_orth_ker hm hD hσ_pos hkkt₀ _ hΓ_null
      refine ⟨z_init, hz_not, ?_⟩
      dsimp only
      rw [hdist0, hdistT]
  rw [orthKerWorstRatio_def, hset_eq]

private lemma pos_max_abs_one_sub_eig {η a b : ℝ} (hab : a < b) :
    0 < max |1 - η * b| |1 - η * a| := by
  by_contra hle
  push Not at hle
  have h1 : 1 - η * b = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
  have h2 : 1 - η * a = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
  have hη : η ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have heq : b = a := mul_left_cancel₀ hη (by linarith)
  exact hab.ne heq.symm

private lemma tendsto_rpow_of_sandwich {f : ℕ → ℝ} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hlb : ∀ T : ℕ, ρ ^ T ≤ f T) (hub : ∀ T : ℕ, f T ≤ C * ρ ^ T) :
    Filter.Tendsto (fun T : ℕ ↦ (f T) ^ (1 / (T : ℝ))) Filter.atTop (nhds ρ) := by
  have hlo : ∀ᶠ T : ℕ in Filter.atTop, ρ ≤ (f T) ^ (1 / (T : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hrpow := Real.rpow_le_rpow (pow_nonneg hρ.le T) (hlb T) (div_nonneg zero_le_one hT_pos.le)
    have hid : (ρ ^ T) ^ (1 / (T : ℝ)) = ρ := by
      rw [← Real.rpow_natCast ρ T, ← Real.rpow_mul hρ.le, mul_one_div_cancel hT_pos.ne',
        Real.rpow_one]
    rwa [hid] at hrpow
  have hhi : ∀ᶠ T : ℕ in Filter.atTop, (f T) ^ (1 / (T : ℝ)) ≤ C ^ (1 / (T : ℝ)) * ρ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hnn : 0 ≤ f T := le_trans (pow_nonneg hρ.le T) (hlb T)
    have hrpow := Real.rpow_le_rpow hnn (hub T) (div_nonneg zero_le_one hT_pos.le)
    have hid : (C * ρ ^ T) ^ (1 / (T : ℝ)) = C ^ (1 / (T : ℝ)) * ρ := by
      rw [Real.mul_rpow hC.le (pow_nonneg hρ.le T), ← Real.rpow_natCast ρ T,
        ← Real.rpow_mul hρ.le, mul_one_div_cancel hT_pos.ne', Real.rpow_one]
    rwa [hid] at hrpow
  have hlim_C : Filter.Tendsto (fun T : ℕ ↦ C ^ (1 / (T : ℝ)) * ρ) Filter.atTop (nhds ρ) := by
    have h0 : Filter.Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hc : Filter.Tendsto (fun T : ℕ ↦ C ^ (1 / (T : ℝ))) Filter.atTop (nhds (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp h0
    simpa [Real.rpow_zero] using hc.mul_const ρ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_C hlo hhi

private lemma le_sup'_univ_apply {m : ℕ} (hm_pos : 1 ≤ m) (f : Fin m → ℝ) (i : Fin m) :
    f i ≤ Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ f :=
  Finset.le_sup' f (Finset.mem_univ i)

private lemma orthKerWorstRatio_rpow_tendsto_aux {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : ℝ) (ρ : ℝ)
    (hρ_eq : ρ = Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|)) :
    Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A β η T) ^ (1 / (T : ℝ)))
      Filter.atTop (nhds ρ) := by
  subst hρ_eq
  have hσ0_pos : 0 < svdSigma hm D ⟨0, hm_pos⟩ := lt_of_lt_of_le hμ (hσ ⟨0, hm_pos⟩)
  have hβ0 : 2 / svdSigma hm D ⟨0, hm_pos⟩ < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ ⟨0, hm_pos⟩)) hβ
  have hρ_pos : 0 < Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|) :=
    lt_of_lt_of_le (pos_max_abs_one_sub_eig (eigMinus_lt_eigPlus hσ0_pos hβ0))
      (le_sup'_univ_apply hm_pos (fun k : Fin m ↦
        max |1 - η * eigPlus β (svdSigma hm D k)| |1 - η * eigMinus β (svdSigma hm D k)|)
        ⟨0, hm_pos⟩)
  have hC_pos : 0 < Real.sqrt (2 + 4 * gammaConst β μ) :=
    Real.sqrt_pos.mpr (by linarith [gammaConst_pos hμ hβ])
  have hlb : ∀ T : ℕ,
      (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦
        max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|)) ^ T ≤
      orthKerWorstRatio A β η T :=
    fun T ↦ orthKerWorstRatio_lower_bound hm_pos hm hD hμ hσ hβ η T
  have hub : ∀ T : ℕ,
      orthKerWorstRatio A β η T ≤
        Real.sqrt (2 + 4 * gammaConst β μ) *
          (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦
            max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|)) ^
            T :=
    fun T ↦ orthKerWorstRatio_upper_bound hm_pos hm hD hμ hσ hβ η T
  exact tendsto_rpow_of_sandwich hC_pos hρ_pos hlb hub

/-- `1 / T`-normalized asymptotic convergence: `(orthKerWorstRatio A β η T) ^ (1 / T) → ρ(A, η)`
as `T → ∞`. -/
theorem orthKerWorstRatio_rpow_tendsto {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ : ℝ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hμ : 0 < μ)
    (hσ : ∀ i : Fin m, μ ≤ svdSigma hm D i) (hβ : 2 / μ < β) (η : ℝ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := Finset.univ.sup' hne fun i ↦
      max |1 - η * eigPlus β (svdSigma hm D i)| |1 - η * eigMinus β (svdSigma hm D i)|
    Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A β η T) ^ (1 / (T : ℝ)))
      Filter.atTop (nhds ρ) :=
  orthKerWorstRatio_rpow_tendsto_aux hm_pos hm hD hμ hσ hβ η _ rfl

/-- Rectangular diagonal `m × n` matrix with constant singular value `σ` along the main diagonal.
-/
def rectDiagMatrix {m n : ℕ} (σ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then σ else 0

/-- Definitional expansion of `rectDiagMatrix`. -/
theorem rectDiagMatrix_def {m n : ℕ} (σ : ℝ) :
    rectDiagMatrix (m := m) (n := n) σ =
      Matrix.of fun i j ↦ if i.1 = j.1 then σ else 0 := rfl

/-- Entrywise evaluation of `rectDiagMatrix`. -/
@[simp, grind =]
theorem rectDiagMatrix_apply {m n : ℕ} (σ : ℝ) (i : Fin m) (j : Fin n) :
    rectDiagMatrix (m := m) (n := n) σ i j = if i.1 = j.1 then σ else 0 := rfl

/-- Canonical full SVD for `rectDiagMatrix σ` (`m ≤ n`, `0 ≤ σ`). -/
def rectDiagFullSVD (m n : ℕ) (σ : ℝ) : Matrix.FullSVD m n := ⟨1, fun _ ↦ σ, 1⟩

/-- Every singular value of `rectDiagFullSVD m n σ` equals `σ`. -/
@[grind =]
theorem svdSigma_rectDiagFullSVD {m n : ℕ} (hm : m ≤ n) (σ : ℝ) (i : Fin m) :
    svdSigma hm (rectDiagFullSVD m n σ) i = σ := rfl

/-- `rectDiagFullSVD m n σ` is a valid full SVD of `rectDiagMatrix σ` when `0 ≤ σ`. -/
theorem isFullSVD_rectDiagFullSVD {m n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    (rectDiagFullSVD m n σ).IsFullSVD (rectDiagMatrix (m := m) (n := n) σ) := by
  refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ hσ, antitone_const, ?_⟩
  rw [Matrix.FullSVD.eval_def, rectDiagFullSVD, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]
  ext i j; simp [rectDiagMatrix, Matrix.FullSVD.sigmaMatrix_apply]

/-- Singular values of `rectDiagMatrix σ` all equal `σ` when `0 ≤ σ`. -/
theorem singularValues_rectDiagMatrix {m n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin (min m n)) :
    (Matrix.toEuclideanLin (rectDiagMatrix (m := m) (n := n) σ)).singularValues i = σ :=
  ((isFullSVD_rectDiagFullSVD hσ).singularValues_eq i).symm

/-- Asymptotic worst-case `1 / T`-normalized contraction rate over all `m × n` matrices `A` whose
singular values lie in `[μ, L]`. -/
noncomputable def asympWorstRate (m n : ℕ) (β μ L η : ℝ) : ℝ :=
  sSup {ρ : ℝ | ∃ A : Matrix (Fin m) (Fin n) ℝ,
    (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
    Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A β η T) ^ (1 / (T : ℝ)))
      Filter.atTop (nhds ρ)}

/-- Definitional expansion of `asympWorstRate`. -/
theorem asympWorstRate_def (m n : ℕ) (β μ L η : ℝ) :
    asympWorstRate m n β μ L η =
      sSup {ρ : ℝ | ∃ A : Matrix (Fin m) (Fin n) ℝ,
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A β η T) ^ (1 / (T : ℝ)))
          Filter.atTop (nhds ρ)} := rfl

private lemma abs_one_sub_mul_le_endpoints {a b x η : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |1 - η * x| ≤ max |1 - η * b| |1 - η * a| := by
  have h1 : min (1 - η * b) (1 - η * a) ≤ 1 - η * x := by
    rcases le_total 0 η with hη | hη
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have h2 : 1 - η * x ≤ max (1 - η * b) (1 - η * a) := by
    rcases le_total 0 η with hη | hη
    · exact (by nlinarith : 1 - η * x ≤ 1 - η * a).trans (le_max_right _ _)
    · exact (by nlinarith : 1 - η * x ≤ 1 - η * b).trans (le_max_left _ _)
  rw [abs_le]
  constructor
  · have hneg : -max |1 - η * b| |1 - η * a| ≤ min (1 - η * b) (1 - η * a) :=
      le_min (by linarith [neg_abs_le (1 - η * b), le_max_left |1 - η * b| |1 - η * a|])
        (by linarith [neg_abs_le (1 - η * a), le_max_right |1 - η * b| |1 - η * a|])
    linarith
  · have hpos : max (1 - η * b) (1 - η * a) ≤ max |1 - η * b| |1 - η * a| :=
      max_le ((le_abs_self _).trans (le_max_left _ _)) ((le_abs_self _).trans (le_max_right _ _))
    linarith

/-- Exact evaluation `asympWorstRate m n β μ L η = max |1 - η * eigPlus β L| |1 - η * eigMinus β L|`
for any `1 ≤ m ≤ n`, `0 < μ ≤ L`, and `2 / μ < β`. -/
theorem asympWorstRate_eq {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hβ : 2 / μ < β) (η : ℝ) :
    asympWorstRate m n β μ L η = max |1 - η * eigPlus β L| |1 - η * eigMinus β L| := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  set M_L := max |1 - η * eigPlus β L| |1 - η * eigMinus β L|
  let A_L : Matrix (Fin m) (Fin n) ℝ := rectDiagMatrix L
  let D_L : Matrix.FullSVD m n := rectDiagFullSVD m n L
  have hD_L : D_L.IsFullSVD A_L := isFullSVD_rectDiagFullSVD hL.le
  have hσ_L : ∀ i : Fin m, μ ≤ svdSigma hm D_L i := fun i ↦ by
    simpa [svdSigma_def, D_L, rectDiagFullSVD] using hμL
  have hAL_sing : ∀ i : Fin (min m n),
      (Matrix.toEuclideanLin A_L).singularValues i ∈ Set.Icc μ L := fun i ↦ by
    rw [singularValues_rectDiagMatrix hL.le i]; exact ⟨hμL, le_rfl⟩
  have hρL_eq : (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m ↦
      max |1 - η * eigPlus β (svdSigma hm D_L i)| |1 - η * eigMinus β (svdSigma hm D_L i)|) =
      M_L := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · simp only [svdSigma_def, D_L, rectDiagFullSVD]; exact le_rfl
    · have hle : M_L ≤ Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m ↦
          max |1 - η * eigPlus β (svdSigma hm D_L i)|
            |1 - η * eigMinus β (svdSigma hm D_L i)| :=
        Finset.le_sup' (f := fun i : Fin m ↦
          max |1 - η * eigPlus β (svdSigma hm D_L i)| |1 - η * eigMinus β (svdSigma hm D_L i)|)
          (Finset.mem_univ ⟨0, hm_pos⟩)
      exact hle
  have hlim_L : Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A_L β η T) ^ (1 / (T : ℝ)))
      Filter.atTop (nhds M_L) := by
    rw [← hρL_eq]
    exact orthKerWorstRatio_rpow_tendsto hm_pos hm hD_L hμ hσ_L hβ η
  have hupper : ∀ ρ ∈ {ρ : ℝ | ∃ A : Matrix (Fin m) (Fin n) ℝ,
      (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
      Filter.Tendsto (fun T : ℕ ↦ (orthKerWorstRatio A β η T) ^ (1 / (T : ℝ)))
        Filter.atTop (nhds ρ)}, ρ ≤ M_L := by
    rintro ρ ⟨A, hA_sing, hA_lim⟩
    obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
    have hσA : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L := fun i ↦ by
      rw [svdSigma_def, hD.singularValues_eq]; exact hA_sing _
    have hlim_A := orthKerWorstRatio_rpow_tendsto hm_pos hm hD hμ (fun i ↦ (hσA i).1) hβ η
    rw [tendsto_nhds_unique hA_lim hlim_A]
    refine Finset.sup'_le ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_
    have hσi : 0 < svdSigma hm D i := lt_of_lt_of_le hμ (hσA i).1
    have hβi : 2 / svdSigma hm D i < β :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσA i).1) hβ
    have hm_le := eigMinus_le_of_mem_Icc hμ hβ (hσA i)
    have hp_le := eigPlus_le_of_mem_Icc hμ hβ (hσA i)
    have hpm := (eigMinus_lt_eigPlus hσi hβi).le
    exact max_le (abs_one_sub_mul_le_endpoints (hm_le.trans hpm) hp_le)
      (abs_one_sub_mul_le_endpoints hm_le (hpm.trans hp_le))
  exact le_antisymm (csSup_le ⟨M_L, A_L, hAL_sing, hlim_L⟩ hupper)
    (le_csSup ⟨M_L, hupper⟩ ⟨A_L, hAL_sing, hlim_L⟩)

/-- Repaired asymptotic minimax optimality of `optConstStepsize β L = 2 / (β L^2)`:
for `1 ≤ m ≤ n`, `0 < μ ≤ L`, and `2 / μ < β`, `asympWorstRate m n β μ L η ≥ 1 - 2 / (κ_max + 1)`
for every `η : ℝ`, with equality iff `η = optConstStepsize β L`. -/
theorem prop_constant_lower_bound_part_i {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) :
    optConstStepsize β L = 2 / (β * L ^ 2) ∧
    (∀ η : ℝ, 1 - 2 / (eigPlus β L / eigMinus β L + 1) ≤ asympWorstRate m n β μ L η) ∧
    (∀ η : ℝ, asympWorstRate m n β μ L η = 1 - 2 / (eigPlus β L / eigMinus β L + 1) ↔
      η = optConstStepsize β L) ∧
    (⨅ η : ℝ, asympWorstRate m n β μ L η) = 1 - 2 / (eigPlus β L / eigMinus β L + 1) := by
  have h1 : ∀ η : ℝ, 1 - 2 / (eigPlus β L / eigMinus β L + 1) ≤ asympWorstRate m n β μ L η :=
    fun η ↦ by
      rw [asympWorstRate_eq hm_pos hm hμ hμL hβ η]
      exact (max_abs_one_sub_eig_ge hμ hμL hβ η).1
  have h2 : ∀ η : ℝ, asympWorstRate m n β μ L η = 1 - 2 / (eigPlus β L / eigMinus β L + 1) ↔
      η = optConstStepsize β L := fun η ↦ by
    rw [asympWorstRate_eq hm_pos hm hμ hμL hβ η]; exact (max_abs_one_sub_eig_ge hμ hμL hβ η).2
  have hinf : (⨅ η : ℝ, asympWorstRate m n β μ L η) =
      1 - 2 / (eigPlus β L / eigMinus β L + 1) := by
    refine le_antisymm ?_ (le_ciInf h1)
    have hbdd : BddBelow (Set.range fun η ↦ asympWorstRate m n β μ L η) :=
      ⟨1 - 2 / (eigPlus β L / eigMinus β L + 1), Set.forall_mem_range.mpr h1⟩
    exact (ciInf_le hbdd (optConstStepsize β L)).trans_eq ((h2 (optConstStepsize β L)).mpr rfl)
  exact ⟨optConstStepsize_eq β L, h1, h2, hinf⟩

/-- Finite-horizon constant-stepsize lower bound for any `1 ≤ m ≤ n`, `D.IsFullSVD A` with
`svdSigma hm D i ∈ [μ, L]`, `2 / μ < β`, `b ∈ range A`, `c ∈ range Aᵀ`: there exists `z_init ∉ Z^*`
achieving exact decay `(1 - optConstStepsize β L * λ₋(β, σ₁))^T` and hence the `condNumberM` lower
bound `(1 - 2 / (κ(M) + 1))^T` for all `T : ℕ`. -/
theorem prop_constant_lower_bound_part_ii {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·)) :
    ∃ z_init : (Fin n → ℝ) × (Fin m → ℝ),
      Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b ∧
      ∀ T : ℕ,
        let zT := primalDualIterNoProj c A b β (fun _ ↦ optConstStepsize β L) z_init T
        euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) =
          (1 - optConstStepsize β L * eigMinus β (svdSigma hm D ⟨0, hm_pos⟩)) ^ T *
            euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ∧
        (1 - 2 / (condNumberM β hm_pos hm D + 1)) ^ T *
            euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ≤
          euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) := by
  obtain ⟨z₀, hkkt₀⟩ := exists_isEqKKTSol_of_mem_range hb hc
  set i0 : Fin m := ⟨0, hm_pos⟩
  set σ₀ := svdSigma hm D i0
  have hσ_pos : ∀ i : Fin m, 0 < svdSigma hm D i := fun i ↦ lt_of_lt_of_le hμ (hσ i).1
  have hσ0_pos : 0 < σ₀ := hσ_pos i0
  have hβ0 : 2 / σ₀ < β :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ (hσ i0).1) hβ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβpos : 0 < β := lt_of_lt_of_le (div_pos two_pos hμ) hβ.le
  set z_init : (Fin n → ℝ) × (Fin m → ℝ) :=
    (z₀.1 + vCol hm D i0, z₀.2 - (eigMinus β σ₀)⁻¹ • (A *ᵥ vCol hm D i0))
  obtain ⟨hsum, hdist0, hnorm_pos, hnot⟩ :=
    euclidDist_eqKKTSet_add_eigvecMinus hm β hD hσ_pos hkkt₀ i0
  refine ⟨z_init, hnot, fun T ↦ ?_⟩
  dsimp only
  set zT := primalDualIterNoProj c A b β (fun _ ↦ optConstStepsize β L) z_init T
  have hzT_sub := @primalDualIterNoProj_sub_kkt m n c A b β
    (fun _ ↦ optConstStepsize β L) z₀.1 z₀.2 hkkt₀ z_init T
  rw [orderedMatProd_const, hsum, add_sub_cancel_left] at hzT_sub
  have heig := orderedMatProd_sub_smul_updateM_mulVec_eigvecMinus hm hD
    (fun _ : Fin T ↦ optConstStepsize β L) hσ0_pos hβ0.le
  rw [orderedMatProd_const, deltaProd_const] at heig
  rw [heig] at hzT_sub
  set cT : ℝ := (1 - optConstStepsize β L * eigMinus β σ₀) ^ T
  have hzT_eq : Sum.elim zT.1 zT.2 = cT • eigvecMinus hm β D i0 + Sum.elim z₀.1 z₀.2 :=
    eq_add_of_sub_eq hzT_sub
  have horth_cT : ∀ j : Fin (n - m),
      (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ (cT • eigvecMinus hm β D i0) = 0 := fun j ↦ by
    rw [dotProduct_smul, eigvecMinus_orth_null hm β hD i0 j, smul_zero]
  have hdistT : euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) =
      |cT| * euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) := by
    rw [hzT_eq, euclidDist_add_of_mem_eqKKTSet_of_orth_ker hm hD hσ_pos hkkt₀ _ horth_cT,
      euclidNorm_smul, hdist0]
  have hdisc0 : 0 < Real.sqrt (β ^ 2 * σ₀ ^ 4 - 4 * σ₀ ^ 2) := by
    rw [Real.sqrt_pos]
    have h2 : 2 < β * σ₀ := (div_lt_iff₀ hσ0_pos).mp hβ0
    have h4 : 4 < β ^ 2 * σ₀ ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hσ0_pos]
  have hm0_lt : eigMinus β σ₀ < β * σ₀ ^ 2 / 2 := by
    rw [eigMinus_def]; linarith
  have hstep_pos : 0 ≤ 1 - optConstStepsize β L * eigMinus β σ₀ := by
    rw [optConstStepsize_eq]
    have hσ0_sq : σ₀ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hσ0_pos.le (hσ i0).2 2
    have h1 : 2 * eigMinus β σ₀ < β * L ^ 2 := by nlinarith
    have hden : 0 < β * L ^ 2 := mul_pos hβpos (sq_pos_of_pos hL)
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hden]
    exact h1.le
  have hExact : euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) =
      (1 - optConstStepsize β L * eigMinus β σ₀) ^ T *
        euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) := by
    rwa [abs_of_nonneg (pow_nonneg hstep_pos T)] at hdistT
  refine ⟨hExact, ?_⟩
  rw [hExact]
  have hm0_pos : 0 < eigMinus β σ₀ := eigMinus_pos hσ0_pos hβ0
  have hkap_gt : 1 < condNumberM β hm_pos hm D := one_lt_condNumberM hm_pos hm D hμ (hσ i0).1 hβ
  have hbase_nn : 0 ≤ 1 - 2 / (condNumberM β hm_pos hm D + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hbase_le : 1 - 2 / (condNumberM β hm_pos hm D + 1) ≤
      1 - optConstStepsize β L * eigMinus β σ₀ := by
    have hcond_eq : 2 / (condNumberM β hm_pos hm D + 1) =
        2 * eigMinus β σ₀ / (β * σ₀ ^ 2) := by
      rw [condNumberM_def]
      change 2 / (eigPlus β σ₀ / eigMinus β σ₀ + 1) = 2 * eigMinus β σ₀ / (β * σ₀ ^ 2)
      have hsum := eigPlus_add_eigMinus β σ₀
      have hden : eigPlus β σ₀ + eigMinus β σ₀ ≠ 0 := by
        linarith [eigPlus_pos hσ0_pos hβ0, hm0_pos]
      field_simp [hm0_pos.ne', hden]
      linarith [hsum]
    rw [hcond_eq, optConstStepsize_eq, div_mul_eq_mul_div]
    have hden1 : 0 < β * σ₀ ^ 2 := mul_pos hβpos (sq_pos_of_pos hσ0_pos)
    have hden_le : β * σ₀ ^ 2 ≤ β * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0_pos.le (hσ i0).2 2) hβpos.le
    linarith [div_le_div_of_nonneg_left (mul_nonneg zero_le_two hm0_pos.le) hden1 hden_le]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nn hbase_le T)
    (hdist0 ▸ hnorm_pos.le)

/-- Exact worst-case lower bound (repaired) when `svdSigma hm D ⟨0, hm_pos⟩ = L`. -/
theorem prop_constant_lower_bound_worst_case {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD A) (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hσ0 : svdSigma hm D ⟨0, hm_pos⟩ = L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·)) :
    ∃ z_init : (Fin n → ℝ) × (Fin m → ℝ),
      Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b ∧
      ∀ T : ℕ,
        let zT := primalDualIterNoProj c A b β (fun _ ↦ optConstStepsize β L) z_init T
        euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) =
          (1 - 2 / (eigPlus β L / eigMinus β L + 1)) ^ T *
            euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) := by
  obtain ⟨z_init, hnot, hT⟩ :=
    prop_constant_lower_bound_part_ii hm_pos hm hμ hμL hβ hD hσ hb hc
  refine ⟨z_init, hnot, fun T ↦ ?_⟩
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  have hmL_pos : 0 < eigMinus β L := eigMinus_pos hL hβL
  have hden : eigPlus β L + eigMinus β L ≠ 0 := by linarith [eigPlus_pos hL hβL, hmL_pos]
  have heq : optConstStepsize β L * eigMinus β L =
      2 / (eigPlus β L / eigMinus β L + 1) := by
    rw [optConstStepsize_def]; field_simp [hmL_pos.ne', hden]
  simpa only [hσ0, heq] using (hT T).1

/-- Complete repaired asymptotic and finite-horizon lower bound for constant stepsizes. -/
theorem prop_constant_lower_bound {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) :
    optConstStepsize β L = 2 / (β * L ^ 2) ∧
    (∀ η : ℝ, 1 - 2 / (eigPlus β L / eigMinus β L + 1) ≤ asympWorstRate m n β μ L η) ∧
    (∀ η : ℝ, asympWorstRate m n β μ L η = 1 - 2 / (eigPlus β L / eigMinus β L + 1) ↔
      η = optConstStepsize β L) ∧
    (∀ {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
      {D : Matrix.FullSVD m n},
      D.IsFullSVD A → (∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L) →
      b ∈ Set.range (A *ᵥ ·) → c ∈ Set.range (Aᵀ *ᵥ ·) →
      ∃ z_init : (Fin n → ℝ) × (Fin m → ℝ),
        Sum.elim z_init.1 z_init.2 ∉ eqKKTSet c A b ∧
        ∀ T : ℕ,
          let zT := primalDualIterNoProj c A b β (fun _ ↦ optConstStepsize β L) z_init T
          euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) =
            (1 - optConstStepsize β L * eigMinus β (svdSigma hm D ⟨0, hm_pos⟩)) ^ T *
              euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ∧
          (1 - 2 / (condNumberM β hm_pos hm D + 1)) ^ T *
              euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ≤
            euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b)) := by
  obtain ⟨hopt, h1, h2, _⟩ := prop_constant_lower_bound_part_i hm_pos hm hμ hμL hβ
  exact ⟨hopt, h1, h2, fun hD hσ hb hc ↦
    prop_constant_lower_bound_part_ii hm_pos hm hμ hμL hβ hD hσ hb hc⟩

end ConstantStepsizeLowerBound

end Papers.arxiv_2412_21068
