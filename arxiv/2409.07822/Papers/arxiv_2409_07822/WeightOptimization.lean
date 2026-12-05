module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Leandros
   Tassiulas, "Over-the-Air Federated Learning via Weighted Aggregation", arXiv:2409.07822 (v1),
   https://arxiv.org/abs/2409.07822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_07822/README.md.
-/

public import Papers.arxiv_2409_07822.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Aggregation Weight Optimization for WAFeL

Section V (*Aggregation Weight Selection*) of `arXiv:2409.07822v1`: positivity of cost/dual
matrices, Theorem 3 (`optimalAlpha`, `optimalCost_eq`, `optimalCost_wafelErrorTerm_eq`),
diagonal `τ = 1` case, Loewner monotonicity in `Hᵀ * H`, corrected Lagrangian duals
(`alg1DualObj`, `alg2DualObj`), derivative/supergradient, KKT sufficiency, and initializations.

## Source correspondence (`arXiv_WAFeL.tex`)
* `\eqref{alak_obj}`, `\eqref{uselessmse}`, `\eqref{specialcase}`:
  `optimalAlpha`, `optimalLagrangeMult`, `sum_optimalAlpha_eq_one`, `optimalAlpha_kkt`,
  `optimalAlpha_isMin`, `optimalAlpha_unique`, `optimalCost_eq`, `optimalCost_wafelErrorTerm_eq`,
  `optimalCost_zero_linear`, `optimalCost_tau_one`, `optimalCost_tau_one_diagonal`.
* Remark 10 after `\eqref{specialcase}`: `optimalCost_antitone_loewner`,
  `optimalCost_antitone_smul_channel`.
* Sections V.A–V.B, Algorithms 1–2: `alg1Matrix`, `alg2Matrix`, `dualAlpha`, `alg1DualObj`,
  `alg2DualObj`, `alg1_inner_isMin`, `alg1_weak_duality`, `alg1_kkt_sufficient`,
  `alg1DualObj_hasDerivAt`, `alg2_inner_isMin`, `alg2_weak_duality`, `alg2_kkt_sufficient`,
  `alg2DualObj_hasDerivAt`, `alg1_init_eq`, `alg2_init_eq`, `alg1Step`, `alg2Step`,
  `alg1Step_kkt_sufficient`, `alg2Step_kkt_sufficient`, `alg1Step_approx_suboptimal`,
  `alg2Step_approx_suboptimal`.
## Formalization notes
`\eqref{dual1}`, `\eqref{g1}`, `\eqref{g2}` omit `- λ * th_i`; `\eqref{specialcase}` RHS requires
diagonal `Hᵀ * H`; Remark 10 requires Loewner increase in `Hᵀ * H`. See `README.md`.
-/

noncomputable section
open scoped Matrix Topology
open Filter Set

namespace Papers.arxiv_2409_07822
public section

/-! ### Positive definiteness of MSE, cost, and dual matrices -/

private theorem dotProduct_mulVec_comm {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ}
    (hG : G.IsHermitian) (u v : Fin K → ℝ) : u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
  have hs : Gᵀ = G := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

private theorem mulVec_inv_mulVec {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef)
    (v : Fin K → ℝ) : G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit), Matrix.one_mulVec]

/-- Positive definiteness of `I_K + snr • (Hᵀ * H)` whenever `0 ≤ snr`. -/
theorem one_add_snr_channel_posDef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h)ᵀ * channelMatrix h)).PosDef :=
  Matrix.PosDef.one.add_posSemidef <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (channelMatrix h)).smul hsnr

/-- Positive semidefiniteness of `mseMatrix` when `0 < snr`. -/
theorem mseMatrix_posSemidef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    (σ : Fin K → ℝ) : (mseMatrix h snr σ).PosSemidef :=
  mseMatrix_def h snr σ ▸ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
      (one_add_snr_channel_posDef h hsnr.le).inv.posSemidef.conjTranspose_mul_mul_same
        (Matrix.diagonal σ)

/-- Positive definiteness of `mseMatrix` when `0 < snr` and every `σ k ≠ 0`. -/
theorem mseMatrix_posDef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr) {σ : Fin K → ℝ}
    (hσ : ∀ k : Fin K, σ k ≠ 0) : (mseMatrix h snr σ).PosDef :=
  mseMatrix_def h snr σ ▸ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
      (one_add_snr_channel_posDef h hsnr.le).inv.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit <| Matrix.isUnit_diagonal.mpr <|
          Pi.isUnit_iff.mpr fun k ↦ isUnit_iff_ne_zero.mpr (hσ k))

/-- Positive definiteness of `diag(invBatchVec B)` when every `0 < B k`. -/
theorem diagonal_invBatchVec_posDef {K : ℕ} {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) :
    (Matrix.diagonal (invBatchVec B)).PosDef :=
  Matrix.PosDef.diagonal fun k ↦ invBatchVec_apply B k ▸ inv_pos.mpr (Nat.cast_pos.mpr (hB k))

/-- Positive definiteness of `costMatrix` under `0 < snr`, `0 < B`, and nondegeneracy. -/
theorem costMatrix_posDef {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ)
    (σ : Fin K → ℝ) (η σg : ℝ) (τ : ℕ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k)
    (hcase : (0 < η ∧ σg ≠ 0 ∧ 0 < τ) ∨ (0 < s ∧ ∀ k : Fin K, σ k ≠ 0)) :
    (costMatrix s snr h σ η σg τ B).PosDef := by
  rw [costMatrix_def]
  rcases hcase with ⟨hη, hσg, hτ⟩ | ⟨hs, hσ⟩
  · exact Matrix.PosDef.posSemidef_add
      ((mseMatrix_posSemidef h hsnr σ).smul (Nat.cast_nonneg (α := ℝ) s))
      ((diagonal_invBatchVec_posDef hB).smul
        (mul_pos (mul_pos (sq_pos_of_pos hη) (sq_pos_of_ne_zero hσg)) (Nat.cast_pos.mpr hτ)))
  · exact ((mseMatrix_posDef h hsnr hσ).smul (Nat.cast_pos.mpr hs : (0 : ℝ) < s)).add_posSemidef
      ((Matrix.PosSemidef.diagonal fun k ↦
        invBatchVec_apply B k ▸ inv_nonneg.mpr (Nat.cast_nonneg _)).smul (by positivity))

/-- Dual matrix `G_{1,t}(λ) = mseMatrix + λ • diag(b_s)` for MSE minimization. -/
def alg1Matrix {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ) (lam : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := mseMatrix h snr σ + lam • Matrix.diagonal (invBatchVec B)
/-- Definitional equation for `alg1Matrix`. -/
theorem alg1Matrix_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (lam : ℝ) : alg1Matrix h snr σ B lam =
      mseMatrix h snr σ + lam • Matrix.diagonal (invBatchVec B) := by rfl
/-- Positive definiteness of `alg1Matrix` for `0 < snr`, `∀ k, 0 < B k`, and `0 < lam`. -/
theorem alg1Matrix_posDef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr) (σ : Fin K → ℝ)
    {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) {lam : ℝ} (hlam : 0 < lam) :
    (alg1Matrix h snr σ B lam).PosDef :=
  alg1Matrix_def h snr σ B lam ▸ Matrix.PosDef.posSemidef_add
    (mseMatrix_posSemidef h hsnr σ) ((diagonal_invBatchVec_posDef hB).smul hlam)
/-- Positive definiteness of `alg1Matrix` at `λ = 0` when `0 < snr` and `∀ k, σ k ≠ 0`. -/
theorem alg1Matrix_zero_posDef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr) {σ : Fin K → ℝ}
    (hσ : ∀ k : Fin K, σ k ≠ 0) (B : Fin K → ℕ) : (alg1Matrix h snr σ B 0).PosDef := by
  rw [alg1Matrix_def, zero_smul, add_zero]; exact mseMatrix_posDef h hsnr hσ

/-- Dual matrix `G_{2,t}(λ) = diag(b_s) + λ • mseMatrix` for mismatch minimization. -/
def alg2Matrix {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ) (lam : ℝ) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (invBatchVec B) + lam • mseMatrix h snr σ
/-- Definitional equation for `alg2Matrix`. -/
theorem alg2Matrix_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (lam : ℝ) : alg2Matrix h snr σ B lam =
      Matrix.diagonal (invBatchVec B) + lam • mseMatrix h snr σ := by rfl
/-- Positive definiteness of `alg2Matrix` for `0 < snr`, `∀ k, 0 < B k`, and `0 ≤ lam`. -/
theorem alg2Matrix_posDef {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr) (σ : Fin K → ℝ)
    {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) {lam : ℝ} (hlam : 0 ≤ lam) :
    (alg2Matrix h snr σ B lam).PosDef :=
  alg2Matrix_def h snr σ B lam ▸ (diagonal_invBatchVec_posDef hB).add_posSemidef
    ((mseMatrix_posSemidef h hsnr σ).smul hlam)

/-! ### Closed-form optimal aggregation weights -/

/-- All-ones vector in `Fin K → ℝ`. -/
def onesK (K : ℕ) : Fin K → ℝ := fun _ ↦ 1
/-- Definitional equation for `onesK`. -/
theorem onesK_def (K : ℕ) : onesK K = fun _ ↦ (1 : ℝ) := by rfl
/-- Entrywise evaluation of `onesK`. -/
@[simp] theorem onesK_apply (K : ℕ) (k : Fin K) : onesK K k = 1 := by rfl
/-- Dot product with `onesK K` on the left equals the sum of coordinates. -/
theorem onesK_dotProduct {K : ℕ} (α : Fin K → ℝ) : onesK K ⬝ᵥ α = ∑ k : Fin K, α k := by
  simp [dotProduct, onesK_apply]
/-- Closed-form optimal weight vector solving `min_{1ᵀ α = 1} αᵀ G α + αᵀ c`. -/
def optimalAlpha {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) : Fin K → ℝ :=
  G⁻¹ *ᵥ (((1 + (1 / 2 : ℝ) * (onesK K ⬝ᵥ (G⁻¹ *ᵥ c))) /
    (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))) • onesK K - (1 / 2 : ℝ) • c)
/-- Definitional equation for `optimalAlpha`. -/
theorem optimalAlpha_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) :
    optimalAlpha G c = G⁻¹ *ᵥ (((1 + (1 / 2 : ℝ) * (onesK K ⬝ᵥ (G⁻¹ *ᵥ c))) /
      (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))) • onesK K - (1 / 2 : ℝ) • c) := by rfl
/-- KKT multiplier `ξ` associated with the constraint `1ᵀ α = 1`. -/
def optimalLagrangeMult {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) : ℝ :=
  (-2 - onesK K ⬝ᵥ (G⁻¹ *ᵥ c)) / (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))
/-- Definitional equation for `optimalLagrangeMult`. -/
theorem optimalLagrangeMult_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (c : Fin K → ℝ) :
    optimalLagrangeMult G c =
      (-2 - onesK K ⬝ᵥ (G⁻¹ *ᵥ c)) / (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K)) := by rfl

section OptimalQuad
variable {K : ℕ} [NeZero K] {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef)
include hG

/-- Strict positivity of `1ᵀ G⁻¹ 1` when `K ≠ 0` and `G` is positive definite. -/
theorem onesK_dot_inv_mulVec_onesK_pos : 0 < onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K) := by
  simpa [star_trivial] using hG.inv.dotProduct_mulVec_pos
    fun h0 ↦ by have h := congrFun h0 0; simp [onesK_apply] at h
/-- The optimal weight vector `optimalAlpha G c` satisfies `∑ k, α k = 1`. -/
theorem sum_optimalAlpha_eq_one (c : Fin K → ℝ) : ∑ k : Fin K, optimalAlpha G c k = 1 := by
  have hd := (onesK_dot_inv_mulVec_onesK_pos hG).ne'
  rw [← onesK_dotProduct, optimalAlpha_def, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]; field_simp [hd]; ring
/-- First-order KKT stationarity equation `2 G α* + c + ξ 1 = 0`. -/
theorem optimalAlpha_kkt (c : Fin K → ℝ) :
    (2 : ℝ) • (G *ᵥ optimalAlpha G c) + c + optimalLagrangeMult G c • onesK K = 0 := by
  have hd := (onesK_dot_inv_mulVec_onesK_pos hG).ne'
  rw [optimalAlpha_def, optimalLagrangeMult_def, mulVec_inv_mulVec hG]; ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, onesK_apply]
  field_simp [hd]; ring
/-- Exact quadratic excess `(αᵀ G α + αᵀ c) - (α*ᵀ G α* + α*ᵀ c) = (α - α*)ᵀ G (α - α*)`. -/
theorem quad_cost_sub_optimalAlpha (c : Fin K → ℝ) {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) :
    (α ⬝ᵥ (G *ᵥ α) + α ⬝ᵥ c) -
        (optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c) =
      (α - optimalAlpha G c) ⬝ᵥ (G *ᵥ (α - optimalAlpha G c)) := by
  set αs := optimalAlpha G c; set δ := α - αs
  have hsum : onesK K ⬝ᵥ δ = 0 := by
    rw [onesK_dotProduct]; simp only [δ, Pi.sub_apply, Finset.sum_sub_distrib, hα,
      show ∑ k, αs k = 1 from sum_optimalAlpha_eq_one hG c, sub_self]
  have hlin : δ ⬝ᵥ ((2 : ℝ) • (G *ᵥ αs) + c) = 0 := by
    rw [eq_neg_of_add_eq_zero_left (optimalAlpha_kkt hG c), dotProduct_neg, dotProduct_smul,
      smul_eq_mul, dotProduct_comm, hsum, mul_zero, neg_zero]
  rw [show α = αs + δ by ext k; simp [δ], Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    add_dotProduct, add_dotProduct, dotProduct_mulVec_comm hG.isHermitian αs δ]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hlin; linarith
/-- Global optimality of `optimalAlpha` over all vectors `α` satisfying `∑ k, α k = 1`. -/
theorem optimalAlpha_isMin (c : Fin K → ℝ) {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) :
    optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c ≤
      α ⬝ᵥ (G *ᵥ α) + α ⬝ᵥ c := by
  linarith [quad_cost_sub_optimalAlpha hG c hα, show 0 ≤ (α - optimalAlpha G c) ⬝ᵥ
    (G *ᵥ (α - optimalAlpha G c)) by simpa [star_trivial] using
      hG.posSemidef.dotProduct_mulVec_nonneg (α - optimalAlpha G c)]
/-- Uniqueness of `optimalAlpha` as the global minimizer over `∑ k, α k = 1`. -/
theorem optimalAlpha_unique (c : Fin K → ℝ) {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) :
    α ⬝ᵥ (G *ᵥ α) + α ⬝ᵥ c =
        optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c ↔
      α = optimalAlpha G c := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpos : 0 < (α - optimalAlpha G c) ⬝ᵥ (G *ᵥ (α - optimalAlpha G c)) := by
    simpa [star_trivial] using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith [quad_cost_sub_optimalAlpha hG c hα]
/-- Closed-form optimal quadratic-plus-linear cost value. -/
theorem optimalCost_eq (c : Fin K → ℝ) :
    optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c =
      (1 + (1 / 2 : ℝ) * (onesK K ⬝ᵥ (G⁻¹ *ᵥ c))) ^ 2 / (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K)) -
        (1 / 4 : ℝ) * (c ⬝ᵥ (G⁻¹ *ᵥ c)) := by
  set d := onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K); set b := onesK K ⬝ᵥ (G⁻¹ *ᵥ c)
  set r := (1 + (1 / 2 : ℝ) * b) / d; have hd := (onesK_dot_inv_mulVec_onesK_pos hG).ne'
  rw [show optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c =
      r * (optimalAlpha G c ⬝ᵥ onesK K) + (1 / 2 : ℝ) * (optimalAlpha G c ⬝ᵥ c) by
    rw [show G *ᵥ optimalAlpha G c = r • onesK K - (1 / 2 : ℝ) • c by
      rw [optimalAlpha_def, mulVec_inv_mulVec hG], dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring,
    dotProduct_comm (optimalAlpha G c) (onesK K), onesK_dotProduct, sum_optimalAlpha_eq_one hG c,
    show optimalAlpha G c ⬝ᵥ c = r * b - (1 / 2 : ℝ) * (c ⬝ᵥ (G⁻¹ *ᵥ c)) by
      rw [dotProduct_comm, optimalAlpha_def, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, dotProduct_mulVec_comm hG.inv.isHermitian c (onesK K)]]
  simp only [r]; field_simp [hd]; ring
/-- Optimal quadratic cost specialization when `c = 0`. -/
theorem optimalCost_zero_linear :
    optimalAlpha G 0 ⬝ᵥ (G *ᵥ optimalAlpha G 0) = (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ := by
  simpa [one_div] using optimalCost_eq hG 0
end OptimalQuad

/-- At `τ = 1`, `costLinear` vanishes identically. -/
theorem costLinear_tau_one {K : ℕ} (L η σg : ℝ) (B : Fin K → ℕ) :
    costLinear L η 1 σg B = 0 := by rw [costLinear_def]; norm_num
/-- Closed-form optimal per-round aggregation error term `wafelErrorTerm` at `optimalAlpha`. -/
theorem optimalCost_wafelErrorTerm_eq {K : ℕ} [NeZero K] (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ : Fin K → ℝ) (L η σg : ℝ) (τ : ℕ) {B : Fin K → ℕ}
    (hB : ∀ k : Fin K, 0 < B k)
    (hcase : (0 < η ∧ σg ≠ 0 ∧ 0 < τ) ∨ (0 < s ∧ ∀ k : Fin K, σ k ≠ 0)) :
    let G := costMatrix s snr h σ η σg τ B; let c := costLinear L η τ σg B
    wafelErrorTerm L η τ σg B (optMSE s snr h σ (optimalAlpha G c)) (optimalAlpha G c) =
      (1 + (1 / 2 : ℝ) * (onesK K ⬝ᵥ (G⁻¹ *ᵥ c))) ^ 2 / (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K)) -
        (1 / 4 : ℝ) * (c ⬝ᵥ (G⁻¹ *ᵥ c)) := by
  intro G c; rw [← quad_cost_eq_wafelErrorTerm]
  exact optimalCost_eq (costMatrix_posDef s hsnr h σ η σg τ hB hcase) c
/-- At `τ = 1`, the optimal aggregation error term equals `(1ᵀ G_t⁻¹ 1)⁻¹`. -/
theorem optimalCost_tau_one {K : ℕ} [NeZero K] (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ : Fin K → ℝ) (L η σg : ℝ) {B : Fin K → ℕ}
    (hB : ∀ k : Fin K, 0 < B k) (hcase : (0 < η ∧ σg ≠ 0) ∨ (0 < s ∧ ∀ k : Fin K, σ k ≠ 0)) :
    let G := costMatrix s snr h σ η σg 1 B; let c := costLinear L η 1 σg B
    wafelErrorTerm L η 1 σg B (optMSE s snr h σ (optimalAlpha G c)) (optimalAlpha G c) =
      (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ := by
  intro G c; rw [← quad_cost_eq_wafelErrorTerm]; dsimp only [c]
  rw [costLinear_tau_one, dotProduct_zero, add_zero]
  exact optimalCost_zero_linear (costMatrix_posDef s hsnr h σ η σg 1 hB
    (hcase.elim (fun h1 ↦ Or.inl ⟨h1.1, h1.2, Nat.one_pos⟩) Or.inr))

private theorem diagonal_inv_of_ne_zero {K : ℕ} {d : Fin K → ℝ} (hd : ∀ k : Fin K, d k ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  apply Matrix.inv_eq_right_inv; ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

/-- Diagonal-channel specialization of the `τ = 1` optimal aggregation cost formula. -/
theorem optimalCost_tau_one_diagonal {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ : Fin K → ℝ) (η σg : ℝ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k)
    (hcase : (0 < η ∧ σg ≠ 0) ∨ (0 < s ∧ ∀ k : Fin K, σ k ≠ 0)) (v : Fin K → ℝ)
    (hdiag : (channelMatrix h)ᵀ * channelMatrix h = Matrix.diagonal (fun k ↦ v k ^ 2)) :
    let G := costMatrix s snr h σ η σg 1 B
    (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ = (∑ k : Fin K,
      ((s : ℝ) * σ k ^ 2 * (1 + snr * v k ^ 2)⁻¹ + η ^ 2 * σg ^ 2 / (B k : ℝ))⁻¹)⁻¹ := by
  intro G; let d : Fin K → ℝ := fun k ↦
    (s : ℝ) * σ k ^ 2 * (1 + snr * v k ^ 2)⁻¹ + η ^ 2 * σg ^ 2 / (B k : ℝ)
  have hAinv : ((1 : Matrix (Fin K) (Fin K) ℝ) +
      snr • ((channelMatrix h)ᵀ * channelMatrix h))⁻¹ =
      Matrix.diagonal (fun k ↦ (1 + snr * v k ^ 2)⁻¹) := by
    rw [show (1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h)ᵀ * channelMatrix h) =
        Matrix.diagonal (fun k ↦ 1 + snr * v k ^ 2) by
      rw [hdiag]; ext i j; by_cases hij : i = j <;> simp [hij]]
    exact diagonal_inv_of_ne_zero fun k ↦ by linarith [mul_nonneg hsnr.le (sq_nonneg (v k))]
  have hGdiag : G = Matrix.diagonal d := by
    simp only [G]; rw [costMatrix_def, mseMatrix_def, hAinv]; ext i j
    by_cases hij : i = j
    · subst hij; simp [d, invBatchVec_apply, div_eq_mul_inv]; ring
    · simp [hij]
  have hG := costMatrix_posDef s hsnr h σ η σg 1 hB
    (hcase.elim (fun h1 ↦ Or.inl ⟨h1.1, h1.2, Nat.one_pos⟩) Or.inr)
  rw [show costMatrix s snr h σ η σg 1 B = G from rfl, hGdiag, Matrix.posDef_diagonal_iff] at hG
  rw [hGdiag, diagonal_inv_of_ne_zero (fun k ↦ (hG k).ne'), onesK_dotProduct]
  simp [Matrix.mulVec_diagonal, onesK_apply, d]

/-! ### Loewner monotonicity of the optimal aggregation cost -/

/-- Loewner order reversal for matrix inversion: `A ≼ B` implies `B⁻¹ ≼ A⁻¹`. -/
theorem posSemidef_inv_sub_inv_of_posSemidef {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.inv.isHermitian.sub hB.inv.isHermitian)
    fun x ↦ ?_
  set u := A⁻¹ *ᵥ x; set v := B⁻¹ *ᵥ x; have hAu := mulVec_inv_mulVec hA x
  have hid : (u - v) ⬝ᵥ (A *ᵥ (u - v)) + v ⬝ᵥ ((B - A) *ᵥ v) = x ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ x) := by
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.sub_mulVec, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_sub, dotProduct_sub, hAu, mulVec_inv_mulVec hB x,
      dotProduct_mulVec_comm hA.isHermitian u v, hAu, dotProduct_comm v x]
    linarith [show v ⬝ᵥ (A *ᵥ u) = v ⬝ᵥ x from hAu ▸ rfl, dotProduct_comm u x]
  simpa [star_trivial] using hid ▸ add_nonneg
    (by simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (u - v))
    (by simpa [star_trivial] using hBA.dotProduct_mulVec_nonneg v)
/-- Loewner monotonicity of `costMatrix` with respect to `Hᵀ * H`. -/
theorem costMatrix_sub_posSemidef_of_channel_le {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    (h₁ h₂ : Fin K → ℂ) (σ : Fin K → ℝ) (η σg : ℝ) (τ : ℕ) (B : Fin K → ℕ)
    (hle : ((channelMatrix h₂)ᵀ * channelMatrix h₂ -
      (channelMatrix h₁)ᵀ * channelMatrix h₁).PosSemidef) :
    (costMatrix s snr h₁ σ η σg τ B - costMatrix s snr h₂ σ η σg τ B).PosSemidef := by
  set A₁ := (1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h₁)ᵀ * channelMatrix h₁)
  set A₂ := (1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h₂)ᵀ * channelMatrix h₂)
  have hinv := posSemidef_inv_sub_inv_of_posSemidef (one_add_snr_channel_posDef h₁ hsnr)
    (one_add_snr_channel_posDef h₂ hsnr) (by
      rw [show A₂ - A₁ = snr • ((channelMatrix h₂)ᵀ * channelMatrix h₂ -
          (channelMatrix h₁)ᵀ * channelMatrix h₁) by simp only [A₁, A₂, smul_sub]; abel]
      exact hle.smul hsnr)
  rw [show costMatrix s snr h₁ σ η σg τ B - costMatrix s snr h₂ σ η σg τ B =
      (s : ℝ) • ((Matrix.diagonal σ)ᴴ * (A₁⁻¹ - A₂⁻¹) * Matrix.diagonal σ) by
    simp only [costMatrix_def, mseMatrix_def, A₁, A₂,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose, Matrix.mul_sub,
      Matrix.sub_mul, smul_sub]; abel]
  exact (hinv.conjTranspose_mul_mul_same (Matrix.diagonal σ)).smul (Nat.cast_nonneg s)
/-- Loewner monotonicity of the optimal aggregation cost in `Hᵀ * H`. -/
theorem optimalCost_antitone_loewner {K : ℕ} [NeZero K] (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    {h₁ h₂ : Fin K → ℂ} (σ : Fin K → ℝ) (η σg : ℝ) (τ : ℕ) {B : Fin K → ℕ}
    (hle : ((channelMatrix h₂)ᵀ * channelMatrix h₂ -
      (channelMatrix h₁)ᵀ * channelMatrix h₁).PosSemidef) (c : Fin K → ℝ)
    (hG₁ : (costMatrix s snr h₁ σ η σg τ B).PosDef)
    (hG₂ : (costMatrix s snr h₂ σ η σg τ B).PosDef) :
    let G₁ := costMatrix s snr h₁ σ η σg τ B; let G₂ := costMatrix s snr h₂ σ η σg τ B
    optimalAlpha G₂ c ⬝ᵥ (G₂ *ᵥ optimalAlpha G₂ c) + optimalAlpha G₂ c ⬝ᵥ c ≤
      optimalAlpha G₁ c ⬝ᵥ (G₁ *ᵥ optimalAlpha G₁ c) + optimalAlpha G₁ c ⬝ᵥ c := by
  intro G₁ G₂; have hmin₂ := optimalAlpha_isMin hG₂ c (sum_optimalAlpha_eq_one hG₁ c)
  have hquad : 0 ≤ optimalAlpha G₁ c ⬝ᵥ ((G₁ - G₂) *ᵥ optimalAlpha G₁ c) := by
    simpa [star_trivial] using (costMatrix_sub_posSemidef_of_channel_le s hsnr.le h₁ h₂ σ η σg τ B
      hle).dotProduct_mulVec_nonneg (optimalAlpha G₁ c)
  rw [Matrix.sub_mulVec, dotProduct_sub] at hquad; linarith
/-- Scalar channel amplification `h₂ = r • h₁` with `1 ≤ ‖r‖` decreases the optimal cost. -/
theorem optimalCost_antitone_smul_channel {K : ℕ} [NeZero K] (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h₁ : Fin K → ℂ) {r : ℂ} (hr : 1 ≤ ‖r‖) (σ : Fin K → ℝ) (η σg : ℝ) (τ : ℕ)
    {B : Fin K → ℕ} (c : Fin K → ℝ) (hG₁ : (costMatrix s snr h₁ σ η σg τ B).PosDef)
    (hG₂ : (costMatrix s snr (fun k ↦ r * h₁ k) σ η σg τ B).PosDef) :
    let h₂ := fun k ↦ r * h₁ k; let G₁ := costMatrix s snr h₁ σ η σg τ B
    let G₂ := costMatrix s snr h₂ σ η σg τ B
    optimalAlpha G₂ c ⬝ᵥ (G₂ *ᵥ optimalAlpha G₂ c) + optimalAlpha G₂ c ⬝ᵥ c ≤
      optimalAlpha G₁ c ⬝ᵥ (G₁ *ᵥ optimalAlpha G₁ c) + optimalAlpha G₁ c ⬝ᵥ c := by
  have hscale : (channelMatrix (fun k ↦ r * h₁ k))ᵀ * channelMatrix (fun k ↦ r * h₁ k) =
      (‖r‖ ^ 2) • ((channelMatrix h₁)ᵀ * channelMatrix h₁) := by
    ext j k; simp only [Matrix.smul_apply, smul_eq_mul, channelMatrix_transpose_mul_apply,
      Complex.mul_re, Complex.mul_im]
    rw [← show r.re ^ 2 + r.im ^ 2 = ‖r‖ ^ 2 by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq r]; ring
  have hht : ((channelMatrix h₁)ᵀ * channelMatrix h₁).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (channelMatrix h₁)
  have hle : ((channelMatrix (fun k ↦ r * h₁ k))ᵀ * channelMatrix (fun k ↦ r * h₁ k) -
      (channelMatrix h₁)ᵀ * channelMatrix h₁).PosSemidef := by
    rw [hscale, show ∀ M : Matrix (Fin K) (Fin K) ℝ, ‖r‖ ^ 2 • M - M = (‖r‖ ^ 2 - 1) • M by
      intro M; rw [sub_smul, one_smul]]
    exact hht.smul (by nlinarith [norm_nonneg r])
  exact optimalCost_antitone_loewner s hsnr σ η σg τ hle c hG₁ hG₂

/-! ### Lagrangian duals, derivative, KKT sufficiency, and initializations -/

/-- Dual-optimal weight vector `G⁻¹ 1 / (1ᵀ G⁻¹ 1)`. -/
def dualAlpha {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) : Fin K → ℝ :=
  (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ • (G⁻¹ *ᵥ onesK K)
/-- Definitional equation for `dualAlpha`. -/
theorem dualAlpha_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) :
    dualAlpha G = (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ • (G⁻¹ *ᵥ onesK K) := by rfl
/-- `optimalAlpha G 0` equals `dualAlpha G`. -/
theorem optimalAlpha_zero_eq_dualAlpha {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) :
    optimalAlpha G 0 = dualAlpha G := by
  rw [optimalAlpha_def, dualAlpha_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero,
    smul_zero, sub_zero, div_eq_inv_mul, mul_one, Matrix.mulVec_smul]
/-- `dualAlpha G` sums to `1` when `K ≠ 0` and `G` is positive definite. -/
theorem sum_dualAlpha_eq_one {K : ℕ} [NeZero K] {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef) :
    ∑ k : Fin K, dualAlpha G k = 1 :=
  optimalAlpha_zero_eq_dualAlpha G ▸ sum_optimalAlpha_eq_one hG 0
/-- Quadratic value attained by `dualAlpha G`. -/
theorem dualAlpha_quad_eq {K : ℕ} [NeZero K] {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef) :
    dualAlpha G ⬝ᵥ (G *ᵥ dualAlpha G) = (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ :=
  optimalAlpha_zero_eq_dualAlpha G ▸ optimalCost_zero_linear hG
/-- `dualAlpha G` minimizes `α ↦ αᵀ G α` over `∑ k, α k = 1`. -/
theorem dualAlpha_isMin {K : ℕ} [NeZero K] {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef)
    {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) :
    (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ ≤ α ⬝ᵥ (G *ᵥ α) := by
  rw [← dualAlpha_quad_eq hG, ← optimalAlpha_zero_eq_dualAlpha]
  simpa only [dotProduct_zero, add_zero] using optimalAlpha_isMin hG 0 hα
/-- Uniqueness of `dualAlpha G` as the minimizer of `α ↦ αᵀ G α` over `∑ k, α k = 1`. -/
theorem dualAlpha_unique {K : ℕ} [NeZero K] {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef)
    {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) :
    α ⬝ᵥ (G *ᵥ α) = (onesK K ⬝ᵥ (G⁻¹ *ᵥ onesK K))⁻¹ ↔ α = dualAlpha G := by
  rw [← dualAlpha_quad_eq hG, ← optimalAlpha_zero_eq_dualAlpha]
  simpa only [dotProduct_zero, add_zero] using optimalAlpha_unique hG 0 hα

/-- Lagrangian `L(λ, α) = αᵀ M α + λ (αᵀ Q α - th)`. -/
def quadLagrangian {K : ℕ} (M Q : Matrix (Fin K) (Fin K) ℝ) (th lam : ℝ) (α : Fin K → ℝ) : ℝ :=
  α ⬝ᵥ (M *ᵥ α) + lam * (α ⬝ᵥ (Q *ᵥ α) - th)
/-- Definitional equation for `quadLagrangian`. -/
theorem quadLagrangian_def {K : ℕ} (M Q : Matrix (Fin K) (Fin K) ℝ) (th lam : ℝ) (α : Fin K → ℝ) :
    quadLagrangian M Q th lam α = α ⬝ᵥ (M *ᵥ α) + lam * (α ⬝ᵥ (Q *ᵥ α) - th) := by rfl
/-- Lagrangian dual objective `g(λ) = (1ᵀ (M + λ Q)⁻¹ 1)⁻¹ - λ th`. -/
def quadDualObj {K : ℕ} (M Q : Matrix (Fin K) (Fin K) ℝ) (th lam : ℝ) : ℝ :=
  (onesK K ⬝ᵥ ((M + lam • Q)⁻¹ *ᵥ onesK K))⁻¹ - lam * th
/-- Definitional equation for `quadDualObj`. -/
theorem quadDualObj_def {K : ℕ} (M Q : Matrix (Fin K) (Fin K) ℝ) (th lam : ℝ) :
    quadDualObj M Q th lam = (onesK K ⬝ᵥ ((M + lam • Q)⁻¹ *ᵥ onesK K))⁻¹ - lam * th := by rfl
/-- Lagrangian dual objective `g₁(λ)` for MSE minimization under a mismatch threshold. -/
def alg1DualObj {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th1 lam : ℝ) : ℝ := (onesK K ⬝ᵥ ((alg1Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ - lam * th1
/-- Definitional equation for `alg1DualObj`. -/
theorem alg1DualObj_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th1 lam : ℝ) : alg1DualObj h snr σ B th1 lam =
      (onesK K ⬝ᵥ ((alg1Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ - lam * th1 := by rfl
/-- Lagrangian dual objective `g₂(λ)` for mismatch minimization under an MSE threshold. -/
def alg2DualObj {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th2 lam : ℝ) : ℝ := (onesK K ⬝ᵥ ((alg2Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ - lam * th2
/-- Definitional equation for `alg2DualObj`. -/
theorem alg2DualObj_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th2 lam : ℝ) : alg2DualObj h snr σ B th2 lam =
      (onesK K ⬝ᵥ ((alg2Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ - lam * th2 := by rfl

private theorem quadLagrangian_eq {K : ℕ} (M Q : Matrix (Fin K) (Fin K) ℝ) (th lam : ℝ)
    (α : Fin K → ℝ) : quadLagrangian M Q th lam α = α ⬝ᵥ ((M + lam • Q) *ᵥ α) - lam * th := by
  rw [quadLagrangian_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]; ring

/-- Inner minimization for `quadDualObj` over `∑ k, α k = 1`. -/
theorem quadDualObj_inner_isMin {K : ℕ} [NeZero K] {M Q : Matrix (Fin K) (Fin K) ℝ}
    (th : ℝ) {lam : ℝ} (hG : (M + lam • Q).PosDef) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) :
    quadDualObj M Q th lam ≤ quadLagrangian M Q th lam α ∧
      quadLagrangian M Q th lam (dualAlpha (M + lam • Q)) = quadDualObj M Q th lam :=
  ⟨by rw [quadDualObj_def, quadLagrangian_eq]; exact sub_le_sub_right (dualAlpha_isMin hG hα) _,
   by rw [quadLagrangian_eq, quadDualObj_def, dualAlpha_quad_eq hG]⟩
/-- Weak duality for `quadDualObj`. -/
theorem quadDualObj_weak_duality {K : ℕ} [NeZero K] {M Q : Matrix (Fin K) (Fin K) ℝ}
    (th : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hG : (M + lam • Q).PosDef)
    {α : Fin K → ℝ} (hα : ∑ k : Fin K, α k = 1) (hfeas : α ⬝ᵥ (Q *ᵥ α) ≤ th) :
    quadDualObj M Q th lam ≤ α ⬝ᵥ (M *ᵥ α) := by
  have hmin := (quadDualObj_inner_isMin th hG hα).1; rw [quadLagrangian_def] at hmin
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hfeas)]
/-- KKT sufficiency for `quadDualObj` (feasibility, zero duality gap, and global optimality). -/
theorem quadDualObj_kkt_sufficient {K : ℕ} [NeZero K] {M Q : Matrix (Fin K) (Fin K) ℝ}
    (th : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hG : (M + lam • Q).PosDef) :
    let αs := dualAlpha (M + lam • Q)
    αs ⬝ᵥ (Q *ᵥ αs) ≤ th → lam * (αs ⬝ᵥ (Q *ᵥ αs) - th) = 0 →
      αs ⬝ᵥ (Q *ᵥ αs) ≤ th ∧ quadDualObj M Q th lam = αs ⬝ᵥ (M *ᵥ αs) ∧
        ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 → α ⬝ᵥ (Q *ᵥ α) ≤ th →
          αs ⬝ᵥ (M *ᵥ αs) ≤ α ⬝ᵥ (M *ᵥ α) := by
  intro αs hfeas hcs
  have hdual : quadDualObj M Q th lam = αs ⬝ᵥ (M *ᵥ αs) := by
    have heq := (quadDualObj_inner_isMin th hG (sum_dualAlpha_eq_one hG)).2
    rw [quadLagrangian_def, hcs, add_zero] at heq; exact heq.symm
  exact ⟨hfeas, hdual, fun α hα hαfeas ↦ hdual ▸ quadDualObj_weak_duality th hlam hG hα hαfeas⟩
/-- Approximate KKT suboptimality for `quadDualObj`: primal feasibility plus
`|lam * (αᵀ Q α - th)| ≤ eps` guarantees `eps`-suboptimality for the constrained problem. -/
theorem quadDualObj_approx_suboptimal {K : ℕ} [NeZero K] {M Q : Matrix (Fin K) (Fin K) ℝ}
    (th eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hG : (M + lam • Q).PosDef) :
    let αs := dualAlpha (M + lam • Q)
    αs ⬝ᵥ (Q *ᵥ αs) ≤ th → |lam * (αs ⬝ᵥ (Q *ᵥ αs) - th)| ≤ eps →
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 → α ⬝ᵥ (Q *ᵥ α) ≤ th →
        αs ⬝ᵥ (M *ᵥ αs) ≤ α ⬝ᵥ (M *ᵥ α) + eps := by
  intro αs _ hterm α hα hαfeas
  have hweak := quadDualObj_weak_duality th hlam hG hα hαfeas
  have heq := (quadDualObj_inner_isMin th hG (sum_dualAlpha_eq_one hG)).2
  rw [quadLagrangian_def] at heq
  have hneg : -(lam * (αs ⬝ᵥ (Q *ᵥ αs) - th)) ≤ eps :=
    (neg_le_abs _).trans hterm
  linarith [heq, hweak, hneg]
/-- Supergradient inequality: `α(λ)ᵀ Q α(λ) - th` is a supergradient of `quadDualObj`. -/
theorem quadDualObj_supergrad_le {K : ℕ} [NeZero K] (M Q : Matrix (Fin K) (Fin K) ℝ)
    (th lam lam' : ℝ) (hG : (M + lam • Q).PosDef) (hG' : (M + lam' • Q).PosDef) :
    quadDualObj M Q th lam' ≤ quadDualObj M Q th lam + (lam' - lam) *
      (dualAlpha (M + lam • Q) ⬝ᵥ (Q *ᵥ dualAlpha (M + lam • Q)) - th) := by
  have hmin' := (quadDualObj_inner_isMin th hG' (sum_dualAlpha_eq_one hG)).1
  have heq := (quadDualObj_inner_isMin th hG (sum_dualAlpha_eq_one hG)).2
  rw [quadLagrangian_def] at hmin' heq; linarith
/-- Continuity of `t ↦ dualAlpha (M + t • Q)` at any `lam` where `(M + lam • Q).PosDef`. -/
theorem dualAlpha_continuousAt {K : ℕ} [NeZero K] (M Q : Matrix (Fin K) (Fin K) ℝ) {lam : ℝ}
    (hG : (M + lam • Q).PosDef) : ContinuousAt (fun t : ℝ ↦ dualAlpha (M + t • Q)) lam := by
  have hinv : ContinuousAt (fun t : ℝ ↦ (M + t • Q)⁻¹) lam :=
    (continuousAt_matrix_inv (M + lam • Q) (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG.det_pos.ne')).comp
        (f := fun t : ℝ ↦ M + t • Q)
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have hvec : ContinuousAt (fun t : ℝ ↦ (M + t • Q)⁻¹ *ᵥ onesK K) lam :=
    (Continuous.matrix_mulVec continuous_id (continuous_const (y := onesK K))).continuousAt.comp
      hinv
  exact (((Continuous.dotProduct (continuous_const (y := onesK K))
    continuous_id).continuousAt.comp hvec).inv₀
      (onesK_dot_inv_mulVec_onesK_pos hG).ne').smul hvec
/-- Exact derivative of `quadDualObj` whenever `M + t • Q` stays positive definite on `(a, b)`. -/
theorem quadDualObj_hasDerivAt {K : ℕ} [NeZero K] (M Q : Matrix (Fin K) (Fin K) ℝ) (th : ℝ)
    {lam a b : ℝ} (hla : a < lam) (hlb : lam < b)
    (hpos : ∀ t ∈ Set.Ioo a b, (M + t • Q).PosDef) :
    HasDerivAt (quadDualObj M Q th)
      (dualAlpha (M + lam • Q) ⬝ᵥ (Q *ᵥ dualAlpha (M + lam • Q)) - th) lam := by
  have hG := hpos lam ⟨hla, hlb⟩; have hIoo := Ioo_mem_nhds hla hlb
  have hd : ContinuousAt
      (fun t ↦ dualAlpha (M + t • Q) ⬝ᵥ (Q *ᵥ dualAlpha (M + t • Q)) - th) lam := by
    have hα := dualAlpha_continuousAt M Q hG
    exact ((Continuous.dotProduct continuous_fst continuous_snd).continuousAt.comp
      (hα.prodMk ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt.comp
        hα))).sub continuousAt_const
  set sg := quadDualObj_supergrad_le M Q th; rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hd.tendsto.mono_left nhdsWithin_le_nhds) ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hd.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht hlt
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hlt)]; linarith [sg lam t hG (hpos t ht)]
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht hlt
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hlt)]; linarith [sg t lam (hpos t ht) hG]
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht hgt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)]; linarith [sg t lam (hpos t ht) hG]
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht hgt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)]; linarith [sg lam t hG (hpos t ht)]

section AlgDuals
variable {K : ℕ} [NeZero K] (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr) (σ : Fin K → ℝ)
  {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k)
include hsnr hB

/-- Inner minimization for the MSE-minimization dual problem. -/
theorem alg1_inner_isMin {lam : ℝ} (hlam : 0 < lam) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) : (onesK K ⬝ᵥ ((alg1Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ ≤
      α ⬝ᵥ (alg1Matrix h snr σ B lam *ᵥ α) :=
  dualAlpha_isMin (alg1Matrix_posDef h hsnr σ hB hlam) hα
/-- Weak duality for MSE minimization under a batch-mismatch threshold `th1`. -/
theorem alg1_weak_duality (th1 : ℝ) {lam : ℝ} (hlam : 0 < lam) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) (hfeas : α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ≤ th1) :
    alg1DualObj h snr σ B th1 lam ≤ α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) :=
  quadDualObj_weak_duality th1 hlam.le (alg1Matrix_posDef h hsnr σ hB hlam) hα hfeas
/-- KKT sufficiency for MSE minimization under a batch-mismatch threshold `th1`. -/
theorem alg1_kkt_sufficient (th1 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let α1 := dualAlpha (alg1Matrix h snr σ B lam); let Q := Matrix.diagonal (invBatchVec B)
    α1 ⬝ᵥ (Q *ᵥ α1) ≤ th1 → lam * (α1 ⬝ᵥ (Q *ᵥ α1) - th1) = 0 → α1 ⬝ᵥ (Q *ᵥ α1) ≤ th1 ∧
      alg1DualObj h snr σ B th1 lam = α1 ⬝ᵥ (mseMatrix h snr σ *ᵥ α1) ∧
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 → α ⬝ᵥ (Q *ᵥ α) ≤ th1 →
        α1 ⬝ᵥ (mseMatrix h snr σ *ᵥ α1) ≤ α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) :=
  fun hfeas hcs ↦
    quadDualObj_kkt_sufficient th1 hlam.le (alg1Matrix_posDef h hsnr σ hB hlam) hfeas hcs
/-- Exact derivative / supergradient direction of `alg1DualObj` for `0 < lam`. -/
theorem alg1DualObj_hasDerivAt (th1 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (alg1DualObj h snr σ B th1) (dualAlpha (alg1Matrix h snr σ B lam) ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ dualAlpha (alg1Matrix h snr σ B lam)) - th1) lam :=
  quadDualObj_hasDerivAt (mseMatrix h snr σ) (Matrix.diagonal (invBatchVec B)) th1 hlam
    (lt_add_one lam) fun _ ht ↦ alg1Matrix_posDef h hsnr σ hB ht.1

/-- Inner minimization for the mismatch-minimization dual problem. -/
theorem alg2_inner_isMin {lam : ℝ} (hlam : 0 ≤ lam) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) : (onesK K ⬝ᵥ ((alg2Matrix h snr σ B lam)⁻¹ *ᵥ onesK K))⁻¹ ≤
      α ⬝ᵥ (alg2Matrix h snr σ B lam *ᵥ α) :=
  dualAlpha_isMin (alg2Matrix_posDef h hsnr σ hB hlam) hα
/-- Weak duality for mismatch minimization under an MSE threshold `th2`. -/
theorem alg2_weak_duality (th2 : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {α : Fin K → ℝ}
    (hα : ∑ k : Fin K, α k = 1) (hfeas : α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) ≤ th2) :
    alg2DualObj h snr σ B th2 lam ≤ α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) :=
  quadDualObj_weak_duality th2 hlam (alg2Matrix_posDef h hsnr σ hB hlam) hα hfeas
/-- KKT sufficiency for mismatch minimization under an MSE threshold `th2`. -/
theorem alg2_kkt_sufficient (th2 : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let α2 := dualAlpha (alg2Matrix h snr σ B lam); let M := mseMatrix h snr σ
    let Q := Matrix.diagonal (invBatchVec B)
    α2 ⬝ᵥ (M *ᵥ α2) ≤ th2 → lam * (α2 ⬝ᵥ (M *ᵥ α2) - th2) = 0 →
      α2 ⬝ᵥ (M *ᵥ α2) ≤ th2 ∧ alg2DualObj h snr σ B th2 lam = α2 ⬝ᵥ (Q *ᵥ α2) ∧
        ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 → α ⬝ᵥ (M *ᵥ α) ≤ th2 →
          α2 ⬝ᵥ (Q *ᵥ α2) ≤ α ⬝ᵥ (Q *ᵥ α) :=
  fun hfeas hcs ↦
    quadDualObj_kkt_sufficient th2 hlam (alg2Matrix_posDef h hsnr σ hB hlam) hfeas hcs
/-- Exact derivative / supergradient direction of `alg2DualObj` for `0 < lam`. -/
theorem alg2DualObj_hasDerivAt (th2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (alg2DualObj h snr σ B th2) (dualAlpha (alg2Matrix h snr σ B lam) ⬝ᵥ
      (mseMatrix h snr σ *ᵥ dualAlpha (alg2Matrix h snr σ B lam)) - th2) lam :=
  quadDualObj_hasDerivAt (Matrix.diagonal (invBatchVec B)) (mseMatrix h snr σ) th2 hlam
    (lt_add_one lam) fun _ ht ↦ alg2Matrix_posDef h hsnr σ hB ht.1.le
end AlgDuals

/-- Initialization at `λ = 0` for the MSE-minimization dual when every `σ k ≠ 0`. -/
theorem alg1_init_eq {K : ℕ} (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    {σ : Fin K → ℝ} (hσ : ∀ k : Fin K, σ k ≠ 0) (B : Fin K → ℕ) :
    let σInv := fun k ↦ (σ k)⁻¹
    let v := (Matrix.diagonal σInv * ((1 : Matrix (Fin K) (Fin K) ℝ) +
      snr • ((channelMatrix h)ᵀ * channelMatrix h)) * Matrix.diagonal σInv) *ᵥ onesK K
    dualAlpha (alg1Matrix h snr σ B 0) = (onesK K ⬝ᵥ v)⁻¹ • v := by
  intro σInv v
  rw [dualAlpha_def, show (alg1Matrix h snr σ B 0)⁻¹ = Matrix.diagonal σInv * ((1 : Matrix
      (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h)ᵀ * channelMatrix h)) * Matrix.diagonal σInv by
    rw [alg1Matrix_def, zero_smul, add_zero, mseMatrix_def, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (one_add_snr_channel_posDef h hsnr.le).isUnit),
      diagonal_inv_of_ne_zero hσ, Matrix.mul_assoc]]

/-- Initialization at `λ = 0` for the mismatch-minimization dual equals `batchWeightVec B`. -/
theorem alg2_init_eq {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ)
    {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) :
    dualAlpha (alg2Matrix h snr σ B 0) = batchWeightVec B := by
  have hMinv : (alg2Matrix h snr σ B 0)⁻¹ = Matrix.diagonal (fun k ↦ (B k : ℝ)) := by
    rw [alg2Matrix_def, zero_smul, add_zero, diagonal_inv_of_ne_zero fun k ↦
      invBatchVec_apply B k ▸ inv_ne_zero (Nat.cast_ne_zero.mpr (hB k).ne')]
    simp [invBatchVec_apply]
  rw [dualAlpha_def, hMinv, show Matrix.diagonal (fun k ↦ (B k : ℝ)) *ᵥ onesK K =
      fun k ↦ (B k : ℝ) by ext k; simp [Matrix.mulVec_diagonal, onesK_apply], onesK_dotProduct]
  ext k; simp [batchWeightVec_apply, totalBatch_def, div_eq_inv_mul]

/-- One iteration of Algorithm 1 (MSE minimization subgradient ascent): given previous dual
variable `lam` and step size `step`, returns `(α_next, lam_next)`. -/
def alg1Step {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th1 step lam : ℝ) : (Fin K → ℝ) × ℝ :=
  let α := dualAlpha (alg1Matrix h snr σ B lam)
  (α, lam + step * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) - th1))
/-- Definitional equation for `alg1Step`. -/
theorem alg1Step_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th1 step lam : ℝ) :
    alg1Step h snr σ B th1 step lam =
      (dualAlpha (alg1Matrix h snr σ B lam),
        lam + step * (dualAlpha (alg1Matrix h snr σ B lam) ⬝ᵥ
          (Matrix.diagonal (invBatchVec B) *ᵥ dualAlpha (alg1Matrix h snr σ B lam)) - th1)) := by
  rfl

/-- Exact termination (`|lam * (αᵀ diag(b_s) α - th1)| = 0`) and feasibility of `alg1Step` yield
a globally optimal solution to problem `(573)`. -/
theorem alg1Step_kkt_sufficient {K : ℕ} [NeZero K] (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    (σ : Fin K → ℝ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) (th1 step : ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hfeas : (alg1Step h snr σ B th1 step lam).1 ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ (alg1Step h snr σ B th1 step lam).1) ≤ th1)
    (hterm : |lam * ((alg1Step h snr σ B th1 step lam).1 ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ (alg1Step h snr σ B th1 step lam).1) - th1)| = 0) :
    let α1 := (alg1Step h snr σ B th1 step lam).1
    ∑ k : Fin K, α1 k = 1 ∧ α1 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α1) ≤ th1 ∧
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 →
        α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ≤ th1 →
        α1 ⬝ᵥ (mseMatrix h snr σ *ᵥ α1) ≤ α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) := by
  intro α1
  have hk := alg1_kkt_sufficient h hsnr σ hB th1 hlam hfeas (abs_eq_zero.mp hterm)
  exact ⟨sum_dualAlpha_eq_one (alg1Matrix_posDef h hsnr σ hB hlam), hk.1, hk.2.2⟩

/-- One iteration of Algorithm 2 (mismatch minimization subgradient ascent): given previous dual
variable `lam` and step size `step`, returns `(α_next, lam_next)`. -/
def alg2Step {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th2 step lam : ℝ) : (Fin K → ℝ) × ℝ :=
  let α := dualAlpha (alg2Matrix h snr σ B lam)
  (α, lam + step * (α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) - th2))
/-- Definitional equation for `alg2Step`. -/
theorem alg2Step_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) (B : Fin K → ℕ)
    (th2 step lam : ℝ) :
    alg2Step h snr σ B th2 step lam =
      (dualAlpha (alg2Matrix h snr σ B lam),
        lam + step * (dualAlpha (alg2Matrix h snr σ B lam) ⬝ᵥ
          (mseMatrix h snr σ *ᵥ dualAlpha (alg2Matrix h snr σ B lam)) - th2)) := by
  rfl

/-- Exact termination (`|lam * (αᵀ M α - th2)| = 0`) and feasibility of `alg2Step` yield a
globally optimal solution to problem `(630)`. -/
theorem alg2Step_kkt_sufficient {K : ℕ} [NeZero K] (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    (σ : Fin K → ℝ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) (th2 step : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hfeas : (alg2Step h snr σ B th2 step lam).1 ⬝ᵥ
      (mseMatrix h snr σ *ᵥ (alg2Step h snr σ B th2 step lam).1) ≤ th2)
    (hterm : |lam * ((alg2Step h snr σ B th2 step lam).1 ⬝ᵥ
      (mseMatrix h snr σ *ᵥ (alg2Step h snr σ B th2 step lam).1) - th2)| = 0) :
    let α2 := (alg2Step h snr σ B th2 step lam).1
    ∑ k : Fin K, α2 k = 1 ∧ α2 ⬝ᵥ (mseMatrix h snr σ *ᵥ α2) ≤ th2 ∧
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 →
        α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) ≤ th2 →
        α2 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α2) ≤
          α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) := by
  intro α2
  have hk := alg2_kkt_sufficient h hsnr σ hB th2 hlam hfeas (abs_eq_zero.mp hterm)
  exact ⟨sum_dualAlpha_eq_one (alg2Matrix_posDef h hsnr σ hB hlam), hk.1, hk.2.2⟩

/-- Approximate termination (`|lam * (αᵀ diag(b_s) α - th1)| ≤ eps`) and feasibility of `alg1Step`
yield an `eps`-suboptimal feasible solution to problem `(573)` (Algorithm 1 stopping rule). -/
theorem alg1Step_approx_suboptimal {K : ℕ} [NeZero K] (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    (σ : Fin K → ℝ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) (th1 eps step : ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hfeas : (alg1Step h snr σ B th1 step lam).1 ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ (alg1Step h snr σ B th1 step lam).1) ≤ th1)
    (hterm : |lam * ((alg1Step h snr σ B th1 step lam).1 ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ (alg1Step h snr σ B th1 step lam).1) - th1)| ≤ eps) :
    let α1 := (alg1Step h snr σ B th1 step lam).1
    ∑ k : Fin K, α1 k = 1 ∧ α1 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α1) ≤ th1 ∧
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 →
        α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ≤ th1 →
        α1 ⬝ᵥ (mseMatrix h snr σ *ᵥ α1) ≤ α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) + eps := by
  intro α1
  refine ⟨sum_dualAlpha_eq_one (alg1Matrix_posDef h hsnr σ hB hlam), hfeas, ?_⟩
  exact quadDualObj_approx_suboptimal th1 eps hlam.le (alg1Matrix_posDef h hsnr σ hB hlam)
    hfeas hterm

/-- Approximate termination (`|lam * (αᵀ M α - th2)| ≤ eps`) and feasibility of `alg2Step` yield
an `eps`-suboptimal feasible solution to problem `(630)` (Algorithm 2 stopping rule). -/
theorem alg2Step_approx_suboptimal {K : ℕ} [NeZero K] (h : Fin K → ℂ) {snr : ℝ} (hsnr : 0 < snr)
    (σ : Fin K → ℝ) {B : Fin K → ℕ} (hB : ∀ k : Fin K, 0 < B k) (th2 eps step : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hfeas : (alg2Step h snr σ B th2 step lam).1 ⬝ᵥ
      (mseMatrix h snr σ *ᵥ (alg2Step h snr σ B th2 step lam).1) ≤ th2)
    (hterm : |lam * ((alg2Step h snr σ B th2 step lam).1 ⬝ᵥ
      (mseMatrix h snr σ *ᵥ (alg2Step h snr σ B th2 step lam).1) - th2)| ≤ eps) :
    let α2 := (alg2Step h snr σ B th2 step lam).1
    ∑ k : Fin K, α2 k = 1 ∧ α2 ⬝ᵥ (mseMatrix h snr σ *ᵥ α2) ≤ th2 ∧
      ∀ α : Fin K → ℝ, ∑ k : Fin K, α k = 1 →
        α ⬝ᵥ (mseMatrix h snr σ *ᵥ α) ≤ th2 →
        α2 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α2) ≤
          α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) + eps := by
  intro α2
  refine ⟨sum_dualAlpha_eq_one (alg2Matrix_posDef h hsnr σ hB hlam), hfeas, ?_⟩
  exact quadDualObj_approx_suboptimal th2 eps hlam (alg2Matrix_posDef h hsnr σ hB hlam)
    hfeas hterm

/-! ### Concrete joint non-vacuity witness -/

/-- Concrete `K = 2` non-degenerate channel and heterogeneous batch joint witness. -/
theorem exists_weightOptimization_joint_witness :
    let h : Fin 2 → ℂ := ![1 + Complex.I, 2 + Complex.I]; let σ : Fin 2 → ℝ := ![1, 2]
    let B : Fin 2 → ℕ := ![2, 4]; let G := costMatrix 2 1 h σ 1 1 2 B
    let c := costLinear 1 1 2 1 B; let α1 := dualAlpha (alg1Matrix h 1 σ B 1)
    let th1 := α1 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α1)
    ((channelMatrix h)ᵀ * channelMatrix h) 0 1 ≠ 0 ∧ G.PosDef ∧
      (optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c ≤
        batchWeightVec B ⬝ᵥ (G *ᵥ batchWeightVec B) + batchWeightVec B ⬝ᵥ c) ∧
      optimalAlpha G c ⬝ᵥ (G *ᵥ optimalAlpha G c) + optimalAlpha G c ⬝ᵥ c =
        (1 + (1 / 2 : ℝ) * (onesK 2 ⬝ᵥ (G⁻¹ *ᵥ c))) ^ 2 / (onesK 2 ⬝ᵥ (G⁻¹ *ᵥ onesK 2)) -
          (1 / 4 : ℝ) * (c ⬝ᵥ (G⁻¹ *ᵥ c)) ∧
      (0 < th1 ∧ alg1DualObj h 1 σ B th1 1 = α1 ⬝ᵥ (mseMatrix h 1 σ *ᵥ α1) ∧
        (∀ α : Fin 2 → ℝ, ∑ k : Fin 2, α k = 1 →
          α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ≤ th1 →
          α1 ⬝ᵥ (mseMatrix h 1 σ *ᵥ α1) ≤ α ⬝ᵥ (mseMatrix h 1 σ *ᵥ α)) ∧
        HasDerivAt (alg1DualObj h 1 σ B th1)
          (α1 ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α1) - th1) 1 ∧
        dualAlpha (alg2Matrix h 1 σ B 0) = batchWeightVec B) := by
  intro h σ B G c α1 th1
  have hB : ∀ k : Fin 2, 0 < B k := fun k ↦ by fin_cases k <;> norm_num [B]
  have hG := costMatrix_posDef 2 one_pos h σ 1 1 2 hB (Or.inl ⟨one_pos, one_ne_zero, Nat.two_pos⟩)
  have hα1_ne : α1 ≠ 0 := fun h0 ↦ by
    have h1 := sum_dualAlpha_eq_one (alg1Matrix_posDef h one_pos σ hB one_pos)
    simp [α1, h0] at h1
  have hth1 : 0 < th1 := by
    simpa [th1, star_trivial] using (diagonal_invBatchVec_posDef hB).dotProduct_mulVec_pos hα1_ne
  have hkkt := alg1_kkt_sufficient h one_pos σ hB th1 one_pos (le_refl th1)
    (by dsimp only [th1, α1]; ring)
  exact ⟨by rw [channelMatrix_transpose_mul_apply]; norm_num [h], hG, optimalAlpha_isMin hG c
    (sum_batchWeightVec (show 0 < totalBatch B by simp [totalBatch_def, B])), optimalCost_eq hG c,
    hth1, hkkt.2.1, hkkt.2.2, alg1DualObj_hasDerivAt h one_pos σ hB th1 one_pos,
    alg2_init_eq h 1 σ hB⟩

end
end Papers.arxiv_2409_07822
