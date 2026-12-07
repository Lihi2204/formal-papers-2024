module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v4, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_02811.RiccatiGain

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Infinite-Horizon Koopman LQR Objective and Excess-Cost Convergence Bound

Formalizes Section 5.4 and Appendix G (`document.tex` and
`proof_lqr_objective.tex`) of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras,
and Rosasco, *Linear quadratic control of nonlinear systems with Koopman operator learning and the
Nyström method* (`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `lqrStageCost`, `lqrObjective`,
  `summable_lqrStageCost_of_gelfandRadius_lt_one`, `tendsto_sum_range_lqrStageCost`,
  `lqrObjective_eq_inner_dare`, `lqrStageCost_add_inner_sub_inner`,
  `hasSum_performanceDifference`, `lqrObjective_sub_eq_tsum`
  (Appendix G Performance Difference Lemma).
- `lqrObjective_sub_le`, `lqrObjective_sub_le_of_gelfandRadius_lt`
  (, repaired).
- `witness_lqrObjective_sub_le_finTwo`, `exists_counterexample_lqrObjective_of_zero_riccati_error`:
  two-dimensional non-vacuity witness and counterexample without `ε ≤ g`.

## Source correspondence

* , , Appendix G Performance Difference Lemma:
  `Papers.arxiv_2403_02811.KoopmanLQR.lqrObjective`,
  `Papers.arxiv_2403_02811.KoopmanLQR.lqrObjective_sub_eq_tsum`.
* :
  `Papers.arxiv_2403_02811.KoopmanLQR.lqrObjective_sub_le`,
  `Papers.arxiv_2403_02811.KoopmanLQR.lqrObjective_sub_le_of_gelfandRadius_lt`.

## Formalization Notes

1. **Missing `g(ε) ≥ ε` hypothesis in  (`document.tex`,
   line 748)**: omitted from `document.tex` line 748 (present in Appendix G line 108); without
   `ε ≤ g`, `A = diag(1/8, 0)`, `Ã = diag(-1/8, 0)`, `B = B̃ = [1, 0]ᵀ`, `Q = diag(191/96, 1)`,
   `R = 1` gives `P = P̃ = diag(2, 1)` (`g = 0`) while `𝒥̂ - 𝒥 = 48 / 551 > 0`
   (`exists_counterexample_lqrObjective_of_zero_riccati_error`).
2. **Threshold exponent and `g < 1` in  (`document.tex`,
   line 748)**: writes `Γ²` instead of `Γ³` and requires `g < 1`.
3. **Performance Difference Lemma index/subscript (`proof_lqr_objective.tex`, line 137)**: writes
   `z_i` for `ẑ_i = (A + B K̃)^i z₀` and subscripts the inner product with `ℋ₁` instead
   of `ℝ^{n_u}`.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_02811.KoopmanLQR

section LocalOrderHelpers

private lemma nonneg_of_pos_smul_one_le {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : 0 ≤ R :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg hμ)).trans hR

private lemma one_le_opNorm_of_one_le {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [Nontrivial U] {R : U →L[ℝ] U}
    (hR : (1 : U →L[ℝ] U) ≤ R) : 1 ≤ ‖R‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdiff := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hR)).re_inner_nonneg_left u
  rw [RCLike.re_to_real, sub_apply, one_apply_eq_self, inner_sub_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at hdiff
  have hub : ⟪R u, u⟫_ℝ ≤ ‖R‖ * ‖u‖ ^ 2 := by
    calc ⟪R u, u⟫_ℝ ≤ ‖R u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖R‖ * ‖u‖) * ‖u‖ := by gcongr; exact R.le_opNorm u
      _ = ‖R‖ * ‖u‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (by nlinarith) hpos

private lemma inner_apply_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (x : E) : ⟪x, T x⟫_ℝ ≤ ‖T‖ * ‖x‖ ^ 2 :=
  (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)

private lemma isSelfAdjoint_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma isSelfAdjoint_of_pos_smul_one_le {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {R : U →L[ℝ] U} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : μ • (1 : U →L[ℝ] U) ≤ R) : IsSelfAdjoint R :=
  isSelfAdjoint_of_nonneg (nonneg_of_pos_smul_one_le hμ hR)

end LocalOrderHelpers

/-! ### Infinite-Horizon LQR Objective and Performance Difference Lemma -/

section LqrObjectiveDef

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Single-step LQR stage cost `⟪z, Q z⟫ + ⟪K' z, R (K' z)⟫`. -/
def lqrStageCost (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (K' : H₁ →L[ℝ] U) (z : H₁) : ℝ :=
  ⟪z, Q z⟫_ℝ + ⟪K' z, R (K' z)⟫_ℝ

/-- Definitional unfolding of `KoopmanLQR.lqrStageCost`. -/
theorem lqrStageCost_def (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (K' : H₁ →L[ℝ] U) (z : H₁) :
    lqrStageCost Q R K' z = ⟪z, Q z⟫_ℝ + ⟪K' z, R (K' z)⟫_ℝ := by rfl

/-- Nonnegativity of `lqrStageCost` when `0 ≤ Q` and `0 ≤ R`. -/
theorem lqrStageCost_nonneg {Q : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (K' : H₁ →L[ℝ] U) (z : H₁) : 0 ≤ lqrStageCost Q R K' z := by
  rw [lqrStageCost_def]
  exact add_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).inner_nonneg_right z)
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hR).inner_nonneg_right (K' z))

/-- Infinite-horizon LQR objective:
`∑' i : ℕ, lqrStageCost Q R K' (((A + B ∘L K') ^ i) z₀)`. -/
def lqrObjective (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (K' : H₁ →L[ℝ] U) (z₀ : H₁) : ℝ :=
  ∑' i : ℕ, lqrStageCost Q R K' (((A + B ∘L K') ^ i) z₀)

/-- Definitional unfolding of `KoopmanLQR.lqrObjective`. -/
theorem lqrObjective_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U)
    (K' : H₁ →L[ℝ] U) (z₀ : H₁) :
    lqrObjective A B Q R K' z₀ =
      ∑' i : ℕ, lqrStageCost Q R K' (((A + B ∘L K') ^ i) z₀) := by rfl

private lemma summable_quadForm_pow_apply (L' : H₁ →L[ℝ] H₁) (z₀ : H₁) (hL : gelfandRadius L' < 1)
    {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ} (hf : ∀ i, ‖f i‖ ≤ c * ‖(L' ^ i) z₀‖ ^ 2) :
    Summable f := by
  set r : ℝ := (gelfandRadius L' + 1) / 2
  have hgr0 : 0 ≤ gelfandRadius L' := gelfandRadius_nonneg L'
  have hr_gt : gelfandRadius L' < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L' hr_gt
  have hgeom : Summable fun i : ℕ ↦ (c * (C * ‖z₀‖) ^ 2) * (r ^ 2) ^ i :=
    (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith [hgr0.trans_lt hr_gt])).mul_left _
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  have h1 : ‖(L' ^ i) z₀‖ ≤ C * ‖z₀‖ * r ^ i :=
    ((L' ^ i).le_opNorm z₀).trans ((mul_le_mul_of_nonneg_right (hC i) (norm_nonneg z₀)).trans_eq
      (by ring))
  have h2 : ‖(L' ^ i) z₀‖ ^ 2 ≤ (C * ‖z₀‖) ^ 2 * (r ^ 2) ^ i := by
    calc ‖(L' ^ i) z₀‖ ^ 2 ≤ (C * ‖z₀‖ * r ^ i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (C * ‖z₀‖) ^ 2 * (r ^ 2) ^ i := by rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
  exact (hf i).trans ((mul_le_mul_of_nonneg_left h2 hc).trans_eq (by ring))

/-- Whenever `gelfandRadius (A + B ∘L K') < 1`, the LQR stage-cost series is absolutely summable.
-/
theorem summable_lqrStageCost_of_gelfandRadius_lt_one (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (K' : H₁ →L[ℝ] U) (z₀ : H₁)
    (hL : gelfandRadius (A + B ∘L K') < 1) :
    Summable fun i : ℕ ↦ lqrStageCost Q R K' (((A + B ∘L K') ^ i) z₀) := by
  refine summable_quadForm_pow_apply (A + B ∘L K') z₀ hL
    (c := ‖Q‖ + ‖R‖ * ‖K'‖ ^ 2) (by positivity) fun i ↦ ?_
  set z := ((A + B ∘L K') ^ i) z₀
  rw [Real.norm_eq_abs, lqrStageCost_def]
  have h1 : |⟪z, Q z⟫_ℝ| ≤ ‖Q‖ * ‖z‖ ^ 2 := by
    calc |⟪z, Q z⟫_ℝ| ≤ ‖z‖ * ‖Q z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖Q‖ * ‖z‖) := by gcongr; exact Q.le_opNorm z
      _ = ‖Q‖ * ‖z‖ ^ 2 := by ring
  have h2 : |⟪K' z, R (K' z)⟫_ℝ| ≤ ‖R‖ * ‖K'‖ ^ 2 * ‖z‖ ^ 2 := by
    calc |⟪K' z, R (K' z)⟫_ℝ| ≤ ‖K' z‖ * ‖R (K' z)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K'‖ * ‖z‖) * (‖R‖ * (‖K'‖ * ‖z‖)) := by
          gcongr
          · exact K'.le_opNorm z
          · exact (R.le_opNorm (K' z)).trans (by gcongr; exact K'.le_opNorm z)
      _ = ‖R‖ * ‖K'‖ ^ 2 * ‖z‖ ^ 2 := by ring
  exact (abs_add_le _ _).trans (by linarith)

private lemma tendsto_pow_apply_zero_of_gelfandRadius_lt_one (L' : H₁ →L[ℝ] H₁) (z₀ : H₁)
    (hL : gelfandRadius L' < 1) :
    Tendsto (fun T : ℕ ↦ (L' ^ T) z₀) atTop (𝓝 0) := by
  set r : ℝ := (gelfandRadius L' + 1) / 2
  have hr_gt : gelfandRadius L' < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg L').trans hr_gt.le
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L' hr_gt
  refine squeeze_zero_norm (a := fun T : ℕ ↦ (C * ‖z₀‖) * r ^ T) (fun T ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr_lt).const_mul (C * ‖z₀‖))
  exact ((L' ^ T).le_opNorm z₀).trans ((mul_le_mul_of_nonneg_right (hC T) (norm_nonneg z₀)).trans_eq
    (by ring))

private lemma tendsto_inner_pow_apply_zero (L' : H₁ →L[ℝ] H₁) (P : H₁ →L[ℝ] H₁) (z₀ : H₁)
    (hL : gelfandRadius L' < 1) :
    Tendsto (fun T : ℕ ↦ ⟪(L' ^ T) z₀, P ((L' ^ T) z₀)⟫_ℝ) atTop (𝓝 0) := by
  have hcont : Continuous (fun v : H₁ ↦ ⟪v, P v⟫_ℝ) := continuous_id.inner P.continuous
  have hzero : ⟪(0 : H₁), P 0⟫_ℝ = 0 := by simp
  exact hzero ▸ hcont.continuousAt.tendsto.comp
    (tendsto_pow_apply_zero_of_gelfandRadius_lt_one L' z₀ hL)

/-- Finite-horizon partial sums `∑ i ∈ Finset.range (T + 1), lqrStageCost ...` converge to
`lqrObjective` whenever `gelfandRadius (A + B ∘L K') < 1`. -/
theorem tendsto_sum_range_lqrStageCost (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    (R : U →L[ℝ] U) (K' : H₁ →L[ℝ] U) (z₀ : H₁) (hL : gelfandRadius (A + B ∘L K') < 1) :
    Tendsto (fun T : ℕ ↦ ∑ i ∈ Finset.range (T + 1),
        lqrStageCost Q R K' (((A + B ∘L K') ^ i) z₀))
      atTop (𝓝 (lqrObjective A B Q R K' z₀)) :=
  (summable_lqrStageCost_of_gelfandRadius_lt_one A B Q R K' z₀ hL).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

end LqrObjectiveDef

section PerformanceDifference

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- For a solution `P` of the discrete algebraic Riccati equation with stabilizing gain `K`
(`gelfandRadius (A + B ∘L K) < 1`), the infinite-horizon LQR objective equals `⟪z₀, P z₀⟫`. -/
theorem lqrObjective_eq_inner_dare (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P)
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1) (z₀ : H₁) :
    lqrObjective A B Q R (riccatiGain A B R P) z₀ = ⟪z₀, P z₀⟫_ℝ := by
  set K := riccatiGain A B R P
  set L := A + B ∘L K
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hjoseph := riccatiOp_eq_joseph A B Q R P hH
  dsimp only at hjoseph
  rw [hP_dare] at hjoseph
  have hstep (z : H₁) : lqrStageCost Q R K z = ⟪z, P z⟫_ℝ - ⟪L z, P (L z)⟫_ℝ := by
    have hP_inner : ⟪z, P z⟫_ℝ = ⟪z, (Q + K.adjoint ∘L R ∘L K + L.adjoint ∘L P ∘L L) z⟫_ℝ := by
      nth_rw 1 [hjoseph]
    rw [hP_inner]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, lqrStageCost_def]; ring
  have hsum (T : ℕ) :
      ∑ i ∈ Finset.range T, lqrStageCost Q R K ((L ^ i) z₀) =
        ⟪z₀, P z₀⟫_ℝ - ⟪(L ^ T) z₀, P ((L ^ T) z₀)⟫_ℝ := by
    have htel (i : ℕ) : lqrStageCost Q R K ((L ^ i) z₀) =
        ⟪(L ^ i) z₀, P ((L ^ i) z₀)⟫_ℝ - ⟪(L ^ (i + 1)) z₀, P ((L ^ (i + 1)) z₀)⟫_ℝ := by
      simpa only [pow_succ', mul_apply_eq_comp] using hstep ((L ^ i) z₀)
    simp_rw [htel]
    rw [Finset.sum_range_sub' (fun i ↦ ⟪(L ^ i) z₀, P ((L ^ i) z₀)⟫_ℝ) T]
    simp
  have hlim1 :=
    (summable_lqrStageCost_of_gelfandRadius_lt_one A B Q R K z₀ hL).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun T : ℕ ↦ ⟪z₀, P z₀⟫_ℝ - ⟪(L ^ T) z₀, P ((L ^ T) z₀)⟫_ℝ)
      atTop (𝓝 ⟪z₀, P z₀⟫_ℝ) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_inner_pow_apply_zero L P z₀ hL)
  rw [← lqrObjective_def A B Q R K z₀] at hlim1
  exact tendsto_nhds_unique (hlim1.congr fun T ↦ hsum T) hlim2

/-- Single-step completion-of-squares identity along a DARE solution:
`lqrStageCost Q R K̃ z + ⟪(A + B K̃) z, P ((A + B K̃) z)⟫ - ⟪z, P z⟫ =`
`⟪(K̃ - K) z, (R + B^* P B) ((K̃ - K) z)⟫`. -/
theorem lqrStageCost_add_inner_sub_inner (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P) (Ktilde : H₁ →L[ℝ] U) (z : H₁) :
    lqrStageCost Q R Ktilde z + ⟪(A + B ∘L Ktilde) z, P ((A + B ∘L Ktilde) z)⟫_ℝ - ⟪z, P z⟫_ℝ =
      ⟪(Ktilde - riccatiGain A B R P) z,
        controlHessian B R P ((Ktilde - riccatiGain A B R P) z)⟫_ℝ := by
  set K := riccatiGain A B R P; set L := A + B ∘L K; set Δ := (Ktilde - K) z
  have hR_sa := isSelfAdjoint_of_pos_smul_one_le hμ.le hR
  have hP_sa := isSelfAdjoint_of_nonneg hP
  have hH : IsUnit (controlHessian B R P) := isUnit_controlHessian B hP hμ hR
  have hjoseph := riccatiOp_eq_joseph A B Q R P hH
  dsimp only at hjoseph; rw [hP_dare] at hjoseph
  have hKtilde_z : Ktilde z = K z + Δ := by simp only [Δ, sub_apply, add_sub_cancel]
  have hLtilde_z : (A + B ∘L Ktilde) z = L z + B Δ := by
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, hKtilde_z, map_add]; abel
  have hR_sym : ⟪K z, R Δ⟫_ℝ = ⟪Δ, R (K z)⟫_ℝ :=
    (hR_sa.isSymmetric (K z) Δ).symm.trans (real_inner_comm _ _)
  have hB_sym : ⟪B Δ, P (L z)⟫_ℝ = ⟪Δ, B.adjoint (P (L z))⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right B Δ (P (L z))).symm
  have hP_sym : ⟪L z, P (B Δ)⟫_ℝ = ⟪Δ, B.adjoint (P (L z))⟫_ℝ :=
    (hP_sa.isSymmetric (L z) (B Δ)).symm.trans <| by
      rw [ContinuousLinearMap.coe_coe, real_inner_comm]; exact hB_sym
  have hBB : ⟪B Δ, P (B Δ)⟫_ℝ = ⟪Δ, B.adjoint (P (B Δ))⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right B Δ (P (B Δ))).symm
  have hR_exp : ⟪Ktilde z, R (Ktilde z)⟫_ℝ =
      ⟪K z, R (K z)⟫_ℝ + 2 * ⟪Δ, R (K z)⟫_ℝ + ⟪Δ, R Δ⟫_ℝ := by
    rw [hKtilde_z, map_add, inner_add_left, inner_add_right, inner_add_right, hR_sym]; ring
  have hP_exp : ⟪(A + B ∘L Ktilde) z, P ((A + B ∘L Ktilde) z)⟫_ℝ =
      ⟪L z, P (L z)⟫_ℝ + 2 * ⟪Δ, B.adjoint (P (L z))⟫_ℝ + ⟪Δ, B.adjoint (P (B Δ))⟫_ℝ := by
    rw [hLtilde_z, map_add, inner_add_left, inner_add_right, inner_add_right, hP_sym, hB_sym, hBB]
    ring
  have hbase : ⟪z, Q z⟫_ℝ + ⟪K z, R (K z)⟫_ℝ + ⟪L z, P (L z)⟫_ℝ - ⟪z, P z⟫_ℝ = 0 := by
    have hP_inner : ⟪z, P z⟫_ℝ = ⟪z, (Q + K.adjoint ∘L R ∘L K + L.adjoint ∘L P ∘L L) z⟫_ℝ := by
      nth_rw 1 [hjoseph]
    rw [hP_inner]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]; ring
  have hgrad0 : R (K z) + B.adjoint (P (L z)) = 0 := by
    have h1 : R (K z) + B.adjoint (P (L z)) =
        controlHessian B R P (K z) + B.adjoint (P (A z)) := by
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, map_add, controlHessian_apply]; abel
    rw [h1]; exact controlHessian_apply_riccatiGain_add A B hH z
  have hlin : ⟪Δ, R (K z)⟫_ℝ + ⟪Δ, B.adjoint (P (L z))⟫_ℝ = 0 := by
    rw [← inner_add_right, hgrad0, inner_zero_right]
  rw [lqrStageCost_def, hR_exp, hP_exp, controlHessian_apply, inner_add_right]
  linarith

/-- **Performance difference lemma (HasSum form):** for any stabilizing gain `K̃`
(`gelfandRadius (A + B ∘L K̃) < 1`) and any DARE solution `P` with stabilizing gain `K`, the
quadratic performance difference series has sum
`lqrObjective A B Q R K̃ z₀ - lqrObjective A B Q R K z₀`. -/
theorem hasSum_performanceDifference (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P)
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1)
    (Ktilde : H₁ →L[ℝ] U) (hLtilde : gelfandRadius (A + B ∘L Ktilde) < 1) (z₀ : H₁) :
    HasSum
      (fun i : ℕ ↦ ⟪(Ktilde - riccatiGain A B R P) (((A + B ∘L Ktilde) ^ i) z₀),
        controlHessian B R P ((Ktilde - riccatiGain A B R P) (((A + B ∘L Ktilde) ^ i) z₀))⟫_ℝ)
      (lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R (riccatiGain A B R P) z₀) := by
  set K := riccatiGain A B R P
  set Ltilde := A + B ∘L Ktilde
  set H := controlHessian B R P
  have hs : Summable fun i : ℕ ↦ ⟪(Ktilde - K) ((Ltilde ^ i) z₀),
      H ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ := by
    refine summable_quadForm_pow_apply Ltilde z₀ hLtilde
      (c := ‖H‖ * ‖Ktilde - K‖ ^ 2) (by positivity) fun i ↦ ?_
    rw [Real.norm_eq_abs]
    calc |⟪(Ktilde - K) ((Ltilde ^ i) z₀), H ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ|
        ≤ ‖(Ktilde - K) ((Ltilde ^ i) z₀)‖ * ‖H ((Ktilde - K) ((Ltilde ^ i) z₀))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖Ktilde - K‖ * ‖(Ltilde ^ i) z₀‖) * (‖H‖ * (‖Ktilde - K‖ * ‖(Ltilde ^ i) z₀‖)) := by
          gcongr
          · exact (Ktilde - K).le_opNorm _
          · exact (H.le_opNorm _).trans (by gcongr; exact (Ktilde - K).le_opNorm _)
      _ = (‖H‖ * ‖Ktilde - K‖ ^ 2) * ‖(Ltilde ^ i) z₀‖ ^ 2 := by ring
  have hpart (T : ℕ) :
      ∑ i ∈ Finset.range T, ⟪(Ktilde - K) ((Ltilde ^ i) z₀),
          H ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ =
        ∑ i ∈ Finset.range T, lqrStageCost Q R Ktilde ((Ltilde ^ i) z₀) +
          ⟪(Ltilde ^ T) z₀, P ((Ltilde ^ T) z₀)⟫_ℝ - ⟪z₀, P z₀⟫_ℝ := by
    have hterm (i : ℕ) :
        ⟪(Ktilde - K) ((Ltilde ^ i) z₀), H ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ =
          lqrStageCost Q R Ktilde ((Ltilde ^ i) z₀) +
            (⟪(Ltilde ^ (i + 1)) z₀, P ((Ltilde ^ (i + 1)) z₀)⟫_ℝ -
              ⟪(Ltilde ^ i) z₀, P ((Ltilde ^ i) z₀)⟫_ℝ) := by
      have hid := lqrStageCost_add_inner_sub_inner A B Q hP hμ hR hP_dare Ktilde ((Ltilde ^ i) z₀)
      simp only [pow_succ', mul_apply_eq_comp]; linarith
    simp_rw [hterm, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i ↦ ⟪(Ltilde ^ i) z₀, P ((Ltilde ^ i) z₀)⟫_ℝ) T]
    simp only [pow_zero, one_apply_eq_self]; ring
  have hlim2 : Tendsto (fun T : ℕ ↦
      ∑ i ∈ Finset.range T, lqrStageCost Q R Ktilde ((Ltilde ^ i) z₀) +
        ⟪(Ltilde ^ T) z₀, P ((Ltilde ^ T) z₀)⟫_ℝ - ⟪z₀, P z₀⟫_ℝ)
      atTop (𝓝 (lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R K z₀)) := by
    rw [lqrObjective_eq_inner_dare A B Q hP hμ hR hP_dare hL z₀]
    have hsum_k := (summable_lqrStageCost_of_gelfandRadius_lt_one A B Q R Ktilde z₀
      hLtilde).hasSum.tendsto_sum_nat
    rw [← lqrObjective_def A B Q R Ktilde z₀] at hsum_k
    simpa only [add_zero] using
      (hsum_k.add (tendsto_inner_pow_apply_zero Ltilde P z₀ hLtilde)).sub tendsto_const_nhds
  exact (tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.congr fun T ↦ hpart T) hlim2) ▸ hs.hasSum

/-- **Performance difference lemma (series form, Appendix G):**
for any stabilizing gain `K̃` (`gelfandRadius (A + B ∘L K̃) < 1`) and any DARE solution `P` with
stabilizing gain `K`,
`lqrObjective A B Q R K̃ z₀ - lqrObjective A B Q R K z₀ =`
`∑' i : ℕ, ⟪(K̃ - K) (((A + B ∘L K̃) ^ i) z₀), (R + B^* P B) ((K̃ - K) (((A + B ∘L K̃) ^ i) z₀))⟫`.
-/
theorem lqrObjective_sub_eq_tsum (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    {R : U →L[ℝ] U} {P : H₁ →L[ℝ] H₁} {μ : ℝ}
    (hP : 0 ≤ P) (hμ : 0 < μ) (hR : μ • (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P)
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1)
    (Ktilde : H₁ →L[ℝ] U) (hLtilde : gelfandRadius (A + B ∘L Ktilde) < 1) (z₀ : H₁) :
    lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R (riccatiGain A B R P) z₀ =
      ∑' i : ℕ, ⟪(Ktilde - riccatiGain A B R P) (((A + B ∘L Ktilde) ^ i) z₀),
        controlHessian B R P ((Ktilde - riccatiGain A B R P) (((A + B ∘L Ktilde) ^ i) z₀))⟫_ℝ :=
  (hasSum_performanceDifference A B Q hP hμ hR hP_dare hL Ktilde hLtilde z₀).tsum_eq.symm

end PerformanceDifference

/-! ### Repaired Quadratic Convergence Rate for the LQR Objective -/

section LqrObjectiveConvergence

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Convergence rate for the LQR objective (, repaired):**
under `0 ≤ P`, `0 ≤ P̃`, `1 ≤ R`, `riccatiOp A B Q R P = P`, `K = riccatiGain A B R P`,
`K̃ = riccatiGain Ã B̃ R P̃`, `0 < ζ < 1` with `‖L ^ k‖ / ζ ^ k` bounded above for
`L = A + B ∘L K`, `0 ≤ ε ≤ g < 1`, `‖A - Ã‖ ≤ ε`, `‖B - B̃‖ ≤ ε`, `‖P - P̃‖ ≤ g`,
`3 * ‖B‖ * (gammaConst A B P K) ^ 3 * g ≤ (1 - ζ) / (2 * L.stabilityConst ζ)`, and
`‖z₀‖ ≤ κ`, the LQR cost suboptimality satisfies
`lqrObjective A B Q R K̃ z₀ - lqrObjective A B Q R K z₀ ≤`
`36 * ‖R‖ * (gammaConst A B P K) ^ 9 * g ^ 2 * κ ^ 2 * (L.stabilityConst ζ) ^ 2 / (1 - ζ ^ 2)`.
-/
theorem lqrObjective_sub_le (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁) (Q : H₁ →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P Ptilde : H₁ →L[ℝ] H₁) (z₀ : H₁) {κ ζ ε g : ℝ}
    (hP : 0 ≤ P) (hPtilde : 0 ≤ Ptilde) (hR : (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖(A + B ∘L riccatiGain A B R P) ^ k‖ / ζ ^ k))
    (hε0 : 0 ≤ ε) (hεg : ε ≤ g) (hg1 : g < 1)
    (hA : ‖A - Atilde‖ ≤ ε) (hB : ‖B - Btilde‖ ≤ ε) (hP_err : ‖P - Ptilde‖ ≤ g)
    (hg_thresh : 3 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g ≤
      (1 - ζ) / (2 * (A + B ∘L riccatiGain A B R P).stabilityConst ζ))
    (hz₀ : ‖z₀‖ ≤ κ) :
    let K := riccatiGain A B R P
    let Ktilde := riccatiGain Atilde Btilde R Ptilde
    let L := A + B ∘L K
    lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R K z₀ ≤
      36 * ‖R‖ * (gammaConst A B P K) ^ 9 * g ^ 2 * κ ^ 2 * (L.stabilityConst ζ) ^ 2 /
        (1 - ζ ^ 2) := by
  intro K Ktilde L
  set Γ := gammaConst A B P K; set τ := L.stabilityConst ζ; set Ltilde := A + B ∘L Ktilde
  have hκ : 0 ≤ κ := (norm_nonneg z₀).trans hz₀
  have hR' : (1 : ℝ) • (1 : U →L[ℝ] U) ≤ R := by simpa only [one_smul] using hR
  have hK_err := norm_riccatiGain_sub_le_of_le_riccatiError A Atilde B Btilde R P Ptilde
    hP hPtilde hR hε0 hεg hg1 hA hB hP_err
  obtain ⟨_, hrad_Ltilde, hpow_Ltilde⟩ := stabilityConst_closedLoop_le A Atilde B Btilde R P Ptilde
    hP hPtilde hR hζ0 hζ1 hBdd hε0 hεg hg1 hA hB hP_err hg_thresh
  have hL_rad : gelfandRadius L < 1 :=
    (gelfandRadius_le_of_bound hζ0.le fun k ↦
      ContinuousLinearMap.norm_pow_le_stabilityConst_mul_pow L hζ0 hBdd k).trans_lt hζ1
  have hLtilde_rad : gelfandRadius Ltilde < 1 := hrad_Ltilde.trans_lt (by linarith)
  have hpd := hasSum_performanceDifference A B Q hP zero_lt_one hR' hP_dare hL_rad Ktilde
    hLtilde_rad z₀
  have hH_norm : ‖controlHessian B R P‖ ≤ ‖R‖ * Γ ^ 3 := by
    rcases subsingleton_or_nontrivial U with _ | _
    · have hH0 : controlHessian B R P = 0 := Subsingleton.elim _ _
      have hR0 : R = 0 := Subsingleton.elim _ _
      rw [hH0, hR0]; simp
    · have h1R : 1 ≤ ‖R‖ := one_le_opNorm_of_one_le hR
      set Λ := max (max ‖A‖ ‖B‖) (max ‖P‖ ‖K‖)
      have hBΛ : ‖B‖ ≤ Λ := le_trans (le_max_right _ _) (le_max_left _ _)
      have hPΛ : ‖P‖ ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hΛ0 : 0 ≤ Λ := (norm_nonneg A).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      have hBPB_norm : ‖B.adjoint ∘L P ∘L B‖ ≤ ‖B‖ ^ 2 * ‖P‖ := by
        calc ‖B.adjoint ∘L P ∘L B‖ ≤ ‖B.adjoint‖ * ‖P ∘L B‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖B.adjoint‖ * (‖P‖ * ‖B‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖B‖ ^ 2 * ‖P‖ := by
              rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B]; ring
      have hBPB_le : ‖B.adjoint ∘L P ∘L B‖ ≤ ‖R‖ * Λ ^ 3 :=
        hBPB_norm.trans <| (show ‖B‖ ^ 2 * ‖P‖ ≤ Λ ^ 3 by
          have : ‖B‖ ^ 2 * ‖P‖ ≤ Λ ^ 2 * Λ := by gcongr
          linarith).trans <| (one_mul _).symm.trans_le (by gcongr)
      calc ‖controlHessian B R P‖ ≤ ‖R‖ + ‖B.adjoint ∘L P ∘L B‖ := by
            rw [controlHessian_def]; exact norm_add_le _ _
        _ ≤ ‖R‖ * 1 + ‖R‖ * Λ ^ 3 := by linarith
        _ ≤ ‖R‖ * Γ ^ 3 := by
            rw [← mul_add]; gcongr
            dsimp only [Γ]; rw [gammaConst_def]; change 1 + Λ ^ 3 ≤ (1 + Λ) ^ 3
            nlinarith [sq_nonneg Λ]
  set r : ℝ := (1 + ζ) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hτ0 : 0 ≤ τ := ContinuousLinearMap.stabilityConst_nonneg L hζ0.le
  have hg0 : 0 ≤ g := hε0.trans hεg
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans (one_le_gammaConst A B P K)
  have hr_sq_lt : r ^ 2 < 1 := by dsimp [r]; nlinarith
  set C : ℝ := 9 * ‖R‖ * Γ ^ 9 * g ^ 2 * κ ^ 2 * τ ^ 2
  have hC0 : 0 ≤ C := by positivity
  have hterm (i : ℕ) :
      ⟪(Ktilde - K) ((Ltilde ^ i) z₀), controlHessian B R P ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ ≤
        C * (r ^ 2) ^ i := by
    have hKtildeK_apply : ‖(Ktilde - K) ((Ltilde ^ i) z₀)‖ ≤ (3 * Γ ^ 3 * g) * (τ * r ^ i * κ) :=
      ((Ktilde - K).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_left ((Ltilde ^ i).le_opNorm z₀) (norm_nonneg _)).trans <|
          (by gcongr; exact hpow_Ltilde i :
            ‖Ktilde - K‖ * (‖Ltilde ^ i‖ * ‖z₀‖) ≤ (3 * Γ ^ 3 * g) * ((τ * r ^ i) * κ)).trans_eq
            (by ring)
    calc ⟪(Ktilde - K) ((Ltilde ^ i) z₀),
            controlHessian B R P ((Ktilde - K) ((Ltilde ^ i) z₀))⟫_ℝ
        ≤ ‖controlHessian B R P‖ * ‖(Ktilde - K) ((Ltilde ^ i) z₀)‖ ^ 2 :=
          inner_apply_le_opNorm_mul_sq (controlHessian B R P) _
      _ ≤ (‖R‖ * Γ ^ 3) * ((3 * Γ ^ 3 * g) * (τ * r ^ i * κ)) ^ 2 := by gcongr
      _ = C * (r ^ 2) ^ i := by
          dsimp [C]; simp only [mul_pow, ← pow_mul]; rw [mul_comm i 2, pow_mul]; ring
  have hgeom : Summable fun i : ℕ ↦ C * (r ^ 2) ^ i :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr_sq_lt).mul_left C
  have htsum_le : lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R K z₀ ≤ C / (1 - r ^ 2) := by
    rw [← hpd.tsum_eq]
    exact (hpd.summable.tsum_le_tsum hterm hgeom).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr_sq_lt, div_eq_mul_inv]
  have hden_le : (1 - ζ ^ 2) / 4 ≤ 1 - r ^ 2 := by dsimp [r]; nlinarith [sq_nonneg (1 - ζ)]
  have hfrac_le : C / (1 - r ^ 2) ≤ (4 * C) / (1 - ζ ^ 2) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr_sq_lt) (by nlinarith)]; nlinarith
  exact htsum_le.trans (hfrac_le.trans_eq (by dsimp [C]; ring))

/-- Spectral-radius convenience corollary of `KoopmanLQR.lqrObjective_sub_le`:
for `gelfandRadius L < ζ` and `ζ < 1`, finiteness of `L.stabilityConst ζ` and `0 < ζ` hold
automatically. -/
theorem lqrObjective_sub_le_of_gelfandRadius_lt (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (P Ptilde : H₁ →L[ℝ] H₁) (z₀ : H₁) {κ ζ ε g : ℝ}
    (hP : 0 ≤ P) (hPtilde : 0 ≤ Ptilde) (hR : (1 : U →L[ℝ] U) ≤ R)
    (hP_dare : riccatiOp A B Q R P = P)
    (hLζ : gelfandRadius (A + B ∘L riccatiGain A B R P) < ζ) (hζ1 : ζ < 1)
    (hε0 : 0 ≤ ε) (hεg : ε ≤ g) (hg1 : g < 1)
    (hA : ‖A - Atilde‖ ≤ ε) (hB : ‖B - Btilde‖ ≤ ε) (hP_err : ‖P - Ptilde‖ ≤ g)
    (hg_thresh : 3 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g ≤
      (1 - ζ) / (2 * (A + B ∘L riccatiGain A B R P).stabilityConst ζ))
    (hz₀ : ‖z₀‖ ≤ κ) :
    let K := riccatiGain A B R P
    let Ktilde := riccatiGain Atilde Btilde R Ptilde
    let L := A + B ∘L K
    lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R K z₀ ≤
      36 * ‖R‖ * (gammaConst A B P K) ^ 9 * g ^ 2 * κ ^ 2 * (L.stabilityConst ζ) ^ 2 /
        (1 - ζ ^ 2) :=
  lqrObjective_sub_le A Atilde B Btilde Q R P Ptilde z₀ hP hPtilde hR hP_dare
    ((gelfandRadius_nonneg _).trans_lt hLζ) hζ1
    (ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt _ hLζ)
    hε0 hεg hg1 hA hB hP_err hg_thresh hz₀

end LqrObjectiveConvergence

/-! ### Concrete Non-Vacuity Witness and Counterexample without `g(ε) ≥ ε` -/

section ConcreteWitnesses

/-- First-coordinate projection `![z 0, z 1] ↦ ![z 0]` from `EuclideanSpace ℝ (Fin 2)` to
`EuclideanSpace ℝ (Fin 1)`. -/
def projFstFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ![z 0]
      map_add' := fun x y ↦ by ext i; fin_cases i; simp
      map_smul' := fun r x ↦ by ext i; fin_cases i; simp }

/-- Evaluation of `KoopmanLQR.projFstFinTwo`. -/
@[simp, grind =]
theorem projFstFinTwo_apply (z : EuclideanSpace ℝ (Fin 2)) :
    projFstFinTwo z = WithLp.toLp 2 ![z 0] := by rfl

/-- First-coordinate inclusion `![u 0] ↦ ![u 0, 0]` from `EuclideanSpace ℝ (Fin 1)` into
`EuclideanSpace ℝ (Fin 2)`. -/
def inclFstFinTwo : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

/-- Evaluation of `KoopmanLQR.inclFstFinTwo`. -/
@[simp, grind =]
theorem inclFstFinTwo_apply (u : EuclideanSpace ℝ (Fin 1)) :
    inclFstFinTwo u = WithLp.toLp 2 ![u 0, 0] := by rfl

private lemma adjoint_inclFstFinTwo : inclFstFinTwo.adjoint = projFstFinTwo := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private lemma opNorm_inclFstFinTwo : ‖inclFstFinTwo‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_) ?_
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]; simp
  · have h1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    have h2 : ‖inclFstFinTwo (WithLp.toLp 2 (![1] : Fin 1 → ℝ))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    simpa only [h1, mul_one, h2] using inclFstFinTwo.le_opNorm (WithLp.toLp 2 (![1] : Fin 1 → ℝ))

private lemma diagFinTwo_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
      ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]; ring
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma opNorm_diagFinTwo_eq_max {d₀ d₁ : ℝ} :
    ‖ContinuousLinearMap.diagFinTwo d₀ d₁‖ = max |d₀| |d₁| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_)
    (max_le ?_ ?_)
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg x)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ContinuousLinearMap.diagFinTwo_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    have h0 : d₀ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 := by
      nlinarith [le_max_left |d₀| |d₁|, abs_nonneg d₀, sq_abs d₀]
    have h1 : d₁ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 := by
      nlinarith [le_max_right |d₀| |d₁|, abs_nonneg d₁, sq_abs d₁]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have h1 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h2 : ‖ContinuousLinearMap.diagFinTwo d₀ d₁ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))‖ =
        |d₀| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ContinuousLinearMap.diagFinTwo_apply]
    simpa only [h1, mul_one, h2] using
      (ContinuousLinearMap.diagFinTwo d₀ d₁).le_opNorm (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
  · have h1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h2 : ‖ContinuousLinearMap.diagFinTwo d₀ d₁ (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ =
        |d₁| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ContinuousLinearMap.diagFinTwo_apply]
    simpa only [h1, mul_one, h2] using
      (ContinuousLinearMap.diagFinTwo d₀ d₁).le_opNorm (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))

private lemma adjoint_diagFinTwo (d₀ d₁ : ℝ) :
    (ContinuousLinearMap.diagFinTwo d₀ d₁).adjoint = ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp [ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; ring

private lemma controlHessian_inclFst (p₀ p₁ : ℝ) :
    controlHessian inclFstFinTwo (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (ContinuousLinearMap.diagFinTwo p₀ p₁) = (1 + p₀ : ℝ) • 1 := by
  ext u i; fin_cases i
  simp [controlHessian_apply, adjoint_inclFstFinTwo, ContinuousLinearMap.diagFinTwo_apply]; ring

private lemma ringInverse_smul_one_finOne {c : ℝ} (hc : c ≠ 0) :
    Ring.inverse (c • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
      c⁻¹ • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  have hu : IsUnit (c • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) :=
    ⟨⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, mul_one]⟩, rfl⟩
  calc Ring.inverse (c • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      = (Ring.inverse (c • 1) * (c • 1)) * (c⁻¹ • 1) := by
          rw [mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one, mul_one]
    _ = c⁻¹ • 1 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

private lemma diagFinTwo_inclFst_dare (a q p : ℝ) (hp1 : 1 + p ≠ 0)
    (hdare : q + a ^ 2 * p - (a * p) ^ 2 / (1 + p) = p) :
    let A := ContinuousLinearMap.diagFinTwo a 0
    let Q := ContinuousLinearMap.diagFinTwo q 1
    let P := ContinuousLinearMap.diagFinTwo p 1
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    riccatiOp A inclFstFinTwo Q R P = P ∧
      riccatiGain A inclFstFinTwo R P = (-(p * a / (1 + p))) • projFstFinTwo ∧
      A + inclFstFinTwo ∘L riccatiGain A inclFstFinTwo R P =
        ContinuousLinearMap.diagFinTwo (a / (1 + p)) 0 := by
  intro A Q P R
  have hH : controlHessian inclFstFinTwo R P = (1 + p : ℝ) • 1 := controlHessian_inclFst p 1
  have hinv : Ring.inverse (controlHessian inclFstFinTwo R P) = ((1 + p)⁻¹ : ℝ) • 1 := by
    rw [hH]; exact ringInverse_smul_one_finOne hp1
  have hP_dare : riccatiOp A inclFstFinTwo Q R P = P := by
    ext x i; fin_cases i
    · simp only [riccatiOp_apply, Q, A, P, ContinuousLinearMap.diagFinTwo_apply,
        adjoint_diagFinTwo, adjoint_inclFstFinTwo, hinv, smul_apply, one_apply_eq_self,
        inclFstFinTwo_apply, projFstFinTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      have hval : q * x 0 + a * (p * (a * x 0)) - a * (p * ((1 + p)⁻¹ * (p * (a * x 0)))) =
          (q + a ^ 2 * p - (a * p) ^ 2 / (1 + p)) * x 0 := by ring
      linear_combination hval + congrArg (· * x 0) hdare
    · simp [riccatiOp_apply, Q, A, P, adjoint_diagFinTwo]
  have hK : riccatiGain A inclFstFinTwo R P = (-(p * a / (1 + p))) • projFstFinTwo := by
    ext x i; fin_cases i
    simp [riccatiGain_apply, hinv, adjoint_inclFstFinTwo, A, P,
      ContinuousLinearMap.diagFinTwo_apply]; ring
  have hL : A + inclFstFinTwo ∘L riccatiGain A inclFstFinTwo R P =
      ContinuousLinearMap.diagFinTwo (a / (1 + p)) 0 := by
    ext x i; fin_cases i
    · simp [A, hK, ContinuousLinearMap.diagFinTwo_apply]; field_simp [hp1]; ring
    · simp [A, hK, ContinuousLinearMap.diagFinTwo_apply]
  exact ⟨hP_dare, hK, hL⟩

private lemma diagFinTwo_lqrObjective_sub_pos {a q p k kt : ℝ} (hp : 0 ≤ p)
    (hP_dare : riccatiOp (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo
      (ContinuousLinearMap.diagFinTwo q 1) 1 (ContinuousLinearMap.diagFinTwo p 1) =
        ContinuousLinearMap.diagFinTwo p 1)
    (hK : riccatiGain (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo 1
      (ContinuousLinearMap.diagFinTwo p 1) = k • projFstFinTwo)
    (hL_rad : gelfandRadius (ContinuousLinearMap.diagFinTwo a 0 + inclFstFinTwo ∘L
      riccatiGain (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo 1
        (ContinuousLinearMap.diagFinTwo p 1)) < 1)
    (Ktilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hKtilde : Ktilde = kt • projFstFinTwo)
    (hLtilde_rad : gelfandRadius (ContinuousLinearMap.diagFinTwo a 0 + inclFstFinTwo ∘L Ktilde) < 1)
    (hdiff : kt ≠ k) :
    0 < lqrObjective (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo
        (ContinuousLinearMap.diagFinTwo q 1) 1 Ktilde (WithLp.toLp 2 ![1, 0]) -
      lqrObjective (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo
        (ContinuousLinearMap.diagFinTwo q 1) 1
        (riccatiGain (ContinuousLinearMap.diagFinTwo a 0) inclFstFinTwo 1
          (ContinuousLinearMap.diagFinTwo p 1)) (WithLp.toLp 2 ![1, 0]) := by
  set A := ContinuousLinearMap.diagFinTwo a 0; set Q := ContinuousLinearMap.diagFinTwo q 1
  set P := ContinuousLinearMap.diagFinTwo p 1
  set R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
  set z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hP0 : 0 ≤ P := diagFinTwo_nonneg hp zero_le_one
  have hR' : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R := by
    rw [one_smul]
  have hH : controlHessian inclFstFinTwo R P = (1 + p : ℝ) • 1 := controlHessian_inclFst p 1
  have hpd := hasSum_performanceDifference A inclFstFinTwo Q hP0 zero_lt_one hR' hP_dare hL_rad
    Ktilde hLtilde_rad z₀
  have hH_pos (i : ℕ) : 0 ≤ ⟪(Ktilde - riccatiGain A inclFstFinTwo R P)
      (((A + inclFstFinTwo ∘L Ktilde) ^ i) z₀),
      controlHessian inclFstFinTwo R P ((Ktilde - riccatiGain A inclFstFinTwo R P)
        (((A + inclFstFinTwo ∘L Ktilde) ^ i) z₀))⟫_ℝ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_of_pos_smul_one_le zero_le_one
      (smul_one_le_controlHessian inclFstFinTwo hP0 hR'))).inner_nonneg_right _
  have h0_val : ⟪(Ktilde - riccatiGain A inclFstFinTwo R P) z₀,
      controlHessian inclFstFinTwo R P ((Ktilde - riccatiGain A inclFstFinTwo R P) z₀)⟫_ℝ =
      (1 + p) * (kt - k) ^ 2 := by
    simp only [sub_apply, hKtilde, hK, hH, smul_apply, one_apply_eq_self, projFstFinTwo_apply, z₀,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [← hpd.tsum_eq]
  calc 0 < (1 + p) * (kt - k) ^ 2 := mul_pos (by linarith) (sq_pos_iff.mpr (sub_ne_zero.mpr hdiff))
    _ = _ := h0_val.symm
    _ ≤ _ := by
      simpa only [pow_zero, one_apply_eq_self] using
        hpd.summable.le_tsum 0 fun j _ ↦ hH_pos j

/-- **Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)`:** exhibits explicit operators `(A, B, Ã, B̃, Q, R, P, P̃)` satisfying
both the exact and approximate DAREs, `1 ≤ R`, `0 ≤ P`, `0 ≤ P̃`, `gelfandRadius L < 1/2`,
`0 < ε ≤ g < 1`, and the repaired threshold
`3 * ‖B‖ * Γ ^ 3 * g ≤ (1 - 1/2) / (2 * τ(L, 1/2))`, with strictly positive LQR suboptimality. -/
theorem witness_lqrObjective_sub_le_finTwo :
    let A := ContinuousLinearMap.diagFinTwo (17 / 58 : ℝ) 0
    let Atilde := ContinuousLinearMap.diagFinTwo (146765 / 485112 : ℝ) 0
    let B := inclFstFinTwo
    let Btilde := inclFstFinTwo
    let Q := ContinuousLinearMap.diagFinTwo (6439 / 6728 : ℝ) 1
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    let P := ContinuousLinearMap.diagFinTwo 1 1
    let Ptilde := ContinuousLinearMap.diagFinTwo ((697 / 696 : ℝ) ^ 2) 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ε : ℝ := 4577 / 485112
    let g : ℝ := 4577 / 485112
    let ζ : ℝ := 1 / 2
    0 ≤ P ∧ 0 ≤ Ptilde ∧ (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      riccatiOp A B Q R P = P ∧ riccatiOp Atilde Btilde Q R Ptilde = Ptilde ∧
      ‖A - Atilde‖ ≤ ε ∧ ‖B - Btilde‖ ≤ ε ∧ ‖P - Ptilde‖ ≤ g ∧
      0 ≤ ε ∧ ε ≤ g ∧ g < 1 ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ζ ∧ ζ < 1 ∧
      3 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g ≤
        (1 - ζ) / (2 * (A + B ∘L riccatiGain A B R P).stabilityConst ζ) ∧
      0 < lqrObjective A B Q R (riccatiGain Atilde Btilde R Ptilde) z₀ -
        lqrObjective A B Q R (riccatiGain A B R P) z₀ := by
  intro A Atilde B Btilde Q R P Ptilde z₀ ε g ζ
  obtain ⟨hP_dare, hK_eq, hL_eq⟩ := diagFinTwo_inclFst_dare (17 / 58) (6439 / 6728) 1
    (by norm_num) (by norm_num)
  obtain ⟨hPtilde_dare, hKtilde_eq, _⟩ := diagFinTwo_inclFst_dare (146765 / 485112) (6439 / 6728)
    ((697 / 696 : ℝ) ^ 2) (by positivity) (by norm_num)
  have hL_norm : ‖A + B ∘L riccatiGain A B R P‖ = 17 / 116 := by
    rw [hL_eq, opNorm_diagFinTwo_eq_max]; norm_num
  have hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ζ :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hL_norm]; norm_num [ζ])
  have hτ_eq : (A + B ∘L riccatiGain A B R P).stabilityConst ζ = 1 :=
    ContinuousLinearMap.stabilityConst_eq_one_of_norm_le _ (by norm_num [ζ])
      (by rw [hL_norm]; norm_num [ζ])
  have hA_err : ‖A - Atilde‖ ≤ ε := by
    have hdiff : A - Atilde = ContinuousLinearMap.diagFinTwo (17 / 58 - 146765 / 485112) 0 := by
      ext x i; fin_cases i <;> simp [A, Atilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hdiff, opNorm_diagFinTwo_eq_max]; norm_num [ε]
  have hP_err : ‖P - Ptilde‖ ≤ g := by
    have hdiff : P - Ptilde = ContinuousLinearMap.diagFinTwo (1 - (697 / 696 : ℝ) ^ 2) 0 := by
      ext x i; fin_cases i <;> simp [P, Ptilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hdiff, opNorm_diagFinTwo_eq_max]; norm_num [g]
  have hK_norm : ‖riccatiGain A B R P‖ ≤ 1 := by
    rw [hK_eq, norm_smul, Real.norm_eq_abs]
    have hp : ‖projFstFinTwo‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Fin.isValue, projFstFinTwo_apply, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        sq_abs, le_add_iff_nonneg_right]
      exact sq_nonneg (z 1)
    nlinarith [norm_nonneg projFstFinTwo, show |(-(1 * (17 / 58) / (1 + 1)) : ℝ)| ≤ 1 by norm_num]
  have hΓ_le : gammaConst A B P (riccatiGain A B R P) ≤ 2 := by
    rw [gammaConst_def, show ‖A‖ = 17 / 58 by rw [opNorm_diagFinTwo_eq_max]; norm_num,
      opNorm_inclFstFinTwo, show ‖P‖ = 1 by rw [opNorm_diagFinTwo_eq_max]; norm_num,
      max_eq_right (by norm_num), max_eq_left hK_norm]
    norm_num
  have hthresh : 3 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * g ≤
      (1 - ζ) / (2 * (A + B ∘L riccatiGain A B R P).stabilityConst ζ) := by
    rw [opNorm_inclFstFinTwo, hτ_eq]
    have hcube := pow_le_pow_left₀ (zero_le_one.trans (one_le_gammaConst A B P _)) hΓ_le 3
    nlinarith [show (0 : ℝ) ≤ g by norm_num [g]]
  have hLtilde_eq : A + B ∘L riccatiGain Atilde Btilde R Ptilde =
      ContinuousLinearMap.diagFinTwo (97087 / 685560) 0 := by
    dsimp only [A, B, Atilde, Btilde, R, Ptilde]; rw [hKtilde_eq]
    ext x i; fin_cases i <;> simp [ContinuousLinearMap.diagFinTwo_apply]; ring
  have hLtilde_rad : gelfandRadius (A + B ∘L riccatiGain Atilde Btilde R Ptilde) < 1 :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hLtilde_eq, opNorm_diagFinTwo_eq_max]; norm_num)
  have hdiff_pos := diagFinTwo_lqrObjective_sub_pos zero_le_one hP_dare hK_eq
    (hL_rad.trans (by norm_num [ζ])) (riccatiGain Atilde Btilde R Ptilde) hKtilde_eq hLtilde_rad
    (by norm_num)
  exact ⟨diagFinTwo_nonneg zero_le_one zero_le_one, diagFinTwo_nonneg (by positivity) zero_le_one,
    le_rfl, hP_dare, hPtilde_dare, hA_err, by simp [B, Btilde, ε]; norm_num, hP_err,
    by norm_num [ε], by norm_num [ε, g], by norm_num [g], hL_rad, by norm_num [ζ],
    hthresh, hdiff_pos⟩

/-- **Counterexample to  when `g(ε) ≥ ε` is omitted:**
there exist `H₁ = EuclideanSpace ℝ (Fin 2)`, `U = EuclideanSpace ℝ (Fin 1)`, operators
`A, Ã, B, B̃, Q, R` with `1 ≤ Q`, `1 ≤ R`, stabilizing DARE solutions `P = P̃` (`1 ≤ P`),
closed-loop spectral radius `gelfandRadius L = 1 / 24 < 1 / 2 = ζ`,
`‖A - Ã‖ ≤ 1 / 4`, `‖B - B̃‖ ≤ 1 / 4`, `‖P - P̃‖ = 0 = g`,
`g ≤ (1 - ζ) / (6 * ‖B‖ * L.stabilityConst ζ * Γ ^ 3)` (hence also with `Γ ^ 2`), and
`‖z₀‖ ≤ 1 = κ`, while `𝒥̂ - 𝒥 > 0` and the bound right-hand side vanishes (`= 0`). -/
theorem exists_counterexample_lqrObjective_of_zero_riccati_error :
    ∃ (A Atilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (B Btilde : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Q P Ptilde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (z₀ : EuclideanSpace ℝ (Fin 2)) (κ ζ ε g : ℝ),
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Q ∧
      (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P ∧
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Ptilde ∧
      riccatiOp A B Q R P = P ∧ riccatiOp Atilde Btilde Q R Ptilde = Ptilde ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ζ ∧ ζ < 1 ∧
      0 < ε ∧ ε < 1 ∧ ‖A - Atilde‖ ≤ ε ∧ ‖B - Btilde‖ ≤ ε ∧
      0 ≤ g ∧ ‖P - Ptilde‖ ≤ g ∧
      g ≤ (1 - ζ) / (6 * ‖B‖ * (A + B ∘L riccatiGain A B R P).stabilityConst ζ *
        (gammaConst A B P (riccatiGain A B R P)) ^ 2) ∧
      g ≤ (1 - ζ) / (6 * ‖B‖ * (A + B ∘L riccatiGain A B R P).stabilityConst ζ *
        (gammaConst A B P (riccatiGain A B R P)) ^ 3) ∧
      0 ≤ κ ∧ ‖z₀‖ ≤ κ ∧
      36 * ‖R‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 9 * g ^ 2 * κ ^ 2 *
        ((A + B ∘L riccatiGain A B R P).stabilityConst ζ) ^ 2 / (1 - ζ ^ 2) <
        lqrObjective A B Q R (riccatiGain Atilde Btilde R Ptilde) z₀ -
          lqrObjective A B Q R (riccatiGain A B R P) z₀ := by
  let A := ContinuousLinearMap.diagFinTwo (1 / 8 : ℝ) 0
  let Atilde := ContinuousLinearMap.diagFinTwo (-1 / 8 : ℝ) 0
  let B := inclFstFinTwo; let Btilde := inclFstFinTwo
  let Q := ContinuousLinearMap.diagFinTwo (191 / 96 : ℝ) 1
  let P := ContinuousLinearMap.diagFinTwo 2 1; let Ptilde := ContinuousLinearMap.diagFinTwo 2 1
  let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨A, Atilde, B, Btilde, Q, P, Ptilde, R, z₀, 1, 1 / 2, 1 / 4, 0, ?_⟩
  obtain ⟨hP_dare, hK_eq, hL_eq⟩ := diagFinTwo_inclFst_dare (1 / 8) (191 / 96) 2
    (by norm_num) (by norm_num)
  obtain ⟨hPtilde_dare, hKtilde_eq, _⟩ := diagFinTwo_inclFst_dare (-1 / 8) (191 / 96) 2
    (by norm_num) (by norm_num)
  have h1Q : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ Q := by
    have hdiff : Q - 1 = ContinuousLinearMap.diagFinTwo (95 / 96) 0 := by
      ext x i; fin_cases i <;> simp [Q, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [← sub_nonneg, hdiff]; exact diagFinTwo_nonneg (by norm_num) le_rfl
  have h1P : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤ P := by
    have hdiff : P - 1 = ContinuousLinearMap.diagFinTwo 1 0 := by
      ext x i; fin_cases i <;> simp [P, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [← sub_nonneg, hdiff]; exact diagFinTwo_nonneg zero_le_one le_rfl
  have hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < 1 / 2 :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hL_eq, opNorm_diagFinTwo_eq_max]; norm_num)
  have hA_err : ‖A - Atilde‖ ≤ 1 / 4 := by
    have hdiff : A - Atilde = ContinuousLinearMap.diagFinTwo (1 / 4) 0 := by
      ext x i; fin_cases i <;> simp [A, Atilde, ContinuousLinearMap.diagFinTwo_apply]; ring
    rw [hdiff, opNorm_diagFinTwo_eq_max]; norm_num
  have hz₀_norm : ‖z₀‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z₀]
  have hτ_pos : 0 ≤ (A + B ∘L riccatiGain A B R P).stabilityConst (1 / 2) :=
    ContinuousLinearMap.stabilityConst_nonneg _ (by norm_num)
  have hΓ_pos := zero_le_one.trans (one_le_gammaConst A B P (riccatiGain A B R P))
  have hLtilde_eq : A + B ∘L riccatiGain Atilde Btilde R Ptilde =
      ContinuousLinearMap.diagFinTwo (5 / 24) 0 := by
    dsimp only [A, B, Atilde, Btilde, R, Ptilde]; rw [hKtilde_eq]
    ext x i; fin_cases i <;> simp [ContinuousLinearMap.diagFinTwo_apply]; ring
  have hLtilde_rad : gelfandRadius (A + B ∘L riccatiGain Atilde Btilde R Ptilde) < 1 :=
    (gelfandRadius_le_norm _).trans_lt (by rw [hLtilde_eq, opNorm_diagFinTwo_eq_max]; norm_num)
  have hdiff_pos := diagFinTwo_lqrObjective_sub_pos (by norm_num) hP_dare hK_eq
    (hL_rad.trans (by norm_num)) (riccatiGain Atilde Btilde R Ptilde) hKtilde_eq hLtilde_rad
    (by norm_num)
  have hzero : 36 * ‖R‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 9 * (0 : ℝ) ^ 2 * 1 ^ 2 *
      ((A + B ∘L riccatiGain A B R P).stabilityConst (1 / 2)) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) = 0 := by
    ring
  refine ⟨h1Q, le_rfl, h1P, h1P, hP_dare, hPtilde_dare, hL_rad, by norm_num, by norm_num,
    by norm_num, hA_err, by simp [B, Btilde], le_rfl, by simp [P, Ptilde], by positivity,
    by positivity, zero_le_one, hz₀_norm, by simpa only [hzero] using hdiff_pos⟩

end ConcreteWitnesses

end Papers.arxiv_2403_02811.KoopmanLQR
