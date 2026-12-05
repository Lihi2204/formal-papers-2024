module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaPotential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Polyak–Łojasiewicz Contraction and Step-Size Counterexamples for `FSPDA-SA`

This module formalizes the one-step expected Lyapunov contraction of `FSPDA-SA` under the global
Polyak–Łojasiewicz condition (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under
standard Lean axioms, together with two genuine-carrier counterexamples on the Bernoulli complete
graph $K_2$ demonstrating:
1. why the Lyapunov step-size conditions must remain coupled as in `IsFspdaSaValidStepSizes`
   rather than uncoupled at $(\alpha_\infty, \eta_\infty, \gamma_\infty)$, and why the extraneous
   $\rho_{\max}$ factor in $\gamma_\infty$ breaks descent even at the exact endpoints; and
2. why the Polyak–Łojasiewicz contraction rate must use $\eta \beta \rho_{\min} / 3$ and
   $\eta \beta / (3 \delta_1 \gamma)$ rather than $\eta \beta / (3 \rho_{\min})$.

## Main declarations

- **Complete-graph $K_2$ counterexample to uncoupled summary step sizes**:
  `fspdaSa_potential_literal_ss_counterexample`.
- **Complete-graph $K_2$ counterexample to the inverted-$\rho_{\min}$ PL rate**:
  `fspdaSa_pl_literal_delta_counterexample`.
- **Sharp Polyak–Łojasiewicz contraction rate and one-step contraction**:
  `fspdaSaPlRate`, `fspdaSaPlRate_def`, `fspdaSaPlRate_at_eight`,
  `fspdaSaPlRate_pos_and_lt_one`, `fspdaSa_pl_contraction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 3 (`\label{assm:pl_main}`,
  lines 565–583) and Appendix C.6 (`\label{app:pl_proof}`, lines 1737–1757):
  `fspdaSaPlRate`, `fspdaSaPlRate_def`, `fspdaSaPlRate_at_eight`,
  `fspdaSaPlRate_pos_and_lt_one`, `fspdaSa_pl_contraction`,
  `fspdaSa_pl_literal_delta_counterexample`.
- Appendix C (`\label{eq:ss_cond}`, lines 1362–1370):
  `fspdaSa_potential_literal_ss_counterexample`.

## Formalization Notes

- In `\label{eq:ss_cond}` (lines 1362–1370), decoupling $\alpha \le \alpha_\infty$,
  $\eta \le \eta_\infty$, $\gamma \le \gamma_\infty$ allows small positive $\gamma \ll \eta_\infty$
  to violate $\eta \beta \le \gamma$ (`fspdaSa_potential_literal_ss_counterexample`, part 1 at
  $p = 1/2$), while retaining $\rho_{\max} / (2\sigma_A^2)$ in $\gamma_\infty$ violates expected
  Lyapunov descent even at the exact endpoints $(\alpha_\infty, \eta_\infty, \gamma_\infty)$ when
  $\rho_{\max} < 1$ (`fspdaSa_potential_literal_ss_counterexample`, part 2 at $p = 1/10$).
- In `\label{cor:pl_main}` (line 577 and line 1756), bounding
  $\delta (b / \rho_{\min} + b c + d / 2) \le a \eta^2$ with $b = a \eta / \beta$ and
  $c \le \delta_1 \gamma$ requires $\delta \le \eta \beta \rho_{\min} / 3$,
  $\delta \le \eta \beta / (3 \delta_1 \gamma)$, and $\delta \le 2\eta / (3\delta_1)$ ($= \eta / 12$
  at $\delta_1 = 8$), whereas the displayed formula writes $\eta \beta / (3 \rho_{\min})$ with
  $\rho_{\min}$ inverted (`fspdaSa_pl_literal_delta_counterexample`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Private Two-Node $K_2$ Helpers -/

private def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ c

@[simp] private theorem vec1_apply (c : ℝ) (k : Fin 1) : vec1 c k = c := rfl

private theorem single_zero_eq_vec1 (c : ℝ) :
    EuclideanSpace.single (0 : Fin 1) c = vec1 c := by
  ext k; fin_cases k; simp [vec1]

private theorem norm_vec1_sq (c : ℝ) : ‖vec1 c‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, vec1_apply, Real.norm_eq_abs, sq_abs]

private def pairVec (u w : ℝ) : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  ofAgentBlocks ![vec1 u, vec1 w]

private theorem pairVec_apply_zero (u w : ℝ) : pairVec u w (0, 0) = u := rfl
private theorem pairVec_apply_one (u w : ℝ) : pairVec u w (1, 0) = w := rfl

private theorem pairVec_smul (s u w : ℝ) : s • pairVec u w = pairVec (s * u) (s * w) := by
  ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
    simp [pairVec_apply_zero, pairVec_apply_one]

private theorem pairVec_sub (u₁ w₁ u₂ w₂ : ℝ) :
    pairVec u₁ w₁ - pairVec u₂ w₂ = pairVec (u₁ - u₂) (w₁ - w₂) := by
  ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
    simp [pairVec_apply_zero, pairVec_apply_one]

private theorem netAvg_pairVec (u w : ℝ) :
    netAvg (pairVec u w) = vec1 ((u + w) / 2) := by
  ext k; fin_cases k
  simp only [netAvg_apply, Fin.sum_univ_two, pairVec, ofAgentBlocks_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec1_apply]; ring

private theorem weightedNormSq_consensusMat_pairVec (u w : ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (pairVec u w) =
      (u - (u + w) / 2) ^ 2 + (w - (u + w) / 2) ^ 2 := by
  rw [weightedNormSq_consensusMat_eq_sum (by decide), Fin.sum_univ_two, netAvg_pairVec]
  have hsub : ∀ a b : ℝ, vec1 a - vec1 b = vec1 (a - b) := fun a b ↦ by ext; rfl
  simp only [pairVec, agentBlock_ofAgentBlocks, Matrix.cons_val_zero, Matrix.cons_val_one,
    hsub, norm_vec1_sq]

private theorem toEuclideanLin_consensusMat_pairVec (u w : ℝ) :
    (consensusMat 2 1).toEuclideanLin (pairVec u w) = pairVec ((u - w) / 2) ((w - u) / 2) := by
  rw [toEuclideanLin_consensusMat_of_pos (by decide), netAvg_pairVec]
  ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
    simp [pairVec_apply_zero, pairVec_apply_one] <;> ring

private theorem weightedInner_consensusMat_pairVec (u w r s : ℝ) :
    (consensusMat 2 1).weightedInner (pairVec u w) (pairVec r s) =
      (u - w) * (r - s) / 2 := by
  rw [Matrix.weightedInner_def, toEuclideanLin_consensusMat_pairVec, PiLp.inner_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial, pairVec_apply_zero, pairVec_apply_one]; ring

private theorem toEuclideanLin_lap_top_k2_pairVec (u w : ℝ) :
    ((graphIncidence (completeOrientation 2) 1)ᵀ *
      graphIncidence (completeOrientation 2) 1).toEuclideanLin (pairVec u w) =
      pairVec (u - w) (w - u) := by
  rw [graphIncidence_transpose_mul_self (isOrientationOf_completeOrientation 2),
    lapMatrix_top_eq_smul_centeringProj 2]
  have hsmul : (((2 : ℕ) : ℝ) • Matrix.centeringProj (Fin 2)) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((2 : ℕ) : ℝ) • consensusMat 2 1 := by
    rw [consensusMat_def, Matrix.smul_kronecker]
  rw [hsmul, map_smul, LinearMap.smul_apply, toEuclideanLin_consensusMat_pairVec, pairVec_smul]
  ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
    simp [pairVec_apply_zero, pairVec_apply_one] <;> ring

private theorem weightedNormSq_lapPinv_eq_of_rho_eq {E : Type*} [Fintype E]
    {n d : ℕ} {ρ bar_ρ_min bar_ρ_max : ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hspec : HasSpectralGap ρ ρ bar_ρ_min bar_ρ_max A R)
    (v : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R)).weightedNormSq v =
      ρ⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq v := by
  have hlow := matWeightedNormSq_le_of_le hspec.inv_rho_max_le_lapPinv v
  have hupp := matWeightedNormSq_le_of_le hspec.lapPinv_le_inv_rho_min v
  rw [matWeightedNormSq_smul_mat] at hlow hupp
  exact le_antisymm hupp hlow

private theorem k2_quad_assumptions (L : ℝ) (hL : 0 < L) :
    let P_i : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (L / 2) * ‖z‖ ^ 2
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ L • z
    let stocGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ z _ ↦ L • z
    let σ : Fin 2 → ℝ := fun _ ↦ 0
    IsSmoothLowerBounded L 0 f gradf ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      TauCeti.IsPolyakLojasiewicz L 0 (globalObj f) (globalGrad gradf) := by
  intro P_i f gradf stocGrad σ
  have hf_eq : ∀ i, f i = fun z : EuclideanSpace ℝ (Fin 1) ↦ L * (‖z‖ ^ 2 / 2) := fun _ ↦ by
    ext z; dsimp only [f]; ring
  have hsmooth : IsSmoothLowerBounded L 0 f gradf := by
    refine ⟨fun i ↦ ⟨hL.le, fun z ↦ ?_, fun x y ↦ ?_⟩, fun _ z ↦ by dsimp only [f]; positivity⟩
    · rw [hf_eq i]
      have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ z) z :=
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt z
      exact (hf0.const_mul L).congr_fderiv (by rw [map_smul])
    · dsimp only [gradf]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
  have hvar : HasBoundedGradVar P_i gradf stocGrad σ :=
    ⟨fun _ ↦ measurable_fst.const_smul L, fun _ z ↦ integrable_const (L • z),
      fun _ _ ↦ by simp [P_i, stocGrad, gradf], fun _ _ ↦ by simp [stocGrad, gradf],
      fun _ ↦ le_rfl, fun _ _ ↦ by simp [stocGrad, gradf, σ]⟩
  refine ⟨hsmooth, hvar, hL, fun z ↦ ⟨?_, ?_⟩⟩
  · have hobj : globalObj f z = (L / 2) * ‖z‖ ^ 2 := by
      rw [globalObj_def, Fin.sum_univ_two]; dsimp only [f]; ring
    rw [hobj]; positivity
  · have hobj : globalObj f z = (L / 2) * ‖z‖ ^ 2 := by
      rw [globalObj_def, Fin.sum_univ_two]; dsimp only [f]; ring
    have hgrad : globalGrad gradf z = L • z := by
      rw [globalGrad_def, Fin.sum_univ_two]; dsimp only [gradf]; ext k; simp; ring
    rw [hobj, hgrad, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]; linarith

/-! ### 2. Counterexamples on $K_2$ for Summary Step Sizes and Inverted-$\rho_{\min}$ PL Rate -/

private theorem k2_unit_quad_step_eval {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (α η γ : ℝ) :
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let P_a : Measure Bool := bernoulliBoolMeasure p hp1
    let P_i : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ (1 : ℝ) • z
    let stocGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ z _ ↦ (1 : ℝ) • z
    let R := expectedMask P_a uniformBoolMask
    let b := 1 * η / 1
    let d_coef := 8 * η * 1
    let c := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
    let x₀ := ofAgentBlocks ![EuclideanSpace.single (0 : Fin 1) 1,
      EuclideanSpace.single (0 : Fin 1) (-1)]
    let lam₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) := 0
    fspdaSaPointPotential 1 b c d_coef α η f gradf A R x₀ lam₀ = 2 ∧
    ∫ ω : (Fin 2 → Unit) × Bool,
      fspdaSaPointPotential 1 b c d_coef α η f gradf A R
        (fspdaSaPrimalStep α η γ A x₀ lam₀ (stackedStocGrad stocGrad x₀ ω.1)
          (uniformBoolMask ω.2))
        (fspdaSaDualStep 1 A x₀ lam₀ (uniformBoolMask ω.2))
      ∂((Measure.pi P_i).prod P_a) =
      (p : ℝ) * (2 * (1 - α - 2 * γ) ^ 2 + 8 * b * (((p : ℝ) * 2)⁻¹ + c) +
          4 * d_coef * (1 - α - 2 * γ)) +
        (1 - (p : ℝ)) * (2 * (1 - α) ^ 2) := by
  intro D A P_a P_i f gradf stocGrad R b d_coef c x₀ lam₀
  obtain ⟨hspec, _⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
    (n := 2) (d := 1) (by decide) D (isOrientationOf_completeOrientation 2) hp0 hp1
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hspec
  have hx₀ : x₀ = pairVec 1 (-1) := by
    dsimp only [x₀]; rw [single_zero_eq_vec1, single_zero_eq_vec1]; rfl
  have havg_pair : ∀ s : ℝ, netAvg (pairVec s (-s)) = 0 := fun s ↦ by
    rw [netAvg_pairVec, add_neg_cancel, zero_div]; ext k; rfl
  have hf0 : ∀ z : EuclideanSpace ℝ (Fin 1), z = 0 → globalObj f z = 0 := by
    intro z hz; subst hz; simp [globalObj_def, f]
  have hsg0 : stackedGrad gradf (oneTensor 2 0) = 0 := by
    ext ⟨i, k⟩; simp [stackedGrad_def, gradf]
  have hKx₀ :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (pairVec 1 (-1)) = 2 := by
    rw [weightedNormSq_consensusMat_pairVec]; norm_num
  have hF0 : fspdaSaPointPotential 1 b c d_coef α η f gradf A R x₀ lam₀ = 2 := by
    rw [hx₀, fspdaSaPointPotential_def, havg_pair 1, hf0 _ rfl, hKx₀]
    have hv0 : dualTrackVec α η gradf A (pairVec 1 (-1)) lam₀ = 0 := by
      rw [dualTrackVec_def, havg_pair 1, hsg0, smul_zero, add_zero]; simp [lam₀]
    rw [hv0, ContinuousLinearMap.weightedNormSq_zero, Matrix.weightedInner_zero_right]; ring
  refine ⟨hF0, ?_⟩
  have hstoc_x₀ : ∀ u : Fin 2 → Unit, stackedStocGrad stocGrad x₀ u = pairVec 1 (-1) := fun u ↦ by
    rw [hx₀]; ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
      simp [stackedStocGrad_def, stocGrad, pairVec_apply_zero, pairVec_apply_one]
  let g_b : Bool → ℝ := fun e ↦
    fspdaSaPointPotential 1 b c d_coef α η f gradf A R
      (fspdaSaPrimalStep α η γ A (pairVec 1 (-1)) lam₀ (pairVec 1 (-1)) (uniformBoolMask e))
      (fspdaSaDualStep 1 A (pairVec 1 (-1)) lam₀ (uniformBoolMask e))
  have hint_eq : (fun ω : (Fin 2 → Unit) × Bool ↦
      fspdaSaPointPotential 1 b c d_coef α η f gradf A R
        (fspdaSaPrimalStep α η γ A x₀ lam₀ (stackedStocGrad stocGrad x₀ ω.1)
          (uniformBoolMask ω.2))
        (fspdaSaDualStep 1 A x₀ lam₀ (uniformBoolMask ω.2))) =
      fun ω ↦ (fun _ : Fin 2 → Unit ↦ (1 : ℝ)) ω.1 * g_b ω.2 := by
    ext ω; simp only [hstoc_x₀, one_mul, g_b]; rw [hx₀]
  rw [hint_eq, integral_prod_mul (fun _ : Fin 2 → Unit ↦ (1 : ℝ)) g_b,
    integral_const, probReal_univ, one_smul, one_mul, integral_bernoulliBoolMeasure p hp1 g_b]
  have hrand_t : randIncidence A (uniformBoolMask true) = A := by ext q r; simp
  have hrand_f : randIncidence A (uniformBoolMask false) = 0 := by ext q r; simp
  have hg_t : g_b true =
      2 * (1 - α - 2 * γ) ^ 2 + 8 * b * (((p : ℝ) * 2)⁻¹ + c) + 4 * d_coef * (1 - α - 2 * γ) := by
    dsimp only [g_b, lam₀]
    have hx1 : fspdaSaPrimalStep α η γ A (pairVec 1 (-1)) 0 (pairVec 1 (-1))
        (uniformBoolMask true) =
        pairVec (1 - α - 2 * γ) (-(1 - α - 2 * γ)) := by
      rw [fspdaSaPrimalStep_def, map_zero, smul_zero, sub_zero, hrand_t,
        toEuclideanLin_lap_top_k2_pairVec, pairVec_smul, pairVec_smul, pairVec_sub, pairVec_sub]
      congr 1 <;> ring
    have hv1 : dualTrackVec α η gradf A (pairVec (1 - α - 2 * γ) (-(1 - α - 2 * γ)))
        (fspdaSaDualStep 1 A (pairVec 1 (-1)) 0 (uniformBoolMask true)) = pairVec 2 (-2) := by
      rw [dualTrackVec_def, havg_pair, hsg0, smul_zero, add_zero,
        toEuclideanLin_transpose_fspdaSaDualStep, map_zero, fspdaSaHatDualStep_def,
        zero_add, one_smul, hrand_t, toEuclideanLin_lap_top_k2_pairVec]
      congr 1 <;> norm_num
    rw [fspdaSaPointPotential_def, hx1, hv1, havg_pair, hf0 _ rfl,
      weightedNormSq_consensusMat_pairVec, matWeightedNormSq_add_mat,
      weightedNormSq_lapPinv_eq_of_rho_eq hspec, matWeightedNormSq_smul_mat,
      weightedNormSq_consensusMat_pairVec, weightedInner_consensusMat_pairVec]
    ring
  have hg_f : g_b false = 2 * (1 - α) ^ 2 := by
    dsimp only [g_b, lam₀]
    have hx1 : fspdaSaPrimalStep α η γ A (pairVec 1 (-1)) 0 (pairVec 1 (-1))
        (uniformBoolMask false) = pairVec (1 - α) (-(1 - α)) := by
      rw [fspdaSaPrimalStep_def, map_zero, smul_zero, sub_zero, hrand_f,
        Matrix.mul_zero, map_zero, LinearMap.zero_apply, smul_zero, sub_zero,
        pairVec_smul, pairVec_sub]
      congr 1 <;> ring
    have hv1 : dualTrackVec α η gradf A (pairVec (1 - α) (-(1 - α)))
        (fspdaSaDualStep 1 A (pairVec 1 (-1)) 0 (uniformBoolMask false)) = 0 := by
      rw [dualTrackVec_def, havg_pair, hsg0, smul_zero, add_zero,
        toEuclideanLin_transpose_fspdaSaDualStep, map_zero, fspdaSaHatDualStep_def,
        zero_add, one_smul, hrand_f, Matrix.mul_zero, map_zero, LinearMap.zero_apply]
    rw [fspdaSaPointPotential_def, hx1, hv1, havg_pair, hf0 _ rfl,
      weightedNormSq_consensusMat_pairVec, ContinuousLinearMap.weightedNormSq_zero,
      Matrix.weightedInner_zero_right]
    ring
  rw [hg_t, hg_f]; simp only [smul_eq_mul]

/-- Counterexample on the Bernoulli complete graph $K_2$ ($n = 2, d = 1$, $f_i(z) = \frac{1}{2}
\|z\|^2$, $L = 1, f_\star = 0, \sigma = 0, a = 1, \beta = 1, \delta_1 = 8$) at $\mathbf{x}_0 =
(1, -1), \bm{\lambda}_0 = \mathbf{0}$ showing:
1. at $p = 1/2$, choosing $\alpha = \alpha_\infty, \eta = \eta_\infty$ and $\gamma = 10^{-8} \le
   \gamma_\infty$ satisfies all uncoupled summary inequalities yet strictly increases the expected
   Lyapunov potential ($\mathbb{E}[F_1] > F_0 = 2$); and
2. at $p = 1/10$, even the exact summary endpoints $\gamma = \gamma_\infty$, $\eta = \eta_\infty$,
   $\alpha = \alpha_\infty$ strictly increase the expected Lyapunov potential ($\mathbb{E}[F_1] >
   F_0 = 2$). -/
theorem fspdaSa_potential_literal_ss_counterexample :
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let P_i : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ (1 : ℝ) • z
    let stocGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ z _ ↦ (1 : ℝ) • z
    let σ : Fin 2 → ℝ := fun _ ↦ 0
    let x₀ := ofAgentBlocks ![EuclideanSpace.single (0 : Fin 1) 1,
      EuclideanSpace.single (0 : Fin 1) (-1)]
    let lam₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) := 0
    let γ_inf (ρ_min ρ_max σ_A : ℝ) : ℝ :=
      (ρ_min / ρ_max ^ 2) * min 1 (ρ_max / (2 * σ_A ^ 2))
    let η_inf (ρ_min ρ_max bar_ρ_max δ_1 γ_i : ℝ) : ℝ :=
      (ρ_min ^ 2 / (64 * δ_1 ^ 2 * bar_ρ_max ^ 2 * ρ_max ^ 2)) * γ_i
    let α_inf (ρ_min a δ_1 η_i γ_i : ℝ) : ℝ :=
      (γ_i * ρ_min / (80 * δ_1 * Real.sqrt 2)) *
        min a (min (η_i * ρ_min) (Real.sqrt (η_i * ρ_min / a)))
    IsSmoothLowerBounded 1 0 f gradf ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      (let p1 : ℝ≥0 := 1 / 2
       let hp1 : p1 ≤ 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
       let P_a1 := bernoulliBoolMeasure p1 hp1
       let R1 := expectedMask P_a1 uniformBoolMask
       let γ_i1 := γ_inf 1 1 1
       let η1 := η_inf 1 1 2 8 γ_i1
       let α1 := α_inf 1 1 8 η1 γ_i1
       let γ1 : ℝ := (10 : ℝ)⁻¹ ^ 8
       let b1 := 1 * η1 / 1
       let d1 := 8 * η1 * 1
       let c1 := ((η1 * 1 + γ1) * d1 - 2 * η1 * γ1 * 1) / (2 * 1 * b1)
       HasSpectralGap 1 1 2 2 A R1 ∧
         HasBoundedGraphVar P_a1 uniformBoolMask A 1 ∧
         0 < α1 ∧ α1 ≤ α_inf 1 1 8 η1 γ_i1 ∧
         0 < η1 ∧ η1 ≤ η_inf 1 1 2 8 γ_i1 ∧
         0 < γ1 ∧ γ1 ≤ γ_i1 ∧
         fspdaSaPointPotential 1 b1 c1 d1 α1 η1 f gradf A R1 x₀ lam₀ <
           ∫ ω : (Fin 2 → Unit) × Bool,
             fspdaSaPointPotential 1 b1 c1 d1 α1 η1 f gradf A R1
               (fspdaSaPrimalStep α1 η1 γ1 A x₀ lam₀
                 (stackedStocGrad stocGrad x₀ ω.1) (uniformBoolMask ω.2))
               (fspdaSaDualStep 1 A x₀ lam₀ (uniformBoolMask ω.2))
             ∂((Measure.pi P_i).prod P_a1)) ∧
      (let p2 : ℝ≥0 := 1 / 10
       let hp2 : p2 ≤ 1 := by exact_mod_cast (by norm_num : (1 / 10 : ℝ) ≤ 1)
       let P_a2 := bernoulliBoolMeasure p2 hp2
       let R2 := expectedMask P_a2 uniformBoolMask
       let γ2 := γ_inf (1 / 5) (1 / 5) (3 / 5)
       let η2 := η_inf (1 / 5) (1 / 5) 2 8 γ2
       let α2 := α_inf (1 / 5) 1 8 η2 γ2
       let b2 := 1 * η2 / 1
       let d2 := 8 * η2 * 1
       let c2 := ((η2 * 1 + γ2) * d2 - 2 * η2 * γ2 * 1) / (2 * 1 * b2)
       HasSpectralGap (1 / 5) (1 / 5) 2 2 A R2 ∧
         HasBoundedGraphVar P_a2 uniformBoolMask A (3 / 5) ∧
         0 < α2 ∧ 0 < η2 ∧ 0 < γ2 ∧
         fspdaSaPointPotential 1 b2 c2 d2 α2 η2 f gradf A R2 x₀ lam₀ <
           ∫ ω : (Fin 2 → Unit) × Bool,
             fspdaSaPointPotential 1 b2 c2 d2 α2 η2 f gradf A R2
               (fspdaSaPrimalStep α2 η2 γ2 A x₀ lam₀
                 (stackedStocGrad stocGrad x₀ ω.1) (uniformBoolMask ω.2))
               (fspdaSaDualStep 1 A x₀ lam₀ (uniformBoolMask ω.2))
             ∂((Measure.pi P_i).prod P_a2)) := by
  intro D A P_i f gradf stocGrad σ x₀ lam₀ γ_inf η_inf α_inf
  obtain ⟨hsmooth, hvar, _⟩ := k2_quad_assumptions 1 zero_lt_one
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hsmooth, hvar, ?_, ?_⟩
  · dsimp only
    let p1 : ℝ≥0 := 1 / 2
    have hp1_coe : (p1 : ℝ) = 1 / 2 := by push_cast [p1]; norm_num
    have hp1_pos : 0 < p1 := NNReal.coe_pos.mp (by rw [hp1_coe]; norm_num)
    have hp1_le : p1 ≤ 1 := NNReal.coe_le_coe.mp (by rw [hp1_coe]; push_cast; norm_num)
    obtain ⟨hspec1, hvarA1⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
      (n := 2) (d := 1) (by decide) D (isOrientationOf_completeOrientation 2) hp1_pos hp1_le
    rw [hp1_coe, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num] at hspec1
    have hsig1 : Real.sqrt ((p1 : ℝ) * (1 - (p1 : ℝ))) * ((2 : ℕ) : ℝ) = 1 := by
      rw [hp1_coe, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; push_cast; norm_num
    rw [hsig1] at hvarA1
    let γ_i1 := γ_inf 1 1 1
    let η1 := η_inf 1 1 2 8 γ_i1
    let α1 := α_inf 1 1 8 η1 γ_i1
    let γ1 : ℝ := (10 : ℝ)⁻¹ ^ 8
    have hγ_i1 : γ_i1 = 1 / 2 := by dsimp only [γ_i1, γ_inf]; norm_num
    have hη1 : η1 = 1 / 32768 := by dsimp only [η1, η_inf]; rw [hγ_i1]; norm_num
    have hmin1 : min (1 : ℝ) (min (η1 * 1) (Real.sqrt (η1 * 1 / 1))) = 1 / 32768 := by
      rw [hη1]
      have hsq_ge : (1 / 32768 : ℝ) * 1 ≤ Real.sqrt ((1 / 32768 : ℝ) * 1 / 1) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      rw [min_eq_left hsq_ge]; norm_num
    have hα1_pos : 0 < α1 := by dsimp only [α1, α_inf]; rw [hγ_i1, hmin1]; positivity
    have hα1_lt : α1 < (10 : ℝ)⁻¹ ^ 6 := by
      dsimp only [α1, α_inf]; rw [hγ_i1, hmin1]
      have hden : (640 : ℝ) < 80 * 8 * Real.sqrt 2 := by nlinarith only [hsqrt2_gt1]
      have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2 * 1)
        (by norm_num : (0 : ℝ) < 640) hden
      nlinarith only [hdiv]
    obtain ⟨hF0_1, hF1_1⟩ := k2_unit_quad_step_eval hp1_pos hp1_le α1 η1 γ1
    refine ⟨hspec1, hvarA1, hα1_pos, le_rfl,
      by dsimp only [η_inf, γ_inf]; norm_num, le_rfl,
      by norm_num, by dsimp only [γ_inf]; norm_num, ?_⟩
    change fspdaSaPointPotential 1 (1 * η1 / 1)
        (((η1 * 1 + γ1) * (8 * η1 * 1) - 2 * η1 * γ1 * 1) / (2 * 1 * (1 * η1 / 1)))
        (8 * η1 * 1) α1 η1 f gradf A (expectedMask (bernoulliBoolMeasure p1 hp1_le) uniformBoolMask)
        x₀ lam₀ < _
    rw [hF0_1, hF1_1, hp1_coe]
    have hc1 : ((η1 * 1 + γ1) * (8 * η1 * 1) - 2 * η1 * γ1 * 1) / (2 * 1 * (1 * η1 / 1)) =
        4 * η1 + 3 * γ1 := by rw [hη1]; dsimp only [γ1]; norm_num
    rw [hc1, hη1]; dsimp only [γ1]
    nlinarith only [hα1_pos, hα1_lt]
  · dsimp only
    let p2 : ℝ≥0 := 1 / 10
    have hp2_coe : (p2 : ℝ) = 1 / 10 := by push_cast [p2]; norm_num
    have hp2_pos : 0 < p2 := NNReal.coe_pos.mp (by rw [hp2_coe]; norm_num)
    have hp2_le : p2 ≤ 1 := NNReal.coe_le_coe.mp (by rw [hp2_coe]; push_cast; norm_num)
    obtain ⟨hspec2, hvarA2⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
      (n := 2) (d := 1) (by decide) D (isOrientationOf_completeOrientation 2) hp2_pos hp2_le
    rw [hp2_coe, show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num] at hspec2
    have hsig2 : Real.sqrt ((p2 : ℝ) * (1 - (p2 : ℝ))) * ((2 : ℕ) : ℝ) = 3 / 5 := by
      rw [hp2_coe, show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; push_cast; norm_num
    rw [hsig2] at hvarA2
    let γ2 := γ_inf (1 / 5) (1 / 5) (3 / 5)
    let η2 := η_inf (1 / 5) (1 / 5) 2 8 γ2
    let α2 := α_inf (1 / 5) 1 8 η2 γ2
    have hγ2 : γ2 = 25 / 18 := by dsimp only [γ2, γ_inf]; norm_num
    have hη2 : η2 = 25 / 294912 := by dsimp only [η2, η_inf]; rw [hγ2]; norm_num
    have hmin2 : min (1 : ℝ) (min (η2 * (1 / 5)) (Real.sqrt (η2 * (1 / 5) / 1))) = 5 / 294912 := by
      rw [hη2]
      have hsq_ge : (25 / 294912 : ℝ) * (1 / 5) ≤ Real.sqrt ((25 / 294912 : ℝ) * (1 / 5) / 1) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      rw [min_eq_left hsq_ge]; norm_num
    have hα2_pos : 0 < α2 := by dsimp only [α2, α_inf]; rw [hγ2, hmin2]; positivity
    have hα2_lt : α2 < (10 : ℝ)⁻¹ ^ 6 := by
      dsimp only [α2, α_inf]; rw [hγ2, hmin2]
      have hden : (640 : ℝ) < 80 * 8 * Real.sqrt 2 := by nlinarith only [hsqrt2_gt1]
      have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 25 / 18 * (1 / 5))
        (by norm_num : (0 : ℝ) < 640) hden
      nlinarith only [hdiv]
    obtain ⟨hF0_2, hF1_2⟩ := k2_unit_quad_step_eval hp2_pos hp2_le α2 η2 γ2
    refine ⟨hspec2, hvarA2, hα2_pos,
      by dsimp only [η_inf, γ_inf]; norm_num, by dsimp only [γ_inf]; norm_num, ?_⟩
    change fspdaSaPointPotential 1 (1 * η2 / 1)
        (((η2 * 1 + γ2) * (8 * η2 * 1) - 2 * η2 * γ2 * 1) / (2 * 1 * (1 * η2 / 1)))
        (8 * η2 * 1) α2 η2 f gradf A (expectedMask (bernoulliBoolMeasure p2 hp2_le) uniformBoolMask)
        x₀ lam₀ < _
    rw [hF0_2, hF1_2, hp2_coe]
    have hc2 : ((η2 * 1 + γ2) * (8 * η2 * 1) - 2 * η2 * γ2 * 1) / (2 * 1 * (1 * η2 / 1)) =
        4 * η2 + 3 * γ2 := by rw [hη2, hγ2]; norm_num
    rw [hc2, hη2, hγ2]
    nlinarith only [hα2_pos, hα2_lt]

/-- Counterexample on the Bernoulli complete graph $K_2$ ($n = 2, d = 1$, $p = 1/500$,
$\rho_{\min} = \rho_{\max} = 1/250$, $\bar{\rho}_{\max} = 2$, $\sigma_A = \sqrt{499}/250$,
deterministic quadratic objectives $f_i(z) = \frac{L}{2}\|z\|^2$ with $L = \mu = 10^8$,
$f_\star = 0, \sigma = 0$) showing that all standing assumptions, `TauCeti.IsPolyakLojasiewicz`, and
`IsFspdaSaValidStepSizes` hold at $a = 1, \beta = 1, \delta_1 = 8, \gamma = 1/4, \eta = 10^{-18},
\alpha = 10^{-26}$ with $\delta_{\mathrm{lit}} = \min\{\alpha\mu/4, \gamma\rho_{\min}/16,
\eta\beta/(3\rho_{\min}), \eta/12\} \in (0, 1)$, yet at $\mathbf{x}_0 = \mathbf{0}$,
$\mathbf{A}^\top \bm{\lambda}_0 = (1, -1)$ the literal contraction bound fails strictly
($\mathbb{E}[F_1 - f_\star] > (1 - \delta_{\mathrm{lit}})(F_0 - f_\star) + \mathbb{C}_\sigma
\alpha^2 \bar{\sigma}^2 / n$). -/
theorem fspdaSa_pl_literal_delta_counterexample :
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let p : ℝ≥0 := 1 / 500
    let hp1 : p ≤ 1 := by exact_mod_cast (by norm_num : (1 / 500 : ℝ) ≤ 1)
    let P_a : Measure Bool := bernoulliBoolMeasure p hp1
    let P_i : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let L : ℝ := 10 ^ 8
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (L / 2) * ‖z‖ ^ 2
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ L • z
    let stocGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ z _ ↦ L • z
    let σ : Fin 2 → ℝ := fun _ ↦ 0
    let ρ_min : ℝ := 1 / 250
    let ρ_max : ℝ := 1 / 250
    let bar_ρ_min : ℝ := 2
    let bar_ρ_max : ℝ := 2
    let σ_A : ℝ := Real.sqrt 499 / 250
    let a : ℝ := 1
    let β : ℝ := 1
    let δ_1 : ℝ := 8
    let γ : ℝ := 1 / 4
    let η : ℝ := (10 : ℝ)⁻¹ ^ 18
    let α : ℝ := (10 : ℝ)⁻¹ ^ 26
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    let R := expectedMask P_a uniformBoolMask
    let δ_lit := min (min (α * L / 4) (γ * ρ_min / 16)) (min (η * β / (3 * ρ_min)) (η / 12))
    let x₀ : EuclideanSpace ℝ (Fin 2 × Fin 1) := 0
    let lam₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) :=
      (1 / 2 : ℝ) • A.toEuclideanLin
        (ofAgentBlocks ![EuclideanSpace.single (0 : Fin 1) 1,
          EuclideanSpace.single (0 : Fin 1) (-1)])
    IsSmoothLowerBounded L 0 f gradf ∧
      HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      HasBoundedGraphVar P_a uniformBoolMask A σ_A ∧
      TauCeti.IsPolyakLojasiewicz L 0 (globalObj f) (globalGrad gradf) ∧
      IsFspdaSaValidStepSizes 2 L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ ∧
      0 < δ_lit ∧ δ_lit < 1 ∧
      (1 - δ_lit) * (fspdaSaPointPotential a b c d_coef α η f gradf A R x₀ lam₀ - 0) +
        fspdaSaNoiseConst 2 L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / 2 <
        ∫ ω : (Fin 2 → Unit) × Bool,
          (fspdaSaPointPotential a b c d_coef α η f gradf A R
            (fspdaSaPrimalStep α η γ A x₀ lam₀
              (stackedStocGrad stocGrad x₀ ω.1) (uniformBoolMask ω.2))
            (fspdaSaDualStep β A x₀ lam₀ (uniformBoolMask ω.2)) - 0)
          ∂((Measure.pi P_i).prod P_a) := by
  intro D A p hp1 P_a P_i L f gradf stocGrad σ ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A
    a β δ_1 γ η α b d_coef c R δ_lit x₀ lam₀
  have hp_coe : (p : ℝ) = 1 / 500 := by push_cast [p]; norm_num
  have hp0 : 0 < p := NNReal.coe_pos.mp (by rw [hp_coe]; norm_num)
  obtain ⟨hsmooth, hvar, hpl⟩ := k2_quad_assumptions L (by norm_num)
  obtain ⟨hspec, hvarA⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
    (n := 2) (d := 1) (by decide) D (isOrientationOf_completeOrientation 2) hp0 hp1
  rw [hp_coe, show (1 / 500 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 250 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num] at hspec
  have hsig : Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * ((2 : ℕ) : ℝ) = Real.sqrt 499 / 250 := by
    rw [hp_coe, show (1 / 500 : ℝ) * (1 - 1 / 500) = 499 / 500 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; push_cast; ring
  rw [hsig] at hvarA
  have hσA_sq : σ_A ^ 2 = 499 / 62500 := by
    dsimp only [σ_A]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hσA_lt : σ_A < 1 / 10 := by
    dsimp only [σ_A]
    have h499 : Real.sqrt 499 < 25 := by
      rw [show (25 : ℝ) = Real.sqrt (25 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith only [h499]
  have hvalid : IsFspdaSaValidStepSizes 2 L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ := by
    rw [isFspdaSaValidStepSizes_iff]
    have h10 : 2 * σ_A ^ 2 * γ ≤ ρ_min := by rw [hσA_sq]; dsimp only [γ, ρ_min]; norm_num
    have h11 : γ * σ_A ≤ 1 := by dsimp only [γ]; linarith only [hσA_lt]
    dsimp only [L, ρ_min, ρ_max, bar_ρ_max, a, δ_1, α, β, η, γ]
    push_cast
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, h10, h11, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hδ_eq : δ_lit = η / 12 := by dsimp only [δ_lit, α, L, γ, ρ_min, η, β]; norm_num
  refine ⟨hsmooth, hspec, hvar, hvarA, hpl, hvalid,
    by rw [hδ_eq]; dsimp only [η]; norm_num, by rw [hδ_eq]; dsimp only [η]; norm_num, ?_⟩
  have hhat_lam₀ : Aᵀ.toEuclideanLin lam₀ = pairVec 1 (-1) := by
    dsimp only [lam₀]
    rw [single_zero_eq_vec1, single_zero_eq_vec1]
    change Aᵀ.toEuclideanLin ((1 / 2 : ℝ) • A.toEuclideanLin (pairVec 1 (-1))) = pairVec 1 (-1)
    rw [map_smul, ← toEuclideanLin_mul, toEuclideanLin_lap_top_k2_pairVec, pairVec_smul]
    congr 1 <;> norm_num
  have havg_pair : ∀ s : ℝ, netAvg (pairVec s (-s)) = 0 := fun s ↦ by
    rw [netAvg_pairVec, add_neg_cancel, zero_div]; ext k; rfl
  have hf0 : globalObj f 0 = 0 := by simp [globalObj_def, f]
  have hsg0 : stackedGrad gradf (oneTensor 2 0) = 0 := by
    ext ⟨i, k⟩; simp [stackedGrad_def, gradf]
  have hv₀ : dualTrackVec α η gradf A x₀ lam₀ = pairVec 1 (-1) := by
    rw [dualTrackVec_def, show netAvg x₀ = 0 by simp [x₀], hsg0, smul_zero, add_zero, hhat_lam₀]
  have hx₁_eq : ∀ ω : (Fin 2 → Unit) × Bool,
      fspdaSaPrimalStep α η γ A x₀ lam₀
        (stackedStocGrad stocGrad x₀ ω.1) (uniformBoolMask ω.2) = pairVec (-η) η := fun ω ↦ by
    have hstoc0 : stackedStocGrad stocGrad x₀ ω.1 = 0 := by
      ext ⟨i, k⟩; simp [stackedStocGrad_def, stocGrad, x₀]
    rw [fspdaSaPrimalStep_def, hstoc0, smul_zero, sub_zero, hhat_lam₀]
    dsimp only [x₀]
    rw [map_zero, smul_zero, sub_zero, zero_sub]
    ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
      simp [pairVec_apply_zero, pairVec_apply_one]
  have hlam₁_eq : ∀ ω : (Fin 2 → Unit) × Bool,
      fspdaSaDualStep β A x₀ lam₀ (uniformBoolMask ω.2) = lam₀ := fun ω ↦ by
    rw [fspdaSaDualStep_def]; dsimp only [x₀]; rw [map_zero, smul_zero, add_zero]
  have hv₁ : dualTrackVec α η gradf A (pairVec (-η) η) lam₀ = pairVec 1 (-1) := by
    rw [dualTrackVec_def, show pairVec (-η) η = pairVec (-η) (- -η) by rw [neg_neg],
      havg_pair, hsg0, smul_zero, add_zero, hhat_lam₀]
  have hF0_val : fspdaSaPointPotential a b c d_coef α η f gradf A R x₀ lam₀ =
      2 * b * (ρ_min⁻¹ + c) := by
    rw [fspdaSaPointPotential_def, show netAvg x₀ = 0 by simp [x₀], hf0, hv₀]
    dsimp only [x₀]
    rw [ContinuousLinearMap.weightedNormSq_zero, Matrix.weightedInner_zero_vec,
      matWeightedNormSq_add_mat, weightedNormSq_lapPinv_eq_of_rho_eq hspec,
      matWeightedNormSq_smul_mat, weightedNormSq_consensusMat_pairVec]; ring
  have hF1_const : ∀ ω : (Fin 2 → Unit) × Bool,
      fspdaSaPointPotential a b c d_coef α η f gradf A R
        (fspdaSaPrimalStep α η γ A x₀ lam₀
          (stackedStocGrad stocGrad x₀ ω.1) (uniformBoolMask ω.2))
        (fspdaSaDualStep β A x₀ lam₀ (uniformBoolMask ω.2)) - 0 =
      2 * b * (ρ_min⁻¹ + c) + 2 * a * η ^ 2 - 2 * d_coef * η := fun ω ↦ by
    rw [hx₁_eq ω, hlam₁_eq ω, sub_zero, fspdaSaPointPotential_def,
      show netAvg (pairVec (-η) η) = 0 by simpa using havg_pair (-η), hf0, hv₁,
      weightedNormSq_consensusMat_pairVec, matWeightedNormSq_add_mat,
      weightedNormSq_lapPinv_eq_of_rho_eq hspec, matWeightedNormSq_smul_mat,
      weightedNormSq_consensusMat_pairVec, weightedInner_consensusMat_pairVec]
    ring
  simp_rw [hF1_const]
  rw [integral_const, probReal_univ, one_smul, hF0_val, sub_zero,
    show avgVar σ = 0 by simp [avgVar_def, σ], hδ_eq]
  dsimp only [a, b, c, d_coef, β, δ_1, γ, η, ρ_min]
  norm_num

/-! ### 3. Sharp Polyak–Łojasiewicz Contraction Rate and One-Step Contraction -/

/-- Sharp one-step Lyapunov contraction rate $\delta$ for `FSPDA-SA` under
`TauCeti.IsPolyakLojasiewicz` and `IsFspdaSaValidStepSizes`:
$$\delta := \min\left\{\frac{\alpha \mu}{4},\, \frac{\gamma \rho_{\min}}{16},\,
  \frac{\eta \beta \rho_{\min}}{3},\, \frac{\eta \beta}{3 \delta_1 \gamma},\,
  \frac{2 \eta}{3 \delta_1}\right\}.$$ -/
def fspdaSaPlRate (μ ρ_min δ_1 α β η γ : ℝ) : ℝ :=
  min (min (α * μ / 4) (γ * ρ_min / 16))
    (min (min (η * β * ρ_min / 3) (η * β / (3 * δ_1 * γ))) (2 * η / (3 * δ_1)))

/-- Definitional unfolding of `fspdaSaPlRate`. -/
theorem fspdaSaPlRate_def (μ ρ_min δ_1 α β η γ : ℝ) :
    fspdaSaPlRate μ ρ_min δ_1 α β η γ =
      min (min (α * μ / 4) (γ * ρ_min / 16))
        (min (min (η * β * ρ_min / 3) (η * β / (3 * δ_1 * γ))) (2 * η / (3 * δ_1))) := rfl

/-- At $\delta_1 = 8$, the final branch $2\eta / (3\delta_1)$ of `fspdaSaPlRate` equals
$\eta / 12$. -/
theorem fspdaSaPlRate_at_eight (μ ρ_min α β η γ : ℝ) :
    fspdaSaPlRate μ ρ_min 8 α β η γ =
      min (min (α * μ / 4) (γ * ρ_min / 16))
        (min (min (η * β * ρ_min / 3) (η * β / (24 * γ))) (η / 12)) := by
  rw [fspdaSaPlRate_def]
  congr 2
  · congr 2; ring
  · ring

/-- Under `IsFspdaSaValidStepSizes`, $\mu > 0$, and $\rho_{\min} > 0$, the contraction rate
`fspdaSaPlRate` lies strictly in $(0, 1)$. -/
theorem fspdaSaPlRate_pos_and_lt_one {n : ℕ}
    {L μ ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ_min)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ) :
    0 < fspdaSaPlRate μ ρ_min δ_1 α β η γ ∧ fspdaSaPlRate μ ρ_min δ_1 α β η γ < 1 := by
  have hη_le := hvalid.eta_le_quarter
  rcases hvalid with ⟨hα0, hβ0, hη0, hγ0, hδ8, _⟩
  have hδ0 : 0 < δ_1 := by linarith only [hδ8]
  rw [fspdaSaPlRate_def]
  refine ⟨lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity)), ?_⟩
  have hlast : 2 * η / (3 * δ_1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith only [hη_le, hδ8]
  exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt hlast

/-- Sharp one-step conditional expectation Polyak–Łojasiewicz contraction for `FSPDA-SA`: under
all standing assumptions, `TauCeti.IsPolyakLojasiewicz`, and `IsFspdaSaValidStepSizes`, the
suboptimality $F(\mathbf{x}, \bm{\lambda}) - f_\star$ contracts by $(1 - \delta)$ up to the
variance floor $\mathbb{C}_\sigma \alpha^2 \bar{\sigma}^2 / n$. -/
theorem fspdaSa_pl_contraction {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L μ f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A)
    (hpl : TauCeti.IsPolyakLojasiewicz μ f_star (globalObj f) (globalGrad gradf)) (hn : 0 < n)
    {a δ_1 α β η γ : ℝ} (ha : 0 < a)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    let δ := fspdaSaPlRate μ ρ_min δ_1 α β η γ
    (0 < δ ∧ δ < 1) ∧
      ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        (fspdaSaPointPotential a b c d_coef α η f gradf A R
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2)) - f_star)
        ∂((Measure.pi P_i).prod P_a) ≤
      (1 - δ) * (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) +
        fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ) := by
  intro R b d_coef c δ
  have hδ_bounds := fspdaSaPlRate_pos_and_lt_one hpl.pos hspec.1 hvalid
  refine ⟨hδ_bounds, ?_⟩
  have hpot := fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid x lam
  have hint_F := integrable_fspdaSaPointPotential_next P_i P_a hsmooth hvar hvarA.1 hn
    hspec.netAvg_toEuclideanLin_transpose a b c d_coef α β η γ x lam
  rw [integral_sub hint_F (integrable_const f_star), integral_const, probReal_univ, one_smul]
  rcases hvalid with ⟨hα0, hβ0, hη0, hγ0, hδ8, hδη, _, _, _, _, _, hηβ_γ, _⟩
  have hδ0 : 0 < δ_1 := by linarith only [hδ8]
  have hb_pos : 0 < b := div_pos (mul_pos ha hη0) hβ0
  have hd_pos : 0 < d_coef := mul_pos (mul_pos hδ0 hη0) ha
  have hc_le : c ≤ δ_1 * γ := by
    have hc_eq : c = ((η * β + γ) * δ_1 - 2 * γ) / 2 := by
      dsimp only [c, b, d_coef]; field_simp [ha.ne', hβ0.ne', hη0.ne']
    rw [hc_eq]; nlinarith only [hγ0, hδ8, hηβ_γ]
  have hδ_def : δ = min (min (α * μ / 4) (γ * ρ_min / 16))
      (min (min (η * β * ρ_min / 3) (η * β / (3 * δ_1 * γ))) (2 * η / (3 * δ_1))) :=
    fspdaSaPlRate_def μ ρ_min δ_1 α β η γ
  have hδ1 : δ ≤ α * μ / 4 := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ γ * ρ_min / 16 := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ η * β * ρ_min / 3 := by
    rw [hδ_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ η * β / (3 * δ_1 * γ) := by
    rw [hδ_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ5 : δ ≤ 2 * η / (3 * δ_1) := by
    rw [hδ_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  let K := consensusMat n d
  let v := dualTrackVec α η gradf A x lam
  have hKx_nn := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x
  have hKv_nn := matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v
  have hpl_step : δ * (globalObj f (netAvg x) - f_star) ≤
      (α / 8) * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
    have hsub_le : globalObj f (netAvg x) - f_star ≤ ‖globalGrad gradf (netAvg x)‖ ^ 2 / (2 * μ) :=
      (le_div_iff₀' (mul_pos two_pos hpl.pos)).mpr (hpl.two_mul_sub_le_norm_sq (netAvg x))
    have h1 := mul_le_mul_of_nonneg_left hsub_le hδ_bounds.1.le
    have h2 : δ / (2 * μ) ≤ α / 8 := by
      rw [div_le_div_iff₀ (by linarith [hpl.pos]) (by norm_num)]; linarith only [hδ1]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖globalGrad gradf (netAvg x)‖)
    linarith only [h1, h3,
      show δ * (‖globalGrad gradf (netAvg x)‖ ^ 2 / (2 * μ)) =
        (δ / (2 * μ)) * ‖globalGrad gradf (netAvg x)‖ ^ 2 by ring]
  have hyoung : K.weightedInner x v ≤
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) / 2 := by
    have hy := two_mul_weightedInner_le_of_posSemidef (posSemidef_consensusMat n d) zero_lt_one x v
    linarith only [hy,
      show (1 : ℝ) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (1 : ℝ)⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v by norm_num]
  have hQ_ub : (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq v ≤
      (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    have h1 := matWeightedNormSq_le_of_le hspec.lapPinv_le_inv_rho_min v
    rw [matWeightedNormSq_smul_mat] at h1
    rw [matWeightedNormSq_add_mat, matWeightedNormSq_smul_mat]; linarith only [h1]
  have hρ : 0 < ρ_min := hspec.1
  have hx_coef : δ * (a + d_coef / 2) ≤ a * γ * ρ_min / 8 := by
    have ha_le : a + d_coef / 2 ≤ 2 * a := by
      dsimp only [d_coef]; nlinarith only [ha, hδη]
    calc δ * (a + d_coef / 2) ≤ (γ * ρ_min / 16) * (2 * a) :=
          mul_le_mul hδ2 ha_le (by positivity) (by positivity)
      _ = a * γ * ρ_min / 8 := by ring
  have hv_coef : δ * (b * (ρ_min⁻¹ + c) + d_coef / 2) ≤ a * η ^ 2 := by
    have hbc : b * (ρ_min⁻¹ + c) ≤ a * η / (β * ρ_min) + a * η * δ_1 * γ / β := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith only [hc_le] : ρ_min⁻¹ + c ≤ ρ_min⁻¹ + δ_1 * γ) hb_pos.le
      exact hm.trans_eq (by dsimp only [b]; field_simp [hβ0.ne', hρ.ne'])
    have hp1 : δ * (a * η / (β * ρ_min)) ≤ a * η ^ 2 / 3 := by
      calc δ * (a * η / (β * ρ_min)) ≤ (η * β * ρ_min / 3) * (a * η / (β * ρ_min)) :=
            mul_le_mul_of_nonneg_right hδ3 (by positivity)
        _ = a * η ^ 2 / 3 := by field_simp [hβ0.ne', hρ.ne']
    have hp2 : δ * (a * η * δ_1 * γ / β) ≤ a * η ^ 2 / 3 := by
      calc δ * (a * η * δ_1 * γ / β) ≤ (η * β / (3 * δ_1 * γ)) * (a * η * δ_1 * γ / β) :=
            mul_le_mul_of_nonneg_right hδ4 (by positivity)
        _ = a * η ^ 2 / 3 := by field_simp [hβ0.ne', hδ0.ne', hγ0.ne']
    have hp3 : δ * (d_coef / 2) ≤ a * η ^ 2 / 3 := by
      calc δ * (d_coef / 2) ≤ (2 * η / (3 * δ_1)) * (d_coef / 2) :=
            mul_le_mul_of_nonneg_right hδ5 (by positivity)
        _ = a * η ^ 2 / 3 := by dsimp only [d_coef]; field_simp [hδ0.ne']
    linarith only [mul_le_mul_of_nonneg_left hbc hδ_bounds.1.le, hp1, hp2, hp3]
  have hstep_main : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      fspdaSaPointPotential a b c d_coef α η f gradf A R
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (fspdaSaDualStep β A x lam (mask ω.2)) ∂((Measure.pi P_i).prod P_a) ≤
      fspdaSaPointPotential a b c d_coef α η f gradf A R x lam -
        (α / 8) * ‖globalGrad gradf (netAvg x)‖ ^ 2 -
        (a * γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x -
        a * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ) := hpot.2.1
  have hδF : (1 - δ) * (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) =
      (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) -
        δ * (globalObj f (netAvg x) - f_star) -
        δ * a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x -
        δ * b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq v -
        δ * d_coef * K.weightedInner x v := by
    rw [show (1 - δ) * (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) =
      (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) -
        δ * (fspdaSaPointPotential a b c d_coef α η f gradf A R x lam - f_star) by ring]
    nth_rw 2 [fspdaSaPointPotential_def]; dsimp only [K, v]; ring
  have hcross_le : δ * d_coef * K.weightedInner x v ≤
      δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    have hm := mul_le_mul_of_nonneg_left hyoung (mul_nonneg hδ_bounds.1.le hd_pos.le)
    linarith only [hm,
      show δ * d_coef * (((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) / 2) =
        δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v by ring]
  have hW_le : δ * b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq v ≤
      δ * (b * (ρ_min⁻¹ + c)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    have hm := mul_le_mul_of_nonneg_left hQ_ub (mul_nonneg hδ_bounds.1.le hb_pos.le)
    linarith only [hm,
      show δ * b * ((ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) =
        δ * (b * (ρ_min⁻¹ + c)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v by ring]
  have hx_le := mul_le_mul_of_nonneg_right hx_coef hKx_nn
  have hv_le := mul_le_mul_of_nonneg_right hv_coef hKv_nn
  linarith only [hstep_main, hδF, hpl_step, hcross_le, hW_le, hx_le, hv_le,
    show δ * (a + d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x =
      δ * a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x by ring,
    show δ * (b * (ρ_min⁻¹ + c) + d_coef / 2) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v =
      δ * (b * (ρ_min⁻¹ + c)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        δ * (d_coef / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v by ring]

end Papers.arxiv_2410_18774

end
