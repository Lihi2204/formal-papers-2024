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

public import Papers.arxiv_2410_18774.FspdaStormMomentum
public import Papers.arxiv_2410_18774.RandomGraph

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dual STORM Momentum Recurrence and Lyapunov Potential Lower Bounds for `FSPDA-STORM`

This module formalizes the sharp one-step conditional expectation recurrence for the dual STORM
momentum error, establishes a genuine-carrier complete-graph Bernoulli counterexample to the
misprinted $16\eta^2$ coefficient in `arXiv:2410.18774`, defines the seven-term Lyapunov potential
for `FSPDA-STORM`, and proves its global objective lower bounds and one-step integrability under
standard Lean axioms.

## Main declarations

- **Dual STORM momentum recurrence and genuine-carrier counterexample**:
  `fspdaStorm_mom_dual_err`, `fspdaStorm_mom_dual_err_literal_counterexample`.
- **Lyapunov potential, lower bounds, and integrability**: `fspdaStormPointPotential`,
  `fspdaStormPointPotential_def`, `globalObj_le_fspdaStormPointPotential`,
  `le_fspdaStormPointPotential`, `integrable_fspdaStormPointPotential_step`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix D:
- Dual STORM momentum error (`\label{lem:mom_dual_err}`, lines 1889–1896 and 2075–2093):
  `fspdaStorm_mom_dual_err`, `fspdaStorm_mom_dual_err_literal_counterexample`.
- Lyapunov potential (`\label{eq:potential_storm_def}`, lines 1904–1907):
  `fspdaStormPointPotential`, `globalObj_le_fspdaStormPointPotential`,
  `le_fspdaStormPointPotential`, `integrable_fspdaStormPointPotential_step`.

## Formalization Notes

In `\label{lem:mom_dual_err}` (line 1893), the coefficient on $\mathbb{E}[\|\mathbf{v}^t\|_K^2]$ is
printed as $16\eta^2$, omitting the factor $(\rho_{\max}^2 + \bar{\rho}_{\max}^2)$ from
$4(1 - a_\lambda)^2(\rho_{\max}^2 + \bar{\rho}_{\max}^2) \cdot 8\eta^2$ in lines 2085–2091;
`fspdaStorm_mom_dual_err_literal_counterexample` refutes $16\eta^2$ on $K_{10}$ with Bernoulli edge
activation $p = 1/2$, and `fspdaStorm_mom_dual_err` proves the sharp coefficient
$(8 + 32(\rho_{\max}^2 + \bar{\rho}_{\max}^2))\eta^2$.
-/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Repaired Dual STORM Momentum Error Recurrence and $K_{10}$ Counterexample -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_sub_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two u (-v)

private theorem norm_add_four_sq_le {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₁ u₂ u₃ u₄ : H) :
    ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤
      4 * ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2 + 4 * ‖u₃‖ ^ 2 + 4 * ‖u₄‖ ^ 2 := by
  rw [show u₁ + u₂ + u₃ + u₄ = (u₁ + u₂) + (u₃ + u₄) by abel]
  linarith [norm_add_sq_le_two (u₁ + u₂) (u₃ + u₄), norm_add_sq_le_two u₁ u₂,
    norm_add_sq_le_two u₃ u₄]

private theorem integrable_mom_dual_err_pa {Ξ_a E : Type*} [MeasurableSpace Ξ_a]
    [Fintype E] [DecidableEq E] {n d : ℕ} {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {ρ_min ρ_max bar_ρ_min bar_ρ_max α a_lam : ℝ}
    {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hmask : IsRandomMask mask) (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    let x_next := s.x - α • s.mx
    let d_mlam := Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x
    let ΔL : EuclideanSpace ℝ (Fin n × Fin d) → Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
      fun x ω_a ↦ (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x
    Integrable (fun ω_a ↦ ‖(1 - a_lam) • d_mlam +
      (a_lam • ΔL x_next ω_a + (1 - a_lam) • ΔL (x_next - s.x) ω_a)‖ ^ 2) P_a ∧
    ∫ ω_a, ‖(1 - a_lam) • d_mlam +
        (a_lam • ΔL x_next ω_a + (1 - a_lam) • ΔL (x_next - s.x) ω_a)‖ ^ 2 ∂P_a ≤
      (1 - a_lam) ^ 2 * ‖d_mlam‖ ^ 2 + 2 * a_lam ^ 2 * ∫ ω_a, ‖ΔL x_next ω_a‖ ^ 2 ∂P_a +
        2 * (1 - a_lam) ^ 2 * ∫ ω_a, ‖ΔL (x_next - s.x) ω_a‖ ^ 2 ∂P_a := by
  dsimp only
  let R := expectedMask P_a mask
  let ΔL : EuclideanSpace ℝ (Fin n × Fin d) → Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun x ω_a ↦ (Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x
  have hΔL_int : ∀ x, Integrable (ΔL x) P_a := fun x ↦ by
    have heq : ΔL x = fun ω_a ↦
        (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x - (Aᵀ * R * A).toEuclideanLin x :=
      funext fun _ ↦ by dsimp only [ΔL]; simp only [map_sub, LinearMap.sub_apply]
    rw [heq]
    exact (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).sub
      (integrable_const _)
  have hΔL_mean : ∀ x, ∫ ω_a, ΔL x ω_a ∂P_a = 0 := fun x ↦ by
    have heq : ΔL x = fun ω_a ↦
        (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x - (Aᵀ * R * A).toEuclideanLin x :=
      funext fun _ ↦ by dsimp only [ΔL]; simp only [map_sub, LinearMap.sub_apply]
    rw [heq, integral_sub (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x)
      (integrable_const _), hmask.integral_toEuclideanLin_transpose_randIncidence P_a A x,
      integral_const, probReal_univ, one_smul, sub_self]
  exact storm_control_variate_bound a_lam
    (Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x)
    (hΔL_int (s.x - α • s.mx)) (hΔL_int ((s.x - α • s.mx) - s.x))
    (integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec (s.x - α • s.mx)).1
    (integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec ((s.x - α • s.mx) - s.x)).1
    (hΔL_mean (s.x - α • s.mx)) (hΔL_mean ((s.x - α • s.mx) - s.x))

private theorem toEuclideanLin_transpose_mlam_step_sub {n d : ℕ} {Ξ_i : Fin n → Type*}
    {E : Type*} [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ : ∀ i, Ξ_i i) (ξ_a : E × Fin d → ℝ) :
    Aᵀ.toEuclideanLin (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ ξ_a).mlam -
        (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx) =
      (1 - a_lam) • (Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x) +
        (a_lam • (Aᵀ * randIncidence A ξ_a - Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx) +
          (1 - a_lam) • (Aᵀ * randIncidence A ξ_a - Aᵀ * R * A).toEuclideanLin
            ((s.x - α • s.mx) - s.x)) := by
  rw [fspdaStormStep_mlam]
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, ← toEuclideanLin_mul]
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Sharp one-step conditional expectation bound for the dual STORM momentum error
$\mathbb{E}[\|\mathbf{A}^\top \mathbf{m}_\lambda^{t+1} -
\mathbf{A}^\top\mathbf{R}\mathbf{A}\mathbf{x}^{t+1}\|^2]$ with repaired dual-tracking coefficient
$(8 + 32(\rho_{\max}^2 + \bar{\rho}_{\max}^2))\eta^2$. -/
theorem fspdaStorm_mom_dual_err {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {mask : Ξ_a → E × Fin d → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hgvar : HasBoundedGraphVar P_a mask A σ_A)
    (hn : 0 < n) (hα : 0 < α) (hαL : 2 * L * α ≤ 1) (hη : η ≠ 0)
    (hγ0 : 0 ≤ γ) (hγ_max : γ ≤ ρ_min / ρ_max ^ 2)
    (halam0 : 0 ≤ a_lam) (halam1 : a_lam ≤ 1) (halam_sig : a_lam * σ_A ≤ 1)
    (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
        ‖Aᵀ.toEuclideanLin
            (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mlam -
          (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
      (1 - a_lam) ^ 2 * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 +
        (10 * a_lam ^ 2 * σ_A ^ 2 +
          32 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * η ^ 2 *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A s.x s.lam) +
        8 * α ^ 2 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) *
          ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        32 * α ^ 2 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) *
          ‖globalGrad gradf (netAvg s.x)‖ ^ 2 := by
  dsimp only
  let R := expectedMask P_a mask; let K := consensusMat n d
  let x_next := s.x - α • s.mx
  let v := dualTrackVec α η gradf A s.x s.lam
  let e_mx := s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam
  let d_mlam := Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x
  have hmask : IsRandomMask mask := (hasBoundedGraphVar_iff.mp hgvar).1
  have hσ0 : 0 ≤ σ_A := (hasBoundedGraphVar_iff.mp hgvar).2.1
  have hgvar_var := HasBoundedGraphVar.integral_norm_transpose_randIncidence_sub_sq_le hgvar
  obtain ⟨hint_pa, hcv_le⟩ := integrable_mom_dual_err_pa (α := α) (a_lam := a_lam) hspec hmask s
  have hstep_eq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖Aᵀ.toEuclideanLin (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mlam -
        (Aᵀ * R * A).toEuclideanLin x_next‖ ^ 2) =
      fun ω ↦ ‖(1 - a_lam) • d_mlam +
        (a_lam • (Aᵀ * randIncidence A (mask ω.2) - Aᵀ * R * A).toEuclideanLin x_next +
          (1 - a_lam) • (Aᵀ * randIncidence A (mask ω.2) - Aᵀ * R * A).toEuclideanLin
            (x_next - s.x))‖ ^ 2 :=
    funext fun ω ↦ congrArg (‖·‖ ^ 2)
      (toEuclideanLin_transpose_mlam_step_sub α β η γ a_x a_lam stocGrad A R s ω.1 (mask ω.2))
  rw [hstep_eq, integral_prod_symm _ (hint_pa.comp_snd (Measure.pi P_i))]
  simp only [integral_const, probReal_univ, one_smul]
  have hx_K : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x_next ≤
      5 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
        4 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        4 * α ^ 2 * ‖e_mx‖ ^ 2 := by
    let e_gx := stackedGrad gradf s.x - stackedGrad gradf (oneTensor n (netAvg s.x))
    have hdec : K.toEuclideanLin x_next =
        K.toEuclideanLin ((1 - γ • (Aᵀ * R * A)).toEuclideanLin s.x) + (-(η • K.toEuclideanLin v)) +
          (-(α • K.toEuclideanLin e_gx)) + (-(α • K.toEuclideanLin e_mx)) := by
      dsimp only [x_next, v, e_gx, e_mx]
      rw [fspdaStorm_primal_step_decomp hα.ne' hη γ gradf A R s, map_sub, map_sub,
        map_sub, map_smul, map_smul, map_smul]
      abel
    have h4 := norm_add_four_sq_le (K.toEuclideanLin ((1 - γ • (Aᵀ * R * A)).toEuclideanLin s.x))
      (-(η • K.toEuclideanLin v)) (-(α • K.toEuclideanLin e_gx)) (-(α • K.toEuclideanLin e_mx))
    rw [← hdec] at h4
    dsimp only [K] at h4
    simp_rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sq_toEuclideanLin_consensusMat] at h4
    have hc1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        ((1 - γ • (Aᵀ * R * A)).toEuclideanLin s.x) ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
      have hρ_pos : 0 < ρ_max := hspec.1.trans_le hspec.2.1
      have hγρ : γ * ρ_min ≤ 1 := by
        have hm := (le_div_iff₀ (sq_pos_of_pos hρ_pos)).mp hγ_max
        have hle : ρ_min ^ 2 ≤ ρ_max ^ 2 := pow_le_pow_left₀ hspec.1.le hspec.2.1 2
        have hmul := mul_le_mul_of_nonneg_left hle hγ0
        exact le_of_mul_le_mul_right (by linarith : (γ * ρ_min) * ρ_min ≤ 1 * ρ_min) hspec.1
      exact (hspec.weightedNormSq_one_sub_smul_lap_le hγ0 hγ_max s.x).trans
        (mul_le_of_le_one_left
          (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x)
          (by nlinarith [mul_nonneg hγ0 hspec.1.le]))
    have hL0 : 0 ≤ L := hsmooth.nonneg_L hn
    have hαL_sq : 4 * (α ^ 2 * L ^ 2) ≤ 1 := by
      rw [show 4 * (α ^ 2 * L ^ 2) = (2 * L * α) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) hαL 2).trans_eq (one_pow 2)
    have hc3 : 4 * (α ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_gx) ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x :=
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          ((weightedNormSq_consensusMat_le_norm_sq n d e_gx).trans
            (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn s.x)) (sq_nonneg α))
        (by norm_num)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hαL_sq
          (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) s.x)).trans_eq
          (one_mul _))
    have hc4 := mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d e_mx)
      (by positivity : 0 ≤ 4 * α ^ 2)
    dsimp only [K] at hc1 hc3 hc4 ⊢; linarith
  have hsig_sq : a_lam ^ 2 * σ_A ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg halam0 hσ0) halam_sig 2; linarith [mul_pow a_lam σ_A 2]
  have hU_term : 2 * a_lam ^ 2 *
      ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x_next‖ ^ 2 ∂P_a ≤
      10 * a_lam ^ 2 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
        8 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        8 * α ^ 2 * ‖e_mx‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left
      ((hgvar_var x_next).trans (mul_le_mul_of_nonneg_left hx_K (sq_nonneg σ_A)))
      (by positivity : 0 ≤ 2 * a_lam ^ 2)
    have hm_v := mul_le_mul_of_nonneg_right hsig_sq
      (mul_nonneg (by positivity : 0 ≤ 8 * η ^ 2)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v))
    have hm_mx := mul_le_mul_of_nonneg_right hsig_sq
      (by positivity : 0 ≤ 8 * α ^ 2 * ‖e_mx‖ ^ 2)
    dsimp only [K, R] at hm1 hm_v ⊢; linarith
  have h1alam : (1 - a_lam) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  have hV_raw : 2 * (1 - a_lam) ^ 2 *
      ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin
        (x_next - s.x)‖ ^ 2 ∂P_a ≤
      4 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * ‖x_next - s.x‖ ^ 2 := by
    have hb := ((integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec
      (x_next - s.x)).2).trans (mul_le_mul_of_nonneg_left
        (weightedNormSq_consensusMat_le_norm_sq n d (x_next - s.x)) (sq_nonneg bar_ρ_max))
    have hc : 2 * (1 - a_lam) ^ 2 * bar_ρ_max ^ 2 ≤ 4 * (ρ_max ^ 2 + bar_ρ_max ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right h1alam (sq_nonneg bar_ρ_max)
      linarith [sq_nonneg ρ_max, sq_nonneg bar_ρ_max]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      ((by ring : 2 * (1 - a_lam) ^ 2 * (bar_ρ_max ^ 2 * ‖x_next - s.x‖ ^ 2) =
          (2 * (1 - a_lam) ^ 2 * bar_ρ_max ^ 2) * ‖x_next - s.x‖ ^ 2) ▸
        mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have hxdiff := mul_le_mul_of_nonneg_left
    (fspdaStorm_x_diff_sq_le (γ := γ) hsmooth hspec hn hα.ne' hη s)
    (by positivity : 0 ≤ 4 * (ρ_max ^ 2 + bar_ρ_max ^ 2))
  have hV_term := hV_raw.trans hxdiff
  dsimp only [R, K, x_next, v, e_mx, d_mlam] at hcv_le hU_term hV_term ⊢
  linarith

/-- Normal-equation Gram Laplacian identity `(Aᵀ * A) = (n : ℝ) • consensusMat n d` for the
complete graph `⊤` oriented by `completeOrientation n`. -/
theorem top_graphIncidence_transpose_mul_self (n d : ℕ) :
    (graphIncidence (completeOrientation n) d)ᵀ * graphIncidence (completeOrientation n) d =
      (n : ℝ) • consensusMat n d := by
  rw [graphIncidence_transpose_mul_self (isOrientationOf_completeOrientation n),
    lapMatrix_top_eq_smul_centeringProj, Matrix.smul_kronecker, ← consensusMat_def]

/-- Pairwise difference vector `e₀ - e₁` on `Fin n × Fin 1` (`2 ≤ n`), orthogonal to consensus. -/
def pairDiffVec (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n × Fin 1) :=
  EuclideanSpace.single (⟨0, by omega⟩, (0 : Fin 1)) (1 : ℝ) -
    EuclideanSpace.single (⟨1, by omega⟩, (0 : Fin 1)) (1 : ℝ)

/-- Fundamental geometric properties of `pairDiffVec n hn`: zero network average, consensus
invariance, squared norm `2`, and `K`-weighted squared norm `2`. -/
theorem pairDiffVec_props {n : ℕ} (hn : 2 ≤ n) :
    let u₀ := pairDiffVec n hn
    netAvg u₀ = 0 ∧
      (consensusMat n 1).toEuclideanLin u₀ = u₀ ∧
      ‖u₀‖ ^ 2 = 2 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n 1)).weightedNormSq u₀ = 2 := by
  dsimp only
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let p₀ : Fin n × Fin 1 := (i₀, 0)
  let p₁ : Fin n × Fin 1 := (i₁, 0)
  have hp01 : p₀ ≠ p₁ := fun h ↦ hi01 (Prod.ext_iff.mp h).1
  let e₀ : EuclideanSpace ℝ (Fin n × Fin 1) := EuclideanSpace.single p₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n × Fin 1) := EuclideanSpace.single p₁ 1
  have havg : netAvg (pairDiffVec n hn) = 0 := by
    ext k; rw [Fin.eq_zero k, netAvg_apply, PiLp.zero_apply]
    have hsum : ∑ i : Fin n, pairDiffVec n hn (i, 0) = 0 := by
      change ∑ i : Fin n, (e₀ (i, 0) - e₁ (i, 0)) = 0
      rw [Finset.sum_sub_distrib,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [e₀, p₀, hj]) (by simp),
        Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [e₁, p₁, hj]) (by simp)]
      simp [e₀, e₁, p₀, p₁]
    rw [hsum, mul_zero]
  have hK : (consensusMat n 1).toEuclideanLin (pairDiffVec n hn) = pairDiffVec n hn :=
    toEuclideanLin_consensusMat_eq_self_of_netAvg_eq_zero (by omega) havg
  have hnorm : ‖pairDiffVec n hn‖ ^ 2 = 2 := by
    change ‖e₀ - e₁‖ ^ 2 = 2
    rw [norm_sub_sq_real]
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    have he1 : ‖e₁‖ = 1 := by simp [e₁]
    have hinn : inner ℝ e₀ e₁ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_zero]
      intro q _
      by_cases hq : q = p₀
      · subst hq; simp [e₀, e₁, hp01.symm]
      · simp [e₀, hq]
    rw [he0, he1, hinn]; norm_num
  have hK_sq : (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n 1)).weightedNormSq
      (pairDiffVec n hn) = 2 := by
    rw [← norm_sq_toEuclideanLin_consensusMat, hK, hnorm]
  exact ⟨havg, hK, hnorm, hK_sq⟩

/-- Exact second-moment identity `(n : ℝ) ^ 2 / 2 * η ^ 2` for the one-step dual STORM momentum
error on `K_n` with `p = 1/2` Bernoulli edge activation along `pairDiffVec n hn`. -/
theorem bernoulli_half_dual_step_var {n : ℕ} (hn : 2 ≤ n) (η a_lam : ℝ) :
    let half : ℝ≥0 := 1 / 2
    let hhalf : half ≤ 1 := by norm_num [half]
    let P_a : Measure Bool := bernoulliBoolMeasure half hhalf
    let A := graphIncidence (completeOrientation n) 1
    let R := expectedMask P_a (uniformBoolMask (ι := (Fin n × Fin n) × Fin 1))
    let u₀ := pairDiffVec n hn
    let s : FspdaStormState (Fin n × Fin n) n 1 :=
      ⟨0, (n : ℝ)⁻¹ • A.toEuclideanLin u₀, 2 • (η • u₀), 0⟩
    ∫ ω : (Fin n → Bool) × Bool,
        ‖Aᵀ.toEuclideanLin
          (fspdaStormStep (1 / 2) 0 η (1 / (n : ℝ)) 1 a_lam (fun _ _ _ ↦ 0) A s ω.1
            (uniformBoolMask ω.2)).mlam -
          (Aᵀ * R * A).toEuclideanLin (s.x - (1 / 2 : ℝ) • s.mx)‖ ^ 2
        ∂((Measure.pi fun _ : Fin n ↦ P_a).prod P_a) =
      (n : ℝ) ^ 2 / 2 * η ^ 2 := by
  dsimp only
  let half : ℝ≥0 := 1 / 2
  have hhalf : half ≤ 1 := by norm_num [half]
  have hhalf_coe : (half : ℝ) = 1 / 2 := by push_cast [half]; norm_num
  let P_a : Measure Bool := bernoulliBoolMeasure half hhalf
  let A := graphIncidence (completeOrientation n) 1
  let R := expectedMask P_a (uniformBoolMask (ι := (Fin n × Fin n) × Fin 1))
  let u₀ := pairDiffVec n hn
  obtain ⟨_, hu₀_K, hu₀_norm, _⟩ := pairDiffVec_props hn
  have hAA_u₀ : (Aᵀ * A).toEuclideanLin u₀ = (n : ℝ) • u₀ := by
    rw [top_graphIncidence_transpose_mul_self, map_smul, LinearMap.smul_apply, hu₀_K]
  have hARA : Aᵀ * R * A = ((1 / 2 : ℝ) * (n : ℝ)) • consensusMat n 1 := by
    dsimp only [R, P_a]
    rw [expectedMask_bernoulliBoolMeasure_uniformBoolMask, hhalf_coe,
      show (maskDiag fun _ : (Fin n × Fin n) × Fin 1 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • 1 by
        ext i j; simp [maskDiag_apply, Matrix.one_apply],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, top_graphIncidence_transpose_mul_self,
      smul_smul]
  have hx_next : (0 : EuclideanSpace ℝ (Fin n × Fin 1)) - (1 / 2 : ℝ) • (2 • (η • u₀)) =
      -(η • u₀) := by ext j; simp
  let g : Bool → ℝ := fun b ↦
    ‖Aᵀ.toEuclideanLin ((randIncidence A (uniformBoolMask b)).toEuclideanLin (-(η • u₀))) -
      (Aᵀ * R * A).toEuclideanLin (-(η • u₀))‖ ^ 2
  have hg_eq : (fun ω : (Fin n → Bool) × Bool ↦
      ‖Aᵀ.toEuclideanLin
          (fspdaStormStep (1 / 2) 0 η (1 / (n : ℝ)) 1 a_lam (fun _ _ _ ↦ 0) A
            ⟨0, (n : ℝ)⁻¹ • A.toEuclideanLin u₀, 2 • (η • u₀), 0⟩ ω.1 (uniformBoolMask ω.2)).mlam -
        (Aᵀ * R * A).toEuclideanLin
          ((0 : EuclideanSpace ℝ (Fin n × Fin 1)) - (1 / 2 : ℝ) • (2 • (η • u₀)))‖ ^ 2) =
      fun ω ↦ g ω.2 := by
    ext ω; dsimp only [g]; rw [fspdaStormStep_mlam, hx_next]; simp
  rw [hg_eq, integral_prod_symm _ ((integrable_bernoulliBoolMeasure half hhalf g).comp_snd _)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_bernoulliBoolMeasure, hhalf_coe]
  have hL_neg : (Aᵀ * R * A).toEuclideanLin (-(η • u₀)) = -(((n : ℝ) / 2 * η) • u₀) := by
    rw [hARA]
    simp only [map_neg, map_smul, LinearMap.smul_apply, smul_smul]
    rw [hu₀_K]
    congr 1; congr 1; ring
  have hg_true : g true = ((n : ℝ) / 2 * η) ^ 2 * 2 := by
    dsimp only [g]
    have hr1 : randIncidence A (uniformBoolMask true) = A := by ext i j; simp
    rw [hr1, map_neg, map_neg, map_smul, map_smul, ← toEuclideanLin_mul, hAA_u₀, smul_smul,
      hL_neg, sub_neg_eq_add, show -((η * (n : ℝ)) • u₀) + ((n : ℝ) / 2 * η) • u₀ =
        (-((n : ℝ) / 2 * η)) • u₀ by ext j; simp; ring,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₀_norm]
    ring
  have hg_false : g false = ((n : ℝ) / 2 * η) ^ 2 * 2 := by
    dsimp only [g]
    have hr0 : randIncidence A (uniformBoolMask false) = 0 := by ext i j; simp
    rw [hr0, map_zero, LinearMap.zero_apply, map_zero, zero_sub, hL_neg, neg_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hu₀_norm]
  rw [hg_true, hg_false]; simp only [smul_eq_mul]; ring

/-- Genuine-carrier counterexample on $K_{10}$ ($n = 10, d = 1$) with Bernoulli edge activation
$p = 1/2$ ($\rho_{\min} = \rho_{\max} = 5$, $\bar{\rho}_{\min} = \bar{\rho}_{\max} = 10$,
$\sigma_A = 5$) and strictly interior momentum weight $a_\lambda = 1/10 \in (0, \sigma_A^{-1}]$:
all hypotheses hold, yet the literal un-repaired bound with $16\eta^2 \|\mathbf{v}^t\|_K^2$ fails
($50 > 32$). -/
theorem fspdaStorm_mom_dual_err_literal_counterexample :
    ∃ (P_i : Fin 10 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (P_i i))
      (P_a : Measure Bool) (_ : IsProbabilityMeasure P_a)
      (f : Fin 10 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : Fin 10 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (stocGrad : Fin 10 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (A : Matrix ((Fin 10 × Fin 10) × Fin 1) (Fin 10 × Fin 1) ℝ)
      (L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A α β η γ a_x a_lam : ℝ)
      (s : FspdaStormState (Fin 10 × Fin 10) 10 1),
      let R := expectedMask P_a uniformBoolMask
      IsSmoothLowerBounded L f_star f gradf ∧
      HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R ∧
      HasBoundedGraphVar P_a uniformBoolMask A σ_A ∧
      0 < α ∧ 2 * L * α ≤ 1 ∧ 0 < η ∧ 0 < γ ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧
      0 < a_lam ∧ a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧
      ∫ ω : (Fin 10 → Bool) × Bool,
          ‖Aᵀ.toEuclideanLin
              (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (uniformBoolMask ω.2)).mlam -
            (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2
          ∂((Measure.pi P_i).prod P_a) >
        (1 - a_lam) ^ 2 * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 +
          (10 * a_lam ^ 2 * σ_A ^ 2 +
            32 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (α ^ 2 * L ^ 2 + γ ^ 2 * ρ_max ^ 2)) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 10 1)).weightedNormSq s.x +
          16 * η ^ 2 *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 10 1)).weightedNormSq
              (dualTrackVec α η gradf A s.x s.lam) +
          8 * α ^ 2 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) *
            ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
          32 * α ^ 2 * (10 : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) *
            ‖globalGrad gradf (netAvg s.x)‖ ^ 2 := by
  let half : ℝ≥0 := 1 / 2
  have hhalf_pos : 0 < half := by norm_num [half]
  have hhalf_le : half ≤ 1 := by norm_num [half]
  have hhalf_coe : (half : ℝ) = 1 / 2 := by push_cast [half]; norm_num
  let P_a : Measure Bool := bernoulliBoolMeasure half hhalf_le
  let D := completeOrientation 10
  let A := graphIncidence D 1
  let u₀ := pairDiffVec 10 (by omega)
  obtain ⟨_, hu₀_K, _, hu₀_Ksq⟩ := pairDiffVec_props (n := 10) (by omega)
  obtain ⟨hspec0, hgvar0⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
    (n := 10) (d := 1) (by omega) D (isOrientationOf_completeOrientation 10) hhalf_pos hhalf_le
  have hspec : HasSpectralGap 5 5 10 10 A (expectedMask P_a uniformBoolMask) := by
    convert hspec0 using 1 <;> norm_num [hhalf_coe]
  have hgvar : HasBoundedGraphVar P_a uniformBoolMask A 5 := by
    convert hgvar0 using 1
    rw [hhalf_coe, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  let s : FspdaStormState (Fin 10 × Fin 10) 10 1 :=
    ⟨0, (10 : ℝ)⁻¹ • A.toEuclideanLin u₀, 2 • ((1 : ℝ) • u₀), 0⟩
  refine ⟨fun _ ↦ P_a, fun _ ↦ inferInstance, P_a, inferInstance,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, A,
    1, 0, 5, 5, 10, 10, 5, 1 / 2, 0, 1, 1 / 10, 1, 1 / 10, s, ?_, hspec, hgvar,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · exact ⟨fun _ ↦ ⟨zero_le_one,
      fun x ↦ (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp),
      fun _ _ ↦ by simp⟩, fun _ _ ↦ le_rfl⟩
  · have hlhs := bernoulli_half_dual_step_var (n := 10) (by omega) 1 (1 / 10)
    have hAt_lam : Aᵀ.toEuclideanLin s.lam = u₀ := by
      dsimp only [s, A, D, u₀]
      rw [map_smul, ← toEuclideanLin_mul, top_graphIncidence_transpose_mul_self, map_smul,
        LinearMap.smul_apply, hu₀_K]
      ext j; simp
    have hv_eq : dualTrackVec (1 / 2) 1 (fun _ _ ↦ 0) A s.x s.lam = u₀ := by
      rw [dualTrackVec_def, hAt_lam, stackedGrad_def]
      ext j; simp
    have hlag_eq : lagPrimalGrad (1 / 2) 1 (1 / 10) (fun _ _ ↦ 0) A
        (expectedMask P_a uniformBoolMask) s.x s.lam = s.mx := by
      rw [lagPrimalGrad_def, hAt_lam, stackedGrad_def]
      dsimp only [s]; ext j; simp
    have hg0 : globalGrad (fun _ : Fin 10 ↦ fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (netAvg s.x) =
        0 := by rw [globalGrad_def]; simp
    dsimp only [P_a, half, A, D, u₀, s] at hlhs hv_eq hlag_eq hg0 ⊢
    rw [Nat.cast_ofNat] at hlhs
    rw [hlhs, hv_eq, hu₀_Ksq, hlag_eq, hg0]
    simp only [map_zero, sub_self, norm_zero, ContinuousLinearMap.weightedNormSq_zero]
    norm_num

/-! ### 2. Lyapunov Potential, Objective Lower Bounds, and One-Step Integrability -/

/-- Pointwise seven-term Lyapunov potential for `FSPDA-STORM`:
$$V(\mathbf{s}) := F(\bar{\mathbf{x}}) + a\|\mathbf{x}\|_K^2 +
\|\mathbf{v}\|_{b\mathbf{Q}+c\mathbf{K}}^2 + d_p \langle \mathbf{x}, \mathbf{v}\rangle_K +
e\|\bar{\mathbf{m}}_x - \overline{\nabla\mathbf{f}(\mathbf{x})}\|^2 +
f_p\|\mathbf{m}_x - \nabla_{\mathbf{x}}\mathcal{L}(\mathbf{x},\bm{\lambda})\|^2 +
g_p\|\mathbf{A}^\top \mathbf{m}_\lambda - \mathbf{A}^\top\mathbf{R}\mathbf{A}\mathbf{x}\|^2.$$ -/
def fspdaStormPointPotential {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (a b c d_p e f_p g_p α η γ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (s : FspdaStormState E n d) : ℝ :=
  let K := consensusMat n d
  let Q := lapPinv A R
  let v := dualTrackVec α η gradf A s.x s.lam
  globalObj f (netAvg s.x) +
    a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x +
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • Q + c • K)).weightedNormSq v +
    d_p * K.weightedInner s.x v +
    e * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 +
    f_p * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
    g_p * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2

/-- Definitional unfolding of `fspdaStormPointPotential`. -/
theorem fspdaStormPointPotential_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (a b c d_p e f_p g_p α η γ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (s : FspdaStormState E n d) :
    fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s =
      globalObj f (netAvg s.x) +
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq s.x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (b • lapPinv A R + c • consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A s.x s.lam) +
        d_p * (consensusMat n d).weightedInner s.x (dualTrackVec α η gradf A s.x s.lam) +
        e * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 +
        f_p * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 +
        g_p * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 := rfl

/-- Pointwise dominance of the global objective by `fspdaStormPointPotential` whenever
$d_p^2 \le 4 a (b \rho_{\max}^{-1} + c)$ and $a, d_p > 0$, $b, e, f_p, g_p \ge 0$. -/
theorem globalObj_le_fspdaStormPointPotential {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {ρ_min ρ_max bar_ρ_min bar_ρ_max a b c d_p e f_p g_p α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (ha : 0 < a) (hb : 0 ≤ b) (hd_p : 0 < d_p)
    (he : 0 ≤ e) (hf_p : 0 ≤ f_p) (hg_p : 0 ≤ g_p)
    (hdom : d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c))
    (s : FspdaStormState E n d) :
    globalObj f (netAvg s.x) ≤
      fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s := by
  rw [fspdaStormPointPotential_def]
  let K := consensusMat n d
  let v := dualTrackVec α η gradf A s.x s.lam
  have hK_psd : K.PosSemidef := posSemidef_consensusMat n d
  have hloew : (b * ρ_max⁻¹ + c) • K ≤ b • lapPinv A R + c • K := by
    have h1 := matrix_smul_le_smul_of_nonneg hb hspec.inv_rho_max_le_lapPinv
    rw [smul_smul] at h1
    simpa only [add_smul] using add_le_add h1 (le_rfl (a := c • K))
  have hW_ge :
      (b * ρ_max⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (b • lapPinv A R + c • K)).weightedNormSq v := by
    simpa only [matWeightedNormSq_smul_mat] using matWeightedNormSq_le_of_le hloew v
  have hy := two_mul_weightedInner_le_of_posSemidef hK_psd
    (show 0 < 2 * a / d_p by positivity) (-s.x) v
  have hneg_inn : K.weightedInner (-s.x) v = -K.weightedInner s.x v := by
    rw [Matrix.weightedInner_def, inner_neg_left, ← Matrix.weightedInner_def]
  rw [matWeightedNormSq_neg, hneg_inn, inv_div] at hy
  have hy_mul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ d_p / 2)
  have heq_x : (d_p / 2) * ((2 * a / d_p) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x) =
      a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq s.x := by
    field_simp [hd_p.ne']
  have heq_v : (d_p / 2) * ((d_p / (2 * a)) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) =
      (d_p ^ 2 / (4 * a)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
    field_simp [ha.ne']; ring
  have hv_le : (d_p ^ 2 / (4 * a)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      (b * ρ_max⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).mpr hdom)
      (matWeightedNormSq_nonneg_of_posSemidef hK_psd v)
  have he_nn : 0 ≤ e * ‖netAvgMom s.mx - netAvg (stackedGrad gradf s.x)‖ ^ 2 := by positivity
  have hf_nn : 0 ≤ f_p * ‖s.mx - lagPrimalGrad α η γ gradf A R s.x s.lam‖ ^ 2 := by positivity
  have hg_nn : 0 ≤ g_p * ‖Aᵀ.toEuclideanLin s.mlam - (Aᵀ * R * A).toEuclideanLin s.x‖ ^ 2 := by
    positivity
  dsimp only [K, v] at hW_ge hy_mul heq_x heq_v hv_le ⊢
  linarith

/-- Uniform lower bound `f_star ≤ fspdaStormPointPotential ... s` under `IsSmoothLowerBounded` and
$d_p^2 \le 4 a (b \rho_{\max}^{-1} + c)$. -/
theorem le_fspdaStormPointPotential {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max a b c d_p e f_p g_p α η γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 ≤ b) (hd_p : 0 < d_p)
    (he : 0 ≤ e) (hf_p : 0 ≤ f_p) (hg_p : 0 ≤ g_p)
    (hdom : d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c))
    (s : FspdaStormState E n d) :
    f_star ≤ fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R s :=
  (hsmooth.le_globalObj hn (netAvg s.x)).trans
    (globalObj_le_fspdaStormPointPotential hspec ha hb hd_p he hf_p hg_p hdom s)

private theorem integrable_norm_sq_of_sub {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : Ω → H} (hg : Integrable g μ) (c : H)
    (hsub : Integrable (fun ω ↦ ‖g ω - c‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ := by
  refine ((hsub.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sub_add_cancel] using norm_add_sq_le_two (g ω - c) c

private theorem integrable_norm_add_sq' {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : Ω → H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ := by
  refine ((hf_sq.const_mul 2).add (hg_sq.const_mul 2)).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (hf.add hg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_add_sq_le_two (f ω) (g ω)

private theorem integrable_fspdaStormStep_mx_sq {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {ρ_min ρ_max bar_ρ_min bar_ρ_max α β η γ a_x a_lam : ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hmask : IsRandomMask mask)
    (s : FspdaStormState E n d) :
    let μ := (Measure.pi P_i).prod P_a
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx) μ ∧
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx‖ ^ 2) μ := by
  dsimp only
  let μ := (Measure.pi P_i).prod P_a
  have hstoc_pair : ∀ x lam,
      Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        stocLagPrimalGrad α η γ (stackedStocGrad stocGrad x ω.1) A (mask ω.2) x lam) μ ∧
      Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        ‖stocLagPrimalGrad α η γ (stackedStocGrad stocGrad x ω.1) A (mask ω.2) x lam‖ ^ 2) μ :=
    fun x lam ↦ by
      have hg_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          stackedStocGrad stocGrad x ω.1) μ := (hvar.integrable_stackedStocGrad x).comp_fst P_a
      have hg_sq := integrable_norm_sq_of_sub hg_int (stackedGrad gradf x)
        ((hvar.integrable_norm_stackedStocGrad_sub_sq x).comp_fst P_a)
      have hA_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          (γ / α) • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x) μ :=
        ((hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).comp_snd
          (Measure.pi P_i)).smul (γ / α)
      have hA_sq0 := integrable_norm_sq_of_sub
        (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x)
        ((Aᵀ * expectedMask P_a mask * A).toEuclideanLin x)
        ((integrable_and_norm_transpose_randIncidence_sub_sq_le hmask hspec x).1.congr
          (Filter.Eventually.of_forall fun _ ↦
            congrArg (‖·‖ ^ 2) (by rw [map_sub, LinearMap.sub_apply])))
      have hA_sq : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          ‖(γ / α) • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x‖ ^ 2) μ := by
        have heq : (fun ω_a ↦
            ‖(γ / α) • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x‖ ^ 2) =
            fun ω_a ↦
              (γ / α) ^ 2 * ‖(Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x‖ ^ 2 :=
          funext fun _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact ((heq ▸ hA_sq0.const_mul ((γ / α) ^ 2)) : Integrable _ P_a).comp_snd
          (Measure.pi P_i)
      have h12_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          stackedStocGrad stocGrad x ω.1 + (η / α) • Aᵀ.toEuclideanLin lam) μ :=
        hg_int.add (integrable_const _)
      have h12_sq := integrable_norm_add_sq' hg_int
        (integrable_const ((η / α) • Aᵀ.toEuclideanLin lam)) hg_sq (integrable_const _)
      have h123_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          (stackedStocGrad stocGrad x ω.1 + (η / α) • Aᵀ.toEuclideanLin lam) +
            (γ / α) • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x) μ := h12_int.add hA_int
      have h123_sq := integrable_norm_add_sq' h12_int hA_int h12_sq hA_sq
      have heq_fn : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
          stocLagPrimalGrad α η γ (stackedStocGrad stocGrad x ω.1) A (mask ω.2) x lam) =
          fun ω ↦ (stackedStocGrad stocGrad x ω.1 + (η / α) • Aᵀ.toEuclideanLin lam) +
            (γ / α) • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x :=
        funext fun _ ↦ stocLagPrimalGrad_def _ _ _ _ _ _ _ _
      rw [heq_fn]; exact ⟨h123_int, h123_sq⟩
  obtain ⟨hi1, hs1⟩ := hstoc_pair (s.x - α • s.mx) (s.lam + β • s.mlam)
  obtain ⟨hi2, hs2⟩ := hstoc_pair s.x s.lam
  have hsub_int : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ (1 - a_x) • (s.mx -
      stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ω.1) A (mask ω.2) s.x s.lam)) μ :=
    ((integrable_const s.mx).sub hi2).smul (1 - a_x)
  have hneg2 : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      -stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ω.1) A (mask ω.2) s.x s.lam) μ :=
    hi2.neg
  have hsub_sq : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ ‖(1 - a_x) • (s.mx -
      stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ω.1) A (mask ω.2) s.x s.lam)‖ ^ 2)
      μ := by
    have hbase := integrable_norm_add_sq' (integrable_const s.mx) hneg2
      (integrable_const (‖s.mx‖ ^ 2))
      (hs2.congr (Filter.Eventually.of_forall fun _ ↦ by simp))
    have heq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ ‖(1 - a_x) • (s.mx -
        stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ω.1) A (mask ω.2) s.x s.lam)‖ ^ 2) =
        fun ω ↦ (1 - a_x) ^ 2 * ‖s.mx + -stocLagPrimalGrad α η γ
          (stackedStocGrad stocGrad s.x ω.1) A (mask ω.2) s.x s.lam‖ ^ 2 :=
      funext fun _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sub_eq_add_neg s.mx]
    rw [heq]; exact hbase.const_mul ((1 - a_x) ^ 2)
  have hmx_eq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx) =
      fun ω ↦ stocLagPrimalGrad α η γ (stackedStocGrad stocGrad (s.x - α • s.mx) ω.1) A
          (mask ω.2) (s.x - α • s.mx) (s.lam + β • s.mlam) +
        (1 - a_x) • (s.mx - stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ω.1) A
          (mask ω.2) s.x s.lam) :=
    funext fun ω ↦ fspdaStormStep_mx α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)
  rw [hmx_eq]
  exact ⟨hi1.add hsub_int, integrable_norm_add_sq' hi1 hsub_int hs1 hsub_sq⟩

/-- One-step integrability of `fspdaStormPointPotential` together with all three stochastic
squared-error terms under `(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaStormPointPotential_step {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    {P_i : ∀ i, Measure (Ξ_i i)} [∀ i, IsProbabilityMeasure (P_i i)]
    {P_a : Measure Ξ_a} [IsProbabilityMeasure P_a]
    {ρ_min ρ_max bar_ρ_min bar_ρ_max a b c d_p e f_p g_p α β η γ a_x a_lam : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {mask : Ξ_a → E × Fin d → ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hmask : IsRandomMask mask)
    (hn : 0 < n) (s : FspdaStormState E n d) :
    let R := expectedMask P_a mask
    let μ := (Measure.pi P_i).prod P_a
    let s_next : (∀ i, Ξ_i i) × Ξ_a → FspdaStormState E n d :=
      fun ω ↦ fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)
    Integrable (fun ω ↦ ‖netAvgMom (s_next ω).mx - netAvg (stackedGrad gradf (s_next ω).x)‖ ^ 2)
      μ ∧
    Integrable (fun ω ↦
      ‖(s_next ω).mx - lagPrimalGrad α η γ gradf A R (s_next ω).x (s_next ω).lam‖ ^ 2) μ ∧
    Integrable (fun ω ↦
      ‖Aᵀ.toEuclideanLin (s_next ω).mlam - (Aᵀ * R * A).toEuclideanLin (s_next ω).x‖ ^ 2) μ ∧
    Integrable (fun ω ↦
      fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R (s_next ω)) μ := by
  dsimp only
  let R := expectedMask P_a mask
  let μ := (Measure.pi P_i).prod P_a
  obtain ⟨hmx_int, hmx_sq⟩ :=
    integrable_fspdaStormStep_mx_sq (β := β) (η := η) (γ := γ) (a_x := a_x) (a_lam := a_lam)
      (α := α) hspec hvar hmask s
  let T_avg : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := netAvg, map_add' := netAvg_add, map_smul' := netAvg_smul }
  have havg_int : Integrable (fun ω ↦
      netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx) μ :=
    T_avg.integrable_comp hmx_int
  have havg_sq : Integrable (fun ω ↦
      ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx‖ ^ 2) μ := by
    refine (hmx_sq.const_mul (n : ℝ)⁻¹).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        havg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), netAvgMom_def, netAvg_def, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hcs : ‖∑ i : Fin n, agentBlock
        (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx i‖ ^ 2 ≤
        (n : ℝ) * ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx‖ ^ 2 := by
      have h1 := (norm_sum_le Finset.univ fun i : Fin n ↦
        agentBlock (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx i)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun i : Fin n ↦ ‖agentBlock
          (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← norm_sq_eq_sum_agentBlock] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hne])
  have h1 : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
        netAvg (stackedGrad gradf (s.x - α • s.mx))‖ ^ 2) μ := by
    simpa only [sub_eq_add_neg] using
      integrable_norm_add_sq' havg_int
        (integrable_const (-netAvg (stackedGrad gradf (s.x - α • s.mx))))
        havg_sq (integrable_const _)
  have h2 : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
        lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)‖ ^ 2) μ := by
    simpa only [sub_eq_add_neg] using
      integrable_norm_add_sq' hmx_int
        (integrable_const (-lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)))
        hmx_sq (integrable_const _)
  have h3 : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖Aᵀ.toEuclideanLin (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mlam -
        (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2) μ := by
    have heq := funext fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ congrArg (‖·‖ ^ 2)
      (toEuclideanLin_transpose_mlam_step_sub α β η γ a_x a_lam stocGrad A R s ω.1 (mask ω.2))
    rw [heq]
    exact (integrable_mom_dual_err_pa (α := α) (a_lam := a_lam) hspec hmask s).1.comp_snd
      (Measure.pi P_i)
  refine ⟨h1, h2, h3, ?_⟩
  have hpot_eq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      fspdaStormPointPotential a b c d_p e f_p g_p α η γ f gradf A R
        (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2))) =
      fun ω ↦ (globalObj f (netAvg (s.x - α • s.mx)) +
          a * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq (s.x - α • s.mx) +
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
              (b • lapPinv A R + c • consensusMat n d)).weightedNormSq
            (dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam)) +
          d_p * (consensusMat n d).weightedInner (s.x - α • s.mx)
            (dualTrackVec α η gradf A (s.x - α • s.mx) (s.lam + β • s.mlam))) +
        e * ‖netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
          netAvg (stackedGrad gradf (s.x - α • s.mx))‖ ^ 2 +
        f_p * ‖(fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mx -
          lagPrimalGrad α η γ gradf A R (s.x - α • s.mx) (s.lam + β • s.mlam)‖ ^ 2 +
        g_p * ‖Aᵀ.toEuclideanLin
            (fspdaStormStep α β η γ a_x a_lam stocGrad A s ω.1 (mask ω.2)).mlam -
          (Aᵀ * R * A).toEuclideanLin (s.x - α • s.mx)‖ ^ 2 := by
    ext ω; rw [fspdaStormPointPotential_def]; simp only [fspdaStormStep_x, fspdaStormStep_lam, R]
  rw [hpot_eq]
  exact (((integrable_const _).add (h1.const_mul e)).add (h2.const_mul f_p)).add (h3.const_mul g_p)

end Papers.arxiv_2410_18774

end
