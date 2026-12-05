module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_09246.ProfileDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2408_09246.Kinematics
import Papers.arxiv_2408_09246.RateProfile

/-!
# Section 2.5: Rate Feedback Control and Implementation (arXiv:2408.09246v1)

Formalization of Section 2.5 (*Rate Feedback Control and Implementation*, Eqs. 36–39 and
Algorithm 1) of Seungyeop Han, Byeong-Un Jo, and Koki Ho,
*Time Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint*
(`arXiv:2408.09246v1`):

- Eq. (36): multivariable chain-rule and product-rule time derivative of the regulating angular
  velocity vector $\dot{\boldsymbol{\omega}}_R$ (`hasDerivAt_regulatingRateVec`).
- Eq. (37): convergence of the forward finite-difference partial derivative approximation as
  $\varepsilon \to 0$ (`forwardDiff_tendsto_deriv`).
- Eq. (38): time derivative of $\|J \hat{\mathbf{e}}(t)\|_2$ (`hasDerivAt_vecNorm_mulVec`),
  repaired piecewise time derivative of $\alpha_R(t)$ in both the unsaturated ($\theta_e < \eta$)
  and saturated ($\theta_e > \eta$) regimes (`hasDerivAt_alphaR_lt_eta`,
  `hasDerivAt_alphaR_gt_eta`), and two concrete counterexamples to the literal printed Eq. (38)
  (`eq38_missing_alphaMinDot_counterexample`, `eq38_saturated_regime_counterexample`).
- Eq. (39) and Algorithm 1: torque command saturation properties and control constraint
  satisfaction (`torqueCommand_eq_self_of_le`, `torqueCommand_eq_smul_of_lt`,
  `torqueCommand_norm_eq_of_lt`, `torqueCommand_norm_le`, `generateTorqueCommand_norm_le`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real
open scoped Quaternion Topology

/-! ## Private Helpers -/

private theorem vecNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Vec3) :
    vecNorm (c • v) = c * vecNorm v := by
  have hdot : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp only [Fin.sum_univ_three, dotProduct, Pi.smul_apply, smul_eq_mul]
    ring
  rw [vecNorm_def, vecNorm_def, hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem hasDerivAt_mulVec_component (J : Matrix (Fin 3) (Fin 3) ℝ)
    {eHat : ℝ → Vec3} {eHatDot : Vec3} {t : ℝ}
    (he : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) (eHatDot i) t) (i : Fin 3) :
    HasDerivAt (fun τ => (J *ᵥ eHat τ) i) ((J *ᵥ eHatDot) i) t := by
  have hsum :
      HasDerivAt (fun τ => ∑ j : Fin 3, J i j * eHat τ j)
        (∑ j : Fin 3, J i j * eHatDot j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (he j).const_mul (J i j)
  simpa [Matrix.mulVec, dotProduct] using hsum

private def diagInertia : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 2]

private theorem diagInertia_posDef : diagInertia.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagInertia]
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := by
      have hne : x ⬝ᵥ x ≠ 0 := (dotProduct_self_eq_zero_iff x).not.mpr hx
      exact lt_of_le_of_ne (dotProduct_self_nonneg x) hne.symm
    simp only [diagInertia, star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos ⊢
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem lambdaMax_diagInertia : lambdaMax diagInertia_posDef.1 = 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hge : (2 : ℝ) ≤ lambdaMax diagInertia_posDef.1 := by
    let x : Vec3 := ![0, 1, 0]
    have hx : x ⬝ᵥ x = 1 := by
      simp [x, dotProduct, Fin.sum_univ_three]
    have hle := vecNorm_mulVec_le_lambdaMax diagInertia_posDef hx
    have hJx : vecNorm (diagInertia *ᵥ x) = 2 := by
      have hdot : (diagInertia *ᵥ x) ⬝ᵥ (diagInertia *ᵥ x) = 4 := by
        simp [diagInertia, x, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
        norm_num
      rw [vecNorm_def, hdot, hsqrt4]
    linarith
  have hle : lambdaMax diagInertia_posDef.1 ≤ 2 := by
    obtain ⟨x, hx, hnorm⟩ := exists_unit_vecNorm_mulVec_eq_lambdaMax diagInertia_posDef
    rw [← hnorm]
    have hdot_le : (diagInertia *ᵥ x) ⬝ᵥ (diagInertia *ᵥ x) ≤ 4 := by
      simp only [diagInertia, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [dotProduct, Fin.sum_univ_three] at hx
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [vecNorm_def]
    calc
      Real.sqrt ((diagInertia *ᵥ x) ⬝ᵥ (diagInertia *ᵥ x)) ≤ Real.sqrt 4 :=
        Real.sqrt_le_sqrt hdot_le
      _ = 2 := hsqrt4
  exact le_antisymm hle hge

/-! ## Eq. (36): Time Derivative of the Regulating Angular Velocity Vector -/

/-- Multivariable chain-rule and product-rule derivation of the regulating angular velocity time
derivative $\dot{\boldsymbol{\omega}}_R$, Eq. (36) (`\label{eq:wr_dot}`,
`AAStemplatev2_0_6.tex:391-394`): when $\omega_R(\theta_e, \alpha_R, \omega_{R_{\max}})$ is
Fréchet differentiable with differential $L$, and $\theta_e, \alpha_R, \omega_{R_{\max}},
\hat{\mathbf{e}}$ are differentiable at $t$, the vector $\boldsymbol{\omega}_R(t) =
\omega_R(\theta_e(t), \alpha_R(t), \omega_{R_{\max}}(t))\,\hat{\mathbf{e}}(t)$ has derivative
`regulatingRateVecDot` using the three coordinate partial derivatives $L(1,0,0)$, $L(0,1,0)$,
and $L(0,0,1)$. -/
theorem hasDerivAt_regulatingRateVec
    {ωR : ℝ × ℝ × ℝ → ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {θe αR ωRMax : ℝ → ℝ} {eHat : ℝ → Vec3}
    {θeDot αRDot ωRMaxDotVal : ℝ} {eHatDot : Vec3} {t : ℝ}
    (hωR : HasFDerivAt ωR L (θe t, αR t, ωRMax t))
    (hθe : HasDerivAt θe θeDot t)
    (hαR : HasDerivAt αR αRDot t)
    (hωRMax : HasDerivAt ωRMax ωRMaxDotVal t)
    (heHat : HasDerivAt eHat eHatDot t) :
    HasDerivAt (fun τ => regulatingRateVec (ωR (θe τ, αR τ, ωRMax τ)) (eHat τ))
      (regulatingRateVecDot (L (1, 0, 0)) θeDot (L (0, 1, 0)) αRDot
        (L (0, 0, 1)) ωRMaxDotVal (ωR (θe t, αR t, ωRMax t)) (eHat t) eHatDot) t := by
  have htriple :
      HasDerivAt (fun τ => (θe τ, αR τ, ωRMax τ)) (θeDot, αRDot, ωRMaxDotVal) t :=
    hθe.prodMk (hαR.prodMk hωRMax)
  have hcomp :
      HasDerivAt (fun τ => ωR (θe τ, αR τ, ωRMax τ)) (L (θeDot, αRDot, ωRMaxDotVal)) t :=
    hωR.comp_hasDerivAt t htriple
  have hdecomp :
      (θeDot, αRDot, ωRMaxDotVal) =
        θeDot • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          αRDot • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          ωRMaxDotVal • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL :
      L (θeDot, αRDot, ωRMaxDotVal) =
        L (1, 0, 0) * θeDot + L (0, 1, 0) * αRDot + L (0, 0, 1) * ωRMaxDotVal := by
    rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hsmul := hcomp.fun_smul heHat
  rw [hL, add_comm] at hsmul
  simpa [regulatingRateVec_def, regulatingRateVecDot_def] using hsmul

/-! ## Eq. (37): Forward Finite-Difference Partial Derivative Approximation -/

/-- Convergence of the forward finite-difference quotient `(f (x + ε) - f x) / ε` to the
derivative `f'` as $\varepsilon \to 0$ ($\varepsilon \neq 0$), Eq. (37)
(`\label{eq:wr_partial}`, `AAStemplatev2_0_6.tex:395-399`). -/
theorem forwardDiff_tendsto_deriv {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Filter.Tendsto (fun ε => forwardDiff f x ε) (𝓝[≠] 0) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  refine hslope.congr fun ε => ?_
  rw [forwardDiff_def, smul_eq_mul, inv_mul_eq_div]

/-! ## Eq. (38): Derivative of `vecNorm (J *ᵥ eHat t)`, Repaired `alphaR` Derivative, and Errata -/

/-- Time derivative of the inertia-weighted eigen-axis norm $\|J \hat{\mathbf{e}}(t)\|_2$,
underlying the second term of Eq. (38) (`\label{eq:alpha_R_dot}`,
`AAStemplatev2_0_6.tex:401-408`). -/
theorem hasDerivAt_vecNorm_mulVec (J : Matrix (Fin 3) (Fin 3) ℝ)
    {eHat : ℝ → Vec3} {eHatDot : Vec3} {t : ℝ}
    (he : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) (eHatDot i) t)
    (hJe_pos : 0 < vecNorm (J *ᵥ eHat t)) :
    HasDerivAt (fun τ => vecNorm (J *ᵥ eHat τ))
      (((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) / vecNorm (J *ᵥ eHat t)) t := by
  have hv_comp := hasDerivAt_mulVec_component J he
  have hdot :
      HasDerivAt (fun τ => (J *ᵥ eHat τ) ⬝ᵥ (J *ᵥ eHat τ))
        (2 * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot))) t := by
    have hsum :
        HasDerivAt (fun τ => ∑ i : Fin 3, (J *ᵥ eHat τ) i * (J *ᵥ eHat τ) i)
          (∑ i : Fin 3,
            ((J *ᵥ eHatDot) i * (J *ᵥ eHat t) i + (J *ᵥ eHat t) i * (J *ᵥ eHatDot) i)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (hv_comp i).fun_mul (hv_comp i)
    have hval :
        ∑ i : Fin 3,
            ((J *ᵥ eHatDot) i * (J *ᵥ eHat t) i + (J *ᵥ eHat t) i * (J *ᵥ eHatDot) i) =
          2 * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) := by
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    rw [hval] at hsum
    simpa [dotProduct] using hsum
  have hdot_ne : (J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHat t) ≠ 0 := by
    rw [← vecNorm_sq]
    exact pow_ne_zero 2 hJe_pos.ne'
  have hsqrt := hdot.sqrt hdot_ne
  have hsimp :
      (2 * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot))) /
          (2 * Real.sqrt ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHat t))) =
        ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) / vecNorm (J *ᵥ eHat t) := by
    rw [← vecNorm_def]
    field_simp [hJe_pos.ne']
  rw [hsimp] at hsqrt
  simpa [vecNorm_def] using hsqrt

private theorem hasDerivAt_alphaMaxFn (J : Matrix (Fin 3) (Fin 3) ℝ) (γ uMax : ℝ)
    {normSum : ℝ → ℝ} {eHat : ℝ → Vec3} {dNormSum : ℝ} {eHatDot : Vec3} {t : ℝ}
    (hnormSum : HasDerivAt normSum dNormSum t)
    (he : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) (eHatDot i) t)
    (hJe_pos : 0 < vecNorm (J *ᵥ eHat t)) :
    let αMaxFn : ℝ → ℝ := fun τ => (γ / vecNorm (J *ᵥ eHat τ)) * (uMax - normSum τ)
    HasDerivAt αMaxFn
      (-(αMaxFn t / vecNorm (J *ᵥ eHat t) ^ 2) * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) -
        (γ / vecNorm (J *ᵥ eHat t)) * dNormSum) t := by
  intro αMaxFn
  have hv := hasDerivAt_vecNorm_mulVec J he hJe_pos
  have hdiv :
      HasDerivAt (fun τ => γ / vecNorm (J *ᵥ eHat τ))
        (-(γ * (((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) / vecNorm (J *ᵥ eHat t))) /
          vecNorm (J *ᵥ eHat t) ^ 2) t := by
    simpa using (hasDerivAt_const t γ).fun_div hv hJe_pos.ne'
  have hmargin : HasDerivAt (fun τ => uMax - normSum τ) (-dNormSum) t := by
    simpa using (hasDerivAt_const t uMax).fun_sub hnormSum
  have hprod := hdiv.fun_mul hmargin
  have heq :
      (-(γ * (((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) / vecNorm (J *ᵥ eHat t))) /
          vecNorm (J *ᵥ eHat t) ^ 2) * (uMax - normSum t) +
        (γ / vecNorm (J *ᵥ eHat t)) * (-dNormSum) =
      -(αMaxFn t / vecNorm (J *ᵥ eHat t) ^ 2) * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) -
        (γ / vecNorm (J *ᵥ eHat t)) * dNormSum := by
    dsimp only [αMaxFn]
    field_simp [hJe_pos.ne']
    ring
  rw [heq] at hprod
  exact hprod

/-- Repaired time derivative of the regulating acceleration $\alpha_R(t)$ in the unsaturated
regime $\theta_e(t) < \eta$ (Eqs. 21, 22, 23, and repaired Eq. 38,
`AAStemplatev2_0_6.tex:269-283,401-409`). Includes the $(1 - \sigma)\dot{\alpha}_{\min}$ term
omitted from literal Eq. (38). -/
theorem hasDerivAt_alphaR_lt_eta {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    {θe normSum : ℝ → ℝ} {eHat : ℝ → Vec3}
    {θeDot η γ uMax dNormSum : ℝ} {eHatDot : Vec3} {t : ℝ}
    (hη : 0 < η) (hθlt : θe t < η)
    (hθe : HasDerivAt θe θeDot t)
    (hnormSum : HasDerivAt normSum dNormSum t)
    (he : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) (eHatDot i) t)
    (hJe_pos : 0 < vecNorm (J *ᵥ eHat t)) :
    let αMinFn : ℝ → ℝ := fun τ => (γ / lambdaMax hJ) * (uMax - normSum τ)
    let αMaxFn : ℝ → ℝ := fun τ => (γ / vecNorm (J *ᵥ eHat τ)) * (uMax - normSum τ)
    HasDerivAt (fun τ => alphaR (θe τ) η (αMinFn τ) (αMaxFn τ))
      (alphaRDotRepaired hJ (θe t) θeDot η γ (αMinFn t) (αMaxFn t) dNormSum
        (eHat t) eHatDot) t := by
  intro αMinFn αMaxFn
  have hσ : HasDerivAt (fun τ => θe τ / η) (θeDot / η) t := hθe.div_const η
  have h1σ : HasDerivAt (fun τ => 1 - θe τ / η) (-(θeDot / η)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hσ
  have hαMin : HasDerivAt αMinFn (-(γ / lambdaMax hJ) * dNormSum) t := by
    have hmargin : HasDerivAt (fun τ => uMax - normSum τ) (-dNormSum) t := by
      simpa using (hasDerivAt_const t uMax).fun_sub hnormSum
    have hmul := hmargin.const_mul (γ / lambdaMax hJ)
    have hrew : (γ / lambdaMax hJ) * (-dNormSum) = -(γ / lambdaMax hJ) * dNormSum := by ring
    rw [hrew] at hmul
    exact hmul
  have hαMax := hasDerivAt_alphaMaxFn J γ uMax hnormSum he hJe_pos
  have hlin := (h1σ.fun_mul hαMin).fun_add (hσ.fun_mul hαMax)
  have hev :
      (fun τ => alphaR (θe τ) η (αMinFn τ) (αMaxFn τ)) =ᶠ[𝓝 t]
        fun τ => (1 - θe τ / η) * αMinFn τ + (θe τ / η) * αMaxFn τ := by
    have hlt_ev : ∀ᶠ τ in 𝓝 t, θe τ < η :=
      hθe.continuousAt.eventually (isOpen_Iio.mem_nhds hθlt)
    filter_upwards [hlt_ev] with τ hτ
    rw [alphaR_def, linSat_of_lt hτ]
  have hderiv := hlin.congr_of_eventuallyEq hev
  have hval :
      (-(θeDot / η) * αMinFn t + (1 - θe t / η) * (-(γ / lambdaMax hJ) * dNormSum)) +
        ((θeDot / η) * αMaxFn t +
          (θe t / η) *
            (-(αMaxFn t / vecNorm (J *ᵥ eHat t) ^ 2) * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) -
              (γ / vecNorm (J *ᵥ eHat t)) * dNormSum)) =
        alphaRDotRepaired hJ (θe t) θeDot η γ (αMinFn t) (αMaxFn t) dNormSum
          (eHat t) eHatDot := by
    rw [alphaRDotRepaired_def]
    dsimp only
    rw [linSat_of_lt hθlt, ite_eq_left_iff.mpr (fun h => (h hθlt).elim)]
    have hη_ne : η ≠ 0 := hη.ne'
    have hJe_ne : vecNorm (J *ᵥ eHat t) ≠ 0 := hJe_pos.ne'
    field_simp [hη_ne, hJe_ne]
    ring
  rw [hval] at hderiv
  exact hderiv

/-- Repaired time derivative of the regulating acceleration $\alpha_R(t)$ in the saturated regime
$\theta_e(t) > \eta$ (Eqs. 21, 22, 23, and repaired Eq. 38,
`AAStemplatev2_0_6.tex:269-283,401-409`). Since $\sigma(\theta_e; \eta) \equiv 1$ in a
neighborhood of $t$, the $\dot{\theta}_e / \eta$ term vanishes and $\alpha_R(t) = \alpha_{\max}(t)$
locally. -/
theorem hasDerivAt_alphaR_gt_eta {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    {θe normSum : ℝ → ℝ} {eHat : ℝ → Vec3}
    {θeDot η γ uMax dNormSum : ℝ} {eHatDot : Vec3} {t : ℝ}
    (hθgt : η < θe t)
    (hθe : ContinuousAt θe t)
    (hnormSum : HasDerivAt normSum dNormSum t)
    (he : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) (eHatDot i) t)
    (hJe_pos : 0 < vecNorm (J *ᵥ eHat t)) :
    let αMinFn : ℝ → ℝ := fun τ => (γ / lambdaMax hJ) * (uMax - normSum τ)
    let αMaxFn : ℝ → ℝ := fun τ => (γ / vecNorm (J *ᵥ eHat τ)) * (uMax - normSum τ)
    HasDerivAt (fun τ => alphaR (θe τ) η (αMinFn τ) (αMaxFn τ))
      (alphaRDotRepaired hJ (θe t) θeDot η γ (αMinFn t) (αMaxFn t) dNormSum
        (eHat t) eHatDot) t := by
  intro αMinFn αMaxFn
  have hαMax := hasDerivAt_alphaMaxFn J γ uMax hnormSum he hJe_pos
  have hev :
      (fun τ => alphaR (θe τ) η (αMinFn τ) (αMaxFn τ)) =ᶠ[𝓝 t] αMaxFn := by
    have hgt_ev : ∀ᶠ τ in 𝓝 t, η < θe τ :=
      hθe.eventually (isOpen_Ioi.mem_nhds hθgt)
    filter_upwards [hgt_ev] with τ hτ
    exact alphaR_of_ge hτ.le (αMinFn τ) (αMaxFn τ)
  have hderiv := hαMax.congr_of_eventuallyEq hev
  have hval :
      -(αMaxFn t / vecNorm (J *ᵥ eHat t) ^ 2) * ((J *ᵥ eHat t) ⬝ᵥ (J *ᵥ eHatDot)) -
        (γ / vecNorm (J *ᵥ eHat t)) * dNormSum =
      alphaRDotRepaired hJ (θe t) θeDot η γ (αMinFn t) (αMaxFn t) dNormSum
        (eHat t) eHatDot := by
    rw [alphaRDotRepaired_def]
    dsimp only
    rw [linSat_of_ge hθgt.le, ite_eq_right_iff.mpr (fun h => (not_lt.mpr hθgt.le h).elim)]
    ring
  rw [hval] at hderiv
  exact hderiv

/-- Counterexample 1 to literal Eq. (38) (`AAStemplatev2_0_6.tex:401-409`, missing
$(1 - \sigma)\dot{\alpha}_{\min}$ term): for $J = \mathrm{diag}(1, 2, 2) \succ 0$, constant unit
eigen-axis $\hat{\mathbf{e}}(t) = (1, 0, 0)^\top$, constant unsaturated error angle
$\theta_e(t) = 1/2 \in (0, \eta)$ with $\eta = 1$, $\gamma = 1$, $u_{\max} = 10$, and smooth
trajectories ${}^{\mathcal{B}}\dot{\boldsymbol{\omega}}_{\mathcal{D}}(t) = (1 + t, 0, 0)^\top$,
$\boldsymbol{\omega}_{\mathcal{B}}(t) = \mathbf{0}$ (so the torque load
$\|J {}^{\mathcal{B}}\dot{\boldsymbol{\omega}}_{\mathcal{D}}(t)\| +
\|\boldsymbol{\omega}_{\mathcal{B}}(t) \times J \boldsymbol{\omega}_{\mathcal{B}}(t)\| = 1 + t$ on
$(-1, \infty)$ has torque margin $9 > 0$ and slope $1$ at $t = 0$), the true time derivative of
$\alpha_R(t)$ at $t = 0$ is $-3/4$, whereas literal Eq. (38) evaluates to $-1/2 \neq -3/4$. -/
theorem eq38_missing_alphaMinDot_counterexample :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (hJ : J.PosDef) (θe : ℝ → ℝ)
      (ωDDot ωB eHat : ℝ → Vec3) (η γ uMax dTrue : ℝ),
      0 < η ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < uMax ∧ 0 < torqueMargin J uMax (ωDDot 0) (ωB 0) ∧
      0 < θe 0 ∧ θe 0 < η ∧ eHat 0 ⬝ᵥ eHat 0 = 1 ∧
      HasDerivAt θe 0 0 ∧
      HasDerivAt (fun τ => vecNorm (J *ᵥ ωDDot τ) + vecNorm (ωB τ ⨯₃ (J *ᵥ ωB τ))) 1 0 ∧
      (∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) 0 0) ∧
      HasDerivAt
        (fun τ => alphaR (θe τ) η
          (alphaMin hJ.1 γ uMax (ωDDot τ) (ωB τ))
          (alphaMax J γ uMax (ωDDot τ) (ωB τ) (eHat τ)))
        dTrue 0 ∧
      dTrue = -(3 / 4 : ℝ) ∧
      alphaRDot J (θe 0) 0 η γ
        (alphaMin hJ.1 γ uMax (ωDDot 0) (ωB 0))
        (alphaMax J γ uMax (ωDDot 0) (ωB 0) (eHat 0))
        1 (eHat 0) 0 = -(1 / 2 : ℝ) ∧
      alphaRDot J (θe 0) 0 η γ
        (alphaMin hJ.1 γ uMax (ωDDot 0) (ωB 0))
        (alphaMax J γ uMax (ωDDot 0) (ωB 0) (eHat 0))
        1 (eHat 0) 0 ≠ dTrue := by
  let θe : ℝ → ℝ := fun _ => (1 / 2 : ℝ)
  let ωDDot : ℝ → Vec3 := fun τ => ![1 + τ, 0, 0]
  let ωB : ℝ → Vec3 := fun _ => (0 : Vec3)
  let eHat : ℝ → Vec3 := fun _ => ![1, 0, 0]
  let normSum : ℝ → ℝ :=
    fun τ => vecNorm (diagInertia *ᵥ ωDDot τ) + vecNorm (ωB τ ⨯₃ (diagInertia *ᵥ ωB τ))
  have hns_eq : ∀ τ : ℝ, -1 < τ → normSum τ = 1 + τ := by
    intro τ hτ
    have hdot1 : (diagInertia *ᵥ ωDDot τ) ⬝ᵥ (diagInertia *ᵥ ωDDot τ) = (1 + τ) ^ 2 := by
      simp [diagInertia, ωDDot, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
      ring
    have hdot2 : (ωB τ ⨯₃ (diagInertia *ᵥ ωB τ)) ⬝ᵥ (ωB τ ⨯₃ (diagInertia *ᵥ ωB τ)) = 0 := by
      simp [ωB]
    simp only [normSum, vecNorm_def, hdot1, hdot2, Real.sqrt_sq (by linarith : 0 ≤ 1 + τ),
      Real.sqrt_zero, add_zero]
  have hns_zero : normSum 0 = 1 := by
    simpa using hns_eq 0 (by norm_num)
  have hmargin : torqueMargin diagInertia 10 (ωDDot 0) (ωB 0) = 9 := by
    rw [torqueMargin_def]
    have h1 : vecNorm (diagInertia *ᵥ ωDDot 0) + vecNorm (ωB 0 ⨯₃ (diagInertia *ᵥ ωB 0)) = 1 :=
      hns_zero
    linarith
  have he_dot : eHat 0 ⬝ᵥ eHat 0 = 1 := by
    simp [eHat, dotProduct, Fin.sum_univ_three]
  have hJe_norm : vecNorm (diagInertia *ᵥ eHat 0) = 1 := by
    have hdot : (diagInertia *ᵥ eHat 0) ⬝ᵥ (diagInertia *ᵥ eHat 0) = 1 := by
      simp [diagInertia, eHat, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    rw [vecNorm_def, hdot, Real.sqrt_one]
  have hJe_pos : 0 < vecNorm (diagInertia *ᵥ eHat 0) := by linarith
  have hθe_deriv : HasDerivAt θe 0 0 := hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
  have hns_deriv : HasDerivAt normSum 1 0 := by
    have hlin : HasDerivAt (fun τ : ℝ => 1 + τ) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with τ hτ
    exact hns_eq τ hτ
  have he_deriv : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) ((0 : Vec3) i) 0 :=
    fun i => hasDerivAt_const (0 : ℝ) (eHat 0 i)
  have hderiv :=
    hasDerivAt_alphaR_lt_eta diagInertia_posDef.1 (η := 1) (γ := 1) (uMax := 10)
      (eHatDot := (0 : Vec3)) (by norm_num) (by norm_num : θe 0 < 1)
      hθe_deriv hns_deriv he_deriv hJe_pos
  dsimp only at hderiv
  have hfun_eq :
      (fun τ => alphaR (θe τ) 1
        (alphaMin diagInertia_posDef.1 1 10 (ωDDot τ) (ωB τ))
        (alphaMax diagInertia 1 10 (ωDDot τ) (ωB τ) (eHat τ))) =
      (fun τ => alphaR (θe τ) 1
        ((1 / lambdaMax diagInertia_posDef.1) * (10 - normSum τ))
        ((1 / vecNorm (diagInertia *ᵥ eHat τ)) * (10 - normSum τ))) := by
    funext τ
    simp only [alphaMin_def, alphaMax_def, torqueMargin_def, normSum]
    ring_nf
  have hdTrue :
      alphaRDotRepaired diagInertia_posDef.1 (θe 0) 0 1 1
        ((1 / lambdaMax diagInertia_posDef.1) * (10 - normSum 0))
        ((1 / vecNorm (diagInertia *ᵥ eHat 0)) * (10 - normSum 0))
        1 (eHat 0) 0 = -(3 / 4 : ℝ) := by
    rw [alphaRDotRepaired_def]
    dsimp only
    rw [linSat_of_lt (by norm_num : θe 0 < 1),
      ite_eq_left_iff.mpr (fun h => (h (by norm_num : θe 0 < 1)).elim),
      lambdaMax_diagInertia, hJe_norm, hns_zero]
    simp [θe]
    norm_num
  have hlit :
      alphaRDot diagInertia (θe 0) 0 1 1
        (alphaMin diagInertia_posDef.1 1 10 (ωDDot 0) (ωB 0))
        (alphaMax diagInertia 1 10 (ωDDot 0) (ωB 0) (eHat 0))
        1 (eHat 0) 0 = -(1 / 2 : ℝ) := by
    rw [alphaRDot_def, alphaMin_def, alphaMax_def]
    dsimp only
    rw [linSat_of_lt (by norm_num : θe 0 < 1), lambdaMax_diagInertia, hJe_norm, hmargin]
    simp [θe]
  refine ⟨diagInertia, diagInertia_posDef, θe, ωDDot, ωB, eHat, 1, 1, 10, -(3 / 4 : ℝ),
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
    by norm_num [θe], by norm_num [θe], he_dot, hθe_deriv, hns_deriv, he_deriv,
    ?_, rfl, hlit, ?_⟩
  · rw [hfun_eq]
    rw [hdTrue] at hderiv
    exact hderiv
  · rw [hlit]
    norm_num

/-- Counterexample 2 to literal Eq. (38) (`AAStemplatev2_0_6.tex:401-409`, saturated regime
$\theta_e > \eta$): for $J = \mathrm{diag}(1, 2, 2) \succ 0$, constant unit eigen-axis
$\hat{\mathbf{e}}(t) = (1, 0, 0)^\top$, $\theta_e(t) = 2 + t > \eta = 1$ ($\dot{\theta}_e = 1$),
$\gamma = 1$, $u_{\max} = 10$, and zero angular acceleration and body rate
${}^{\mathcal{B}}\dot{\boldsymbol{\omega}}_{\mathcal{D}}(t) = \mathbf{0}$,
$\boldsymbol{\omega}_{\mathcal{B}}(t) = \mathbf{0}$ (torque margin $10 > 0$, load slope $0$),
$\alpha_R(t)$ is locally constant near $t = 0$ with true derivative $0$, whereas literal Eq. (38)
evaluates to $5 \neq 0$. -/
theorem eq38_saturated_regime_counterexample :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (hJ : J.PosDef) (θe : ℝ → ℝ)
      (ωDDot ωB eHat : ℝ → Vec3) (η γ uMax : ℝ),
      0 < η ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < uMax ∧ 0 < torqueMargin J uMax (ωDDot 0) (ωB 0) ∧
      η < θe 0 ∧ eHat 0 ⬝ᵥ eHat 0 = 1 ∧
      HasDerivAt θe 1 0 ∧
      HasDerivAt (fun τ => vecNorm (J *ᵥ ωDDot τ) + vecNorm (ωB τ ⨯₃ (J *ᵥ ωB τ))) 0 0 ∧
      (∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) 0 0) ∧
      HasDerivAt
        (fun τ => alphaR (θe τ) η
          (alphaMin hJ.1 γ uMax (ωDDot τ) (ωB τ))
          (alphaMax J γ uMax (ωDDot τ) (ωB τ) (eHat τ)))
        0 0 ∧
      alphaRDot J (θe 0) 1 η γ
        (alphaMin hJ.1 γ uMax (ωDDot 0) (ωB 0))
        (alphaMax J γ uMax (ωDDot 0) (ωB 0) (eHat 0))
        0 (eHat 0) 0 = 5 ∧
      alphaRDot J (θe 0) 1 η γ
        (alphaMin hJ.1 γ uMax (ωDDot 0) (ωB 0))
        (alphaMax J γ uMax (ωDDot 0) (ωB 0) (eHat 0))
        0 (eHat 0) 0 ≠ 0 := by
  let θe : ℝ → ℝ := fun τ => 2 + τ
  let ωDDot : ℝ → Vec3 := fun _ => (0 : Vec3)
  let ωB : ℝ → Vec3 := fun _ => (0 : Vec3)
  let eHat : ℝ → Vec3 := fun _ => ![1, 0, 0]
  let normSum : ℝ → ℝ :=
    fun τ => vecNorm (diagInertia *ᵥ ωDDot τ) + vecNorm (ωB τ ⨯₃ (diagInertia *ᵥ ωB τ))
  have hns_eq : normSum = fun _ => (0 : ℝ) := by
    funext τ
    simp [normSum, ωDDot, ωB, vecNorm_def]
  have hmargin : torqueMargin diagInertia 10 (ωDDot 0) (ωB 0) = 10 := by
    simp [torqueMargin_def, ωDDot, ωB, vecNorm_def]
  have he_dot : eHat 0 ⬝ᵥ eHat 0 = 1 := by
    simp [eHat, dotProduct, Fin.sum_univ_three]
  have hJe_norm : vecNorm (diagInertia *ᵥ eHat 0) = 1 := by
    have hdot : (diagInertia *ᵥ eHat 0) ⬝ᵥ (diagInertia *ᵥ eHat 0) = 1 := by
      simp [diagInertia, eHat, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    rw [vecNorm_def, hdot, Real.sqrt_one]
  have hJe_pos : 0 < vecNorm (diagInertia *ᵥ eHat 0) := by linarith
  have hθe_deriv : HasDerivAt θe 1 0 := by
    simpa [θe] using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
  have hns_deriv : HasDerivAt normSum 0 0 := by
    rw [hns_eq]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he_deriv : ∀ i : Fin 3, HasDerivAt (fun τ => eHat τ i) ((0 : Vec3) i) 0 :=
    fun i => hasDerivAt_const (0 : ℝ) (eHat 0 i)
  have hgt : (1 : ℝ) < θe 0 := by norm_num [θe]
  have hderiv :=
    hasDerivAt_alphaR_gt_eta diagInertia_posDef.1 (θeDot := 1) (η := 1) (γ := 1) (uMax := 10)
      (eHatDot := (0 : Vec3)) hgt hθe_deriv.continuousAt hns_deriv he_deriv hJe_pos
  dsimp only at hderiv
  have hfun_eq :
      (fun τ => alphaR (θe τ) 1
        (alphaMin diagInertia_posDef.1 1 10 (ωDDot τ) (ωB τ))
        (alphaMax diagInertia 1 10 (ωDDot τ) (ωB τ) (eHat τ))) =
      (fun τ => alphaR (θe τ) 1
        ((1 / lambdaMax diagInertia_posDef.1) * (10 - normSum τ))
        ((1 / vecNorm (diagInertia *ᵥ eHat τ)) * (10 - normSum τ))) := by
    funext τ
    simp only [alphaMin_def, alphaMax_def, torqueMargin_def, normSum]
    ring_nf
  have hdTrue :
      alphaRDotRepaired diagInertia_posDef.1 (θe 0) 1 1 1
        ((1 / lambdaMax diagInertia_posDef.1) * (10 - normSum 0))
        ((1 / vecNorm (diagInertia *ᵥ eHat 0)) * (10 - normSum 0))
        0 (eHat 0) 0 = 0 := by
    rw [alphaRDotRepaired_def]
    dsimp only
    rw [linSat_of_ge hgt.le, ite_eq_right_iff.mpr (fun h => (not_lt.mpr hgt.le h).elim)]
    simp [hns_eq]
  have hlit :
      alphaRDot diagInertia (θe 0) 1 1 1
        (alphaMin diagInertia_posDef.1 1 10 (ωDDot 0) (ωB 0))
        (alphaMax diagInertia 1 10 (ωDDot 0) (ωB 0) (eHat 0))
        0 (eHat 0) 0 = 5 := by
    rw [alphaRDot_def, alphaMin_def, alphaMax_def]
    dsimp only
    rw [linSat_of_ge hgt.le, lambdaMax_diagInertia, hJe_norm, hmargin]
    norm_num
  refine ⟨diagInertia, diagInertia_posDef, θe, ωDDot, ωB, eHat, 1, 1, 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
    hgt, he_dot, hθe_deriv, hns_deriv, he_deriv, ?_, hlit, ?_⟩
  · rw [hfun_eq]
    rw [hdTrue] at hderiv
    exact hderiv
  · rw [hlit]
    norm_num

/-! ## Eq. (39) and Algorithm 1: Saturated Torque Command and Control Constraint -/

/-- When $\|\mathbf{u}\|_2 \le u_{\max}$, the saturated torque command returns $\mathbf{u}$
unchanged, Eq. (39) (`\label{eq:control_trq}`, `AAStemplatev2_0_6.tex:411-417`). -/
theorem torqueCommand_eq_self_of_le {uMax : ℝ} {u : Vec3} (hu : vecNorm u ≤ uMax) :
    torqueCommand uMax u = u := by
  rw [torqueCommand_def, ite_eq_left_iff.mpr (fun h => (h hu).elim)]

/-- When $\|\mathbf{u}\|_2 > u_{\max}$, the saturated torque command scales $\mathbf{u}$ to
$u_{\max} \hat{\mathbf{u}}$, Eq. (39) (`\label{eq:control_trq}`,
`AAStemplatev2_0_6.tex:411-417`). -/
theorem torqueCommand_eq_smul_of_lt {uMax : ℝ} {u : Vec3} (hu : uMax < vecNorm u) :
    torqueCommand uMax u = uMax • unitVec u := by
  rw [torqueCommand_def, ite_eq_right_iff.mpr (fun h => (not_le.mpr hu h).elim)]

/-- When $0 \le u_{\max} < \|\mathbf{u}\|_2$, the saturated torque command has norm exactly
$u_{\max}$, Eq. (39) (`\label{eq:control_trq}`, `AAStemplatev2_0_6.tex:411-417`). -/
theorem torqueCommand_norm_eq_of_lt {uMax : ℝ} {u : Vec3}
    (huMax : 0 ≤ uMax) (hu : uMax < vecNorm u) :
    vecNorm (torqueCommand uMax u) = uMax := by
  rw [torqueCommand_eq_smul_of_lt hu, vecNorm_smul_nonneg huMax,
    vecNorm_unitVec (lt_of_le_of_lt huMax hu), mul_one]

/-- For every $u_{\max} \ge 0$ and every control vector $\mathbf{u} \in \mathbb{R}^3$, the
saturated torque command satisfies $\|\mathbf{u}_{\mathrm{cmd}}\|_2 \le u_{\max}$, Eq. (39)
(`\label{eq:control_trq}`, `AAStemplatev2_0_6.tex:411-417`). -/
theorem torqueCommand_norm_le {uMax : ℝ} (huMax : 0 ≤ uMax) (u : Vec3) :
    vecNorm (torqueCommand uMax u) ≤ uMax := by
  by_cases h : vecNorm u ≤ uMax
  · rw [torqueCommand_eq_self_of_le h]
    exact h
  · rw [torqueCommand_norm_eq_of_lt huMax (not_le.mp h)]

/-- Algorithm 1 (*Torque Command Generation*, Section 2.5, `AAStemplatev2_0_6.tex:420-436`)
always produces a command torque satisfying the control constraint
$\|\mathbf{u}_{\mathrm{cmd}}\|_2 \le u_{\max}$ whenever $u_{\max} \ge 0$. -/
theorem generateTorqueCommand_norm_le
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (ωMax : ℝ) {uMax : ℝ} (huMax : 0 ≤ uMax)
    (dMax γ η β1 β2 ε dNormSum : ℝ)
    (profileFn : ℝ → ℝ → ℝ → ℝ)
    (qB qD : ℍ[ℝ]) (ωB ωD ωDDot : Vec3) :
    vecNorm
      (generateTorqueCommand hJ ωMax uMax dMax γ η β1 β2 ε dNormSum profileFn
        qB qD ωB ωD ωDDot) ≤ uMax := by
  rw [generateTorqueCommand_def]
  exact torqueCommand_norm_le huMax _

end Papers.arxiv_2408_09246
