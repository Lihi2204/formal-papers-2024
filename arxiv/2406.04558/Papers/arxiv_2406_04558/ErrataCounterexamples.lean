module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04558.ConstrainedOpt
public import Papers.arxiv_2406_04558.NuPIMomentum

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples and Sharp Repairs for Compiled Source Discrepancies

Formalization under standard Lean axioms of genuine-carrier counterexamples and sharp repairs
for three typographical errata in Sohrabi et al., *On PI Controllers for Updating Lagrange
Multipliers in Constrained Optimization* (`arXiv:2406.04558v1`):

1. **Alternating GDA expanded primal update (`eq:alternating_gda_updates`)**: the expanded
   formula prints the previous multiplier $\theta_t$ instead of the updated multiplier
   $\theta_{t+1}$. `altGDAStep_primal_sub_sourceErrataPrimal` quantifies the exact discrepancy
   $- \eta_p J c(x_t) (\theta_{t+1} - \theta_t)$, and
   `exists_altGDASourceErrataPrimal_ne_fin2` evaluates both updates explicitly on
   `EuclideanSpace ℝ (Fin 2)` to separate $(-1/2, -1/2)$ from $(-1, -1)$.
2. **Mode C interval (`sec:one_over_x`, `appx:nupi_momentum_connections`)**: the text prints
   $e_t \in [0, \kappa \xi_{t-1}]$ for the Mode C region where $\Delta \nu\mathrm{PI} /
   \Delta \mathrm{GA} \le 0$. `exists_modeC_kappa_interval_counterexample` shows that at
   $(\nu, \kappa_p, \kappa_i) = (0, 2, 1)$, $\xi = 1$, and $e = 1 \in [0, 2]$, the relative
   update ratio equals $1 > 0$, whereas on $(0, \psi \xi]$ with
   $\psi = \kappa_p (1 - \nu) / (\kappa_i + \kappa_p (1 - \nu)) = 2/3$ the ratio is $\le 0$.
3. **Table 1 practical $\nu\mathrm{PI}$ entry (`tab:momentum_as_nupi_summary`)**: the row
   "$\nu\mathrm{PI}(\nu, \kappa_p, \kappa_i)$ in practice" swaps the $\kappa_p$ and $\kappa_i$
   columns and lists $\xi_0 = 0$ instead of $\xi_0 = e_0$. `nupiTheta_one_init_sub_zero`
   proves the exact first-step difference $\kappa_p \cdot e_0$, and
   `exists_table1_swapped_gains_and_xi0_ne` separates the swapped-gain and $\xi_0 = 0$
   iterates from the unswapped $\xi_0 = e_0$ iterate.
-/

public section

namespace Papers.arxiv_2406_04558

open Set
open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### 1. Alternating GDA Expanded Primal Update (`eq:alternating_gda_updates`) -/

section AlternatingGDAPrimalErratum

/-- Expanded primal update printed in the second line of `eq:alternating_gda_updates`, which
evaluates the transpose Jacobian at the previous multiplier `state.2` ($\theta_t$) rather than
the updated multiplier `(P.altGDAStep lrP lrD state).2` ($\theta_{t+1}$). -/
noncomputable def altGDASourceErrataPrimal {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP : ℝ)
    (state : EuclideanSpace ℝ ιX × (ιIneq ⊕ ιEq → ℝ)) : EuclideanSpace ℝ ιX :=
  state.1 - lrP • (∇ P.obj state.1 +
    WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ state.2))

/-- Definitional unfolding of `altGDASourceErrataPrimal`. -/
theorem altGDASourceErrataPrimal_def {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP : ℝ) :
    altGDASourceErrataPrimal P lrP = fun state ↦
      state.1 - lrP • (∇ P.obj state.1 +
        WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ state.2)) := by rfl

@[simp, grind =] theorem altGDASourceErrataPrimal_apply {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP : ℝ)
    (state : EuclideanSpace ℝ ιX × (ιIneq ⊕ ιEq → ℝ)) :
    altGDASourceErrataPrimal P lrP state =
      state.1 - lrP • (∇ P.obj state.1 +
        WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ state.2)) := by rfl

/-- Exact discrepancy between the true alternating GDA primal update
`(P.altGDAStep lrP lrD state).1` and the expanded source expression
`altGDASourceErrataPrimal P lrP state`:
$x_{t+1}^{\mathrm{alt}} - x_{t+1}^{\mathrm{printed}} =
  -\eta_p J c(x_t) (\theta_{t+1} - \theta_t)$. -/
theorem altGDAStep_primal_sub_sourceErrataPrimal {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP lrD : ℝ)
    (state : EuclideanSpace ℝ ιX × (ιIneq ⊕ ιEq → ℝ))
    (hf : DifferentiableAt ℝ P.obj state.1)
    (hc : ∀ k, DifferentiableAt ℝ (fun y ↦ P.stackedCon y k) state.1) :
    (P.altGDAStep lrP lrD state).1 - altGDASourceErrataPrimal P lrP state =
      -lrP • WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ
        ((P.altGDAStep lrP lrD state).2 - state.2)) := by
  rw [P.altGDAStep_primal_eq_add_jacobian_mulVec lrP lrD state hf hc,
    altGDASourceErrataPrimal_apply, Matrix.mulVec_sub, WithLp.toLp_sub,
    smul_add, smul_add, neg_smul, smul_sub]
  abel

/-- Necessary and sufficient condition for the expanded source formula `altGDASourceErrataPrimal`
to agree with the alternating GDA primal update `(P.altGDAStep lrP lrD state).1`. -/
theorem altGDAStep_primal_eq_sourceErrataPrimal_iff {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP lrD : ℝ)
    (state : EuclideanSpace ℝ ιX × (ιIneq ⊕ ιEq → ℝ))
    (hf : DifferentiableAt ℝ P.obj state.1)
    (hc : ∀ k, DifferentiableAt ℝ (fun y ↦ P.stackedCon y k) state.1) :
    (P.altGDAStep lrP lrD state).1 = altGDASourceErrataPrimal P lrP state ↔
      lrP • WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ
        ((P.altGDAStep lrP lrD state).2 - state.2)) = 0 := by
  rw [← sub_eq_zero, altGDAStep_primal_sub_sourceErrataPrimal P lrP lrD state hf hc,
    neg_smul, neg_eq_zero]

private abbrev ErrataR2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def errataQuadCMP : ConstrainedOptProblem ErrataR2 (Fin 1) (Fin 1) where
  obj x := ‖x‖ ^ 2
  ineqCon x _ := 2 - x 0
  eqCon x _ := x 0 + x 1 - 3

private lemma errataQuad_obj_eq (x : ErrataR2) : errataQuadCMP.obj x = x 0 ^ 2 + x 1 ^ 2 := by
  change ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma errataQuad_gradient_obj (x : ErrataR2) : ∇ errataQuadCMP.obj x = (2 : ℝ) • x := by
  have hfun : errataQuadCMP.obj = fun y : ErrataR2 ↦ ‖y - 0‖ ^ 2 := by
    ext y; simp [errataQuadCMP]
  rw [hfun, TauCeti.gradient_norm_sq_sub (0 : ErrataR2) x, sub_zero]

private lemma errataQuad_gradient_ineq (x : ErrataR2) :
    ∇ (fun y : ErrataR2 ↦ errataQuadCMP.ineqCon y 0) x = -WithLp.toLp 2 ![1, 0] := by
  have hfd0 := ((hasFDerivAt_const (2 : ℝ) x).sub
    (InnerProductSpace.toDual ℝ ErrataR2 (WithLp.toLp 2 ![1, 0])).hasFDerivAt)
  have hfd : HasFDerivAt (fun y : ErrataR2 ↦ errataQuadCMP.ineqCon y 0)
      (InnerProductSpace.toDual ℝ ErrataR2 (-WithLp.toLp 2 ![1, 0])) x := by
    refine (hfd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [errataQuadCMP, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · ext v; simp [map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma errataQuad_gradient_eq (x : ErrataR2) :
    ∇ (fun y : ErrataR2 ↦ errataQuadCMP.eqCon y 0) x = WithLp.toLp 2 ![1, 1] := by
  have hdual : (fun y : ErrataR2 ↦ y 0 + y 1 - 3) =
      fun y ↦ (InnerProductSpace.toDual ℝ ErrataR2 (WithLp.toLp 2 ![1, 1])) y - 3 := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hgrad : HasGradientAt (fun y : ErrataR2 ↦ y 0 + y 1 - 3) (WithLp.toLp 2 ![1, 1]) x := by
    rw [hdual, hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ ErrataR2 (WithLp.toLp 2 ![1, 1])).hasFDerivAt.sub_const 3
  exact hgrad.gradient

private lemma errataQuad_differentiableAt (x : ErrataR2) :
    DifferentiableAt ℝ errataQuadCMP.obj x ∧
      ∀ k, DifferentiableAt ℝ (fun y ↦ errataQuadCMP.stackedCon y k) x := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have hfun : errataQuadCMP.obj = fun y : ErrataR2 ↦ y 0 ^ 2 + y 1 ^ 2 :=
      funext errataQuad_obj_eq
    rw [hfun]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.pow 2)
  · simp only [ConstrainedOptProblem.stackedCon_apply]
    rcases k with j | i
    · fin_cases j
      simp only [Sum.elim_inl]
      exact (differentiableAt_const _).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    · fin_cases i
      simp only [Sum.elim_inr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).sub
        (differentiableAt_const _)

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` separating the expanded primal formula
`altGDASourceErrataPrimal` from `(P.altGDAStep (1 / 2) 1 (x0, theta0)).1`: on the quadratic
program $\min \|x\|_2^2$ s.t. $2 - x_0 \le 0$, $x_0 + x_1 - 3 = 0$ from $x_0 = (3, 1)$,
$\theta_0 = (0, 1)$, the printed formula produces $(-1/2, -1/2)$ whereas true alternating GDA
produces $(-1, -1)$. -/
theorem exists_altGDASourceErrataPrimal_ne_fin2 :
    ∃ (P : ConstrainedOptProblem (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (x0 : EuclideanSpace ℝ (Fin 2)) (theta0 : Fin 1 ⊕ Fin 1 → ℝ),
      altGDASourceErrataPrimal P (1 / 2) (x0, theta0) =
        WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)] ∧
      (P.altGDAStep (1 / 2) 1 (x0, theta0)).1 = WithLp.toLp 2 ![-1, -1] ∧
      altGDASourceErrataPrimal P (1 / 2) (x0, theta0) ≠
        (P.altGDAStep (1 / 2) 1 (x0, theta0)).1 := by
  let x0 : ErrataR2 := WithLp.toLp 2 ![3, 1]
  let theta0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  obtain ⟨hf, hc⟩ := errataQuad_differentiableAt x0
  have hjac : ∀ (θ : Fin 1 ⊕ Fin 1 → ℝ) (r : Fin 2),
      (transposeJacobian errataQuadCMP.stackedCon x0 *ᵥ θ) r =
        (-WithLp.toLp 2 ![1, 0]).ofLp r * θ (Sum.inl 0) +
          (WithLp.toLp 2 ![1, 1]).ofLp r * θ (Sum.inr 0) := by
    intro θ r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, transposeJacobian_apply,
      ConstrainedOptProblem.stackedCon_apply, Sum.elim_inl, Sum.elim_inr,
      errataQuad_gradient_ineq, errataQuad_gradient_eq]
  have herr : altGDASourceErrataPrimal errataQuadCMP (1 / 2) (x0, theta0) =
      WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)] := by
    rw [altGDASourceErrataPrimal_apply, errataQuad_gradient_obj]
    ext r
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjac]
    fin_cases r <;> simp [x0, theta0] <;> norm_num
  have htrue : (errataQuadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).1 =
      WithLp.toLp 2 ![-1, -1] := by
    have htheta_inl : (errataQuadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inl 0) = 0 := by
      simp [ConstrainedOptProblem.altGDAStep_apply, x0, theta0, errataQuadCMP]
      norm_num
    have htheta_inr : (errataQuadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inr 0) = 2 := by
      simp [ConstrainedOptProblem.altGDAStep_apply, x0, theta0, errataQuadCMP]
      norm_num
    rw [errataQuadCMP.altGDAStep_primal_eq_add_jacobian_mulVec (1 / 2) 1 (x0, theta0) hf hc,
      errataQuad_gradient_obj]
    ext r
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjac,
      htheta_inl, htheta_inr]
    fin_cases r <;> simp [x0] <;> norm_num
  have hne : altGDASourceErrataPrimal errataQuadCMP (1 / 2) (x0, theta0) ≠
      (errataQuadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).1 := by
    rw [herr, htrue]
    intro heq
    have h0 := congr_arg (fun v : ErrataR2 ↦ v 0) heq
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨errataQuadCMP, x0, theta0, herr, htrue, hne⟩

end AlternatingGDAPrimalErratum

/-! ### 2. Mode C Interval Threshold (`sec:one_over_x`, `appx:nupi_momentum_connections`) -/

section ModeCThresholdErratum

/-- Threshold parameter $\psi = \frac{\kappa_p (1 - \nu)}{\kappa_i + \kappa_p (1 - \nu)}$
separating Mode B and Mode C in Section 4.3 (`sec:one_over_x`). -/
noncomputable def nupiModeThreshold (ν κp κi : ℝ) : ℝ :=
  κp * (1 - ν) / (κi + κp * (1 - ν))

/-- Definitional unfolding of `nupiModeThreshold`. -/
theorem nupiModeThreshold_def (ν κp κi : ℝ) :
    nupiModeThreshold ν κp κi = κp * (1 - ν) / (κi + κp * (1 - ν)) := by rfl

@[simp, grind =] theorem nupiModeThreshold_apply (ν κp κi : ℝ) :
    nupiModeThreshold ν κp κi = κp * (1 - ν) / (κi + κp * (1 - ν)) := by rfl

/-- Relative update ratio $\frac{\Delta \nu\mathrm{PI}}{\Delta \mathrm{GA}} =
\frac{\kappa_i e + \kappa_p (1 - \nu)(e - \xi)}{\kappa_i e}$ comparing the `νPI` update for
$t \ge 1$ against gradient ascent with step size $\alpha = \kappa_i$. -/
noncomputable def nupiRelativeUpdateRatio (ν κp κi ξ e : ℝ) : ℝ :=
  (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e)

/-- Definitional unfolding of `nupiRelativeUpdateRatio`. -/
theorem nupiRelativeUpdateRatio_def (ν κp κi ξ e : ℝ) :
    nupiRelativeUpdateRatio ν κp κi ξ e =
      (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) := by rfl

@[simp, grind =] theorem nupiRelativeUpdateRatio_apply (ν κp κi ξ e : ℝ) :
    nupiRelativeUpdateRatio ν κp κi ξ e =
      (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) := by rfl

/-- Sharp repair of the Mode C sign criterion: when $\kappa_i > 0$ and $\kappa_p (1 - \nu) > 0$,
the relative update ratio `nupiRelativeUpdateRatio ν κp κi ξ e` is non-positive for every
$e \in (0, \psi \xi]$ with $\psi = \mathrm{nupiModeThreshold}\ \nu\ \kappa_p\ \kappa_i$. -/
theorem nupiRelativeUpdateRatio_nonpos_of_mem_Ioc {ν κp κi ξ e : ℝ}
    (hκi : 0 < κi) (hκp : 0 < κp * (1 - ν))
    (he : e ∈ Set.Ioc 0 (nupiModeThreshold ν κp κi * ξ)) :
    nupiRelativeUpdateRatio ν κp κi ξ e ≤ 0 := by
  have hden : 0 < κi * e := mul_pos hκi he.1
  have hsum_pos : 0 < κi + κp * (1 - ν) := add_pos hκi hκp
  have he_le : e ≤ (κp * (1 - ν) / (κi + κp * (1 - ν))) * ξ := he.2
  have hmul : e * (κi + κp * (1 - ν)) ≤ κp * (1 - ν) * ξ := by
    have h1 := mul_le_mul_of_nonneg_right he_le hsum_pos.le
    have h2 : (κp * (1 - ν) / (κi + κp * (1 - ν))) * ξ * (κi + κp * (1 - ν)) =
        κp * (1 - ν) * ξ := by
      field_simp [hsum_pos.ne']
    linarith
  have hnum : κi * e + κp * (1 - ν) * (e - ξ) ≤ 0 := by linarith
  rw [nupiRelativeUpdateRatio_apply]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Concrete counterexample to the printed Mode C interval $[0, \kappa \xi_{t-1}]$ in
`sec:one_over_x` (`body.tex:368`) and `appx:nupi_momentum_connections` (`appendix.tex:218`):
for $(\nu, \kappa_p, \kappa_i) = (0, 2, 1)$, $\xi = 1$, and $e = 1$, we have
$e \in [0, \kappa_p \xi] = [0, 2]$ (and $e \in [0, \kappa_i \xi] = [0, 1]$), yet the relative
update ratio equals $1 > 0$, whereas on $(0, \psi \xi] = (0, 2/3]$ the ratio is $\le 0$. -/
theorem exists_modeC_kappa_interval_counterexample :
    ∃ (ν κp κi ξ e : ℝ),
      0 < κi ∧ 0 < κp ∧ ν = 0 ∧ 0 < ξ ∧
      e ∈ Set.Icc 0 (κp * ξ) ∧
      e ∈ Set.Icc 0 (κi * ξ) ∧
      (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) = 1 ∧
      ¬ ((κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) ≤ 0) ∧
      ∀ e' ∈ Set.Ioc 0 ((κp * (1 - ν) / (κi + κp * (1 - ν))) * ξ),
        (κi * e' + κp * (1 - ν) * (e' - ξ)) / (κi * e') ≤ 0 := by
  refine ⟨0, 2, 1, 1, 1, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · intro e' he'
    exact nupiRelativeUpdateRatio_nonpos_of_mem_Ioc (by norm_num) (by norm_num) he'

end ModeCThresholdErratum

/-! ### 3. Table 1 Practical $\nu\mathrm{PI}$ Entry (`tab:momentum_as_nupi_summary`) -/

section Table1PracticalEntryErratum

/-- Exact first-step difference between initializing `νPI` at $\xi_0 = e_0$ (`sec:nupi_practical`)
versus $\xi_0 = 0$ (`tab:momentum_as_nupi_summary`):
$\theta_1(\xi_0 = e_0) - \theta_1(\xi_0 = 0) = \kappa_p \cdot e_0$. -/
theorem nupiTheta_one_init_sub_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν κp κi : ℝ) (θ₀ : E) (e : ℕ → E) :
    nupiTheta ν κp κi θ₀ (e 0) e 1 - nupiTheta ν κp κi θ₀ 0 e 1 = κp • e 0 := by
  rw [nupiTheta_one, nupiTheta_one, smul_zero, add_zero]
  abel

/-- Concrete separation for the row "$\nu\mathrm{PI}(\nu, \kappa_p, \kappa_i)$ in practice" in
Table 1 (`tab:momentum_as_nupi_summary`): for $(\nu, \kappa_p, \kappa_i) = (0, 2, 1)$,
$\theta_0 = 0$, and $e = (1, 2, 2, \dots)$, swapping $(\kappa_p, \kappa_i)$ changes $\theta_1$
($2 \ne 1$), and setting $\xi_0 = 0$ instead of $\xi_0 = e_0$ changes $\theta_1$ ($1 \ne 3$)
by $\kappa_p e_0 = 2$. -/
theorem exists_table1_swapped_gains_and_xi0_ne :
    ∃ (ν κp κi θ₀ : ℝ) (e : ℕ → ℝ),
      ν = 0 ∧ κp = 2 ∧ κi = 1 ∧ θ₀ = 0 ∧
      e 0 = 1 ∧ e 1 = 2 ∧
      nupiTheta ν κi κp θ₀ 0 e 1 = 2 ∧
      nupiTheta ν κp κi θ₀ 0 e 1 = 1 ∧
      nupiTheta ν κp κi θ₀ (e 0) e 1 = 3 ∧
      nupiTheta ν κi κp θ₀ 0 e 1 ≠ nupiTheta ν κp κi θ₀ 0 e 1 ∧
      nupiTheta ν κp κi θ₀ (e 0) e 1 ≠ nupiTheta ν κp κi θ₀ 0 e 1 := by
  let e : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = 2 := rfl
  have hswap : nupiTheta 0 1 2 (0 : ℝ) 0 e 1 = 2 := by
    rw [nupiTheta_one, he0]
    norm_num
  have hzero : nupiTheta 0 2 1 (0 : ℝ) 0 e 1 = 1 := by
    rw [nupiTheta_one, he0]
    norm_num
  have heinit : nupiTheta 0 2 1 (0 : ℝ) (e 0) e 1 = 3 := by
    rw [nupiTheta_one, he0]
    norm_num
  refine ⟨0, 2, 1, 0, e, rfl, rfl, rfl, rfl, he0, he1, hswap, hzero, heinit, ?_, ?_⟩
  · rw [hswap, hzero]; norm_num
  · rw [heinit, hzero]; norm_num

end Table1PracticalEntryErratum

end Papers.arxiv_2406_04558
