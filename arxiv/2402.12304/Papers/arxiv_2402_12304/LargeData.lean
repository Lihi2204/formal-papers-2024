module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Pollock, Leo G. Rebholz, Xuemin Tu,
   Mengying Xiao, "Analysis of the Picard-Newton Iteration for the Navier-Stokes Equations:
   Global Stability and Quadratic Convergence", arXiv:2402.12304 (v1),
   https://arxiv.org/abs/2402.12304, DOI: https://doi.org/10.1007/s10915-025-02946-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12304.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility

/-!
# Large-Data Nonsingular Solutions and Local Quadratic Convergence of Picard--Newton Iteration

Variational analysis of Section 3.2 (general/large problem data $\alpha > 0$) of
Pollock--Rebholz--Tu--Xiao (`arXiv:2402.12304v1`,
`PicardNewton_2_19_24.tex`): Gårding inequality for the Newton
linearization at arbitrary $\nu > 0$, local isolatedness of nonsingular steady Navier--Stokes
solutions (`\eqref{nsenonsingular}`), Fredholm unique solvability of the Newton step near a
nonsingular solution, local quadratic convergence of Picard--Newton for arbitrary problem data
(Theorem 3.4, `\eqref{eqn:q0}`--`\eqref{eqn:q2}`), and asymptotic quadratic convergence from an
eventual iterate $u_J$ with global half-step boundedness (Remark 3.5).

## Main declarations

- **Gårding inequality, nonsingular solutions & isolatedness (Section 3.2, lines 540--548)**:
  `garding_newtonLinearizedForm`, `isNonsingularSteadyNSSolution_of_alpha_lt_one`,
  `isNonsingularSteadyNSSolution_temamConst_of_alpha_lt_one`,
  `eq_of_isWeakSteadyNSSolution_of_nonsingular_ball`,
  `eq_of_isWeakSteadyNSSolution_of_nonsingular_ball_temamConst`,
  `exists_isolated_ball_of_isNonsingularSteadyNSSolution`,
  `existsUnique_isNewtonSteadyNSStep_of_nonsingular`, `nonsingularNewtonMap`.
- **Local quadratic convergence for arbitrary problem data (Theorem 3.4 & Remark 3.5)**:
  `nonsingularLambda`, `nonsingularLambda_lt_of_formNorm_lt`,
  `nonsingularLambda_mul_formNorm_le`, `nonsingularLambda_mul_formNorm_le_temamConst`,
  `existsUnique_isPicardNewtonStep_of_nonsingularLambda_pos`,
  `picardNewtonTrajectory_quadratic_of_nonsingular`,
  `existsUnique_picardNewtonTrajectory_quadratic_of_nonsingular`,
  `existsUnique_picardNewtonTrajectory_solenoidal_of_nonsingular`,
  `picardNewton_tail_quadratic_convergence_of_nonsingular`,
  `picardNewton_tail_quadratic_convergence_temamConst_of_nonsingular`.

## Source correspondence

Section 3.2 of `PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`):
`\eqref{nsenonsingular}` (lines 540--548), Theorem 3.4 (lines 565--650,
`\eqref{eqn:q0}`--`\eqref{eqn:q2}`), and Remark 3.5 (lines 652--669).

## Formalization Notes

In the proof of Theorem 3.4 (lines 589 and 600), subtracting `\eqref{wn}` from `\eqref{weakNS}`
gives $-b^*(\hat e_{k+1}, \hat e_{k+1}, v)$ (`newton_step_linearized_error_eq`) rather than $+b^*$;
taking absolute values gives the same upper bound on line 610 and leaves Theorem 3.4 unchanged.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open Bornology Filter MeasureTheory Metric Set SteadyNavierStokes TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instLargeDataSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instLargeDataSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instLargeDataSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instLargeDataSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instLargeDataSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

section PrivateHelpers

private theorem real_young_garding {ν K Jw Gw : ℝ} (hν : 0 < ν) (hJw : 0 ≤ Jw) (hGw : 0 ≤ Gw) :
    K * Real.sqrt Jw * Real.sqrt Gw * Gw ≤ (ν / 2) * Gw ^ 2 + (K ^ 4 / ν ^ 3) * Jw ^ 2 := by
  have h1 := two_mul_le_add_sq (ν * Gw) (2 * K * (Real.sqrt Jw * Real.sqrt Gw))
  have h2 := two_mul_le_add_sq (ν * Gw) (2 * (K ^ 2 / ν) * Jw)
  have hsq : (Real.sqrt Jw * Real.sqrt Gw) ^ 2 = Jw * Gw := by
    rw [mul_pow, Real.sq_sqrt hJw, Real.sq_sqrt hGw]
  have h1' : 4 * ν * (K * Real.sqrt Jw * Real.sqrt Gw * Gw) ≤
      4 * ν * ((ν / 4) * Gw ^ 2 + (K ^ 2 / ν) * Jw * Gw) := by
    calc 4 * ν * (K * Real.sqrt Jw * Real.sqrt Gw * Gw)
        = 2 * (ν * Gw) * (2 * K * (Real.sqrt Jw * Real.sqrt Gw)) := by ring
      _ ≤ ν ^ 2 * Gw ^ 2 + 4 * K ^ 2 * (Jw * Gw) := by
          refine h1.trans_eq ?_; rw [mul_pow, mul_pow, hsq]; ring
      _ = 4 * ν * ((ν / 4) * Gw ^ 2 + (K ^ 2 / ν) * Jw * Gw) := by field_simp [hν.ne']
  have h2' : 4 * ν * ((K ^ 2 / ν) * Jw * Gw) ≤
      4 * ν * ((ν / 4) * Gw ^ 2 + (K ^ 4 / ν ^ 3) * Jw ^ 2) := by
    calc 4 * ν * ((K ^ 2 / ν) * Jw * Gw) = 2 * (ν * Gw) * (2 * (K ^ 2 / ν) * Jw) := by
          field_simp [hν.ne']; ring
      _ ≤ (ν * Gw) ^ 2 + (2 * (K ^ 2 / ν) * Jw) ^ 2 := h2
      _ = 4 * ν * ((ν / 4) * Gw ^ 2 + (K ^ 4 / ν ^ 3) * Jw ^ 2) := by field_simp [hν.ne']; ring
  linarith [le_of_mul_le_mul_left h1' (by positivity : 0 < 4 * ν),
    le_of_mul_le_mul_left h2' (by positivity : 0 < 4 * ν)]

private theorem nat_one_add_two_mul_pred (k : ℕ) : 1 + 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
private theorem nat_le_two_pow_pred : ∀ k : ℕ, k ≤ 2 ^ k - 1
  | 0 => le_rfl
  | k + 1 => by
      have hk : k < 2 ^ k := Nat.lt_two_pow_self; have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']; omega
private theorem quad_seq_pow_bound {e : ℕ → ℝ} {C : ℝ} (he_nn : ∀ k, 0 ≤ e k) (hC : 0 ≤ C)
    (hrec : ∀ k, e (k + 1) ≤ C * e k ^ 2) : ∀ k : ℕ, e k ≤ (C * e 0) ^ (2 ^ k - 1) * e 0
  | 0 => by simp
  | k + 1 => by
      have hsq := pow_le_pow_left₀ (he_nn k) (quad_seq_pow_bound he_nn hC hrec k) 2
      calc e (k + 1) ≤ C * ((C * e 0) ^ (2 ^ k - 1) * e 0) ^ 2 :=
            (hrec k).trans (mul_le_mul_of_nonneg_left hsq hC)
        _ = (C * e 0) ^ 1 * ((C * e 0) ^ (2 ^ k - 1)) ^ 2 * e 0 := by ring
        _ = (C * e 0) ^ (2 ^ (k + 1) - 1) * e 0 := by
            rw [← pow_mul', ← pow_add, nat_one_add_two_mul_pred]
private theorem quad_seq_tendsto_zero {e : ℕ → ℝ} {C : ℝ} (he_nn : ∀ k, 0 ≤ e k) (hC : 0 ≤ C)
    (hrec : ∀ k, e (k + 1) ≤ C * e k ^ 2) (hρ : C * e 0 < 1) : Tendsto e atTop (𝓝 0) := by
  have hρ_nn : 0 ≤ C * e 0 := mul_nonneg hC (he_nn 0)
  have hgeom : Tendsto (fun k : ℕ ↦ (C * e 0) ^ k * e 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ).mul_const (e 0)
  refine squeeze_zero he_nn (fun k ↦ (quad_seq_pow_bound he_nn hC hrec k).trans ?_) hgeom
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ_nn hρ.le (nat_le_two_pow_pred k))
    (he_nn 0)
private theorem weak_steady_diff_linearized_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {uStar u' : E} (h1 : IsWeakSteadyNSSolution A bStar ν f uStar)
    (h2 : IsWeakSteadyNSSolution A bStar ν f u') (v : E) :
    ν * A (uStar - u') v + bStar uStar (uStar - u') v + bStar (uStar - u') uStar v =
      bStar (uStar - u') (uStar - u') v := by
  have hs1 := h1 v; have hs2 := h2 v; simp only [map_sub, LinearMap.sub_apply]; linarith
private theorem abs_add_sub_le_three {a b c : ℝ} : |a + b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a + b) c, abs_add_le a b]
private theorem nonsingular_q2_chain {M a lam lam0 eNext e e0 : ℝ} (hM : 0 ≤ M)
    (hlam0 : 0 < lam0) (hlam_ge : lam0 ≤ lam) (he : e ≤ e0) (he_nn : 0 ≤ e)
    (hq : lam * eNext ≤ M * a ^ 2 * e ^ 2) :
    eNext ≤ (M * a ^ 2 / lam) * e ^ 2 ∧
      (M * a ^ 2 / lam) * e ^ 2 ≤ (M * a ^ 2 / lam0) * e ^ 2 ∧
      (M * a ^ 2 / lam0) * e ^ 2 ≤ (M * a ^ 2 / lam0) * e0 * e := by
  have hMa : 0 ≤ M * a ^ 2 := mul_nonneg hM (sq_nonneg a)
  refine ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ (hlam0.trans_le hlam_ge), mul_comm]; exact hq,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hMa hlam0 hlam_ge) (sq_nonneg e), ?_⟩
  rw [sq e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (div_nonneg hMa hlam0.le)) he_nn
private theorem tendsto_subspace_of_tendsto_formNorm_sub {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Vh : Submodule ℝ (SobolevH10Vec Ω)} {uSeq : ℕ → Vh} {u : Vh}
    (htend : Tendsto (fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0)) :
    Tendsto uSeq atTop (𝓝 u) := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  have hup : Tendsto (fun k ↦ c⁻¹ * formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend.const_mul c⁻¹
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hup)
  rw [dist_eq_norm, norm_sub_rev, le_inv_mul_iff₀ hc, formNorm_galerkinGradForm_eq,
    ← Submodule.norm_coe]
  exact hcbd (u - uSeq k).1
end PrivateHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Gårding Inequality, Nonsingular Solutions, Isolatedness, and Local Newton Operator -/

section NonsingularTheory
variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- **Gårding inequality for `newtonLinearizedForm`** on $V_h$ for arbitrary $\nu > 0$ and
$\hat u \in V_h$. -/
theorem garding_newtonLinearizedForm {ν : ℝ} (hν : 0 < ν) (uHat : Vh) :
    ∃ C₀ > 0, ∃ β : ℝ, ∀ w : Vh, C₀ * ‖w‖ ^ 2 ≤ newtonLinearizedForm hb hd1 hd3 Vh ν uHat w w +
      β * ‖(sobolevH10VecValueL.comp Vh.subtypeL) w‖ ^ 2 := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  let K := temamConst hb hd1 hd3 * (Real.sqrt (poincareConst hb))⁻¹ *
    formNorm (galerkinGradForm Vh) uHat
  refine ⟨(ν / 2) * c ^ 2, mul_pos (half_pos hν) (sq_pos_of_pos hc), K ^ 4 / ν ^ 3, fun w ↦ ?_⟩
  let Gw := formNorm (galerkinGradForm Vh) w
  let Jw := ‖(sobolevH10VecValueL.comp Vh.subtypeL) w‖
  have hbd : |galerkinTemamForm hb hd1 hd3 Vh w uHat w| ≤ K * Real.sqrt Jw * Real.sqrt Gw * Gw := by
    rw [galerkinTemamForm_apply]
    have hcpl := abs_temamTrilinearForm_coupled_temamConst hb hd1 hd3 w.1 uHat.1 w.1
    rw [← formNorm_galerkinGradForm_eq Vh uHat, ← formNorm_galerkinGradForm_eq Vh w,
      show formNorm (velocityL2Form Ω) w.1 = Jw by rw [formNorm_velocityL2Form_eq]; rfl] at hcpl
    exact hcpl.trans_eq (by dsimp only [K, Gw]; ring)
  have hyoung := real_young_garding (K := K) (Jw := Jw) (Gw := Gw) hν (norm_nonneg _)
    (formNorm_nonneg _ w)
  have htri : (ν / 2) * Gw ^ 2 ≤ newtonLinearizedForm hb hd1 hd3 Vh ν uHat w w +
      (K ^ 4 / ν ^ 3) * Jw ^ 2 := by
    rw [newtonLinearizedForm_apply, galerkinTemamForm_self_eq_zero, add_zero,
      ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)]
    have hneg := (neg_le_abs _).trans hbd
    change (ν / 2) * Gw ^ 2 ≤
      ν * Gw ^ 2 + galerkinTemamForm hb hd1 hd3 Vh w uHat w + (K ^ 4 / ν ^ 3) * Jw ^ 2
    linarith
  have hw_le : c * ‖w‖ ≤ Gw := by
    dsimp only [Gw]; rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd w.1
  have hsq : c ^ 2 * ‖w‖ ^ 2 ≤ Gw ^ 2 :=
    (mul_pow c ‖w‖ 2).symm.trans_le (pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg w)) hw_le 2)
  exact ((mul_le_mul_of_nonneg_left hsq (half_pos hν).le).trans_eq' (by ring)).trans htri

/-- Every weak steady Navier--Stokes solution in the small-data regime $\alpha < 1$ satisfies
`IsNonsingularSteadyNSSolution` with explicit constant $\delta = \nu (1 - \alpha) > 0$. -/
theorem isNonsingularSteadyNSSolution_of_alpha_lt_one {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) {uStar : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uStar) :
    IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar (ν * (1 - steadyNSAlpha M ν f)) := by
  rw [isNonsingularSteadyNSSolution_iff]
  refine ⟨mul_pos hν (sub_pos.mpr hα), fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; rw [formNorm_zero, mul_zero]; exact dualFormNorm_nonneg _ _
  · have hgw := (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr hw
    have hu_bd := formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν hsol
    let gw := formNorm (galerkinGradForm Vh) w; let α := steadyNSAlpha M ν f
    have htem_bd : -galerkinTemamForm hb hd1 hd3 Vh w uStar w ≤ (ν * α) * gw ^ 2 := by
      have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_bd
        (mul_nonneg hM (formNorm_nonneg _ w))) (formNorm_nonneg _ w)).trans_eq
        (show M * gw * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) * gw =
          (M * ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) * gw ^ 2 by ring)
      exact ((neg_le_abs _).trans (hbBound w uStar w)).trans
        (h2.trans_eq (by dsimp only [α]; rw [nu_mul_steadyNSAlpha M hν.ne' f]))
    have hlow : (ν * (1 - α) * gw) * gw ≤ |newtonLinearizedForm hb hd1 hd3 Vh ν uStar w w| := by
      refine le_trans ?_ (le_abs_self _)
      rw [newtonLinearizedForm_apply, galerkinTemamForm_self_eq_zero, add_zero,
        ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)]
      change (ν * (1 - α) * gw) * gw ≤ ν * gw ^ 2 + galerkinTemamForm hb hd1 hd3 Vh w uStar w
      linarith [show (ν * (1 - α) * gw) * gw = ν * gw ^ 2 - (ν * α) * gw ^ 2 by ring]
    exact le_of_mul_le_mul_right (hlow.trans (abs_strongDual_apply_le_dualFormNorm hb
      (newtonLinearizedForm hb hd1 hd3 Vh ν uStar w) w)) hgw

/-- Every weak steady Navier--Stokes solution in the small-data regime $\alpha < 1$ with canonical
Temam constant $M = \mathrm{temamConst}$ satisfies `IsNonsingularSteadyNSSolution` with
$\delta = \nu (1 - \alpha) > 0$. -/
theorem isNonsingularSteadyNSSolution_temamConst_of_alpha_lt_one {ν : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) {uStar : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uStar) :
    IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar
      (ν * (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f)) :=
  isNonsingularSteadyNSSolution_of_alpha_lt_one hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hα hsol

section IsolatedAndNewton

variable {ν M δ : ℝ}
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)
include hbBound

/-- **Local isolatedness of nonsingular solutions in the gradient norm**: no other weak steady
solution $u' \in V_h$ can satisfy $M \|\nabla(u^* - u')\| < \delta$. -/
theorem eq_of_isWeakSteadyNSSolution_of_nonsingular_ball {f : StrongDual ℝ Vh} {uStar u' : Vh}
    (hsolStar : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uStar) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hsol' : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u') (hball : M * formNorm (galerkinGradForm Vh) (uStar - u') < δ) :
    u' = uStar := by
  obtain ⟨-, hns_bd⟩ := (isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mp hns
  by_contra hne
  let w := uStar - u'
  have hgw := (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr
    (sub_ne_zero.mpr (Ne.symm hne))
  let ℓStar := (newtonLinearizedForm hb hd1 hd3 Vh ν uStar w).toLinearMap
  have hℓ_bd : ∀ v : Vh, |ℓStar v| ≤
      (M * formNorm (galerkinGradForm Vh) w ^ 2) * formNorm (galerkinGradForm Vh) v := fun v ↦ by
    have heq : ℓStar v = galerkinTemamForm hb hd1 hd3 Vh w w v := by
      change newtonLinearizedForm hb hd1 hd3 Vh ν uStar (uStar - u') v = _
      rw [newtonLinearizedForm_apply]; exact weak_steady_diff_linearized_eq hsolStar hsol' v
    rw [heq]; exact (hbBound w w v).trans_eq (by ring)
  have hM_nn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hℓ_bd w)) hgw
  have hdual := (hns_bd w).trans (dualFormNorm_le_of_forall_le hM_nn hℓ_bd)
  exact not_lt.mpr (le_of_mul_le_mul_right (hdual.trans_eq (by ring)) hgw) hball

private theorem newtonLinearizedForm_ker_eq_zero (uHat : Vh) {uStar : Vh}
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ)
    (w : Vh) (hw : ∀ v : Vh, newtonLinearizedForm hb hd1 hd3 Vh ν uHat w v = 0) : w = 0 := by
  obtain ⟨-, hns_bd⟩ := (isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mp hns
  by_contra hw_ne
  have hgw := (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr hw_ne
  let ℓStar := (newtonLinearizedForm hb hd1 hd3 Vh ν uStar w).toLinearMap
  have hℓ_bound : ∀ v : Vh, |ℓStar v| ≤ (2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) *
      formNorm (galerkinGradForm Vh) w) * formNorm (galerkinGradForm Vh) v := fun v ↦ by
    have heq : ℓStar v = newtonLinearizedForm hb hd1 hd3 Vh ν uStar w v -
        newtonLinearizedForm hb hd1 hd3 Vh ν uHat w v := by
      change newtonLinearizedForm hb hd1 hd3 Vh ν uStar w v = _; rw [hw v, sub_zero]
    rw [heq, newtonLinearizedForm_sub_apply]
    exact (abs_add_le _ _).trans ((add_le_add (hbBound (uStar - uHat) w v)
      (hbBound w (uStar - uHat) v)).trans_eq (by ring))
  have hM_nn := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hℓ_bound w)) hgw) hgw
  exact not_lt.mpr (le_of_mul_le_mul_right ((hns_bd w).trans (dualFormNorm_le_of_forall_le
    (mul_nonneg hM_nn hgw.le) hℓ_bound)) hgw) hball

end IsolatedAndNewton

/-- **Local isolatedness of nonsingular solutions in the gradient norm** with canonical Temam
constant $M = \mathrm{temamConst}$. -/
theorem eq_of_isWeakSteadyNSSolution_of_nonsingular_ball_temamConst {ν δ : ℝ}
    {f : StrongDual ℝ Vh} {uStar u' : Vh}
    (hsolStar : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uStar) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hsol' : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u')
    (hball : temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) (uStar - u') < δ) :
    u' = uStar :=
  eq_of_isWeakSteadyNSSolution_of_nonsingular_ball hb hd1 hd3 Vh
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsolStar hns hsol' hball

/-- **Metric-ball isolatedness of nonsingular solutions**: there exists $r > 0$ such that
`Metric.ball uStar r` contains no other weak steady Navier--Stokes solution. -/
theorem exists_isolated_ball_of_isNonsingularSteadyNSSolution {ν δ : ℝ} {f : StrongDual ℝ Vh}
    {uStar : Vh}
    (hsolStar : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uStar) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ) :
    ∃ r > 0, ∀ u' ∈ Metric.ball uStar r,
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap u' → u' = uStar := by
  obtain ⟨hδ, -⟩ := (isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mp hns
  let M := temamConst hb hd1 hd3
  have hM : 0 < M := temamConst_pos hb hd1 hd3
  let K := M + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨δ / K, div_pos hδ hK, fun u' hu' hsol' ↦
    eq_of_isWeakSteadyNSSolution_of_nonsingular_ball_temamConst hb hd1 hd3 Vh hsolStar hns
      hsol' ?_⟩
  have hdist : ‖uStar - u'‖ < δ / K := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hu'
  have hgrad_le : formNorm (galerkinGradForm Vh) (uStar - u') ≤ ‖uStar - u'‖ := by
    rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]
    exact formNorm_velocityGradForm_le_norm (uStar - u').1
  calc M * formNorm (galerkinGradForm Vh) (uStar - u')
      ≤ M * (δ / K) := mul_le_mul_of_nonneg_left (hgrad_le.trans hdist.le) hM.le
    _ < K * (δ / K) := by have hq := div_pos hδ hK; dsimp only [K]; nlinarith
    _ = δ := mul_div_cancel₀ δ hK.ne'

section NewtonNonsingular

variable {ν M δ : ℝ} (hν : 0 < ν)
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)
include hν hbBound

/-- **Unique solvability of the Newton step near a nonsingular solution** on complete $V_h$ via the
Gårding--Fredholm alternative whenever $2 M \|\nabla(u^* - \hat u)\| < \delta$. -/
theorem existsUnique_isNewtonSteadyNSStep_of_nonsingular [CompleteSpace Vh] (f : StrongDual ℝ Vh)
    {uStar uHat : Vh} (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ) : ∃! uNext : Vh,
      IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap uHat uNext := by
  obtain ⟨C₀, hC₀, β, hGarding⟩ := garding_newtonLinearizedForm hb hd1 hd3 Vh hν uHat
  have hhex := ((isCompactOperator_sobolevH10VecValueL hb).comp_clm
    Vh.subtypeL).existsUnique_forall_apply_eq_of_garding hC₀ hGarding
    (newtonLinearizedForm_ker_eq_zero hb hd1 hd3 Vh hbBound uHat hns hball)
    (f + subspaceTemamTrilinL hb hd1 hd3 Vh uHat uHat)
  exact (existsUnique_congr fun uNext ↦
    (isNewtonSteadyNSStep_iff_newtonLinearizedForm hb hd1 hd3 Vh ν f uHat uNext).symm).mp hhex

/-- Local Newton solution operator $g_N(\hat u)$ inside $2 M \|\nabla(u^* - \hat u)\| < \delta$. -/
def nonsingularNewtonMap [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uStar uHat : Vh}
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ) : Vh :=
  (existsUnique_isNewtonSteadyNSStep_of_nonsingular hb hd1 hd3 Vh hν hbBound f hns hball).choose

/-- Definitional formula unfolding `nonsingularNewtonMap`. -/
theorem nonsingularNewtonMap_def [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uStar uHat : Vh}
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ) :
    nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball =
      (existsUnique_isNewtonSteadyNSStep_of_nonsingular hb hd1 hd3 Vh hν hbBound f hns
        hball).choose := by rfl

/-- `nonsingularNewtonMap` satisfies `IsNewtonSteadyNSStep`. -/
theorem nonsingularNewtonMap_spec [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uStar uHat : Vh}
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ) :
    IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap
      uHat (nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball) :=
  (existsUnique_isNewtonSteadyNSStep_of_nonsingular hb hd1 hd3 Vh hν hbBound f hns
    hball).choose_spec.1

/-- Uniqueness characterization of `nonsingularNewtonMap`. -/
theorem eq_nonsingularNewtonMap [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uStar uHat uNext : Vh}
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ)
    (hball : 2 * M * formNorm (galerkinGradForm Vh) (uStar - uHat) < δ)
    (hstep : IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uHat uNext) :
    uNext = nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball :=
  (existsUnique_isNewtonSteadyNSStep_of_nonsingular hb hd1 hd3 Vh hν hbBound f hns
    hball).choose_spec.2 uNext hstep

end NewtonNonsingular
end NonsingularTheory

/-! ### Section 3.2, Theorem 3.4 and Remark 3.5: Local Convergence for Arbitrary Data -/

section LargeDataConvergence

/-- Iteration-dependent nonsingular stability margin
$\lambda(w) := \delta - 2 M \alpha \|\nabla(u - w)\|$. -/
def nonsingularLambda {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν δ : ℝ) (f : StrongDual ℝ Vh)
    (u w : Vh) : ℝ :=
  δ - 2 * M * steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - w)
/-- Definitional formula unfolding `nonsingularLambda`. -/
theorem nonsingularLambda_def {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν δ : ℝ)
    (f : StrongDual ℝ Vh) (u w : Vh) : nonsingularLambda M ν δ f u w =
      δ - 2 * M * steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - w) := by rfl
/-- Evaluating `nonsingularLambda` at $w = u$ yields $\delta$. -/
@[simp, grind =]
theorem nonsingularLambda_self {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν δ : ℝ)
    (f : StrongDual ℝ Vh) (u : Vh) : nonsingularLambda M ν δ f u u = δ := by
  rw [nonsingularLambda_def, sub_self, formNorm_zero, mul_zero, sub_zero]
/-- Non-strict monotonicity of `nonsingularLambda` when $0 \le M$. -/
theorem nonsingularLambda_le_of_formNorm_le {Vh : Submodule ℝ (SobolevH10Vec Ω)} {M ν δ : ℝ}
    (hM : 0 ≤ M) {f : StrongDual ℝ Vh} {u w₁ w₂ : Vh}
    (hle : formNorm (galerkinGradForm Vh) (u - w₁) ≤ formNorm (galerkinGradForm Vh) (u - w₂)) :
    nonsingularLambda M ν δ f u w₂ ≤ nonsingularLambda M ν δ f u w₁ := by
  rw [nonsingularLambda_def, nonsingularLambda_def]
  linarith [mul_le_mul_of_nonneg_left hle
    (mul_nonneg (mul_nonneg zero_le_two hM) (steadyNSAlpha_nonneg hM ν f))]
/-- Strict monotonicity of `nonsingularLambda` when $0 < M$ and $0 < \alpha$. -/
theorem nonsingularLambda_lt_of_formNorm_lt {Vh : Submodule ℝ (SobolevH10Vec Ω)} {M ν δ : ℝ}
    (hM : 0 < M) {f : StrongDual ℝ Vh} (hα : 0 < steadyNSAlpha M ν f) {u w₁ w₂ : Vh}
    (hlt : formNorm (galerkinGradForm Vh) (u - w₁) < formNorm (galerkinGradForm Vh) (u - w₂)) :
    nonsingularLambda M ν δ f u w₂ < nonsingularLambda M ν δ f u w₁ := by
  rw [nonsingularLambda_def, nonsingularLambda_def]
  linarith [mul_lt_mul_of_pos_left hlt (mul_pos (mul_pos zero_lt_two hM) hα)]

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

section LargeDataWithBound

variable {ν M δ : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
    formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)
include hν hM hbBound

/-- Fundamental one-step quadratic error estimate for any nonsingular weak steady
Navier--Stokes solution $u \in V_h$ and any `IsPicardNewtonStep` at arbitrary data size $\alpha$:
$(\delta - 2 M \alpha \|\nabla(u - u_{\mathrm{prev}})\|) \|\nabla(u - u_{\mathrm{next}})\| \le
M \alpha^2 \|\nabla(u - u_{\mathrm{prev}})\|^2$. -/
theorem nonsingularLambda_mul_formNorm_le {f : StrongDual ℝ Vh} {u uPrev uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    nonsingularLambda M ν δ f u uPrev * formNorm (galerkinGradForm Vh) (u - uNext) ≤
      M * steadyNSAlpha M ν f ^ 2 * formNorm (galerkinGradForm Vh) (u - uPrev) ^ 2 := by
  obtain ⟨hp, hn⟩ := isPicardNewtonStep_iff.mp hstep
  obtain ⟨-, hns_bd⟩ := (isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mp hns
  let eNext := u - uNext; let eHat := u - uHat
  let gNext := formNorm (galerkinGradForm Vh) eNext
  let gHat := formNorm (galerkinGradForm Vh) eHat
  let gPrev := formNorm (galerkinGradForm Vh) (u - uPrev)
  let α := steadyNSAlpha M ν f
  have hgNext_nn : 0 ≤ gNext := formNorm_nonneg _ _
  have hgHat_nn : 0 ≤ gHat := formNorm_nonneg _ _
  have hgHat_le : gHat ≤ α * gPrev := by
    dsimp only [gHat, gPrev, eHat, α]
    rw [formNorm_sub_comm (galerkinGradForm Vh) u uHat,
      formNorm_sub_comm (galerkinGradForm Vh) u uPrev, steadyNSAlpha_def]
    exact formNorm_sub_le_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν hM
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uPrev) hbBound
      (formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν hsol)
      hp (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)
  let ℓ := (newtonLinearizedForm hb hd1 hd3 Vh ν u eNext).toLinearMap
  have hℓ_bd : ∀ v : Vh, |ℓ v| ≤
      (2 * M * gHat * gNext + M * gHat ^ 2) * formNorm (galerkinGradForm Vh) v := fun v ↦ by
    have heq : ℓ v = galerkinTemamForm hb hd1 hd3 Vh eHat eNext v +
        galerkinTemamForm hb hd1 hd3 Vh eNext eHat v -
        galerkinTemamForm hb hd1 hd3 Vh eHat eHat v := by
      change newtonLinearizedForm hb hd1 hd3 Vh ν u eNext v = _
      rw [newtonLinearizedForm_apply]; exact newton_step_linearized_error_eq hsol hn v
    rw [heq]
    exact abs_add_sub_le_three.trans ((add_le_add (add_le_add (hbBound eHat eNext v)
      (hbBound eNext eHat v)) (hbBound eHat eHat v)).trans_eq (by dsimp only [gHat, gNext]; ring))
  have hC_nn := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) hgHat_nn) hgNext_nn)
    (mul_nonneg hM (sq_nonneg gHat))
  have hdual := (hns_bd eNext).trans (dualFormNorm_le_of_forall_le hC_nn hℓ_bd)
  have hterm1 : 2 * M * gHat * gNext ≤ 2 * M * α * gPrev * gNext :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgHat_le (mul_nonneg zero_le_two hM)) hgNext_nn).trans_eq (by ring)
  have hterm2 : M * gHat ^ 2 ≤ M * α ^ 2 * gPrev ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgHat_nn hgHat_le 2) hM).trans_eq (by ring)
  rw [nonsingularLambda_def]
  change (δ - 2 * M * α * gPrev) * gNext ≤ M * α ^ 2 * gPrev ^ 2
  linarith

/-- Whenever $0 < \lambda(u_{\mathrm{prev}})$, the Picard half-step
$\hat u = g_P(u_{\mathrm{prev}})$ satisfies $2 M \|\nabla(u - \hat u)\| < \delta$. -/
theorem two_mul_formNorm_subspaceOseenPicardMap_lt_of_nonsingularLambda_pos [CompleteSpace Vh]
    {f : StrongDual ℝ Vh} {u uPrev : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hlam : 0 < nonsingularLambda M ν δ f u uPrev) :
    2 * M * formNorm (galerkinGradForm Vh)
      (u - subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) < δ := by
  have hle := (mul_le_mul_of_nonneg_left
    (formNorm_sub_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound hsol uPrev)
    (mul_nonneg zero_le_two hM)).trans_eq
    (show 2 * M * (steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - uPrev)) =
      2 * M * steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - uPrev) by ring)
  rw [nonsingularLambda_def] at hlam; linarith

/-- Unique solvability of one full two-step transition `IsPicardNewtonStep` on complete $V_h$
whenever $0 < \lambda(u_{\mathrm{prev}})$. -/
theorem existsUnique_isPicardNewtonStep_of_nonsingularLambda_pos [CompleteSpace Vh]
    {f : StrongDual ℝ Vh} {u uPrev : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hlam : 0 < nonsingularLambda M ν δ f u uPrev) :
    ∃! p : Vh × Vh, IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev p.1 p.2 := by
  have hball := two_mul_formNorm_subspaceOseenPicardMap_lt_of_nonsingularLambda_pos hb hd1 hd3 Vh
    hν hM hbBound hsol hlam
  refine ⟨(subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev,
    nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball),
    isPicardNewtonStep_iff.mpr ⟨subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f uPrev,
      nonsingularNewtonMap_spec hb hd1 hd3 Vh hν hbBound f hns hball⟩, ?_⟩
  rintro ⟨yHat, yNext⟩ hy
  obtain ⟨hy1, hy2⟩ := isPicardNewtonStep_iff.mp hy
  have hyHat := eq_subspaceOseenPicardMap_of_step hb hd1 hd3 Vh hν f hy1
  subst hyHat
  exact Prod.ext rfl (eq_nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball hy2)

/-- Trajectory-level local quadratic convergence estimates around a nonsingular steady solution
for any `IsPicardNewtonTrajectory` `(uSeq, uHatSeq)`. -/
theorem picardNewtonTrajectory_quadratic_of_nonsingular {f : StrongDual ℝ Vh} {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    {uSeq uHatSeq : ℕ → Vh}
    (htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq)
    (hlam0 : 0 < nonsingularLambda M ν δ f u (uSeq 0))
    (hq0 : (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq 0)) *
      formNorm (galerkinGradForm Vh) (u - uSeq 0) < 1) :
    (∀ k : ℕ, formNorm (galerkinGradForm Vh) (uHatSeq k) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) ∧
    (∀ k : ℕ, nonsingularLambda M ν δ f u (uSeq 0) ≤ nonsingularLambda M ν δ f u (uSeq k)) ∧
    (∀ k : ℕ, formNorm (galerkinGradForm Vh) (u - uSeq (k + 1)) ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq 0)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq 0)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq 0)) *
          formNorm (galerkinGradForm Vh) (u - uSeq 0) *
          formNorm (galerkinGradForm Vh) (u - uSeq k)) ∧
    (∀ k : ℕ, formNorm (galerkinGradForm Vh) (u - uSeq k) ≤
      ((M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq 0)) *
        formNorm (galerkinGradForm Vh) (u - uSeq 0)) ^ (2 ^ k - 1) *
        formNorm (galerkinGradForm Vh) (u - uSeq 0)) ∧
    Tendsto (fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0) ∧
    Tendsto uSeq atTop (𝓝 u) := by
  have htraj_k := isPicardNewtonTrajectory_iff.mp htraj
  let lam0 := nonsingularLambda M ν δ f u (uSeq 0); let α := steadyNSAlpha M ν f
  let e : ℕ → ℝ := fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k); let C := M * α ^ 2 / lam0
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg hM (sq_nonneg α)) hlam0.le
  have he_nn : ∀ k, 0 ≤ e k := fun _ ↦ formNorm_nonneg _ _
  have hstep_chain : ∀ k : ℕ, e k ≤ e 0 → lam0 ≤ nonsingularLambda M ν δ f u (uSeq k) ∧
      e (k + 1) ≤ (M * α ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) * e k ^ 2 ∧
      (M * α ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) * e k ^ 2 ≤ C * e k ^ 2 ∧
      C * e k ^ 2 ≤ C * e 0 * e k := fun k hk ↦
    ⟨nonsingularLambda_le_of_formNorm_le hM hk,
      nonsingular_q2_chain hM hlam0 (nonsingularLambda_le_of_formNorm_le hM hk) hk (he_nn k)
        (nonsingularLambda_mul_formNorm_le hb hd1 hd3 Vh hν hM hbBound hsol hns (htraj_k k))⟩
  have he_le_e0 : ∀ k : ℕ, e k ≤ e 0 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        obtain ⟨-, h1, h2, h3⟩ := hstep_chain k ih
        exact ((h1.trans (h2.trans h3)).trans
          ((mul_le_mul_of_nonneg_right hq0.le (he_nn k)).trans_eq (one_mul _))).trans ih
  have hrec : ∀ k : ℕ, e (k + 1) ≤ C * e k ^ 2 := fun k ↦
    (hstep_chain k (he_le_e0 k)).2.1.trans (hstep_chain k (he_le_e0 k)).2.2.1
  have htend_e : Tendsto e atTop (𝓝 0) := quad_seq_tendsto_zero he_nn hC_nn hrec hq0
  exact ⟨fun k ↦ formNorm_le_dualFormNorm_of_isOseenPicardStep
      (isInnerProductForm_galerkinGradForm hb Vh) hν (dualFormNorm_strongDual_bdd hb Vh f)
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _) (isPicardNewtonStep_iff.mp (htraj_k k)).1,
    fun k ↦ (hstep_chain k (he_le_e0 k)).1, fun k ↦ (hstep_chain k (he_le_e0 k)).2,
    quad_seq_pow_bound he_nn hC_nn hrec, htend_e,
    tendsto_subspace_of_tendsto_formNorm_sub hb htend_e⟩

/-- Local quadratic convergence to nonsingular solutions for arbitrary problem data: when
$\lambda_0 > 0$ and $q_0 < 1$, there exist unique Picard--Newton sequences starting at $u_0$,
satisfying global half-step boundedness, monotone stability margins, one-step quadratic error
decay, and strong convergence $u_k \to u$ in $V_h$. -/
theorem existsUnique_picardNewtonTrajectory_quadratic_of_nonsingular [CompleteSpace Vh]
    (f : StrongDual ℝ Vh) {u u₀ : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hlam0 : 0 < nonsingularLambda M ν δ f u u₀)
    (hq0 : (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u u₀) *
      formNorm (galerkinGradForm Vh) (u - u₀) < 1) :
    ∃ uSeq uHatSeq : ℕ → Vh, uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap uSeq uHatSeq ∧
      (∀ ySeq yHatSeq : ℕ → Vh, ySeq 0 = u₀ →
        IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
          ν f.toLinearMap ySeq yHatSeq → ySeq = uSeq ∧ yHatSeq = uHatSeq) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh) (uHatSeq k) ≤
        ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) ∧
      (∀ k : ℕ, nonsingularLambda M ν δ f u u₀ ≤ nonsingularLambda M ν δ f u (uSeq k)) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh) (u - uSeq (k + 1)) ≤
          (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
            formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
            formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
          (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u u₀) *
            formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u u₀) *
            formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
          (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u u₀) *
            formNorm (galerkinGradForm Vh) (u - u₀) *
            formNorm (galerkinGradForm Vh) (u - uSeq k)) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh) (u - uSeq k) ≤
        ((M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u u₀) *
          formNorm (galerkinGradForm Vh) (u - u₀)) ^ (2 ^ k - 1) *
          formNorm (galerkinGradForm Vh) (u - u₀)) ∧
      Tendsto (fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0) ∧
      Tendsto uSeq atTop (𝓝 u) := by
  let S := { w : Vh //
    formNorm (galerkinGradForm Vh) (u - w) ≤ formNorm (galerkinGradForm Vh) (u - u₀) }
  let stepS : S → S := fun s ↦ by
    have hlam_ge := nonsingularLambda_le_of_formNorm_le (f := f) (ν := ν) (δ := δ) hM s.2
    have hball := two_mul_formNorm_subspaceOseenPicardMap_lt_of_nonsingularLambda_pos hb hd1 hd3 Vh
      hν hM hbBound hsol (hlam0.trans_le hlam_ge)
    let wNext := nonsingularNewtonMap hb hd1 hd3 Vh hν hbBound f hns hball
    refine ⟨wNext, ?_⟩
    have hst : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap s.1 (subspaceOseenPicardMap hb hd1 hd3 Vh hν f s.1) wNext :=
      isPicardNewtonStep_iff.mpr ⟨subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f s.1,
        nonsingularNewtonMap_spec hb hd1 hd3 Vh hν hbBound f hns hball⟩
    have hgs_nn := formNorm_nonneg (galerkinGradForm Vh) (u - s.1)
    obtain ⟨h1, h2, h3⟩ := nonsingular_q2_chain hM hlam0 hlam_ge s.2 hgs_nn
      (nonsingularLambda_mul_formNorm_le hb hd1 hd3 Vh hν hM hbBound hsol hns hst)
    exact (h1.trans (h2.trans (h3.trans ((mul_le_mul_of_nonneg_right hq0.le hgs_nn).trans_eq
      (one_mul _))))).trans s.2
  let iterS : ℕ → S := Nat.rec ⟨u₀, le_rfl⟩ fun _ s ↦ stepS s
  let uSeq : ℕ → Vh := fun k ↦ (iterS k).1
  let uHatSeq : ℕ → Vh := fun k ↦ subspaceOseenPicardMap hb hd1 hd3 Vh hν f (uSeq k)
  have huSeq0 : uSeq 0 = u₀ := rfl
  have htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq := isPicardNewtonTrajectory_iff.mpr fun k ↦ by
    have hball_k := two_mul_formNorm_subspaceOseenPicardMap_lt_of_nonsingularLambda_pos hb hd1 hd3
      Vh hν hM hbBound hsol (hlam0.trans_le (nonsingularLambda_le_of_formNorm_le hM (iterS k).2))
    exact isPicardNewtonStep_iff.mpr ⟨subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f (uSeq k),
      nonsingularNewtonMap_spec hb hd1 hd3 Vh hν hbBound f hns hball_k⟩
  have hprops := picardNewtonTrajectory_quadratic_of_nonsingular hb hd1 hd3 Vh hν hM hbBound hsol
    hns htraj (huSeq0 ▸ hlam0) (huSeq0 ▸ hq0)
  have huniq : ∀ ySeq yHatSeq : ℕ → Vh, ySeq 0 = u₀ →
      IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap ySeq yHatSeq → ySeq = uSeq ∧ yHatSeq = uHatSeq := by
    intro ySeq yHatSeq hy0 hytraj
    have hytraj_k := isPicardNewtonTrajectory_iff.mp hytraj
    have htraj_k := isPicardNewtonTrajectory_iff.mp htraj
    have hy_eq : ∀ k : ℕ, ySeq k = uSeq k := fun k ↦ by
      induction k with
      | zero => exact hy0
      | succ k ih =>
          have hlamk := hlam0.trans_le (nonsingularLambda_le_of_formNorm_le hM (iterS k).2)
          exact congrArg Prod.snd ((existsUnique_isPicardNewtonStep_of_nonsingularLambda_pos hb hd1
            hd3 Vh hν hM hbBound hsol hns hlamk).unique (y₁ := (yHatSeq k, ySeq (k + 1)))
            (y₂ := (uHatSeq k, uSeq (k + 1))) (by simpa only [ih] using hytraj_k k) (htraj_k k))
    refine ⟨funext hy_eq, funext fun k ↦ ?_⟩
    rw [eq_subspaceOseenPicardMap_of_step hb hd1 hd3 Vh hν f
      (isPicardNewtonStep_iff.mp (hytraj_k k)).1, hy_eq k]
  exact ⟨uSeq, uHatSeq, huSeq0, htraj, huniq, by simpa only [huSeq0] using hprops⟩

/-- Eventual quadratic convergence from an asymptotic iterate $u_J$: along any
`IsPicardNewtonTrajectory`, $\hat u_{k+1}$ is globally bounded for all $k$, and once $u_J$ enters
the local nonsingular basin, quadratic error decay holds for all $k \ge J$ and $u_k \to u$ in
$V_h$. -/
theorem picardNewton_tail_quadratic_convergence_of_nonsingular {f : StrongDual ℝ Vh} {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    {uSeq uHatSeq : ℕ → Vh}
    (htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq)
    (J : ℕ) (hlamJ : 0 < nonsingularLambda M ν δ f u (uSeq J))
    (hqJ : (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq J)) *
      formNorm (galerkinGradForm Vh) (u - uSeq J) < 1) :
    (∀ k : ℕ, formNorm (galerkinGradForm Vh) (uHatSeq k) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) ∧
    (∀ k ≥ J, nonsingularLambda M ν δ f u (uSeq J) ≤ nonsingularLambda M ν δ f u (uSeq k)) ∧
    (∀ k ≥ J, formNorm (galerkinGradForm Vh) (u - uSeq (k + 1)) ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq J) *
          formNorm (galerkinGradForm Vh) (u - uSeq k)) ∧
    (∀ k ≥ J, formNorm (galerkinGradForm Vh) (u - uSeq k) ≤
      ((M * steadyNSAlpha M ν f ^ 2 / nonsingularLambda M ν δ f u (uSeq J)) *
        formNorm (galerkinGradForm Vh) (u - uSeq J)) ^ (2 ^ (k - J) - 1) *
        formNorm (galerkinGradForm Vh) (u - uSeq J)) ∧
    Tendsto (fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0) ∧
    Tendsto uSeq atTop (𝓝 u) := by
  have htraj_k := isPicardNewtonTrajectory_iff.mp htraj
  let uTail : ℕ → Vh := fun m ↦ uSeq (m + J); let uHatTail : ℕ → Vh := fun m ↦ uHatSeq (m + J)
  have hTail0 : uTail 0 = uSeq J := by dsimp only [uTail]; rw [zero_add]
  have htrajTail : IsPicardNewtonTrajectory (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap uTail uHatTail :=
    isPicardNewtonTrajectory_iff.mpr fun m ↦ by
      dsimp only [uTail, uHatTail]; rw [Nat.succ_add]; exact htraj_k (m + J)
  have hconv := picardNewtonTrajectory_quadratic_of_nonsingular hb hd1 hd3 Vh hν hM hbBound hsol
    hns htrajTail (hTail0 ▸ hlamJ) (hTail0 ▸ hqJ)
  refine ⟨fun k ↦ formNorm_le_dualFormNorm_of_isOseenPicardStep
      (isInnerProductForm_galerkinGradForm hb Vh) hν (dualFormNorm_strongDual_bdd hb Vh f)
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _) (isPicardNewtonStep_iff.mp (htraj_k k)).1,
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
    (tendsto_add_atTop_iff_nat J).mp hconv.2.2.2.2.1,
    (tendsto_add_atTop_iff_nat J).mp hconv.2.2.2.2.2⟩
  · simpa only [uTail, hTail0, Nat.sub_add_cancel hk] using hconv.2.1 (k - J)
  · have h := hconv.2.2.1 (k - J); have hsucc : k - J + 1 + J = k + 1 := by omega
    dsimp only [uTail] at h; rw [zero_add, Nat.sub_add_cancel hk, hsucc] at h; exact h
  · simpa only [uTail, hTail0, Nat.sub_add_cancel hk] using hconv.2.2.2.1 (k - J)

end LargeDataWithBound

/-- Local quadratic convergence to a nonsingular steady solution on the divergence-free velocity
space $V = H^1_{0,\sigma}(\Omega)$ with canonical Temam constant $M = \mathrm{temamConst}$. -/
theorem existsUnique_picardNewtonTrajectory_solenoidal_of_nonsingular {ν δ : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) {u u₀ : solenoidalH10Submodule Ω}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u)
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 (solenoidalH10Submodule Ω) ν u δ)
    (hlam0 : 0 < nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀)
    (hq0 : (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
      nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀) *
      formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀) < 1) :
    ∃ uSeq uHatSeq : ℕ → solenoidalH10Submodule Ω, uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uSeq uHatSeq ∧
      (∀ ySeq yHatSeq : ℕ → solenoidalH10Submodule Ω, ySeq 0 = u₀ →
        IsPicardNewtonTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap ySeq yHatSeq →
        ySeq = uSeq ∧ yHatSeq = uHatSeq) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (uHatSeq k) ≤
        ν⁻¹ * dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) ∧
      (∀ k : ℕ, nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀ ≤
        nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq (k + 1)) ≤
          (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
            nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ^ 2 ∧
        (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
            nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ^ 2 ≤
          (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
            nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ^ 2 ∧
        (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
            nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ^ 2 ≤
          (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
            nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀) *
            formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k)) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ≤
        ((temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u u₀) *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀)) ^ (2 ^ k - 1) *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀)) ∧
      Tendsto (fun k ↦ formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k))
        atTop (𝓝 0) ∧ Tendsto uSeq atTop (𝓝 u) := by
  have := completeSpace_solenoidalH10Submodule (Ω := Ω)
  exact existsUnique_picardNewtonTrajectory_quadratic_of_nonsingular hb hd1 hd3
    (solenoidalH10Submodule Ω) hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 (solenoidalH10Submodule Ω))
    f hsol hns hlam0 hq0

/-- Fundamental one-step quadratic error estimate around a nonsingular steady Navier--Stokes
solution $u \in V_h$ with canonical Temam constant $M = \mathrm{temamConst}$. -/
theorem nonsingularLambda_mul_formNorm_le_temamConst {ν δ : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    {u uPrev uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    nonsingularLambda (temamConst hb hd1 hd3) ν δ f u uPrev *
        formNorm (galerkinGradForm Vh) (u - uNext) ≤
      temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 *
        formNorm (galerkinGradForm Vh) (u - uPrev) ^ 2 :=
  nonsingularLambda_mul_formNorm_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol hns hstep

/-- Eventual quadratic convergence from an asymptotic iterate $u_J$ with canonical Temam constant
$M = \mathrm{temamConst}$: along any `IsPicardNewtonTrajectory`, $\hat u_{k+1}$ is globally bounded
for all $k$, and once $u_J$ enters the local nonsingular basin, quadratic error decay holds for all
$k \ge J$ and $u_k \to u$ in $V_h$. -/
theorem picardNewton_tail_quadratic_convergence_temamConst_of_nonsingular {ν δ : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    {uSeq uHatSeq : ℕ → Vh}
    (htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq)
    (J : ℕ) (hlamJ : 0 < nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J))
    (hqJ : (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
      nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J)) *
      formNorm (galerkinGradForm Vh) (u - uSeq J) < 1) :
    (∀ k : ℕ, formNorm (galerkinGradForm Vh) (uHatSeq k) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) ∧
    (∀ k ≥ J, nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J) ≤
      nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) ∧
    (∀ k ≥ J, formNorm (galerkinGradForm Vh) (u - uSeq (k + 1)) ≤
        (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq k)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ∧
      (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq k) ^ 2 ≤
        (temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
          nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J)) *
          formNorm (galerkinGradForm Vh) (u - uSeq J) *
          formNorm (galerkinGradForm Vh) (u - uSeq k)) ∧
    (∀ k ≥ J, formNorm (galerkinGradForm Vh) (u - uSeq k) ≤
      ((temamConst hb hd1 hd3 * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 /
        nonsingularLambda (temamConst hb hd1 hd3) ν δ f u (uSeq J)) *
        formNorm (galerkinGradForm Vh) (u - uSeq J)) ^ (2 ^ (k - J) - 1) *
        formNorm (galerkinGradForm Vh) (u - uSeq J)) ∧
    Tendsto (fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)) atTop (𝓝 0) ∧
    Tendsto uSeq atTop (𝓝 u) :=
  picardNewton_tail_quadratic_convergence_of_nonsingular hb hd1 hd3 Vh hν
    (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
    hsol hns htraj J hlamJ hqJ

end LargeDataConvergence

end Papers.arxiv_2402_12304
