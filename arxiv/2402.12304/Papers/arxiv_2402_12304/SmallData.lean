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

/-!
# Small-Data Global Stability and Quadratic Convergence of the Picard--Newton Iteration

Variational analysis of Section 3.1 ($\alpha < 1$) of Pollock--Rebholz--Tu--Xiao
(`arXiv:2402.12304v1`, `PicardNewton_2_19_24.tex`): coercivity of
the Newton linearization under $M \|\nabla \hat u\| < \nu$, global well-posedness of
$g_{PN} = g_N \circ g_P$ on all of $V_h$ when $\alpha < 1$, initial-guess-independent global
stability (Lemma 3.1, Remark 3.2), and local quadratic convergence with zero-initial-guess
threshold $\alpha \le 0.682$ (Theorem 3.1, Remark 3.3).

## Main declarations

- **Newton coercivity & total Picard--Newton operator (Algorithm 3.1)**:
  `isCoercive_newtonLinearizedForm_of_norm_lt`, `existsUnique_isNewtonSteadyNSStep_of_norm_lt`,
  `subspaceNewtonMap`, `mul_formNorm_subspaceOseenPicardMap_lt_nu`, `picardNewtonMap`,
  `picardNewtonSeq`, `picardHalfStepSeq`, `isPicardNewtonTrajectory_picardNewtonSeq`.
- **Global stability (Lemma 3.1 & Remark 3.2)**:
  `formNorm_halfStep_le_of_trajectory`, `formNorm_le_of_isPicardNewtonStep_temamConst`,
  `formNorm_picardNewtonMap_le`, `formNorm_picardNewtonMap_le_temamConst`,
  `formNorm_picardNewtonSeq_succ_le`, `formNorm_picardNewtonSeq_succ_le_temamConst`,
  `formNorm_picardNewtonMap_le_paper_of_one_le_nu`,
  `formNorm_picardNewtonMap_le_paper_temamConst_of_one_le_nu`,
  `forall_mem_range_picardNewtonMap_formNorm_le`,
  `forall_mem_range_picardNewtonMap_formNorm_le_temamConst`,
  `not_isCoercive_newtonLinearizedForm_of_temam_ne_zero`.
- **Quadratic convergence & zero-initial-guess basin (Theorem 3.1 & Remark 3.3)**:
  `smallDataQuadRate`, `formNorm_sub_picardNewtonMap_le`,
  `formNorm_sub_picardNewtonMap_le_temamConst`,
  `picardNewtonMap_fixed_iff_isWeakSteadyNSSolution`,
  `picardNewton_quadratic_convergence_of_alpha_lt_one`,
  `picardNewton_quadratic_convergence_solenoidal_of_alpha_lt_one`,
  `picardNewton_zero_init_basin_of_alpha_cube_lt`,
  `picardNewton_zero_init_convergence_of_alpha_le_682`,
  `picardNewton_zero_init_convergence_temamConst_of_alpha_le_682`.

## Source correspondence

Section 3.1 of `PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`):
Algorithm 3.1, Lemma 3.1 (`\label{lemma1}`, lines 341--391), Remark 3.2
(lines 351--356), Theorem 3.1 (`\label{convthm}`, lines 395--397 and 418--494), and Remark 3.3
(lines 398--416).

## Formalization Notes

In Lemma 3.1 (`\label{lemma1}`, lines 346 and 378--388), dividing by $\nu > 0$ retains $\nu^{-1}$
on $\|f\|_{-1}$, giving $\|\nabla u_{k+1}\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{-1}$
(`formNorm_picardNewtonMap_le_temamConst`) for all $\nu > 0$; when $\nu \ge 1$, the printed
expression $\frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{-1}$ also holds
(`formNorm_picardNewtonMap_le_paper_temamConst_of_one_le_nu`).
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open Bornology Filter MeasureTheory Metric Set SteadyNavierStokes TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSmallDataSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSmallDataSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSmallDataSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSmallDataSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instSmallDataSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

section PrivateHelpers

private theorem real_le_div_of_mul_sq_le_mul {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : a * x ^ 2 ≤ b * x) : x ≤ b / a := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact div_nonneg hb ha.le
  · have hmul : a * x ≤ b :=
      le_of_mul_le_mul_right (by linarith [sq x]) (lt_of_le_of_ne hx (Ne.symm hx0))
    rwa [le_div_iff₀ ha, mul_comm]

private theorem nat_one_add_two_mul_pred (k : ℕ) : 1 + 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega

private theorem nat_le_two_pow_pred : ∀ k : ℕ, k ≤ 2 ^ k - 1
  | 0 => le_rfl
  | k + 1 => by
      have hk : k < 2 ^ k := Nat.lt_two_pow_self
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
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

private theorem linear_bilin_smul_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (t : ℝ) (u v : E) : T (t • u) v = t * T u v := by
  rw [T.map_smul, LinearMap.smul_apply, smul_eq_mul]
private theorem not_isCoercive_of_apply_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : H →L[ℝ] H →L[ℝ] ℝ} {v : H} (hneg : B v v < 0) :
    ¬ IsCoercive B := fun ⟨_, hc, hco⟩ ↦
  not_le.mpr hneg ((mul_nonneg (mul_nonneg hc.le (norm_nonneg v)) (norm_nonneg v)).trans (hco v))
private theorem cancel_div_neg_one {g s : ℝ} (hs : s ≠ 0) : g + (-(g + 1) / s) * s < 0 := by
  have h : g + (-(g + 1) / s) * s = -1 := by field_simp [hs]; ring
  linarith
private theorem eq_neg_add_add_of_add_sub_eq {a b c d : ℝ} (h : a + b - c = d) :
    a = -b + c + d := by linarith
private theorem quad_step_stab_combine {ν α g t1 t2 fv F : ℝ} (hId : ν * g ^ 2 = t1 + t2 + fv)
    (hb1 : t1 ≤ (ν * α) * g ^ 2) (hb2 : t2 ≤ (α * F) * g) (hf : fv ≤ F * g) :
    (ν * (1 - α)) * g ^ 2 ≤ ((1 + α) * F) * g := by linarith
private theorem eq_neg_sub_of_add_eq_neg {a b c : ℝ} (h : a + b = -c) : a = -b - c := by linarith
private theorem quad_step_err_combine {ν α g t1 t2 Q : ℝ} (hId : ν * g ^ 2 = t1 + t2)
    (hb1 : t1 ≤ (ν * α) * g ^ 2) (hb2 : t2 ≤ Q * g) :
    (ν * (1 - α)) * g ^ 2 ≤ Q * g := by linarith
private theorem quad_rate_div_eq {M ν a b g : ℝ} (hν : ν ≠ 0) (hb : b ≠ 0) :
    M * a ^ 2 * g ^ 2 / (ν * b) = (M * ν⁻¹ * a ^ 2 / b) * g ^ 2 := by field_simp [hν, hb]
private theorem quad_rate_cube_eq {M ν F a b : ℝ} (hν : ν ≠ 0) (ha : a = M * ν⁻¹ ^ 2 * F) :
    (M * ν⁻¹ * a ^ 2 / b) * (ν⁻¹ * F) = a ^ 3 / b := by subst ha; field_simp [hν]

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

/-! ### Newton Coercivity and Step Operator When $M \|\nabla \hat u\| < \nu$ -/

section NewtonNormLt

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω)) {ν M : ℝ}
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)
include hbBound

/-- Coercivity of `newtonLinearizedForm` on $V_h$ whenever $M \|\nabla \hat u\| < \nu$. -/
theorem isCoercive_newtonLinearizedForm_of_norm_lt {uHat : Vh}
    (hu : M * formNorm (galerkinGradForm Vh) uHat < ν) :
    IsCoercive (newtonLinearizedForm hb hd1 hd3 Vh ν uHat) := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  have hgap : 0 < ν - M * formNorm (galerkinGradForm Vh) uHat := sub_pos.mpr hu
  refine ⟨(ν - M * formNorm (galerkinGradForm Vh) uHat) * c ^ 2, mul_pos hgap (sq_pos_of_pos hc),
    fun v ↦ ?_⟩
  rw [newtonLinearizedForm_apply, galerkinTemamForm_self_eq_zero, add_zero,
    ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)]
  have hbd : -galerkinTemamForm hb hd1 hd3 Vh v uHat v ≤
      M * formNorm (galerkinGradForm Vh) uHat * formNorm (galerkinGradForm Vh) v ^ 2 :=
    (neg_le_abs _).trans ((hbBound v uHat v).trans_eq (by ring))
  have hv_le : c * ‖v‖ ≤ formNorm (galerkinGradForm Vh) v := by
    rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd v.1
  have hsq : c ^ 2 * ‖v‖ * ‖v‖ ≤ formNorm (galerkinGradForm Vh) v ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) hv_le 2
    linarith [show (c * ‖v‖) ^ 2 = c ^ 2 * ‖v‖ * ‖v‖ by ring]
  have hstep1 := mul_le_mul_of_nonneg_left hsq hgap.le
  linarith [show (ν - M * formNorm (galerkinGradForm Vh) uHat) *
      formNorm (galerkinGradForm Vh) v ^ 2 = ν * formNorm (galerkinGradForm Vh) v ^ 2 -
      M * formNorm (galerkinGradForm Vh) uHat * formNorm (galerkinGradForm Vh) v ^ 2 by ring,
    show (ν - M * formNorm (galerkinGradForm Vh) uHat) * (c ^ 2 * ‖v‖ * ‖v‖) =
      (ν - M * formNorm (galerkinGradForm Vh) uHat) * c ^ 2 * ‖v‖ * ‖v‖ by ring]

/-- Lax--Milgram unique solvability of the variational Newton step on complete $V_h$ when
$M \|\nabla \hat u\| < \nu$. -/
theorem existsUnique_isNewtonSteadyNSStep_of_norm_lt [CompleteSpace Vh] (f : StrongDual ℝ Vh)
    {uHat : Vh} (hu : M * formNorm (galerkinGradForm Vh) uHat < ν) : ∃! uNext : Vh,
      IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap uHat uNext := by
  have hco := isCoercive_newtonLinearizedForm_of_norm_lt hb hd1 hd3 Vh hbBound hu
  exact (existsUnique_congr fun uNext ↦
    (isNewtonSteadyNSStep_iff_newtonLinearizedForm hb hd1 hd3 Vh ν f uHat uNext).symm).mp
    (hco.existsUnique_forall_eq (f + subspaceTemamTrilinL hb hd1 hd3 Vh uHat uHat))

/-- Newton step solution operator $g_N(\hat u)$ on complete $V_h$ when
$M \|\nabla \hat u\| < \nu$. -/
def subspaceNewtonMap [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uHat : Vh}
    (hu : M * formNorm (galerkinGradForm Vh) uHat < ν) : Vh :=
  (existsUnique_isNewtonSteadyNSStep_of_norm_lt hb hd1 hd3 Vh hbBound f hu).choose

/-- Definitional formula unfolding `subspaceNewtonMap`. -/
theorem subspaceNewtonMap_def [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uHat : Vh}
    (hu : M * formNorm (galerkinGradForm Vh) uHat < ν) :
    subspaceNewtonMap hb hd1 hd3 Vh hbBound f hu =
      (existsUnique_isNewtonSteadyNSStep_of_norm_lt hb hd1 hd3 Vh hbBound f hu).choose := by rfl

/-- `subspaceNewtonMap` solves the variational Newton step equation on $V_h$. -/
theorem subspaceNewtonMap_spec [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uHat : Vh}
    (hu : M * formNorm (galerkinGradForm Vh) uHat < ν) :
    IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap
      uHat (subspaceNewtonMap hb hd1 hd3 Vh hbBound f hu) :=
  (existsUnique_isNewtonSteadyNSStep_of_norm_lt hb hd1 hd3 Vh hbBound f hu).choose_spec.1

/-- Uniqueness characterization of `subspaceNewtonMap` when $M \|\nabla \hat u\| < \nu$. -/
theorem eq_subspaceNewtonMap [CompleteSpace Vh] (f : StrongDual ℝ Vh) {uHat uNext : Vh}
    (hu : M * formNorm (galerkinGradForm Vh) uHat < ν)
    (hstep : IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uHat uNext) :
    uNext = subspaceNewtonMap hb hd1 hd3 Vh hbBound f hu :=
  (existsUnique_isNewtonSteadyNSStep_of_norm_lt hb hd1 hd3 Vh hbBound f hu).choose_spec.2
    uNext hstep

end NewtonNormLt

/-! ### Global Composite Picard--Newton Operator $g_{PN} = g_N \circ g_P$ Under $\alpha < 1$ -/

section SmallDataOperator

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- Under $\alpha < 1$, the Picard half-step $g_P(u_{\mathrm{prev}})$ from **every**
$u_{\mathrm{prev}} \in V_h$ satisfies $M \|\nabla g_P(u_{\mathrm{prev}})\| < \nu$. -/
theorem mul_formNorm_subspaceOseenPicardMap_lt_nu [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) (uPrev : Vh) :
    M * formNorm (galerkinGradForm Vh) (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) < ν := by
  have hp := formNorm_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν f uPrev
  calc M * formNorm (galerkinGradForm Vh) (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev)
      ≤ M * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
        mul_le_mul_of_nonneg_left hp hM
    _ = ν * steadyNSAlpha M ν f := by rw [nu_mul_steadyNSAlpha M hν.ne' f]; ring
    _ < ν * 1 := mul_lt_mul_of_pos_left hα hν
    _ = ν := mul_one ν

section CompleteOperator

variable [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)

/-- Global composite Picard--Newton operator $g_{PN} = g_N \circ g_P \colon V_h \to V_h$ defined
on all of $V_h$ whenever $\alpha < 1$. -/
def picardNewtonMap (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (uPrev : Vh) : Vh :=
  subspaceNewtonMap hb hd1 hd3 Vh hbBound f
    (mul_formNorm_subspaceOseenPicardMap_lt_nu hb hd1 hd3 Vh hν hM hα uPrev)

/-- Definitional formula unfolding `picardNewtonMap` as $g_N(g_P(u_{\mathrm{prev}}))$. -/
theorem picardNewtonMap_def (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (uPrev : Vh) :
    picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev =
      subspaceNewtonMap hb hd1 hd3 Vh hbBound f
        (mul_formNorm_subspaceOseenPicardMap_lt_nu hb hd1 hd3 Vh hν hM hα uPrev) := by rfl

/-- `subspaceOseenPicardMap` and `picardNewtonMap` realize `IsPicardNewtonStep` on all of $V_h$. -/
theorem isPicardNewtonStep_picardNewtonMap (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1)
    (uPrev : Vh) :
    IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap
      uPrev (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev)
      (picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev) :=
  isPicardNewtonStep_iff.mpr ⟨subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f uPrev,
    subspaceNewtonMap_spec hb hd1 hd3 Vh hbBound f
      (mul_formNorm_subspaceOseenPicardMap_lt_nu hb hd1 hd3 Vh hν hM hα uPrev)⟩

/-- Uniqueness of both steps of `IsPicardNewtonStep` on $V_h$ under $\alpha < 1$. -/
theorem eq_picardNewtonMap_of_isPicardNewtonStep (f : StrongDual ℝ Vh)
    (hα : steadyNSAlpha M ν f < 1) {uPrev uHat uNext : Vh}
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    uHat = subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev ∧
      uNext = picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev := by
  obtain ⟨hp, hn⟩ := isPicardNewtonStep_iff.mp hstep
  have huHat := eq_subspaceOseenPicardMap_of_step hb hd1 hd3 Vh hν f hp
  subst huHat
  exact ⟨rfl, eq_subspaceNewtonMap hb hd1 hd3 Vh hbBound f
    (mul_formNorm_subspaceOseenPicardMap_lt_nu hb hd1 hd3 Vh hν hM hα uPrev) hn⟩

/-- Every weak steady Navier--Stokes solution $u \in V_h$ is a fixed point of `picardNewtonMap`. -/
theorem picardNewtonMap_eq_self_of_isWeakSteadyNSSolution {f : StrongDual ℝ Vh}
    (hα : steadyNSAlpha M ν f < 1) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) :
    picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα u = u :=
  (eq_picardNewtonMap_of_isPicardNewtonStep hb hd1 hd3 Vh hν hM hbBound f hα
    (isPicardNewtonStep_iff.mpr ⟨isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol,
      isWeakSteadyNSSolution_iff_isNewtonSteadyNSStep_self.mp hsol⟩)).2.symm

/-- Full-step Picard--Newton iterate sequence $u_k \in V_h$ ($u_{k+1} = g_{PN}(u_k)$). -/
def picardNewtonSeq (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh) : ℕ → Vh
  | 0 => u₀
  | k + 1 => picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα (picardNewtonSeq f hα u₀ k)

/-- Initial value `picardNewtonSeq ... u₀ 0 = u₀`. -/
@[simp, grind =]
theorem picardNewtonSeq_zero (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh) :
    picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ 0 = u₀ := by rfl

/-- Step recurrence `picardNewtonSeq ... u₀ (k + 1) = picardNewtonMap ... (picardNewtonSeq ... k)`.
-/
@[simp, grind =]
theorem picardNewtonSeq_succ (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh)
    (k : ℕ) : picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ (k + 1) =
      picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα
        (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k) := by rfl

/-- Picard half-step sequence $\hat u_{k+1} = g_P(u_k) \in V_h$ paired with `picardNewtonSeq`. -/
def picardHalfStepSeq (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh) (k : ℕ) :
    Vh :=
  subspaceOseenPicardMap hb hd1 hd3 Vh hν f (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k)

/-- Definitional formula unfolding `picardHalfStepSeq`. -/
theorem picardHalfStepSeq_def (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh)
    (k : ℕ) : picardHalfStepSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k =
      subspaceOseenPicardMap hb hd1 hd3 Vh hν f
        (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k) := by rfl

/-- `picardNewtonSeq` and `picardHalfStepSeq` form a valid `IsPicardNewtonTrajectory`. -/
theorem isPicardNewtonTrajectory_picardNewtonSeq (f : StrongDual ℝ Vh)
    (hα : steadyNSAlpha M ν f < 1) (u₀ : Vh) :
    IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀)
      (picardHalfStepSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀) :=
  isPicardNewtonTrajectory_iff.mpr fun k ↦ by
    rw [picardNewtonSeq_succ, picardHalfStepSeq_def]
    exact isPicardNewtonStep_picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα _

/-- Uniqueness of Picard--Newton trajectories starting from $u_0$ under $\alpha < 1$. -/
theorem eq_picardNewtonSeq_of_trajectory (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1)
    {u₀ : Vh} {uSeq uHatSeq : ℕ → Vh} (hu₀ : uSeq 0 = u₀)
    (htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq) :
    uSeq = picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ ∧
      uHatSeq = picardHalfStepSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ := by
  have htraj_k := isPicardNewtonTrajectory_iff.mp htraj
  have hu : ∀ k : ℕ, uSeq k = picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k := by
    intro k; induction k with
    | zero => exact hu₀
    | succ k ih =>
        rw [(eq_picardNewtonMap_of_isPicardNewtonStep hb hd1 hd3 Vh hν hM hbBound f hα
          (htraj_k k)).2, ih, picardNewtonSeq_succ]
  refine ⟨funext hu, funext fun k ↦ ?_⟩
  rw [(eq_picardNewtonMap_of_isPicardNewtonStep hb hd1 hd3 Vh hν hM hbBound f hα (htraj_k k)).1,
    hu k, picardHalfStepSeq_def]

end CompleteOperator
end SmallDataOperator

/-! ### Section 3.1, Lemma 3.1 and Remark 3.2: Global Stability Under $\alpha < 1$ -/

section GlobalStability

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- Global Picard half-step stability $\|\nabla \hat u_{k+1}\| \le \nu^{-1} \|f\|_{V_h'}$ along any
Picard--Newton trajectory for arbitrary data size $\alpha \ge 0$. -/
theorem formNorm_halfStep_le_of_trajectory {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    {uSeq uHatSeq : ℕ → Vh}
    (htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uSeq uHatSeq) (k : ℕ) :
    formNorm (galerkinGradForm Vh) (uHatSeq k) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap :=
  formNorm_le_dualFormNorm_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν
    (dualFormNorm_strongDual_bdd hb Vh f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _)
    (isPicardNewtonStep_iff.mp (isPicardNewtonTrajectory_iff.mp htraj k)).1

/-- Step-level global stability under $\alpha < 1$: every two-step transition
`IsPicardNewtonStep` satisfies
$\|\nabla u_{\mathrm{next}}\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{V_h'}$,
independent of $u_{\mathrm{prev}}$. -/
theorem formNorm_le_of_isPicardNewtonStep {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) {uPrev uHat uNext : Vh}
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    formNorm (galerkinGradForm Vh) uNext ≤
      (1 + steadyNSAlpha M ν f) / (1 - steadyNSAlpha M ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) := by
  obtain ⟨hp, hn⟩ := isPicardNewtonStep_iff.mp hstep
  let gNext := formNorm (galerkinGradForm Vh) uNext
  let gHat := formNorm (galerkinGradForm Vh) uHat
  let F := dualFormNorm (galerkinGradForm Vh) f.toLinearMap
  let α := steadyNSAlpha M ν f
  have hF_nn : 0 ≤ F := dualFormNorm_nonneg _ _
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hgNext_nn : 0 ≤ gNext := formNorm_nonneg _ _
  have hgHat_le : gHat ≤ ν⁻¹ * F :=
    formNorm_le_dualFormNorm_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν
      (dualFormNorm_strongDual_bdd hb Vh f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _) hp
  have hwn := isNewtonSteadyNSStep_iff.mp hn uNext
  rw [galerkinTemamForm_self_eq_zero, add_zero,
    ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)] at hwn
  have hb1 : -galerkinTemamForm hb hd1 hd3 Vh uNext uHat uNext ≤ (ν * α) * gNext ^ 2 := by
    refine ((neg_le_abs _).trans (hbBound uNext uHat uNext)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgHat_le
      (mul_nonneg hM hgNext_nn)) hgNext_nn).trans_eq ?_
    calc M * gNext * (ν⁻¹ * F) * gNext = (M * ν⁻¹ * F) * gNext ^ 2 := by ring
      _ = (ν * α) * gNext ^ 2 := by dsimp only [α, F]; rw [nu_mul_steadyNSAlpha M hν.ne' f]
  have hb2 : galerkinTemamForm hb hd1 hd3 Vh uHat uHat uNext ≤ (α * F) * gNext := by
    have hsq := mul_le_mul hgHat_le hgHat_le (formNorm_nonneg _ _)
      (mul_nonneg (inv_nonneg.mpr hν.le) hF_nn)
    refine ((le_abs_self _).trans (hbBound uHat uHat uNext)).trans ?_
    refine ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hM) hgNext_nn)).trans_eq ?_
    calc M * ((ν⁻¹ * F) * (ν⁻¹ * F)) * gNext = (M * ν⁻¹ ^ 2 * F) * F * gNext := by ring
      _ = (α * F) * gNext := by dsimp only [α, F]; rw [steadyNSAlpha_eq_mul]
  have hquad := quad_step_stab_combine (eq_neg_add_add_of_add_sub_eq hwn) hb1 hb2
    ((le_abs_self _).trans (abs_strongDual_apply_le_dualFormNorm hb f uNext))
  refine (real_le_div_of_mul_sq_le_mul (mul_pos hν h1α)
    (mul_nonneg (add_nonneg zero_le_one (steadyNSAlpha_nonneg hM ν f)) hF_nn) hgNext_nn
    hquad).trans_eq ?_
  have h4 : (1 + α) * F / (ν * (1 - α)) = (1 + α) / (1 - α) * (ν⁻¹ * F) := by
    field_simp [hν.ne', h1α.ne']
  exact h4

/-- Step-level global stability under $\alpha < 1$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_le_of_isPicardNewtonStep_temamConst {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) {uPrev uHat uNext : Vh}
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    formNorm (galerkinGradForm Vh) uNext ≤
      (1 + steadyNSAlpha (temamConst hb hd1 hd3) ν f) /
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
  formNorm_le_of_isPicardNewtonStep hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hα hstep

section CompleteStability

variable [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)

/-- Global half-step stability $\|\nabla \hat u_{k+1}\| \le \nu^{-1} \|f\|_{V_h'}$ for
`picardHalfStepSeq`. -/
theorem formNorm_picardHalfStepSeq_le (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1)
    (u₀ : Vh) (k : ℕ) :
    formNorm (galerkinGradForm Vh) (picardHalfStepSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap :=
  formNorm_halfStep_le_of_trajectory hb hd1 hd3 Vh hν
    (isPicardNewtonTrajectory_picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀) k

/-- Operator-level global stability under $\alpha < 1$: for every $u_{\mathrm{prev}} \in V_h$,
$\|\nabla g_{PN}(u_{\mathrm{prev}})\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{V_h'}$. -/
theorem formNorm_picardNewtonMap_le (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1)
    (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev) ≤
      (1 + steadyNSAlpha M ν f) / (1 - steadyNSAlpha M ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
  formNorm_le_of_isPicardNewtonStep hb hd1 hd3 Vh hν hM hbBound hα
    (isPicardNewtonStep_picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev)

/-- Trajectory-level global stability under $\alpha < 1$: for every initial guess $u_0 \in V_h$
and every $k \in \mathbb{N}$,
$\|\nabla u_{k+1}\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{V_h'}$. -/
theorem formNorm_picardNewtonSeq_succ_le (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1)
    (u₀ : Vh) (k : ℕ) :
    formNorm (galerkinGradForm Vh)
        (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ (k + 1)) ≤
      (1 + steadyNSAlpha M ν f) / (1 - steadyNSAlpha M ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) := by
  rw [picardNewtonSeq_succ]
  exact formNorm_picardNewtonMap_le hb hd1 hd3 Vh hν hM hbBound f hα _

/-- Global range boundedness of $g_{PN}$: under $\alpha < 1$, `picardNewtonMap` maps the entire
space $V_h$ into the fixed gradient-norm ball of radius
$\frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{V_h'}$. -/
theorem forall_mem_range_picardNewtonMap_formNorm_le (f : StrongDual ℝ Vh)
    (hα : steadyNSAlpha M ν f < 1) {w : Vh}
    (hw : w ∈ Set.range (picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα)) :
    formNorm (galerkinGradForm Vh) w ≤
      (1 + steadyNSAlpha M ν f) / (1 - steadyNSAlpha M ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) := by
  rcases hw with ⟨uPrev, rfl⟩
  exact formNorm_picardNewtonMap_le hb hd1 hd3 Vh hν hM hbBound f hα uPrev

end CompleteStability

/-- Operator-level global stability under $\alpha < 1$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_picardNewtonMap_le_temamConst [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (picardNewtonMap hb hd1 hd3 Vh hν
        (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
        f hα uPrev) ≤
      (1 + steadyNSAlpha (temamConst hb hd1 hd3) ν f) /
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
  formNorm_picardNewtonMap_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα uPrev

/-- Trajectory-level global stability under $\alpha < 1$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_picardNewtonSeq_succ_le_temamConst [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) (u₀ : Vh)
    (k : ℕ) :
    formNorm (galerkinGradForm Vh) (picardNewtonSeq hb hd1 hd3 Vh hν
        (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
        f hα u₀ (k + 1)) ≤
      (1 + steadyNSAlpha (temamConst hb hd1 hd3) ν f) /
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
  formNorm_picardNewtonSeq_succ_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα u₀ k

/-- Global range boundedness of $g_{PN}$ under $\alpha < 1$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem forall_mem_range_picardNewtonMap_formNorm_le_temamConst [CompleteSpace Vh] {ν : ℝ}
    (hν : 0 < ν) (f : StrongDual ℝ Vh) (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1)
    {w : Vh}
    (hw : w ∈ Set.range (picardNewtonMap hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
      (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα)) :
    formNorm (galerkinGradForm Vh) w ≤
      (1 + steadyNSAlpha (temamConst hb hd1 hd3) ν f) /
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
        (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
  forall_mem_range_picardNewtonMap_formNorm_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα hw

/-- Small-data full-step bound when $1 \le \nu$: for every $u_{\mathrm{prev}} \in V_h$,
$\|\nabla g_{PN}(u_{\mathrm{prev}})\| \le \frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{V_h'}$. -/
theorem formNorm_picardNewtonMap_le_paper_of_one_le_nu [CompleteSpace Vh] {ν M : ℝ}
    (hν₁ : 1 ≤ ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) (hα : steadyNSAlpha M ν f < 1) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (picardNewtonMap hb hd1 hd3 Vh
        (zero_lt_one.trans_le hν₁) hM hbBound f hα uPrev) ≤
      (1 + steadyNSAlpha M ν f * ν⁻¹) / (1 - steadyNSAlpha M ν f) *
        dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
  have hν : 0 < ν := zero_lt_one.trans_le hν₁
  have hinv_le : ν⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν₁
  have hnum : (1 + steadyNSAlpha M ν f) * ν⁻¹ ≤ 1 + steadyNSAlpha M ν f * ν⁻¹ := by
    linarith [steadyNSAlpha_nonneg hM ν f]
  refine (formNorm_picardNewtonMap_le hb hd1 hd3 Vh hν hM hbBound f hα uPrev).trans ?_
  refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hnum (sub_pos.mpr hα).le) (dualFormNorm_nonneg _ _))

/-- Small-data full-step bound when $1 \le \nu$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_picardNewtonMap_le_paper_temamConst_of_one_le_nu [CompleteSpace Vh] {ν : ℝ}
    (hν₁ : 1 ≤ ν) (f : StrongDual ℝ Vh) (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1)
    (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (picardNewtonMap hb hd1 hd3 Vh (zero_lt_one.trans_le hν₁)
        (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
        f hα uPrev) ≤
      (1 + steadyNSAlpha (temamConst hb hd1 hd3) ν f * ν⁻¹) /
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
        dualFormNorm (galerkinGradForm Vh) f.toLinearMap :=
  formNorm_picardNewtonMap_le_paper_of_one_le_nu hb hd1 hd3 Vh hν₁ (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα uPrev

/-- Loss of coercivity for pure Newton linearization along large iterates: whenever $V_h$ admits
$u_{\mathrm{hat}}, v \in V_h$ with $b^*(v, u_{\mathrm{hat}}, v) \neq 0$, rescaling
$u_{\mathrm{hat}}$ destroys coercivity of `newtonLinearizedForm` (even at $f = 0$, $\alpha = 0$),
whereas Step 1 of Picard--Newton keeps $\hat u_{k+1} = g_P(u_k)$ globally bounded. -/
theorem not_isCoercive_newtonLinearizedForm_of_temam_ne_zero (ν : ℝ) {uHat v : Vh}
    (hb_ne : galerkinTemamForm hb hd1 hd3 Vh v uHat v ≠ 0) :
    ∃ t : ℝ, ¬ IsCoercive (newtonLinearizedForm hb hd1 hd3 Vh ν (t • uHat)) := by
  refine ⟨-(ν * galerkinGradForm Vh v v + 1) / galerkinTemamForm hb hd1 hd3 Vh v uHat v,
    not_isCoercive_of_apply_neg (v := v) ?_⟩
  rw [newtonLinearizedForm_apply, galerkinTemamForm_self_eq_zero, add_zero,
    linear_bilin_smul_left (galerkinTemamForm hb hd1 hd3 Vh v)]
  exact cancel_div_neg_one hb_ne

end GlobalStability

/-! ### Section 3.1, Theorem 3.1 and Remark 3.3: Local Quadratic Convergence Under $\alpha < 1$ -/

section SmallDataConvergence

/-- Small-data quadratic contraction factor $\frac{M \nu^{-1} \alpha^2}{1 - \alpha}$. -/
def smallDataQuadRate {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ)
    (f : StrongDual ℝ Vh) : ℝ :=
  M * ν⁻¹ * steadyNSAlpha M ν f ^ 2 / (1 - steadyNSAlpha M ν f)

/-- Definitional formula unfolding `smallDataQuadRate`. -/
theorem smallDataQuadRate_def {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ)
    (f : StrongDual ℝ Vh) :
    smallDataQuadRate M ν f =
      M * ν⁻¹ * steadyNSAlpha M ν f ^ 2 / (1 - steadyNSAlpha M ν f) := by rfl

/-- Nonnegativity of `smallDataQuadRate M ν f` when $0 \le \nu$, $0 \le M$, and $\alpha < 1$. -/
theorem smallDataQuadRate_nonneg {Vh : Submodule ℝ (SobolevH10Vec Ω)} {M ν : ℝ} (hν : 0 ≤ ν)
    (hM : 0 ≤ M) {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) :
    0 ≤ smallDataQuadRate M ν f := by
  rw [smallDataQuadRate_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hν)) (sq_nonneg _))
    (sub_pos.mpr hα).le

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- One-step quadratic error estimate for any `IsPicardNewtonStep` under $\alpha < 1$:
$\|\nabla(u - u_{\mathrm{next}})\| \le \frac{M \nu^{-1} \alpha^2}{1 - \alpha}
\|\nabla(u - u_{\mathrm{prev}})\|^2$. -/
theorem formNorm_sub_le_of_isPicardNewtonStep {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) {u uPrev uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u)
    (hstep : IsPicardNewtonStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uHat uNext) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - uPrev) ^ 2 := by
  obtain ⟨hp, hn⟩ := isPicardNewtonStep_iff.mp hstep
  let eNext := u - uNext
  let eHat := u - uHat
  let gNext := formNorm (galerkinGradForm Vh) eNext
  let gHat := formNorm (galerkinGradForm Vh) eHat
  let gPrev := formNorm (galerkinGradForm Vh) (u - uPrev)
  let F := dualFormNorm (galerkinGradForm Vh) f.toLinearMap
  let α := steadyNSAlpha M ν f
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hgNext_nn : 0 ≤ gNext := formNorm_nonneg _ _
  have huHat_le : formNorm (galerkinGradForm Vh) uHat ≤ ν⁻¹ * F :=
    formNorm_le_dualFormNorm_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν
      (dualFormNorm_strongDual_bdd hb Vh f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _) hp
  have hgHat_le : gHat ≤ α * gPrev := by
    dsimp only [gHat, gPrev, eHat, α]
    rw [formNorm_sub_comm (galerkinGradForm Vh) u uHat,
      formNorm_sub_comm (galerkinGradForm Vh) u uPrev, steadyNSAlpha_def]
    exact formNorm_sub_le_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν hM
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uPrev) hbBound
      (formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν hsol)
      hp (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)
  have herr := newton_step_error_eq_neg_sq hsol hn eNext
  rw [galerkinTemamForm_self_eq_zero, add_zero,
    ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)] at herr
  have hId : ν * gNext ^ 2 = -galerkinTemamForm hb hd1 hd3 Vh eNext uHat eNext +
      -galerkinTemamForm hb hd1 hd3 Vh eHat eHat eNext := by
    rw [← sub_eq_add_neg]; exact eq_neg_sub_of_add_eq_neg herr
  have hb1 : -galerkinTemamForm hb hd1 hd3 Vh eNext uHat eNext ≤ (ν * α) * gNext ^ 2 := by
    refine ((neg_le_abs _).trans (hbBound eNext uHat eNext)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huHat_le
      (mul_nonneg hM hgNext_nn)) hgNext_nn).trans_eq ?_
    calc M * gNext * (ν⁻¹ * F) * gNext = (M * ν⁻¹ * F) * gNext ^ 2 := by ring
      _ = (ν * α) * gNext ^ 2 := by dsimp only [α, F]; rw [nu_mul_steadyNSAlpha M hν.ne' f]
  have hb2 : -galerkinTemamForm hb hd1 hd3 Vh eHat eHat eNext ≤
      (M * α ^ 2 * gPrev ^ 2) * gNext := by
    have hsq := pow_le_pow_left₀ (formNorm_nonneg _ _) hgHat_le 2
    refine ((neg_le_abs _).trans (hbBound eHat eHat eNext)).trans ?_
    exact ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM) hgNext_nn)).trans_eq (by ring)
  refine (real_le_div_of_mul_sq_le_mul (mul_pos hν h1α)
    (mul_nonneg (mul_nonneg hM (sq_nonneg α)) (sq_nonneg gPrev)) hgNext_nn
    (quad_step_err_combine hId hb1 hb2)).trans_eq ?_
  rw [smallDataQuadRate_def]; exact quad_rate_div_eq hν.ne' h1α.ne'

section CompleteConvergence

variable [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
  (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
    M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
      formNorm (galerkinGradForm Vh) z)

/-- One-step quadratic error estimate for `picardNewtonMap` under $\alpha < 1$:
$\|\nabla(u - g_{PN}(u_{\mathrm{prev}}))\| \le \frac{M \nu^{-1} \alpha^2}{1 - \alpha}
\|\nabla(u - u_{\mathrm{prev}})\|^2$. -/
theorem formNorm_sub_picardNewtonMap_le {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1)
    {u : Vh} (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (u - picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev) ≤
      smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - uPrev) ^ 2 :=
  formNorm_sub_le_of_isPicardNewtonStep hb hd1 hd3 Vh hν hM hbBound hα hsol
    (isPicardNewtonStep_picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα uPrev)

/-- Fixed-point equivalence of `picardNewtonMap` inside the quadratic convergence basin: for any
$w \in V_h$ with $\frac{M \nu^{-1} \alpha^2}{1 - \alpha} \|\nabla(u - w)\| < 1$, $g_{PN}(w) = w$
iff $w$ is a weak steady Navier--Stokes solution. -/
theorem picardNewtonMap_fixed_iff_isWeakSteadyNSSolution {f : StrongDual ℝ Vh}
    (hα : steadyNSAlpha M ν f < 1) {u w : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u)
    (hbasin : smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - w) < 1) :
    picardNewtonMap hb hd1 hd3 Vh hν hM hbBound f hα w = w ↔
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
        ν f.toLinearMap w := by
  refine ⟨fun hfix ↦ ?_, picardNewtonMap_eq_self_of_isWeakSteadyNSSolution hb hd1 hd3 Vh hν hM
    hbBound hα⟩
  have hle := formNorm_sub_picardNewtonMap_le hb hd1 hd3 Vh hν hM hbBound hα hsol w
  rw [hfix] at hle
  have hzero : formNorm (galerkinGradForm Vh) (u - w) = 0 := by
    nlinarith [formNorm_nonneg (galerkinGradForm Vh) (u - w)]
  rwa [← sub_eq_zero.mp ((formNorm_eq_zero_iff (isInnerProductForm_galerkinGradForm hb Vh)).mp
    hzero)]

/-- Small-data local quadratic convergence of Picard--Newton on $V_h$: under
$\alpha < 1$, if $\rho := \frac{M \nu^{-1} \alpha^2}{1 - \alpha} \|\nabla(u - u_0)\| < 1$, then
$u_k = g_{PN}^k(u_0)$ satisfies one-step quadratic contraction, superexponential decay
$\rho^{2^k - 1} \|\nabla(u - u_0)\|$, $\|\nabla(u - u_k)\| \to 0$, and $u_k \to u$ in $V_h$. -/
theorem picardNewton_quadratic_convergence_of_alpha_lt_one {f : StrongDual ℝ Vh}
    (hα : steadyNSAlpha M ν f < 1) {u u₀ : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u)
    (hbasin : smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - u₀) < 1) :
    (∀ k : ℕ, formNorm (galerkinGradForm Vh)
        (u - picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ (k + 1)) ≤
      smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh)
        (u - picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k) ^ 2) ∧
    (∀ k : ℕ, formNorm (galerkinGradForm Vh)
        (u - picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k) ≤
      (smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - u₀)) ^ (2 ^ k - 1) *
        formNorm (galerkinGradForm Vh) (u - u₀)) ∧
    Tendsto (fun k ↦ formNorm (galerkinGradForm Vh)
        (u - picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀ k)) atTop (𝓝 0) ∧
    Tendsto (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀) atTop (𝓝 u) := by
  let uSeq := picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα u₀
  let e : ℕ → ℝ := fun k ↦ formNorm (galerkinGradForm Vh) (u - uSeq k)
  have he0 : e 0 = formNorm (galerkinGradForm Vh) (u - u₀) := by
    dsimp only [e, uSeq]; rw [picardNewtonSeq_zero]
  have hC : 0 ≤ smallDataQuadRate M ν f := smallDataQuadRate_nonneg hν.le hM hα
  have he_nn : ∀ k, 0 ≤ e k := fun _ ↦ formNorm_nonneg _ _
  have hrec : ∀ k : ℕ, e (k + 1) ≤ smallDataQuadRate M ν f * e k ^ 2 := fun k ↦ by
    dsimp only [e, uSeq]; rw [picardNewtonSeq_succ]
    exact formNorm_sub_picardNewtonMap_le hb hd1 hd3 Vh hν hM hbBound hα hsol (uSeq k)
  have htend_e : Tendsto e atTop (𝓝 0) :=
    quad_seq_tendsto_zero he_nn hC hrec (by rwa [he0])
  refine ⟨hrec, fun k ↦ ?_, htend_e, tendsto_subspace_of_tendsto_formNorm_sub hb htend_e⟩
  simpa only [he0] using quad_seq_pow_bound he_nn hC hrec k

end CompleteConvergence

/-- Small-data local quadratic convergence on the divergence-free velocity space
$V = H^1_{0,\sigma}(\Omega)$: when
$\alpha = M \nu^{-2} \|f\|_{V'} < 1$ (with $M = \mathrm{temamConst}$) and $u_0 \in V$ lies in the
basin $\rho < 1$, there exist unique Picard--Newton sequences
$(u_{\mathrm{seq}}, \hat u_{\mathrm{seq}})$ starting at $u_0$ and $u_{\mathrm{seq}} \to u$
quadratically in $V$. -/
theorem picardNewton_quadratic_convergence_solenoidal_of_alpha_lt_one {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) {u u₀ : solenoidalH10Submodule Ω}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u)
    (hbasin : smallDataQuadRate (temamConst hb hd1 hd3) ν f *
      formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀) < 1) :
    ∃ uSeq uHatSeq : ℕ → solenoidalH10Submodule Ω,
      uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uSeq uHatSeq ∧
      (∀ ySeq yHatSeq : ℕ → solenoidalH10Submodule Ω, ySeq 0 = u₀ →
        IsPicardNewtonTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
          (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap ySeq yHatSeq →
        ySeq = uSeq ∧ yHatSeq = uHatSeq) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq (k + 1)) ≤
        smallDataQuadRate (temamConst hb hd1 hd3) ν f *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ^ 2) ∧
      (∀ k : ℕ, formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - uSeq k) ≤
        (smallDataQuadRate (temamConst hb hd1 hd3) ν f *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀)) ^ (2 ^ k - 1) *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u - u₀)) ∧
      Tendsto uSeq atTop (𝓝 u) := by
  have := completeSpace_solenoidalH10Submodule (Ω := Ω)
  have hM := (temamConst_pos hb hd1 hd3).le
  have hbB := abs_galerkinTemamForm_le_temamConst hb hd1 hd3 (solenoidalH10Submodule Ω)
  have hconv := picardNewton_quadratic_convergence_of_alpha_lt_one hb hd1 hd3
    (solenoidalH10Submodule Ω) hν hM hbB hα hsol hbasin
  exact ⟨_, _, picardNewtonSeq_zero hb hd1 hd3 (solenoidalH10Submodule Ω) hν hM hbB f hα u₀,
    isPicardNewtonTrajectory_picardNewtonSeq hb hd1 hd3 (solenoidalH10Submodule Ω) hν hM hbB f hα
      u₀,
    fun _ _ hy0 hytraj ↦
      eq_picardNewtonSeq_of_trajectory hb hd1 hd3 (solenoidalH10Submodule Ω) hν hM hbB f hα hy0
        hytraj,
    hconv.1, hconv.2.1, hconv.2.2.2⟩

/-- Zero-initial-guess basin bound: for $u_0 = 0$, the contraction product is bounded by
$\frac{\alpha^3}{1 - \alpha}$ via $\|\nabla u\| \le \nu^{-1} \|f\|_{V_h'}$. -/
theorem smallDataQuadRate_mul_formNorm_le_cube_div {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) :
    smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - 0) ≤
      steadyNSAlpha M ν f ^ 3 / (1 - steadyNSAlpha M ν f) := by
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left
    (formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν hsol)
    (smallDataQuadRate_nonneg hν.le hM hα)).trans_eq ?_
  rw [smallDataQuadRate_def]; exact quad_rate_cube_eq hν.ne' (steadyNSAlpha_eq_mul M ν f)

/-- Zero-initial-guess basin criterion: whenever $\alpha^3 < 1 - \alpha$ (with $0 \le M$), both
$\alpha < 1$
and $\frac{M \nu^{-1} \alpha^2}{1 - \alpha} \|\nabla(u - 0)\| < 1$ hold automatically. -/
theorem picardNewton_zero_init_basin_of_alpha_cube_lt {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : StrongDual ℝ Vh} (hcube : steadyNSAlpha M ν f ^ 3 < 1 - steadyNSAlpha M ν f) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) :
    steadyNSAlpha M ν f < 1 ∧
      smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - 0) < 1 := by
  have hα : steadyNSAlpha M ν f < 1 := by linarith [pow_nonneg (steadyNSAlpha_nonneg hM ν f) 3]
  refine ⟨hα, (smallDataQuadRate_mul_formNorm_le_cube_div hb hd1 hd3 Vh hν hM hα hsol).trans_lt ?_⟩
  exact (div_lt_one (sub_pos.mpr hα)).mpr hcube

/-- Zero-initial-guess quadratic convergence for $\alpha \le 0.682$: if
$\alpha = M \nu^{-2} \|f\|_{V_h'} \le \frac{682}{1000}$, then $\alpha^3 < 1 - \alpha$ holds and
Picard--Newton starting from $u_0 = 0$ converges quadratically to $u \in V_h$. -/
theorem picardNewton_zero_init_convergence_of_alpha_le_682 [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (h682 : steadyNSAlpha M ν f ≤ 682 / 1000) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) :
    ∃ hα : steadyNSAlpha M ν f < 1,
      smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (u - 0) < 1 ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh)
          (u - picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα 0 k) ≤
        (smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) u) ^ (2 ^ k - 1) *
          formNorm (galerkinGradForm Vh) u) ∧
      Tendsto (picardNewtonSeq hb hd1 hd3 Vh hν hM hbBound f hα 0) atTop (𝓝 u) := by
  have hcube_le := pow_le_pow_left₀ (steadyNSAlpha_nonneg hM ν f) h682 3
  have hcube : steadyNSAlpha M ν f ^ 3 < 1 - steadyNSAlpha M ν f := by
    have hnum : (682 / 1000 : ℝ) ^ 3 + 682 / 1000 < 1 := by norm_num
    linarith
  obtain ⟨hα, hbasin⟩ := picardNewton_zero_init_basin_of_alpha_cube_lt hb hd1 hd3 Vh hν hM hcube
    hsol
  have hconv := picardNewton_quadratic_convergence_of_alpha_lt_one hb hd1 hd3 Vh hν hM hbBound hα
    hsol hbasin
  refine ⟨hα, hbasin, fun k ↦ ?_, hconv.2.2.2⟩
  simpa only [sub_zero] using hconv.2.1 k

/-- One-step quadratic error estimate for `picardNewtonMap` under $\alpha < 1$ with canonical
Temam constant $M = \mathrm{temamConst}$. -/
theorem formNorm_sub_picardNewtonMap_le_temamConst [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (u - picardNewtonMap hb hd1 hd3 Vh hν
        (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
        f hα uPrev) ≤
      smallDataQuadRate (temamConst hb hd1 hd3) ν f *
        formNorm (galerkinGradForm Vh) (u - uPrev) ^ 2 :=
  formNorm_sub_picardNewtonMap_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hα hsol uPrev

/-- Zero-initial-guess quadratic convergence for $\alpha \le 0.682$ with canonical Temam constant
$M = \mathrm{temamConst}$: if $\alpha \le \frac{682}{1000}$, then $\alpha^3 < 1 - \alpha$ holds and
Picard--Newton starting from $u_0 = 0$ converges quadratically to $u \in V_h$. -/
theorem picardNewton_zero_init_convergence_temamConst_of_alpha_le_682 [CompleteSpace Vh] {ν : ℝ}
    (hν : 0 < ν) {f : StrongDual ℝ Vh}
    (h682 : steadyNSAlpha (temamConst hb hd1 hd3) ν f ≤ 682 / 1000) {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u) :
    ∃ hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1,
      smallDataQuadRate (temamConst hb hd1 hd3) ν f *
        formNorm (galerkinGradForm Vh) (u - 0) < 1 ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh)
          (u - picardNewtonSeq hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
            (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα 0 k) ≤
        (smallDataQuadRate (temamConst hb hd1 hd3) ν f *
          formNorm (galerkinGradForm Vh) u) ^ (2 ^ k - 1) *
          formNorm (galerkinGradForm Vh) u) ∧
      Tendsto (picardNewtonSeq hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
        (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hα 0) atTop (𝓝 u) :=
  picardNewton_zero_init_convergence_of_alpha_le_682 hb hd1 hd3 Vh hν
    (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) h682 hsol

end SmallDataConvergence

end Papers.arxiv_2402_12304
