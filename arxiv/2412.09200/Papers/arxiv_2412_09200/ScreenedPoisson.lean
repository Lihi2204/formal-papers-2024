module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Belyaev and Pierre-Alain Fayolle, "Accuracy Improvements for Convolutional and
   Differential Distance Function Approximations", arXiv:2412.09200 (v1),
   https://arxiv.org/abs/2412.09200. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Screened Poisson Equation, Varadhan Asymptotics, and Taylor Distance Extrapolations

Section IV (`distConv4arXiv.tex`, lines 176–245) of Alexander Belyaev and Pierre-Alain Fayolle,
*Accuracy Improvements for Convolutional and Differential Distance Function Approximations*
(`arXiv:2412.09200v1`), on a finite-dimensional real inner product space $E$.

## Main declarations (in `namespace Papers.arxiv_2412_09200`)

- **Screened Poisson & Cole–Hopf**: `IsScreenedPoissonSolution`,
  `le_closure_of_sq_mul_le_laplacian_of_le_frontier`, `le_closure_of_screenedPoisson_sub_super`,
  `IsScreenedPoissonSolution.eqOn_closure`, `IsScreenedPoissonSolution.pos_and_le_one`,
  `heatDistApprox`, `IsViscousEikonalSolution`, `laplacian_exp_neg_mul`,
  `isScreenedPoissonSolution_exp_iff`, `isViscousEikonalSolution_heatDistApprox_iff`,
  `norm_gradient_infDist_frontier_eq_one`, `isEikonalOn_infDist_frontier`.
- **Varadhan asymptotics**: `HasUniformExteriorSphere`, `le_heatDistApprox_of_ball_subset`,
  `exists_nat_pos_le_heatDistApprox_closure`, `heatDistApprox_le_of_hasUniformExteriorSphere`,
  `tendstoUniformlyOn_heatDistApprox_closure`, `tendsto_heatDistApprox`.
- **Taylor extrapolations & exact ball models**: `diffDistApprox1`, `diffDistApprox2`,
  `neg_deriv_log_setIntegral_frontier`, `deriv_screenedPoisson_pde_and_frontier`,
  `iteratedDeriv_two_screenedPoisson_pde_and_frontier`, `taylor1_neg_mul_log_inv_eq`,
  `taylor2_neg_mul_log_inv_eq`, `heatDistApprox_taylor1_eq_diffDistApprox1`,
  `heatDistApprox_taylor2_eq_diffDistApprox2`, `isBigO_taylor1_sub_eval_zero`,
  `isBigO_taylor2_sub_eval_zero`, `heatDistApprox_exp_neg_mul`, `diffDistApprox1_exp_neg_mul`,
  `diffDistApprox2_exp_neg_mul`, `hasUniformExteriorSphere_ball`, `infDist_frontier_ball_eq`,
  `onedBallScreenedPoisson`, `isScreenedPoissonSolution_onedBallScreenedPoisson`, `sincHypSq`,
  `contDiff_sincHypSq`, `mul_sincHypSq_sq`, `sincHypSq_sq_of_ne_zero`, `sincHypSq_pos_of_nonneg`,
  `ball3DScreenedPoisson`, `contDiff_ball3DScreenedPoisson`, `ball3DScreenedPoisson_eq_sinh_div`,
  `isScreenedPoissonSolution_ball3DScreenedPoisson`,
  `heatDistApprox_ball3DScreenedPoisson_sub_isBigO`,
  `diffDistApprox1_ball3DScreenedPoisson_sub_isBigO`.

## Source correspondence

- `\label{eq:screendPoisson}`–`\label{eq:heatDistApprox}` (lines 177–196):
  `IsScreenedPoissonSolution`, `heatDistApprox`, `IsViscousEikonalSolution`,
  `norm_gradient_infDist_frontier_eq_one`, `isEikonalOn_infDist_frontier`,
  `tendstoUniformlyOn_heatDistApprox_closure`.
- `\label{eq:GreenDist}`–`\label{eq:dist2}` (lines 198–245): `neg_deriv_log_setIntegral_frontier`,
  `diffDistApprox1`, `diffDistApprox2`, `deriv_screenedPoisson_pde_and_frontier`,
  `iteratedDeriv_two_screenedPoisson_pde_and_frontier`, `taylor1_neg_mul_log_inv_eq`,
  `taylor2_neg_mul_log_inv_eq`, `isBigO_taylor1_sub_eval_zero`, `isBigO_taylor2_sub_eval_zero`,
  `isScreenedPoissonSolution_ball3DScreenedPoisson`,
  `heatDistApprox_ball3DScreenedPoisson_sub_isBigO`,
  `diffDistApprox1_ball3DScreenedPoisson_sub_isBigO`.

## Formalization Notes

None.
-/
@[expose] public section

open Asymptotics Filter Function InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2412_09200

/-! ### 1. Pure-type and normed-space geometric definitions and helpers -/

/-- Screened-Poisson distance approximation $u(x) = -\frac{1}{\lambda}\log v(x)$. -/
noncomputable def heatDistApprox {E : Type*} (lam : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  -(1 / lam) * Real.log (v x)
lemma heatDistApprox_def {E : Type*} (lam : ℝ) (v : E → ℝ) (x : E) :
    heatDistApprox lam v x = -(1 / lam) * Real.log (v x) := rfl
@[simp, grind =]
lemma heatDistApprox_apply {E : Type*} (lam : ℝ) (v : E → ℝ) (x : E) :
    heatDistApprox lam v x = -(1 / lam) * Real.log (v x) := rfl

/-- First-order differential distance approximation $-v'_\lambda(x) / v(x)$. -/
noncomputable def diffDistApprox1 {E : Type*} (v dv : E → ℝ) (x : E) : ℝ := -dv x / v x
lemma diffDistApprox1_def {E : Type*} (v dv : E → ℝ) (x : E) :
    diffDistApprox1 v dv x = -dv x / v x := rfl
@[simp, grind =]
lemma diffDistApprox1_apply {E : Type*} (v dv : E → ℝ) (x : E) :
    diffDistApprox1 v dv x = -dv x / v x := rfl

/-- Second-order differential distance approximation. -/
noncomputable def diffDistApprox2 {E : Type*} (lam : ℝ) (v dv ddv : E → ℝ) (x : E) : ℝ :=
  -dv x / v x - (lam / 2) * (ddv x / v x - (dv x / v x) ^ 2)
lemma diffDistApprox2_def {E : Type*} (lam : ℝ) (v dv ddv : E → ℝ) (x : E) :
    diffDistApprox2 lam v dv ddv x =
      -dv x / v x - (lam / 2) * (ddv x / v x - (dv x / v x) ^ 2) := rfl
@[simp, grind =]
lemma diffDistApprox2_apply {E : Type*} (lam : ℝ) (v dv ddv : E → ℝ) (x : E) :
    diffDistApprox2 lam v dv ddv x =
      -dv x / v x - (lam / 2) * (ddv x / v x - (dv x / v x) ^ 2) := rfl

/-- Uniform exterior sphere condition of radius $\delta > 0$: every $p \in \partial\Omega$ admits
an open ball $B(z, \delta)$ disjoint from $\Omega$ with $\|p - z\| = \delta$. -/
def HasUniformExteriorSphere {E : Type*} [NormedAddCommGroup E] (Ω : Set E) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ p ∈ frontier Ω, ∃ z : E, ‖p - z‖ = δ ∧ Disjoint (Metric.ball z δ) Ω
lemma hasUniformExteriorSphere_def {E : Type*} [NormedAddCommGroup E] (Ω : Set E) (δ : ℝ) :
    HasUniformExteriorSphere Ω δ =
      (0 < δ ∧ ∀ p ∈ frontier Ω, ∃ z : E, ‖p - z‖ = δ ∧ Disjoint (Metric.ball z δ) Ω) := rfl
@[simp, grind =]
lemma hasUniformExteriorSphere_iff {E : Type*} [NormedAddCommGroup E] {Ω : Set E} {δ : ℝ} :
    HasUniformExteriorSphere Ω δ ↔
      0 < δ ∧ ∀ p ∈ frontier Ω, ∃ z : E, ‖p - z‖ = δ ∧ Disjoint (Metric.ball z δ) Ω := Iff.rfl

private lemma mem_of_mem_closure_of_notMem_frontier {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) {x : X} (hx_cl : x ∈ closure Ω) (hx_fr : x ∉ frontier Ω) : x ∈ Ω := by
  rw [frontier, hΩ.interior_eq, Set.mem_sdiff] at hx_fr
  exact not_not.mp (not_and.mp hx_fr hx_cl)
section NormedSpaceGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma frontier_nonempty_of_isBounded [Nontrivial E] {Ω : Set E} (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hfr
  rcases hfr with rfl | rfl
  · exact not_nonempty_empty hΩ_ne
  · obtain ⟨u, hu⟩ := exists_ne (0 : E)
    obtain ⟨R, hR_pos, hR⟩ := hΩ_bdd.exists_pos_norm_le
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hpos : 0 < (R + 1) * ‖u‖⁻¹ := mul_pos (by linarith) (inv_pos.mpr hu_pos)
    have hle := hR (((R + 1) * ‖u‖⁻¹) • u) (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_assoc, inv_mul_cancel₀ hu_pos.ne',
      mul_one] at hle
    linarith

private lemma infDist_frontier_pos_of_isOpen [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) :
    0 < Metric.infDist x (frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded ⟨x, hx⟩ hΩ_bdd
  have hx_not_fr : x ∉ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact fun h ↦ h.2 hx
  exact (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp hx_not_fr

private lemma ball_infDist_frontier_subset_of_isOpen {Ω : Set E} (hΩ_open : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) : Metric.ball x₀ (Metric.infDist x₀ (frontier Ω)) ⊆ Ω := fun y hy ↦ by
  refine (convex_segment x₀ y).isPreconnected.subset_of_closure_inter_subset hΩ_open
    ⟨x₀, left_mem_segment ℝ x₀ y, hx₀⟩ (fun q ⟨hq_cl, hq_seg⟩ ↦ ?_) (right_mem_segment ℝ x₀ y)
  rcases hq_seg with ⟨a, b, _, hb, hab, rfl⟩
  have hdist : dist x₀ (a • x₀ + b • y) ≤ dist y x₀ := by
    have hsub : x₀ - (a • x₀ + b • y) = b • (x₀ - y) := by
      calc x₀ - (a • x₀ + b • y) = (a + b) • x₀ - (a • x₀ + b • y) := by rw [hab, one_smul]
        _ = b • (x₀ - y) := by module
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x₀, hsub, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  refine mem_of_mem_closure_of_notMem_frontier hΩ_open hq_cl fun hq_fr ↦ ?_
  linarith [Metric.mem_ball.mp hy, Metric.infDist_le_dist_of_mem (x := x₀) hq_fr]

/-- Every open ball $B(c, R)$ ($R > 0$) in a real normed space satisfies
`HasUniformExteriorSphere` with exterior radius $R$. -/
theorem hasUniformExteriorSphere_ball (c : E) {R : ℝ} (hR : 0 < R) :
    HasUniformExteriorSphere (Metric.ball c R) R := by
  refine ⟨hR, fun p hp ↦ ?_⟩
  rw [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm] at hp
  refine ⟨c + (2 : ℝ) • (p - c), ?_, Set.disjoint_left.mpr fun y hyz hyc ↦ ?_⟩
  · rw [show p - (c + (2 : ℝ) • (p - c)) = -(p - c) by module, norm_neg, hp]
  · rw [Metric.mem_ball, dist_eq_norm] at hyz hyc
    have hzc : ‖c + (2 : ℝ) • (p - c) - c‖ = 2 * R := by simp [norm_smul, hp]
    have htri : ‖c + (2 : ℝ) • (p - c) - c‖ ≤ ‖y - (c + (2 : ℝ) • (p - c))‖ + ‖y - c‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (c + (2 : ℝ) • (p - c)) y c
    linarith

/-- On any nontrivial real normed space, $\mathrm{dist}(x, \partial B(c, R)) = R - \|x - c\|$ for
$x \in \overline{B(c, R)}$ ($R > 0$). -/
theorem infDist_frontier_ball_eq [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ closure (Metric.ball c R)) :
    Metric.infDist x (frontier (Metric.ball c R)) = R - ‖x - c‖ := by
  classical
  rw [closure_ball c hR.ne', Metric.mem_closedBall, dist_eq_norm] at hx
  rw [frontier_ball c hR.ne']
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let dir : E := if x - c = 0 then ‖u‖⁻¹ • u else ‖x - c‖⁻¹ • (x - c)
  have hdir_norm : ‖dir‖ = 1 := by by_cases h : x - c = 0 <;> simp [dir, h, hu, norm_smul]
  have hx_dir : x - c = ‖x - c‖ • dir := by
    by_cases h : x - c = 0
    · rw [h, norm_zero, zero_smul]
    · simp [dir, h, smul_smul]
  let p : E := c + R • dir
  have hp_sph : p ∈ Metric.sphere c R := by simp [p, norm_smul, abs_of_pos hR, hdir_norm]
  refine le_antisymm ?_ ((Metric.le_infDist ⟨p, hp_sph⟩).mpr fun q hq ↦ ?_)
  · have hdiff : x - p = -((R - ‖x - c‖) • dir) := by
      calc x - p = (x - c) - R • dir := by simp only [p]; abel
        _ = ‖x - c‖ • dir - R • dir := congrArg (· - R • dir) hx_dir
        _ = -((R - ‖x - c‖) • dir) := by module
    refine (Metric.infDist_le_dist_of_mem hp_sph).trans_eq ?_
    rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hx),
      hdir_norm, mul_one]
  · rw [Metric.mem_sphere, dist_eq_norm] at hq
    rw [dist_eq_norm]
    linarith [show ‖q - c‖ ≤ ‖x - q‖ + ‖x - c‖ by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub q x c]

private lemma differentiableAt_slice_fst {n : ℕ∞ω} {V : ℝ × E → ℝ} {lam : ℝ} {x : E}
    (hV : ContDiffAt ℝ n V (lam, x)) (hn : n ≠ 0) : DifferentiableAt ℝ (fun t ↦ V (t, x)) lam := by
  change DifferentiableAt ℝ (V ∘ fun t ↦ (t, x)) lam
  exact (hV.differentiableAt hn).comp lam (differentiableAt_id.prodMk (differentiableAt_const x))
end NormedSpaceGeometry

/-! ### 2. Screened Poisson PDE, Cole–Hopf equivalence, Varadhan asymptotics, and $\lambda$-PDEs -/
section FiniteDimensionalPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Classical solution to $-\Delta v + \lambda^2 v = 0$ in $\Omega$ with $v = 1$ on
$\partial\Omega$. -/
def IsScreenedPoissonSolution (Ω : Set E) (lam : ℝ) (v : E → ℝ) : Prop :=
  ContinuousOn v (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 v x) ∧
    (∀ x ∈ Ω, -Δ v x + lam ^ 2 * v x = 0) ∧ (∀ x ∈ frontier Ω, v x = 1)
lemma isScreenedPoissonSolution_def (Ω : Set E) (lam : ℝ) (v : E → ℝ) :
    IsScreenedPoissonSolution Ω lam v =
      (ContinuousOn v (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 v x) ∧
        (∀ x ∈ Ω, -Δ v x + lam ^ 2 * v x = 0) ∧ (∀ x ∈ frontier Ω, v x = 1)) := rfl
@[simp, grind =]
lemma isScreenedPoissonSolution_iff {Ω : Set E} {lam : ℝ} {v : E → ℝ} :
    IsScreenedPoissonSolution Ω lam v ↔
      ContinuousOn v (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 v x) ∧
        (∀ x ∈ Ω, -Δ v x + lam ^ 2 * v x = 0) ∧ (∀ x ∈ frontier Ω, v x = 1) := Iff.rfl

/-- Direct weak maximum principle for $-\Delta + \lambda^2$ ($\lambda \neq 0$) on any bounded open
$\Omega \subseteq E$. -/
theorem le_closure_of_sq_mul_le_laplacian_of_le_frontier {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {lam : ℝ} (hlam : lam ≠ 0) {w : E → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hw_cont : ContinuousOn w (closure Ω)) (hw_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x)
    (hw_sub : ∀ x ∈ Ω, lam ^ 2 * w x ≤ Δ w x) (hw_bdry : ∀ x ∈ frontier Ω, w x ≤ m) :
    ∀ x ∈ closure Ω, w x ≤ m := fun x hx ↦ by
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hw_cont
  by_cases hx₀_fr : x₀ ∈ frontier Ω
  · exact (hx₀_max hx).trans (hw_bdry x₀ hx₀_fr)
  · have hx₀_in : x₀ ∈ Ω := mem_of_mem_closure_of_notMem_frontier hΩ_open hx₀_cl hx₀_fr
    by_cases hw0 : w x₀ ≤ 0
    · exact (hx₀_max hx).trans (hw0.trans hm)
    · push Not at hw0
      have hloc := hx₀_max.isLocalMax (mem_of_superset (hΩ_open.mem_nhds hx₀_in) subset_closure)
      linarith [TauCeti.laplacian_nonpos_of_isLocalMax (hw_cd x₀ hx₀_in) hloc,
        hw_sub x₀ hx₀_in, mul_pos (sq_pos_of_ne_zero hlam) hw0]

/-- Comparison principle for $-\Delta + \lambda^2$ ($\lambda \neq 0$) on any bounded open
$\Omega \subseteq E$. -/
theorem le_closure_of_screenedPoisson_sub_super {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {lam : ℝ} (hlam : lam ≠ 0) {f g : E → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x) (hg_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 g x)
    (hf_sub : ∀ x ∈ Ω, -Δ f x + lam ^ 2 * f x ≤ 0)
    (hg_super : ∀ x ∈ Ω, 0 ≤ -Δ g x + lam ^ 2 * g x) (hbdry : ∀ x ∈ frontier Ω, f x ≤ g x) :
    ∀ x ∈ closure Ω, f x ≤ g x := fun x hx ↦ by
  have hsub := le_closure_of_sq_mul_le_laplacian_of_le_frontier hΩ_open hΩ_bdd hlam le_rfl
    (hf_cont.sub hg_cont) (fun y hy ↦ (hf_cd y hy).sub (hg_cd y hy))
    (fun y hy ↦ by
      rw [(hf_cd y hy).laplacian_sub (hg_cd y hy), Pi.sub_apply, mul_sub]
      linarith [hf_sub y hy, hg_super y hy])
    (fun y hy ↦ by rw [Pi.sub_apply]; linarith [hbdry y hy]) x hx
  rw [Pi.sub_apply] at hsub; linarith

/-- Uniqueness for the screened Poisson Dirichlet problem on any bounded open $\Omega$ when
$\lambda \neq 0$. -/
theorem IsScreenedPoissonSolution.eqOn_closure {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {lam : ℝ} (hlam : lam ≠ 0) {v₁ v₂ : E → ℝ}
    (hv₁ : IsScreenedPoissonSolution Ω lam v₁) (hv₂ : IsScreenedPoissonSolution Ω lam v₂) :
    EqOn v₁ v₂ (closure Ω) := fun x hx ↦
  le_antisymm
    (le_closure_of_screenedPoisson_sub_super hΩ_open hΩ_bdd hlam hv₁.1 hv₂.1 hv₁.2.1 hv₂.2.1
      (fun y hy ↦ (hv₁.2.2.1 y hy).le) (fun y hy ↦ (hv₂.2.2.1 y hy).ge)
      (fun y hy ↦ (hv₁.2.2.2 y hy).trans_le (hv₂.2.2.2 y hy).ge) x hx)
    (le_closure_of_screenedPoisson_sub_super hΩ_open hΩ_bdd hlam hv₂.1 hv₁.1 hv₂.2.1 hv₁.2.1
      (fun y hy ↦ (hv₂.2.2.1 y hy).le) (fun y hy ↦ (hv₁.2.2.1 y hy).ge)
      (fun y hy ↦ (hv₂.2.2.2 y hy).trans_le (hv₁.2.2.2 y hy).ge) x hx)

private lemma laplacian_exp_inner_add (w : E) (c : ℝ) (x : E) :
    Δ (fun y : E ↦ Real.exp (⟪w, y⟫ + c)) x = ‖w‖ ^ 2 * Real.exp (⟪w, x⟫ + c) := by
  let q : E → ℝ := fun y ↦ ⟪w, y⟫ + c
  have hq_fd : ∀ y : E, HasFDerivAt q (toDual ℝ E w) y := fun y ↦ by
    simpa [q] using (toDual ℝ E w).hasFDerivAt.add_const c
  have hq_cd : ContDiff ℝ 2 q := (toDual ℝ E w).contDiff.add contDiff_const
  have hΔq : Δ q x = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis q (stdOrthonormalBasis ℝ E)) x]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [iteratedFDeriv_two_apply, funext fun y ↦ (hq_fd y).fderiv]; simp
  change Δ (Real.exp ∘ q) x = ‖w‖ ^ 2 * Real.exp (q x)
  rw [ContDiffAt.laplacian_comp Real.contDiff_exp.contDiffAt hq_cd.contDiffAt, Real.deriv_exp,
    Real.deriv_exp, (hasGradientAt_iff_hasFDerivAt.mpr (hq_fd x)).gradient, hΔq]; ring

/-- Every classical solution $v$ to the screened Poisson Dirichlet problem on a bounded open
$\Omega \subseteq E$ (`[Nontrivial E]`, $\lambda \neq 0$) satisfies $0 < v(x) \le 1$ on
$\overline{\Omega}$. -/
theorem IsScreenedPoissonSolution.pos_and_le_one [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {lam : ℝ} (hlam : lam ≠ 0) {v : E → ℝ}
    (hv : IsScreenedPoissonSolution Ω lam v) {x : E} (hx : x ∈ closure Ω) :
    0 < v x ∧ v x ≤ 1 := by
  refine ⟨?_, le_closure_of_screenedPoisson_sub_super hΩ_open hΩ_bdd hlam hv.1 continuousOn_const
    hv.2.1 (fun _ _ ↦ contDiffAt_const) (fun y hy ↦ (hv.2.2.1 y hy).le)
    (fun _ _ ↦ by simp [sq_nonneg lam]) (fun y hy ↦ (hv.2.2.2 y hy).le) x hx⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, hu]
  obtain ⟨M, hM⟩ := hΩ_bdd.closure.exists_pos_norm_le
  let b : E → ℝ := fun y ↦ Real.exp (⟪|lam| • e, y⟫ + -(|lam| * M))
  have hb_cd : ContDiff ℝ 2 b :=
    Real.contDiff_exp.comp ((toDual ℝ E (|lam| • e)).contDiff.add contDiff_const)
  have hb_lap : ∀ y ∈ Ω, -Δ b y + lam ^ 2 * b y ≤ 0 := fun y _ ↦ by
    have h1 := laplacian_exp_inner_add (|lam| • e) (-(|lam| * M)) y
    have h2 : ‖|lam| • e‖ ^ 2 = lam ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_abs, he_norm, mul_one, sq_abs]
    change -Δ (fun z ↦ Real.exp (⟪|lam| • e, z⟫ + -(|lam| * M))) y + lam ^ 2 * b y ≤ 0
    rw [h1, h2]; linarith
  have hb_bdry : ∀ y ∈ frontier Ω, b y ≤ v y := fun y hy ↦ by
    rw [hv.2.2.2 y hy]
    have hcs : ⟪e, y⟫ ≤ M := (real_inner_le_norm e y).trans
      (by rw [he_norm, one_mul]; exact hM.2 y (frontier_subset_closure hy))
    exact Real.exp_le_one_iff.mpr (by rw [real_inner_smul_left]; nlinarith [abs_nonneg lam])
  exact (Real.exp_pos _).trans_le (le_closure_of_screenedPoisson_sub_super hΩ_open hΩ_bdd hlam
    hb_cd.continuous.continuousOn hv.1 (fun _ _ ↦ hb_cd.contDiffAt) hv.2.1 hb_lap
    (fun y hy ↦ (hv.2.2.1 y hy).ge) hb_bdry x hx)

/-- Classical solution to $(1 - \|\nabla u\|^2) + \frac{1}{\lambda}\Delta u = 0$ in $\Omega$ with
$u = 0$ on $\partial\Omega$. -/
def IsViscousEikonalSolution (Ω : Set E) (lam : ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧
    (∀ x ∈ Ω, (1 - ‖∇ u x‖ ^ 2) + (1 / lam) * Δ u x = 0) ∧ (∀ x ∈ frontier Ω, u x = 0)
lemma isViscousEikonalSolution_def (Ω : Set E) (lam : ℝ) (u : E → ℝ) :
    IsViscousEikonalSolution Ω lam u =
      (ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧
        (∀ x ∈ Ω, (1 - ‖∇ u x‖ ^ 2) + (1 / lam) * Δ u x = 0) ∧ (∀ x ∈ frontier Ω, u x = 0)) := rfl
@[simp, grind =]
lemma isViscousEikonalSolution_iff {Ω : Set E} {lam : ℝ} {u : E → ℝ} :
    IsViscousEikonalSolution Ω lam u ↔ ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧
        (∀ x ∈ Ω, (1 - ‖∇ u x‖ ^ 2) + (1 / lam) * Δ u x = 0) ∧ (∀ x ∈ frontier Ω, u x = 0) :=
  Iff.rfl

/-- Pointwise Cole–Hopf chain-rule identity for $e^{-\lambda u}$ when $\lambda \neq 0$. -/
theorem laplacian_exp_neg_mul {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    {lam : ℝ} (hlam : lam ≠ 0) :
    -Δ (fun y ↦ Real.exp (-lam * u y)) x + lam ^ 2 * Real.exp (-lam * u x) =
      lam ^ 2 * Real.exp (-lam * u x) * ((1 - ‖∇ u x‖ ^ 2) + (1 / lam) * Δ u x) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-lam * t)
  have hF_cd : ContDiff ℝ 2 F := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hF1 : deriv F = fun t ↦ -lam * Real.exp (-lam * t) := by
    ext t
    have hd : HasDerivAt F (Real.exp (-lam * t) * (-lam)) t := by
      simpa [F] using ((hasDerivAt_id' t).const_mul (-lam)).exp
    rw [hd.deriv]; ring
  have hF2 : deriv (deriv F) (u x) = lam ^ 2 * Real.exp (-lam * u x) := by
    rw [hF1]
    have hd : HasDerivAt (fun t ↦ -lam * Real.exp (-lam * t))
        (-lam * (Real.exp (-lam * u x) * (-lam))) (u x) := by
      simpa using (((hasDerivAt_id' (u x)).const_mul (-lam)).exp).const_mul (-lam)
    rw [hd.deriv]; ring
  change -Δ (F ∘ u) x + lam ^ 2 * Real.exp (-lam * u x) = _
  rw [ContDiffAt.laplacian_comp hF_cd.contDiffAt hu, hF2, congrFun hF1 (u x)]; field_simp; ring

/-- Equivalence between `IsScreenedPoissonSolution Ω lam (fun x ↦ Real.exp (-lam * u x))` and
`IsViscousEikonalSolution Ω lam u` for $\lambda \neq 0$. -/
theorem isScreenedPoissonSolution_exp_iff {Ω : Set E} {lam : ℝ} (hlam : lam ≠ 0) {u : E → ℝ} :
    IsScreenedPoissonSolution Ω lam (fun x ↦ Real.exp (-lam * u x)) ↔
      IsViscousEikonalSolution Ω lam u := by
  let v : E → ℝ := fun x ↦ Real.exp (-lam * u x)
  have hu_eq : u = fun x ↦ -(1 / lam) * Real.log (v x) := by
    ext x; simp [v, Real.log_exp]; field_simp
  constructor
  · rintro ⟨hv_cont, hv_cd, hv_pde, hv_bdry⟩
    have hu_cont : ContinuousOn u (closure Ω) := by
      rw [hu_eq]; exact continuousOn_const.mul (hv_cont.log fun _ _ ↦ (Real.exp_pos _).ne')
    have hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x := fun x hx ↦ by
      rw [hu_eq]
      have hlog : ContDiffAt ℝ 2 (Real.log ∘ v) x :=
        (Real.contDiffAt_log.mpr (Real.exp_pos _).ne').comp x (hv_cd x hx)
      exact contDiffAt_const.mul hlog
    refine ⟨hu_cont, hu_cd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 : lam ^ 2 * Real.exp (-lam * u x) * ((1 - ‖∇ u x‖ ^ 2) + (1 / lam) * Δ u x) = 0 := by
        rw [← laplacian_exp_neg_mul (hu_cd x hx) hlam]; exact hv_pde x hx
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hlam) (Real.exp_pos _).ne')
    · have h2 : -lam * u x = 0 := Real.exp_injective (by simpa using hv_bdry x hx)
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hlam)
  · rintro ⟨hu_cont, hu_cd, hu_pde, hu_bdry⟩
    refine ⟨Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu_cont),
      fun x hx ↦ Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (hu_cd x hx)),
      fun x hx ↦ by rw [laplacian_exp_neg_mul (hu_cd x hx) hlam, hu_pde x hx, mul_zero],
      fun x hx ↦ by simp [hu_bdry x hx]⟩

/-- Equivalence between `IsViscousEikonalSolution Ω lam (heatDistApprox lam v)` and
`IsScreenedPoissonSolution Ω lam v` when $\Omega$ is open, $\lambda \neq 0$, and $v > 0$ on
$\overline{\Omega}$. -/
theorem isViscousEikonalSolution_heatDistApprox_iff {Ω : Set E} (hΩ_open : IsOpen Ω) {lam : ℝ}
    (hlam : lam ≠ 0) {v : E → ℝ} (hv_pos : ∀ x ∈ closure Ω, 0 < v x) :
    IsViscousEikonalSolution Ω lam (heatDistApprox lam v) ↔ IsScreenedPoissonSolution Ω lam v := by
  rw [← isScreenedPoissonSolution_exp_iff hlam]
  set w : E → ℝ := fun x ↦ Real.exp (-lam * heatDistApprox lam v x)
  have heq : EqOn w v (closure Ω) := fun x hx ↦ by
    have hmul : -lam * (-(1 / lam) * Real.log (v x)) = Real.log (v x) := by field_simp
    simp only [w, heatDistApprox_apply, hmul, Real.exp_log (hv_pos x hx)]
  have hev : ∀ x ∈ Ω, w =ᶠ[𝓝 x] v := fun x hx ↦
    Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ heq (subset_closure hy)
  refine ⟨fun ⟨hc, hcd, hpde, hbd⟩ ↦ ⟨hc.congr heq.symm,
    fun x hx ↦ (hcd x hx).congr_of_eventuallyEq (hev x hx).symm,
    fun x hx ↦ ?_, fun x hx ↦ (heq (frontier_subset_closure hx)).symm.trans (hbd x hx)⟩,
    fun ⟨hc, hcd, hpde, hbd⟩ ↦ ⟨hc.congr heq,
    fun x hx ↦ (hcd x hx).congr_of_eventuallyEq (hev x hx),
    fun x hx ↦ ?_, fun x hx ↦ (heq (frontier_subset_closure hx)).trans (hbd x hx)⟩⟩
  · rw [← (laplacian_congr_nhds (hev x hx)).eq_of_nhds, ← heq (subset_closure hx)]; exact hpde x hx
  · rw [(laplacian_congr_nhds (hev x hx)).eq_of_nhds, heq (subset_closure hx)]; exact hpde x hx

/-- At every point $x \in \Omega$ of a bounded open set $\Omega \subseteq E$ (`[Nontrivial E]`)
where $y \mapsto \mathrm{dist}(y, \partial\Omega)$ is differentiable,
$\|\nabla \mathrm{dist}(\cdot, \partial\Omega)(x)\| = 1$. -/
theorem norm_gradient_infDist_frontier_eq_one [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω)
    (hdiff : DifferentiableAt ℝ (fun y ↦ Metric.infDist y (frontier Ω)) x) :
    ‖∇ (fun y ↦ Metric.infDist y (frontier Ω)) x‖ = 1 := by
  let d : E → ℝ := fun y ↦ Metric.infDist y (frontier Ω)
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded ⟨x, hx⟩ hΩ_bdd
  have hfr_comp :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hdx_pos : 0 < d x := infDist_frontier_pos_of_isOpen hΩ_open hΩ_bdd hx
  refine le_antisymm ?_ ?_
  · rw [← (toDual ℝ E).norm_map (∇ d x), toDual_gradient]
    exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (Metric.lipschitz_infDist_pt (frontier Ω))
  · obtain ⟨p, hp_fr, hp_dist⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne x
    have hpx_norm : ‖p - x‖ = d x := by rw [← dist_eq_norm, dist_comm, ← hp_dist]
    let u : E := (d x)⁻¹ • (p - x)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdx_pos), hpx_norm,
        inv_mul_cancel₀ hdx_pos.ne']
    have hray_eq : ∀ t ∈ Icc (0 : ℝ) (d x), d (x + t • u) = d x - t := fun t ht ↦ by
      have hxp_t : dist (x + t • u) p = d x - t := by
        have hsub : x + t • u - p = -((1 - t * (d x)⁻¹) • (p - x)) := by
          simp only [u, smul_smul]; module
        have h1 : 0 ≤ 1 - t * (d x)⁻¹ := sub_nonneg.mpr ((div_le_one hdx_pos).mpr ht.2)
        rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, hpx_norm]
        field_simp
      refine le_antisymm ((Metric.infDist_le_dist_of_mem hp_fr).trans_eq hxp_t) ?_
      have hdist_tu : dist x (x + t • u) = t := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1, hu_norm, mul_one]
      have htri : d x ≤ d (x + t • u) + dist x (x + t • u) := Metric.infDist_le_infDist_add_dist
      linarith
    have hd1 : HasDerivWithinAt (fun t : ℝ ↦ d (x + t • u)) ⟪∇ d x, u⟫ (Icc 0 (d x)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
      have hgrad0 : HasFDerivAt d (toDual ℝ E (∇ d x)) (x + (0 : ℝ) • u) := by
        simpa using hdiff.hasGradientAt.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ d (x + t • u)) ((toDual ℝ E (∇ d x)) u) 0 := by
        change HasDerivAt (d ∘ fun t : ℝ ↦ x + t • u) ((toDual ℝ E (∇ d x)) u) 0
        exact hgrad0.comp_hasDerivAt (0 : ℝ) h1
      rw [toDual_apply_apply] at h2; exact h2.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t : ℝ ↦ d (x + t • u)) (-1) (Icc 0 (d x)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ d x - t) (-1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (d x)
      exact hlin.hasDerivWithinAt.congr hray_eq (by simp)
    have hinner : ⟪∇ d x, u⟫ = -1 :=
      (uniqueDiffOn_Icc hdx_pos 0 (left_mem_Icc.mpr hdx_pos.le)).eq_deriv _ hd1 hd2
    have hcs := abs_real_inner_le_norm (∇ d x) u
    rw [hinner, abs_neg, abs_one, hu_norm, mul_one] at hcs; exact hcs

/-- On any open subset $U \subseteq \Omega$ where $y \mapsto \mathrm{dist}(y, \partial\Omega)$ is
differentiable, the boundary distance satisfies `EuclideanGeometry.IsEikonalOn`. -/
theorem isEikonalOn_infDist_frontier [Nontrivial E] {Ω U : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hdiff : DifferentiableOn ℝ (fun y ↦ Metric.infDist y (frontier Ω)) U) :
    EuclideanGeometry.IsEikonalOn (fun y ↦ Metric.infDist y (frontier Ω)) U :=
  EuclideanGeometry.isEikonalOn_iff.mpr
    ⟨hdiff, fun _ hx ↦ norm_gradient_infDist_frontier_eq_one hΩ_open hΩ_bdd (hU_sub hx)
      (hdiff.differentiableAt (hU_open.mem_nhds hx))⟩

private lemma exists_finset_unit_inner_ge [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E, F.Nonempty ∧ (∀ ξ ∈ F, ‖ξ‖ = 1) ∧ ∀ z : E, ∃ ξ ∈ F, (1 - ε) * ‖z‖ ≤ ⟪ξ, z⟫ := by
  classical
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e₀ : E := ‖u‖⁻¹ • u
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hu]
  obtain ⟨t, ht_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun ξ : Metric.sphere (0 : E) 1 ↦ Metric.ball (ξ : E) ε) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self hε⟩)
  let F : Finset E := insert e₀ (t.image Subtype.val)
  refine ⟨F, Finset.insert_nonempty e₀ _, fun ξ hξ ↦ ?_, fun z ↦ ?_⟩
  · rcases Finset.mem_insert.mp hξ with rfl | hξt
    · exact he₀
    · rcases Finset.mem_image.mp hξt with ⟨w, _, rfl⟩; simp
  · by_cases hz : z = 0
    · exact ⟨e₀, Finset.mem_insert_self e₀ _, by simp [hz]⟩
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let y : E := ‖z‖⁻¹ • z
      have hyS : y ∈ Metric.sphere (0 : E) 1 := by simp [y, norm_smul, hz]
      obtain ⟨ξ, hξt, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hyS)
      have hξ1 : ‖(ξ : E)‖ = 1 := by simp
      have hdist : ‖(ξ : E) - y‖ < ε := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy_ball
      have hinner_y : 1 - ε ≤ ⟪(ξ : E), y⟫ := by
        have h1 : 1 - ⟪(ξ : E), y⟫ = ⟪(ξ : E), (ξ : E) - y⟫ := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, hξ1, one_pow]
        have h2 : ⟪(ξ : E), (ξ : E) - y⟫ ≤ ε :=
          (real_inner_le_norm (ξ : E) ((ξ : E) - y)).trans (by rw [hξ1, one_mul]; exact hdist.le)
        linarith
      refine ⟨(ξ : E), Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hξt), ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hinner_y hz_pos.le
      have hscale : ⟪(ξ : E), y⟫ * ‖z‖ = ⟪(ξ : E), z⟫ := by
        simp only [y, real_inner_smul_right]; field_simp
      linarith

/-- Non-asymptotic lower Varadhan bound on an interior ball $B(x_0, r) \subseteq \Omega$. -/
theorem le_heatDistApprox_of_ball_subset [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃v : E → ℝ⦄,
      IsScreenedPoissonSolution Ω lam v → ∀ ⦃x₀ : E⦄ ⦃r : ℝ⦄, 0 < r →
      Metric.ball x₀ r ⊆ Ω → (1 - ε) * r - Real.log N / lam ≤ heatDistApprox lam v x₀ := by
  obtain ⟨F, hF_ne, hF_unit, hF_cov⟩ := exists_finset_unit_inner_ge (E := E) hε
  refine ⟨F.card, Finset.one_le_card.mpr hF_ne, fun lam hlam v hv x₀ r hr hball ↦ ?_⟩
  let term : E → E → ℝ := fun ξ y ↦ Real.exp (⟪lam • ξ, y⟫ + (-lam * ⟪ξ, x₀⟫ - lam * (1 - ε) * r))
  let Φ : E → ℝ := fun y ↦ ∑ ξ ∈ F, term ξ y
  have hterm_cd : ∀ ξ : E, ContDiff ℝ 2 (term ξ) := fun ξ ↦
    Real.contDiff_exp.comp ((toDual ℝ E (lam • ξ)).contDiff.add contDiff_const)
  have hΦ_cd : ContDiff ℝ 2 Φ := ContDiff.sum fun ξ _ ↦ hterm_cd ξ
  have hΔΦ : ∀ y ∈ Metric.ball x₀ r, 0 ≤ -Δ Φ y + lam ^ 2 * Φ y := fun y _ ↦ by
    have hsum_lap : ∀ s : Finset E, (∀ ξ ∈ s, ‖ξ‖ = 1) →
        Δ (fun z ↦ ∑ ξ ∈ s, term ξ z) y = lam ^ 2 * ∑ ξ ∈ s, term ξ y := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        have ha1 : ‖a‖ = 1 := hs a (Finset.mem_cons_self a t)
        have hsum_eq : (fun z ↦ ∑ ξ ∈ Finset.cons a t hat, term ξ z) =
            term a + fun z ↦ ∑ ξ ∈ t, term ξ z := by ext z; simp [Finset.sum_cons]
        rw [hsum_eq, (hterm_cd a).contDiffAt.laplacian_add
          (ContDiff.sum fun ξ _ ↦ hterm_cd ξ).contDiffAt,
          ih (fun ξ hξ ↦ hs ξ (Finset.mem_cons_of_mem hξ))]
        have hlap_a := laplacian_exp_inner_add (lam • a) (-lam * ⟪a, x₀⟫ - lam * (1 - ε) * r) y
        have hnorm_a : ‖lam • a‖ ^ 2 = lam ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, ha1, mul_one, sq_abs]
        change Δ (fun z ↦ Real.exp (⟪lam • a, z⟫ + (-lam * ⟪a, x₀⟫ - lam * (1 - ε) * r))) y +
          _ = _
        rw [hlap_a, hnorm_a, Finset.sum_cons]; ring
    change 0 ≤ -Δ (fun z ↦ ∑ ξ ∈ F, term ξ z) y + lam ^ 2 * ∑ ξ ∈ F, term ξ y
    rw [hsum_lap F hF_unit]; linarith
  have hcl_sub : closure (Metric.ball x₀ r) ⊆ closure Ω := closure_mono hball
  have hbdry : ∀ y ∈ frontier (Metric.ball x₀ r), v y ≤ Φ y := fun y hy ↦ by
    have hv_le1 :=
      (hv.pos_and_le_one hΩ_open hΩ_bdd hlam.ne' (hcl_sub (frontier_subset_closure hy))).2
    have hy_sph : ‖y - x₀‖ = r := by
      rwa [frontier_ball x₀ hr.ne', Metric.mem_sphere, dist_eq_norm] at hy
    obtain ⟨ξ₀, hξ₀F, hξ₀_in⟩ := hF_cov (y - x₀)
    have hexp_ge1 : 1 ≤ term ξ₀ y := by
      refine Real.one_le_exp ?_
      have hsub_in : ⟪ξ₀, y⟫ - ⟪ξ₀, x₀⟫ = ⟪ξ₀, y - x₀⟫ := (inner_sub_right ξ₀ y x₀).symm
      rw [real_inner_smul_left]; rw [hy_sph] at hξ₀_in; nlinarith
    exact hv_le1.trans (hexp_ge1.trans
      (Finset.single_le_sum (f := fun ξ ↦ term ξ y) (fun _ _ ↦ (Real.exp_pos _).le) hξ₀F))
  have hx₀_cl : x₀ ∈ closure (Metric.ball x₀ r) := subset_closure (Metric.mem_ball_self hr)
  have hv_le_Φ : v x₀ ≤ Φ x₀ :=
    le_closure_of_screenedPoisson_sub_super Metric.isOpen_ball Metric.isBounded_ball hlam.ne'
      (hv.1.mono hcl_sub) hΦ_cd.continuous.continuousOn
      (fun y hy ↦ hv.2.1 y (hball hy)) (fun _ _ ↦ hΦ_cd.contDiffAt)
      (fun y hy ↦ (hv.2.2.1 y (hball hy)).le) hΔΦ hbdry x₀ hx₀_cl
  have hΦ_x₀ : Φ x₀ = (F.card : ℝ) * Real.exp (-lam * (1 - ε) * r) := by
    have hterm0 : ∀ ξ ∈ F, term ξ x₀ = Real.exp (-lam * (1 - ε) * r) := fun ξ _ ↦ by
      simp only [term, real_inner_smul_left]; congr 1; ring
    simp [Φ, Finset.sum_congr rfl hterm0]
  have hv_pos := (hv.pos_and_le_one hΩ_open hΩ_bdd hlam.ne' (hcl_sub hx₀_cl)).1
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF_ne)
  have hlog_le : Real.log (v x₀) ≤ Real.log (F.card : ℝ) + (-lam * (1 - ε) * r) :=
    (Real.log_le_log hv_pos hv_le_Φ).trans_eq
      (by rw [hΦ_x₀, Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
  rw [heatDistApprox_apply, div_eq_mul_inv, one_div]
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlam.le)
  have hrhs : lam⁻¹ * (Real.log (F.card : ℝ) + -lam * (1 - ε) * r) =
      Real.log (F.card : ℝ) * lam⁻¹ - (1 - ε) * r := by field_simp; ring
  linarith

/-- Uniform-in-$x$ lower Varadhan bound across all $x \in \overline{\Omega}$. -/
theorem exists_nat_pos_le_heatDistApprox_closure [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃v : E → ℝ⦄,
      IsScreenedPoissonSolution Ω lam v → ∀ x ∈ closure Ω,
      (1 - ε) * Metric.infDist x (frontier Ω) - Real.log N / lam ≤ heatDistApprox lam v x := by
  obtain ⟨N, hN1, hN_ball⟩ := le_heatDistApprox_of_ball_subset hΩ_open hΩ_bdd hε
  refine ⟨N, hN1, fun lam hlam v hv x hx ↦ ?_⟩
  by_cases hx_fr : x ∈ frontier Ω
  · have hdiv : 0 ≤ Real.log (N : ℝ) / lam :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) hlam.le
    simp only [heatDistApprox_apply, hv.2.2.2 x hx_fr, Real.log_one, mul_zero,
      Metric.infDist_zero_of_mem hx_fr]; linarith
  · have hx_in : x ∈ Ω := mem_of_mem_closure_of_notMem_frontier hΩ_open hx hx_fr
    exact hN_ball hlam hv (infDist_frontier_pos_of_isOpen hΩ_open hΩ_bdd hx_in)
      (ball_infDist_frontier_subset_of_isOpen hΩ_open hx_in)

private lemma radial_barrier_deriv_and_laplacian {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    let F : ℝ → ℝ := fun s ↦ (δ / s) ^ k * Real.exp (-lam * (s - δ))
    ContDiffAt ℝ 2 F r ∧ lam ^ 2 * F r ≤ deriv (deriv F) r + (k : ℝ) * deriv F r / r := by
  intro F
  refine ⟨((contDiffAt_const.div contDiffAt_id hr.ne').pow k).mul
    (Real.contDiff_exp.contDiffAt.comp r
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))), ?_⟩
  have hF_d1 : ∀ {s : ℝ}, s ≠ 0 → HasDerivAt F (F s * (-(k : ℝ) / s - lam)) s := fun {s} hs ↦ by
    have hdiv : HasDerivAt (fun t ↦ δ / t) (-δ / s ^ 2) s := by
      convert (hasDerivAt_const s δ).div (hasDerivAt_id s) hs using 1
      · ext t; rfl
      · simp only [id_eq]; ring
    have hexp : HasDerivAt (fun t ↦ Real.exp (-lam * (t - δ)))
        (Real.exp (-lam * (s - δ)) * (-lam)) s := by
      simpa using (((hasDerivAt_id' s).sub_const δ).const_mul (-lam)).exp
    convert (hdiv.fun_pow k).mul hexp using 1
    rcases k with _ | m
    · simp [F]
    · simp only [F, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have hderiv_ev : deriv F =ᶠ[𝓝 r] fun s ↦ F s * (-(k : ℝ) / s - lam) := by
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs using (hF_d1 hs).deriv
  have hrat : HasDerivAt (fun s ↦ -(k : ℝ) / s - lam) ((k : ℝ) / r ^ 2) r := by
    convert (((hasDerivAt_inv hr.ne').const_mul (-(k : ℝ))).sub_const lam) using 1
    · ext s; ring
    · ring
  have hF_d2 := (hF_d1 hr.ne').fun_mul hrat
  have hFr_pos : 0 < F r := mul_pos (pow_pos (div_pos hδ hr) k) (Real.exp_pos _)
  have halg : deriv (deriv F) r + (k : ℝ) * deriv F r / r =
      lam ^ 2 * F r + F r * ((k : ℝ) * lam / r + (k : ℝ) / r ^ 2) := by
    rw [hderiv_ev.deriv_eq, hF_d2.deriv, (hF_d1 hr.ne').deriv]; field_simp; ring
  linarith [show 0 ≤ F r * ((k : ℝ) * lam / r + (k : ℝ) / r ^ 2) by positivity]

/-- Non-asymptotic upper Varadhan bound under `HasUniformExteriorSphere Ω δ`. -/
theorem heatDistApprox_le_of_hasUniformExteriorSphere [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ}
    (hsph : HasUniformExteriorSphere Ω δ) {lam : ℝ} (hlam : 0 < lam) {v : E → ℝ}
    (hv : IsScreenedPoissonSolution Ω lam v) {x : E} (hx : x ∈ closure Ω) :
    heatDistApprox lam v x ≤ Metric.infDist x (frontier Ω) +
      ((Module.finrank ℝ E - 1 : ℝ) / lam) * Real.log (1 + Metric.infDist x (frontier Ω) / δ) := by
  have hδ : 0 < δ := hsph.1
  by_cases hx_fr : x ∈ frontier Ω
  · simp [hv.2.2.2 x hx_fr, Metric.infDist_zero_of_mem hx_fr]
  · have hx_in : x ∈ Ω := mem_of_mem_closure_of_notMem_frontier hΩ_open hx hx_fr
    have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded ⟨x, hx_in⟩ hΩ_bdd
    have hfr_comp := hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
    obtain ⟨p, hp_fr, hp_dist⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne x
    obtain ⟨z, hpz_norm, hdisj⟩ := hsph.2 p hp_fr
    have hyz_ge_δ : ∀ y ∈ closure Ω, δ ≤ ‖y - z‖ := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      have hy_ball : y ∈ Metric.ball z δ := by rwa [Metric.mem_ball, dist_eq_norm]
      obtain ⟨w, hw_b, hw_Ω⟩ := mem_closure_iff.mp hy (Metric.ball z δ) Metric.isOpen_ball hy_ball
      exact Set.disjoint_left.mp hdisj hw_b hw_Ω
    let k : ℕ := Module.finrank ℝ E - 1
    have hk_cast : (k : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (Module.finrank_pos (R := ℝ) (M := E))
    let F : ℝ → ℝ := fun s ↦ (δ / s) ^ k * Real.exp (-lam * (s - δ))
    let g : E → ℝ := fun y ↦ F ‖y - z‖
    have hyz_ne : ∀ y ∈ closure Ω, y - z ≠ 0 := fun y hy ↦
      norm_pos_iff.mp (hδ.trans_le (hyz_ge_δ y hy))
    have hnorm_cont : ContinuousOn (fun y : E ↦ ‖y - z‖) (closure Ω) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    have hg_cont : ContinuousOn g (closure Ω) :=
      ((continuousOn_const.div hnorm_cont fun y hy ↦ (hδ.trans_le (hyz_ge_δ y hy)).ne').pow k).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hnorm_cont.sub continuousOn_const)))
    have hg_cd : ∀ y ∈ Ω, ContDiffAt ℝ 2 g y := fun y hy ↦
      (radial_barrier_deriv_and_laplacian hδ hlam k
        (hδ.trans_le (hyz_ge_δ y (subset_closure hy)))).1.comp y
        ((contDiffAt_norm ℝ (hyz_ne y (subset_closure hy))).comp y
          (contDiffAt_id.sub contDiffAt_const))
    have hg_sub : ∀ y ∈ Ω, -Δ g y + lam ^ 2 * g y ≤ 0 := fun y hy ↦ by
      have hy_cl : y ∈ closure Ω := subset_closure hy
      have hrad := radial_barrier_deriv_and_laplacian hδ hlam k (hδ.trans_le (hyz_ge_δ y hy_cl))
      have hshift : g = fun w : E ↦ (fun u : E ↦ F ‖u‖) (w + -z) := by
        ext w; simp [g, sub_eq_add_neg]
      have hlap_shift : Δ g y = Δ (fun u : E ↦ F ‖u‖) (y - z) := by
        rw [hshift, congrFun (TauCeti.laplacian_comp_add_right (fun u : E ↦ F ‖u‖) (-z)) y,
          sub_eq_add_neg]
      rw [hlap_shift, ContDiffAt.laplacian_comp_norm hrad.1 (hyz_ne y hy_cl), ← hk_cast]
      linarith [hrad.2]
    have hg_bdry : ∀ y ∈ frontier Ω, g y ≤ v y := fun y hy ↦ by
      rw [hv.2.2.2 y hy]
      have hr_ge : δ ≤ ‖y - z‖ := hyz_ge_δ y (frontier_subset_closure hy)
      have hr_pos : 0 < ‖y - z‖ := hδ.trans_le hr_ge
      have hpow_le : (δ / ‖y - z‖) ^ k ≤ 1 :=
        pow_le_one₀ (div_nonneg hδ.le hr_pos.le) ((div_le_one hr_pos).mpr hr_ge)
      have hexp_le : Real.exp (-lam * (‖y - z‖ - δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc g y ≤ 1 * 1 := mul_le_mul hpow_le hexp_le (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    have hgx_le_vx : g x ≤ v x :=
      le_closure_of_screenedPoisson_sub_super hΩ_open hΩ_bdd hlam.ne' hg_cont hv.1 hg_cd hv.2.1
        hg_sub (fun y hy ↦ (hv.2.2.1 y hy).ge) hg_bdry x hx
    set d : ℝ := Metric.infDist x (frontier Ω)
    have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
    have hxz_le : ‖x - z‖ ≤ d + δ := by
      calc ‖x - z‖ ≤ ‖x - p‖ + ‖p - z‖ := by
            simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub x p z
        _ = d + δ := by rw [← dist_eq_norm, hp_dist, hpz_norm]
    have hFd_le_vx : F (d + δ) ≤ v x := (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hδ.le (hδ.trans_le (hyz_ge_δ x hx)) hxz_le) k)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)).trans hgx_le_vx
    have hlog_ge := Real.log_le_log
      (mul_pos (pow_pos (div_pos hδ (by linarith)) k) (Real.exp_pos _)) hFd_le_vx
    have hlog_Fd : Real.log (F (d + δ)) = -(k : ℝ) * Real.log (1 + d / δ) - lam * d := by
      have hpos1 : 0 < 1 + d / δ := by positivity
      simp only [F, add_sub_cancel_right, show δ / (d + δ) = (1 + d / δ)⁻¹ by field_simp; ring,
        inv_pow]
      rw [Real.log_mul (inv_ne_zero (pow_ne_zero k hpos1.ne')) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_pow, Real.log_exp]; ring
    rw [heatDistApprox_apply, ← hk_cast]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hlam.le)
    rw [hlog_Fd] at hmul
    linarith [show lam⁻¹ * (-(k : ℝ) * Real.log (1 + d / δ) - lam * d) =
      -(((k : ℝ) / lam) * Real.log (1 + d / δ)) - d by field_simp,
      show -(1 / lam) * Real.log (v x) = -(lam⁻¹ * Real.log (v x)) by ring]

/-- **Varadhan's uniform asymptotic formula**: under `HasUniformExteriorSphere Ω δ`,
$-\frac{1}{\lambda}\log v_\lambda$ converges uniformly on $\overline{\Omega}$ to
$\mathrm{dist}(\cdot, \partial\Omega)$ as $\lambda \to \infty$. -/
theorem tendstoUniformlyOn_heatDistApprox_closure [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hsph : HasUniformExteriorSphere Ω δ)
    {v : ℝ → E → ℝ} (hv : ∀ lam > 0, IsScreenedPoissonSolution Ω lam (v lam)) :
    TendstoUniformlyOn (fun lam x ↦ heatDistApprox lam (v lam) x)
      (fun x ↦ Metric.infDist x (frontier Ω)) atTop (closure Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · rw [closure_empty]; exact tendstoUniformlyOn_empty
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨p₀, hp₀_fr⟩ := frontier_nonempty_of_isBounded hΩ_ne hΩ_bdd
    obtain ⟨B, hB_pos, hB_norm⟩ := hΩ_bdd.closure.exists_pos_norm_le
    let D : ℝ := B + ‖p₀‖
    have hD_pos : 0 < D := by positivity
    have hd_le_D : ∀ x ∈ closure Ω, Metric.infDist x (frontier Ω) ≤ D := fun x hx ↦
      (Metric.infDist_le_dist_of_mem hp₀_fr).trans <|
        (dist_eq_norm x p₀).trans_le ((norm_sub_le x p₀).trans (add_le_add_left (hB_norm x hx) _))
    let ε : ℝ := η / (2 * D)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N, _, hN_low⟩ := exists_nat_pos_le_heatDistApprox_closure hΩ_open hΩ_bdd hε_pos
    let C_up : ℝ := (Module.finrank ℝ E - 1 : ℝ) * Real.log (1 + D / δ)
    have hN_ev : ∀ᶠ lam : ℝ in atTop, Real.log N / lam < η / 2 :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (half_pos hη))
    have hCup_ev : ∀ᶠ lam : ℝ in atTop, C_up / lam < η :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hη)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN_ev, hCup_ev] with lam hlam hNt hCt x hx
    have hlow := hN_low hlam (hv lam hlam) x hx
    have hup := heatDistApprox_le_of_hasUniformExteriorSphere hΩ_open hΩ_bdd hsph hlam
      (hv lam hlam) hx
    have hdx_nonneg : 0 ≤ Metric.infDist x (frontier Ω) := Metric.infDist_nonneg
    have hdx_le : Metric.infDist x (frontier Ω) ≤ D := hd_le_D x hx
    have hε_term : ε * Metric.infDist x (frontier Ω) ≤ η / 2 := by
      calc ε * Metric.infDist x (frontier Ω) ≤ ε * D := mul_le_mul_of_nonneg_left hdx_le hε_pos.le
        _ = η / 2 := by simp only [ε]; field_simp
    have hdim_nonneg : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)))
    have hlog_mono : Real.log (1 + Metric.infDist x (frontier Ω) / δ) ≤ Real.log (1 + D / δ) :=
      Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hdx_nonneg hsph.1.le))
        (add_le_add_right (div_le_div_of_nonneg_right hdx_le hsph.1.le) 1)
    have hle_Cup : ((Module.finrank ℝ E - 1 : ℝ) / lam) *
        Real.log (1 + Metric.infDist x (frontier Ω) / δ) ≤ C_up / lam := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_mono hdim_nonneg) hlam.le
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Pointwise Varadhan asymptotic formula for $x \in \overline{\Omega}$. -/
theorem tendsto_heatDistApprox [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} (hsph : HasUniformExteriorSphere Ω δ)
    {v : ℝ → E → ℝ} (hv : ∀ lam > 0, IsScreenedPoissonSolution Ω lam (v lam)) {x : E}
    (hx : x ∈ closure Ω) :
    Tendsto (fun lam ↦ heatDistApprox lam (v lam) x) atTop (𝓝 (Metric.infDist x (frontier Ω))) :=
  (tendstoUniformlyOn_heatDistApprox_closure hΩ_open hΩ_bdd hsph hv).tendsto_at hx

private lemma hasDerivAt_laplacian_slice {V : ℝ × E → ℝ} {lam : ℝ} {x : E}
    (hV : ContDiffAt ℝ 3 V (lam, x)) :
    HasDerivAt (fun t ↦ Δ (fun y ↦ V (t, y)) x)
      (Δ (fun y ↦ deriv (fun t ↦ V (t, y)) lam) x) lam := by
  let G : ℝ × E → E →L[ℝ] ℝ := fun p ↦ spatialFDeriv (𝕜 := ℝ) V p.2 p.1
  have hG_cd : ContDiffAt ℝ 2 G (lam, x) :=
    ((hV.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ spatialFDeriv_def (𝕜 := ℝ) V p.2 p.1)
  have hV_nhds : ∀ᶠ p in 𝓝 (lam, x), ContDiffAt ℝ 3 V p := hV.eventually (by simp)
  have hG_nhds : ∀ᶠ p in 𝓝 (lam, x), ContDiffAt ℝ 2 G p := hG_cd.eventually (by simp)
  have hslice1 : ∀ᶠ p in 𝓝 (lam, x), G p = fderiv ℝ (fun z ↦ V (p.1, z)) p.2 :=
    hV_nhds.mono fun _ hp ↦ (fderiv_timeSlice (hp.differentiableAt (by norm_num))).symm
  have hspatialG : spatialFDeriv (𝕜 := ℝ) G x =ᶠ[𝓝 lam]
      fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ V (t, z))) x := by
    rcases mem_nhds_prod_iff.mp hslice1 with ⟨A, hA, B, hB, hAB⟩
    have h1 : ∀ᶠ t in 𝓝 lam, DifferentiableAt ℝ G (t, x) :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (hG_nhds.mono fun _ hp ↦ hp.differentiableAt (by norm_num))
    filter_upwards [h1, hA] with t hGt ht
    have hGz : (fun z ↦ G (t, z)) =ᶠ[𝓝 x] fderiv ℝ (fun w ↦ V (t, w)) :=
      Filter.eventuallyEq_of_mem hB fun z hz ↦ hAB (mk_mem_prod ht hz)
    rw [← fderiv_timeSlice hGt, hGz.fderiv_eq]
  have htimeG : timeFDeriv G lam =ᶠ[𝓝 x] fderiv ℝ (fun z ↦ deriv (fun t ↦ V (t, z)) lam) := by
    have hx_nhds : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 3 V (lam, z) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hV_nhds
    have hcurveG := (hG_cd.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv
    have hcurveV :=
      (hV.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).deriv_parameterCurve_eventuallyEq_timeFDeriv
    filter_upwards [hx_nhds, hcurveG.symm, hcurveV.symm.fderiv (𝕜 := ℝ)] with z hVz hGz_eq hVz_fd
    have hsp := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (F := V) (t := lam) (x := z)
      (hVz.of_le (by norm_num [minSmoothness_of_isRCLikeNormedField]))
    rw [hGz_eq, hsp.deriv, hVz_fd]
  have hderiv_G := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (F := G) (t := lam) (x := x)
    (hG_cd.of_le (by norm_num [minSmoothness_of_isRCLikeNormedField]))
  rw [htimeG.fderiv_eq] at hderiv_G
  have htrace := (TauCeti.traceL (E := E) (F := ℝ)).hasFDerivAt.comp_hasDerivAt lam
    (hderiv_G.congr_of_eventuallyEq hspatialG.symm)
  simpa only [Function.comp_def, ← TauCeti.laplacian_eq_traceL] using htrace

/-- First $\lambda$-differentiated screened Poisson PDE. -/
theorem deriv_screenedPoisson_pde_and_frontier {I : Set ℝ} {Ω : Set E} (hI : IsOpen I)
    {lam : ℝ} (hlam : lam ∈ I) (hΩ : IsOpen Ω) {V : ℝ × E → ℝ} (hV : ContDiffOn ℝ 3 V (I ×ˢ Ω))
    (hpde : ∀ t ∈ I, ∀ x ∈ Ω, -Δ (fun y ↦ V (t, y)) x + t ^ 2 * V (t, x) = 0)
    (hbdry : ∀ t ∈ I, ∀ x ∈ frontier Ω, V (t, x) = 1) :
    let dv : E → ℝ := fun x ↦ deriv (fun t ↦ V (t, x)) lam
    (∀ x ∈ Ω, -Δ dv x + lam ^ 2 * dv x + 2 * lam * V (lam, x) = 0) ∧
      (∀ x ∈ frontier Ω, dv x = 0) := by
  intro dv
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hV_at := (hV (lam, x) ⟨hlam, hx⟩).contDiffAt ((hI.prod hΩ).mem_nhds ⟨hlam, hx⟩)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * lam) lam := by simpa using hasDerivAt_pow 2 lam
    have hlhs_d : HasDerivAt (fun t ↦ -Δ (fun y ↦ V (t, y)) x + t ^ 2 * V (t, x))
        (-Δ dv x + (2 * lam * V (lam, x) + lam ^ 2 * dv x)) lam :=
      (hasDerivAt_laplacian_slice hV_at).neg.add
        (hsq.mul (differentiableAt_slice_fst hV_at (by norm_num)).hasDerivAt)
    have hlhs_zero : (fun t ↦ -Δ (fun y ↦ V (t, y)) x + t ^ 2 * V (t, x)) =ᶠ[𝓝 lam] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hlam) fun t ht ↦ hpde t ht x hx
    linarith [show -Δ dv x + (2 * lam * V (lam, x) + lam ^ 2 * dv x) = 0 by
      rw [← hlhs_d.deriv, hlhs_zero.deriv_eq, deriv_const]]
  · have hconst : (fun t ↦ V (t, x)) =ᶠ[𝓝 lam] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hlam) fun t ht ↦ hbdry t ht x hx
    change deriv (fun t ↦ V (t, x)) lam = 0; rw [hconst.deriv_eq, deriv_const]

/-- Second $\lambda$-differentiated screened Poisson PDE (`distConv4arXiv.tex`, line 241). -/
theorem iteratedDeriv_two_screenedPoisson_pde_and_frontier {I : Set ℝ} {Ω : Set E} (hI : IsOpen I)
    {lam : ℝ} (hlam : lam ∈ I) (hΩ : IsOpen Ω) {V : ℝ × E → ℝ} (hV : ContDiffOn ℝ 4 V (I ×ˢ Ω))
    (hpde : ∀ t ∈ I, ∀ x ∈ Ω, -Δ (fun y ↦ V (t, y)) x + t ^ 2 * V (t, x) = 0)
    (hbdry : ∀ t ∈ I, ∀ x ∈ frontier Ω, V (t, x) = 1) :
    let dv : E → ℝ := fun x ↦ deriv (fun t ↦ V (t, x)) lam
    let ddv : E → ℝ := fun x ↦ iteratedDeriv 2 (fun t ↦ V (t, x)) lam
    (∀ x ∈ Ω, -Δ ddv x + lam ^ 2 * ddv x + 2 * V (lam, x) + 4 * lam * dv x = 0) ∧
      (∀ x ∈ frontier Ω, ddv x = 0) := by
  intro dv ddv
  let V₁ : ℝ × E → ℝ := fun p ↦ deriv (fun s ↦ V (s, p.2)) p.1
  have hV₁_eq_on : EqOn (fun p : ℝ × E ↦ fderiv ℝ V p (1, 0)) V₁ (I ×ˢ Ω) := fun p hp ↦ by
    have hp_cd := (hV p hp).contDiffAt ((hI.prod hΩ).mem_nhds hp)
    simpa [timeFDeriv_apply] using
      (hasDerivAt_parameterCurve (hp_cd.differentiableAt (by norm_num))).deriv.symm
  have hV₁_cd : ContDiffOn ℝ 3 V₁ (I ×ˢ Ω) := by
    refine ContDiffOn.congr (f := fun p : ℝ × E ↦ fderiv ℝ V p (1, 0))
      (fun p hp ↦ ?_) hV₁_eq_on.symm
    have hp_cd := (hV p hp).contDiffAt ((hI.prod hΩ).mem_nhds hp)
    exact ((hp_cd.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hV₁_at := (hV₁_cd (lam, x) ⟨hlam, hx⟩).contDiffAt ((hI.prod hΩ).mem_nhds ⟨hlam, hx⟩)
    have hV_at := (hV (lam, x) ⟨hlam, hx⟩).contDiffAt ((hI.prod hΩ).mem_nhds ⟨hlam, hx⟩)
    have hddv_eq : (fun y ↦ deriv (fun t ↦ V₁ (t, y)) lam) = ddv := by
      ext y; simp [V₁, ddv, iteratedDeriv_succ]
    have hlap_d : HasDerivAt (fun t ↦ Δ (fun y ↦ V₁ (t, y)) x) (Δ ddv x) lam :=
      hddv_eq ▸ hasDerivAt_laplacian_slice hV₁_at
    have hV₁t_d : HasDerivAt (fun t ↦ V₁ (t, x)) (ddv x) lam := by
      simpa [V₁, ddv, iteratedDeriv_succ, iteratedDeriv_zero] using
        (differentiableAt_slice_fst hV₁_at (by norm_num)).hasDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * lam) lam := by simpa using hasDerivAt_pow 2 lam
    have hterm1 : HasDerivAt (fun t ↦ t ^ 2 * V₁ (t, x))
        (2 * lam * dv x + lam ^ 2 * ddv x) lam := by convert hsq.mul hV₁t_d using 1
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 lam := by
      simpa using (hasDerivAt_id' lam).const_mul 2
    have hterm2 : HasDerivAt (fun t ↦ 2 * t * V (t, x)) (2 * V (lam, x) + 2 * lam * dv x) lam := by
      convert hlin.mul (differentiableAt_slice_fst hV_at (by norm_num)).hasDerivAt using 1
    have hlhs_d : HasDerivAt
        (fun t ↦ -Δ (fun y ↦ V₁ (t, y)) x + t ^ 2 * V₁ (t, x) + 2 * t * V (t, x))
        (-Δ ddv x + (2 * lam * dv x + lam ^ 2 * ddv x) + (2 * V (lam, x) + 2 * lam * dv x)) lam :=
      (hlap_d.neg.add hterm1).add hterm2
    have hlhs_zero :
        (fun t ↦ -Δ (fun y ↦ V₁ (t, y)) x + t ^ 2 * V₁ (t, x) + 2 * t * V (t, x)) =ᶠ[𝓝 lam]
          fun _ ↦ 0 := by
      filter_upwards [hI.mem_nhds hlam] with t ht
      exact (deriv_screenedPoisson_pde_and_frontier hI ht hΩ
        (hV.of_le (by norm_num)) hpde hbdry).1 x hx
    have h0 : -Δ ddv x + (2 * lam * dv x + lam ^ 2 * ddv x) +
        (2 * V (lam, x) + 2 * lam * dv x) = 0 := by
      rw [← hlhs_d.deriv, hlhs_zero.deriv_eq, deriv_const]
    linarith
  · have hconst : (fun t ↦ V (t, x)) =ᶠ[𝓝 lam] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hlam) fun t ht ↦ hbdry t ht x hx
    change iteratedDeriv 2 (fun t ↦ V (t, x)) lam = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one, hconst.deriv.deriv_eq]; simp
end FiniteDimensionalPDE

/-! ### 3. Green's log-derivative, Taylor extrapolations in $s = 1/\lambda$, and consistency -/

/-- Logarithmic $\lambda$-derivative of the boundary-integral representation
$v_\lambda(x) = \int_{\partial\Omega} K_\lambda(x, p)\,d\sigma(p) > 0$. -/
theorem neg_deriv_log_setIntegral_frontier {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ω : Set E} {σ : Measure E} {K : ℝ → E → E → ℝ} {v : ℝ → E → ℝ} {dv : E → ℝ} {lam : ℝ} {x : E}
    (hv_eq : v lam x = ∫ p in frontier Ω, K lam x p ∂σ) (hv_pos : 0 < v lam x)
    (hderiv : HasDerivAt (fun t ↦ ∫ p in frontier Ω, K t x p ∂σ) (dv x) lam) :
    -deriv (fun t ↦ Real.log (∫ p in frontier Ω, K t x p ∂σ)) lam = -dv x / v lam x ∧
      -deriv (fun t ↦ Real.log (∫ p in frontier Ω, K t x p ∂σ)) lam =
        diffDistApprox1 (v lam) dv x := by
  have hint_ne : (∫ p in frontier Ω, K lam x p ∂σ) ≠ 0 := by linarith
  have heq : -deriv (fun t ↦ Real.log (∫ p in frontier Ω, K t x p ∂σ)) lam = -dv x / v lam x := by
    rw [(hderiv.log hint_ne).deriv, ← hv_eq, neg_div]
  exact ⟨heq, heq⟩

private lemma hasDerivAt_neg_mul_log_inv {f : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) (hf_pos : 0 < f (1 / s))
    (hf : DifferentiableAt ℝ f (1 / s)) :
    HasDerivAt (fun r ↦ -r * Real.log (f (1 / r)))
      (-Real.log (f (1 / s)) + (1 / s) * deriv f (1 / s) / f (1 / s)) s := by
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / s) ^ 2) s := by
    convert hasDerivAt_inv hs using 1 <;> [ext r; ring]
    exact one_div r
  have hlog : HasDerivAt (fun r ↦ Real.log (f (1 / r)))
      (deriv f (1 / s) * -(1 / s) ^ 2 / f (1 / s)) s := (hf.hasDerivAt.comp s hinv).log hf_pos.ne'
  convert ((hasDerivAt_id' s).fun_neg).fun_mul hlog using 1
  have hne : f (1 / s) ≠ 0 := hf_pos.ne'
  field_simp

/-- Exact first-order Taylor identity in $s = 1/\lambda$ (`\label{eq:Taylor1}` =
`\label{eq:dist1}`). -/
theorem taylor1_neg_mul_log_inv_eq {f : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (hf_pos : 0 < f lam)
    (hf : DifferentiableAt ℝ f lam) :
    let u : ℝ → ℝ := fun s ↦ -s * Real.log (f (1 / s))
    u (1 / lam) - (1 / lam) * deriv u (1 / lam) = -deriv f lam / f lam := by
  intro u
  have hinv_eq : 1 / (1 / lam) = lam := one_div_one_div lam
  have hu_d := hasDerivAt_neg_mul_log_inv (one_div_ne_zero hlam)
    (by rwa [hinv_eq]) (by rwa [hinv_eq])
  change u (1 / lam) - (1 / lam) * deriv (fun r ↦ -r * Real.log (f (1 / r))) (1 / lam) = _
  rw [hu_d.deriv]; dsimp only [u]; rw [hinv_eq]
  have hne : f lam ≠ 0 := hf_pos.ne'
  field_simp; ring

/-- Exact second-order Taylor identity in $s = 1/\lambda$ (`\label{eq:Taylor2}` =
`\label{eq:dist2}`). -/
theorem taylor2_neg_mul_log_inv_eq {f : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (hf_pos : 0 < f lam)
    (hf : ContDiffAt ℝ 2 f lam) :
    let u : ℝ → ℝ := fun s ↦ -s * Real.log (f (1 / s))
    u (1 / lam) - (1 / lam) * deriv u (1 / lam) +
        ((1 / lam) ^ 2 / 2) * iteratedDeriv 2 u (1 / lam) =
      -deriv f lam / f lam -
        (lam / 2) * (iteratedDeriv 2 f lam / f lam - (deriv f lam / f lam) ^ 2) := by
  intro u
  set s₀ : ℝ := 1 / lam
  have hs₀ : s₀ ≠ 0 := one_div_ne_zero hlam
  have hinv_eq : 1 / s₀ = lam := one_div_one_div lam
  have hinv_cont : ContinuousAt (fun s : ℝ ↦ 1 / s) s₀ := by
    simpa [one_div] using continuousAt_inv₀ hs₀
  have hf_ev : ∀ᶠ t in 𝓝 lam, ContDiffAt ℝ 2 f t ∧ 0 < f t :=
    (hf.eventually (by simp)).and (hf.continuousAt.eventually (lt_mem_nhds hf_pos))
  let g : ℝ → ℝ := fun t ↦ -Real.log (f t) + t * deriv f t / f t
  have hderiv_u_ev : deriv u =ᶠ[𝓝 s₀] fun s ↦ g (1 / s) := by
    have hpull : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 f (1 / s) ∧ 0 < f (1 / s) := by
      rw [← hinv_eq] at hf_ev; exact hinv_cont.eventually hf_ev
    filter_upwards [eventually_ne_nhds hs₀, hpull] with s hs_ne ⟨hfs_cd, hfs_pos⟩
    exact (hasDerivAt_neg_mul_log_inv hs_ne hfs_pos (hfs_cd.differentiableAt (by norm_num))).deriv
  have hg_deriv : HasDerivAt g
      (lam * (iteratedDeriv 2 f lam / f lam - (deriv f lam / f lam) ^ 2)) lam := by
    have hf_d1 : HasDerivAt f (deriv f lam) lam := (hf.differentiableAt (by norm_num)).hasDerivAt
    have hf_d2 : HasDerivAt (deriv f) (iteratedDeriv 2 f lam) lam := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf.differentiableAt_deriv_two.hasDerivAt
    convert (hf_d1.log hf_pos.ne').neg.fun_add
      (((hasDerivAt_id' lam).fun_mul hf_d2).fun_div hf_d1 hf_pos.ne') using 1
    have hflam_ne : f lam ≠ 0 := hf_pos.ne'
    field_simp; ring
  have hinv_d : HasDerivAt (fun s : ℝ ↦ 1 / s) (-lam ^ 2) s₀ := by
    convert hasDerivAt_inv hs₀ using 1
    · ext s; exact one_div s
    · simp only [s₀]; field_simp
  have hg' : HasDerivAt g
      (lam * (iteratedDeriv 2 f lam / f lam - (deriv f lam / f lam) ^ 2)) (1 / s₀) := by
    rwa [hinv_eq]
  have hu2_d := (hg'.comp s₀ hinv_d).congr_of_eventuallyEq hderiv_u_ev
  have ht1 := taylor1_neg_mul_log_inv_eq hlam hf_pos (hf.differentiableAt (by norm_num))
  have hu2_eq : iteratedDeriv 2 u s₀ =
      -lam ^ 3 * (iteratedDeriv 2 f lam / f lam - (deriv f lam / f lam) ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hu2_d.deriv]; ring
  change (u s₀ - s₀ * deriv u s₀) + (s₀ ^ 2 / 2) * iteratedDeriv 2 u s₀ = _
  rw [ht1, hu2_eq]; simp only [s₀]; field_simp; ring

/-- Spatial wrapper connecting first-order Taylor extrapolation of `heatDistApprox` in
$s = 1/\lambda$ to `diffDistApprox1`. -/
theorem heatDistApprox_taylor1_eq_diffDistApprox1 {E : Type*} {v : ℝ → E → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) {x : E} (hv_pos : 0 < v lam x)
    (hv_diff : DifferentiableAt ℝ (fun t ↦ v t x) lam) :
    let U : ℝ → ℝ := fun s ↦ heatDistApprox (1 / s) (v (1 / s)) x
    U (1 / lam) - (1 / lam) * deriv U (1 / lam) =
      diffDistApprox1 (v lam) (fun y ↦ deriv (fun t ↦ v t y) lam) x := by
  intro U
  have hU_eq : U = fun s : ℝ ↦ -s * Real.log (v (1 / s) x) := by ext s; simp [U]
  rw [hU_eq, diffDistApprox1_apply]; exact taylor1_neg_mul_log_inv_eq hlam hv_pos hv_diff

/-- Spatial wrapper connecting second-order Taylor extrapolation of `heatDistApprox` in
$s = 1/\lambda$ to `diffDistApprox2`. -/
theorem heatDistApprox_taylor2_eq_diffDistApprox2 {E : Type*} {v : ℝ → E → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) {x : E} (hv_pos : 0 < v lam x)
    (hv_cd : ContDiffAt ℝ 2 (fun t ↦ v t x) lam) :
    let U : ℝ → ℝ := fun s ↦ heatDistApprox (1 / s) (v (1 / s)) x
    U (1 / lam) - (1 / lam) * deriv U (1 / lam) +
        ((1 / lam) ^ 2 / 2) * iteratedDeriv 2 U (1 / lam) =
      diffDistApprox2 lam (v lam) (fun y ↦ deriv (fun t ↦ v t y) lam)
        (fun y ↦ iteratedDeriv 2 (fun t ↦ v t y) lam) x := by
  intro U
  have hU_eq : U = fun s : ℝ ↦ -s * Real.log (v (1 / s) x) := by ext s; simp [U]
  rw [hU_eq, diffDistApprox2_apply]; exact taylor2_neg_mul_log_inv_eq hlam hv_pos hv_cd

private lemma isBigO_inv_pow_of_telescoping {P φ : ℝ → ℝ} {s₀ u₀ C : ℝ} {k : ℕ} (hs₀ : 0 < s₀)
    (hφ0 : φ 0 = u₀)
    (hstep : ∀ ⦃s : ℝ⦄, 0 < s → s < s₀ → φ s = P s ∧ ∃ φ' : ℝ → ℝ,
      (∀ t ∈ Icc 0 s, HasDerivWithinAt φ (φ' t) (Icc 0 s) t) ∧
      (∀ t ∈ Icc 0 s, ‖φ' t‖ ≤ C * s ^ k)) :
    (fun lam : ℝ ↦ P (1 / lam) - u₀) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ (k + 1)) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 / s₀)] with lam hlam
  have hlam_pos : 0 < lam := (one_div_pos.mpr hs₀).trans hlam
  set s : ℝ := 1 / lam
  have hs_pos : 0 < s := one_div_pos.mpr hlam_pos
  obtain ⟨hPs, φ', hφ_d, hφ_b⟩ := hstep hs_pos ((one_div_lt hlam_pos hs₀).mpr hlam)
  have hmvt := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_d hφ_b
    (left_mem_Icc.mpr hs_pos.le) (right_mem_Icc.mpr hs_pos.le)
  rw [hPs, hφ0, sub_zero, Real.norm_of_nonneg hs_pos.le] at hmvt
  have hnorm : ‖1 / lam ^ (k + 1)‖ = s ^ (k + 1) := by
    simp only [s, one_div, inv_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hlam_pos.le (k + 1)))]
  rw [hnorm, pow_succ, ← mul_assoc]; exact hmvt

/-- If $u$ is $C^2$ on $[0, s_0]$ ($s_0 > 0$), the first-order backward Taylor error is
$O(1/\lambda^2)$ as $\lambda \to \infty$. -/
theorem isBigO_taylor1_sub_eval_zero {u : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hu : ContDiffOn ℝ 2 u (Icc 0 s₀)) :
    (fun lam : ℝ ↦ (u (1 / lam) - (1 / lam) * deriv u (1 / lam)) - u 0) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam ^ 2) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 s₀) := uniqueDiffOn_Icc hs₀
  let u₁ : ℝ → ℝ := derivWithin u (Icc 0 s₀)
  let u₂ : ℝ → ℝ := derivWithin u₁ (Icc 0 s₀)
  have hu₁_cd : ContDiffOn ℝ 1 u₁ (Icc 0 s₀) := hu.derivWithin huniq (m := 1) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₁_cd.derivWithin huniq (m := 0) le_rfl).continuousOn
  refine isBigO_inv_pow_of_telescoping (P := fun s ↦ u s - s * deriv u s)
    (φ := fun t ↦ u t - t * u₁ t) (u₀ := u 0) (C := max M 0) (k := 1)
    hs₀ (by simp) fun s hs_pos hs_lt ↦ ⟨?_, fun t ↦ -t * u₂ t, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [u₁, derivWithin_of_mem_nhds (Icc_mem_nhds hs_pos hs_lt)]
  · have hsub : Icc 0 s ⊆ Icc 0 s₀ := Icc_subset_Icc_right hs_lt.le
    have hu_d := ((hu.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt).mono hsub
    have hu₁_d := ((hu₁_cd.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
    convert hu_d.fun_sub (((hasDerivAt_id' t).hasDerivWithinAt).fun_mul hu₁_d) using 1; ring
  · rw [pow_one, norm_mul, norm_neg, Real.norm_of_nonneg ht.1, mul_comm (max M 0) s]
    exact mul_le_mul ht.2 ((hM t (Icc_subset_Icc_right hs_lt.le ht)).trans (le_max_left M 0))
      (norm_nonneg _) hs_pos.le

/-- If $u$ is $C^3$ on $[0, s_0]$ ($s_0 > 0$), the second-order backward Taylor error is
$O(1/\lambda^3)$ as $\lambda \to \infty$. -/
theorem isBigO_taylor2_sub_eval_zero {u : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hu : ContDiffOn ℝ 3 u (Icc 0 s₀)) :
    (fun lam : ℝ ↦ (u (1 / lam) - (1 / lam) * deriv u (1 / lam) +
        ((1 / lam) ^ 2 / 2) * iteratedDeriv 2 u (1 / lam)) - u 0) =O[atTop]
      (fun lam : ℝ ↦ 1 / lam ^ 3) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 s₀) := uniqueDiffOn_Icc hs₀
  let u₁ : ℝ → ℝ := derivWithin u (Icc 0 s₀)
  let u₂ : ℝ → ℝ := derivWithin u₁ (Icc 0 s₀)
  let u₃ : ℝ → ℝ := derivWithin u₂ (Icc 0 s₀)
  have hu₁_cd : ContDiffOn ℝ 2 u₁ (Icc 0 s₀) := hu.derivWithin huniq (m := 2) (by norm_num)
  have hu₂_cd : ContDiffOn ℝ 1 u₂ (Icc 0 s₀) := hu₁_cd.derivWithin huniq (m := 1) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu₂_cd.derivWithin huniq (m := 0) le_rfl).continuousOn
  refine isBigO_inv_pow_of_telescoping
    (P := fun s ↦ u s - s * deriv u s + (s ^ 2 / 2) * iteratedDeriv 2 u s)
    (φ := fun t ↦ u t - t * u₁ t + (t ^ 2 / 2) * u₂ t) (u₀ := u 0)
    (C := max M 0 / 2) (k := 2) hs₀ (by simp)
    fun s hs_pos hs_lt ↦ ⟨?_, fun t ↦ (t ^ 2 / 2) * u₃ t, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hs_nhds : Icc 0 s₀ ∈ 𝓝 s := Icc_mem_nhds hs_pos hs_lt
    have hloc : u₁ =ᶠ[𝓝 s] deriv u := by
      filter_upwards [Ioo_mem_nhds hs_pos hs_lt] with r hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hd2 : u₂ s = iteratedDeriv 2 u s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← hloc.deriv_eq]
      exact derivWithin_of_mem_nhds hs_nhds
    simp [u₁, derivWithin_of_mem_nhds hs_nhds, hd2]
  · have hsub : Icc 0 s ⊆ Icc 0 s₀ := Icc_subset_Icc_right hs_lt.le
    have hu_d := ((hu.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt).mono hsub
    have hu₁_d := ((hu₁_cd.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt).mono hsub
    have hu₂_d := ((hu₂_cd.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
    have hsq2 : HasDerivWithinAt (fun r : ℝ ↦ r ^ 2 / 2) t (Icc 0 s) t := by
      convert (((hasDerivAt_pow 2 t).div_const 2).hasDerivWithinAt (s := Icc 0 s)) using 1; ring
    convert (hu_d.fun_sub (((hasDerivAt_id' t).hasDerivWithinAt).fun_mul hu₁_d)).fun_add
      (hsq2.fun_mul hu₂_d) using 1; ring
  · have ht_sq : t ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
    calc (t ^ 2 / 2) * ‖u₃ t‖ ≤ (s ^ 2 / 2) * max M 0 := mul_le_mul (by linarith)
            ((hM t (Icc_subset_Icc_right hs_lt.le ht)).trans (le_max_left M 0))
            (norm_nonneg _) (by positivity)
      _ = max M 0 / 2 * s ^ 2 := by ring

/-- Exact consistency of `heatDistApprox` (line 244) on $e^{-\lambda d(x)}$. -/
theorem heatDistApprox_exp_neg_mul {E : Type*} (d : E → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : E) :
    heatDistApprox lam (fun y ↦ Real.exp (-lam * d y)) x = d x := by
  simp only [heatDistApprox_apply, Real.log_exp]; field_simp

/-- Exact consistency of `diffDistApprox1` (line 244) on $e^{-\lambda d(x)}$. -/
theorem diffDistApprox1_exp_neg_mul {E : Type*} (d : E → ℝ) (lam : ℝ) (x : E) :
    let v : ℝ → E → ℝ := fun t y ↦ Real.exp (-t * d y)
    diffDistApprox1 (v lam) (fun y ↦ deriv (fun t ↦ v t y) lam) x = d x := by
  intro v
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * d x)) (Real.exp (-lam * d x) * (-d x)) lam := by
    simpa using (((hasDerivAt_id' lam).neg).mul_const (d x)).exp
  simp only [diffDistApprox1_apply, v, hd.deriv]
  have hexp : Real.exp (-lam * d x) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Exact consistency of `diffDistApprox2` (line 244) on $e^{-\lambda d(x)}$. -/
theorem diffDistApprox2_exp_neg_mul {E : Type*} (d : E → ℝ) (lam : ℝ) (x : E) :
    let v : ℝ → E → ℝ := fun t y ↦ Real.exp (-t * d y)
    diffDistApprox2 lam (v lam) (fun y ↦ deriv (fun t ↦ v t y) lam)
      (fun y ↦ iteratedDeriv 2 (fun t ↦ v t y) lam) x = d x := by
  intro v
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.exp (-s * d x)) t = -d x * Real.exp (-t * d x) :=
    fun t ↦ by
      have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * d x)) (Real.exp (-t * d x) * (-d x)) t := by
        simpa using (((hasDerivAt_id' t).neg).mul_const (d x)).exp
      rw [h.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (-s * d x)) lam =
      d x ^ 2 * Real.exp (-lam * d x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have h : HasDerivAt (fun s : ℝ ↦ -d x * Real.exp (-s * d x))
        (-d x * (Real.exp (-lam * d x) * (-d x))) lam := by
      simpa using ((((hasDerivAt_id' lam).neg).mul_const (d x)).exp).const_mul (-d x)
    rw [h.deriv]; ring
  simp only [diffDistApprox2_apply, v, hd1 lam, hd2]
  have hexp : Real.exp (-lam * d x) ≠ 0 := (Real.exp_pos _).ne'
  field_simp; ring

/-! ### 4. Concrete 1D and 3D Euclidean ball closed-form instantiations -/

/-- Closed-form 1D screened Poisson solution $\cosh(\lambda x) / \cosh(\lambda R)$ on $(-R, R)$. -/
noncomputable def onedBallScreenedPoisson (R lam x : ℝ) : ℝ :=
  Real.cosh (lam * x) / Real.cosh (lam * R)
lemma onedBallScreenedPoisson_def (R lam x : ℝ) :
    onedBallScreenedPoisson R lam x = Real.cosh (lam * x) / Real.cosh (lam * R) := rfl
@[simp, grind =]
lemma onedBallScreenedPoisson_apply (R lam x : ℝ) :
    onedBallScreenedPoisson R lam x = Real.cosh (lam * x) / Real.cosh (lam * R) := rfl

/-- For every $R > 0$ and $\lambda \in \mathbb{R}$, `onedBallScreenedPoisson R lam` satisfies
`IsScreenedPoissonSolution (Metric.ball (0 : ℝ) R) lam`. -/
theorem isScreenedPoissonSolution_onedBallScreenedPoisson {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    IsScreenedPoissonSolution (Metric.ball (0 : ℝ) R) lam (onedBallScreenedPoisson R lam) := by
  have hcd : ContDiff ℝ ∞ (onedBallScreenedPoisson R lam) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const (Real.cosh (lam * R))
  have hd1 : deriv (onedBallScreenedPoisson R lam) =
      fun x ↦ lam * Real.sinh (lam * x) / Real.cosh (lam * R) := by
    ext x
    have hlin : HasDerivAt (fun y : ℝ ↦ lam * y) lam x := by
      simpa using (hasDerivAt_id' x).const_mul lam
    change deriv (fun y ↦ Real.cosh (lam * y) / Real.cosh (lam * R)) x = _
    rw [((hlin.cosh).div_const (Real.cosh (lam * R))).deriv]; ring
  refine ⟨hcd.continuous.continuousOn, fun _ _ ↦ (hcd.of_le (by simp)).contDiffAt,
    fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h2 : HasDerivAt (fun y ↦ lam * Real.sinh (lam * y) / Real.cosh (lam * R))
        ((lam * (Real.cosh (lam * x) * lam)) / Real.cosh (lam * R)) x := by
      simpa using ((((hasDerivAt_id' x).const_mul lam).sinh).const_mul lam).div_const
        (Real.cosh (lam * R))
    rw [h2.deriv, onedBallScreenedPoisson_apply]; ring
  · rw [frontier_ball 0 hR.ne', Metric.mem_sphere, Real.dist_0_eq_abs] at hx
    have hcosh_eq : Real.cosh (lam * x) = Real.cosh (lam * R) := by
      rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [← h1, ← hx]
      · rw [show x = -R by linarith, mul_neg, Real.cosh_neg]
    rw [onedBallScreenedPoisson_apply, hcosh_eq, div_self (Real.cosh_pos _).ne']

/-- Entire power series $\mathrm{sincHypSq}(u) = \sum_{n=0}^\infty \frac{u^n}{(2n+1)!}$. -/
noncomputable def sincHypSq (u : ℝ) : ℝ := ∑' n : ℕ, u ^ n / ((2 * n + 1).factorial : ℝ)
lemma sincHypSq_def (u : ℝ) : sincHypSq u = ∑' n : ℕ, u ^ n / ((2 * n + 1).factorial : ℝ) := rfl
@[simp, grind =]
lemma sincHypSq_zero : sincHypSq 0 = 1 := by
  rw [sincHypSq_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]; simp

/-- `sincHypSq` is real-analytic on all of $\mathbb{R}$, hence $C^\infty$. -/
theorem contDiff_sincHypSq : ContDiff ℝ ∞ sincHypSq := by
  let c : ℕ → ℝ := fun n ↦ ((2 * n + 1).factorial : ℝ)⁻¹
  have heq : sincHypSq = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c := by
    ext u; rw [sincHypSq_def, FormalMultilinearSeries.ofScalars_sum_eq]
    exact tsum_congr fun n ↦ by simp [c, smul_eq_mul, div_eq_inv_mul]
  have hc_ne : ∀ᶠ n : ℕ in atTop, c n ≠ 0 :=
    Eventually.of_forall fun _ ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hc_ratio : Tendsto (fun n : ℕ ↦ ‖c n.succ‖ / ‖c n‖) atTop (𝓝 0) := by
    have hratio_eq : ∀ n : ℕ,
        ‖c n.succ‖ / ‖c n‖ = (((2 * n + 3) * (2 * n + 2) : ℕ) : ℝ)⁻¹ := fun n ↦ by
      have hfac : (2 * n.succ + 1).factorial =
          (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
        rw [show 2 * n.succ + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ c n.succ),
        Real.norm_of_nonneg (by positivity : 0 ≤ c n)]
      simp only [c, hfac, Nat.cast_mul]; field_simp
    simp_rw [hratio_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun _ ↦ by positivity) fun n ↦ inv_anti₀ (by positivity) ?_
    exact_mod_cast (by nlinarith : n + 1 ≤ (2 * n + 3) * (2 * n + 2))
  have hrad : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ c hc_ne hc_ratio
  have hball : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 ⊤ :=
    hrad ▸ (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall (by simp [hrad])
  have hana : AnalyticOnNhd ℝ sincHypSq univ := by
    rw [heq, ← Metric.eball_top (0 : ℝ)]; exact hball.analyticOnNhd
  exact hana.contDiff

/-- For every $z \in \mathbb{R}$, $z\,\mathrm{sincHypSq}(z^2) = \sinh z$. -/
theorem mul_sincHypSq_sq (z : ℝ) : z * sincHypSq (z ^ 2) = Real.sinh z := by
  have hexp_eq : ∀ w : ℝ, Real.exp w = ∑' k : ℕ, w ^ k / (k.factorial : ℝ) := fun w ↦ by
    rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div w]
  have hev_s : Summable (fun n : ℕ ↦ z ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial z).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd_s : Summable (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial z).comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hexp_z : Real.exp z = (∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℝ)) +
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    rw [hexp_eq z, ← tsum_even_add_odd hev_s hodd_s]
  have hexp_neg_z : Real.exp (-z) = (∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℝ)) -
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    have hev_n : (fun n : ℕ ↦ (-z) ^ (2 * n) / ((2 * n).factorial : ℝ)) =
        fun n : ℕ ↦ z ^ (2 * n) / ((2 * n).factorial : ℝ) := by ext n; simp [pow_mul]
    have hodd_n : (fun n : ℕ ↦ (-z) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) =
        fun n : ℕ ↦ -(z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
      ext n; rw [Odd.neg_pow ⟨n, rfl⟩ z, neg_div]
    rw [hexp_eq (-z), ← tsum_even_add_odd (by rwa [hev_n]) (by rw [hodd_n]; exact hodd_s.neg),
      hev_n, hodd_n, tsum_neg, sub_eq_add_neg]
  rw [Real.sinh_eq, hexp_z, hexp_neg_z]
  have hsub : ((∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℝ)) +
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) -
      ((∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℝ)) -
        ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) / 2 =
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by ring
  rw [hsub, sincHypSq_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [← mul_div_assoc, ← pow_mul, ← pow_succ']

/-- For every $z \neq 0$, $\mathrm{sincHypSq}(z^2) = \frac{\sinh z}{z}$. -/
theorem sincHypSq_sq_of_ne_zero {z : ℝ} (hz : z ≠ 0) : sincHypSq (z ^ 2) = Real.sinh z / z := by
  rw [← mul_sincHypSq_sq z, mul_div_cancel_left₀ _ hz]

/-- `sincHypSq u > 0` for every $u \ge 0$. -/
theorem sincHypSq_pos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 < sincHypSq u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    rw [← Real.sq_sqrt hu_pos.le, sincHypSq_sq_of_ne_zero hsqrt_pos.ne']
    exact div_pos (Real.sinh_pos_iff.mpr hsqrt_pos) hsqrt_pos

/-- Smooth closed-form radial screened Poisson solution on $B(0, R) \subseteq \mathbb{R}^3$. -/
noncomputable def ball3DScreenedPoisson (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sincHypSq (lam ^ 2 * ‖x‖ ^ 2) / sincHypSq (lam ^ 2 * R ^ 2)
lemma ball3DScreenedPoisson_def (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ball3DScreenedPoisson R lam x =
      sincHypSq (lam ^ 2 * ‖x‖ ^ 2) / sincHypSq (lam ^ 2 * R ^ 2) := rfl
@[simp, grind =]
lemma ball3DScreenedPoisson_apply (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ball3DScreenedPoisson R lam x =
      sincHypSq (lam ^ 2 * ‖x‖ ^ 2) / sincHypSq (lam ^ 2 * R ^ 2) := rfl

/-- `ball3DScreenedPoisson R lam` is $C^\infty$ on all of $\mathbb{R}^3$, including the origin. -/
theorem contDiff_ball3DScreenedPoisson (R lam : ℝ) : ContDiff ℝ ∞ (ball3DScreenedPoisson R lam) :=
  (contDiff_sincHypSq.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const _

/-- Closed-form evaluation away from the origin when $\lambda \neq 0$ and $R \neq 0$. -/
theorem ball3DScreenedPoisson_eq_sinh_div {R lam : ℝ} (hR : R ≠ 0) (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ball3DScreenedPoisson R lam x = (R / ‖x‖) * (Real.sinh (lam * ‖x‖) / Real.sinh (lam * R)) := by
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [ball3DScreenedPoisson_apply, show lam ^ 2 * ‖x‖ ^ 2 = (lam * ‖x‖) ^ 2 by ring,
    show lam ^ 2 * R ^ 2 = (lam * R) ^ 2 by ring,
    sincHypSq_sq_of_ne_zero (mul_ne_zero hlam hx_ne),
    sincHypSq_sq_of_ne_zero (mul_ne_zero hlam hR)]
  have hsinhR : Real.sinh (lam * R) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hlam hR)
  field_simp

/-- For every $R > 0$ and $\lambda > 0$, `ball3DScreenedPoisson R lam` satisfies
`IsScreenedPoissonSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) lam`. -/
theorem isScreenedPoissonSolution_ball3DScreenedPoisson {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) :
    IsScreenedPoissonSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) lam
      (ball3DScreenedPoisson R lam) := by
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ sincHypSq (lam ^ 2 * ‖x‖ ^ 2)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_sincHypSq.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hψ_pde_ne : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → Δ ψ x = lam ^ 2 * ψ x := fun x hx ↦ by
    let F : ℝ → ℝ := fun r ↦ Real.sinh (lam * r) / (lam * r)
    have hev : ψ =ᶠ[𝓝 x] fun y ↦ F ‖y‖ := (eventually_ne_nhds hx).mono fun y hy ↦ by
      dsimp only [ψ, F]
      rw [show lam ^ 2 * ‖y‖ ^ 2 = (lam * ‖y‖) ^ 2 by ring,
        sincHypSq_sq_of_ne_zero (mul_ne_zero hlam.ne' (norm_ne_zero_iff.mpr hy))]
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hF_cd : ContDiffAt ℝ 2 F ‖x‖ :=
      (Real.contDiff_sinh.contDiffAt.comp ‖x‖ (contDiffAt_const.mul contDiffAt_id)).div
        (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero hlam.ne' hr_pos.ne')
    have hF_d1 : ∀ {s : ℝ}, s ≠ 0 →
        HasDerivAt F ((lam * s * Real.cosh (lam * s) - Real.sinh (lam * s)) / (lam * s ^ 2)) s :=
        fun {s} hs ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam s := by
        simpa using (hasDerivAt_id' s).const_mul lam
      convert hlin.sinh.div hlin (mul_ne_zero hlam.ne' hs) using 1
      have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp
    have hderivF_ev : deriv F =ᶠ[𝓝 ‖x‖]
        fun s ↦ (lam * s * Real.cosh (lam * s) - Real.sinh (lam * s)) / (lam * s ^ 2) :=
      (eventually_ne_nhds hr_pos.ne').mono fun _ hs ↦ (hF_d1 hs).deriv
    have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam ‖x‖ := by
      simpa using (hasDerivAt_id' ‖x‖).const_mul lam
    have hden : HasDerivAt (fun s : ℝ ↦ lam * s ^ 2) (2 * lam * ‖x‖) ‖x‖ := by
      convert (hasDerivAt_pow 2 ‖x‖).const_mul lam using 1; ring
    have hF_d2 : HasDerivAt
        (fun s ↦ (lam * s * Real.cosh (lam * s) - Real.sinh (lam * s)) / (lam * s ^ 2))
        (((lam * Real.cosh (lam * ‖x‖) + lam * ‖x‖ * (Real.sinh (lam * ‖x‖) * lam) -
            Real.cosh (lam * ‖x‖) * lam) * (lam * ‖x‖ ^ 2) -
          (lam * ‖x‖ * Real.cosh (lam * ‖x‖) - Real.sinh (lam * ‖x‖)) * (2 * lam * ‖x‖)) /
          (lam * ‖x‖ ^ 2) ^ 2) ‖x‖ :=
      ((hlin.mul hlin.cosh).sub hlin.sinh).div hden
        (mul_ne_zero hlam.ne' (pow_ne_zero 2 hr_pos.ne'))
    rw [(laplacian_congr_nhds hev).eq_of_nhds, ContDiffAt.laplacian_comp_norm hF_cd hx,
      finrank_euclideanSpace_fin, hderivF_ev.deriv_eq, hF_d2.deriv, (hF_d1 hr_pos.ne').deriv,
      hev.eq_of_nhds]
    dsimp only [F]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hr_ne : ‖x‖ ≠ 0 := hr_pos.ne'
    field_simp; ring
  have hψ_pde_all : ∀ x : EuclideanSpace ℝ (Fin 3), Δ ψ x = lam ^ 2 * ψ x := fun x ↦ by
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | Δ ψ y = lam ^ 2 * ψ y} :=
      isClosed_eq (hψ_smooth.of_le (by simp)).continuous_laplacian
        (continuous_const.mul hψ_smooth.continuous)
    have hx_cl : x ∈ closure ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [(dense_compl_singleton (0 : EuclideanSpace ℝ (Fin 3))).closure_eq]; exact mem_univ x
    exact closure_minimal (s := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
      (fun y hy ↦ hψ_pde_ne y hy) hcl hx_cl
  let cR : ℝ := sincHypSq (lam ^ 2 * R ^ 2)
  have hcR_pos : 0 < cR := sincHypSq_pos_of_nonneg (by positivity)
  have hv_eq : ball3DScreenedPoisson R lam = cR⁻¹ • ψ := by
    ext x; simp [ball3DScreenedPoisson_apply, ψ, cR, div_eq_inv_mul]
  have hv_smooth := contDiff_ball3DScreenedPoisson R lam
  refine ⟨hv_smooth.continuous.continuousOn, fun _ _ ↦ (hv_smooth.of_le (by simp)).contDiffAt,
    fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hv_eq, laplacian_smul cR⁻¹ (hψ_smooth.of_le (by simp)).contDiffAt, hψ_pde_all x,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  · rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right] at hx
    rw [ball3DScreenedPoisson_apply, hx, div_self hcR_pos.ne']

private lemma sinh_eq_exp_mul_one_sub (a : ℝ) :
    Real.sinh a = Real.exp a / 2 * (1 - Real.exp (-2 * a)) := by
  have h : Real.exp a * Real.exp (-2 * a) = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq]; linarith

private lemma exp_neg_two_bounds {r R lam : ℝ} (hr : 0 < r) (hrR : r < R) (hlam : 0 < lam)
    (hgt : Real.log 2 / (2 * r) < lam) :
    0 < Real.exp (-2 * lam * r) ∧ 0 < Real.exp (-2 * lam * R) ∧
      Real.exp (-2 * lam * R) < Real.exp (-2 * lam * r) ∧ Real.exp (-2 * lam * r) < 1 / 2 := by
  have h2 : Real.log 2 < 2 * lam * r := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp hgt; linarith
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
  exact ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_lt_exp.mpr (by nlinarith),
    hhalf ▸ Real.exp_lt_exp.mpr (by linarith)⟩

/-- On $B(0, R) \subseteq \mathbb{R}^3$ ($0 < \|x\| < R$), `heatDistApprox` exhibits the
$O(1/\lambda)$ mean-curvature bias $-\frac{\log(R / \|x\|)}{\lambda} + O(e^{-2\lambda \|x\|})$. -/
theorem heatDistApprox_ball3DScreenedPoisson_sub_isBigO {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx_pos : 0 < ‖x‖) (hx_lt : ‖x‖ < R) :
    (fun lam : ℝ ↦ (heatDistApprox lam (ball3DScreenedPoisson R lam) x - (R - ‖x‖)) -
        (-Real.log (R / ‖x‖) / lam)) =O[atTop]
      (fun lam : ℝ ↦ Real.exp (-2 * lam * ‖x‖)) := by
  have hR_pos : 0 < R := hx_pos.trans hx_lt
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_gt_atTop (Real.log 2 / (2 * ‖x‖))] with lam hlam_ge1 hlam_gt
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  obtain ⟨her_pos, heR_pos, heR_lt_er, her_lt_half⟩ :=
    exp_neg_two_bounds hx_pos hx_lt hlam_pos hlam_gt
  set er : ℝ := Real.exp (-2 * lam * ‖x‖)
  set eR : ℝ := Real.exp (-2 * lam * R)
  let q : ℝ := (1 - er) / (1 - eR)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_le1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hq_ge : 1 - er ≤ q := by
    simpa using div_le_div_of_nonneg_left (by linarith : 0 ≤ 1 - er)
      (by linarith : 0 < 1 - eR) (by linarith : 1 - eR ≤ 1)
  have hsinh_ratio : Real.sinh (lam * ‖x‖) / Real.sinh (lam * R) =
      Real.exp (-lam * (R - ‖x‖)) * q := by
    rw [sinh_eq_exp_mul_one_sub, sinh_eq_exp_mul_one_sub]
    have hexp_diff : Real.exp (lam * ‖x‖) / Real.exp (lam * R) = Real.exp (-lam * (R - ‖x‖)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [show Real.exp (-2 * (lam * ‖x‖)) = er by simp only [er]; congr 1; ring,
      show Real.exp (-2 * (lam * R)) = eR by simp only [eR]; congr 1; ring, ← hexp_diff]
    have h1 : Real.exp (lam * R) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : 1 - eR ≠ 0 := by linarith
    dsimp only [q]; field_simp
  have hlog_v : Real.log (ball3DScreenedPoisson R lam x) =
      Real.log (R / ‖x‖) + (-lam * (R - ‖x‖)) + Real.log q := by
    rw [ball3DScreenedPoisson_eq_sinh_div hR_pos.ne' hlam_pos.ne' (norm_pos_iff.mp hx_pos),
      hsinh_ratio, Real.log_mul (div_pos hR_pos hx_pos).ne'
        (mul_ne_zero (Real.exp_pos _).ne' hq_pos.ne'),
      Real.log_mul (Real.exp_pos _).ne' hq_pos.ne', Real.log_exp, add_assoc]
  have hrem_eq : (heatDistApprox lam (ball3DScreenedPoisson R lam) x - (R - ‖x‖)) -
      (-Real.log (R / ‖x‖) / lam) = -(Real.log q / lam) := by
    rw [heatDistApprox_apply, hlog_v]; field_simp; ring
  have hlog_q_ge : -2 * er ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le hq_pos]
    have hmult := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * er))
      (Real.exp_pos (-2 * er)).le
    rw [← Real.exp_add] at hmult
    simp only [show -2 * er + 2 * er = 0 by ring, Real.exp_zero] at hmult
    have hexp_b : Real.exp (-2 * er) * (2 * er + 1) ≤ (1 - er) * (2 * er + 1) := by nlinarith
    exact (le_of_mul_le_mul_right hexp_b (by positivity)).trans hq_ge
  rw [hrem_eq, Real.norm_eq_abs, Real.norm_of_nonneg her_pos.le, abs_neg, abs_div,
    abs_of_nonpos (Real.log_nonpos hq_pos.le hq_le1), abs_of_pos hlam_pos]
  simpa using div_le_div₀ (by positivity) (by linarith : -Real.log q ≤ 2 * er) zero_lt_one hlam_ge1

/-- On $B(0, R) \subseteq \mathbb{R}^3$ ($0 < \|x\| < R$), `diffDistApprox1` cancels the
$O(1/\lambda)$ bias completely to $(R - \|x\|) + O(e^{-2\lambda \|x\|})$. -/
theorem diffDistApprox1_ball3DScreenedPoisson_sub_isBigO {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx_pos : 0 < ‖x‖) (hx_lt : ‖x‖ < R) :
    (fun lam : ℝ ↦ diffDistApprox1 (ball3DScreenedPoisson R lam)
        (fun y ↦ deriv (fun t ↦ ball3DScreenedPoisson R t y) lam) x - (R - ‖x‖)) =O[atTop]
      (fun lam : ℝ ↦ Real.exp (-2 * lam * ‖x‖)) := by
  have hR_pos : 0 < R := hx_pos.trans hx_lt
  refine IsBigO.of_bound (4 * R) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (Real.log 2 / (2 * ‖x‖))] with lam hlam_pos hlam_gt
  obtain ⟨her_pos, heR_pos, heR_lt_er, her_lt_half⟩ :=
    exp_neg_two_bounds hx_pos hx_lt hlam_pos hlam_gt
  set er : ℝ := Real.exp (-2 * lam * ‖x‖)
  set eR : ℝ := Real.exp (-2 * lam * R)
  have hv_ev : (fun t : ℝ ↦ ball3DScreenedPoisson R t x) =ᶠ[𝓝 lam]
      fun t : ℝ ↦ (R / ‖x‖) * (Real.sinh (t * ‖x‖) / Real.sinh (t * R)) :=
    (eventually_ne_nhds hlam_pos.ne').mono fun _ ht ↦
      ball3DScreenedPoisson_eq_sinh_div hR_pos.ne' ht (norm_pos_iff.mp hx_pos)
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * ‖x‖)) (‖x‖ * Real.cosh (lam * ‖x‖)) lam := by
    convert (((hasDerivAt_id' lam).mul_const ‖x‖).sinh) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * R)) (R * Real.cosh (lam * R)) lam := by
    convert (((hasDerivAt_id' lam).mul_const R).sinh) using 1; ring
  have hsinhR_ne : Real.sinh (lam * R) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hlam_pos hR_pos)).ne'
  have hv_deriv := ((h1.div h2 hsinhR_ne).const_mul (R / ‖x‖)).congr_of_eventuallyEq hv_ev
  have hcoth : ∀ a : ℝ, 0 < a →
      Real.cosh a / Real.sinh a = 1 + 2 * Real.exp (-2 * a) / (1 - Real.exp (-2 * a)) :=
      fun a ha ↦ by
    set b : ℝ := Real.exp (-2 * a)
    have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hprod : Real.exp a * b = Real.exp (-a) := by simp only [b, ← Real.exp_add]; congr 1; ring
    have hcosh_f : Real.cosh a = Real.exp a / 2 * (1 + b) := by rw [Real.cosh_eq]; linarith
    rw [hcosh_f, sinh_eq_exp_mul_one_sub a]
    change Real.exp a / 2 * (1 + b) / (Real.exp a / 2 * (1 - b)) = 1 + 2 * b / (1 - b)
    have hexpa : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have h1sub : 1 - b ≠ 0 := by linarith
    field_simp; ring
  have hexact : diffDistApprox1 (ball3DScreenedPoisson R lam)
      (fun y ↦ deriv (fun t ↦ ball3DScreenedPoisson R t y) lam) x - (R - ‖x‖) =
      2 * R * eR / (1 - eR) - 2 * ‖x‖ * er / (1 - er) := by
    rw [diffDistApprox1_apply, hv_deriv.deriv, hv_ev.eq_of_nhds]
    have hRr_ne : R / ‖x‖ ≠ 0 := (div_pos hR_pos hx_pos).ne'
    have hsinhr_ne : Real.sinh (lam * ‖x‖) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos hlam_pos hx_pos)).ne'
    have hsimp : -((R / ‖x‖) * ((‖x‖ * Real.cosh (lam * ‖x‖) * Real.sinh (lam * R) -
          Real.sinh (lam * ‖x‖) * (R * Real.cosh (lam * R))) / Real.sinh (lam * R) ^ 2)) /
        ((R / ‖x‖) * (Real.sinh (lam * ‖x‖) / Real.sinh (lam * R))) =
        R * (Real.cosh (lam * R) / Real.sinh (lam * R)) -
          ‖x‖ * (Real.cosh (lam * ‖x‖) / Real.sinh (lam * ‖x‖)) := by field_simp; ring
    rw [hsimp, hcoth (lam * R) (mul_pos hlam_pos hR_pos),
      hcoth (lam * ‖x‖) (mul_pos hlam_pos hx_pos),
      show Real.exp (-2 * (lam * ‖x‖)) = er by simp only [er]; congr 1; ring,
      show Real.exp (-2 * (lam * R)) = eR by simp only [eR]; congr 1; ring]; ring
  have ht1_pos : 0 < 2 * R * eR / (1 - eR) := div_pos (by positivity) (by linarith)
  have ht2_pos : 0 < 2 * ‖x‖ * er / (1 - er) := div_pos (by positivity) (by linarith)
  have ht1_le : 2 * R * eR / (1 - eR) ≤ 4 * R * er := (div_le_div₀ (c := 2 * R * er)
    (by positivity) (by nlinarith) one_half_pos (by linarith)).trans_eq (by ring)
  have ht2_le : 2 * ‖x‖ * er / (1 - er) ≤ 4 * R * er := (div_le_div₀ (c := 2 * R * er)
    (by positivity) (by nlinarith) one_half_pos (by linarith)).trans_eq (by ring)
  rw [hexact, Real.norm_eq_abs, Real.norm_of_nonneg her_pos.le, abs_le]; constructor <;> linarith
end Papers.arxiv_2412_09200
