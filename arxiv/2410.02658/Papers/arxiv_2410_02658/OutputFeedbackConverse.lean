module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Antoine P. Leeman, Franca
   Hoffmann, "Convex Constrained Controller Synthesis for Evolution Equations",
   arXiv:2410.02658, https://arxiv.org/abs/2410.02658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02658.OutputFeedback
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Converse Output-Feedback SLP Synthesis, Errata Counterexamples, and $\ell^2(\mathbb{N})$ Witness

This module formalizes the converse output-feedback System Level Parameterization (SLP-OF)
controller synthesis theorem, compiled-source range-equality counterexamples, and an
infinite-dimensional $\ell^2(\mathbb{N})$ inhabitation witness under standard Lean axioms for
Lauren Conger, Antoine P. Leeman, and Franca Hoffmann, *Convex Constrained Controller Synthesis for
Evolution Equations* (`arXiv:2410.02658`).

## Main declarations

* `Papers.arxiv_2410_02658.SatisfiesSLPOF.hasIdentityDiag_pxx`: automatic unit-diagonal property
  for any causal upper block-triangular $\theta_{xx}$ satisfying the first SLP-OF equation.
* `Papers.arxiv_2410_02658.ofSynthesizedController`,
  `Papers.arxiv_2410_02658.ofSynthesizedController_domain`: constructive controller
  $\mathcal{K}_y := \theta_{uy} - \theta_{xy}\theta_{xx}^{-1}\theta_{ux}$.
* `Papers.arxiv_2410_02658.closed_loop_of_slp_output_feedback`,
  `Papers.arxiv_2410_02658.output_dynamics_of_slp_output_feedback_of_range_eq`: converse SLP-OF
  controller synthesis proving causality, range inclusions, weak state dynamics, the fundamental
  output-feedback identity, closed-loop feedback for every weak plant output, and converse recovery
  of weak plant output dynamics when $\mathscr{R}(\mathcal{K}_y) = \mathscr{D}(\mathcal{C})$.
* `Papers.arxiv_2410_02658.last_coord_zero_of_slp_ofb`,
  `Papers.arxiv_2410_02658.not_exists_slp_of_range_pxy_eq_range_ky`,
  `Papers.arxiv_2410_02658.not_exists_slp_of_range_pux_eq_jointDomain`,
  `Papers.arxiv_2410_02658.not_exists_causal_slp_of_range_pxy_eq_domain_c`,
  `Papers.arxiv_2410_02658.exists_output_not_fullHorizonOutputDynamics_of_feedback_only`:
  compiled-source range-equality counterexamples on $\mathcal{X} = \mathcal{U} = \mathcal{Y} =
  \mathbb{R}$ (`T = 1`).
* `Papers.arxiv_2410_02658.exists_infiniteDimensional_slp_output_feedback_witness`: genuine
  infinite-dimensional inhabitation witness on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) with
  nonzero operators $A, B, C, \mathcal{K}_y$.

## Source correspondence

* Section 3.2 (`Output Feedback`, `arxiv.tex` lines 248–306) and Appendix A (`Proof of Theorem 2`,
  lines 540–639): `SatisfiesSLPOF.hasIdentityDiag_pxx`, `ofSynthesizedController`,
  `closed_loop_of_slp_output_feedback`, `output_dynamics_of_slp_output_feedback_of_range_eq`.

## Formalization Notes

* In `arXiv:2410.02658` Section 3.2 (`Theorem 2`, `arxiv.tex` lines 270–305), the range equalities
  $\mathscr{R}(\theta_{ux}) = \bar{\mathcal{D}}$ and $\mathscr{R}(\theta_{xy}) =
  \mathscr{R}(\theta_{uy}) = \mathscr{R}(\mathcal{K}_y)$ in Part (I), together with the hypothesis
  $\mathscr{R}(\theta_{xy}) = \mathscr{R}(\theta_{uy}) = \mathscr{D}(\mathcal{C})$ and deduction of
  the weak observation equation solely from the feedback law in Part (II), are over-specified:
  `last_coord_zero_of_slp_ofb`, `not_exists_slp_of_range_pxy_eq_range_ky`,
  `not_exists_slp_of_range_pux_eq_jointDomain`, `not_exists_causal_slp_of_range_pxy_eq_domain_c`,
  and `exists_output_not_fullHorizonOutputDynamics_of_feedback_only` provide explicit
  counterexamples on $\mathbb{R}$ (`T = 1`), and `closed_loop_of_slp_output_feedback` /
  `output_dynamics_of_slp_output_feedback_of_range_eq` formalize the repaired converse theorem. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02658

noncomputable section

open Finset WithLp
open scoped InnerProductSpace ENNReal

/-! ### Converse SLP-OF controller synthesis -/

section ConverseSLPOF

variable {T : ℕ} {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma horizonShiftOp_apply_single_eq_zero_of_ge (A : X →ₗ.[ℝ] U)
    {s t : Fin (T + 1)} (hts : t ≤ s) {v : X}
    (hv : horizonSingle T t v ∈ (horizonShiftOp T A).domain) :
    horizonShiftOp T A ⟨horizonSingle T t v, hv⟩ s = 0 := by
  rw [horizonShiftOp_def]
  split_ifs with hs
  · have hne : Fin.succ ⟨s.val, hs⟩ ≠ t := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_succ] at hval
      have hle : t.val ≤ s.val := hts
      omega
    have hzero :
        (⟨horizonSingle T t v (Fin.succ ⟨s.val, hs⟩),
            (mem_horizonShiftOp_domain.mp hv) ⟨s.val, hs⟩⟩ : A.domain) = 0 :=
      Subtype.ext (horizonSingle_apply_of_ne hne v)
    rw [hzero, LinearPMap.map_zero]
  · rfl

private lemma pcomp_range_le {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (g : F →ₗ.[ℝ] G) (f : E →ₗ.[ℝ] F) : (g.pcomp f).range ≤ g.range := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨x, rfl⟩
  rw [LinearPMap.pcomp_apply]
  exact LinearPMap.apply_mem_range g _

private lemma sub_range_le {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f g : E →ₗ.[ℝ] F} {S : Submodule ℝ F} (hf : f.range ≤ S) (hg : g.range ≤ S) :
    (f - g).range ≤ S := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨x, rfl⟩
  rw [LinearPMap.sub_apply]
  exact S.sub_mem (hf (LinearPMap.apply_mem_range f _)) (hg (LinearPMap.apply_mem_range g _))

/-- Every upper block-triangular closed-loop map $\theta_{xx}$ with domain $\bar{\mathcal{D}}$
satisfying the first SLP-OF equation with causal $\theta_{ux}$ automatically has identity blocks on
the diagonal (`HasIdentityDiag θxx`). -/
theorem SatisfiesSLPOF.hasIdentityDiag_pxx
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hθxx : IsUpperBlockTriangular θxx)
    (hθux : IsUpperBlockTriangular θux)
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy)
    (hdxx : θxx.domain = horizonJointDomain T A B) :
    HasIdentityDiag θxx := by
  intro t v hv
  have hvD : horizonSingle T t v ∈ horizonJointDomain T A B := hdxx ▸ hv
  have heq := hslp.pxx_apply_eq_add_B ⟨horizonSingle T t v, hvD⟩
  have hproj := congrArg (horizonProj T t) heq
  simp only [map_add, horizonProj_apply, horizonSingle_apply_same] at hproj
  have hA0 :
      θxx ⟨horizonShiftOp T A ⟨horizonSingle T t v, mem_shiftA_of_mem_joint hvD⟩,
        hslp.range_A_le_pxx (LinearPMap.apply_mem_range _ _)⟩ t = 0 :=
    hθxx.apply_eq_zero_of_forall_ge _ le_rfl fun r htr ↦
      horizonShiftOp_apply_single_eq_zero_of_ge A htr _
  have hB0 :
      θux ⟨horizonShiftOp T B ⟨horizonSingle T t v, mem_shiftB_of_mem_joint hvD⟩,
        hslp.range_B_le_pux (LinearPMap.apply_mem_range _ _)⟩ t = 0 :=
    hθux.apply_eq_zero_of_forall_ge _ le_rfl fun r htr ↦
      horizonShiftOp_apply_single_eq_zero_of_ge B htr _
  have hv_eq :
      θxx ⟨horizonSingle T t v, hv⟩ t =
        θxx ⟨horizonSingle T t v, hslp.jointDomain_le_pxx hvD⟩ t := rfl
  rw [hv_eq, hproj, hA0, hB0, add_zero, zero_add]

/-- Synthesized output-feedback controller
$\mathcal{K}_y := \theta_{uy} - \theta_{xy}\theta_{xx}^{-1}\theta_{ux}$ constructed from closed-loop
maps $(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy})$. -/
def ofSynthesizedController
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y :=
  θuy - (θxy.pcomp θxx.inverse).pcomp θux

/-- Definitional unfolding of `ofSynthesizedController`. -/
theorem ofSynthesizedController_def
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofSynthesizedController θxx θxy θux θuy =
      θuy - (θxy.pcomp θxx.inverse).pcomp θux := rfl

/-- Exact domain of `ofSynthesizedController θxx θxy θux θuy` under the converse SLP-OF hypotheses.
-/
theorem ofSynthesizedController_domain
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hθxx : IsUpperBlockTriangular θxx)
    (hθux : IsUpperBlockTriangular θux)
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy)
    (hdxx : θxx.domain = horizonJointDomain T A B)
    (hdxy : θxy.domain = horizonJointDomain T A B)
    (hrxx : θxx.range ≤ horizonJointDomain T A B)
    (hrux : θux.range ≤ horizonJointDomain T A B) :
    (ofSynthesizedController θxx θxy θux θuy).domain = θux.domain := by
  have hdiag := hslp.hasIdentityDiag_pxx hθxx hθux hdxx
  have hinv_dom : θxx.inverse.domain = horizonJointDomain T A B := by
    rw [hθxx.inverse_domain_eq_domain hdiag (hdxx.symm ▸ hrxx), hdxx]
  have hinv_ran : θxx.inverse.range = horizonJointDomain T A B := by
    rw [hθxx.inverse_range_eq_domain hdiag, hdxx]
  ext h
  simp only [ofSynthesizedController_def, LinearPMap.sub_domain, Submodule.mem_inf,
    LinearPMap.mem_pcomp_domain]
  constructor
  · rintro ⟨_, hh, _⟩; exact hh
  · intro hh
    have hh_uy : h ∈ θuy.domain := hslp.pux_domain_eq_puy_domain ▸ hh
    have hux_inv : θux ⟨h, hh⟩ ∈ θxx.inverse.domain :=
      hinv_dom.symm ▸ hrux (LinearPMap.apply_mem_range _ _)
    have hinv_xy : θxx.inverse ⟨θux ⟨h, hh⟩, hux_inv⟩ ∈ θxy.domain :=
      hdxy.symm ▸ hinv_ran ▸ LinearPMap.apply_mem_range _ _
    exact ⟨hh_uy, ⟨hh, ⟨hux_inv, hinv_xy⟩⟩⟩

/-- Converse Output-Feedback System Level Parameterization (`closed_loop_of_slp_output_feedback`,
repaired): let $(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy})$ be causal upper
block-triangular operators satisfying `SatisfiesSLPOF A B C θxx θxy θux θuy` with
$\mathscr{R}(\mathcal{A}) \subseteq \bar{\mathcal{D}}$, $\mathscr{R}(\mathcal{C}) \subseteq
\bar{\mathcal{D}}$, $\mathscr{D}(\theta_{xx}) = \mathscr{D}(\theta_{xy}) = \bar{\mathcal{D}}$,
$\mathscr{R}(\theta_{xx}) \subseteq \bar{\mathcal{D}}$, and $\mathscr{R}(\theta_{ux}) \subseteq
\bar{\mathcal{D}}$. Then $\theta_{xx}$ automatically has identity diagonal blocks, trivial kernel,
and full range $\bar{\mathcal{D}}$; the synthesized controller
$\mathcal{K}_y := \mathtt{ofSynthesizedController}\;\theta_{xx}\;\theta_{xy}\;\theta_{ux}\;
\theta_{uy}$ has domain $\mathscr{D}(\theta_{ux})$, is causal upper block-triangular, and satisfies
$\mathscr{R}(\mathcal{K}_y) \subseteq \mathscr{D}(\mathcal{C})$; and for every $(w_x, w_y)$ and
$(x, u)$ satisfying `CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy`, the weak state evolution
equation holds, the fundamental output-feedback identity
$\langle u, h \rangle_{\mathscr{U}} = \langle x, \mathcal{C}\mathcal{K}_y h \rangle_{\mathscr{X}} +
\langle w_y, \mathcal{K}_y h \rangle_{\mathscr{Y}}$ holds on $\mathscr{D}(\mathcal{K}_y)$, and every
weak plant output $y$ satisfying `FullHorizonOutputDynamics C wy x y` satisfies
`FullHorizonFeedback Ky u y`. -/
theorem closed_loop_of_slp_output_feedback
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hθxx : IsUpperBlockTriangular θxx)
    (hθxy : IsUpperBlockTriangular θxy)
    (hθux : IsUpperBlockTriangular θux)
    (hθuy : IsUpperBlockTriangular θuy)
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy)
    (hdxx : θxx.domain = horizonJointDomain T A B)
    (hdxy : θxy.domain = horizonJointDomain T A B)
    (hrxx : θxx.range ≤ horizonJointDomain T A B)
    (hrux : θux.range ≤ horizonJointDomain T A B) :
    let Ky := ofSynthesizedController θxx θxy θux θuy
    HasIdentityDiag θxx ∧
      θxx.ker = ⊥ ∧
      θxx.range = horizonJointDomain T A B ∧
      θxx.inverse.domain = horizonJointDomain T A B ∧
      Ky.domain = θux.domain ∧
      IsUpperBlockTriangular Ky ∧
      Ky.range ≤ (horizonDiagOp T C).domain ∧
      ∀ (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
        (x : HorizonSpace T X) (u : HorizonSpace T U),
        CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy →
        FullHorizonStateDynamics A B wx x u ∧
          (∃ hKyC : Ky.range ≤ (horizonDiagOp T C).domain,
            ∀ h : Ky.domain,
              ⟪u, h.1⟫_ℝ =
                ⟪x, horizonDiagOp T C ⟨Ky h, hKyC (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
                ⟪wy, Ky h⟫_ℝ) ∧
          ∀ y : HorizonSpace T Y,
            FullHorizonOutputDynamics C wy x y → FullHorizonFeedback Ky u y := by
  intro Ky
  have hdiag : HasIdentityDiag θxx := hslp.hasIdentityDiag_pxx hθxx hθux hdxx
  have hker : θxx.ker = ⊥ := hθxx.ker_eq_bot hdiag
  have hran_self : θxx.range ≤ θxx.domain := hdxx.symm ▸ hrxx
  have hran_eq : θxx.range = horizonJointDomain T A B :=
    (hθxx.range_eq_domain hdiag hran_self).trans hdxx
  have hinv_dom : θxx.inverse.domain = horizonJointDomain T A B := by
    rw [hθxx.inverse_domain_eq_domain hdiag hran_self, hdxx]
  have hinv_ran : θxx.inverse.range = horizonJointDomain T A B := by
    rw [hθxx.inverse_range_eq_domain hdiag, hdxx]
  have hinv_tri : IsUpperBlockTriangular θxx.inverse := hθxx.inverse hdiag hran_self
  have hKy_dom : Ky.domain = θux.domain :=
    ofSynthesizedController_domain hθxx hθux hslp hdxx hdxy hrxx hrux
  have hxy_inv_tri : IsUpperBlockTriangular (θxy.pcomp θxx.inverse) :=
    hθxy.pcomp_of_range_le hinv_tri (hdxy.symm ▸ hinv_ran.le)
  have hxy_inv_dom : (θxy.pcomp θxx.inverse).domain = horizonJointDomain T A B := by
    ext z; simp only [LinearPMap.mem_pcomp_domain]
    constructor
    · rintro ⟨hz, _⟩; exact hinv_dom ▸ hz
    · intro hz
      have hz_inv : z ∈ θxx.inverse.domain := hinv_dom.symm ▸ hz
      have hz_xy : θxx.inverse ⟨z, hz_inv⟩ ∈ θxy.domain :=
        hdxy.symm ▸ hinv_ran ▸ LinearPMap.apply_mem_range _ _
      exact ⟨hz_inv, hz_xy⟩
  have hKy_tri : IsUpperBlockTriangular Ky :=
    hθuy.sub (hxy_inv_tri.pcomp_of_range_le hθux (hxy_inv_dom.symm ▸ hrux))
  have hKy_ran_C : Ky.range ≤ (horizonDiagOp T C).domain :=
    sub_range_le hslp.range_puy_le_C
      ((pcomp_range_le _ _).trans ((pcomp_range_le _ _).trans hslp.range_pxy_le_C))
  refine ⟨hdiag, hker, hran_eq, hinv_dom, hKy_dom, hKy_tri, hKy_ran_C, ?_⟩
  intro wx wy x u ⟨htraj_x, htraj_u⟩
  have hstate : FullHorizonStateDynamics A B wx x u := by
    intro f
    have hfA_D :
        horizonShiftOp T A ⟨f.1, mem_shiftA_of_mem_joint f.2⟩ ∈ horizonJointDomain T A B :=
      hrA (LinearPMap.apply_mem_range _ _)
    have hxf := htraj_x f.1 (hdxx.symm ▸ f.2) (hdxy.symm ▸ f.2)
    have hxAf :=
      htraj_x (horizonShiftOp T A ⟨f.1, mem_shiftA_of_mem_joint f.2⟩)
        (hdxx.symm ▸ hfA_D) (hdxy.symm ▸ hfA_D)
    have hBf_ux :
        horizonShiftOp T B ⟨f.1, mem_shiftB_of_mem_joint f.2⟩ ∈ θux.domain :=
      hslp.range_B_le_pux (LinearPMap.apply_mem_range _ _)
    have hBf_uy :
        horizonShiftOp T B ⟨f.1, mem_shiftB_of_mem_joint f.2⟩ ∈ θuy.domain :=
      hslp.range_B_le_puy (LinearPMap.apply_mem_range _ _)
    have huBf := htraj_u _ hBf_ux hBf_uy
    have h1 := hslp.slp_ofa wx f
    have h2 := hslp.slp_ofb wy f
    linarith
  have hfund :
      ∀ h : Ky.domain,
        ⟪u, h.1⟫_ℝ =
          ⟪x, horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
          ⟪wy, Ky h⟫_ℝ := by
    intro h
    have hh_ux : h.1 ∈ θux.domain := hKy_dom ▸ h.2
    have hh_uy : h.1 ∈ θuy.domain := hslp.pux_domain_eq_puy_domain ▸ hh_ux
    have huh := htraj_u h.1 hh_ux hh_uy
    have hux_D : θux ⟨h.1, hh_ux⟩ ∈ horizonJointDomain T A B :=
      hrux (LinearPMap.apply_mem_range _ _)
    have hux_inv : θux ⟨h.1, hh_ux⟩ ∈ θxx.inverse.domain := hinv_dom.symm ▸ hux_D
    have hq_D : θxx.inverse ⟨θux ⟨h.1, hh_ux⟩, hux_inv⟩ ∈ horizonJointDomain T A B :=
      hinv_ran ▸ LinearPMap.apply_mem_range _ _
    let q : horizonJointDomain T A B := ⟨θxx.inverse ⟨θux ⟨h.1, hh_ux⟩, hux_inv⟩, hq_D⟩
    have hq_xx : q.1 ∈ θxx.domain := hdxx.symm ▸ q.2
    have hxx_q : θxx ⟨q.1, hq_xx⟩ = θux ⟨h.1, hh_ux⟩ :=
      hθxx.apply_inverse_apply hdiag hran_self ⟨θux ⟨h.1, hh_ux⟩, hdxx.symm ▸ hux_D⟩
        hux_inv hq_xx
    have hKy_eval :
        Ky h = θuy ⟨h.1, hh_uy⟩ - θxy ⟨q.1, hdxy.symm ▸ q.2⟩ := by
      change (θuy - (θxy.pcomp θxx.inverse).pcomp θux) ⟨h.1, h.2⟩ = _
      rw [LinearPMap.sub_apply, LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]
    have hCKy_D :
        horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩ ∈
          horizonJointDomain T A B :=
      hrC (LinearPMap.apply_mem_range _ _)
    have hxCKy :=
      htraj_x (horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩)
        (hdxx.symm ▸ hCKy_D) (hdxy.symm ▸ hCKy_D)
    have hCq := hslp.C_pxy_eq q
    have hCh := hslp.C_puy_eq ⟨h.1, hh_ux⟩
    have hCKy_split :
        horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩ =
          horizonDiagOp T C ⟨θuy ⟨h.1, hh_uy⟩,
            hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ -
          horizonDiagOp T C ⟨θxy ⟨q.1, hdxy.symm ▸ q.2⟩,
            hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩ := by
      have harg :
          (⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩ :
            (horizonDiagOp T C).domain) =
            ⟨θuy ⟨h.1, hh_uy⟩, hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ -
            ⟨θxy ⟨q.1, hdxy.symm ▸ q.2⟩,
              hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩ :=
        Subtype.ext hKy_eval
      rw [harg, LinearPMap.map_sub]
    have hAq_eq_Aux :
        horizonShiftOp T A ⟨θxx ⟨q.1, hslp.jointDomain_le_pxx q.2⟩,
          hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ =
          horizonShiftOp T A ⟨θux ⟨h.1, hh_ux⟩,
            hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ := by
      congr 1; exact Subtype.ext hxx_q
    have hCKy_eq_q :
        horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩ = q.1 := by
      rw [hCKy_split, hCh, hCq, hAq_eq_Aux]
      have hxx_q' : θxx ⟨q.1, hslp.jointDomain_le_pxx q.2⟩ = θux ⟨h.1, hh_ux⟩ := hxx_q
      rw [hxx_q']; abel
    have hpxx_CKy :
        θxx ⟨horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩,
          hdxx.symm ▸ hCKy_D⟩ = θux ⟨h.1, hh_ux⟩ := by
      have hsub :
          (⟨horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩,
            hdxx.symm ▸ hCKy_D⟩ : θxx.domain) = ⟨q.1, hq_xx⟩ :=
        Subtype.ext hCKy_eq_q
      rw [hsub, hxx_q]
    have hpxy_CKy :
        θxy ⟨horizonDiagOp T C ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩,
          hdxy.symm ▸ hCKy_D⟩ = θxy ⟨q.1, hdxy.symm ▸ q.2⟩ := by
      congr 1; exact Subtype.ext hCKy_eq_q
    have hwy_Ky :
        ⟪wy, Ky h⟫_ℝ = ⟪wy, θuy ⟨h.1, hh_uy⟩⟫_ℝ - ⟪wy, θxy ⟨q.1, hdxy.symm ▸ q.2⟩⟫_ℝ := by
      rw [hKy_eval, inner_sub_right]
    rw [hpxx_CKy, hpxy_CKy] at hxCKy
    linarith
  refine ⟨hstate, ⟨hKy_ran_C, hfund⟩, fun y hout h ↦ ?_⟩
  have h1 := hfund h
  have h2 := hout ⟨Ky h, hKy_ran_C (LinearPMap.apply_mem_range _ _)⟩
  linarith

/-- Converse recovery of weak plant output dynamics when the synthesized controller is surjective
onto $\mathscr{D}(\mathcal{C})$ (`output_dynamics_of_slp_output_feedback_of_range_eq`): if
additionally $\mathscr{R}(\mathcal{K}_y) = \mathscr{D}(\mathcal{C})$ and $y \in \mathscr{Y}$
satisfies `FullHorizonFeedback Ky u y`, then `FullHorizonOutputDynamics C wy x y` holds. -/
theorem output_dynamics_of_slp_output_feedback_of_range_eq
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hθxx : IsUpperBlockTriangular θxx)
    (hθxy : IsUpperBlockTriangular θxy)
    (hθux : IsUpperBlockTriangular θux)
    (hθuy : IsUpperBlockTriangular θuy)
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy)
    (hdxx : θxx.domain = horizonJointDomain T A B)
    (hdxy : θxy.domain = horizonJointDomain T A B)
    (hrxx : θxx.range ≤ horizonJointDomain T A B)
    (hrux : θux.range ≤ horizonJointDomain T A B)
    (hrKy :
      (ofSynthesizedController θxx θxy θux θuy).range = (horizonDiagOp T C).domain)
    {wx : HorizonSpace T X} {wy : HorizonSpace T Y}
    {x : HorizonSpace T X} {u : HorizonSpace T U} {y : HorizonSpace T Y}
    (htraj : CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy)
    (hfb : FullHorizonFeedback (ofSynthesizedController θxx θxy θux θuy) u y) :
    FullHorizonOutputDynamics C wy x y := by
  have hmain := closed_loop_of_slp_output_feedback hrA hrC hθxx hθxy hθux hθuy hslp hdxx hdxy
    hrxx hrux
  rcases (hmain.2.2.2.2.2.2.2 wx wy x u htraj).2.1 with ⟨hKyC, hfund⟩
  intro g
  have hg_mem : g.1 ∈ (ofSynthesizedController θxx θxy θux θuy).range := hrKy.symm ▸ g.2
  rcases LinearPMap.mem_range.mp hg_mem with ⟨h, hh⟩
  have h1 := hfb h
  have h2 := hfund h
  have hCg :
      horizonDiagOp T C ⟨ofSynthesizedController θxx θxy θux θuy h,
        hKyC (LinearPMap.apply_mem_range _ _)⟩ = horizonDiagOp T C g := by
    congr 1; exact Subtype.ext hh
  have hwy : ⟪wy, ofSynthesizedController θxx θxy θux θuy h⟫_ℝ = ⟪wy, g.1⟫_ℝ := by rw [hh]
  have hy : ⟪y, ofSynthesizedController θxx θxy θux θuy h⟫_ℝ = ⟪y, g.1⟫_ℝ := by rw [hh]
  rw [hCg, hwy] at h2
  rw [hy] at h1
  linarith

end ConverseSLPOF

/-! ### Compiled-source range-equality counterexamples -/

section ErrataCounterexamples

/-- Terminal-time vanishing law (`last_coord_zero_of_slp_ofb`): for **any** causal upper
block-triangular closed-loop maps $\theta_{xy}, \theta_{uy}$ satisfying the second SLP-OF equation
(`eq:SLP_OFb`), $(\theta_{xy} \hat{f})^T = 0$ for every $\hat{f} \in \bar{\mathcal{D}}$ because both
shift operators $\mathcal{A}$ and $\mathcal{B}$ vanish at `Fin.last T`. -/
theorem last_coord_zero_of_slp_ofb {T : ℕ} {X U Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hθxy : IsUpperBlockTriangular θxy)
    (hθuy : IsUpperBlockTriangular θuy)
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy)
    (fHat : horizonJointDomain T A B) :
    θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩ (Fin.last T) = 0 := by
  have heq := congrArg (horizonProj T (Fin.last T)) (hslp.pxy_apply_eq fHat)
  simp only [map_add, horizonProj_apply] at heq
  have hA0 :
      θxy ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        hslp.range_A_le_pxy (LinearPMap.apply_mem_range _ _)⟩ (Fin.last T) = 0 :=
    hθxy.apply_eq_zero_of_forall_ge _ le_rfl fun t ht ↦ by
      obtain rfl : t = Fin.last T := le_antisymm (Fin.le_last t) ht
      exact horizonShiftOp_apply_last A _
  have hB0 :
      θuy ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
        hslp.range_B_le_puy (LinearPMap.apply_mem_range _ _)⟩ (Fin.last T) = 0 :=
    hθuy.apply_eq_zero_of_forall_ge _ le_rfl fun t ht ↦ by
      obtain rfl : t = Fin.last T := le_antisymm (Fin.le_last t) ht
      exact horizonShiftOp_apply_last B _
  rw [heq, hA0, hB0, add_zero]

private lemma horizonDiagOp_id_range (T : ℕ) :
    (horizonDiagOp T (LinearPMap.id ℝ ℝ)).range = ⊤ := by
  ext f
  simp only [mem_horizonDiagOp_range, Submodule.mem_top, iff_true]
  intro t
  have ht : f t ∈ (LinearPMap.id ℝ ℝ).domain := by
    rw [LinearPMap.id_domain]; exact Submodule.mem_top
  refine LinearPMap.mem_range.mpr ⟨⟨f t, ht⟩, ?_⟩
  rw [LinearPMap.id_apply]

private lemma horizonJointDomain_id_id (T : ℕ) :
    horizonJointDomain T (LinearPMap.id ℝ ℝ) (LinearPMap.id ℝ ℝ) = ⊤ := by
  ext f; simp

private lemma horizonDiagOp_id_domain (T : ℕ) :
    (horizonDiagOp T (LinearPMap.id ℝ ℝ)).domain = ⊤ := by
  ext g; simp

private lemma isUpperBlockTriangular_id_horizon {T : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] :
    IsUpperBlockTriangular (LinearPMap.id ℝ (HorizonSpace T E)) := by
  refine ⟨fun _ _ _ ↦ by rw [LinearPMap.id_domain]; exact Submodule.mem_top, fun s t v _ hts ↦ ?_⟩
  have hmem : horizonSingle T t v ∈ (LinearPMap.id ℝ (HorizonSpace T E)).domain := by
    rw [LinearPMap.id_domain]; exact Submodule.mem_top
  have hval :
      LinearPMap.id ℝ (HorizonSpace T E) ⟨horizonSingle T t v, hmem⟩ s = 0 := by
    rw [LinearPMap.id_apply, horizonSingle_apply_of_ne (ne_of_gt hts)]
  exact hval

private lemma isUpperBlockTriangular_zero_horizon {T : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :
    IsUpperBlockTriangular (0 : HorizonSpace T E →ₗ.[ℝ] HorizonSpace T F) :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ _ ↦ rfl⟩

/-- Counterexample to the literal range equality $\mathscr{R}(\theta_{xy}) =
\mathscr{R}(\mathcal{K}_y)$ in `arXiv:2410.02658` Section 3.2 (Part I): on $\mathcal{X} =
\mathcal{U} = \mathcal{Y} = \mathbb{R}$ with $T = 1$ and $A = B = C = \mathrm{Id}_{\mathbb{R}}$,
$\mathcal{K}_y = \mathrm{Id}_{\mathscr{U}}$ satisfies every hypothesis of the theorem (including
$\mathscr{R}(\mathcal{C}) = \bar{\mathcal{D}} = \top$), yet no causal closed-loop maps satisfying
SLP-OF can achieve $\mathscr{R}(\theta_{xy}) = \mathscr{R}(\mathcal{K}_y)$. -/
theorem not_exists_slp_of_range_pxy_eq_range_ky :
    let A := LinearPMap.id ℝ ℝ
    let B := LinearPMap.id ℝ ℝ
    let C := LinearPMap.id ℝ ℝ
    let Ky := LinearPMap.id ℝ (HorizonSpace 1 ℝ)
    IsUpperBlockTriangular Ky ∧
      (horizonShiftOp 1 A).range ≤ horizonJointDomain 1 A B ∧
      (horizonDiagOp 1 C).range = horizonJointDomain 1 A B ∧
      (horizonShiftOp 1 B).range ≤ Ky.domain ∧
      Ky.range ≤ (horizonDiagOp 1 C).domain ∧
      ¬ ∃ (θxx θxy θux θuy : HorizonSpace 1 ℝ →ₗ.[ℝ] HorizonSpace 1 ℝ),
          IsUpperBlockTriangular θxy ∧
            IsUpperBlockTriangular θuy ∧
            SatisfiesSLPOF A B C θxx θxy θux θuy ∧
            θxy.domain = horizonJointDomain 1 A B ∧
            θxy.range = Ky.range := by
  intro A B C Ky
  have hD_top : horizonJointDomain 1 A B = ⊤ := horizonJointDomain_id_id 1
  have hC_dom_top : (horizonDiagOp 1 C).domain = ⊤ := horizonDiagOp_id_domain 1
  have hC_ran : (horizonDiagOp 1 C).range = horizonJointDomain 1 A B := by
    rw [horizonDiagOp_id_range 1, hD_top]
  have hKy_dom : Ky.domain = ⊤ := LinearPMap.id_domain ℝ (HorizonSpace 1 ℝ)
  refine ⟨isUpperBlockTriangular_id_horizon, hD_top ▸ le_top, hC_ran,
    hKy_dom ▸ le_top, hC_dom_top ▸ le_top, ?_⟩
  rintro ⟨θxx, θxy, θux, θuy, hθxy, hθuy, hslp, hdxy, hrxy⟩
  have h1_mem : horizonSingle 1 (Fin.last 1) (1 : ℝ) ∈ Ky.range := by simp [Ky]
  rw [← hrxy, LinearPMap.mem_range] at h1_mem
  rcases h1_mem with ⟨f, hf⟩
  have hfD : f.1 ∈ horizonJointDomain 1 A B := hdxy ▸ f.2
  have hzero := last_coord_zero_of_slp_ofb hθxy hθuy hslp ⟨f.1, hfD⟩
  have hf_eq : θxy f = θxy ⟨f.1, hslp.jointDomain_le_pxy hfD⟩ := rfl
  rw [← hf_eq, hf, horizonSingle_apply_same] at hzero
  exact one_ne_zero hzero

/-- Counterexample to the literal range equality $\mathscr{R}(\theta_{ux}) = \bar{\mathcal{D}}$ in
`arXiv:2410.02658` Section 3.2 (Part I): on $\mathcal{X} = \mathcal{U} = \mathcal{Y} = \mathbb{R}$
with $T = 1$, $A = B = C = \mathrm{Id}_{\mathbb{R}}$, and the causal zero controller
$\mathcal{K}_y = 0$, every hypothesis holds (with $\mathscr{R}(\mathcal{C}) = \bar{\mathcal{D}} =
\top$), yet $\mathscr{R}(\theta_{uy}) = \mathscr{R}(\mathcal{K}_y) = \perp$ and the fourth SLP-OF
equation force $\theta_{ux} = 0$, so $\mathscr{R}(\theta_{ux}) = \perp \neq \bar{\mathcal{D}}$. -/
theorem not_exists_slp_of_range_pux_eq_jointDomain :
    let A := LinearPMap.id ℝ ℝ
    let B := LinearPMap.id ℝ ℝ
    let C := LinearPMap.id ℝ ℝ
    let Ky : HorizonSpace 1 ℝ →ₗ.[ℝ] HorizonSpace 1 ℝ := 0
    IsUpperBlockTriangular Ky ∧
      (horizonShiftOp 1 A).range ≤ horizonJointDomain 1 A B ∧
      (horizonDiagOp 1 C).range = horizonJointDomain 1 A B ∧
      (horizonShiftOp 1 B).range ≤ Ky.domain ∧
      Ky.range ≤ (horizonDiagOp 1 C).domain ∧
      ¬ ∃ (θxx θxy θux θuy : HorizonSpace 1 ℝ →ₗ.[ℝ] HorizonSpace 1 ℝ),
          SatisfiesSLPOF A B C θxx θxy θux θuy ∧
            θuy.range = Ky.range ∧
            θux.range = horizonJointDomain 1 A B := by
  intro A B C Ky
  have hD_top : horizonJointDomain 1 A B = ⊤ := horizonJointDomain_id_id 1
  have hC_dom_top : (horizonDiagOp 1 C).domain = ⊤ := horizonDiagOp_id_domain 1
  have hC_ran : (horizonDiagOp 1 C).range = horizonJointDomain 1 A B := by
    rw [horizonDiagOp_id_range 1, hD_top]
  refine ⟨isUpperBlockTriangular_zero_horizon, hD_top ▸ le_top, hC_ran,
    le_top, hC_dom_top ▸ le_top, ?_⟩
  rintro ⟨θxx, θxy, θux, θuy, hslp, hruy, hrux⟩
  have h1_mem : horizonSingle 1 (Fin.last 1) (1 : ℝ) ∈ horizonJointDomain 1 A B := by
    rw [hD_top]; exact Submodule.mem_top
  rw [← hrux, LinearPMap.mem_range] at h1_mem
  rcases h1_mem with ⟨h, hh⟩
  have huy0 : θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩ = 0 := by
    have hmem : θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩ ∈ Ky.range :=
      hruy ▸ LinearPMap.apply_mem_range _ _
    simpa [Ky] using hmem
  have hCu0 :
      horizonDiagOp 1 C ⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
        hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ = 0 := by
    have hsub :
        (⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
          hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ :
            (horizonDiagOp 1 C).domain) = 0 := Subtype.ext huy0
    rw [hsub, LinearPMap.map_zero]
  have heq4 := hslp.pux_apply_eq h
  rw [hCu0, add_zero] at heq4
  have hlast := congrArg (horizonProj 1 (Fin.last 1)) heq4
  simp only [horizonProj_apply, horizonShiftOp_apply_last] at hlast
  rw [hh, horizonSingle_apply_same] at hlast
  exact one_ne_zero hlast

/-- Counterexample to the literal hypothesis $\mathscr{R}(\theta_{xy}) = \mathscr{D}(\mathcal{C})$
in `arXiv:2410.02658` Section 3.2 (Part II): on $\mathcal{X} = \mathcal{U} = \mathcal{Y} =
\mathbb{R}$ with $T = 1$ and $A = B = C = \mathrm{Id}_{\mathbb{R}}$, no causal closed-loop maps can
satisfy SLP-OF together with $\mathscr{D}(\theta_{xy}) = \bar{\mathcal{D}}$ and
$\mathscr{R}(\theta_{xy}) = \mathscr{D}(\mathcal{C})$ (making the literal Part II premise vacuous on
this non-degenerate plant). -/
theorem not_exists_causal_slp_of_range_pxy_eq_domain_c :
    let A := LinearPMap.id ℝ ℝ
    let B := LinearPMap.id ℝ ℝ
    let C := LinearPMap.id ℝ ℝ
    (horizonShiftOp 1 A).range ≤ horizonJointDomain 1 A B ∧
      (horizonDiagOp 1 C).range = horizonJointDomain 1 A B ∧
      ¬ ∃ (θxx θxy θux θuy : HorizonSpace 1 ℝ →ₗ.[ℝ] HorizonSpace 1 ℝ),
          IsUpperBlockTriangular θxy ∧
            IsUpperBlockTriangular θuy ∧
            SatisfiesSLPOF A B C θxx θxy θux θuy ∧
            θxy.domain = horizonJointDomain 1 A B ∧
            θxy.range = (horizonDiagOp 1 C).domain := by
  intro A B C
  have hD_top : horizonJointDomain 1 A B = ⊤ := horizonJointDomain_id_id 1
  have hC_dom_top : (horizonDiagOp 1 C).domain = ⊤ := horizonDiagOp_id_domain 1
  have hC_ran : (horizonDiagOp 1 C).range = horizonJointDomain 1 A B := by
    rw [horizonDiagOp_id_range 1, hD_top]
  refine ⟨hD_top ▸ le_top, hC_ran, ?_⟩
  rintro ⟨θxx, θxy, θux, θuy, hθxy, hθuy, hslp, hdxy, hrxy⟩
  have h1_mem : horizonSingle 1 (Fin.last 1) (1 : ℝ) ∈ (horizonDiagOp 1 C).domain := by
    rw [hC_dom_top]; exact Submodule.mem_top
  rw [← hrxy, LinearPMap.mem_range] at h1_mem
  rcases h1_mem with ⟨f, hf⟩
  have hfD : f.1 ∈ horizonJointDomain 1 A B := hdxy ▸ f.2
  have hzero := last_coord_zero_of_slp_ofb hθxy hθuy hslp ⟨f.1, hfD⟩
  have hf_eq : θxy f = θxy ⟨f.1, hslp.jointDomain_le_pxy hfD⟩ := rfl
  rw [← hf_eq, hf, horizonSingle_apply_same] at hzero
  exact one_ne_zero hzero

/-- Counterexample showing that in Part (II), when $\mathscr{R}(\mathcal{K}_y) \subsetneq
\mathscr{D}(\mathcal{C})$ (such as the valid zero-control closed-loop maps for $\mathcal{K}_y = 0$
on $\mathcal{X} = \mathcal{U} = \mathcal{Y} = \mathbb{R}$, $T = 1$, $A = B = C =
\mathrm{Id}_{\mathbb{R}}$), satisfying `FullHorizonFeedback Ky u y` alone does not imply the plant
observation equation `FullHorizonOutputDynamics C wy x y`. -/
theorem exists_output_not_fullHorizonOutputDynamics_of_feedback_only :
    let A := LinearPMap.id ℝ ℝ
    let B := LinearPMap.id ℝ ℝ
    let C := LinearPMap.id ℝ ℝ
    let Ky : HorizonSpace 1 ℝ →ₗ.[ℝ] HorizonSpace 1 ℝ := 0
    let θxx := ofClosedLoopXX A B C Ky
    let θxy := ofClosedLoopXY A B C Ky
    let θux := ofClosedLoopUX A B C Ky
    let θuy := ofClosedLoopUY A B C Ky
    let y : HorizonSpace 1 ℝ := horizonSingle 1 0 (1 : ℝ)
    SatisfiesSLPOF A B C θxx θxy θux θuy ∧
      CLMOutputFeedbackTraj 0 0 0 0 θxx θxy θux θuy ∧
      FullHorizonFeedback (ofSynthesizedController θxx θxy θux θuy) 0 y ∧
      ¬ FullHorizonOutputDynamics C 0 0 y := by
  intro A B C Ky θxx θxy θux θuy y
  have hD_top : horizonJointDomain 1 A B = ⊤ := horizonJointDomain_id_id 1
  have hC_dom_top : (horizonDiagOp 1 C).domain = ⊤ := horizonDiagOp_id_domain 1
  have hfwd := slp_output_feedback_of_controller (A := A) (B := B) (C := C) (Ky := Ky)
    isUpperBlockTriangular_zero_horizon (hD_top ▸ le_top) (hD_top ▸ le_top) le_top
    (hC_dom_top ▸ le_top)
  rcases hfwd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hslp, hrec, _⟩
  have htraj : CLMOutputFeedbackTraj 0 0 0 0 θxx θxy θux θuy :=
    ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hfb : FullHorizonFeedback (ofSynthesizedController θxx θxy θux θuy) 0 y := by
    rw [ofSynthesizedController_def, hrec]
    intro h
    simp [Ky]
  refine ⟨hslp, htraj, hfb, fun hout ↦ ?_⟩
  have hg_mem : y ∈ (horizonDiagOp 1 C).domain := by rw [hC_dom_top]; exact Submodule.mem_top
  have htest := hout ⟨y, hg_mem⟩
  simp only [inner_zero_left, add_zero] at htest
  rw [horizonSpace_inner_apply, Fin.sum_univ_two] at htest
  have hy0 : y 0 = 1 := horizonSingle_apply_same 0 (1 : ℝ)
  have hy1 : y 1 = 0 := horizonSingle_apply_of_ne (by decide) (1 : ℝ)
  rw [hy0, hy1] at htest
  simp only [real_inner_self_eq_norm_mul_norm, norm_one, norm_zero, mul_zero, add_zero,
    mul_one] at htest
  exact one_ne_zero htest

end ErrataCounterexamples

/-! ### Infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ -/

section InfiniteDimensionalWitness

private def rightShiftSeq (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma rightShiftSeq_memℓp (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (rightShiftSeq x) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp x).summable hp
  rw [← summable_nat_add_iff 1]
  simpa [rightShiftSeq] using hx

/-- Sequence-space right-shift linear isometry on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`),
used to verify infinite-dimensionality and construct nonzero dynamics on an infinite-dimensional
real Hilbert space. -/
private def l2RightShift : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩
  map_add' x y := by
    ext n; cases n with
    | zero =>
      change (0 : ℝ) = (⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩ +
        (⟨rightShiftSeq y, rightShiftSeq_memℓp y⟩ : lp (fun _ : ℕ ↦ ℝ) 2)) 0
      rw [lp.coeFn_add]; simp [rightShiftSeq]
    | succ n =>
      change x n + y n = (⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩ +
        (⟨rightShiftSeq y, rightShiftSeq_memℓp y⟩ : lp (fun _ : ℕ ↦ ℝ) 2)) (n + 1)
      rw [lp.coeFn_add]; rfl
  map_smul' c x := by
    ext n; cases n with
    | zero =>
      change (0 : ℝ) = (c • (⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)) 0
      rw [lp.coeFn_smul]; simp [rightShiftSeq]
    | succ n =>
      change c * x n =
        (c • (⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)) (n + 1)
      rw [lp.coeFn_smul]; rfl
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨rightShiftSeq x, rightShiftSeq_memℓp x⟩
    have h1 := lp.norm_rpow_eq_tsum hp y
    have h2 := lp.norm_rpow_eq_tsum hp x
    have hsumm : Summable fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp y).summable hp
    have htsum : (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ≥0∞).toReal) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [Summable.tsum_eq_zero_add hsumm]
      have hy0 : y 0 = 0 := rfl
      rw [hy0, norm_zero, Real.zero_rpow hp.ne', zero_add]
      rfl
    have hsq : ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [h1, h2, htsum]
    have hy_eq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by simpa using hsq
    have hmul : (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have hy0 : ‖y‖ = 0 := by linarith [lp.norm_nonneg' y, lp.norm_nonneg' x]
      have hx0 : ‖x‖ = 0 := by linarith [lp.norm_nonneg' y, lp.norm_nonneg' x]
      exact hy0.trans hx0.symm

/-- Genuine infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ)
2`) for horizon $T + 1$ (`T ≥ 1`): $\ell^2(\mathbb{N})$ is a complete, non-finite-dimensional real
Hilbert space admitting nonzero operators $A, B, C$ and a nonzero causal controller $\mathcal{K}_y$
whose constructive closed-loop maps $(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy})$ satisfy
all hypotheses and conclusions of both `slp_output_feedback_of_controller` and
`closed_loop_of_slp_output_feedback`. -/
theorem exists_infiniteDimensional_slp_output_feedback_witness (T : ℕ) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (A B C : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
        (Ky : HorizonSpace (T + 1) (lp (fun _ : ℕ ↦ ℝ) 2) →ₗ.[ℝ]
          HorizonSpace (T + 1) (lp (fun _ : ℕ ↦ ℝ) 2)),
        A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ Ky ≠ 0 ∧
        IsUpperBlockTriangular Ky ∧
        (horizonShiftOp (T + 1) A).range ≤ horizonJointDomain (T + 1) A B ∧
        (horizonDiagOp (T + 1) C).range ≤ horizonJointDomain (T + 1) A B ∧
        (horizonShiftOp (T + 1) B).range ≤ Ky.domain ∧
        Ky.range ≤ (horizonDiagOp (T + 1) C).domain ∧
        SatisfiesSLPOF A B C
          (ofClosedLoopXX A B C Ky)
          (ofClosedLoopXY A B C Ky)
          (ofClosedLoopUX A B C Ky)
          (ofClosedLoopUY A B C Ky) ∧
        ofSynthesizedController
          (ofClosedLoopXX A B C Ky)
          (ofClosedLoopXY A B C Ky)
          (ofClosedLoopUX A B C Ky)
          (ofClosedLoopUY A B C Ky) = Ky := by
  refine ⟨?_, ?_⟩
  · intro hfin
    have hsurj : Function.Surjective l2RightShift.toLinearMap :=
      LinearMap.surjective_of_injective l2RightShift.injective
    rcases hsurj (lp.single 2 0 (1 : ℝ)) with ⟨x, hx⟩
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hx
    have hlhs : (l2RightShift.toLinearMap x) 0 = 0 := rfl
    have hrhs : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 1 := by simp
    rw [hlhs, hrhs] at h0
    exact zero_ne_one h0
  · let E := lp (fun _ : ℕ ↦ ℝ) 2
    let A : E →ₗ.[ℝ] E := l2RightShift.toLinearMap.toPMap ⊤
    let B : E →ₗ.[ℝ] E := LinearPMap.id ℝ E
    let C : E →ₗ.[ℝ] E := LinearPMap.id ℝ E
    let Ky : HorizonSpace (T + 1) E →ₗ.[ℝ] HorizonSpace (T + 1) E :=
      LinearPMap.id ℝ (HorizonSpace (T + 1) E)
    have he0 : (lp.single 2 0 (1 : ℝ) : E) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : E ↦ v 0) h0
      simp at h1
    have hA_ne : A ≠ 0 := by
      intro h0
      have hmem : (lp.single 2 0 (1 : ℝ) : E) ∈ A.domain := Submodule.mem_top
      have hval : A ⟨lp.single 2 0 (1 : ℝ), hmem⟩ = 0 :=
        (LinearPMap.ext_iff.mp h0).2 (x := (lp.single 2 0 (1 : ℝ) : E))
          (hf := hmem) (hg := Submodule.mem_top)
      have hcoord := congrArg (fun v : E ↦ v 1) hval
      change (lp.single 2 0 (1 : ℝ) : E) 0 = 0 at hcoord
      simp at hcoord
    have hB_ne : B ≠ 0 := by
      intro h0
      have hmem : (lp.single 2 0 (1 : ℝ) : E) ∈ B.domain := by
        rw [LinearPMap.id_domain]; exact Submodule.mem_top
      have hval : B ⟨lp.single 2 0 (1 : ℝ), hmem⟩ = 0 :=
        (LinearPMap.ext_iff.mp h0).2 (x := (lp.single 2 0 (1 : ℝ) : E))
          (hf := hmem) (hg := Submodule.mem_top)
      rw [LinearPMap.id_apply] at hval
      exact he0 hval
    have hC_ne : C ≠ 0 := hB_ne
    have hKy_ne : Ky ≠ 0 := by
      intro h0
      have hmem : horizonSingle (T + 1) 0 (lp.single 2 0 (1 : ℝ) : E) ∈ Ky.domain := by
        rw [LinearPMap.id_domain]; exact Submodule.mem_top
      have hval :
          Ky ⟨horizonSingle (T + 1) 0 (lp.single 2 0 (1 : ℝ) : E), hmem⟩ = 0 :=
        (LinearPMap.ext_iff.mp h0).2
          (x := horizonSingle (T + 1) 0 (lp.single 2 0 (1 : ℝ) : E))
          (hf := hmem) (hg := Submodule.mem_top)
      rw [LinearPMap.id_apply, horizonSingle_eq_zero_iff] at hval
      exact he0 hval
    have hKy_tri : IsUpperBlockTriangular Ky := isUpperBlockTriangular_id_horizon
    have hKy_dom : Ky.domain = ⊤ := LinearPMap.id_domain ℝ (HorizonSpace (T + 1) E)
    have hD_top : horizonJointDomain (T + 1) A B = ⊤ := by ext f; simp [A, B]
    have hC_top : (horizonDiagOp (T + 1) C).domain = ⊤ := by ext g; simp [C]
    have hfwd := slp_output_feedback_of_controller (A := A) (B := B) (C := C) (Ky := Ky)
      hKy_tri (hD_top ▸ le_top) (hD_top ▸ le_top) (hKy_dom ▸ le_top) (hC_top ▸ le_top)
    rcases hfwd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hslp, hrec, _⟩
    exact ⟨A, B, C, Ky, hA_ne, hB_ne, hC_ne, hKy_ne, hKy_tri, hD_top ▸ le_top, hD_top ▸ le_top,
      hKy_dom ▸ le_top, hC_top ▸ le_top, hslp, hrec⟩

end InfiniteDimensionalWitness

end
end Papers.arxiv_2410_02658
