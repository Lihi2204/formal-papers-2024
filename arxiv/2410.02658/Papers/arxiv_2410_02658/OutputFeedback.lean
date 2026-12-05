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

public import Papers.arxiv_2410_02658.Dynamics

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Output-Feedback System Level Synthesis for Evolution Equations (Forward Parameterization)

This module formalizes the output-feedback System Level Parameterization (SLP-OF) predicate, the
constructive closed-loop maps via the output-feedback return-difference operator, and the forward
closed-loop parameterization theorem under standard Lean axioms for Lauren Conger, Antoine P.
Leeman, and Franca Hoffmann, *Convex Constrained Controller Synthesis for Evolution Equations*
(`arXiv:2410.02658`). The converse controller synthesis theorem, compiled-source range-equality
counterexamples, and $\ell^2(\mathbb{N})$ witness live in
`Papers.arxiv_2410_02658.OutputFeedbackConverse`.

## Main declarations

* `Papers.arxiv_2410_02658.CLMOutputStateTrajectory`,
  `Papers.arxiv_2410_02658.CLMOutputInputTrajectory`,
  `Papers.arxiv_2410_02658.CLMOutputFeedbackTraj`: weak closed-loop map trajectory equations
  parameterizing $(x, u) \in \mathscr{X} \times \mathscr{U}$ from disturbance and observation-noise
  realizations $(w_x, w_y) \in \mathscr{X} \times \mathscr{Y}$ via
  $(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy})$.
* `Papers.arxiv_2410_02658.SatisfiesSLPOF`: the four-equation weak output-feedback System Level
  Parameterization (SLP-OF) predicate together with its domain/range well-formedness conditions and
  operator-level characterizations (`SatisfiesSLPOF.pxx_apply_eq_add_B`,
  `SatisfiesSLPOF.pxy_apply_eq`, `SatisfiesSLPOF.pxx_apply_eq_add_C`,
  `SatisfiesSLPOF.pux_apply_eq`, `SatisfiesSLPOF.pux_B_eq`, `SatisfiesSLPOF.puy_B_eq`,
  `SatisfiesSLPOF.C_pxy_eq`, `SatisfiesSLPOF.C_puy_eq`).
* `Papers.arxiv_2410_02658.ofReturnDiff`, `Papers.arxiv_2410_02658.ofClosedLoopXX`,
  `Papers.arxiv_2410_02658.ofClosedLoopXY`, `Papers.arxiv_2410_02658.ofClosedLoopUX`,
  `Papers.arxiv_2410_02658.ofClosedLoopUY`: constructive output-feedback return-difference
  operator $\tilde{\mathcal{A}} := \mathrm{Id} - \mathcal{A} - \mathcal{C}\mathcal{K}_y\mathcal{B}$
  on $\bar{\mathcal{D}}$ and the four constructive closed-loop maps
  $(\tilde{\mathcal{A}}^{-1}, \mathcal{K}_y\mathcal{B}\tilde{\mathcal{A}}^{-1},
  \tilde{\mathcal{A}}^{-1}\mathcal{C}\mathcal{K}_y,
  \mathcal{K}_y\mathcal{B}\tilde{\mathcal{A}}^{-1}\mathcal{C}\mathcal{K}_y + \mathcal{K}_y)$.
* `Papers.arxiv_2410_02658.slp_output_feedback_of_controller`: forward SLP-OF parameterization
  proving causality, exact domains, sharp range inclusions, the four SLP-OF identities, exact
  controller recovery $\theta_{uy} - \theta_{xy}\theta_{xx}^{-1}\theta_{ux} = \mathcal{K}_y$, and
  closed-loop trajectory parameterization for all disturbances and weak closed-loop solutions.

## Source correspondence

* Section 3.2 (`Output Feedback`, `arxiv.tex` lines 248–291): `CLMOutputStateTrajectory`,
  `CLMOutputInputTrajectory`, `CLMOutputFeedbackTraj`, `SatisfiesSLPOF`,
  `slp_output_feedback_of_controller`.
* Appendix A (`Proof of Theorem 2`, `arxiv.tex` lines 540–615): `ofReturnDiff`, `ofClosedLoopXX`,
  `ofClosedLoopXY`, `ofClosedLoopUX`, `ofClosedLoopUY`, `SatisfiesSLPOF.pux_B_eq`,
  `SatisfiesSLPOF.puy_B_eq`, `SatisfiesSLPOF.C_pxy_eq`, `SatisfiesSLPOF.C_puy_eq`.

## Formalization Notes

* In `arXiv:2410.02658` Section 3.2 (`Theorem 2 (I)`, `arxiv.tex` lines 270–291), the range
  equalities $\mathscr{R}(\theta_{ux}) = \bar{\mathcal{D}}$ and $\mathscr{R}(\theta_{xy}) =
  \mathscr{R}(\theta_{uy}) = \mathscr{R}(\mathcal{K}_y)$ are over-specified; the sharp inclusions
  $\mathscr{R}(\mathcal{C}) \subseteq \bar{\mathcal{D}}$, $\mathscr{R}(\theta_{ux}) \subseteq
  \bar{\mathcal{D}}$, and $\mathscr{R}(\theta_{xy}), \mathscr{R}(\theta_{uy}) \subseteq
  \mathscr{R}(\mathcal{K}_y) \subseteq \mathscr{D}(\mathcal{C})$ hold unconditionally
  (`slp_output_feedback_of_controller`). Explicit counterexamples are proved in
  `Papers.arxiv_2410_02658.OutputFeedbackConverse`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02658

noncomputable section

open Finset WithLp
open scoped InnerProductSpace ENNReal

/-! ### Output-feedback closed-loop map trajectory equations and 4-equation SLP-OF system -/

section SLPOFDefs

variable {T : ℕ} {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Weak output-feedback closed-loop state trajectory equation: for every test trajectory
$f \in \mathscr{D}(\theta_{xx}) \cap \mathscr{D}(\theta_{xy}) \subseteq \mathscr{X}$,
$\langle x, f \rangle_{\mathscr{X}} = \langle w_x, \theta_{xx} f \rangle_{\mathscr{X}} +
\langle w_y, \theta_{xy} f \rangle_{\mathscr{Y}}$. -/
def CLMOutputStateTrajectory (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y) : Prop :=
  ∀ (f : HorizonSpace T X) (hfxx : f ∈ θxx.domain) (hfxy : f ∈ θxy.domain),
    ⟪x, f⟫_ℝ = ⟪wx, θxx ⟨f, hfxx⟩⟫_ℝ + ⟪wy, θxy ⟨f, hfxy⟩⟫_ℝ

/-- Definitional unfolding of `CLMOutputStateTrajectory`. -/
theorem clmOutputStateTrajectory_def (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y) :
    CLMOutputStateTrajectory wx wy x θxx θxy ↔
      ∀ (f : HorizonSpace T X) (hfxx : f ∈ θxx.domain) (hfxy : f ∈ θxy.domain),
        ⟪x, f⟫_ℝ = ⟪wx, θxx ⟨f, hfxx⟩⟫_ℝ + ⟪wy, θxy ⟨f, hfxy⟩⟫_ℝ := Iff.rfl

/-- Weak output-feedback closed-loop input trajectory equation: for every test trajectory
$h \in \mathscr{D}(\theta_{ux}) \cap \mathscr{D}(\theta_{uy}) \subseteq \mathscr{U}$,
$\langle u, h \rangle_{\mathscr{U}} = \langle w_x, \theta_{ux} h \rangle_{\mathscr{X}} +
\langle w_y, \theta_{uy} h \rangle_{\mathscr{Y}}$. -/
def CLMOutputInputTrajectory (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (u : HorizonSpace T U)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) : Prop :=
  ∀ (h : HorizonSpace T U) (hhux : h ∈ θux.domain) (hhuy : h ∈ θuy.domain),
    ⟪u, h⟫_ℝ = ⟪wx, θux ⟨h, hhux⟩⟫_ℝ + ⟪wy, θuy ⟨h, hhuy⟩⟫_ℝ

/-- Definitional unfolding of `CLMOutputInputTrajectory`. -/
theorem clmOutputInputTrajectory_def (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (u : HorizonSpace T U)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    CLMOutputInputTrajectory wx wy u θux θuy ↔
      ∀ (h : HorizonSpace T U) (hhux : h ∈ θux.domain) (hhuy : h ∈ θuy.domain),
        ⟪u, h⟫_ℝ = ⟪wx, θux ⟨h, hhux⟩⟫_ℝ + ⟪wy, θuy ⟨h, hhuy⟩⟫_ℝ := Iff.rfl

/-- Combined weak output-feedback closed-loop state and input trajectory equations for
$(x, u) \in \mathscr{X} \times \mathscr{U}$ driven by $(w_x, w_y) \in \mathscr{X} \times
\mathscr{Y}$. -/
def CLMOutputFeedbackTraj (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) : Prop :=
  CLMOutputStateTrajectory wx wy x θxx θxy ∧ CLMOutputInputTrajectory wx wy u θux θuy

/-- Definitional unfolding of `CLMOutputFeedbackTraj`. -/
@[simp, grind =]
theorem clmOutputFeedbackTraj_iff (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy ↔
      CLMOutputStateTrajectory wx wy x θxx θxy ∧
        CLMOutputInputTrajectory wx wy u θux θuy := Iff.rfl

/-- Unbundled definitional lemma for `CLMOutputFeedbackTraj`. -/
theorem clmOutputFeedbackTraj_def (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
    (x : HorizonSpace T X) (u : HorizonSpace T U)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy ↔
      CLMOutputStateTrajectory wx wy x θxx θxy ∧
        CLMOutputInputTrajectory wx wy u θux θuy := Iff.rfl

lemma mem_shiftA_of_mem_joint {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {f : HorizonSpace T X} (hf : f ∈ horizonJointDomain T A B) :
    f ∈ (horizonShiftOp T A).domain :=
  (horizonJointDomain_def A B ▸ hf).1

lemma mem_shiftB_of_mem_joint {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    {f : HorizonSpace T X} (hf : f ∈ horizonJointDomain T A B) :
    f ∈ (horizonShiftOp T B).domain :=
  (horizonJointDomain_def A B ▸ hf).2

/-- The four-equation weak output-feedback System Level Parameterization (SLP-OF) predicate on
$(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy})$, bundling the domain and range inclusions
needed to evaluate all composite terms together with the four weak inner-product identities for all
$f \in \mathscr{X}$, $g \in \mathscr{Y}$, $\hat{f} \in \bar{\mathcal{D}}$, and
$h \in \mathscr{D}(\theta_{ux})$. -/
structure SatisfiesSLPOF (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) : Prop where
  /-- The joint test domain $\bar{\mathcal{D}}$ is contained in $\mathscr{D}(\theta_{xx})$. -/
  jointDomain_le_pxx : horizonJointDomain T A B ≤ θxx.domain
  /-- The joint test domain $\bar{\mathcal{D}}$ is contained in $\mathscr{D}(\theta_{xy})$. -/
  jointDomain_le_pxy : horizonJointDomain T A B ≤ θxy.domain
  /-- The input closed-loop maps share a common domain
  $\mathscr{D}(\theta_{ux}) = \mathscr{D}(\theta_{uy})$. -/
  pux_domain_eq_puy_domain : θux.domain = θuy.domain
  /-- $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\theta_{xx})$. -/
  range_A_le_pxx : (horizonShiftOp T A).range ≤ θxx.domain
  /-- $\mathscr{R}(\mathcal{A}) \subseteq \mathscr{D}(\theta_{xy})$. -/
  range_A_le_pxy : (horizonShiftOp T A).range ≤ θxy.domain
  /-- $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\theta_{ux})$. -/
  range_B_le_pux : (horizonShiftOp T B).range ≤ θux.domain
  /-- $\mathscr{R}(\theta_{xx}) \subseteq \mathscr{D}(\mathcal{A})$. -/
  range_pxx_le_A : θxx.range ≤ (horizonShiftOp T A).domain
  /-- $\mathscr{R}(\theta_{xy}) \subseteq \mathscr{D}(\mathcal{C})$. -/
  range_pxy_le_C : θxy.range ≤ (horizonDiagOp T C).domain
  /-- $\mathscr{R}(\theta_{ux}) \subseteq \mathscr{D}(\mathcal{A})$. -/
  range_pux_le_A : θux.range ≤ (horizonShiftOp T A).domain
  /-- $\mathscr{R}(\theta_{uy}) \subseteq \mathscr{D}(\mathcal{C})$. -/
  range_puy_le_C : θuy.range ≤ (horizonDiagOp T C).domain
  /-- First SLP-OF weak equation (`eq:SLP_OFa`). -/
  slp_ofa : ∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B),
    ⟪f, θxx ⟨fHat.1, jointDomain_le_pxx fHat.2⟩⟫_ℝ =
      ⟪f, θxx ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        range_A_le_pxx (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪f, θux ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
        range_B_le_pux (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪f, fHat.1⟫_ℝ
  /-- Second SLP-OF weak equation (`eq:SLP_OFb`). -/
  slp_ofb : ∀ (g : HorizonSpace T Y) (fHat : horizonJointDomain T A B),
    ⟪g, θxy ⟨fHat.1, jointDomain_le_pxy fHat.2⟩⟫_ℝ =
      ⟪g, θxy ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        range_A_le_pxy (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪g, θuy ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
        pux_domain_eq_puy_domain ▸ range_B_le_pux (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ
  /-- Third SLP-OF weak equation (`eq:SLP_OFc`). -/
  slp_ofc : ∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B),
    ⟪f, θxx ⟨fHat.1, jointDomain_le_pxx fHat.2⟩⟫_ℝ =
      ⟪f, horizonShiftOp T A ⟨θxx ⟨fHat.1, jointDomain_le_pxx fHat.2⟩,
        range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪f, horizonDiagOp T C ⟨θxy ⟨fHat.1, jointDomain_le_pxy fHat.2⟩,
        range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪f, fHat.1⟫_ℝ
  /-- Fourth SLP-OF weak equation (`eq:SLP_OFd`). -/
  slp_ofd : ∀ (f : HorizonSpace T X) (h : θux.domain),
    ⟪f, θux h⟫_ℝ =
      ⟪f, horizonShiftOp T A ⟨θux h, range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
      ⟪f, horizonDiagOp T C ⟨θuy ⟨h.1, pux_domain_eq_puy_domain ▸ h.2⟩,
        range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ

/-- Unbundled characterization of `SatisfiesSLPOF`. -/
theorem satisfiesSLPOF_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X)
    (θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y)
    (θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X)
    (θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    SatisfiesSLPOF A B C θxx θxy θux θuy ↔
      ∃ (hdxx : horizonJointDomain T A B ≤ θxx.domain)
        (hdxy : horizonJointDomain T A B ≤ θxy.domain)
        (hdu : θux.domain = θuy.domain)
        (hrAxx : (horizonShiftOp T A).range ≤ θxx.domain)
        (hrAxy : (horizonShiftOp T A).range ≤ θxy.domain)
        (hrBux : (horizonShiftOp T B).range ≤ θux.domain)
        (hrxxA : θxx.range ≤ (horizonShiftOp T A).domain)
        (hrxyC : θxy.range ≤ (horizonDiagOp T C).domain)
        (hruxA : θux.range ≤ (horizonShiftOp T A).domain)
        (hruyC : θuy.range ≤ (horizonDiagOp T C).domain),
        (∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B),
          ⟪f, θxx ⟨fHat.1, hdxx fHat.2⟩⟫_ℝ =
            ⟪f, θxx ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
              hrAxx (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪f, θux ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
              hrBux (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪f, fHat.1⟫_ℝ) ∧
        (∀ (g : HorizonSpace T Y) (fHat : horizonJointDomain T A B),
          ⟪g, θxy ⟨fHat.1, hdxy fHat.2⟩⟫_ℝ =
            ⟪g, θxy ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
              hrAxy (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪g, θuy ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
              hdu ▸ hrBux (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ) ∧
        (∀ (f : HorizonSpace T X) (fHat : horizonJointDomain T A B),
          ⟪f, θxx ⟨fHat.1, hdxx fHat.2⟩⟫_ℝ =
            ⟪f, horizonShiftOp T A ⟨θxx ⟨fHat.1, hdxx fHat.2⟩,
              hrxxA (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪f, horizonDiagOp T C ⟨θxy ⟨fHat.1, hdxy fHat.2⟩,
              hrxyC (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪f, fHat.1⟫_ℝ) ∧
        (∀ (f : HorizonSpace T X) (h : θux.domain),
          ⟪f, θux h⟫_ℝ =
            ⟪f, horizonShiftOp T A ⟨θux h, hruxA (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ +
            ⟪f, horizonDiagOp T C ⟨θuy ⟨h.1, hdu ▸ h.2⟩,
              hruyC (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ha, hb, hc, hd⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ha, hb, hc, hd⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ha, hb, hc, hd⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ha, hb, hc, hd⟩⟩

/-- Derived inclusion $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\theta_{uy})$ under
`SatisfiesSLPOF`. -/
theorem SatisfiesSLPOF.range_B_le_puy {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) :
    (horizonShiftOp T B).range ≤ θuy.domain :=
  hslp.pux_domain_eq_puy_domain ▸ hslp.range_B_le_pux

/-! ### Operator-level characterizations of the four SLP-OF equations -/

/-- Operator-level form of the first SLP-OF equation on $\bar{\mathcal{D}}$:
$\theta_{xx} \hat{f} = \theta_{xx}(\mathcal{A}\hat{f}) + \theta_{ux}(\mathcal{B}\hat{f}) +
\hat{f}$. -/
theorem SatisfiesSLPOF.pxx_apply_eq_add_B {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩ =
      θxx ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        hslp.range_A_le_pxx (LinearPMap.apply_mem_range _ _)⟩ +
      θux ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
        hslp.range_B_le_pux (LinearPMap.apply_mem_range _ _)⟩ +
      fHat.1 := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_add_right, inner_add_right]
  exact hslp.slp_ofa f fHat

/-- Rearranged operator identity $\theta_{ux}(\mathcal{B}\hat{f}) =
\theta_{xx}((\mathrm{Id} - \mathcal{A})\hat{f}) - \hat{f}$ for $\hat{f} \in \bar{\mathcal{D}}$. -/
theorem SatisfiesSLPOF.pux_B_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    θux ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
      hslp.range_B_le_pux (LinearPMap.apply_mem_range _ _)⟩ =
      θxx ⟨fHat.1 - horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        θxx.domain.sub_mem (hslp.jointDomain_le_pxx fHat.2)
          (hslp.range_A_le_pxx (LinearPMap.apply_mem_range _ _))⟩ - fHat.1 := by
  have hsub :
      (⟨fHat.1 - horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        θxx.domain.sub_mem (hslp.jointDomain_le_pxx fHat.2)
          (hslp.range_A_le_pxx (LinearPMap.apply_mem_range _ _))⟩ : θxx.domain) =
        ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩ -
        ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
          hslp.range_A_le_pxx (LinearPMap.apply_mem_range _ _)⟩ := rfl
  rw [hsub, LinearPMap.map_sub, hslp.pxx_apply_eq_add_B fHat]
  abel

/-- Operator-level form of the second SLP-OF equation on $\bar{\mathcal{D}}$:
$\theta_{xy} \hat{f} = \theta_{xy}(\mathcal{A}\hat{f}) + \theta_{uy}(\mathcal{B}\hat{f})$. -/
theorem SatisfiesSLPOF.pxy_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩ =
      θxy ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        hslp.range_A_le_pxy (LinearPMap.apply_mem_range _ _)⟩ +
      θuy ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
        hslp.range_B_le_puy (LinearPMap.apply_mem_range _ _)⟩ := by
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [inner_add_right]
  exact hslp.slp_ofb g fHat

/-- Rearranged operator identity $\theta_{uy}(\mathcal{B}\hat{f}) =
\theta_{xy}((\mathrm{Id} - \mathcal{A})\hat{f})$ for $\hat{f} \in \bar{\mathcal{D}}$. -/
theorem SatisfiesSLPOF.puy_B_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    θuy ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
      hslp.range_B_le_puy (LinearPMap.apply_mem_range _ _)⟩ =
      θxy ⟨fHat.1 - horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        θxy.domain.sub_mem (hslp.jointDomain_le_pxy fHat.2)
          (hslp.range_A_le_pxy (LinearPMap.apply_mem_range _ _))⟩ := by
  have hsub :
      (⟨fHat.1 - horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
        θxy.domain.sub_mem (hslp.jointDomain_le_pxy fHat.2)
          (hslp.range_A_le_pxy (LinearPMap.apply_mem_range _ _))⟩ : θxy.domain) =
        ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩ -
        ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
          hslp.range_A_le_pxy (LinearPMap.apply_mem_range _ _)⟩ := rfl
  rw [hsub, LinearPMap.map_sub, hslp.pxy_apply_eq fHat]
  abel

/-- Operator-level form of the third SLP-OF equation on $\bar{\mathcal{D}}$:
$\theta_{xx} \hat{f} = \mathcal{A}(\theta_{xx}\hat{f}) + \mathcal{C}(\theta_{xy}\hat{f}) +
\hat{f}$. -/
theorem SatisfiesSLPOF.pxx_apply_eq_add_C {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩ =
      horizonShiftOp T A ⟨θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩,
        hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ +
      horizonDiagOp T C ⟨θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩,
        hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩ +
      fHat.1 := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_add_right, inner_add_right]
  exact hslp.slp_ofc f fHat

/-- Rearranged operator identity $\mathcal{C}(\theta_{xy}\hat{f}) =
\theta_{xx}\hat{f} - \mathcal{A}(\theta_{xx}\hat{f}) - \hat{f}$ for $\hat{f} \in
\bar{\mathcal{D}}$. -/
theorem SatisfiesSLPOF.C_pxy_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (fHat : horizonJointDomain T A B) :
    horizonDiagOp T C ⟨θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩,
      hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩ =
      θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩ -
      horizonShiftOp T A ⟨θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩,
        hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ -
      fHat.1 := by
  have h := hslp.pxx_apply_eq_add_C fHat
  calc
    horizonDiagOp T C ⟨θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩,
        hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩
      = (horizonShiftOp T A ⟨θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩,
            hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ +
          horizonDiagOp T C ⟨θxy ⟨fHat.1, hslp.jointDomain_le_pxy fHat.2⟩,
            hslp.range_pxy_le_C (LinearPMap.apply_mem_range _ _)⟩ + fHat.1) -
        horizonShiftOp T A ⟨θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩,
          hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ - fHat.1 := by abel
    _ = θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩ -
        horizonShiftOp T A ⟨θxx ⟨fHat.1, hslp.jointDomain_le_pxx fHat.2⟩,
          hslp.range_pxx_le_A (LinearPMap.apply_mem_range _ _)⟩ - fHat.1 := by rw [← h]

/-- Operator-level form of the fourth SLP-OF equation on $\mathscr{D}(\theta_{ux})$:
$\theta_{ux} h = \mathcal{A}(\theta_{ux} h) + \mathcal{C}(\theta_{uy} h)$. -/
theorem SatisfiesSLPOF.pux_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (h : θux.domain) :
    θux h =
      horizonShiftOp T A ⟨θux h, hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ +
      horizonDiagOp T C ⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
        hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_add_right]
  exact hslp.slp_ofd f h

/-- Rearranged operator identity $\mathcal{C}(\theta_{uy} h) =
\theta_{ux} h - \mathcal{A}(\theta_{ux} h)$ for $h \in \mathscr{D}(\theta_{ux})$. -/
theorem SatisfiesSLPOF.C_puy_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {θxx : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X}
    {θxy : HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y}
    {θux : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X}
    {θuy : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hslp : SatisfiesSLPOF A B C θxx θxy θux θuy) (h : θux.domain) :
    horizonDiagOp T C ⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
      hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩ =
      θux h -
      horizonShiftOp T A ⟨θux h, hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ := by
  have h4 := hslp.pux_apply_eq h
  calc
    horizonDiagOp T C ⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
        hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩
      = (horizonShiftOp T A ⟨θux h, hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ +
          horizonDiagOp T C ⟨θuy ⟨h.1, hslp.pux_domain_eq_puy_domain ▸ h.2⟩,
            hslp.range_puy_le_C (LinearPMap.apply_mem_range _ _)⟩) -
        horizonShiftOp T A ⟨θux h, hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ := by abel
    _ = θux h -
        horizonShiftOp T A ⟨θux h, hslp.range_pux_le_A (LinearPMap.apply_mem_range _ _)⟩ := by
        rw [← h4]

end SLPOFDefs

/-! ### Output-feedback return-difference operator and constructive closed-loop maps -/

section ReturnDiffAndCLMs

section Module

variable {T : ℕ} {X U Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

private lemma horizonSingle_mem_horizonJointDomain_of_mem {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U}
    (f : HorizonSpace T X) (t : Fin (T + 1)) (hf : f ∈ horizonJointDomain T A B) :
    horizonSingle T t (f t) ∈ horizonJointDomain T A B := by
  rw [mem_horizonJointDomain] at hf ⊢
  intro r
  by_cases hrt : r.succ = t
  · rw [← hrt, horizonSingle_apply_same]; exact hf r
  · rw [horizonSingle_apply_of_ne hrt]; exact ⟨A.domain.zero_mem, B.domain.zero_mem⟩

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

private lemma add_range_le {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f g : E →ₗ.[ℝ] F} {S : Submodule ℝ F} (hf : f.range ≤ S) (hg : g.range ≤ S) :
    (f + g).range ≤ S := by
  intro y hy
  rcases LinearPMap.mem_range.mp hy with ⟨x, rfl⟩
  rw [LinearPMap.add_apply]
  exact S.add_mem (hf (LinearPMap.apply_mem_range f _)) (hg (LinearPMap.apply_mem_range g _))

/-- Output-feedback return-difference partial linear operator
$\tilde{\mathcal{A}} := \mathrm{Id}|_{\bar{\mathcal{D}}} - \mathcal{A} -
\mathcal{C}\mathcal{K}_y\mathcal{B}$ on `HorizonSpace T X`. -/
def ofReturnDiff (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X :=
  (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
    horizonShiftOp T A -
    ((horizonDiagOp T C).pcomp Ky).pcomp (horizonShiftOp T B)

/-- Definitional unfolding of `ofReturnDiff`. -/
theorem ofReturnDiff_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofReturnDiff A B C Ky =
      (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
        horizonShiftOp T A -
        ((horizonDiagOp T C).pcomp Ky).pcomp (horizonShiftOp T B) := rfl

/-- When $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_y)$ and
$\mathscr{R}(\mathcal{K}_y) \subseteq \mathscr{D}(\mathcal{C})$, the domain of
`ofReturnDiff A B C Ky` equals `horizonJointDomain T A B`. -/
@[simp]
theorem ofReturnDiff_domain_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofReturnDiff A B C Ky).domain = horizonJointDomain T A B := by
  ext f
  simp only [ofReturnDiff_def, LinearPMap.sub_domain, LinearPMap.domRestrict_domain,
    LinearPMap.id_domain, Submodule.mem_inf, Submodule.mem_top, and_true,
    horizonJointDomain_def, LinearPMap.mem_pcomp_domain]
  constructor
  · rintro ⟨⟨⟨hfA, hfB⟩, _⟩, _⟩
    exact ⟨hfA, hfB⟩
  · rintro ⟨hfA, hfB⟩
    have hBf : horizonShiftOp T B ⟨f, hfB⟩ ∈ Ky.domain :=
      hrB (LinearPMap.apply_mem_range _ _)
    have hKyBf : Ky ⟨horizonShiftOp T B ⟨f, hfB⟩, hBf⟩ ∈ (horizonDiagOp T C).domain :=
      hrKy (LinearPMap.apply_mem_range _ _)
    exact ⟨⟨⟨hfA, hfB⟩, hfA⟩, ⟨hfB, ⟨hBf, hKyBf⟩⟩⟩

/-- Pointwise evaluation of `ofReturnDiff A B C Ky` on any domain element:
$\tilde{\mathcal{A}} f = f - \mathcal{A} f - \mathcal{C}(\mathcal{K}_y(\mathcal{B} f))$. -/
theorem ofReturnDiff_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (f : (ofReturnDiff A B C Ky).domain) :
    ofReturnDiff A B C Ky f =
      f.1 -
      horizonShiftOp T A ⟨f.1, f.2.1.2⟩ -
      horizonDiagOp T C
        ⟨Ky ⟨horizonShiftOp T B ⟨f.1, LinearPMap.pcomp_domain_le _ _ f.2.2⟩,
            LinearPMap.pcomp_domain_le _ _
              (LinearPMap.apply_mem_domain_of_mem_pcomp_domain f.2.2)⟩,
          LinearPMap.apply_mem_domain_of_mem_pcomp_domain
            (LinearPMap.apply_mem_domain_of_mem_pcomp_domain f.2.2)⟩ := by
  change
    ((LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
        horizonShiftOp T A -
        ((horizonDiagOp T C).pcomp Ky).pcomp (horizonShiftOp T B))
      ⟨f.1, f.2⟩ = _
  rw [LinearPMap.sub_apply, LinearPMap.sub_apply]
  have hid_mem : f.1 ∈ (LinearPMap.id ℝ (HorizonSpace T X)).domain := by
    rw [LinearPMap.id_domain]; exact Submodule.mem_top
  have hid :
      (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) ⟨f.1, f.2.1.1⟩ =
        LinearPMap.id ℝ (HorizonSpace T X) ⟨f.1, hid_mem⟩ :=
    LinearPMap.domRestrict_apply rfl
  rw [hid, LinearPMap.id_apply, LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]

/-- Evaluation of `ofReturnDiff A B C Ky` on `f : horizonJointDomain T A B` under the range
compatibility hypotheses `hrB` and `hrKy`. -/
theorem ofReturnDiff_apply_jointDomain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain)
    (f : horizonJointDomain T A B)
    (hfRD : f.1 ∈ (ofReturnDiff A B C Ky).domain) :
    ofReturnDiff A B C Ky ⟨f.1, hfRD⟩ =
      f.1 -
      horizonShiftOp T A ⟨f.1, f.2.1⟩ -
      horizonDiagOp T C
        ⟨Ky ⟨horizonShiftOp T B ⟨f.1, f.2.2⟩,
            hrB (LinearPMap.apply_mem_range _ _)⟩,
          hrKy (LinearPMap.apply_mem_range _ _)⟩ := by
  have heq := ofReturnDiff_apply_eq ⟨f.1, hfRD⟩
  have h1 :
      horizonShiftOp T A ⟨f.1, hfRD.1.2⟩ =
        horizonShiftOp T A ⟨f.1, f.2.1⟩ := rfl
  have hKy_eq :
      Ky ⟨horizonShiftOp T B ⟨f.1, LinearPMap.pcomp_domain_le _ _ hfRD.2⟩,
          LinearPMap.pcomp_domain_le _ _ (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hfRD.2)⟩ =
        Ky ⟨horizonShiftOp T B ⟨f.1, f.2.2⟩,
          hrB (LinearPMap.apply_mem_range _ _)⟩ := by
    congr 1
  have h2 :
      horizonDiagOp T C
        ⟨Ky ⟨horizonShiftOp T B ⟨f.1, LinearPMap.pcomp_domain_le _ _ hfRD.2⟩,
            LinearPMap.pcomp_domain_le _ _
              (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hfRD.2)⟩,
          LinearPMap.apply_mem_domain_of_mem_pcomp_domain
            (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hfRD.2)⟩ =
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨f.1, f.2.2⟩,
              hrB (LinearPMap.apply_mem_range _ _)⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ := by
    congr 1
  rw [heq, h1, h2]

/-- When `Ky` is upper block-triangular and satisfies the range inclusions `hrB` and `hrKy`,
`ofReturnDiff A B C Ky` is upper block-triangular. -/
theorem isUpperBlockTriangular_ofReturnDiff {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    IsUpperBlockTriangular (ofReturnDiff A B C Ky) := by
  rw [ofReturnDiff_def]
  have hId :
      IsUpperBlockTriangular
        ((LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B)) :=
    isUpperBlockTriangular_id_domRestrict horizonSingle_mem_horizonJointDomain_of_mem
  have hCKy : IsUpperBlockTriangular ((horizonDiagOp T C).pcomp Ky) :=
    (isUpperBlockTriangular_horizonDiagOp C).pcomp_of_range_le hKy hrKy
  have hCKyRange : ((horizonDiagOp T C).pcomp Ky).domain = Ky.domain := by
    ext g; simp only [LinearPMap.mem_pcomp_domain]
    exact ⟨fun ⟨hg, _⟩ ↦ hg, fun hg ↦ ⟨hg, hrKy (LinearPMap.apply_mem_range _ _)⟩⟩
  have hCKyB : IsUpperBlockTriangular (((horizonDiagOp T C).pcomp Ky).pcomp (horizonShiftOp T B)) :=
    hCKy.pcomp_of_range_le (isUpperBlockTriangular_horizonShiftOp B) (hCKyRange.symm ▸ hrB)
  exact (hId.sub (isUpperBlockTriangular_horizonShiftOp A)).sub hCKyB

/-- When `Ky` is upper block-triangular, `ofReturnDiff A B C Ky` has identity blocks on the
diagonal (`HasIdentityDiag`). -/
theorem hasIdentityDiag_ofReturnDiff {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky) :
    HasIdentityDiag (ofReturnDiff A B C Ky) := by
  rw [ofReturnDiff_def]
  have h1 :
      HasIdentityDiag
        ((LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) -
          horizonShiftOp T A) :=
    (hasIdentityDiag_id_domRestrict (horizonJointDomain T A B)).sub_of_diag_zero fun t v hv ↦
      horizonShiftOp_apply_single_eq_zero_of_ge A le_rfl hv
  refine h1.sub_of_diag_zero fun t v hv ↦ ?_
  rw [LinearPMap.pcomp_apply, LinearPMap.pcomp_apply, horizonDiagOp_apply]
  have hB :
      ∀ r : Fin (T + 1), t ≤ r →
        horizonShiftOp T B ⟨horizonSingle T t v, LinearPMap.pcomp_domain_le _ _ hv⟩ r = 0 :=
    fun r htr ↦ horizonShiftOp_apply_single_eq_zero_of_ge B htr _
  have hKy0 :
      Ky ⟨horizonShiftOp T B ⟨horizonSingle T t v, LinearPMap.pcomp_domain_le _ _ hv⟩,
          LinearPMap.pcomp_domain_le _ _
            (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hv)⟩ t = 0 :=
    hKy.apply_eq_zero_of_forall_ge _ le_rfl hB
  have hsub0 :
      (⟨(Ky ⟨horizonShiftOp T B ⟨horizonSingle T t v, LinearPMap.pcomp_domain_le _ _ hv⟩,
          LinearPMap.pcomp_domain_le _ _
            (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hv)⟩) t,
        (mem_horizonDiagOp_domain.mp
          (LinearPMap.apply_mem_domain_of_mem_pcomp_domain
            (LinearPMap.apply_mem_domain_of_mem_pcomp_domain hv))) t⟩ : C.domain) = 0 :=
    Subtype.ext hKy0
  rw [hsub0, LinearPMap.map_zero]

/-- When $\mathscr{R}(\mathcal{A}) \subseteq \bar{\mathcal{D}}$ and
$\mathscr{R}(\mathcal{C}) \subseteq \bar{\mathcal{D}}$, the range of `ofReturnDiff A B C Ky` is
contained in `horizonJointDomain T A B`. -/
theorem ofReturnDiff_range_le {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B) :
    (ofReturnDiff A B C Ky).range ≤ horizonJointDomain T A B := by
  rw [ofReturnDiff_def]
  refine sub_range_le (sub_range_le ?_ hrA) ?_
  · intro y hy
    rcases LinearPMap.mem_range.mp hy with ⟨f, rfl⟩
    have hid_mem : f.1 ∈ (LinearPMap.id ℝ (HorizonSpace T X)).domain := by
      rw [LinearPMap.id_domain]; exact Submodule.mem_top
    have hid :
        (LinearPMap.id ℝ (HorizonSpace T X)).domRestrict (horizonJointDomain T A B) f =
          LinearPMap.id ℝ (HorizonSpace T X) ⟨f.1, hid_mem⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [hid, LinearPMap.id_apply]
    exact f.2.1
  · exact (pcomp_range_le _ _).trans ((pcomp_range_le _ _).trans hrC)

/-- Constructive output-feedback state-to-state closed-loop map
$\theta_{xx} := \tilde{\mathcal{A}}^{-1}$. -/
def ofClosedLoopXX (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T X →ₗ.[ℝ] HorizonSpace T X :=
  (ofReturnDiff A B C Ky).inverse

/-- Definitional unfolding of `ofClosedLoopXX`. -/
theorem ofClosedLoopXX_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofClosedLoopXX A B C Ky = (ofReturnDiff A B C Ky).inverse := rfl

/-- Constructive output-feedback noise-to-state closed-loop map
$\theta_{xy} := \mathcal{K}_y\mathcal{B}\tilde{\mathcal{A}}^{-1}$. -/
def ofClosedLoopXY (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T X →ₗ.[ℝ] HorizonSpace T Y :=
  (Ky.pcomp (horizonShiftOp T B)).pcomp (ofClosedLoopXX A B C Ky)

/-- Definitional unfolding of `ofClosedLoopXY`. -/
theorem ofClosedLoopXY_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofClosedLoopXY A B C Ky = (Ky.pcomp (horizonShiftOp T B)).pcomp (ofClosedLoopXX A B C Ky) :=
  rfl

/-- Constructive output-feedback disturbance-to-input closed-loop map
$\theta_{ux} := \tilde{\mathcal{A}}^{-1}\mathcal{C}\mathcal{K}_y$. -/
def ofClosedLoopUX (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T U →ₗ.[ℝ] HorizonSpace T X :=
  ((ofClosedLoopXX A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky

/-- Definitional unfolding of `ofClosedLoopUX`. -/
theorem ofClosedLoopUX_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofClosedLoopUX A B C Ky = ((ofClosedLoopXX A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky :=
  rfl

/-- Constructive output-feedback noise-to-input closed-loop map
$\theta_{uy} := \mathcal{K}_y\mathcal{B}\tilde{\mathcal{A}}^{-1}\mathcal{C}\mathcal{K}_y +
\mathcal{K}_y$. -/
def ofClosedLoopUY (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y :=
  ((ofClosedLoopXY A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky + Ky

/-- Definitional unfolding of `ofClosedLoopUY`. -/
theorem ofClosedLoopUY_def (A : X →ₗ.[ℝ] X) (B : X →ₗ.[ℝ] U) (C : Y →ₗ.[ℝ] X)
    (Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y) :
    ofClosedLoopUY A B C Ky =
      ((ofClosedLoopXY A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky + Ky := rfl

end Module

end ReturnDiffAndCLMs

/-! ### Forward SLP-OF parameterization from a causal output-feedback controller -/

section ForwardSLPOF

variable {T : ℕ} {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact domain of `ofClosedLoopXX A B C Ky`. -/
@[simp]
theorem ofClosedLoopXX_domain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofClosedLoopXX A B C Ky).domain = horizonJointDomain T A B := by
  have hdom := ofReturnDiff_domain_eq (A := A) hrB hrKy
  have htri := isUpperBlockTriangular_ofReturnDiff (A := A) (C := C) hKy hrB hrKy
  have hdiag := hasIdentityDiag_ofReturnDiff (A := A) (B := B) (C := C) hKy
  have hrange : (ofReturnDiff A B C Ky).range ≤ (ofReturnDiff A B C Ky).domain :=
    hdom.symm ▸ ofReturnDiff_range_le hrA hrC
  rw [ofClosedLoopXX_def, htri.inverse_domain_eq_domain hdiag hrange, hdom]

/-- Exact range of `ofClosedLoopXX A B C Ky`. -/
@[simp]
theorem ofClosedLoopXX_range {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofClosedLoopXX A B C Ky).range = horizonJointDomain T A B := by
  rw [ofClosedLoopXX_def,
    (isUpperBlockTriangular_ofReturnDiff hKy hrB hrKy).inverse_range_eq_domain
      (hasIdentityDiag_ofReturnDiff hKy),
    ofReturnDiff_domain_eq hrB hrKy]

/-- Exact domain of `ofClosedLoopXY A B C Ky`. -/
@[simp]
theorem ofClosedLoopXY_domain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofClosedLoopXY A B C Ky).domain = horizonJointDomain T A B := by
  have hxxDom := ofClosedLoopXX_domain hKy hrA hrC hrB hrKy
  have hxxRan := ofClosedLoopXX_range (A := A) hKy hrB hrKy
  ext f
  simp only [ofClosedLoopXY_def, LinearPMap.mem_pcomp_domain]
  constructor
  · rintro ⟨hf, _⟩; exact hxxDom ▸ hf
  · intro hf
    have hfxx : f ∈ (ofClosedLoopXX A B C Ky).domain := hxxDom.symm ▸ hf
    have h1 : ofClosedLoopXX A B C Ky ⟨f, hfxx⟩ ∈ horizonJointDomain T A B :=
      hxxRan ▸ LinearPMap.apply_mem_range _ _
    have hB : ofClosedLoopXX A B C Ky ⟨f, hfxx⟩ ∈ (horizonShiftOp T B).domain :=
      mem_shiftB_of_mem_joint h1
    exact ⟨hfxx, ⟨hB, hrB (LinearPMap.apply_mem_range _ _)⟩⟩

/-- Exact domain of `ofClosedLoopUX A B C Ky`. -/
@[simp]
theorem ofClosedLoopUX_domain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofClosedLoopUX A B C Ky).domain = Ky.domain := by
  have hxxDom := ofClosedLoopXX_domain hKy hrA hrC hrB hrKy
  ext h
  simp only [ofClosedLoopUX_def, LinearPMap.mem_pcomp_domain]
  constructor
  · rintro ⟨hh, _⟩; exact hh
  · intro hh
    have hC : Ky ⟨h, hh⟩ ∈ (horizonDiagOp T C).domain := hrKy (LinearPMap.apply_mem_range _ _)
    have hxx : horizonDiagOp T C ⟨Ky ⟨h, hh⟩, hC⟩ ∈ (ofClosedLoopXX A B C Ky).domain :=
      hxxDom.symm ▸ hrC (LinearPMap.apply_mem_range _ _)
    exact ⟨hh, ⟨hC, hxx⟩⟩

/-- Exact domain of `ofClosedLoopUY A B C Ky`. -/
@[simp]
theorem ofClosedLoopUY_domain {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    (ofClosedLoopUY A B C Ky).domain = Ky.domain := by
  have hxyDom := ofClosedLoopXY_domain hKy hrA hrC hrB hrKy
  ext h
  simp only [ofClosedLoopUY_def, LinearPMap.add_domain, Submodule.mem_inf,
    LinearPMap.mem_pcomp_domain]
  constructor
  · rintro ⟨_, hh⟩; exact hh
  · intro hh
    have hC : Ky ⟨h, hh⟩ ∈ (horizonDiagOp T C).domain := hrKy (LinearPMap.apply_mem_range _ _)
    have hxy : horizonDiagOp T C ⟨Ky ⟨h, hh⟩, hC⟩ ∈ (ofClosedLoopXY A B C Ky).domain :=
      hxyDom.symm ▸ hrC (LinearPMap.apply_mem_range _ _)
    exact ⟨⟨hh, ⟨hC, hxy⟩⟩, hh⟩

private lemma ofClosedLoopUX_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    {h : HorizonSpace T U} (hh : h ∈ (ofClosedLoopUX A B C Ky).domain)
    (hhKy : h ∈ Ky.domain) (hC : Ky ⟨h, hhKy⟩ ∈ (horizonDiagOp T C).domain)
    (hxx : horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hC⟩ ∈ (ofClosedLoopXX A B C Ky).domain) :
    ofClosedLoopUX A B C Ky ⟨h, hh⟩ =
      ofClosedLoopXX A B C Ky ⟨horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hC⟩, hxx⟩ := by
  change (((ofClosedLoopXX A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky) ⟨h, hh⟩ = _
  rw [LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]

private lemma ofClosedLoopXY_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    {f : HorizonSpace T X} (hf : f ∈ (ofClosedLoopXY A B C Ky).domain)
    (hfxx : f ∈ (ofClosedLoopXX A B C Ky).domain)
    (hB : ofClosedLoopXX A B C Ky ⟨f, hfxx⟩ ∈ (horizonShiftOp T B).domain)
    (hKyB :
      horizonShiftOp T B ⟨ofClosedLoopXX A B C Ky ⟨f, hfxx⟩, hB⟩ ∈ Ky.domain) :
    ofClosedLoopXY A B C Ky ⟨f, hf⟩ =
      Ky ⟨horizonShiftOp T B ⟨ofClosedLoopXX A B C Ky ⟨f, hfxx⟩, hB⟩, hKyB⟩ := by
  change ((Ky.pcomp (horizonShiftOp T B)).pcomp (ofClosedLoopXX A B C Ky)) ⟨f, hf⟩ = _
  rw [LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]

private lemma ofClosedLoopUY_apply_eq {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    {h : HorizonSpace T U} (hh : h ∈ (ofClosedLoopUY A B C Ky).domain)
    (hhKy : h ∈ Ky.domain) (hC : Ky ⟨h, hhKy⟩ ∈ (horizonDiagOp T C).domain)
    (hxy : horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hC⟩ ∈ (ofClosedLoopXY A B C Ky).domain) :
    ofClosedLoopUY A B C Ky ⟨h, hh⟩ =
      ofClosedLoopXY A B C Ky ⟨horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hC⟩, hxy⟩ +
        Ky ⟨h, hhKy⟩ := by
  change (((ofClosedLoopXY A B C Ky).pcomp (horizonDiagOp T C)).pcomp Ky + Ky) ⟨h, hh⟩ = _
  rw [LinearPMap.add_apply, LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]

private lemma forward_slp_eqs
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    SatisfiesSLPOF A B C
      (ofClosedLoopXX A B C Ky)
      (ofClosedLoopXY A B C Ky)
      (ofClosedLoopUX A B C Ky)
      (ofClosedLoopUY A B C Ky) := by
  have hRD_dom := ofReturnDiff_domain_eq (A := A) hrB hrKy
  have hRD_tri := isUpperBlockTriangular_ofReturnDiff (A := A) (C := C) hKy hrB hrKy
  have hRD_diag := hasIdentityDiag_ofReturnDiff (A := A) (B := B) (C := C) hKy
  have hRD_ran : (ofReturnDiff A B C Ky).range ≤ (ofReturnDiff A B C Ky).domain :=
    hRD_dom.symm ▸ ofReturnDiff_range_le hrA hrC
  have hxx_dom := ofClosedLoopXX_domain hKy hrA hrC hrB hrKy
  have hxx_ran := ofClosedLoopXX_range (A := A) hKy hrB hrKy
  have hxy_dom := ofClosedLoopXY_domain hKy hrA hrC hrB hrKy
  have hux_dom := ofClosedLoopUX_domain hKy hrA hrC hrB hrKy
  have huy_dom := ofClosedLoopUY_domain hKy hrA hrC hrB hrKy
  have hux_ran : (ofClosedLoopUX A B C Ky).range ≤ horizonJointDomain T A B :=
    hxx_ran ▸ (pcomp_range_le _ _).trans (pcomp_range_le _ _)
  have hxy_ran : (ofClosedLoopXY A B C Ky).range ≤ Ky.range :=
    (pcomp_range_le _ _).trans (pcomp_range_le _ _)
  have huy_ran : (ofClosedLoopUY A B C Ky).range ≤ Ky.range :=
    add_range_le ((pcomp_range_le _ _).trans ((pcomp_range_le _ _).trans hxy_ran)) le_rfl
  have hLeftInv :
      ∀ (x : horizonJointDomain T A B) (hRDx : x.1 ∈ (ofReturnDiff A B C Ky).domain)
        (hxx : ofReturnDiff A B C Ky ⟨x.1, hRDx⟩ ∈ (ofClosedLoopXX A B C Ky).domain),
        ofClosedLoopXX A B C Ky ⟨ofReturnDiff A B C Ky ⟨x.1, hRDx⟩, hxx⟩ = x.1 :=
    fun x hRDx hxx ↦ hRD_tri.inverse_apply_apply hRD_diag ⟨x.1, hRDx⟩ hxx
  have hRightInv :
      ∀ (y : horizonJointDomain T A B) (hy : y.1 ∈ (ofClosedLoopXX A B C Ky).domain)
        (hMy : ofClosedLoopXX A B C Ky ⟨y.1, hy⟩ ∈ (ofReturnDiff A B C Ky).domain),
        ofReturnDiff A B C Ky ⟨ofClosedLoopXX A B C Ky ⟨y.1, hy⟩, hMy⟩ = y.1 := fun y hy hMy ↦
    hRD_tri.apply_inverse_apply hRD_diag hRD_ran ⟨y.1, hRD_dom.symm ▸ y.2⟩ hy hMy
  refine
    { jointDomain_le_pxx := hxx_dom.symm.le
      jointDomain_le_pxy := hxy_dom.symm.le
      pux_domain_eq_puy_domain := hux_dom.trans huy_dom.symm
      range_A_le_pxx := hrA.trans hxx_dom.symm.le
      range_A_le_pxy := hrA.trans hxy_dom.symm.le
      range_B_le_pux := hrB.trans hux_dom.symm.le
      range_pxx_le_A := hxx_ran.le.trans (horizonJointDomain_def A B ▸ inf_le_left)
      range_pxy_le_C := hxy_ran.trans hrKy
      range_pux_le_A := hux_ran.trans (horizonJointDomain_def A B ▸ inf_le_left)
      range_puy_le_C := huy_ran.trans hrKy
      slp_ofa := ?_
      slp_ofb := ?_
      slp_ofc := ?_
      slp_ofd := ?_ }
  · intro f fHat
    have hfRD : fHat.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm.le fHat.2
    have hRDf := ofReturnDiff_apply_jointDomain hrB hrKy fHat hfRD
    have hRD_mem : ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩ ∈
        (ofClosedLoopXX A B C Ky).domain :=
      hxx_dom.symm.le (ofReturnDiff_range_le hrA hrC (LinearPMap.apply_mem_range _ _))
    have hL := hLeftInv fHat hfRD hRD_mem
    have hA_mem : horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩ ∈
        (ofClosedLoopXX A B C Ky).domain := hxx_dom.symm.le (hrA (LinearPMap.apply_mem_range _ _))
    have hBf_mem : horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩ ∈ Ky.domain :=
      hrB (LinearPMap.apply_mem_range _ _)
    have hCKyB_mem :
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ ∈ (ofClosedLoopXX A B C Ky).domain :=
      hxx_dom.symm.le (hrC (LinearPMap.apply_mem_range _ _))
    have huxB_eq :
        ofClosedLoopUX A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
          (hrB.trans hux_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ =
          ofClosedLoopXX A B C Ky ⟨horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩, hCKyB_mem⟩ :=
      ofClosedLoopUX_apply_eq _ hBf_mem (hrKy (LinearPMap.apply_mem_range _ _)) hCKyB_mem
    have hsub_eq :
        (⟨ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩, hRD_mem⟩ :
          (ofClosedLoopXX A B C Ky).domain) =
          ⟨fHat.1, hxx_dom.symm.le fHat.2⟩ -
          ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩, hA_mem⟩ -
          ⟨horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩, hCKyB_mem⟩ := Subtype.ext hRDf
    rw [hsub_eq, LinearPMap.map_sub, LinearPMap.map_sub] at hL
    have hL' :
        ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩ -
          ofClosedLoopXX A B C Ky ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
            (hrA.trans hxx_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ -
          ofClosedLoopUX A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
            (hrB.trans hux_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ = fHat.1 := by
      rw [huxB_eq]; exact hL
    have hsum :
        ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩ =
          ofClosedLoopXX A B C Ky ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
            (hrA.trans hxx_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ +
          ofClosedLoopUX A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
            (hrB.trans hux_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ + fHat.1 := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hL'
      rw [hL']; abel
    have hinner := congrArg (fun v : HorizonSpace T X ↦ ⟪f, v⟫_ℝ) hsum
    simpa [inner_add_right] using hinner
  · intro g fHat
    have hfRD : fHat.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm.le fHat.2
    have hRDf := ofReturnDiff_apply_jointDomain hrB hrKy fHat hfRD
    have hRD_mem : ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩ ∈
        (ofClosedLoopXX A B C Ky).domain :=
      hxx_dom.symm.le (ofReturnDiff_range_le hrA hrC (LinearPMap.apply_mem_range _ _))
    have hL := hLeftInv fHat hfRD hRD_mem
    have hRD_xy : ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩ ∈
        (ofClosedLoopXY A B C Ky).domain :=
      hxy_dom.symm.le (ofReturnDiff_range_le hrA hrC (LinearPMap.apply_mem_range _ _))
    have hfB_xx :
        ofClosedLoopXX A B C Ky ⟨ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩, hRD_mem⟩ ∈
          (horizonShiftOp T B).domain :=
      mem_shiftB_of_mem_joint (hxx_ran.le (LinearPMap.apply_mem_range _ _))
    have hBf_mem : horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩ ∈ Ky.domain :=
      hrB (LinearPMap.apply_mem_range _ _)
    have hB_eq :
        horizonShiftOp T B
          ⟨ofClosedLoopXX A B C Ky ⟨ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩,
              hRD_mem⟩, hfB_xx⟩ =
          horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩ := by
      congr 1; exact Subtype.ext hL
    have hxy_RD :
        ofClosedLoopXY A B C Ky ⟨ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩, hRD_xy⟩ =
          Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩ := by
      rw [ofClosedLoopXY_apply_eq hRD_xy hRD_mem hfB_xx (hrB (LinearPMap.apply_mem_range _ _))]
      congr 1; exact Subtype.ext hB_eq
    have hA_xy : horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩ ∈
        (ofClosedLoopXY A B C Ky).domain :=
      hxy_dom.symm.le (hrA (LinearPMap.apply_mem_range _ _))
    have hCKyB_xy :
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ ∈ (ofClosedLoopXY A B C Ky).domain :=
      hxy_dom.symm.le (hrC (LinearPMap.apply_mem_range _ _))
    have huy_dom_mem :
        horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩ ∈
          (ofClosedLoopUY A B C Ky).domain :=
      (hux_dom.trans huy_dom.symm).le
        ((hrB.trans hux_dom.symm.le) (LinearPMap.apply_mem_range _ _))
    have huyB_eq :
        ofClosedLoopUY A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
          huy_dom_mem⟩ =
          ofClosedLoopXY A B C Ky ⟨horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩, hCKyB_xy⟩ +
          Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩ :=
      ofClosedLoopUY_apply_eq huy_dom_mem hBf_mem (hrKy (LinearPMap.apply_mem_range _ _)) hCKyB_xy
    have hsub_xy :
        (⟨ofReturnDiff A B C Ky ⟨fHat.1, hfRD⟩, hRD_xy⟩ :
          (ofClosedLoopXY A B C Ky).domain) =
          ⟨fHat.1, hxy_dom.symm.le fHat.2⟩ -
          ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩, hA_xy⟩ -
          ⟨horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩, hBf_mem⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩, hCKyB_xy⟩ := Subtype.ext hRDf
    rw [hsub_xy, LinearPMap.map_sub, LinearPMap.map_sub] at hxy_RD
    have hsum :
        ofClosedLoopXY A B C Ky ⟨fHat.1, hxy_dom.symm.le fHat.2⟩ =
          ofClosedLoopXY A B C Ky ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
            hA_xy⟩ +
          ofClosedLoopUY A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
            (hux_dom.trans huy_dom.symm) ▸
              (hrB.trans hux_dom.symm.le) (LinearPMap.apply_mem_range _ _)⟩ := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hxy_RD
      change ofClosedLoopXY A B C Ky ⟨fHat.1, hxy_dom.symm.le fHat.2⟩ =
        ofClosedLoopXY A B C Ky ⟨horizonShiftOp T A ⟨fHat.1, mem_shiftA_of_mem_joint fHat.2⟩,
          hA_xy⟩ +
        ofClosedLoopUY A B C Ky ⟨horizonShiftOp T B ⟨fHat.1, mem_shiftB_of_mem_joint fHat.2⟩,
          huy_dom_mem⟩
      rw [hxy_RD, huyB_eq]; abel
    have hinner := congrArg (fun v : HorizonSpace T Y ↦ ⟪g, v⟫_ℝ) hsum
    simpa [inner_add_right] using hinner
  · intro f fHat
    have hfz : ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩ ∈
        horizonJointDomain T A B := hxx_ran.le (LinearPMap.apply_mem_range _ _)
    let z : horizonJointDomain T A B :=
      ⟨ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩, hfz⟩
    have hz_RD : z.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm.le z.2
    have hR := hRightInv fHat (hxx_dom.symm.le fHat.2) hz_RD
    have hR0 := ofReturnDiff_apply_jointDomain hrB hrKy z hz_RD
    have hR1 : z.1 - horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ -
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
              hrB (LinearPMap.apply_mem_range _ _)⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ = fHat.1 := by
      rw [← hR0]; exact hR
    have hCxy_eq :
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
              hrB (LinearPMap.apply_mem_range _ _)⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ =
          horizonDiagOp T C ⟨ofClosedLoopXY A B C Ky ⟨fHat.1, hxy_dom.symm.le fHat.2⟩,
            (hxy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ := by
      congr 1; apply Subtype.ext
      exact (ofClosedLoopXY_apply_eq (hxy_dom.symm.le fHat.2) (hxx_dom.symm.le fHat.2)
        (mem_shiftB_of_mem_joint z.2) (hrB (LinearPMap.apply_mem_range _ _))).symm
    have hR' :
        z.1 - horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ -
          horizonDiagOp T C ⟨ofClosedLoopXY A B C Ky ⟨fHat.1, hxy_dom.symm.le fHat.2⟩,
            (hxy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ = fHat.1 := by
      rw [← hCxy_eq]; exact hR1
    have hsum :
        ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩ =
          horizonShiftOp T A ⟨ofClosedLoopXX A B C Ky ⟨fHat.1, hxx_dom.symm.le fHat.2⟩,
            (hxx_ran.le.trans (horizonJointDomain_def A B ▸ inf_le_left))
              (LinearPMap.apply_mem_range _ _)⟩ +
          horizonDiagOp T C ⟨ofClosedLoopXY A B C Ky ⟨fHat.1, hxy_dom.symm.le fHat.2⟩,
            (hxy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ + fHat.1 := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hR'
      change z.1 = _
      rw [hR']; abel
    have hinner := congrArg (fun v : HorizonSpace T X ↦ ⟪f, v⟫_ℝ) hsum
    simpa [inner_add_right] using hinner
  · intro f h
    have hhKy : h.1 ∈ Ky.domain := hux_dom.le h.2
    have hyD :
        horizonDiagOp T C ⟨Ky ⟨h.1, hhKy⟩, hrKy (LinearPMap.apply_mem_range _ _)⟩ ∈
          horizonJointDomain T A B := hrC (LinearPMap.apply_mem_range _ _)
    let y : horizonJointDomain T A B :=
      ⟨horizonDiagOp T C ⟨Ky ⟨h.1, hhKy⟩, hrKy (LinearPMap.apply_mem_range _ _)⟩, hyD⟩
    have hy_xx : y.1 ∈ (ofClosedLoopXX A B C Ky).domain := hxx_dom.symm.le y.2
    have hux_eq : ofClosedLoopUX A B C Ky h = ofClosedLoopXX A B C Ky ⟨y.1, hy_xx⟩ :=
      ofClosedLoopUX_apply_eq h.2 hhKy (hrKy (LinearPMap.apply_mem_range _ _)) hy_xx
    have hzD : ofClosedLoopXX A B C Ky ⟨y.1, hy_xx⟩ ∈ horizonJointDomain T A B :=
      hxx_ran.le (LinearPMap.apply_mem_range _ _)
    let z : horizonJointDomain T A B := ⟨ofClosedLoopXX A B C Ky ⟨y.1, hy_xx⟩, hzD⟩
    have hz_RD : z.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm.le z.2
    have hR := hRightInv y hy_xx hz_RD
    have hR0 := ofReturnDiff_apply_jointDomain hrB hrKy z hz_RD
    have hR1 : z.1 - horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ -
        horizonDiagOp T C
          ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
              hrB (LinearPMap.apply_mem_range _ _)⟩,
            hrKy (LinearPMap.apply_mem_range _ _)⟩ = y.1 := by
      rw [← hR0]; exact hR
    have huy_dom_mem : h.1 ∈ (ofClosedLoopUY A B C Ky).domain :=
      (hux_dom.trans huy_dom.symm).le h.2
    have huy_val :
        ofClosedLoopUY A B C Ky ⟨h.1, huy_dom_mem⟩ =
          Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
            hrB (LinearPMap.apply_mem_range _ _)⟩ + Ky ⟨h.1, hhKy⟩ := by
      rw [ofClosedLoopUY_apply_eq huy_dom_mem hhKy (hrKy (LinearPMap.apply_mem_range _ _))
        (hxy_dom.symm.le y.2)]
      congr 1
      exact ofClosedLoopXY_apply_eq (hxy_dom.symm.le y.2) hy_xx
        (mem_shiftB_of_mem_joint z.2) (hrB (LinearPMap.apply_mem_range _ _))
    have huy_C :
        horizonDiagOp T C ⟨ofClosedLoopUY A B C Ky ⟨h.1, (hux_dom.trans huy_dom.symm) ▸ h.2⟩,
          (huy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ =
          horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
                hrB (LinearPMap.apply_mem_range _ _)⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩ + y.1 := by
      have harg :
          (⟨ofClosedLoopUY A B C Ky ⟨h.1, (hux_dom.trans huy_dom.symm) ▸ h.2⟩,
            (huy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ :
              (horizonDiagOp T C).domain) =
            ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
                hrB (LinearPMap.apply_mem_range _ _)⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩ +
            ⟨Ky ⟨h.1, hhKy⟩, hrKy (LinearPMap.apply_mem_range _ _)⟩ := by
        apply Subtype.ext; exact huy_val
      rw [harg, LinearPMap.map_add]
    have hAz_eq :
        horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ =
          horizonShiftOp T A ⟨ofClosedLoopUX A B C Ky h,
            (hux_ran.trans (horizonJointDomain_def A B ▸ inf_le_left))
              (LinearPMap.apply_mem_range _ _)⟩ := by
      congr 1; exact Subtype.ext hux_eq.symm
    have hsum_z :
        z.1 = horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ +
          (horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
                hrB (LinearPMap.apply_mem_range _ _)⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩ + y.1) := by
      have hR2 := eq_add_of_sub_eq (eq_add_of_sub_eq hR1)
      rw (occs := .pos [1]) [hR2]; abel
    have hsum_step :
        horizonShiftOp T A ⟨z.1, mem_shiftA_of_mem_joint z.2⟩ +
          (horizonDiagOp T C
            ⟨Ky ⟨horizonShiftOp T B ⟨z.1, mem_shiftB_of_mem_joint z.2⟩,
                hrB (LinearPMap.apply_mem_range _ _)⟩,
              hrKy (LinearPMap.apply_mem_range _ _)⟩ + y.1) =
          horizonShiftOp T A ⟨ofClosedLoopUX A B C Ky h,
            (hux_ran.trans (horizonJointDomain_def A B ▸ inf_le_left))
              (LinearPMap.apply_mem_range _ _)⟩ +
          horizonDiagOp T C ⟨ofClosedLoopUY A B C Ky ⟨h.1, (hux_dom.trans huy_dom.symm) ▸ h.2⟩,
            (huy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ :=
      congrArg₂ (· + ·) hAz_eq huy_C.symm
    have hsum :
        ofClosedLoopUX A B C Ky h =
          horizonShiftOp T A ⟨ofClosedLoopUX A B C Ky h,
            (hux_ran.trans (horizonJointDomain_def A B ▸ inf_le_left))
              (LinearPMap.apply_mem_range _ _)⟩ +
          horizonDiagOp T C ⟨ofClosedLoopUY A B C Ky ⟨h.1, (hux_dom.trans huy_dom.symm) ▸ h.2⟩,
            (huy_ran.trans hrKy) (LinearPMap.apply_mem_range _ _)⟩ :=
      hux_eq.trans (hsum_z.trans hsum_step)
    have hinner := congrArg (fun v : HorizonSpace T X ↦ ⟪f, v⟫_ℝ) hsum
    simpa [inner_add_right] using hinner

/-- Forward Output-Feedback System Level Parameterization (`slp_output_feedback_of_controller`,
repaired): given a causal upper block-triangular output-feedback controller
$\mathcal{K}_y : \mathscr{D}(\mathcal{K}_y) \subseteq \mathscr{U} \to \mathscr{Y}$ satisfying
$\mathscr{R}(\mathcal{A}) \subseteq \bar{\mathcal{D}}$, $\mathscr{R}(\mathcal{C}) \subseteq
\bar{\mathcal{D}}$, $\mathscr{R}(\mathcal{B}) \subseteq \mathscr{D}(\mathcal{K}_y)$, and
$\mathscr{R}(\mathcal{K}_y) \subseteq \mathscr{D}(\mathcal{C})$, the constructive closed-loop maps
$(\theta_{xx}, \theta_{xy}, \theta_{ux}, \theta_{uy}) :=
(\mathtt{ofClosedLoopXX}, \mathtt{ofClosedLoopXY}, \mathtt{ofClosedLoopUX},
\mathtt{ofClosedLoopUY})$ are causal upper block-triangular with unit-diagonal $\theta_{xx}$, have
exact domains $\bar{\mathcal{D}}, \bar{\mathcal{D}}, \mathscr{D}(\mathcal{K}_y),
\mathscr{D}(\mathcal{K}_y)$ and sharp ranges $\mathscr{R}(\theta_{xx}) = \bar{\mathcal{D}}$,
$\mathscr{R}(\theta_{ux}) \subseteq \bar{\mathcal{D}}$, $\mathscr{R}(\theta_{xy}) \subseteq
\mathscr{R}(\mathcal{K}_y)$, $\mathscr{R}(\theta_{uy}) \subseteq \mathscr{R}(\mathcal{K}_y)$,
satisfy all four SLP-OF equations (`SatisfiesSLPOF`), recover $\mathcal{K}_y$ via
$\theta_{uy} - \theta_{xy}\theta_{xx}^{-1}\theta_{ux} = \mathcal{K}_y$, and parameterize every weak
closed-loop trajectory $(x, u, y)$ for all $(w_x, w_y) \in \mathscr{X} \times \mathscr{Y}$. -/
theorem slp_output_feedback_of_controller
    {A : X →ₗ.[ℝ] X} {B : X →ₗ.[ℝ] U} {C : Y →ₗ.[ℝ] X}
    {Ky : HorizonSpace T U →ₗ.[ℝ] HorizonSpace T Y}
    (hKy : IsUpperBlockTriangular Ky)
    (hrA : (horizonShiftOp T A).range ≤ horizonJointDomain T A B)
    (hrC : (horizonDiagOp T C).range ≤ horizonJointDomain T A B)
    (hrB : (horizonShiftOp T B).range ≤ Ky.domain)
    (hrKy : Ky.range ≤ (horizonDiagOp T C).domain) :
    let θxx := ofClosedLoopXX A B C Ky
    let θxy := ofClosedLoopXY A B C Ky
    let θux := ofClosedLoopUX A B C Ky
    let θuy := ofClosedLoopUY A B C Ky
    IsUpperBlockTriangular θxx ∧
      IsUpperBlockTriangular θxy ∧
      IsUpperBlockTriangular θux ∧
      IsUpperBlockTriangular θuy ∧
      HasIdentityDiag θxx ∧
      θxx.domain = horizonJointDomain T A B ∧
      θxy.domain = horizonJointDomain T A B ∧
      θux.domain = Ky.domain ∧
      θuy.domain = Ky.domain ∧
      θxx.range = horizonJointDomain T A B ∧
      θux.range ≤ horizonJointDomain T A B ∧
      θxy.range ≤ Ky.range ∧
      θuy.range ≤ Ky.range ∧
      SatisfiesSLPOF A B C θxx θxy θux θuy ∧
      θuy - (θxy.pcomp θxx.inverse).pcomp θux = Ky ∧
      ∀ (wx : HorizonSpace T X) (wy : HorizonSpace T Y)
        (x : HorizonSpace T X) (u : HorizonSpace T U) (y : HorizonSpace T Y),
        FullHorizonStateDynamics A B wx x u →
        FullHorizonOutputDynamics C wy x y →
        FullHorizonFeedback Ky u y →
        CLMOutputFeedbackTraj wx wy x u θxx θxy θux θuy := by
  intro θxx θxy θux θuy
  have hRD_dom := ofReturnDiff_domain_eq (A := A) hrB hrKy
  have hRD_tri := isUpperBlockTriangular_ofReturnDiff (A := A) (C := C) hKy hrB hrKy
  have hRD_diag := hasIdentityDiag_ofReturnDiff (A := A) (B := B) (C := C) hKy
  have hRD_ran : (ofReturnDiff A B C Ky).range ≤ (ofReturnDiff A B C Ky).domain :=
    hRD_dom.symm ▸ ofReturnDiff_range_le hrA hrC
  have hxx_tri : IsUpperBlockTriangular θxx := hRD_tri.inverse hRD_diag hRD_ran
  have hxx_diag : HasIdentityDiag θxx := hRD_diag.inverse hRD_tri hRD_ran
  have hxx_dom := ofClosedLoopXX_domain hKy hrA hrC hrB hrKy
  have hxx_ran := ofClosedLoopXX_range (A := A) hKy hrB hrKy
  have hxy_dom := ofClosedLoopXY_domain hKy hrA hrC hrB hrKy
  have hux_dom := ofClosedLoopUX_domain hKy hrA hrC hrB hrKy
  have huy_dom := ofClosedLoopUY_domain hKy hrA hrC hrB hrKy
  have hKyB_dom : (Ky.pcomp (horizonShiftOp T B)).domain = (horizonShiftOp T B).domain := by
    ext f; simp only [LinearPMap.mem_pcomp_domain]
    exact ⟨fun ⟨hf, _⟩ ↦ hf, fun hf ↦ ⟨hf, hrB (LinearPMap.apply_mem_range _ _)⟩⟩
  have hxy_tri : IsUpperBlockTriangular θxy :=
    (hKy.pcomp_of_range_le (isUpperBlockTriangular_horizonShiftOp B) hrB).pcomp_of_range_le
      hxx_tri (by rw [hKyB_dom, hxx_ran, horizonJointDomain_def]; exact inf_le_right)
  have hxxC_dom : (θxx.pcomp (horizonDiagOp T C)).domain = (horizonDiagOp T C).domain := by
    ext g; simp only [LinearPMap.mem_pcomp_domain]
    exact ⟨fun ⟨hg, _⟩ ↦ hg, fun hg ↦ ⟨hg, hxx_dom.symm ▸ hrC (LinearPMap.apply_mem_range _ _)⟩⟩
  have hux_tri : IsUpperBlockTriangular θux :=
    (hxx_tri.pcomp_of_range_le (isUpperBlockTriangular_horizonDiagOp C)
      (hxx_dom.symm ▸ hrC)).pcomp_of_range_le hKy (hxxC_dom.symm ▸ hrKy)
  have hxyC_dom : (θxy.pcomp (horizonDiagOp T C)).domain = (horizonDiagOp T C).domain := by
    ext g; simp only [LinearPMap.mem_pcomp_domain]
    exact ⟨fun ⟨hg, _⟩ ↦ hg, fun hg ↦ ⟨hg, hxy_dom.symm ▸ hrC (LinearPMap.apply_mem_range _ _)⟩⟩
  have huy_tri : IsUpperBlockTriangular θuy :=
    ((hxy_tri.pcomp_of_range_le (isUpperBlockTriangular_horizonDiagOp C)
      (hxy_dom.symm ▸ hrC)).pcomp_of_range_le hKy (hxyC_dom.symm ▸ hrKy)).add hKy
  have hux_ran : θux.range ≤ horizonJointDomain T A B :=
    hxx_ran ▸ (pcomp_range_le _ _).trans (pcomp_range_le _ _)
  have hxy_ran : θxy.range ≤ Ky.range := (pcomp_range_le _ _).trans (pcomp_range_le _ _)
  have huy_ran : θuy.range ≤ Ky.range :=
    add_range_le ((pcomp_range_le _ _).trans ((pcomp_range_le _ _).trans hxy_ran)) le_rfl
  have hslp := forward_slp_eqs hKy hrA hrC hrB hrKy
  have hxx_inv_dom : θxx.inverse.domain = horizonJointDomain T A B := by
    rw [hxx_tri.inverse_domain_eq_domain hxx_diag (hxx_dom.symm ▸ hxx_ran.le), hxx_dom]
  have hxx_inv_ran : θxx.inverse.range = horizonJointDomain T A B := by
    rw [hxx_tri.inverse_range_eq_domain hxx_diag, hxx_dom]
  have hRightInv :
      ∀ (y : horizonJointDomain T A B) (hy : y.1 ∈ θxx.domain)
        (hMy : θxx ⟨y.1, hy⟩ ∈ (ofReturnDiff A B C Ky).domain),
        ofReturnDiff A B C Ky ⟨θxx ⟨y.1, hy⟩, hMy⟩ = y.1 := fun y hy hMy ↦
    hRD_tri.apply_inverse_apply hRD_diag hRD_ran ⟨y.1, hRD_dom.symm ▸ y.2⟩ hy hMy
  have hrec : θuy - (θxy.pcomp θxx.inverse).pcomp θux = Ky := by
    ext h hh_lhs hh_rhs
    · simp only [LinearPMap.sub_domain, Submodule.mem_inf, LinearPMap.mem_pcomp_domain]
      refine ⟨fun ⟨hh_uy, _⟩ ↦ huy_dom ▸ hh_uy, fun hhKy ↦ ?_⟩
      have hh_ux : h ∈ θux.domain := hux_dom.symm ▸ hhKy
      have hux_inv : θux ⟨h, hh_ux⟩ ∈ θxx.inverse.domain :=
        hxx_inv_dom.symm ▸ hux_ran (LinearPMap.apply_mem_range _ _)
      exact ⟨huy_dom.symm ▸ hhKy, ⟨hh_ux, ⟨hux_inv,
        hxy_dom.symm ▸ hxx_inv_ran ▸ LinearPMap.apply_mem_range _ _⟩⟩⟩
    · rw [LinearPMap.sub_apply]
      have hhKy : h ∈ Ky.domain := hh_rhs
      let y : horizonJointDomain T A B :=
        ⟨horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hrKy (LinearPMap.apply_mem_range _ _)⟩,
          hrC (LinearPMap.apply_mem_range _ _)⟩
      have hy_xx : y.1 ∈ θxx.domain := hxx_dom.symm ▸ y.2
      have hh_ux : h ∈ θux.domain := hux_dom.symm ▸ hhKy
      have hux_eq : θux ⟨h, hh_ux⟩ = θxx ⟨y.1, hy_xx⟩ :=
        ofClosedLoopUX_apply_eq hh_ux hhKy (hrKy (LinearPMap.apply_mem_range _ _)) hy_xx
      have hux_inv : θux ⟨h, hh_ux⟩ ∈ θxx.inverse.domain :=
        hxx_inv_dom.symm ▸ hux_ran (LinearPMap.apply_mem_range _ _)
      have hinv_eq : θxx.inverse ⟨θux ⟨h, hh_ux⟩, hux_inv⟩ = y.1 := by
        have hsub :
            (⟨θux ⟨h, hh_ux⟩, hux_inv⟩ : θxx.inverse.domain) =
              ⟨θxx ⟨y.1, hy_xx⟩, hux_eq ▸ hux_inv⟩ := Subtype.ext hux_eq
        rw [hsub]; exact hxx_tri.inverse_apply_apply hxx_diag ⟨y.1, hy_xx⟩ (hux_eq ▸ hux_inv)
      have hcomp_eq :
          (θxy.pcomp θxx.inverse).pcomp θux ⟨h, hh_lhs.2⟩ = θxy ⟨y.1, hxy_dom.symm ▸ y.2⟩ := by
        rw [LinearPMap.pcomp_apply, LinearPMap.pcomp_apply]; congr 1; exact Subtype.ext hinv_eq
      have huy_eq : θuy ⟨h, hh_lhs.1⟩ = θxy ⟨y.1, hxy_dom.symm ▸ y.2⟩ + Ky ⟨h, hhKy⟩ :=
        ofClosedLoopUY_apply_eq hh_lhs.1 hhKy (hrKy (LinearPMap.apply_mem_range _ _))
          (hxy_dom.symm ▸ y.2)
      rw [huy_eq, hcomp_eq, add_sub_cancel_left]
  refine ⟨hxx_tri, hxy_tri, hux_tri, huy_tri, hxx_diag, hxx_dom, hxy_dom, hux_dom, huy_dom,
    hxx_ran, hux_ran, hxy_ran, huy_ran, hslp, hrec, ?_⟩
  intro wx wy x u y hstate hout hfb
  have hRD_traj :
      ∀ (g : horizonJointDomain T A B) (hg_RD : g.1 ∈ (ofReturnDiff A B C Ky).domain),
        ⟪x, ofReturnDiff A B C Ky ⟨g.1, hg_RD⟩⟫_ℝ =
          ⟪wx, g.1⟫_ℝ +
          ⟪wy, Ky ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩,
            hrB (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ := by
    intro g hg_RD
    have hs := hstate g
    have hBg_mem : horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩ ∈ Ky.domain :=
      hrB (LinearPMap.apply_mem_range _ _)
    have hfb_g := hfb ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩, hBg_mem⟩
    have hout_g :=
      hout ⟨Ky ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩, hBg_mem⟩,
        hrKy (LinearPMap.apply_mem_range _ _)⟩
    rw [ofReturnDiff_apply_jointDomain hrB hrKy g hg_RD, inner_sub_right, inner_sub_right]
    linarith
  refine ⟨fun f hfxx hfxy ↦ ?_, fun h hhux hhuy ↦ ?_⟩
  · have hfD : f ∈ horizonJointDomain T A B := hxx_dom ▸ hfxx
    have hgD : θxx ⟨f, hfxx⟩ ∈ horizonJointDomain T A B := hxx_ran ▸ LinearPMap.apply_mem_range _ _
    let g : horizonJointDomain T A B := ⟨θxx ⟨f, hfxx⟩, hgD⟩
    have hg_RD : g.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm ▸ g.2
    have hR := hRightInv ⟨f, hfD⟩ hfxx hg_RD
    have htraj := hRD_traj g hg_RD
    rw [hR] at htraj
    have hxy_f :
        Ky ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩,
          hrB (LinearPMap.apply_mem_range _ _)⟩ = θxy ⟨f, hfxy⟩ :=
      (ofClosedLoopXY_apply_eq hfxy hfxx (mem_shiftB_of_mem_joint g.2)
        (hrB (LinearPMap.apply_mem_range _ _))).symm
    rw [hxy_f] at htraj; exact htraj
  · have hhKy : h ∈ Ky.domain := hux_dom ▸ hhux
    have hfb_h := hfb ⟨h, hhKy⟩
    have hKyh_C : Ky ⟨h, hhKy⟩ ∈ (horizonDiagOp T C).domain :=
      hrKy (LinearPMap.apply_mem_range _ _)
    have hout_h := hout ⟨Ky ⟨h, hhKy⟩, hKyh_C⟩
    have hfC_D : horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hKyh_C⟩ ∈ horizonJointDomain T A B :=
      hrC (LinearPMap.apply_mem_range _ _)
    let fC : horizonJointDomain T A B := ⟨horizonDiagOp T C ⟨Ky ⟨h, hhKy⟩, hKyh_C⟩, hfC_D⟩
    have hfC_xx : fC.1 ∈ θxx.domain := hxx_dom.symm ▸ fC.2
    have hfC_xy : fC.1 ∈ θxy.domain := hxy_dom.symm ▸ fC.2
    have hgD : θxx ⟨fC.1, hfC_xx⟩ ∈ horizonJointDomain T A B :=
      hxx_ran.le (LinearPMap.apply_mem_range _ _)
    let g : horizonJointDomain T A B := ⟨θxx ⟨fC.1, hfC_xx⟩, hgD⟩
    have hg_RD : g.1 ∈ (ofReturnDiff A B C Ky).domain := hRD_dom.symm.le g.2
    have hR := hRightInv fC hfC_xx hg_RD
    have htraj := hRD_traj g hg_RD
    have hux_h : θux ⟨h, hhux⟩ = g.1 := ofClosedLoopUX_apply_eq hhux hhKy hKyh_C hfC_xx
    have hxy_fC :
        Ky ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩,
          hrB (LinearPMap.apply_mem_range _ _)⟩ = θxy ⟨fC.1, hfC_xy⟩ :=
      (ofClosedLoopXY_apply_eq hfC_xy hfC_xx (mem_shiftB_of_mem_joint g.2)
        (hrB (LinearPMap.apply_mem_range _ _))).symm
    have huy_h : θxy ⟨fC.1, hfC_xy⟩ + Ky ⟨h, hhKy⟩ = θuy ⟨h, hhuy⟩ :=
      (ofClosedLoopUY_apply_eq hhuy hhKy hKyh_C hfC_xy).symm
    have hinner_x : ⟪x, ofReturnDiff A B C Ky ⟨g.1, hg_RD⟩⟫_ℝ = ⟪x, fC.1⟫_ℝ := by rw [hR]
    have hinner_ux : ⟪wx, g.1⟫_ℝ = ⟪wx, θux ⟨h, hhux⟩⟫_ℝ := by rw [← hux_h]
    have hinner_wy :
        ⟪wy, Ky ⟨horizonShiftOp T B ⟨g.1, mem_shiftB_of_mem_joint g.2⟩,
          hrB (LinearPMap.apply_mem_range _ _)⟩⟫_ℝ = ⟪wy, θxy ⟨fC.1, hfC_xy⟩⟫_ℝ := by
      rw [hxy_fC]
    have hinner_uy :
        ⟪wy, θuy ⟨h, hhuy⟩⟫_ℝ = ⟪wy, θxy ⟨fC.1, hfC_xy⟩⟫_ℝ + ⟪wy, Ky ⟨h, hhKy⟩⟫_ℝ := by
      rw [← huy_h, inner_add_right]
    linarith

end ForwardSLPOF

end
end Papers.arxiv_2410_02658
