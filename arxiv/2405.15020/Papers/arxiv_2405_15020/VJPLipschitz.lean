module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v1),
   https://arxiv.org/abs/2405.15020v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Normed.Module.HahnBanach
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2405_15020.ExponentialSolvers

/-!
# Vector-Jacobian Product Lipschitz Bounds and Shared Convergence Helpers

This module formalizes uniform Lipschitz continuity of adjoint vector-Jacobian products along
nonautonomous ODE flows (`ODE.nonautFlow`), the genuine counterexample refuting the state-only
supremum formula for the joint $[\boldsymbol{x}, \boldsymbol{z}, \theta]$ vector-Jacobian product,
discrete log-SNR grid mesh norms (`hStep`, `hMax`, `stepRatio`), discrete Grönwall inequalities,
log-SNR scaled VJP trajectories, and shared linear variance-preserving (VP) schedule and uniform
grid lemmas.

## Main declarations

* `Papers.arxiv_2405_15020.vjpStateLipschitzConst`,
  `Papers.arxiv_2405_15020.vjpJointLipschitzConst`,
  `Papers.arxiv_2405_15020.vjp_state_lipschitz_along_nonautFlow`,
  `Papers.arxiv_2405_15020.vjp_joint_lipschitz_along_nonautFlow`, and
  `Papers.arxiv_2405_15020.vjp_joint_not_lipschitz_with_state_sup`: uniform Lipschitz bounds,
  Hahn-Banach sharpness, and genuine counterexample refuting the state-only supremum for the joint
  $[\boldsymbol{x}, \boldsymbol{z}, \theta]$ vector-Jacobian product.
* `Papers.arxiv_2405_15020.hStep`, `Papers.arxiv_2405_15020.hMax`,
  `Papers.arxiv_2405_15020.stepRatio`, `Papers.arxiv_2405_15020.logSNRScaledVJPX`,
  `Papers.arxiv_2405_15020.logSNRScaledVJPZ`, `Papers.arxiv_2405_15020.logSNRScaledVJPTheta`,
  and `Papers.arxiv_2405_15020.uniformLogSNRGrid`: discrete log-SNR step norms, step ratios,
  half log-SNR scaled VJP trajectories, and uniform log-SNR discretization grids.

## Source correspondence

* Appendix C.1 (`\label{assump:exist_derivs}`, lines 1185–1207): `logSNRScaledVJPX`,
  `logSNRScaledVJPZ`,
  `logSNRScaledVJPTheta`, `hStep`, `hMax`, `stepRatio`.
* Appendix C.2, Lemma C.1 (`\label{lemma:vjp_is_lipschitz}`, Eq. C.3, lines 1210–1230):
  `vjpStateLipschitzConst`, `vjpJointLipschitzConst`, `vjp_state_lipschitz_along_nonautFlow`,
  `vjp_joint_lipschitz_along_nonautFlow`, `vjp_joint_not_lipschitz_with_state_sup`.

## Formalization notes

* Appendix C.2, Lemma C.1 (`\label{lemma:vjp_is_lipschitz}`, lines 1219–1225) states the Lipschitz
  constant of $(\boldsymbol{a}, t) \mapsto -\boldsymbol{a}^\top \partial \boldsymbol{f}_\theta /
  \partial [\boldsymbol{x}_t, \boldsymbol{z}, \theta]$ as $L = \sup_{t \in [0, T]} |\partial
  \boldsymbol{f}_\theta / \partial \boldsymbol{x}_t|$, omitting the $\boldsymbol{z}$ and $\theta$
  blocks. This bound does not hold when $\|D_z \boldsymbol{f}_\theta\| > \|D_x
  \boldsymbol{f}_\theta\| > 0$ (`vjp_joint_not_lipschitz_with_state_sup`) and is repaired here
  using $D_{[\boldsymbol{x}, \boldsymbol{z}, \theta]} \boldsymbol{f}_\theta$
  (`vjp_joint_lipschitz_along_nonautFlow`).
-/

public section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1. Lipschitz Continuity of Vector-Jacobian Products Along Nonautonomous ODE Flows -/

section VJPLipschitz

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem opNorm_le_of_dual_comp_lip {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : W →L[ℝ] X} {L' : ℝ} (hL' : 0 ≤ L')
    (hlip : ∀ a₁ a₂ : X →L[ℝ] ℝ, ‖(-a₁.comp J) - (-a₂.comp J)‖ ≤ L' * ‖a₁ - a₂‖) :
    ‖J‖ ≤ L' := by
  refine J.opNorm_le_bound hL' fun w ↦ ?_
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ (J w)
  have hstep := hlip g 0
  simp only [ContinuousLinearMap.zero_comp, neg_zero, sub_zero, norm_neg] at hstep
  have hval : ‖J w‖ = ‖(g.comp J) w‖ := by rw [ContinuousLinearMap.comp_apply, hg_eq]; simp
  calc ‖J w‖ = ‖(g.comp J) w‖ := hval
    _ ≤ ‖g.comp J‖ * ‖w‖ := (g.comp J).le_opNorm w
    _ ≤ (L' * ‖g‖) * ‖w‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg w)
    _ ≤ (L' * 1) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_norm hL') (norm_nonneg w)
    _ = L' * ‖w‖ := by ring

private theorem opNorm_dual_comp_inj_le {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E →L[ℝ] X} {ι : W →L[ℝ] E} {L : ℝ} (hL : 0 ≤ L) (hJ : ‖J‖ ≤ L) (hι : ‖ι‖ ≤ 1)
    (a₁ a₂ : X →L[ℝ] ℝ) :
    ‖(-a₁.comp (J.comp ι)) - (-a₂.comp (J.comp ι))‖ ≤ L * ‖a₁ - a₂‖ := by
  have heq : (-a₁.comp (J.comp ι)) - (-a₂.comp (J.comp ι)) = -((a₁ - a₂).comp J).comp ι :=
    ContinuousLinearMap.ext fun _ ↦ by simp; ring
  rw [heq, norm_neg]
  calc ‖((a₁ - a₂).comp J).comp ι‖
      ≤ (‖a₁ - a₂‖ * ‖J‖) * ‖ι‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (‖a₁ - a₂‖ * L) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)) hι (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hL)
    _ = L * ‖a₁ - a₂‖ := by ring

/-- Sharp uniform Lipschitz constant
$L_x = \sup_{t \in [0, T]} \|D_x \boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t)\|$ of
the state-only vector-Jacobian product along `ODE.nonautFlow`. -/
noncomputable def vjpStateLipschitzConst (f_θ : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (T : ℝ) (x₀ : X) : ℝ :=
  let x := ODE.nonautFlow (fun t x' ↦ f_θ θ x' z t) 0 T 0 x₀
  sSup ((fun t ↦ ‖fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)‖) '' Icc 0 T)

/-- Definitional unfolding of `vjpStateLipschitzConst`. -/
theorem vjpStateLipschitzConst_def (f_θ : Θ → X → Z → ℝ → X)
    (θ : Θ) (z : Z) (T : ℝ) (x₀ : X) :
    vjpStateLipschitzConst f_θ θ z T x₀ =
      sSup ((fun t ↦ ‖fderiv ℝ (fun x' ↦ f_θ θ x' z t)
        (ODE.nonautFlow (fun s x' ↦ f_θ θ x' z s) 0 T 0 x₀ t)‖) '' Icc 0 T) := by rfl

/-- Repaired sharp uniform Lipschitz constant
$L = \sup_{t \in [0, T]} \|D_{[\boldsymbol{x}, \boldsymbol{z}, \theta]}
\boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t)\|$ of the full joint vector-Jacobian
product along `ODE.nonautFlow`. -/
noncomputable def vjpJointLipschitzConst [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f_θ : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z) (T : ℝ) (x₀ : X) : ℝ :=
  let x := ODE.nonautFlow (fun t x' ↦ f_θ θ x' z t) 0 T 0 x₀
  sSup ((fun t ↦ ‖fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t)
    (x t, z, θ)‖) '' Icc 0 T)

/-- Definitional unfolding of `vjpJointLipschitzConst`. -/
theorem vjpJointLipschitzConst_def [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f_θ : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z) (T : ℝ) (x₀ : X) :
    vjpJointLipschitzConst f_θ θ z T x₀ =
      sSup ((fun t ↦ ‖fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t)
        (ODE.nonautFlow (fun s x' ↦ f_θ θ x' z s) 0 T 0 x₀ t, z, θ)‖) '' Icc 0 T) := by rfl

/-- State-only vector-Jacobian product Lipschitz theorem along `ODE.nonautFlow`: along the unique
forward solution $x(t)$ on $[0, T]$ ($T \ge 0$), when $\boldsymbol{f}_\theta$ is continuous in $t$,
uniformly Lipschitz in $\boldsymbol{x}$, and continuously differentiable in $\boldsymbol{x}$, the
state VJP $(a, t) \mapsto -a \circ_L D_x \boldsymbol{f}_\theta(x_t, z, t)$ is uniformly Lipschitz
in $a$ with minimal Lipschitz constant `vjpStateLipschitzConst f_θ θ z T x₀`. -/
theorem vjp_state_lipschitz_along_nonautFlow [CompleteSpace X]
    {f_θ : Θ → X → Z → ℝ → X} {θ : Θ} {z : Z} {T K : ℝ} {x₀ : X}
    (hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry fun t x' ↦ f_θ θ x' z t) (Icc 0 T ×ˢ univ))
    (hlip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖f_θ θ x₁ z t - f_θ θ x₂ z t‖ ≤ K * ‖x₁ - x₂‖)
    (hdiff_x : ∀ t ∈ Icc 0 T, ∀ x' : X, DifferentiableAt ℝ (fun u ↦ f_θ θ u z t) x')
    (hDx_cont : ContinuousOn
      (fun p : ℝ × X ↦ fderiv ℝ (fun x' ↦ f_θ θ x' z p.1) p.2) (Icc 0 T ×ˢ univ)) :
    let x := ODE.nonautFlow (fun t x' ↦ f_θ θ x' z t) 0 T 0 x₀
    let L_x := vjpStateLipschitzConst f_θ θ z T x₀
    x 0 = x₀ ∧
    ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x (f_θ θ (x t) z t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasFDerivAt (fun x' ↦ f_θ θ x' z t) (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)) (x t)) ∧
    0 ≤ L_x ∧
    (∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
      ‖(-a₁.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t))) -
        (-a₂.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)))‖ ≤ L_x * ‖a₁ - a₂‖) ∧
    (∀ L' : ℝ, 0 ≤ L' →
      (∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
        ‖(-a₁.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t))) -
          (-a₂.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)))‖ ≤ L' * ‖a₁ - a₂‖) →
      L_x ≤ L') := by
  intro x L_x
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hx_cont : ContinuousOn x (Icc 0 T) := ODE.continuousOn_nonautFlow ht0 hcont hlip x₀
  have hJ_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)) (Icc 0 T) :=
    hDx_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hbdd : BddAbove ((fun t ↦ ‖fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)‖) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hJ_cont.norm
  have hle_Lx : ∀ t ∈ Icc 0 T, ‖fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)‖ ≤ L_x := fun t ht ↦
    le_csSup hbdd (mem_image_of_mem _ ht)
  have hLx_nn : 0 ≤ L_x := (norm_nonneg _).trans (hle_Lx 0 ht0)
  refine ⟨ODE.nonautFlow_init _ ht0 x₀, hx_cont,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht0 hcont hlip x₀ ht,
    fun t ht ↦ (hdiff_x t ht (x t)).hasFDerivAt, hLx_nn, ?_, ?_⟩
  · intro t ht a₁ a₂
    simpa using
      opNorm_dual_comp_inj_le hLx_nn (hle_Lx t ht) ContinuousLinearMap.norm_id_le a₁ a₂
  · intro L' hL' hbound
    refine csSup_le (nonempty_Icc.mpr hT |>.image _) fun _ ⟨t, ht, h_eq⟩ ↦ ?_
    exact h_eq ▸ opNorm_le_of_dual_comp_lip hL' (hbound t ht)

/-- Repaired joint $[\boldsymbol{x}, \boldsymbol{z}, \theta]$ vector-Jacobian product Lipschitz
theorem along `ODE.nonautFlow`: when the joint Fréchet derivative
$D_{[\boldsymbol{x}, \boldsymbol{z}, \theta]} \boldsymbol{f}_\theta$ is continuous on $[0, T]$
along $(x_t, z, \theta)$, both the joint VJP $(a, t) \mapsto -a \circ_L D_{[\boldsymbol{x},
\boldsymbol{z}, \theta]} \boldsymbol{f}_\theta(x_t, z, t)$ and the block covector triple
$(-a \circ_L D_x \boldsymbol{f}_\theta, -a \circ_L D_z \boldsymbol{f}_\theta, -a \circ_L
D_\theta \boldsymbol{f}_\theta)$ are uniformly Lipschitz in $a$ with constant
`vjpJointLipschitzConst f_θ θ z T x₀`, and this constant is sharp for the joint VJP. -/
theorem vjp_joint_lipschitz_along_nonautFlow [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {f_θ : Θ → X → Z → ℝ → X} {θ : Θ} {z : Z} {T K : ℝ} {x₀ : X}
    (hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry fun t x' ↦ f_θ θ x' z t) (Icc 0 T ×ˢ univ))
    (hlip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖f_θ θ x₁ z t - f_θ θ x₂ z t‖ ≤ K * ‖x₁ - x₂‖)
    (hdiff_joint : ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t)
        (ODE.nonautFlow (fun s x' ↦ f_θ θ x' z s) 0 T 0 x₀ t, z, θ))
    (hD_cont : ContinuousOn
      (fun p : ℝ × X ↦ fderiv ℝ (fun q : X × Z × Θ ↦ f_θ q.2.2 q.1 q.2.1 p.1) (p.2, z, θ))
      (Icc 0 T ×ˢ univ)) :
    let x := ODE.nonautFlow (fun t x' ↦ f_θ θ x' z t) 0 T 0 x₀
    let L := vjpJointLipschitzConst f_θ θ z T x₀
    0 ≤ L ∧
    (∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
      ‖(-a₁.comp (fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t) (x t, z, θ))) -
        (-a₂.comp (fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t) (x t, z, θ)))‖ ≤
        L * ‖a₁ - a₂‖) ∧
    (∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
      ‖((-a₁.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)),
          -a₁.comp (fderiv ℝ (fun z' ↦ f_θ θ (x t) z' t) z),
          -a₁.comp (fderiv ℝ (fun θ' ↦ f_θ θ' (x t) z t) θ)) -
        (-a₂.comp (fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t)),
          -a₂.comp (fderiv ℝ (fun z' ↦ f_θ θ (x t) z' t) z),
          -a₂.comp (fderiv ℝ (fun θ' ↦ f_θ θ' (x t) z t) θ)))‖ ≤ L * ‖a₁ - a₂‖) ∧
    (∀ L' : ℝ, 0 ≤ L' →
      (∀ t ∈ Icc 0 T, ∀ a₁ a₂ : X →L[ℝ] ℝ,
        ‖(-a₁.comp (fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t) (x t, z, θ))) -
          (-a₂.comp (fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t) (x t, z, θ)))‖ ≤
          L' * ‖a₁ - a₂‖) →
      L ≤ L') := by
  intro x L
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hx_cont : ContinuousOn x (Icc 0 T) := ODE.continuousOn_nonautFlow ht0 hcont hlip x₀
  have hJ_cont : ContinuousOn
      (fun t ↦ fderiv ℝ (fun q : X × Z × Θ ↦ f_θ q.2.2 q.1 q.2.1 t) (x t, z, θ)) (Icc 0 T) :=
    hD_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hbdd : BddAbove
      ((fun t ↦ ‖fderiv ℝ (fun q : X × Z × Θ ↦ f_θ q.2.2 q.1 q.2.1 t) (x t, z, θ)‖) ''
        Icc 0 T) := isCompact_Icc.bddAbove_image hJ_cont.norm
  have hle_L : ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ (fun q : X × Z × Θ ↦ f_θ q.2.2 q.1 q.2.1 t) (x t, z, θ)‖ ≤ L := fun t ht ↦
    le_csSup hbdd (mem_image_of_mem _ ht)
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hle_L 0 ht0)
  refine ⟨hL_nn, ?_, ?_, ?_⟩
  · intro t ht a₁ a₂
    simpa using opNorm_dual_comp_inj_le hL_nn (hle_L t ht) ContinuousLinearMap.norm_id_le a₁ a₂
  · intro t ht a₁ a₂
    let J := fderiv ℝ (fun p : X × Z × Θ ↦ f_θ p.2.2 p.1 p.2.1 t) (x t, z, θ)
    have hd := (hdiff_joint t ht).hasFDerivAt
    let inX : X →L[ℝ] X × Z × Θ := ContinuousLinearMap.inl ℝ X (Z × Θ)
    let inZ : Z →L[ℝ] X × Z × Θ :=
      (ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inl ℝ Z Θ)
    let inΘ : Θ →L[ℝ] X × Z × Θ :=
      (ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inr ℝ Z Θ)
    have hJx : fderiv ℝ (fun x' ↦ f_θ θ x' z t) (x t) = J.comp inX :=
      (hd.comp (x t) (by simpa [inX] using
        (inX.hasFDerivAt (x := x t)).add_const ((0 : X), z, θ))).fderiv
    have hJz : fderiv ℝ (fun z' ↦ f_θ θ (x t) z' t) z = J.comp inZ :=
      (hd.comp z (by simpa [inZ] using
        (inZ.hasFDerivAt (x := z)).add_const (x t, (0 : Z), θ))).fderiv
    have hJθ : fderiv ℝ (fun θ' ↦ f_θ θ' (x t) z t) θ = J.comp inΘ :=
      (hd.comp θ (by simpa [inΘ] using
        (inΘ.hasFDerivAt (x := θ)).add_const (x t, z, (0 : Θ)))).fderiv
    have hinX : ‖inX‖ ≤ 1 := inX.opNorm_le_bound zero_le_one fun v ↦ by simp [inX, Prod.norm_def]
    have hinZ : ‖inZ‖ ≤ 1 := inZ.opNorm_le_bound zero_le_one fun v ↦ by simp [inZ, Prod.norm_def]
    have hinΘ : ‖inΘ‖ ≤ 1 := inΘ.opNorm_le_bound zero_le_one fun v ↦ by simp [inΘ, Prod.norm_def]
    rw [hJx, hJz, hJθ, Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, max_le_iff]
    exact ⟨opNorm_dual_comp_inj_le hL_nn (hle_L t ht) hinX a₁ a₂,
      opNorm_dual_comp_inj_le hL_nn (hle_L t ht) hinZ a₁ a₂,
      opNorm_dual_comp_inj_le hL_nn (hle_L t ht) hinΘ a₁ a₂⟩
  · intro L' hL' hbound
    refine csSup_le (nonempty_Icc.mpr hT |>.image _) fun _ ⟨t, ht, h_eq⟩ ↦ ?_
    exact h_eq ▸ opNorm_le_of_dual_comp_lip hL' (hbound t ht)

/-- Genuine counterexample refuting the printed state-only Lipschitz constant formula
$L_x = \sup_{t \in [0, T]} \|D_x \boldsymbol{f}_\theta(x_t, z, t)\|$ for the joint
$[\boldsymbol{x}, \boldsymbol{z}, \theta]$ vector-Jacobian product: for
$\boldsymbol{f}_\theta(\theta, x, z, t) = x + 3z$ on $X = Z = \Theta = \mathbb{R}$, $T = 1$,
all hypotheses hold with $L_x = 1 > 0$, whereas both the joint VJP and the block covector triple
violate the $L_x$-Lipschitz bound (requiring Lipschitz constant $\ge 3 > L_x$). -/
theorem vjp_joint_not_lipschitz_with_state_sup :
    let f_ce : ℝ → ℝ → ℝ → ℝ → ℝ := fun _θ x z _t ↦ x + 3 * z
    let x := ODE.nonautFlow (fun t x' ↦ f_ce 0 x' 0 t) 0 1 0 0
    let L_x := vjpStateLipschitzConst f_ce 0 0 1 0
    ContinuousOn (Function.uncurry fun t x' ↦ f_ce 0 x' 0 t) (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc 0 1, ∀ x₁ x₂ : ℝ, ‖f_ce 0 x₁ 0 t - f_ce 0 x₂ 0 t‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x' : ℝ, DifferentiableAt ℝ (fun u ↦ f_ce 0 u 0 t) x') ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x' ↦ f_ce 0 x' 0 p.1) p.2) (Icc 0 1 ×ˢ univ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ f_ce q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
    L_x = 1 ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, ∀ a₁ a₂ : ℝ →L[ℝ] ℝ,
      ‖(-a₁.comp (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f_ce p.2.2 p.1 p.2.1 t) (x t, 0, 0))) -
        (-a₂.comp (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f_ce p.2.2 p.1 p.2.1 t) (x t, 0, 0)))‖ ≤
        L_x * ‖a₁ - a₂‖) ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, ∀ a₁ a₂ : ℝ →L[ℝ] ℝ,
      ‖((-a₁.comp (fderiv ℝ (fun x' ↦ f_ce 0 x' 0 t) (x t)),
          -a₁.comp (fderiv ℝ (fun z' ↦ f_ce 0 (x t) z' t) 0),
          -a₁.comp (fderiv ℝ (fun θ' ↦ f_ce θ' (x t) 0 t) 0)) -
        (-a₂.comp (fderiv ℝ (fun x' ↦ f_ce 0 x' 0 t) (x t)),
          -a₂.comp (fderiv ℝ (fun z' ↦ f_ce 0 (x t) z' t) 0),
          -a₂.comp (fderiv ℝ (fun θ' ↦ f_ce θ' (x t) 0 t) 0)))‖ ≤ L_x * ‖a₁ - a₂‖) := by
  intro f_ce x L_x
  have hcont : ContinuousOn (Function.uncurry fun t x' ↦ f_ce 0 x' 0 t) (Icc 0 1 ×ˢ univ) := by
    dsimp [f_ce, Function.uncurry]; fun_prop
  have hlip : ∀ t ∈ Icc 0 1, ∀ x₁ x₂ : ℝ, ‖f_ce 0 x₁ 0 t - f_ce 0 x₂ 0 t‖ ≤ 1 * ‖x₁ - x₂‖ := by
    intro _ _ x₁ x₂; simp [f_ce]
  have hdiff_x :
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x' : ℝ, DifferentiableAt ℝ (fun u ↦ f_ce 0 u 0 t) x' :=
    fun _ _ x' ↦ ((hasFDerivAt_id x').add_const (3 * (0 : ℝ))).differentiableAt
  have hDx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x' ↦ f_ce 0 x' 0 p.1) p.2) (Icc 0 1 ×ˢ univ) :=
    ContinuousOn.congr
      (continuousOn_const :
        ContinuousOn (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.id ℝ ℝ) (Icc 0 1 ×ˢ univ))
      fun p _ ↦ ((hasFDerivAt_id p.2).add_const (3 * (0 : ℝ))).fderiv
  have hsmooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ f_ce q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    dsimp [f_ce]; fun_prop
  have hfx : ∀ t : ℝ, fderiv ℝ (fun x' : ℝ ↦ f_ce 0 x' 0 t) (x t) =
      ContinuousLinearMap.id ℝ ℝ := fun t ↦
    ((hasFDerivAt_id (x t)).add_const (3 * (0 : ℝ))).fderiv
  have hLx : L_x = 1 := by
    change sSup ((fun t ↦ ‖fderiv ℝ (fun x' ↦ f_ce 0 x' 0 t) (x t)‖) '' Icc 0 1) = 1
    have himg : ((fun t ↦ ‖fderiv ℝ (fun x' ↦ f_ce 0 x' 0 t) (x t)‖) '' Icc 0 1) = {(1 : ℝ)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨t, _, hy⟩ ↦ by rw [← hy, hfx t, ContinuousLinearMap.norm_id],
        fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hy, hfx 0, ContinuousLinearMap.norm_id]⟩⟩
    rw [himg, csSup_singleton]
  refine ⟨hcont, hlip, hdiff_x, hDx_cont, hsmooth, hLx, ?_, ?_⟩
  · intro hall
    have h0 := hall 0 ⟨le_rfl, zero_le_one⟩ (ContinuousLinearMap.id ℝ ℝ) 0
    let Jj : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (3 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hJj : fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ f_ce p.2.2 p.1 p.2.1 0) (x 0, 0, 0) = Jj :=
      Jj.hasFDerivAt.fderiv
    rw [hJj, hLx] at h0
    simp only [ContinuousLinearMap.zero_comp, neg_zero, sub_zero, norm_neg,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.norm_id, one_mul] at h0
    have hv : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hval : ‖Jj (0, 1, 0)‖ = 3 := by norm_num [Jj]
    have hle := Jj.le_opNorm (0, 1, 0)
    rw [hv, mul_one, hval] at hle; linarith
  · intro hall
    have h0 := hall 0 ⟨le_rfl, zero_le_one⟩ (ContinuousLinearMap.id ℝ ℝ) 0
    have hfz : fderiv ℝ (fun z' : ℝ ↦ f_ce 0 (x 0) z' 0) 0 =
        (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
      (by simpa using ((hasFDerivAt_id (0 : ℝ)).const_smul (3 : ℝ)).const_add (x 0) :
        HasFDerivAt (fun z' : ℝ ↦ x 0 + 3 * z') ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0).fderiv
    rw [hfz, hLx] at h0
    simp only [ContinuousLinearMap.zero_comp, neg_zero, Prod.fst_sub, Prod.snd_sub, sub_zero,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.norm_id, mul_one, Prod.norm_def,
      norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h0
    linarith [le_max_left (3 : ℝ) ‖fderiv ℝ (fun θ' : ℝ ↦ f_ce θ' (x 0) 0 0) 0‖,
      le_max_right ‖fderiv ℝ (fun x' : ℝ ↦ f_ce 0 x' 0 0) (x 0)‖
        (max (3 : ℝ) ‖fderiv ℝ (fun θ' : ℝ ↦ f_ce θ' (x 0) 0 0) 0‖)]

end VJPLipschitz

/-! ### 2. Grid Mesh Norms, Scaled VJP Trajectories, and Shared Grönwall Helpers -/

/-- Half log-SNR step size $h_i = \lambda_{t_{i+1}} - \lambda_{t_i}$ on a discrete grid
`t : Fin (M + 1) → ℝ`. -/
noncomputable def hStep {M : ℕ} (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) (i : Fin M) : ℝ :=
  halfLogSNR α σ (t i.succ) - halfLogSNR α σ (t i.castSucc)

/-- Definitional unfolding of `hStep`. -/
theorem hStep_def {M : ℕ} (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) (i : Fin M) :
    hStep α σ t i = halfLogSNR α σ (t i.succ) - halfLogSNR α σ (t i.castSucc) := by rfl

/-- Maximum half log-SNR step norm
$h_{\max} = \max_{0 \le i < M} |\lambda_{t_{i+1}} - \lambda_{t_i}|$ on a discrete grid
`t : Fin (M + 1) → ℝ` with `1 ≤ M`. -/
noncomputable def hMax {M : ℕ} (hM : 1 ≤ M) (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i : Fin M ↦ |hStep α σ t i|)

/-- Every step norm $|h_i|$ is bounded above by `hMax`. -/
theorem abs_hStep_le_hMax {M : ℕ} (hM : 1 ≤ M) (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) (i : Fin M) :
    |hStep α σ t i| ≤ hMax hM α σ t :=
  Finset.le_sup' (fun j : Fin M ↦ |hStep α σ t j|) (Finset.mem_univ i)

/-- Nonnegativity of `hMax`. -/
theorem hMax_nonneg {M : ℕ} (hM : 1 ≤ M) (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) :
    0 ≤ hMax hM α σ t :=
  (abs_nonneg _).trans (abs_hStep_le_hMax hM α σ t ⟨0, hM⟩)

/-- Adjacent log-SNR step ratio $\rho_{i+1} = h_i / h_{i+1}$ for $i + 2 \le M$. -/
noncomputable def stepRatio {M i : ℕ} (hi : i + 2 ≤ M) (α σ : ℝ → ℝ)
    (t : Fin (M + 1) → ℝ) : ℝ :=
  hStep α σ t ⟨i, by omega⟩ / hStep α σ t ⟨i + 1, by omega⟩

/-- Definitional unfolding of `stepRatio`. -/
theorem stepRatio_def {M i : ℕ} (hi : i + 2 ≤ M) (α σ : ℝ → ℝ) (t : Fin (M + 1) → ℝ) :
    stepRatio hi α σ t =
      hStep α σ t ⟨i, by omega⟩ / hStep α σ t ⟨i + 1, by omega⟩ := by rfl

/-- Pointwise bound by `sSup` for a continuous real function on a compact interval `Icc t₀ T`. -/
theorem le_sSup_on_Icc {φ : ℝ → ℝ} {t₀ T : ℝ}
    (hcont : ContinuousOn φ (Icc t₀ T)) {u : ℝ} (hu : u ∈ Icc t₀ T) :
    φ u ≤ sSup (φ '' Icc t₀ T) :=
  le_csSup (isCompact_Icc.bddAbove_image hcont) (mem_image_of_mem φ hu)

/-- Norm bound by `sSup` for a continuous map on a compact unordered interval `uIcc a b`. -/
theorem le_sSup_norm_on_uIcc {F : Type*} [SeminormedAddCommGroup F]
    {φ : ℝ → F} {a b : ℝ} (hcont : ContinuousOn φ (uIcc a b)) {l : ℝ} (hl : l ∈ uIcc a b) :
    ‖φ l‖ ≤ sSup ((fun u ↦ ‖φ u‖) '' uIcc a b) :=
  le_csSup (isCompact_uIcc.bddAbove_image hcont.norm) (mem_image_of_mem _ hl)

/-- Discrete one-step Grönwall inequality on `0 ≤ m ≤ N`: if $d(0) \le d_0$ and
$d(m + 1) \le (1 + a) d(m) + b$ with $a, b \ge 0$, then
$d(m) \le \exp(m a)(d_0 + m b)$. -/
theorem discrete_gronwall_le {d : ℕ → ℝ} {N : ℕ} {d₀ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_nn : ∀ m ≤ N, 0 ≤ d m) (h0 : d 0 ≤ d₀)
    (hstep : ∀ m < N, d (m + 1) ≤ (1 + a) * d m + b) :
    ∀ m ≤ N, d m ≤ Real.exp ((m : ℝ) * a) * (d₀ + (m : ℝ) * b) := by
  intro m hm
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have ihm := ih hm_lt.le
    have hexp_a : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hexp_one : 1 ≤ Real.exp (((m : ℕ) + 1 : ℝ) * a) := Real.one_le_exp (by positivity)
    calc d (m + 1) ≤ (1 + a) * d m + b := hstep m hm_lt
      _ ≤ Real.exp a * (Real.exp ((m : ℝ) * a) * (d₀ + (m : ℝ) * b)) + b := by
          gcongr; exact hd_nn m hm_lt.le
      _ = Real.exp (((m : ℕ) + 1 : ℝ) * a) * (d₀ + (m : ℝ) * b) + 1 * b := by
          rw [← mul_assoc, ← Real.exp_add, show a + (m : ℝ) * a = ((m : ℕ) + 1 : ℝ) * a by ring,
            one_mul]
      _ ≤ Real.exp (((m : ℕ) + 1 : ℝ) * a) * (d₀ + (m : ℝ) * b) +
            Real.exp (((m : ℕ) + 1 : ℝ) * a) * b := by gcongr
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * a) * (d₀ + ((m + 1 : ℕ) : ℝ) * b) := by
          push_cast; ring

/-- Discrete two-step Grönwall inequality on `0 ≤ m ≤ M`: if $d(0), d(1) \le d_1$ and
$d(i + 2) \le d(i + 1) + a(d(i + 1) + d(i)) + b$ with $a, b \ge 0$, then
$d(m) \le \exp(2 M a)(d_1 + M b)$. -/
theorem two_step_gronwall_le {δ : ℕ → ℝ} {M : ℕ} {d₁ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ_nn : ∀ m ≤ M, 0 ≤ δ m) (h0 : δ 0 ≤ d₁) (h1 : δ 1 ≤ d₁)
    (hstep : ∀ i, i + 2 ≤ M → δ (i + 2) ≤ δ (i + 1) + a * (δ (i + 1) + δ i) + b) :
    ∀ m ≤ M, δ m ≤ Real.exp ((M : ℝ) * (2 * a)) * (d₁ + (M : ℝ) * b) := by
  have hd₁ : 0 ≤ d₁ := (hδ_nn 0 (Nat.zero_le M)).trans h0
  let S : ℕ → ℝ := fun k ↦ (Finset.range (k + 2)).sup' ⟨0, by simp⟩ δ
  have hS_nn : ∀ k ≤ M - 1, 0 ≤ S k := fun k _ ↦
    (hδ_nn 0 (Nat.zero_le M)).trans (Finset.le_sup' δ (by simp))
  have hS0 : S 0 ≤ d₁ := Finset.sup'_le _ _ fun j hj ↦ by
    simp only [Finset.mem_range] at hj; interval_cases j; exacts [h0, h1]
  have hS_step : ∀ k < M - 1, S (k + 1) ≤ (1 + 2 * a) * S k + b := by
    intro k hk_lt
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
    · have hjS : δ j ≤ S k := Finset.le_sup' δ (Finset.mem_range.mpr hj_lt)
      linarith [mul_nonneg ha (hS_nn k hk_lt.le)]
    · have hk0 : δ k ≤ S k := Finset.le_sup' δ (Finset.mem_range.mpr (by omega))
      have hk1 : δ (k + 1) ≤ S k := Finset.le_sup' δ (Finset.mem_range.mpr (by omega))
      calc δ (k + 2) ≤ δ (k + 1) + a * (δ (k + 1) + δ k) + b := hstep k (by omega)
        _ ≤ S k + a * (S k + S k) + b := by gcongr
        _ = (1 + 2 * a) * S k + b := by ring
  have hgr := discrete_gronwall_le (by positivity) hb hS_nn hS0 hS_step (M - 1) le_rfl
  have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
  intro m hm_le
  have hmS : δ m ≤ S (M - 1) := Finset.le_sup' δ (Finset.mem_range.mpr (by omega))
  refine (hmS.trans hgr).trans (mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM_le (by positivity))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hM_le hb)

/-- Bound $|e^h - 1| \le e^{|h|} |h|$ via `phiSeries 1`. -/
theorem abs_expm1_le_exp_mul_abs (h : ℝ) :
    |Real.exp h - 1| ≤ Real.exp |h| * |h| := by
  rw [← mul_phiSeries_one_real, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa using abs_phiSeries_succ_le_exp_abs_div_factorial 0 h) (abs_nonneg h)

/-- Monotone image of an interval point under an antitone `halfLogSNR` lies in
`uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)`. -/
theorem halfLogSNR_mem_uIcc {α σ : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T)) {u : ℝ} (hu : u ∈ Icc t₀ T) :
    halfLogSNR α σ u ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
  ⟨(min_le_right _ _).trans (hlam_anti hu ⟨ht₀T, le_rfl⟩ hu.2),
    (hlam_anti ⟨le_rfl, ht₀T⟩ hu hu.1).trans (le_max_left _ _)⟩

/-- Every mesh step norm `hMax` is bounded by the total log-SNR span
$|\lambda_T - \lambda_{t_0}|$. -/
theorem hMax_le_total_variation {M : ℕ} (hM : 1 ≤ M) {α σ : ℝ → ℝ} {t₀ T : ℝ}
    {t : Fin (M + 1) → ℝ} (ht0 : t 0 = t₀) (htM : t (Fin.last M) = T) (hmono : StrictMono t)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T)) :
    hMax hM α σ t ≤ |halfLogSNR α σ T - halfLogSNR α σ t₀| := by
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have h1 := hlam_anti (ht_mem 0) (ht_mem i.castSucc) (hmono.monotone (Fin.zero_le _))
  have h2 := hlam_anti (ht_mem i.castSucc) (ht_mem i.succ) (hmono i.castSucc_lt_succ).le
  have h3 := hlam_anti (ht_mem i.succ) (ht_mem (Fin.last M)) (hmono.monotone (Fin.le_last _))
  rw [ht0] at h1; rw [htM] at h3
  have hs_np : hStep α σ t i ≤ 0 := by dsimp only [hStep]; linarith
  have ht_np : halfLogSNR α σ T - halfLogSNR α σ t₀ ≤ 0 := by linarith
  rw [abs_of_nonpos hs_np, abs_of_nonpos ht_np]; dsimp only [hStep]; linarith

section ScaledVJPTrajectories

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Scaled state VJP trajectory along the half log-SNR coordinate:
$V_{\boldsymbol{x}}(\lambda) = \alpha_{t_\lambda(\lambda)}^2 \,
\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L
D_{\boldsymbol{x}} \boldsymbol{\epsilon}_\theta(\boldsymbol{x}(t_\lambda(\lambda)),
\boldsymbol{z}, t_\lambda(\lambda))$. -/
noncomputable def logSNRScaledVJPX (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) : X →L[ℝ] ℝ :=
  modelScaledVJPX α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Definitional unfolding of `logSNRScaledVJPX`. -/
theorem logSNRScaledVJPX_def (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) :
    logSNRScaledVJPX α t_lam ε θ x z a_x l =
      modelScaledVJPX α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l) := by rfl

/-- Scaled conditioning VJP trajectory along the half log-SNR coordinate:
$V_{\boldsymbol{z}}(\lambda) = \alpha_{t_\lambda(\lambda)} \,
\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L
D_{\boldsymbol{z}} \boldsymbol{\epsilon}_\theta(\boldsymbol{x}(t_\lambda(\lambda)),
\boldsymbol{z}, t_\lambda(\lambda))$. -/
noncomputable def logSNRScaledVJPZ (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) : Z →L[ℝ] ℝ :=
  modelScaledVJPZ α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Definitional unfolding of `logSNRScaledVJPZ`. -/
theorem logSNRScaledVJPZ_def (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) :
    logSNRScaledVJPZ α t_lam ε θ x z a_x l =
      modelScaledVJPZ α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l) := by rfl

/-- Scaled parameter VJP trajectory along the half log-SNR coordinate:
$V_\theta(\lambda) = \alpha_{t_\lambda(\lambda)} \,
\boldsymbol{a}_{\boldsymbol{x}}(t_\lambda(\lambda)) \circ_L
D_\theta \boldsymbol{\epsilon}_\theta(\boldsymbol{x}(t_\lambda(\lambda)),
\boldsymbol{z}, t_\lambda(\lambda))$. -/
noncomputable def logSNRScaledVJPTheta (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) : Θ →L[ℝ] ℝ :=
  modelScaledVJPTheta α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Definitional unfolding of `logSNRScaledVJPTheta`. -/
theorem logSNRScaledVJPTheta_def (α t_lam : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X)
    (θ : Θ) (x : ℝ → X) (z : Z) (a_x : ℝ → X →L[ℝ] ℝ) (l : ℝ) :
    logSNRScaledVJPTheta α t_lam ε θ x z a_x l =
      modelScaledVJPTheta α ε θ (x (t_lam l)) z (a_x (t_lam l)) (t_lam l) := by rfl

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Restriction of the $(k - 1)$-th order log-SNR Taylor expansion of the state adjoint
solution $\boldsymbol{a}_{\boldsymbol{x}}$ from $[t_0, T]$ to any subinterval
`uIcc u v ⊆ Icc t₀ T`. -/
theorem adjoint_x_taylor_on_sub {t₀ T u v M_k : ℝ} (k : ℕ)
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ}
    (ht₀T : t₀ ≤ T) (hsub_t : uIcc u v ⊆ Icc t₀ T)
    (hα : ∀ w ∈ Icc t₀ T, DifferentiableAt ℝ α w) (hσ : ∀ w ∈ Icc t₀ T, DifferentiableAt ℝ σ w)
    (hα_pos : ∀ w ∈ Icc t₀ T, 0 < α w) (hσ_pos : ∀ w ∈ Icc t₀ T, 0 < σ w)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ w ∈ Icc t₀ T, t_lam (halfLogSNR α σ w) = w)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hJx_cont : ContinuousOn (fun w ↦ fderiv ℝ (fun x' ↦ ε θ x' z w) (x w)) (Icc t₀ T))
    (ha_x : ∀ w ∈ Icc t₀ T, HasDerivAt a_x
      (-(vpDrift α w • a_x w) - (vpDiffusionSq α σ w / (2 * σ w)) •
        (a_x w).comp (fderiv ℝ (fun x' ↦ ε θ x' z w) (x w))) w)
    (hVx_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPX α t_lam ε θ x z a_x)) l)
    (hVx_cont : ContinuousOn (iteratedDeriv k (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM_k : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖iteratedDeriv k (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M_k) :
    let h := halfLogSNR α σ v - halfLogSNR α σ u
    let V_x := logSNRScaledVJPX α t_lam ε θ x z a_x
    ∃ R_x : X →L[ℝ] ℝ,
      a_x v = (α u / α v) • a_x u +
        (1 / α v) • (∑ n ∈ Finset.range k,
          ((σ v / α v) * h ^ (n + 1) * NumericalAnalysis.phiSeries (n + 1) h) •
            iteratedDeriv n V_x (halfLogSNR α σ u)) + R_x ∧
      ‖R_x‖ ≤ ((σ v / α v ^ 2) * Real.exp |h| * M_k / ((k + 1).factorial : ℝ)) *
        |h| ^ (k + 1) := by
  have hu_mem : u ∈ Icc t₀ T := hsub_t left_mem_uIcc
  have hv_mem : v ∈ Icc t₀ T := hsub_t right_mem_uIcc
  have hsub_lam : uIcc (halfLogSNR α σ u) (halfLogSNR α σ v) ⊆
      uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
    uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hu_mem)
      (halfLogSNR_mem_uIcc ht₀T hlam_anti hv_mem)
  have hmap_sub : halfLogSNR α σ '' uIcc u v ⊆
      uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) := by
    rintro _ ⟨w, hw, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T hlam_anti (hsub_t hw)
  exact adjoint_x_exact_logSNR_taylor k
    (fun w hw ↦ hα w (hsub_t hw)) (fun w hw ↦ hσ w (hsub_t hw))
    (fun w hw ↦ hα_pos w (hsub_t hw)) (fun w hw ↦ hσ_pos w (hsub_t hw))
    (hlam'_cont.mono hsub_t) (fun w hw ↦ ht_inv w (hsub_t hw))
    (ht_cont.mono hmap_sub) (hJx_cont.mono hsub_t) (fun w hw ↦ ha_x w (hsub_t hw))
    (fun l _ ↦ by rw [logSNRScaledVJPX_def, modelScaledVJPX_def])
    (fun m' hm' l hl ↦ hVx_diff m' hm' l (hsub_lam hl))
    (hVx_cont.mono hsub_lam) (fun l hl ↦ hM_k l (hsub_lam hl))

/-- Existence of positive uniform upper bounds on $\alpha_u$, $1/\alpha_u$, and
$\sigma_u/\alpha_u$ over $[t_0, T]$. -/
theorem exists_schedule_sup_bounds {α σ : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u) :
    (∃ B_α : ℝ, 0 < B_α ∧ ∀ u ∈ Icc t₀ T, α u ≤ B_α) ∧
    (∃ B_inv : ℝ, 0 < B_inv ∧ ∀ u ∈ Icc t₀ T, 1 / α u ≤ B_inv) ∧
    (∃ B_rat : ℝ, 0 < B_rat ∧ ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat) := by
  have ht0_mem : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht₀T⟩
  have hα_cont : ContinuousOn α (Icc t₀ T) := fun u hu ↦ (hα u hu).continuousAt.continuousWithinAt
  have hσ_cont : ContinuousOn σ (Icc t₀ T) := fun u hu ↦ (hσ u hu).continuousAt.continuousWithinAt
  have hinv_cont : ContinuousOn (fun u ↦ 1 / α u) (Icc t₀ T) :=
    continuousOn_const.div hα_cont fun u hu ↦ (hα_pos u hu).ne'
  have hrat_cont : ContinuousOn (fun u ↦ σ u / α u) (Icc t₀ T) :=
    hσ_cont.div hα_cont fun u hu ↦ (hα_pos u hu).ne'
  exact ⟨⟨sSup (α '' Icc t₀ T),
      (hα_pos t₀ ht0_mem).trans_le (le_sSup_on_Icc hα_cont ht0_mem),
      fun _ hu ↦ le_sSup_on_Icc hα_cont hu⟩,
    ⟨sSup ((fun u ↦ 1 / α u) '' Icc t₀ T),
      (one_div_pos.mpr (hα_pos t₀ ht0_mem)).trans_le (le_sSup_on_Icc hinv_cont ht0_mem),
      fun _ hu ↦ le_sSup_on_Icc hinv_cont hu⟩,
    ⟨sSup ((fun u ↦ σ u / α u) '' Icc t₀ T),
      (div_pos (hσ_pos t₀ ht0_mem) (hα_pos t₀ ht0_mem)).trans_le
        (le_sSup_on_Icc hrat_cont ht0_mem),
      fun _ hu ↦ le_sSup_on_Icc hrat_cont hu⟩⟩

/-- Existence of a common uniform upper bound $L_\varepsilon \ge 0$ on the three partial Jacobian
operator norms of $\boldsymbol{\epsilon}_\theta$ along $\boldsymbol{x}_u$ on $[t_0, T]$. -/
theorem exists_jacobian_sup_bound {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hJx_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) (Icc t₀ T))
    (hJz_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z) (Icc t₀ T))
    (hJθ_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ) (Icc t₀ T)) :
    ∃ L_ε : ℝ, 0 ≤ L_ε ∧ ∀ u ∈ Icc t₀ T,
      ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L_ε ∧
      ‖fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z‖ ≤ L_ε ∧
      ‖fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ‖ ≤ L_ε := by
  let L₀ := max (sSup ((fun u ↦ ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖) '' Icc t₀ T))
    (max (sSup ((fun u ↦ ‖fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z‖) '' Icc t₀ T))
      (sSup ((fun u ↦ ‖fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ‖) '' Icc t₀ T)))
  have hL : ∀ u ∈ Icc t₀ T, ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L₀ ∧
      ‖fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z‖ ≤ L₀ ∧
      ‖fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ‖ ≤ L₀ := fun u hu ↦
    ⟨(le_sSup_on_Icc hJx_cont.norm hu).trans (le_max_left _ _),
     (le_sSup_on_Icc hJz_cont.norm hu).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (le_sSup_on_Icc hJθ_cont.norm hu).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact ⟨L₀, (norm_nonneg _).trans (hL t₀ ⟨le_rfl, ht₀T⟩).1, hL⟩

/-- Existence of a common uniform upper bound $M_1 \ge 0$ on the first log-SNR derivatives of the
three scaled VJP trajectories on $\mathrm{uIcc}(\lambda_{t_0}, \lambda_T)$. -/
theorem exists_vjp_deriv1_sup_bound
    {V_x : ℝ → X →L[ℝ] ℝ} {V_z : ℝ → Z →L[ℝ] ℝ} {V_θ : ℝ → Θ →L[ℝ] ℝ} {a b : ℝ}
    (hVx : ContinuousOn (deriv V_x) (uIcc a b))
    (hVz : ContinuousOn (deriv V_z) (uIcc a b))
    (hVθ : ContinuousOn (deriv V_θ) (uIcc a b)) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ l ∈ uIcc a b,
      ‖deriv V_x l‖ ≤ M₁ ∧ ‖deriv V_z l‖ ≤ M₁ ∧ ‖deriv V_θ l‖ ≤ M₁ := by
  let M₀ := max (sSup ((fun l ↦ ‖deriv V_x l‖) '' uIcc a b))
    (max (sSup ((fun l ↦ ‖deriv V_z l‖) '' uIcc a b))
      (sSup ((fun l ↦ ‖deriv V_θ l‖) '' uIcc a b)))
  have hM : ∀ l ∈ uIcc a b,
      ‖deriv V_x l‖ ≤ M₀ ∧ ‖deriv V_z l‖ ≤ M₀ ∧ ‖deriv V_θ l‖ ≤ M₀ := fun l hl ↦
    ⟨(le_sSup_norm_on_uIcc hVx hl).trans (le_max_left _ _),
     (le_sSup_norm_on_uIcc hVz hl).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (le_sSup_norm_on_uIcc hVθ hl).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact ⟨M₀, (norm_nonneg _).trans (hM a left_mem_uIcc).1, hM⟩

end ScaledVJPTrajectories

/-! ### 3. Linear VP Schedule Identities and Uniform Log-SNR Discretization Grids -/

section LinearVPGrid

/-- Evaluation of `linearVPAlpha` along the inverse half log-SNR map `linearVPInvHalfLogSNR`:
$\alpha_{t_\lambda(\lambda)} = (1 + e^{-2\lambda})^{-1/2}$. -/
theorem linearVPAlpha_invHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) (l : ℝ) :
    linearVPAlpha β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) =
      1 / Real.sqrt (1 + Real.exp (-2 * l)) := by
  have hlog_nn : 0 ≤ Real.log (1 + Real.exp (-2 * l)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-2 * l)])
  have hdisc_nn : 0 ≤ β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l)) := by
    have hdiff : 0 < β₁ - β₀ := sub_pos.mpr hβ
    positivity
  set r := Real.sqrt (β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l)))
  have hr_sq : r ^ 2 = β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l)) :=
    Real.sq_sqrt hdisc_nn
  have hne : β₁ - β₀ ≠ 0 := sub_ne_zero.mpr hβ.ne'
  have hlogα : linearVPLogAlpha β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) =
      -((1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * l))) := by
    rw [linearVPLogAlpha_def, linearVPInvHalfLogSNR_def]
    change -((β₁ - β₀) / 4) * ((-β₀ + r) / (β₁ - β₀)) ^ 2 - (β₀ / 2) * ((-β₀ + r) / (β₁ - β₀)) =
      -((1 / 2 : ℝ) * Real.log (1 + Real.exp (-2 * l)))
    have halg : -((β₁ - β₀) / 4) * ((-β₀ + r) / (β₁ - β₀)) ^ 2 -
        (β₀ / 2) * ((-β₀ + r) / (β₁ - β₀)) = -(r ^ 2 - β₀ ^ 2) / (4 * (β₁ - β₀)) := by
      field_simp; ring
    rw [halg, hr_sq]; field_simp; ring
  have hpos_arg : 0 < 1 + Real.exp (-2 * l) := by linarith [Real.exp_pos (-2 * l)]
  rw [linearVPAlpha_def, hlogα, Real.exp_neg, mul_comm (1 / 2 : ℝ), Real.exp_mul,
    Real.exp_log hpos_arg, ← Real.sqrt_eq_rpow, one_div]

/-- Evaluation of `linearVPSigmaSq` along `linearVPInvHalfLogSNR`:
$\sigma_{t_\lambda(\lambda)}^2 = e^{-2\lambda} / (1 + e^{-2\lambda})$. -/
theorem linearVPSigmaSq_invHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) (l : ℝ) :
    linearVPSigmaSq β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) =
      Real.exp (-2 * l) / (1 + Real.exp (-2 * l)) := by
  have hpos_arg : 0 < 1 + Real.exp (-2 * l) := by linarith [Real.exp_pos (-2 * l)]
  rw [linearVPSigmaSq_def, linearVPAlpha_invHalfLogSNR hβ l, div_pow, one_pow,
    Real.sq_sqrt hpos_arg.le]
  field_simp; ring

/-- Evaluation of `linearVPSigma` along `linearVPInvHalfLogSNR`:
$\sigma_{t_\lambda(\lambda)} = e^{-\lambda} / \sqrt{1 + e^{-2\lambda}}$. -/
theorem linearVPSigma_invHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) (l : ℝ) :
    linearVPSigma β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) =
      Real.exp (-l) / Real.sqrt (1 + Real.exp (-2 * l)) := by
  rw [linearVPSigma_def, linearVPSigmaSq_invHalfLogSNR hβ l,
    show Real.exp (-2 * l) = (Real.exp (-l)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Noise-to-signal ratio $\sigma / \alpha$ along `linearVPInvHalfLogSNR` equals
$e^{-\lambda}$. -/
theorem sigma_div_alpha_invHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) (l : ℝ) :
    linearVPSigma β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) /
      linearVPAlpha β₀ β₁ (linearVPInvHalfLogSNR β₀ β₁ l) = Real.exp (-l) := by
  have hpos_arg : 0 < 1 + Real.exp (-2 * l) := by linarith [Real.exp_pos (-2 * l)]
  rw [linearVPSigma_invHalfLogSNR hβ l, linearVPAlpha_invHalfLogSNR hβ l]
  have hsq_ne : Real.sqrt (1 + Real.exp (-2 * l)) ≠ 0 := (Real.sqrt_pos.mpr hpos_arg).ne'
  field_simp

/-- Right-inverse identity `halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁)
(linearVPInvHalfLogSNR β₀ β₁ l) = l`. -/
theorem halfLogSNR_linearVPInvHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) (l : ℝ) :
    halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁) (linearVPInvHalfLogSNR β₀ β₁ l) =
      l := by
  rw [halfLogSNR_def, ← inv_div, Real.log_inv, sigma_div_alpha_invHalfLogSNR hβ l,
    Real.log_exp, neg_neg]

/-- Strict antitonicity of the inverse half log-SNR map `linearVPInvHalfLogSNR`. -/
theorem strictAnti_linearVPInvHalfLogSNR {β₀ β₁ : ℝ} (hβ : β₀ < β₁) :
    StrictAnti (linearVPInvHalfLogSNR β₀ β₁) := by
  intro l₁ l₂ hlt
  have hdiff : 0 < β₁ - β₀ := sub_pos.mpr hβ
  have hexp : Real.exp (-2 * l₂) < Real.exp (-2 * l₁) := Real.exp_lt_exp.mpr (by linarith)
  have hlog : Real.log (1 + Real.exp (-2 * l₂)) < Real.log (1 + Real.exp (-2 * l₁)) :=
    Real.log_lt_log (by linarith [Real.exp_pos (-2 * l₂)]) (by linarith)
  have hsqrt : Real.sqrt (β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l₂))) <
      Real.sqrt (β₀ ^ 2 + 2 * (β₁ - β₀) * Real.log (1 + Real.exp (-2 * l₁))) :=
    Real.sqrt_lt_sqrt (by
      have := Real.log_nonneg (by linarith [Real.exp_pos (-2 * l₂)] :
        1 ≤ 1 + Real.exp (-2 * l₂))
      positivity) (by gcongr)
  rw [linearVPInvHalfLogSNR_def, linearVPInvHalfLogSNR_def]
  exact div_lt_div_of_pos_right (by linarith) hdiff

/-- Strict antitonicity of the half log-SNR schedule on $(0, \infty)$ for linear VP with
$0 < \beta_0 < \beta_1$. -/
theorem halfLogSNR_linearVP_strictAntiOn {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ < β₁) :
    StrictAntiOn (halfLogSNR (linearVPAlpha β₀ β₁) (linearVPSigma β₀ β₁)) (Ioi 0) := by
  intro u hu v hv huv
  have hdiff : 0 < β₁ - β₀ := sub_pos.mpr hβ
  have huv_log : linearVPLogAlpha β₀ β₁ v < linearVPLogAlpha β₀ β₁ u := by
    rw [linearVPLogAlpha_def, linearVPLogAlpha_def]
    have hsq : u ^ 2 < v ^ 2 := sq_lt_sq' (by linarith [hu.out]) huv
    have hp1 : ((β₁ - β₀) / 4) * u ^ 2 < ((β₁ - β₀) / 4) * v ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    have hp2 : (β₀ / 2) * u < (β₀ / 2) * v := mul_lt_mul_of_pos_left huv (by positivity)
    linarith
  have hα_lt : linearVPAlpha β₀ β₁ v < linearVPAlpha β₀ β₁ u := by
    simpa [linearVPAlpha_def] using Real.exp_lt_exp.mpr huv_log
  have hαv_pos := linearVPAlpha_pos β₀ β₁ v
  have hαu_pos := linearVPAlpha_pos β₀ β₁ u
  have hσu_pos := linearVPSigma_pos hβ₀ hβ.le hu
  have hσv_pos := linearVPSigma_pos hβ₀ hβ.le hv
  have hσ_lt : linearVPSigma β₀ β₁ u < linearVPSigma β₀ β₁ v := by
    refine Real.sqrt_lt_sqrt (linearVPSigmaSq_pos hβ₀ hβ.le hu).le ?_
    rw [linearVPSigmaSq_def, linearVPSigmaSq_def]
    nlinarith
  have hdiv_lt : linearVPAlpha β₀ β₁ v / linearVPSigma β₀ β₁ v <
      linearVPAlpha β₀ β₁ u / linearVPSigma β₀ β₁ u :=
    (div_lt_div_iff₀ hσv_pos hσu_pos).mpr (by nlinarith [hα_lt, hσ_lt, hαv_pos, hσu_pos])
  exact Real.log_lt_log (div_pos hαv_pos hσv_pos) hdiv_lt

/-- Verification of all schedule regularity, positivity, monotonicity, and inverse-map
hypotheses on $[t_0, T]$ ($0 < t_0$) for the linear VP schedule
$(\beta_0 = 1/10, \beta_1 = 20)$. -/
theorem linearVP_schedule_props {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    (∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) ∧
    (∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u) ∧
    (∀ u ∈ Icc t₀ T, 0 < α u) ∧
    (∀ u ∈ Icc t₀ T, 0 < σ u) ∧
    AntitoneOn (halfLogSNR α σ) (Icc t₀ T) ∧
    ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T) ∧
    (∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u) ∧
    ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)) := by
  intro α σ t_lam
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have hu_pos : ∀ u ∈ Icc t₀ T, 0 < u := fun u hu ↦ ht₀.trans_le hu.1
  have hα_diff : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u := fun u _ ↦
    (hasDerivAt_linearVPAlpha (1 / 10) 20 u).differentiableAt
  have hσSq_pos : ∀ u ∈ Icc t₀ T, 0 < linearVPSigmaSq (1 / 10) 20 u := fun u hu ↦
    linearVPSigmaSq_pos hβ₀ hβ.le (hu_pos u hu)
  have hσ_diff : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u := fun u hu ↦
    (hasDerivAt_linearVPSigma (hσSq_pos u hu)).differentiableAt
  have hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u := fun u _ ↦ linearVPAlpha_pos (1 / 10) 20 u
  have hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u := fun u hu ↦ linearVPSigma_pos hβ₀ hβ.le (hu_pos u hu)
  have hanti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T) :=
    (halfLogSNR_linearVP_strictAntiOn hβ₀ hβ).antitoneOn.mono fun u hu ↦ hu_pos u hu
  have hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T) := by
    have hcongr : EqOn (deriv (halfLogSNR α σ))
        (fun u ↦ -(((20 - 1 / 10) * u + 1 / 10) / (2 * linearVPSigmaSq (1 / 10) 20 u)))
        (Icc t₀ T) := by
      intro u hu
      have h1 := neg_vpDiffusionSq_div_two_sigma (hα_diff u hu) (hσ_diff u hu)
        (hα_pos u hu).ne' (hσ_pos u hu).ne'
      have h2 := vpDiffusionSq_linearVP (hσSq_pos u hu)
      have hσ_ne : σ u ≠ 0 := (hσ_pos u hu).ne'
      have hsq : σ u ^ 2 = linearVPSigmaSq (1 / 10) 20 u :=
        Real.sq_sqrt (hσSq_pos u hu).le
      rw [h2] at h1
      have h3 : deriv (halfLogSNR α σ) u = -(((20 - 1 / 10) * u + 1 / 10) / (2 * σ u ^ 2)) := by
        have hσ0 : σ u * deriv (halfLogSNR α σ) u = -(((20 - 1 / 10) * u + 1 / 10) / (2 * σ u)) :=
          h1.symm
        field_simp at hσ0 ⊢; linarith
      rw [h3, hsq]
    refine ContinuousOn.congr ?_ hcongr
    have hnum : ContinuousOn (fun u : ℝ ↦ (20 - 1 / 10 : ℝ) * u + 1 / 10) (Icc t₀ T) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hden : ContinuousOn (fun u : ℝ ↦ 2 * linearVPSigmaSq (1 / 10) 20 u) (Icc t₀ T) :=
      continuous_const.continuousOn.mul
        (fun u _ ↦ (hasDerivAt_linearVPSigmaSq (1 / 10) 20 u).continuousAt.continuousWithinAt)
    exact (hnum.div hden fun u hu ↦ by linarith [hσSq_pos u hu]).neg
  have ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u := fun u hu ↦
    linearVPInvHalfLogSNR_halfLogSNR hβ₀ hβ (hu_pos u hu)
  exact ⟨hα_diff, hσ_diff, hα_pos, hσ_pos, hanti, hlam'_cont, ht_inv,
    (continuous_linearVPInvHalfLogSNR (1 / 10) 20).continuousOn⟩

/-- Uniform half log-SNR discretization grid $\{t_k\}_{k=0}^M$ on $[t_0, T]$ for the schedule
$(\alpha, \sigma, t_\lambda)$. -/
noncomputable def uniformLogSNRGrid (α σ : ℝ → ℝ) (t_lam : ℝ → ℝ) (t₀ T : ℝ)
    (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  t_lam (halfLogSNR α σ t₀ + ((k : ℕ) : ℝ) * (halfLogSNR α σ T - halfLogSNR α σ t₀) / (M : ℝ))

private theorem uniformLogSNRGrid_eq {M : ℕ} (hM : 1 ≤ M) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ < T) :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let t := uniformLogSNRGrid α σ t_lam t₀ T M
    t 0 = t₀ ∧ t (Fin.last M) = T ∧ StrictMono t ∧
    (∀ i : Fin M,
      hStep α σ t i = (halfLogSNR α σ T - halfLogSNR α σ t₀) / (M : ℝ)) := by
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlam_lt : halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) T <
      halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) t₀ :=
    halfLogSNR_linearVP_strictAntiOn hβ₀ hβ ht₀ (ht₀.trans ht₀T) ht₀T
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [uniformLogSNRGrid, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul,
      zero_div, add_zero]
    exact linearVPInvHalfLogSNR_halfLogSNR hβ₀ hβ ht₀
  · simp only [uniformLogSNRGrid, Fin.val_last]
    rw [mul_div_cancel_left₀ _ hM_pos.ne', add_sub_cancel]
    exact linearVPInvHalfLogSNR_halfLogSNR hβ₀ hβ (ht₀.trans ht₀T)
  · intro j₁ j₂ hj
    apply strictAnti_linearVPInvHalfLogSNR hβ
    have hj' : ((j₁ : ℕ) : ℝ) < ((j₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hj
    have hdiff_neg : halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) T -
        halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) t₀ < 0 :=
      sub_neg.mpr hlam_lt
    have hstep_lt : ((j₂ : ℕ) : ℝ) * (halfLogSNR (linearVPAlpha (1 / 10) 20)
          (linearVPSigma (1 / 10) 20) T -
          halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) t₀) / (M : ℝ) <
        ((j₁ : ℕ) : ℝ) * (halfLogSNR (linearVPAlpha (1 / 10) 20)
          (linearVPSigma (1 / 10) 20) T -
          halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) t₀) / (M : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_lt_mul_of_neg_right hj' (div_neg_of_neg_of_pos hdiff_neg hM_pos)
    linarith
  · intro i
    rw [hStep_def]
    simp only [uniformLogSNRGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [halfLogSNR_linearVPInvHalfLogSNR hβ, halfLogSNR_linearVPInvHalfLogSNR hβ]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    field_simp; ring

/-- Endpoint, monotonicity, uniform step-size, mesh norm, grid regularity, and unit step-ratio
properties of `uniformLogSNRGrid` for the linear VP schedule $(\beta_0 = 1/10, \beta_1 = 20)$. -/
theorem uniformLogSNRGrid_props {M : ℕ} (hM : 1 ≤ M) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ < T) :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let t := uniformLogSNRGrid α σ t_lam t₀ T M
    let H := |halfLogSNR α σ T - halfLogSNR α σ t₀|
    t 0 = t₀ ∧
    t (Fin.last M) = T ∧
    StrictMono t ∧
    (∀ i : Fin M,
      hStep α σ t i = (halfLogSNR α σ T - halfLogSNR α σ t₀) / (M : ℝ)) ∧
    hMax hM α σ t = H / (M : ℝ) ∧
    (M : ℝ) * hMax hM α σ t ≤ H ∧
    (∀ i (hi : i + 2 ≤ M), (1 : ℝ) ≤ stepRatio hi α σ t) := by
  intro α σ t_lam t H
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlam_lt : halfLogSNR α σ T < halfLogSNR α σ t₀ :=
    halfLogSNR_linearVP_strictAntiOn hβ₀ hβ ht₀ (ht₀.trans ht₀T) ht₀T
  obtain ⟨ht0_eq, htM_eq, hmono, hstep_eq⟩ := uniformLogSNRGrid_eq hM ht₀ ht₀T
  have heach : ∀ i : Fin M, |hStep α σ t i| = H / (M : ℝ) := fun i ↦ by
    rw [hstep_eq i, abs_div, abs_of_pos hM_pos]
  have hmax_eq : hMax hM α σ t = H / (M : ℝ) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦ (heach i).le
    · rw [← heach ⟨0, hM⟩]
      exact abs_hStep_le_hMax hM α σ t ⟨0, hM⟩
  have hgrid : (M : ℝ) * hMax hM α σ t ≤ H := by
    rw [hmax_eq, mul_div_cancel₀ _ hM_pos.ne']
  have hρ : ∀ i (hi : i + 2 ≤ M), (1 : ℝ) ≤ stepRatio hi α σ t := fun i hi ↦ by
    rw [stepRatio_def, hstep_eq ⟨i, by omega⟩, hstep_eq ⟨i + 1, by omega⟩,
      div_self (div_ne_zero (sub_ne_zero.mpr hlam_lt.ne) hM_pos.ne')]
  exact ⟨ht0_eq, htM_eq, hmono, hstep_eq, hmax_eq, hgrid, hρ⟩

end LinearVPGrid

end Papers.arxiv_2405_15020
