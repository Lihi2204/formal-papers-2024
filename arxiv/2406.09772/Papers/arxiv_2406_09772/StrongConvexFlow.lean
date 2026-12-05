module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.BregmanLemmas
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Convex Accelerated Gradient Flow and Discrete `AOR-HB` Equivalence

Formalization of the continuous-time heavy-ball and accelerated gradient flows (`eq: HB flow`,
`eq:velocity`, `eq:AGD flow`), the strong Lyapunov property (`lem: strong Lya AOR appendix`), and
the bidirectional equivalence between the coupled two-variable `AOR-HB` scheme (`eq:AGD1`–`eq:AGD2`)
and the three-term `AOR-HB` algorithm (`eq:AOR-HB triple`, `alg:AOR-HB`) from Jingrong Wei and
Long Chen, *Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence
with Broad Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Sections 1–2
and Appendix C), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Continuous ODEs & equivalence**: `IsHeavyBallFlow`, `IsVelocityHeavyBallFlow`, `IsAGDFlow`,
  `isVelocityHeavyBallFlow_implies_isHeavyBallFlow`,
  `isHeavyBallFlow_iff_exists_isVelocityHeavyBallFlow`,
  `isHeavyBallFlow_iff_exists_isAGDFlow`, `isAGDFlow_iff_isVelocityHeavyBallFlow`,
  `isAGDFlow_iff_isVelocityHeavyBallFlow_sub`.
- **Strong Lyapunov decay**: `agdLyapunov`, `agdFlowField`, `agdLyapunovGrad`,
  `agdLyapunov_eq_bregmanDivergence_add`, `hasFDerivAt_agdLyapunov`,
  `agdFlow_strong_lyapunov`, `agdFlow_exp_decay_of_deriv`, `agdFlow_exp_decay`.
- **Discrete `AOR-HB` schemes & equivalence**: `aorhbAlpha`, `aorhbGamma`, `aorhbBeta`,
  `IsAORHBTwoVarStep`, `aorhbTwoVarSeq`, `IsAORHBThreeTermStep`, `aorhbThreeTermSeq`,
  `aorhbCompanionY`, `isAORHBTwoVarStep_implies_threeTerm`, `isAORHBThreeTermStep_implies_twoVar`,
  `isAORHBTwoVarStep_forall_iff_threeTerm`, `aorhbTwoVarSeq_fst_eq_threeTermSeq`,
  `aorhb_correctionIE_general`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772`, `arXiv:2406.09772v2`):

- Section 1 (`eq: HB flow`, `eq:AOR-HB triple`, `eq:AGD flow`, `eq:velocity`):
  `IsHeavyBallFlow`, `IsVelocityHeavyBallFlow`, `IsAGDFlow`, `aorhbGamma`, `aorhbBeta`,
  `IsAORHBThreeTermStep`.
- Section 2 (`alg:AOR-HB`, `eq:AGD1`–`eq:AGD2`): `aorhbAlpha`, `IsAORHBTwoVarStep`,
  `aorhbTwoVarSeq`, `aorhbThreeTermSeq`, `isAORHBTwoVarStep_forall_iff_threeTerm`.
- Appendix C (Lemma C.1, Eq. (36)):
  `agdLyapunov`, `agdFlowField`, `agdLyapunovGrad`, `agdFlow_strong_lyapunov`,
  `agdFlow_exp_decay`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

/-! ### Continuous-time heavy-ball and accelerated gradient flows -/

section ContinuousFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order heavy-ball ODE `x'' + θ • x' + η • gradf x = 0`. -/
def IsHeavyBallFlow (θ η : ℝ) (gradf : E → E) (x : ℝ → E) : Prop :=
  ∃ x' x'' : ℝ → E, ∀ t : ℝ,
    HasDerivAt x (x' t) t ∧ HasDerivAt x' (x'' t) t ∧ x'' t + θ • x' t + η • gradf (x t) = 0

/-- Defining condition for `IsHeavyBallFlow`. -/
theorem isHeavyBallFlow_def (θ η : ℝ) (gradf : E → E) (x : ℝ → E) :
    IsHeavyBallFlow θ η gradf x = (∃ x' x'' : ℝ → E, ∀ t : ℝ, HasDerivAt x (x' t) t ∧
      HasDerivAt x' (x'' t) t ∧ x'' t + θ • x' t + η • gradf (x t) = 0) := rfl

/-- First-order velocity reformulation of the heavy-ball ODE. -/
def IsVelocityHeavyBallFlow (θ η : ℝ) (gradf : E → E) (x v : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (v t) t ∧ HasDerivAt v (-θ • v t - η • gradf (x t)) t

/-- Defining condition for `IsVelocityHeavyBallFlow`. -/
theorem isVelocityHeavyBallFlow_def (θ η : ℝ) (gradf : E → E) (x v : ℝ → E) :
    IsVelocityHeavyBallFlow θ η gradf x v =
      (∀ t : ℝ, HasDerivAt x (v t) t ∧ HasDerivAt v (-θ • v t - η • gradf (x t)) t) := rfl

/-- Every solution `(x, v)` to the velocity heavy-ball system satisfies `IsHeavyBallFlow`. -/
theorem isVelocityHeavyBallFlow_implies_isHeavyBallFlow {θ η : ℝ} {gradf : E → E} {x v : ℝ → E}
    (h : IsVelocityHeavyBallFlow θ η gradf x v) : IsHeavyBallFlow θ η gradf x :=
  ⟨v, fun t ↦ -θ • v t - η • gradf (x t), fun t ↦ ⟨(h t).1, (h t).2, by module⟩⟩

/-- `IsHeavyBallFlow θ η gradf x` holds iff some `v` solves `IsVelocityHeavyBallFlow`. -/
theorem isHeavyBallFlow_iff_exists_isVelocityHeavyBallFlow (θ η : ℝ) (gradf : E → E)
    (x : ℝ → E) :
    IsHeavyBallFlow θ η gradf x ↔ ∃ v : ℝ → E, IsVelocityHeavyBallFlow θ η gradf x v := by
  refine ⟨fun ⟨x', x'', h⟩ ↦ ⟨x', fun t ↦ ⟨(h t).1, ((h t).2.1).congr_deriv ?_⟩⟩,
    fun ⟨_, hv⟩ ↦ isVelocityHeavyBallFlow_implies_isHeavyBallFlow hv⟩
  calc x'' t = (x'' t + θ • x' t + η • gradf (x t)) - θ • x' t - η • gradf (x t) := by module
    _ = -θ • x' t - η • gradf (x t) := by rw [(h t).2.2]; module

/-- When `v` is the derivative of `x`, `IsHeavyBallFlow` and `IsVelocityHeavyBallFlow` agree. -/
theorem isHeavyBallFlow_iff_isVelocityHeavyBallFlow_of_hasDerivAt {θ η : ℝ} {gradf : E → E}
    {x v : ℝ → E} (hxv : ∀ t : ℝ, HasDerivAt x (v t) t) :
    IsHeavyBallFlow θ η gradf x ↔ IsVelocityHeavyBallFlow θ η gradf x v := by
  rw [isHeavyBallFlow_iff_exists_isVelocityHeavyBallFlow]
  refine ⟨fun ⟨w, hw⟩ t ↦ ?_, fun h ↦ ⟨v, h⟩⟩
  have hweq : w = v := funext fun s ↦ (hw s).1.unique (hxv s)
  simpa [hweq] using hw t

/-- Accelerated gradient descent first-order ODE system. -/
def IsAGDFlow (μ : ℝ) (gradf : E → E) (x y : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t

/-- Defining condition for `IsAGDFlow`. -/
theorem isAGDFlow_def (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsAGDFlow μ gradf x y =
      (∀ t : ℝ, HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t) := rfl

/-- Eliminating `y` from `IsAGDFlow μ gradf x y` yields `IsHeavyBallFlow 2 μ⁻¹ gradf x`. -/
theorem isAGDFlow_implies_isHeavyBallFlow {μ : ℝ} {gradf : E → E} {x y : ℝ → E}
    (h : IsAGDFlow μ gradf x y) : IsHeavyBallFlow 2 μ⁻¹ gradf x :=
  ⟨fun t ↦ y t - x t, fun t ↦ (x t - y t - μ⁻¹ • gradf (x t)) - (y t - x t),
    fun t ↦ ⟨(h t).1, (h t).2.sub (h t).1, by module⟩⟩

/-- From `IsHeavyBallFlow 2 μ⁻¹ gradf x` via `(x, x', x'')`, `y t := x t + x' t` solves `IsAGDFlow`.
-/
theorem isHeavyBallFlow_implies_isAGDFlow {μ : ℝ} {gradf : E → E} {x x' x'' : ℝ → E}
    (h : ∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt x' (x'' t) t ∧
      x'' t + (2 : ℝ) • x' t + μ⁻¹ • gradf (x t) = 0) :
    IsAGDFlow μ gradf x (fun t ↦ x t + x' t) := fun t ↦
  ⟨by simpa [add_sub_cancel_left] using (h t).1, ((h t).1.add (h t).2.1).congr_deriv (by
    calc x' t + x'' t
        = (x'' t + (2 : ℝ) • x' t + μ⁻¹ • gradf (x t)) - x' t - μ⁻¹ • gradf (x t) := by module
      _ = x t - (x t + x' t) - μ⁻¹ • gradf (x t) := by rw [(h t).2.2]; module)⟩

/-- `IsHeavyBallFlow 2 μ⁻¹ gradf x` holds iff some `y` solves `IsAGDFlow μ gradf x y`. -/
theorem isHeavyBallFlow_iff_exists_isAGDFlow (μ : ℝ) (gradf : E → E) (x : ℝ → E) :
    IsHeavyBallFlow 2 μ⁻¹ gradf x ↔ ∃ y : ℝ → E, IsAGDFlow μ gradf x y :=
  ⟨fun ⟨x', _, h⟩ ↦ ⟨fun t ↦ x t + x' t, isHeavyBallFlow_implies_isAGDFlow h⟩,
    fun ⟨_, hy⟩ ↦ isAGDFlow_implies_isHeavyBallFlow hy⟩

/-- Under `y = x + v`, `IsAGDFlow μ gradf x y` is equivalent to `IsVelocityHeavyBallFlow 2 μ⁻¹`.
-/
theorem isAGDFlow_iff_isVelocityHeavyBallFlow (μ : ℝ) (gradf : E → E) (x v : ℝ → E) :
    IsAGDFlow μ gradf x (fun t ↦ x t + v t) ↔ IsVelocityHeavyBallFlow 2 μ⁻¹ gradf x v := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ⟨by simpa [add_sub_cancel_left] using (h t).1,
    ((h t).1.add (h t).2).congr_deriv (by module)⟩⟩
  have hx : HasDerivAt x (v t) t := by simpa [add_sub_cancel_left] using (h t).1
  refine ⟨hx, ?_⟩
  have hsub : HasDerivAt (fun s ↦ (x s + v s) - x s)
      ((x t - (x t + v t) - μ⁻¹ • gradf (x t)) - v t) t := (h t).2.sub hx
  have heq : (fun s ↦ (x s + v s) - x s) = v := funext fun s ↦ add_sub_cancel_left _ _
  rw [heq] at hsub
  exact hsub.congr_deriv (by module)

/-- Under `v = y - x`, `IsAGDFlow μ gradf x y` is equivalent to `IsVelocityHeavyBallFlow 2 μ⁻¹`.
-/
theorem isAGDFlow_iff_isVelocityHeavyBallFlow_sub (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsAGDFlow μ gradf x y ↔ IsVelocityHeavyBallFlow 2 μ⁻¹ gradf x (fun t ↦ y t - x t) := by
  have hy : (fun t ↦ x t + (y t - x t)) = y := funext fun t ↦ add_sub_cancel (x t) (y t)
  conv_lhs => rw [← hy]
  exact isAGDFlow_iff_isVelocityHeavyBallFlow μ gradf x (fun t ↦ y t - x t)

end ContinuousFlows

/-! ### Strong Lyapunov property for `eq:AGD flow` -/

section AGDLyapunovBase

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous-time Lyapunov energy `ℰ(x, y) = f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2`. -/
def agdLyapunov (μ : ℝ) (f : E → ℝ) (xStar x y : E) : ℝ :=
  f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2

/-- Defining formula for `agdLyapunov`. -/
theorem agdLyapunov_def (μ : ℝ) (f : E → ℝ) (xStar x y : E) :
    agdLyapunov μ f xStar x y = f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2 := rfl

/-- At equilibrium `(xStar, xStar)`, `agdLyapunov` vanishes. -/
@[simp, grind =] theorem agdLyapunov_self (μ : ℝ) (f : E → ℝ) (xStar : E) :
    agdLyapunov μ f xStar xStar xStar = 0 := by simp [agdLyapunov_def]

/-- Nonnegativity of `agdLyapunov` at a global minimizer `xStar` when `0 ≤ μ`. -/
theorem agdLyapunov_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ} {xStar : E}
    (hmin : IsMinOn f univ xStar) (x y : E) : 0 ≤ agdLyapunov μ f xStar x y := by
  have hf : 0 ≤ f x - f xStar := sub_nonneg.mpr (hmin (mem_univ x))
  rw [agdLyapunov_def]; positivity

end AGDLyapunovBase

section AGDFlowFieldDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector field `𝒢(x, y) = (y - x, x - y - μ⁻¹ • gradf x)` on `WithLp 2 (E × E)`. -/
def agdFlowField (μ : ℝ) (gradf : E → E) (p : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (p.snd - p.fst, p.fst - p.snd - μ⁻¹ • gradf p.fst)

/-- Defining formula for `agdFlowField`. -/
theorem agdFlowField_def (μ : ℝ) (gradf : E → E) (p : WithLp 2 (E × E)) :
    agdFlowField μ gradf p = WithLp.toLp 2 (p.snd - p.fst, p.fst - p.snd - μ⁻¹ • gradf p.fst) :=
  rfl

/-- Evaluation of `agdFlowField` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =] theorem agdFlowField_apply (μ : ℝ) (gradf : E → E) (x y : E) :
    agdFlowField μ gradf (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (y - x, x - y - μ⁻¹ • gradf x) := rfl

/-- First component of `agdFlowField`. -/
@[simp, grind =] theorem agdFlowField_fst (μ : ℝ) (gradf : E → E) (p : WithLp 2 (E × E)) :
    (agdFlowField μ gradf p).fst = p.snd - p.fst := rfl

/-- Second component of `agdFlowField`. -/
@[simp, grind =] theorem agdFlowField_snd (μ : ℝ) (gradf : E → E) (p : WithLp 2 (E × E)) :
    (agdFlowField μ gradf p).snd = p.fst - p.snd - μ⁻¹ • gradf p.fst := rfl

/-- Gradient vector `∇ℰ(x, y) = (gradf x, μ • (y - xStar))` of `agdLyapunov`. -/
def agdLyapunovGrad (μ : ℝ) (gradf : E → E) (xStar x y : E) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (gradf x, μ • (y - xStar))

/-- Defining formula for `agdLyapunovGrad`. -/
theorem agdLyapunovGrad_def (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    agdLyapunovGrad μ gradf xStar x y = WithLp.toLp 2 (gradf x, μ • (y - xStar)) := rfl

/-- First component of `agdLyapunovGrad`. -/
@[simp, grind =] theorem agdLyapunovGrad_fst (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    (agdLyapunovGrad μ gradf xStar x y).fst = gradf x := rfl

/-- Second component of `agdLyapunovGrad`. -/
@[simp, grind =] theorem agdLyapunovGrad_snd (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    (agdLyapunovGrad μ gradf xStar x y).snd = μ • (y - xStar) := rfl

end AGDFlowFieldDefs

section AGDLyapunovCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bregman form of `agdLyapunov` when `gradf xStar = 0`. -/
theorem agdLyapunov_eq_bregmanDivergence_add (μ : ℝ) {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar) (hg0 : gradf xStar = 0) (x y : E) :
    agdLyapunov μ f xStar x y = bregmanDivergence f x xStar + (μ / 2) * ‖y - xStar‖ ^ 2 := by
  rw [agdLyapunov_def, bregmanDivergence_eq_sub_of_grad_eq_zero hxStar hg0 x]

/-- Bregman form of `agdLyapunov` at any global minimizer `xStar`. -/
theorem agdLyapunov_eq_bregmanDivergence_add_of_isMinOn (μ : ℝ) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hmin : IsMinOn f univ xStar) (x y : E) :
    agdLyapunov μ f xStar x y = bregmanDivergence f x xStar + (μ / 2) * ‖y - xStar‖ ^ 2 :=
  agdLyapunov_eq_bregmanDivergence_add μ hxStar (grad_eq_zero_of_isMinOn hxStar hmin) x y

/-- Fréchet differentiability of `agdLyapunov` with `L²`-product gradient `agdLyapunovGrad`. -/
theorem hasFDerivAt_agdLyapunov {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {p : WithLp 2 (E × E)} (hx : HasFDerivAt f (innerSL ℝ (gradf p.fst)) p.fst) :
    HasFDerivAt (fun q : WithLp 2 (E × E) ↦ agdLyapunov μ f xStar q.fst q.snd)
      (innerSL ℝ (agdLyapunovGrad μ gradf xStar p.fst p.snd)) p := by
  have hf_comp : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ f q.fst - f xStar)
      ((innerSL ℝ (gradf p.fst)).comp (WithLp.fstL 2 ℝ E E)) p :=
    (hx.comp p (WithLp.fstL 2 ℝ E E).hasFDerivAt).sub_const _
  have hy_comp : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ (μ / 2) * ‖q.snd - xStar‖ ^ 2)
      (μ • ((innerSL ℝ (p.snd - xStar)).comp (WithLp.sndL 2 ℝ E E))) p :=
    (((hasFDerivAt_half_norm_sq (p.snd - xStar)).comp p
      ((WithLp.sndL 2 ℝ E E).hasFDerivAt.sub_const xStar)).const_mul μ).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp only [Function.comp_def, WithLp.sndL_apply]; ring)
  refine (hf_comp.add hy_comp).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul,
    WithLp.prod_inner_apply, agdLyapunovGrad_def, real_inner_smul_left]
  rfl

/-- Strong Lyapunov inequality for the accelerated gradient flow `IsAGDFlow`. -/
theorem agdFlow_strong_lyapunov {μ : ℝ} (hμ : μ ≠ 0) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (xStar : E) {x : E}
    (hx : HasFDerivAt f (innerSL ℝ (gradf x)) x) (y : E) :
    agdLyapunov μ f xStar x y + (μ / 2) * ‖x - y‖ ^ 2 ≤
      -⟪agdLyapunovGrad μ gradf xStar x y, agdFlowField μ gradf (WithLp.toLp 2 (x, y))⟫_ℝ := by
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt hx xStar
  rw [norm_sub_rev xStar x, show xStar - x = -(x - xStar) by abel, inner_neg_right] at hsc
  have hsq : ‖x - xStar‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - xStar⟫_ℝ + ‖y - xStar‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (x - y) (y - xStar)
  have hμsq : (μ / 2) * ‖x - xStar‖ ^ 2 =
      (μ / 2) * ‖x - y‖ ^ 2 + μ * ⟪x - y, y - xStar⟫_ℝ + (μ / 2) * ‖y - xStar‖ ^ 2 := by
    rw [hsq]; ring
  have hrhs : -⟪agdLyapunovGrad μ gradf xStar x y,
      agdFlowField μ gradf (WithLp.toLp 2 (x, y))⟫_ℝ =
      ⟪gradf x, x - xStar⟫_ℝ - μ * ⟪x - y, y - xStar⟫_ℝ := by
    rw [WithLp.prod_inner_apply, agdLyapunovGrad_def, agdFlowField_def]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ⟪gradf x, y - x⟫_ℝ = ⟪gradf x, y - xStar⟫_ℝ - ⟪gradf x, x - xStar⟫_ℝ := by
      rw [show y - x = (y - xStar) - (x - xStar) by abel, inner_sub_right]
    have h2 : ⟪μ • (y - xStar), x - y - μ⁻¹ • gradf x⟫_ℝ =
        μ * ⟪x - y, y - xStar⟫_ℝ - ⟪gradf x, y - xStar⟫_ℝ := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_comm (y - xStar) (x - y), real_inner_comm (y - xStar) (gradf x),
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
    rw [h1, h2]; ring
  rw [hrhs, agdLyapunov_def]; linarith

/-- Continuous-time exponential Lyapunov decay along trajectories of `IsAGDFlow`. -/
theorem agdFlow_exp_decay_of_deriv {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (xStar : E) {x y : ℝ → E}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
      HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t) :
    ∀ t ≥ (0 : ℝ), agdLyapunov μ f xStar (x t) (y t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar (x 0) (y 0) := by
  let z : ℝ → WithLp 2 (E × E) := fun t ↦ WithLp.toLp 2 (x t, y t)
  have hz_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt z (agdFlowField μ gradf (z t)) t := fun t ht ↦ by
    let L : E × E →L[ℝ] WithLp 2 (E × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
    simpa [z, L, Function.comp_def, agdFlowField_apply] using
      L.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hderiv t ht).1 (hderiv t ht).2)
  have hlyap : ∀ w : WithLp 2 (E × E), (1 : ℝ) * agdLyapunov μ f xStar w.fst w.snd ≤
      -⟪agdLyapunovGrad μ gradf xStar w.fst w.snd, agdFlowField μ gradf w⟫_ℝ := fun w ↦ by
    have hs := agdFlow_strong_lyapunov hμ.ne' hf xStar (hfg w.fst) w.snd
    rw [show (WithLp.toLp 2 (w.fst, w.snd) : WithLp 2 (E × E)) = w from rfl] at hs
    linarith [show 0 ≤ (μ / 2) * ‖w.fst - w.snd‖ ^ 2 by positivity]
  intro t ht
  simpa [z] using strong_lyapunov_exp_decay
    (E := fun w : WithLp 2 (E × E) ↦ agdLyapunov μ f xStar w.fst w.snd)
    (fun w ↦ hasFDerivAt_agdLyapunov (xStar := xStar) (hfg w.fst)) hlyap hz_deriv t ht

/-- Global `IsAGDFlow` specialization of `agdFlow_exp_decay_of_deriv`. -/
theorem agdFlow_exp_decay {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (xStar : E) {x y : ℝ → E} (hflow : IsAGDFlow μ gradf x y) :
    ∀ t ≥ (0 : ℝ), agdLyapunov μ f xStar (x t) (y t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar (x 0) (y 0) :=
  agdFlow_exp_decay_of_deriv hμ hf hfg xStar fun t _ ↦ hflow t

end AGDLyapunovCalculus

/-! ### Discrete `AOR-HB` schemes, parameters, and two-variable / three-term equivalences -/

section DiscreteParameters

/-- Step size `α = √(μ / L)` for `AOR-HB`. -/
def aorhbAlpha (μ L : ℝ) : ℝ := Real.sqrt (μ / L)

/-- Defining formula for `aorhbAlpha`. -/
theorem aorhbAlpha_def (μ L : ℝ) : aorhbAlpha μ L = Real.sqrt (μ / L) := rfl

/-- Gradient step parameter `γ = 1 / (√L + √μ) ^ 2` of three-term `AOR-HB`. -/
def aorhbGamma (μ L : ℝ) : ℝ := 1 / (Real.sqrt L + Real.sqrt μ) ^ 2

/-- Defining formula for `aorhbGamma`. -/
theorem aorhbGamma_def (μ L : ℝ) : aorhbGamma μ L = 1 / (Real.sqrt L + Real.sqrt μ) ^ 2 := rfl

/-- Momentum parameter `β = L / (√L + √μ) ^ 2` of three-term `AOR-HB`. -/
def aorhbBeta (μ L : ℝ) : ℝ := L / (Real.sqrt L + Real.sqrt μ) ^ 2

/-- Defining formula for `aorhbBeta`. -/
theorem aorhbBeta_def (μ L : ℝ) : aorhbBeta μ L = L / (Real.sqrt L + Real.sqrt μ) ^ 2 := rfl

/-- Positivity of `aorhbAlpha μ L` for `0 < μ` and `0 < L`. -/
theorem aorhbAlpha_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : 0 < aorhbAlpha μ L :=
  Real.sqrt_pos.mpr (div_pos hμ hL)

/-- Nonvanishing of `aorhbAlpha μ L` for `0 < μ` and `0 < L`. -/
theorem aorhbAlpha_ne_zero {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : aorhbAlpha μ L ≠ 0 :=
  (aorhbAlpha_pos hμ hL).ne'

/-- Positivity of `1 + aorhbAlpha μ L` for `0 < μ` and `0 < L`. -/
theorem one_add_aorhbAlpha_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : 0 < 1 + aorhbAlpha μ L :=
  add_pos zero_lt_one (aorhbAlpha_pos hμ hL)

/-- Identity `1 / (1 + aorhbAlpha μ L) ^ 2 = aorhbBeta μ L` for `0 ≤ μ` and `0 < L`. -/
theorem one_div_one_add_aorhbAlpha_sq {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    1 / (1 + aorhbAlpha μ L) ^ 2 = aorhbBeta μ L := by
  rw [aorhbAlpha_def, aorhbBeta_def, Real.sqrt_div hμ]
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [show 1 + Real.sqrt μ / Real.sqrt L = (Real.sqrt L + Real.sqrt μ) / Real.sqrt L by
    field_simp, div_pow, one_div_div, Real.sq_sqrt hL.le]

/-- Identity `aorhbAlpha μ L ^ 2 / ((1 + aorhbAlpha μ L) ^ 2 * μ) = aorhbGamma μ L`. -/
theorem aorhbAlpha_sq_div_one_add_sq_mul {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    aorhbAlpha μ L ^ 2 / ((1 + aorhbAlpha μ L) ^ 2 * μ) = aorhbGamma μ L := by
  have hsq : aorhbAlpha μ L ^ 2 = μ / L := by rw [aorhbAlpha_def, Real.sq_sqrt (div_pos hμ hL).le]
  have h1α : 1 + aorhbAlpha μ L ≠ 0 := (one_add_aorhbAlpha_pos hμ hL).ne'
  calc aorhbAlpha μ L ^ 2 / ((1 + aorhbAlpha μ L) ^ 2 * μ)
      = (1 / (1 + aorhbAlpha μ L) ^ 2) * (1 / L) := by rw [hsq]; field_simp
    _ = aorhbGamma μ L := by
        rw [one_div_one_add_aorhbAlpha_sq hμ.le hL, aorhbBeta_def, aorhbGamma_def]; field_simp

end DiscreteParameters

section DiscreteSchemes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of the coupled two-variable `AOR-HB` discretization. -/
def IsAORHBTwoVarStep (μ α : ℝ) (gradf : E → E) (x y : ℕ → E) (k : ℕ) : Prop :=
  α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
    α⁻¹ • (y (k + 1) - y k) =
      x (k + 1) - y (k + 1) - μ⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))

/-- Defining condition for `IsAORHBTwoVarStep`. -/
theorem isAORHBTwoVarStep_def (μ α : ℝ) (gradf : E → E) (x y : ℕ → E) (k : ℕ) :
    IsAORHBTwoVarStep μ α gradf x y k = (α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
      α⁻¹ • (y (k + 1) - y k) =
        x (k + 1) - y (k + 1) - μ⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := rfl

/-- Explicit closed-form update characterization of `IsAORHBTwoVarStep` when `α ≠ 0`, `1 + α ≠ 0`.
-/
theorem isAORHBTwoVarStep_iff_explicit {μ α : ℝ} (hα : α ≠ 0) (h1α : 1 + α ≠ 0)
    (gradf : E → E) (x y : ℕ → E) (k : ℕ) :
    IsAORHBTwoVarStep μ α gradf x y k ↔
      x (k + 1) = (1 + α)⁻¹ • (x k + α • y k) ∧
      y (k + 1) = (1 + α)⁻¹ •
        (y k + α • x (k + 1) - (α / μ) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
  rw [isAORHBTwoVarStep_def, inv_smul_eq_iff₀ hα, inv_smul_eq_iff₀ hα,
    eq_inv_smul_iff₀ h1α, eq_inv_smul_iff₀ h1α]
  constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨?_, ?_⟩
  · calc (1 + α) • x (k + 1) = x (k + 1) - α • (y k - x (k + 1)) + α • y k := by module
      _ = x k + α • y k := by rw [← hx]; module
  · rw [smul_sub, smul_sub, smul_smul, ← div_eq_mul_inv] at hy
    calc (1 + α) • y (k + 1) = y k + (y (k + 1) - y k) + α • y (k + 1) := by module
      _ = y k + α • x (k + 1) - (α / μ) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
          rw [hy]; module
  · calc x (k + 1) - x k = (1 + α) • x (k + 1) - x k - α • x (k + 1) := by module
      _ = α • (y k - x (k + 1)) := by rw [hx]; module
  · have hy' : y (k + 1) - y k = α • x (k + 1) - α • y (k + 1) -
        (α / μ) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
      calc y (k + 1) - y k = (1 + α) • y (k + 1) - y k - α • y (k + 1) := by module
        _ = α • x (k + 1) - α • y (k + 1) -
              (α / μ) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by rw [hy]; module
    rw [hy', div_eq_mul_inv]; simp only [smul_sub, smul_smul]; module

/-- Implicit-Euler plus AOR gradient correction identity for `IsAORHBTwoVarStep`. -/
theorem aorhb_correctionIE_general {μ α : ℝ} (hα : α ≠ 0) {gradf : E → E} {x y : ℕ → E}
    {k : ℕ} (hk : IsAORHBTwoVarStep μ α gradf x y k) :
    x (k + 1) - x k = α • (y (k + 1) - x (k + 1)) - α • (y (k + 1) - y k) ∧
      y (k + 1) - y k =
        α • (x (k + 1) - y (k + 1) - μ⁻¹ • gradf (x (k + 1))) -
          α • (μ⁻¹ • (gradf (x (k + 1)) - gradf (x k))) := by
  have hx := congrArg (α • ·) hk.1
  have hy := congrArg (α • ·) hk.2
  rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at hx hy
  refine ⟨by rw [hx, ← smul_sub]; congr 1; abel, ?_⟩
  rw [hy, show (2 : ℝ) • gradf (x (k + 1)) - gradf (x k) =
    gradf (x (k + 1)) + (gradf (x (k + 1)) - gradf (x k)) by module,
    smul_add, sub_add_eq_sub_sub, smul_sub]

/-- Constructive explicit iterate sequence `(x_k, y_k)` generated by two-variable `AOR-HB`. -/
def aorhbTwoVarSeq (μ α : ℝ) (gradf : E → E) (x₀ y₀ : E) : ℕ → E × E
  | 0 => (x₀, y₀)
  | k + 1 =>
    let xy := aorhbTwoVarSeq μ α gradf x₀ y₀ k
    let xNext := (1 + α)⁻¹ • (xy.1 + α • xy.2)
    let yNext := (1 + α)⁻¹ •
      (xy.2 + α • xNext - (α / μ) • ((2 : ℝ) • gradf xNext - gradf xy.1))
    (xNext, yNext)

/-- Base value of `aorhbTwoVarSeq`. -/
@[simp, grind =] theorem aorhbTwoVarSeq_zero (μ α : ℝ) (gradf : E → E) (x₀ y₀ : E) :
    aorhbTwoVarSeq μ α gradf x₀ y₀ 0 = (x₀, y₀) := rfl

/-- `aorhbTwoVarSeq` satisfies `IsAORHBTwoVarStep` at every `k : ℕ` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem aorhbTwoVarSeq_isAORHBTwoVarStep {μ α : ℝ} (hα : α ≠ 0) (h1α : 1 + α ≠ 0)
    (gradf : E → E) (x₀ y₀ : E) (k : ℕ) :
    IsAORHBTwoVarStep μ α gradf (fun j ↦ (aorhbTwoVarSeq μ α gradf x₀ y₀ j).1)
      (fun j ↦ (aorhbTwoVarSeq μ α gradf x₀ y₀ j).2) k :=
  (isAORHBTwoVarStep_iff_explicit hα h1α _ _ _ k).mpr ⟨rfl, rfl⟩

/-- Single step of the three-term `AOR-HB` recurrence. -/
def IsAORHBThreeTermStep (μ L : ℝ) (gradf : E → E) (x : ℕ → E) (k : ℕ) : Prop :=
  x (k + 1) = x k - aorhbGamma μ L • ((2 : ℝ) • gradf (x k) - gradf (x (k - 1))) +
    aorhbBeta μ L • (x k - x (k - 1))

/-- Defining condition for `IsAORHBThreeTermStep`. -/
theorem isAORHBThreeTermStep_def (μ L : ℝ) (gradf : E → E) (x : ℕ → E) (k : ℕ) :
    IsAORHBThreeTermStep μ L gradf x k =
      (x (k + 1) = x k - aorhbGamma μ L • ((2 : ℝ) • gradf (x k) - gradf (x (k - 1))) +
        aorhbBeta μ L • (x k - x (k - 1))) := rfl

/-- Constructive three-term `AOR-HB` iterate sequence. -/
def aorhbThreeTermSeq (μ L : ℝ) (gradf : E → E) (x₀ x₁ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
    let cur := aorhbThreeTermSeq μ L gradf x₀ x₁ (k + 1)
    let prev := aorhbThreeTermSeq μ L gradf x₀ x₁ k
    cur - aorhbGamma μ L • ((2 : ℝ) • gradf cur - gradf prev) + aorhbBeta μ L • (cur - prev)

/-- `aorhbThreeTermSeq` satisfies `IsAORHBThreeTermStep` at every step `k + 1`. -/
theorem aorhbThreeTermSeq_isStep (μ L : ℝ) (gradf : E → E) (x₀ x₁ : E) (k : ℕ) :
    IsAORHBThreeTermStep μ L gradf (aorhbThreeTermSeq μ L gradf x₀ x₁) (k + 1) := by
  simp [IsAORHBThreeTermStep, aorhbThreeTermSeq]

/-- Companion sequence `y k = x (k + 1) + α⁻¹ • (x (k + 1) - x k)` reconstructing `y` from `x`.
-/
def aorhbCompanionY (α : ℝ) (x : ℕ → E) (k : ℕ) : E := x (k + 1) + α⁻¹ • (x (k + 1) - x k)

/-- Defining formula for `aorhbCompanionY`. -/
theorem aorhbCompanionY_def (α : ℝ) (x : ℕ → E) (k : ℕ) :
    aorhbCompanionY α x k = x (k + 1) + α⁻¹ • (x (k + 1) - x k) := rfl

private lemma companionY_step_eq (α : ℝ) (hα : α ≠ 0) (x : ℕ → E) (k : ℕ) :
    α⁻¹ • (aorhbCompanionY α x (k + 1) - aorhbCompanionY α x k) -
      (x (k + 1) - aorhbCompanionY α x (k + 1)) =
      ((1 + α) ^ 2 / α ^ 2) • (x (k + 2) - x (k + 1)) - α⁻¹ ^ 2 • (x (k + 1) - x k) := by
  have hc : α⁻¹ + α⁻¹ ^ 2 + 1 + α⁻¹ = (1 + α) ^ 2 / α ^ 2 := by field_simp; ring
  have h0 : aorhbCompanionY α x (k + 1) - aorhbCompanionY α x k =
      (x (k + 2) - x (k + 1)) + α⁻¹ • (x (k + 2) - x (k + 1)) - α⁻¹ • (x (k + 1) - x k) := by
    simp only [aorhbCompanionY_def]; abel
  have h1 : x (k + 1) - aorhbCompanionY α x (k + 1) =
      -(x (k + 2) - x (k + 1)) - α⁻¹ • (x (k + 2) - x (k + 1)) := by
    simp only [aorhbCompanionY_def]; abel
  rw [h0, h1, smul_sub, smul_add, smul_smul, smul_smul, ← pow_two, ← hc]; module

/-- Eliminating `y` from coupled `AOR-HB` (`α = aorhbAlpha μ L`) gives three-term `AOR-HB`. -/
theorem isAORHBTwoVarStep_implies_threeTerm {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {gradf : E → E} {x y : ℕ → E} {k : ℕ}
    (hk : IsAORHBTwoVarStep μ (aorhbAlpha μ L) gradf x y k)
    (hx_succ : (aorhbAlpha μ L)⁻¹ • (x (k + 2) - x (k + 1)) = y (k + 1) - x (k + 2)) :
    IsAORHBThreeTermStep μ L gradf x (k + 1) := by
  let α := aorhbAlpha μ L
  have hα : α ≠ 0 := aorhbAlpha_ne_zero hμ hL
  have h1α : 1 + α ≠ 0 := (one_add_aorhbAlpha_pos hμ hL).ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hy0 : y k = aorhbCompanionY α x k := by rw [aorhbCompanionY_def, hk.1]; abel
  have hy1 : y (k + 1) = aorhbCompanionY α x (k + 1) := by rw [aorhbCompanionY_def, hx_succ]; abel
  have heq : ((1 + α) ^ 2 / α ^ 2) • (x (k + 2) - x (k + 1)) - α⁻¹ ^ 2 • (x (k + 1) - x k) =
      -(μ⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
    rw [← companionY_step_eq α hα x k, ← hy0, ← hy1, hk.2]; abel
  let c := α ^ 2 / (1 + α) ^ 2
  have hc1 : c * ((1 + α) ^ 2 / α ^ 2) = 1 := by dsimp [c]; field_simp
  have hcb : c * α⁻¹ ^ 2 = aorhbBeta μ L := by
    rw [← one_div_one_add_aorhbAlpha_sq hμ.le hL]
    change c * α⁻¹ ^ 2 = 1 / (1 + α) ^ 2; dsimp [c]; field_simp
  have hcg : c * μ⁻¹ = aorhbGamma μ L := by
    rw [← aorhbAlpha_sq_div_one_add_sq_mul hμ hL]
    change c * μ⁻¹ = α ^ 2 / ((1 + α) ^ 2 * μ); dsimp [c]; field_simp
  have hmul := congrArg (c • ·) heq
  rw [smul_sub, smul_neg, smul_smul, smul_smul, smul_smul, hc1, one_smul, hcb, hcg] at hmul
  rw [isAORHBThreeTermStep_def, Nat.add_sub_cancel]
  calc x (k + 2) = x (k + 1) + (x (k + 2) - x (k + 1)) := by abel
    _ = x (k + 1) - aorhbGamma μ L • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) +
          aorhbBeta μ L • (x (k + 1) - x k) := by
        rw [show x (k + 2) - x (k + 1) =
          -(aorhbGamma μ L • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) +
            aorhbBeta μ L • (x (k + 1) - x k) by rw [← hmul]; abel]; abel

/-- Conversely, three-term `AOR-HB` gives coupled `AOR-HB` with `y = aorhbCompanionY α x`. -/
theorem isAORHBThreeTermStep_implies_twoVar {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {gradf : E → E} {x : ℕ → E} {k : ℕ}
    (hrec : IsAORHBThreeTermStep μ L gradf x (k + 1)) :
    IsAORHBTwoVarStep μ (aorhbAlpha μ L) gradf x (aorhbCompanionY (aorhbAlpha μ L) x) k := by
  let α := aorhbAlpha μ L
  have hα : α ≠ 0 := aorhbAlpha_ne_zero hμ hL
  have h1α : 1 + α ≠ 0 := (one_add_aorhbAlpha_pos hμ hL).ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  refine ⟨by rw [aorhbCompanionY_def]; abel, ?_⟩
  rw [isAORHBThreeTermStep_def, Nat.add_sub_cancel] at hrec
  have hdiff : x (k + 2) - x (k + 1) - aorhbBeta μ L • (x (k + 1) - x k) =
      -(aorhbGamma μ L • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by rw [hrec]; abel
  let d := (1 + α) ^ 2 / α ^ 2
  have hdb : d * aorhbBeta μ L = α⁻¹ ^ 2 := by
    rw [← one_div_one_add_aorhbAlpha_sq hμ.le hL]
    change d * (1 / (1 + α) ^ 2) = α⁻¹ ^ 2; dsimp [d]; field_simp
  have hdg : d * aorhbGamma μ L = μ⁻¹ := by
    rw [← aorhbAlpha_sq_div_one_add_sq_mul hμ hL]
    change d * (α ^ 2 / ((1 + α) ^ 2 * μ)) = μ⁻¹; dsimp [d]; field_simp
  have hmul := congrArg (d • ·) hdiff
  rw [smul_sub, smul_neg, smul_smul, smul_smul, hdb, hdg, ← companionY_step_eq α hα x k] at hmul
  calc α⁻¹ • (aorhbCompanionY α x (k + 1) - aorhbCompanionY α x k)
      = (α⁻¹ • (aorhbCompanionY α x (k + 1) - aorhbCompanionY α x k) -
          (x (k + 1) - aorhbCompanionY α x (k + 1))) +
          (x (k + 1) - aorhbCompanionY α x (k + 1)) := by abel
    _ = x (k + 1) - aorhbCompanionY α x (k + 1) -
          μ⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by rw [hmul]; abel

/-- Bidirectional equivalence across all `k : ℕ` between two-variable and three-term `AOR-HB`.
-/
theorem isAORHBTwoVarStep_forall_iff_threeTerm {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (gradf : E → E) (x y : ℕ → E) :
    (∀ k : ℕ, IsAORHBTwoVarStep μ (aorhbAlpha μ L) gradf x y k) ↔
      (∀ k : ℕ, y k = aorhbCompanionY (aorhbAlpha μ L) x k) ∧
      (∀ k : ℕ, IsAORHBThreeTermStep μ L gradf x (k + 1)) := by
  refine ⟨fun h ↦ ⟨fun k ↦ by rw [aorhbCompanionY_def, (h k).1]; abel,
      fun k ↦ isAORHBTwoVarStep_implies_threeTerm hμ hL (h k) (h (k + 1)).1⟩,
    fun ⟨hy, hrec⟩ k ↦ ?_⟩
  rw [show y = aorhbCompanionY (aorhbAlpha μ L) x from funext hy]
  exact isAORHBThreeTermStep_implies_twoVar hμ hL (hrec k)

/-- Primal iterates of `aorhbTwoVarSeq` agree with `aorhbThreeTermSeq`. -/
theorem aorhbTwoVarSeq_fst_eq_threeTermSeq {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (gradf : E → E) (x₀ y₀ : E) (k : ℕ) :
    (aorhbTwoVarSeq μ (aorhbAlpha μ L) gradf x₀ y₀ k).1 =
      aorhbThreeTermSeq μ L gradf x₀
        ((1 + aorhbAlpha μ L)⁻¹ • (x₀ + aorhbAlpha μ L • y₀)) k := by
  have hα := aorhbAlpha_ne_zero hμ hL
  have h1α := (one_add_aorhbAlpha_pos hμ hL).ne'
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hrec := isAORHBTwoVarStep_implies_threeTerm hμ hL
        (aorhbTwoVarSeq_isAORHBTwoVarStep (μ := μ) hα h1α gradf x₀ y₀ m)
        (aorhbTwoVarSeq_isAORHBTwoVarStep (μ := μ) hα h1α gradf x₀ y₀ (m + 1)).1
      rw [isAORHBThreeTermStep_def, Nat.add_sub_cancel] at hrec
      rw [hrec, ih m (by omega), ih (m + 1) (by omega)]; rfl

/-- At `k = 0`, if `y 0 = x 0`, then `x 1 = x 0` and `aorhbCompanionY α x 0 = x 0`. -/
theorem isAORHBTwoVarStep_zero_of_eq {μ α : ℝ} (hα : α ≠ 0) (h1α : 1 + α ≠ 0)
    {gradf : E → E} {x y : ℕ → E} (h0 : IsAORHBTwoVarStep μ α gradf x y 0) (hxy0 : y 0 = x 0) :
    x 1 = x 0 ∧ aorhbCompanionY α x 0 = x 0 := by
  have hx1_eq : (1 + α) • (x 1 - x 0) = 0 := by
    have h := congrArg (α • ·) h0.1
    rw [hxy0, smul_smul, mul_inv_cancel₀ hα, one_smul] at h
    calc (1 + α) • (x 1 - x 0) = (x 1 - x 0) - α • (x 0 - x 1) := by module
      _ = 0 := by rw [← h]; abel
  have hx1 : x 1 = x 0 := sub_eq_zero.mp (by
    simpa [smul_smul, inv_mul_cancel₀ h1α] using congrArg ((1 + α)⁻¹ • ·) hx1_eq)
  exact ⟨hx1, by simp [aorhbCompanionY_def, hx1]⟩

end DiscreteSchemes

end Papers.arxiv_2406_09772
