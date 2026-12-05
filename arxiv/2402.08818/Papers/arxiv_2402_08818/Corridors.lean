module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Dherin, Mihaela Rosca, "Corridor
   Geometry in Gradient-Based Optimization", arXiv:2402.08818 (v1),
   https://arxiv.org/abs/2402.08818v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Corridor Geometry and Analytical Characterization

This module formalizes Section 2 of Benoit Dherin and Mihaela Rosca,
*"Corridor Geometry in Gradient-Based Optimization"* (`arXiv:2402.08818v1`), in Lean with standard
axioms.

Given a real Hilbert space `V` of parameters and a loss function `E : V → ℝ` with gradient
`g(θ) = ∇ E(θ)` (`lossGrad E θ`) and Hessian operator `H(θ) = D(∇ E)(θ)` (`lossHessian E θ`),
a region `U ⊆ V` is a *corridor* (`IsCorridor E U`) when the continuous-time gradient flow
trajectories `θ'(t) = -g(θ(t))` in `U` are precisely the constant-speed straight lines of steepest
descent `t ↦ θ₀ - t • g(θ₀)`.

## Main declarations

* `Papers.arxiv_2402_08818.lossGrad` and `Papers.arxiv_2402_08818.lossHessian`: the loss
  gradient `g(θ) = ∇ E(θ)` and Hessian operator `H(θ) = Dg(θ)`, together with Schwarz symmetry
  `isSymmetric_lossHessian`.
* `Papers.arxiv_2402_08818.IsGFSolutionOn`, `Papers.arxiv_2402_08818.IsConstantSpeedLineOn`,
  `Papers.arxiv_2402_08818.lineOfSteepestDescent`, `Papers.arxiv_2402_08818.lossSurface`,
  `Papers.arxiv_2402_08818.liftedLineOfSteepestDescent`, and
  `Papers.arxiv_2402_08818.IsCorridor`: core geometric notions of gradient flow trajectories,
  lines of steepest descent, loss surfaces, and corridors.
* `Papers.arxiv_2402_08818.hasDerivAt_lossGrad_comp_gf` and
  `Papers.arxiv_2402_08818.deriv_lossGrad_comp_gf`: rate of change of the loss gradient along
  the gradient flow, `(d/dt) g(θ(t)) = -H(θ(t)) g(θ(t))`.
* `Papers.arxiv_2402_08818.IsCorridor.eq_lineOfSteepestDescent` and
  `Papers.arxiv_2402_08818.IsCorridor.lossGrad_lineOfSteepestDescent`: constancy of the loss
  gradient along lines of steepest descent inside a corridor.
* `Papers.arxiv_2402_08818.IsCorridor.apply_lineOfSteepestDescent` and
  `Papers.arxiv_2402_08818.IsCorridor.liftedLineOfSteepestDescent_mem_lossSurface`: linear
  decrease `E(θ - t g(θ)) = E(θ) - t ‖g(θ)‖²` of the loss along lines of steepest descent and
  their lift to lines on the loss surface.
* `Papers.arxiv_2402_08818.isCorridor_iff_lossHessian_apply_lossGrad_eq_zero` and
  `Papers.arxiv_2402_08818.isCorridor_iff_of_contDiffOn`: the analytical characterization of
  corridors by the vanishing of `H(θ) g(θ) = 0` for all `θ ∈ U`.
* `Papers.arxiv_2402_08818.affineLoss1D`,
  `Papers.arxiv_2402_08818.lossGrad_const_of_oneDim_corridor`, and
  `Papers.arxiv_2402_08818.exists_affine_of_oneDim_corridor`: one-dimensional corridors are
  precisely affine pieces.
* `Papers.arxiv_2402_08818.convexConeLoss`, `Papers.arxiv_2402_08818.concaveConeLoss`,
  `Papers.arxiv_2402_08818.isCorridor_convexConeLoss_compl_zero`, and
  `Papers.arxiv_2402_08818.isCorridor_concaveConeLoss_compl_zero`: convex and concave Euclidean
  cone corridors `E(θ) = α ‖θ‖` and `E(θ) = β - α ‖θ‖` on `{0}ᶜ`.
* `Papers.arxiv_2402_08818.IsRuledLossSurface`,
  `Papers.arxiv_2402_08818.IsCorridor.isRuledLossSurface`, and
  `Papers.arxiv_2402_08818.hyperbolicParaboloidLoss`: every corridor with nonvanishing gradient
  defines a ruled loss surface, whereas the hyperbolic paraboloid `E(θ₁, θ₂) = θ₁ θ₂` is a ruled
  loss surface that is not a corridor.
* `Papers.arxiv_2402_08818.isCorridor_iUnion`: arbitrary unions of open corridors are corridors.

## Source correspondence

* Section 2, Definition 2.1 → `IsCorridor`, `lineOfSteepestDescent`
* Section 2.1, Example 2.2 → `isCorridor_affineLoss1D`, `lossGrad_const_of_oneDim_corridor`,
  `exists_affine_of_oneDim_corridor`
* Section 2.1, Example 2.3 → `convexConeLoss`, `lossGrad_convexConeLoss_of_ne_zero`,
  `lossHessian_convexConeLoss_apply`, `isCorridor_convexConeLoss_compl_zero`
* Section 2.1, Example 2.4 → `concaveConeLoss`,
  `lossGrad_concaveConeLoss_of_ne_zero`, `lossHessian_concaveConeLoss_apply`,
  `isCorridor_concaveConeLoss_compl_zero`
* Section 2.1, Example 2.5 → `IsRuledLossSurface`, `IsCorridor.isRuledLossSurface`,
  `isRuledLossSurface_hyperbolicParaboloidLoss_compl_zero`,
  `not_isCorridor_hyperbolicParaboloidLoss_compl_zero`
* Section 2.1, Example 2.6 → `isCorridor_iUnion`
* Section 2.2, Lemma 2.8 → `hasDerivAt_lossGrad_comp_gf`,
  `deriv_lossGrad_comp_gf`
* Section 2.2, Lemma 2.9 →
  `eq_lineOfSteepestDescent_of_isConstantSpeedLineOn`, `IsCorridor.eq_lineOfSteepestDescent`,
  `IsCorridor.lossGrad_lineOfSteepestDescent`
* Section 2.2, Proposition 2.10 →
  `IsCorridor.hasDerivAt_loss_comp_lineOfSteepestDescent`,
  `IsCorridor.apply_lineOfSteepestDescent`,
  `IsCorridor.liftedLineOfSteepestDescent_mem_lossSurface`
* Section 2.2, Theorem 2.11 →
  `IsCorridor.lossHessian_apply_lossGrad_eq_zero`,
  `isCorridor_of_lossHessian_apply_lossGrad_eq_zero`,
  `isCorridor_iff_lossHessian_apply_lossGrad_eq_zero`, `isCorridor_iff_of_contDiffOn`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08818

open Filter InnerProductSpace Set
open scoped Gradient RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Core Gradient Flow and Corridor Definitions -/

/-- The loss gradient `g(θ) = ∇ E(θ)` of a real-valued loss function `E : V → ℝ` on a real
Hilbert space `V`. -/
def lossGrad (E : V → ℝ) (θ : V) : V :=
  gradient E θ

theorem lossGrad_def (E : V → ℝ) (θ : V) : lossGrad E θ = gradient E θ :=
  rfl

theorem lossGrad_eq_gradient (E : V → ℝ) : lossGrad E = gradient E :=
  rfl

@[simp]
theorem inner_lossGrad_left (E : V → ℝ) (θ v : V) :
    ⟪lossGrad E θ, v⟫_ℝ = fderiv ℝ E θ v :=
  inner_gradient_left

@[simp]
theorem inner_lossGrad_right (E : V → ℝ) (v θ : V) :
    ⟪v, lossGrad E θ⟫_ℝ = fderiv ℝ E θ v := by
  rw [real_inner_comm, inner_lossGrad_left]

/-- If `E` has gradient `g` at `θ`, then `lossGrad E θ = g`. -/
theorem HasGradientAt.lossGrad {E : V → ℝ} {g θ : V} (h : HasGradientAt E g θ) :
    lossGrad E θ = g :=
  h.gradient

/-- The loss Hessian operator `H(θ) = D(∇ E)(θ) : V →L[ℝ] V`, defined as the Fréchet derivative of
the loss gradient `lossGrad E` at `θ`. -/
def lossHessian (E : V → ℝ) (θ : V) : V →L[ℝ] V :=
  fderiv ℝ (lossGrad E) θ

theorem lossHessian_def (E : V → ℝ) (θ : V) :
    lossHessian E θ = fderiv ℝ (lossGrad E) θ :=
  rfl

/-- If `lossGrad E` has Fréchet derivative `H` at `θ`, then `lossHessian E θ = H`. -/
theorem HasFDerivAt.lossHessian {E : V → ℝ} {H : V →L[ℝ] V} {θ : V}
    (h : HasFDerivAt (lossGrad E) H θ) : lossHessian E θ = H :=
  h.fderiv

/-- The loss Hessian `lossHessian E θ` is a symmetric linear operator whenever `E` is
differentiable in a neighborhood of `θ` and `lossGrad E` is differentiable at `θ`. -/
theorem isSymmetric_lossHessian {E : V → ℝ} {θ : V}
    (hE : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ E y)
    (hg : DifferentiableAt ℝ (lossGrad E) θ) :
    (lossHessian E θ : V →ₗ[ℝ] V).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient hE hg.hasFDerivAt

/-- A curve `θ : ℝ → V` is a solution of the gradient flow equation `θ'(t) = -g(θ(t))` on a time
domain `I ⊆ ℝ`. -/
def IsGFSolutionOn (E : V → ℝ) (θ : ℝ → V) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt θ (-lossGrad E (θ t)) t

theorem isGFSolutionOn_def (E : V → ℝ) (θ : ℝ → V) (I : Set ℝ) :
    IsGFSolutionOn E θ I ↔ ∀ t ∈ I, HasDerivAt θ (-lossGrad E (θ t)) t :=
  Iff.rfl

theorem IsGFSolutionOn.mono {E : V → ℝ} {θ : ℝ → V} {I₁ I₂ : Set ℝ}
    (h : IsGFSolutionOn E θ I₂) (hI : I₁ ⊆ I₂) : IsGFSolutionOn E θ I₁ :=
  fun t ht ↦ h t (hI ht)

/-- A curve `θ : ℝ → V` is a straight line traveled at constant speed on `I ⊆ ℝ` if there exists a
velocity vector `v : V` such that `θ(t) = θ(0) + t • v` for all `t ∈ I`. -/
def IsConstantSpeedLineOn (θ : ℝ → V) (I : Set ℝ) : Prop :=
  ∃ v : V, ∀ t ∈ I, θ t = θ 0 + t • v

omit [CompleteSpace V] in
theorem isConstantSpeedLineOn_def (θ : ℝ → V) (I : Set ℝ) :
    IsConstantSpeedLineOn θ I ↔ ∃ v : V, ∀ t ∈ I, θ t = θ 0 + t • v :=
  Iff.rfl

omit [CompleteSpace V] in
theorem IsConstantSpeedLineOn.mono {θ : ℝ → V} {I₁ I₂ : Set ℝ}
    (h : IsConstantSpeedLineOn θ I₂) (hI : I₁ ⊆ I₂) : IsConstantSpeedLineOn θ I₁ := by
  rcases h with ⟨v, hv⟩
  exact ⟨v, fun t ht ↦ hv t (hI ht)⟩

/-- The line of steepest descent `t ↦ θ₀ - t • g(θ₀)` passing through `θ₀` at `t = 0`. -/
def lineOfSteepestDescent (E : V → ℝ) (θ₀ : V) (t : ℝ) : V :=
  θ₀ - t • lossGrad E θ₀

theorem lineOfSteepestDescent_def (E : V → ℝ) (θ₀ : V) (t : ℝ) :
    lineOfSteepestDescent E θ₀ t = θ₀ - t • lossGrad E θ₀ :=
  rfl

@[simp]
theorem lineOfSteepestDescent_zero (E : V → ℝ) (θ₀ : V) :
    lineOfSteepestDescent E θ₀ 0 = θ₀ := by
  simp [lineOfSteepestDescent]

theorem hasDerivAt_lineOfSteepestDescent (E : V → ℝ) (θ₀ : V) (t : ℝ) :
    HasDerivAt (lineOfSteepestDescent E θ₀) (-lossGrad E θ₀) t := by
  unfold lineOfSteepestDescent
  simpa using ((hasDerivAt_id t).smul_const (lossGrad E θ₀)).const_sub θ₀

@[fun_prop]
theorem continuous_lineOfSteepestDescent (E : V → ℝ) (θ₀ : V) :
    Continuous (lineOfSteepestDescent E θ₀) := by
  unfold lineOfSteepestDescent
  fun_prop

theorem isConstantSpeedLineOn_lineOfSteepestDescent (E : V → ℝ) (θ₀ : V) (I : Set ℝ) :
    IsConstantSpeedLineOn (lineOfSteepestDescent E θ₀) I :=
  ⟨-lossGrad E θ₀, fun t _ ↦ by simp [lineOfSteepestDescent, sub_eq_add_neg]⟩

/-- The line of steepest descent `t ↦ θ₀ - t • g(θ₀)` solves the gradient flow equation on `I`
if and only if the loss gradient `g` is constant along it on `I`. -/
theorem isGFSolutionOn_lineOfSteepestDescent_iff {E : V → ℝ} {θ₀ : V} {I : Set ℝ} :
    IsGFSolutionOn E (lineOfSteepestDescent E θ₀) I ↔
      ∀ t ∈ I, lossGrad E (lineOfSteepestDescent E θ₀ t) = lossGrad E θ₀ := by
  constructor
  · intro h t ht
    have h₁ := h t ht
    have h₂ := hasDerivAt_lineOfSteepestDescent E θ₀ t
    exact neg_inj.mp (h₁.unique h₂)
  · intro h t ht
    rw [h t ht]
    exact hasDerivAt_lineOfSteepestDescent E θ₀ t

/-- The loss surface `{(θ, E(θ)) : θ ∈ U} ⊆ V × ℝ` over a parameter domain `U ⊆ V`. -/
def lossSurface (E : V → ℝ) (U : Set V) : Set (V × ℝ) :=
  {p | p.1 ∈ U ∧ p.2 = E p.1}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem lossSurface_def (E : V → ℝ) (U : Set V) :
    lossSurface E U = {p | p.1 ∈ U ∧ p.2 = E p.1} :=
  rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
@[simp]
theorem mem_lossSurface_iff {E : V → ℝ} {U : Set V} {p : V × ℝ} :
    p ∈ lossSurface E U ↔ p.1 ∈ U ∧ p.2 = E p.1 :=
  Iff.rfl

/-- The lift `t ↦ (θ₀ - t • g(θ₀), E(θ₀) - t ‖g(θ₀)‖²)` of the line of steepest descent through
`θ₀` to `V × ℝ`. -/
def liftedLineOfSteepestDescent (E : V → ℝ) (θ₀ : V) (t : ℝ) : V × ℝ :=
  (lineOfSteepestDescent E θ₀ t, E θ₀ - t * ‖lossGrad E θ₀‖ ^ 2)

theorem liftedLineOfSteepestDescent_def (E : V → ℝ) (θ₀ : V) (t : ℝ) :
    liftedLineOfSteepestDescent E θ₀ t =
      (lineOfSteepestDescent E θ₀ t, E θ₀ - t * ‖lossGrad E θ₀‖ ^ 2) :=
  rfl

@[simp]
theorem liftedLineOfSteepestDescent_fst (E : V → ℝ) (θ₀ : V) (t : ℝ) :
    (liftedLineOfSteepestDescent E θ₀ t).1 = lineOfSteepestDescent E θ₀ t :=
  rfl

@[simp]
theorem liftedLineOfSteepestDescent_snd (E : V → ℝ) (θ₀ : V) (t : ℝ) :
    (liftedLineOfSteepestDescent E θ₀ t).2 = E θ₀ - t * ‖lossGrad E θ₀‖ ^ 2 :=
  rfl

@[simp]
theorem liftedLineOfSteepestDescent_zero (E : V → ℝ) (θ₀ : V) :
    liftedLineOfSteepestDescent E θ₀ 0 = (θ₀, E θ₀) := by
  ext <;> simp

/-- A subset `U ⊆ V` is a *corridor* for the loss `E : V → ℝ` if the solutions of the gradient flow
in `U` on convex time intervals containing `0` are precisely the constant-speed straight lines of
steepest descent in `U`: every gradient flow solution remaining in `U` is a constant-speed straight
line, and every line of steepest descent starting at `θ₀ ∈ U` and remaining in `U` is a gradient
flow solution. -/
def IsCorridor (E : V → ℝ) (U : Set V) : Prop :=
  (∀ (θ : ℝ → V) (I : Set ℝ), Convex ℝ I → (0 : ℝ) ∈ I → (∀ t ∈ I, θ t ∈ U) →
    IsGFSolutionOn E θ I → IsConstantSpeedLineOn θ I) ∧
  (∀ θ₀ ∈ U, ∀ I : Set ℝ, Convex ℝ I → (0 : ℝ) ∈ I →
    (∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) →
    IsGFSolutionOn E (lineOfSteepestDescent E θ₀) I)

theorem isCorridor_def (E : V → ℝ) (U : Set V) :
    IsCorridor E U ↔
      (∀ (θ : ℝ → V) (I : Set ℝ), Convex ℝ I → (0 : ℝ) ∈ I → (∀ t ∈ I, θ t ∈ U) →
        IsGFSolutionOn E θ I → IsConstantSpeedLineOn θ I) ∧
      (∀ θ₀ ∈ U, ∀ I : Set ℝ, Convex ℝ I → (0 : ℝ) ∈ I →
        (∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) →
        IsGFSolutionOn E (lineOfSteepestDescent E θ₀) I) :=
  Iff.rfl

/-- Any subset of a corridor is a corridor. -/
theorem IsCorridor.mono {E : V → ℝ} {U₁ U₂ : Set V} (h : IsCorridor E U₂) (hU : U₁ ⊆ U₂) :
    IsCorridor E U₁ :=
  ⟨fun θ I hI h0 hθ hGF ↦ h.1 θ I hI h0 (fun t ht ↦ hU (hθ t ht)) hGF,
   fun θ₀ hθ₀ I hI h0 hline ↦ h.2 θ₀ (hU hθ₀) I hI h0 (fun t ht ↦ hU (hline t ht))⟩

/-! ### Analytical Characterization of Corridors -/

/-- If `θ` solves the gradient flow equation `θ'(t) = -g(θ(t))` at time `t` and `g = lossGrad E` is
differentiable at `θ(t)`, then `(d/dt) g(θ(t)) = -H(θ(t)) g(θ(t))`. -/
theorem hasDerivAt_lossGrad_comp_gf {E : V → ℝ} {θ : ℝ → V} {t : ℝ}
    (hθ : HasDerivAt θ (-lossGrad E (θ t)) t)
    (hg : DifferentiableAt ℝ (lossGrad E) (θ t)) :
    HasDerivAt (fun s ↦ lossGrad E (θ s)) (-lossHessian E (θ t) (lossGrad E (θ t))) t := by
  have hcomp : HasDerivAt ((lossGrad E) ∘ θ) (lossHessian E (θ t) (-lossGrad E (θ t))) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hθ
  simpa [Function.comp_def, map_neg] using hcomp

/-- Under the gradient flow `θ'(t) = -g(θ(t))`, the time derivative of the loss gradient is
`deriv (g ∘ θ) t = -H(θ(t)) g(θ(t))`. -/
theorem deriv_lossGrad_comp_gf {E : V → ℝ} {θ : ℝ → V} {t : ℝ}
    (hθ : HasDerivAt θ (-lossGrad E (θ t)) t)
    (hg : DifferentiableAt ℝ (lossGrad E) (θ t)) :
    deriv (fun s ↦ lossGrad E (θ s)) t = -lossHessian E (θ t) (lossGrad E (θ t)) :=
  (hasDerivAt_lossGrad_comp_gf hθ hg).deriv

/-- If a gradient flow solution `θ` on a convex time domain `I` containing `0` is a constant-speed
straight line, then `θ(t) = θ(0) - t • g(θ(0))` is the line of steepest descent through `θ(0)` and
the loss gradient is constant along it on `I`. -/
theorem eq_lineOfSteepestDescent_of_isConstantSpeedLineOn {E : V → ℝ} {θ : ℝ → V} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hGF : IsGFSolutionOn E θ I)
    (hLine : IsConstantSpeedLineOn θ I) :
    (∀ t ∈ I, θ t = lineOfSteepestDescent E (θ 0) t) ∧
      (∀ t ∈ I, lossGrad E (lineOfSteepestDescent E (θ 0) t) = lossGrad E (θ 0)) := by
  rcases hLine with ⟨v, hv⟩
  have h_eq : ∀ t ∈ I, t ≠ 0 → v = -lossGrad E (θ 0) ∧ v = -lossGrad E (θ t) := by
    intro t ht ht0
    have hsub : uIcc 0 t ⊆ I := hI.ordConnected.uIcc_subset h0 ht
    have hUD : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc ht0.symm
    have h_on : ∀ s ∈ uIcc 0 t, v = -lossGrad E (θ s) := by
      intro s hs
      have h1 : HasDerivWithinAt (fun r : ℝ ↦ θ 0 + r • v) v (uIcc 0 t) s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add (θ 0) |>.hasDerivWithinAt
      have h1' : HasDerivWithinAt θ v (uIcc 0 t) s :=
        h1.congr (fun r hr ↦ hv r (hsub hr)) (hv s (hsub hs))
      have h2 : HasDerivWithinAt θ (-lossGrad E (θ s)) (uIcc 0 t) s :=
        (hGF s (hsub hs)).hasDerivWithinAt
      exact (hUD s hs).eq_deriv (uIcc 0 t) h1' h2
    exact ⟨h_on 0 left_mem_uIcc, h_on t right_mem_uIcc⟩
  have hθ : ∀ t ∈ I, θ t = lineOfSteepestDescent E (θ 0) t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rw [hv t ht, (h_eq t ht ht0).1, lineOfSteepestDescent, smul_neg, sub_eq_add_neg]
  refine ⟨hθ, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have ⟨hv0, hvt⟩ := h_eq t ht ht0
    rw [← hθ t ht]
    exact neg_inj.mp (hvt.symm.trans hv0)

/-- Inside a corridor `U`, any gradient flow solution on a convex time interval `I` containing `0`
coincides with the line of steepest descent `t ↦ θ(0) - t • g(θ(0))`. -/
theorem IsCorridor.eq_lineOfSteepestDescent {E : V → ℝ} {U : Set V} (hC : IsCorridor E U)
    {θ : ℝ → V} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hU : ∀ t ∈ I, θ t ∈ U)
    (hGF : IsGFSolutionOn E θ I) {t : ℝ} (ht : t ∈ I) :
    θ t = lineOfSteepestDescent E (θ 0) t :=
  (eq_lineOfSteepestDescent_of_isConstantSpeedLineOn hI h0 hGF (hC.1 θ I hI h0 hU hGF)).1 t ht

/-- Inside a corridor `U`, the loss gradient is constant along any line of steepest descent on a
convex time domain `I` containing `0`: `g(θ₀ - t • g(θ₀)) = g(θ₀)`. -/
theorem IsCorridor.lossGrad_lineOfSteepestDescent {E : V → ℝ} {U : Set V} (hC : IsCorridor E U)
    {θ₀ : V} (hθ₀ : θ₀ ∈ U) {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) {t : ℝ} (ht : t ∈ I) :
    lossGrad E (lineOfSteepestDescent E θ₀ t) = lossGrad E θ₀ :=
  isGFSolutionOn_lineOfSteepestDescent_iff.mp (hC.2 θ₀ hθ₀ I hI h0 hU) t ht

/-- Inside a corridor `U`, if the segment of the line of steepest descent from `0` to `t` lies in
`U`, then `g(θ₀ - t • g(θ₀)) = g(θ₀)`. -/
theorem IsCorridor.lossGrad_lineOfSteepestDescent_of_segment {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) {t : ℝ}
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) t, lineOfSteepestDescent E θ₀ s ∈ U) :
    lossGrad E (lineOfSteepestDescent E θ₀ t) = lossGrad E θ₀ :=
  hC.lossGrad_lineOfSteepestDescent hθ₀ (convex_segment 0 t) (left_mem_segment ℝ 0 t) hU
    (right_mem_segment ℝ 0 t)

private theorem eq_of_hasDerivAt_zero_on_convex {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → W} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  have h1 : ∀ r ∈ I, HasFDerivWithinAt f (0 : ℝ →L[ℝ] W) I r := fun r hr ↦ by
    simpa using (hf r hr).hasFDerivAt.hasFDerivWithinAt
  have h2 := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le h1 (C := 0)
    (fun _ _ ↦ by simp) hs ht
  simpa [sub_eq_zero] using h2

/-- Inside a corridor `U`, the loss along a line of steepest descent through `θ₀ ∈ U` has constant
time derivative `-‖g(θ₀)‖²`. -/
theorem IsCorridor.hasDerivAt_loss_comp_lineOfSteepestDescent {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) {θ₀ : V} (hθ₀ : θ₀ ∈ U)
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ E (lineOfSteepestDescent E θ₀ s)) (-‖lossGrad E θ₀‖ ^ 2) t := by
  let γ := lineOfSteepestDescent E θ₀
  have hEγ : HasFDerivAt E (fderiv ℝ E (γ t)) (γ t) := (hE (γ t) (hU t ht)).hasFDerivAt
  have hcomp : HasDerivAt (E ∘ γ) (fderiv ℝ E (γ t) (-lossGrad E θ₀)) t :=
    hEγ.comp_hasDerivAt t (hasDerivAt_lineOfSteepestDescent E θ₀ t)
  have hval : fderiv ℝ E (γ t) (-lossGrad E θ₀) = -‖lossGrad E θ₀‖ ^ 2 := by
    rw [← inner_lossGrad_left, hC.lossGrad_lineOfSteepestDescent hθ₀ hI h0 hU ht,
      inner_neg_right, real_inner_self_eq_norm_sq]
  simpa [Function.comp_def, γ, hval] using hcomp

/-- Inside a corridor `U`, the loss decreases linearly along the line of steepest descent through
`θ₀ ∈ U`: `E(θ₀ - t • g(θ₀)) = E(θ₀) - t ‖g(θ₀)‖²`. -/
theorem IsCorridor.apply_lineOfSteepestDescent {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) {θ₀ : V} (hθ₀ : θ₀ ∈ U)
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) {t : ℝ} (ht : t ∈ I) :
    E (lineOfSteepestDescent E θ₀ t) = E θ₀ - t * ‖lossGrad E θ₀‖ ^ 2 := by
  have hφ' : ∀ s ∈ I, HasDerivAt
      (fun r ↦ E (lineOfSteepestDescent E θ₀ r) - (E θ₀ - r * ‖lossGrad E θ₀‖ ^ 2)) 0 s := by
    intro s hs
    have h1 := hC.hasDerivAt_loss_comp_lineOfSteepestDescent hE hθ₀ hI h0 hU hs
    have h2 : HasDerivAt (fun r : ℝ ↦ E θ₀ - r * ‖lossGrad E θ₀‖ ^ 2)
        (-‖lossGrad E θ₀‖ ^ 2) s := by
      simpa using ((hasDerivAt_id s).mul_const (‖lossGrad E θ₀‖ ^ 2)).const_sub (E θ₀)
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  have hφ0 := eq_of_hasDerivAt_zero_on_convex hI hφ' h0 ht
  linarith [lineOfSteepestDescent_zero E θ₀ ▸ hφ0]

/-- Inside a corridor `U`, if the segment of the line of steepest descent from `0` to `t` lies in
`U`, then `E(θ₀ - t • g(θ₀)) = E(θ₀) - t ‖g(θ₀)‖²`. -/
theorem IsCorridor.apply_lineOfSteepestDescent_of_segment {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) {θ₀ : V} (hθ₀ : θ₀ ∈ U)
    {t : ℝ} (hU : ∀ s ∈ segment ℝ (0 : ℝ) t, lineOfSteepestDescent E θ₀ s ∈ U) :
    E (lineOfSteepestDescent E θ₀ t) = E θ₀ - t * ‖lossGrad E θ₀‖ ^ 2 :=
  hC.apply_lineOfSteepestDescent hE hθ₀ (convex_segment 0 t) (left_mem_segment ℝ 0 t) hU
    (right_mem_segment ℝ 0 t)

/-- Inside a corridor `U`, the line of steepest descent through `θ₀ ∈ U` lifts to a straight line
`t ↦ (θ₀ - t • g(θ₀), E(θ₀) - t ‖g(θ₀)‖²)` lying on the loss surface over `U`. -/
theorem IsCorridor.liftedLineOfSteepestDescent_mem_lossSurface {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) {θ₀ : V} (hθ₀ : θ₀ ∈ U)
    {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) {t : ℝ} (ht : t ∈ I) :
    liftedLineOfSteepestDescent E θ₀ t ∈ lossSurface E U :=
  ⟨hU t ht, (hC.apply_lineOfSteepestDescent hE hθ₀ hI h0 hU ht).symm⟩

/-- Necessary condition for an open set `U` to be a corridor: `H(θ) g(θ) = 0` for all `θ ∈ U`. -/
theorem IsCorridor.lossHessian_apply_lossGrad_eq_zero {E : V → ℝ} {U : Set V}
    (hOpen : IsOpen U) (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hC : IsCorridor E U) :
    ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0 := by
  intro θ hθ
  let γ := lineOfSteepestDescent E θ
  have hnhds : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (continuous_lineOfSteepestDescent E θ).continuousAt.preimage_mem_nhds
      (by simpa [γ] using hOpen.mem_nhds hθ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hconst : ∀ t ∈ Metric.ball (0 : ℝ) ε, lossGrad E (γ t) = lossGrad E θ :=
    fun t ht ↦ hC.lossGrad_lineOfSteepestDescent hθ (convex_ball 0 ε)
      (Metric.mem_ball_self hε) (fun s hs ↦ hball hs) ht
  have hev : (fun t ↦ lossGrad E (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ lossGrad E θ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) hconst
  have hd0 : HasDerivAt (fun t ↦ lossGrad E (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (lossGrad E θ)).congr_of_eventuallyEq hev
  have hγ0 : HasDerivAt γ (-lossGrad E (γ 0)) 0 := by
    simpa [γ] using hasDerivAt_lineOfSteepestDescent E θ 0
  have hd1 : HasDerivAt (fun t ↦ lossGrad E (γ t))
      (-lossHessian E (γ 0) (lossGrad E (γ 0))) 0 :=
    hasDerivAt_lossGrad_comp_gf hγ0 (by simpa [γ] using hDiff θ hθ)
  have heq : -lossHessian E θ (lossGrad E θ) = 0 := by
    simpa [γ] using hd1.unique hd0
  exact neg_eq_zero.mp heq

/-- If `H(θ) g(θ) = 0` for all `θ ∈ U`, then every gradient flow solution on a convex time domain
`I` containing `0` that remains in `U` coincides with the line of steepest descent through
`θ(0)`. -/
theorem eq_lineOfSteepestDescent_of_lossHessian_apply_lossGrad_eq_zero {E : V → ℝ} {U : Set V}
    (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hH : ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0) {θ : ℝ → V} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hU : ∀ t ∈ I, θ t ∈ U)
    (hGF : IsGFSolutionOn E θ I) :
    ∀ t ∈ I, θ t = lineOfSteepestDescent E (θ 0) t := by
  have hg_deriv : ∀ t ∈ I, HasDerivAt (fun s ↦ lossGrad E (θ s)) 0 t := by
    intro t ht
    have hd := hasDerivAt_lossGrad_comp_gf (hGF t ht) (hDiff (θ t) (hU t ht))
    simpa [hH (θ t) (hU t ht)] using hd
  have hg_const : ∀ t ∈ I, lossGrad E (θ t) = lossGrad E (θ 0) :=
    fun t ht ↦ eq_of_hasDerivAt_zero_on_convex hI hg_deriv h0 ht
  have hdiff_deriv : ∀ t ∈ I, HasDerivAt (fun s ↦ θ s - lineOfSteepestDescent E (θ 0) s) 0 t := by
    intro t ht
    have h1 : HasDerivAt θ (-lossGrad E (θ 0)) t := by
      rw [← hg_const t ht]
      exact hGF t ht
    have h2 := hasDerivAt_lineOfSteepestDescent E (θ 0) t
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  intro t ht
  have hsub := eq_of_hasDerivAt_zero_on_convex hI hdiff_deriv h0 ht
  simpa [sub_eq_zero] using hsub

private theorem eq_zero_of_hasDerivAt_norm_le_on_Icc {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f f' : ℝ → W} {k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk : ContinuousOn k (Icc 0 T)) (hf : ∀ s ∈ Icc 0 T, HasDerivAt f (f' s) s)
    (hf0 : f 0 = 0) (hbound : ∀ s ∈ Icc 0 T, ‖f' s‖ ≤ k s * ‖f s‖) :
    f T = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hf_right : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s :=
    fun s hs ↦ (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hK_bound : ∀ s ∈ Ico 0 T, ‖f' s‖ ≤ K * ‖f s‖ := by
    intro s hs
    have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    calc ‖f' s‖ ≤ k s * ‖f s‖ := hbound s hs'
      _ ≤ ‖k s‖ * ‖f s‖ := by gcongr; exact le_abs_self (k s)
      _ ≤ K * ‖f s‖ := by gcongr; exact hK s hs'
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_right hf0 hK_bound T
    ⟨hT, le_rfl⟩

/-- Sufficient condition for `U` to be a corridor: if `lossGrad E` is differentiable on `U` with
continuous Hessian `lossHessian E` on `U` and `H(θ) g(θ) = 0` for all `θ ∈ U`, then `U` is a
corridor for `E`. -/
theorem isCorridor_of_lossHessian_apply_lossGrad_eq_zero {E : V → ℝ} {U : Set V}
    (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hCont : ContinuousOn (lossHessian E) U)
    (hH : ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0) :
    IsCorridor E U := by
  refine ⟨fun θ I hI h0 hU hGF ↦ ?_, fun θ₀ hθ₀ I hI h0 hU ↦ ?_⟩
  · refine ⟨-lossGrad E (θ 0), fun t ht ↦ ?_⟩
    rw [eq_lineOfSteepestDescent_of_lossHessian_apply_lossGrad_eq_zero hDiff hH hI h0 hU hGF t ht,
      lineOfSteepestDescent, smul_neg, sub_eq_add_neg]
  · rw [isGFSolutionOn_lineOfSteepestDescent_iff]
    let γ := lineOfSteepestDescent E θ₀
    let f : ℝ → V := fun s ↦ lossGrad E (γ s) - lossGrad E θ₀
    have hf0 : f 0 = 0 := by simp [f, γ]
    have hf_deriv : ∀ s ∈ I, HasDerivAt f (lossHessian E (γ s) (f s)) s := by
      intro s hs
      have hγ : HasDerivAt γ (-lossGrad E θ₀) s := hasDerivAt_lineOfSteepestDescent E θ₀ s
      have hg : HasFDerivAt (lossGrad E) (lossHessian E (γ s)) (γ s) :=
        (hDiff (γ s) (hU s hs)).hasFDerivAt
      have hcomp : HasDerivAt (fun r ↦ lossGrad E (γ r))
          (lossHessian E (γ s) (-lossGrad E θ₀)) s :=
        hg.comp_hasDerivAt s hγ
      have hlin : lossHessian E (γ s) (-lossGrad E θ₀) = lossHessian E (γ s) (f s) := by
        simp [f, map_sub, hH (γ s) (hU s hs)]
      have hsub := hcomp.sub_const (lossGrad E θ₀)
      rwa [hlin] at hsub
    have hk_cont : ContinuousOn (fun s ↦ ‖lossHessian E (γ s)‖) I :=
      continuous_norm.comp_continuousOn
        (hCont.comp (continuous_lineOfSteepestDescent E θ₀).continuousOn hU)
    have hbound : ∀ s ∈ I, ‖lossHessian E (γ s) (f s)‖ ≤ ‖lossHessian E (γ s)‖ * ‖f s‖ :=
      fun s _ ↦ (lossHessian E (γ s)).le_opNorm (f s)
    intro t ht
    suffices hft : f t = 0 from sub_eq_zero.mp hft
    rcases le_total 0 t with h0t | ht0
    · have hsub : Icc 0 t ⊆ I := hI.ordConnected.out h0 ht
      exact eq_zero_of_hasDerivAt_norm_le_on_Icc h0t (hk_cont.mono hsub)
        (fun s hs ↦ hf_deriv s (hsub hs)) hf0 (fun s hs ↦ hbound s (hsub hs))
    · have h0_neg : 0 ≤ -t := neg_nonneg.mpr ht0
      have hsub : ∀ s ∈ Icc 0 (-t), -s ∈ I := by
        intro s hs
        have hmem : -s ∈ Icc t 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        exact hI.ordConnected.out ht h0 hmem
      have hf_neg_deriv : ∀ s ∈ Icc 0 (-t),
          HasDerivAt (fun r ↦ f (-r)) (-lossHessian E (γ (-s)) (f (-s))) s := by
        intro s hs
        have hcomp := (hf_deriv (-s) (hsub s hs)).scomp s (hasDerivAt_id s).neg
        simpa [Function.comp_def] using hcomp
      have hk_neg_cont : ContinuousOn (fun s ↦ ‖lossHessian E (γ (-s))‖) (Icc 0 (-t)) :=
        hk_cont.comp continuous_neg.continuousOn hsub
      have hbound_neg : ∀ s ∈ Icc 0 (-t),
          ‖-lossHessian E (γ (-s)) (f (-s))‖ ≤ ‖lossHessian E (γ (-s))‖ * ‖f (-s)‖ := by
        intro s _
        rw [norm_neg]
        exact (lossHessian E (γ (-s))).le_opNorm (f (-s))
      have hres := eq_zero_of_hasDerivAt_norm_le_on_Icc h0_neg hk_neg_cont hf_neg_deriv
        (by simpa using hf0) hbound_neg
      simpa using hres

/-- Analytical characterization of corridors: an open parameter domain `U ⊆ V` on which `lossGrad E`
is differentiable with continuous Hessian `lossHessian E` is a corridor if and only if
`H(θ) g(θ) = 0` for all `θ ∈ U`. -/
theorem isCorridor_iff_lossHessian_apply_lossGrad_eq_zero {E : V → ℝ} {U : Set V}
    (hOpen : IsOpen U) (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hCont : ContinuousOn (lossHessian E) U) :
    IsCorridor E U ↔ ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0 :=
  ⟨IsCorridor.lossHessian_apply_lossGrad_eq_zero hOpen hDiff,
   isCorridor_of_lossHessian_apply_lossGrad_eq_zero hDiff hCont⟩

/-- Analytical characterization of corridors for `C²` losses: an open set `U ⊆ V` on which `E` is
`C²` is a corridor if and only if `H(θ) g(θ) = 0` for all `θ ∈ U`. -/
theorem isCorridor_iff_of_contDiffOn {E : V → ℝ} {U : Set V}
    (hOpen : IsOpen U) (hC2 : ∀ θ ∈ U, ContDiffAt ℝ 2 E θ) :
    IsCorridor E U ↔ ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0 := by
  have hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ :=
    fun θ hθ ↦ ((hC2 θ hθ).eventually_differentiableAt_gradient le_rfl).self_of_nhds
  have hCont : ContinuousOn (lossHessian E) U :=
    fun θ hθ ↦ ((hC2 θ hθ).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
  exact isCorridor_iff_lossHessian_apply_lossGrad_eq_zero hOpen hDiff hCont

/-! ### Examples of Corridors -/

/-! #### Linear Pieces in Dimension One -/

/-- One-dimensional affine loss function `E(θ) = a θ + b`. -/
def affineLoss1D (a b : ℝ) (θ : ℝ) : ℝ :=
  a * θ + b

theorem affineLoss1D_def (a b θ : ℝ) : affineLoss1D a b θ = a * θ + b :=
  rfl

theorem hasGradientAt_affineLoss1D (a b θ : ℝ) :
    HasGradientAt (affineLoss1D a b) a θ := by
  apply HasDerivAt.hasGradientAt'
  unfold affineLoss1D
  have h := ((hasDerivAt_id θ).const_mul a).add_const b
  rwa [mul_one] at h

@[simp]
theorem lossGrad_affineLoss1D (a b θ : ℝ) :
    lossGrad (affineLoss1D a b) θ = a :=
  HasGradientAt.lossGrad (hasGradientAt_affineLoss1D a b θ)

@[simp]
theorem lossHessian_affineLoss1D (a b θ : ℝ) :
    lossHessian (affineLoss1D a b) θ = 0 := by
  have h : lossGrad (affineLoss1D a b) = fun _ ↦ a := funext (lossGrad_affineLoss1D a b)
  simp [lossHessian, h]

/-- Every subset `U ⊆ ℝ` is a corridor for the one-dimensional affine loss `E(θ) = a θ + b`. -/
theorem isCorridor_affineLoss1D (a b : ℝ) (U : Set ℝ) :
    IsCorridor (affineLoss1D a b) U := by
  have h : lossGrad (affineLoss1D a b) = fun _ ↦ a := funext (lossGrad_affineLoss1D a b)
  have hH : lossHessian (affineLoss1D a b) = fun _ ↦ 0 := funext (lossHessian_affineLoss1D a b)
  refine isCorridor_of_lossHessian_apply_lossGrad_eq_zero
    (fun θ _ ↦ by rw [h]; exact differentiableAt_const a)
    (by rw [hH]; exact continuousOn_const)
    (fun θ _ ↦ by simp)

/-- In dimension one, the loss gradient `lossGrad E` is constant on any connected open corridor
`U ⊆ ℝ`. -/
theorem lossGrad_const_of_oneDim_corridor {E : ℝ → ℝ} {U : Set ℝ}
    (hOpen : IsOpen U) (hConn : IsPreconnected U)
    (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hC : IsCorridor E U) :
    ∀ x ∈ U, ∀ y ∈ U, lossGrad E x = lossGrad E y := by
  have hHg := hC.lossHessian_apply_lossGrad_eq_zero hOpen hDiff
  have h_prod : ∀ z ∈ U, lossGrad E z * deriv (lossGrad E) z = 0 := by
    intro z hz
    have hd : HasDerivAt (lossGrad E) (lossHessian E z 1) z :=
      (hDiff z hz).hasFDerivAt.hasDerivAt
    have hlin : lossGrad E z * lossHessian E z 1 = lossHessian E z (lossGrad E z) := by
      simpa using ((lossHessian E z).map_smul (lossGrad E z) (1 : ℝ)).symm
    rw [hd.deriv, hlin, hHg z hz]
  have hφ_deriv : ∀ z ∈ U, HasDerivAt (fun w ↦ lossGrad E w * lossGrad E w) 0 z := by
    intro z hz
    have hd := (hDiff z hz).hasDerivAt
    have hmul := hd.mul hd
    have h0 : deriv (lossGrad E) z * lossGrad E z + lossGrad E z * deriv (lossGrad E) z = 0 := by
      linarith [h_prod z hz]
    rwa [h0] at hmul
  have hφ_const : ∀ x ∈ U, ∀ y ∈ U,
      lossGrad E x * lossGrad E x = lossGrad E y * lossGrad E y := by
    intro x hx y hy
    exact hOpen.is_const_of_deriv_eq_zero hConn
      (fun z hz ↦ (hφ_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hφ_deriv z hz).deriv) hx hy
  intro x hx y hy
  by_cases hy0 : lossGrad E y = 0
  · have hx0 : lossGrad E x * lossGrad E x = 0 := by
      rw [hφ_const x hx y hy, hy0, mul_zero]
    rw [mul_self_eq_zero.mp hx0, hy0]
  · have hg_deriv_zero : ∀ z ∈ U, deriv (lossGrad E) z = 0 := by
      intro z hz
      have hz_ne : lossGrad E z ≠ 0 := by
        intro hz0
        have : lossGrad E y * lossGrad E y = 0 := by
          rw [← hφ_const z hz y hy, hz0, mul_zero]
        exact hy0 (mul_self_eq_zero.mp this)
      exact (mul_eq_zero.mp (h_prod z hz)).resolve_left hz_ne
    exact hOpen.is_const_of_deriv_eq_zero hConn
      (fun z hz ↦ (hDiff z hz).differentiableWithinAt)
      hg_deriv_zero hx hy

/-- In dimension one, only affine pieces are corridors: on any nonempty connected open corridor
`U ⊆ ℝ`, there exist `a b : ℝ` such that `E(θ) = a θ + b` for all `θ ∈ U`. -/
theorem exists_affine_of_oneDim_corridor {E : ℝ → ℝ} {U : Set ℝ}
    (hOpen : IsOpen U) (hConn : IsPreconnected U) (hNE : U.Nonempty)
    (hE : ∀ θ ∈ U, DifferentiableAt ℝ E θ)
    (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hC : IsCorridor E U) :
    ∃ a b : ℝ, ∀ θ ∈ U, E θ = a * θ + b := by
  rcases hNE with ⟨θ₀, hθ₀⟩
  let a := lossGrad E θ₀
  have hderiv_eq : U.EqOn (deriv E) (deriv fun θ : ℝ ↦ a * θ) := by
    intro θ hθ
    have h1 : deriv E θ = a := by
      rw [← gradient_eq_deriv', ← lossGrad_def]
      exact lossGrad_const_of_oneDim_corridor hOpen hConn hDiff hC θ hθ θ₀ hθ₀
    have h2 : deriv (fun x : ℝ ↦ a * x) θ = a := by
      simp
    rw [h1, h2]
  obtain ⟨b, hb⟩ := hOpen.exists_eq_add_of_deriv_eq hConn
    (fun θ hθ ↦ (hE θ hθ).differentiableWithinAt)
    (fun θ _ ↦ (differentiableAt_id.const_mul a).differentiableWithinAt) hderiv_eq
  exact ⟨a, b, fun θ hθ ↦ hb hθ⟩

/-! #### Convex and Concave Euclidean Cones -/

/-- The `n`-dimensional convex cone loss `E(θ) = α ‖θ‖`. -/
def convexConeLoss (α : ℝ) (θ : V) : ℝ :=
  α * ‖θ‖

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem convexConeLoss_def (α : ℝ) (θ : V) : convexConeLoss α θ = α * ‖θ‖ :=
  rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
@[simp]
theorem convexConeLoss_zero (α : ℝ) : convexConeLoss α (0 : V) = 0 := by
  simp [convexConeLoss]

omit [CompleteSpace V] in
/-- For `α ≥ 0`, the cone loss `E(θ) = α ‖θ‖` is convex on `V`. -/
theorem convexOn_convexConeLoss {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (convexConeLoss α : V → ℝ) :=
  convexOn_univ_norm.smul hα

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- For `α ≥ 0`, the convex cone loss `E(θ) = α ‖θ‖` attains a global minimum at the origin `0`. -/
theorem isMinOn_convexConeLoss_zero {α : ℝ} (hα : 0 ≤ α) :
    IsMinOn (convexConeLoss α : V → ℝ) Set.univ 0 := by
  intro θ _
  simp only [convexConeLoss, norm_zero, mul_zero]
  exact mul_nonneg hα (norm_nonneg θ)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- For `α > 0`, the origin is the unique global minimum of `E(θ) = α ‖θ‖`: `E(θ) > 0` for all
`θ ≠ 0`. -/
theorem convexConeLoss_pos_of_ne_zero {α : ℝ} (hα : 0 < α) {θ : V} (hθ : θ ≠ 0) :
    0 < convexConeLoss α θ :=
  mul_pos hα (norm_pos_iff.mpr hθ)

/-- Away from the origin, the convex cone loss `E(θ) = α ‖θ‖` has gradient `(α / ‖θ‖) • θ`. -/
theorem hasGradientAt_convexConeLoss_of_ne_zero {α : ℝ} {θ : V} (hθ : θ ≠ 0) :
    HasGradientAt (convexConeLoss α) ((α / ‖θ‖) • θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((TauCeti.hasFDerivAt_norm_of_ne hθ).const_mul α).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- Away from the origin, `lossGrad (convexConeLoss α) θ = (α / ‖θ‖) • θ`. -/
theorem lossGrad_convexConeLoss_of_ne_zero {α : ℝ} {θ : V} (hθ : θ ≠ 0) :
    lossGrad (convexConeLoss α) θ = (α / ‖θ‖) • θ :=
  HasGradientAt.lossGrad (hasGradientAt_convexConeLoss_of_ne_zero hθ)

/-- Away from the origin, the loss gradient of `E(θ) = α ‖θ‖` has Fréchet derivative
`v ↦ α • (‖θ‖⁻¹ • v - (⟪θ, v⟫ / ‖θ‖³) • θ)`. -/
theorem hasFDerivAt_lossGrad_convexConeLoss_of_ne_zero {α : ℝ} {θ : V} (hθ : θ ≠ 0) :
    HasFDerivAt (lossGrad (convexConeLoss α))
      (α • (‖θ‖⁻¹ • ContinuousLinearMap.id ℝ V -
        ((‖θ‖ ^ 3)⁻¹ • innerSL ℝ θ).smulRight θ)) θ := by
  have hnorm_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have h_inv : HasFDerivAt (fun y : V ↦ (‖y‖)⁻¹)
      ((-(‖θ‖ ^ 2)⁻¹) • (‖θ‖⁻¹ • innerSL ℝ θ)) θ :=
    (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt θ (TauCeti.hasFDerivAt_norm_of_ne hθ)
  have h_coef : HasFDerivAt (fun y : V ↦ α / ‖y‖)
      (α • ((-(‖θ‖ ^ 2)⁻¹) • (‖θ‖⁻¹ • innerSL ℝ θ))) θ := by
    simpa [div_eq_mul_inv] using h_inv.const_mul α
  have h_smul := h_coef.smul (hasFDerivAt_id θ)
  have hev : (fun y : V ↦ (α / ‖y‖) • y) =ᶠ[𝓝 θ] lossGrad (convexConeLoss α) := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with y hy
    exact (lossGrad_convexConeLoss_of_ne_zero hy).symm
  refine (h_smul.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, div_eq_mul_inv,
    smul_sub]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  ring

/-- Explicit formula for the Hessian of the convex cone loss `E(θ) = α ‖θ‖` away from the origin:
`H(θ) v = α (v / ‖θ‖ - (⟪θ, v⟫ / ‖θ‖³) θ)`. -/
theorem lossHessian_convexConeLoss_apply {α : ℝ} {θ : V} (hθ : θ ≠ 0) (v : V) :
    lossHessian (convexConeLoss α) θ v =
      α • (‖θ‖⁻¹ • v - (⟪θ, v⟫_ℝ / ‖θ‖ ^ 3) • θ) := by
  rw [HasFDerivAt.lossHessian (hasFDerivAt_lossGrad_convexConeLoss_of_ne_zero hθ)]
  simp [div_eq_inv_mul]

/-- For the convex cone loss `E(θ) = α ‖θ‖`, `H(θ) g(θ) = 0` for all `θ ≠ 0`. -/
theorem lossHessian_apply_lossGrad_convexConeLoss_of_ne_zero {α : ℝ} {θ : V} (hθ : θ ≠ 0) :
    lossHessian (convexConeLoss α) θ (lossGrad (convexConeLoss α) θ) = 0 := by
  have hnorm_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [lossGrad_convexConeLoss_of_ne_zero hθ, lossHessian_convexConeLoss_apply hθ]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
  have hscalar : ‖θ‖⁻¹ * (α / ‖θ‖) = α / ‖θ‖ * ‖θ‖ ^ 2 / ‖θ‖ ^ 3 := by
    field_simp
  rw [hscalar, sub_self, smul_zero]

/-- The punctured space `{0}ᶜ ⊆ V` is a corridor for the convex cone loss `E(θ) = α ‖θ‖`. -/
theorem isCorridor_convexConeLoss_compl_zero (α : ℝ) :
    IsCorridor (convexConeLoss α : V → ℝ) {0}ᶜ := by
  refine isCorridor_of_lossHessian_apply_lossGrad_eq_zero
    (fun θ hθ ↦ (hasFDerivAt_lossGrad_convexConeLoss_of_ne_zero hθ).differentiableAt)
    ?_ (fun θ hθ ↦ lossHessian_apply_lossGrad_convexConeLoss_of_ne_zero hθ)
  intro θ hθ
  have hC2 : ContDiffAt ℝ 2 (convexConeLoss α : V → ℝ) θ :=
    contDiffAt_const.mul (contDiffAt_norm ℝ hθ)
  exact (hC2.continuousAt_fderiv_gradient le_rfl).continuousWithinAt

/-- The `n`-dimensional concave cone loss `E(θ) = β - α ‖θ‖`. -/
def concaveConeLoss (α β : ℝ) (θ : V) : ℝ :=
  β - α * ‖θ‖

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem concaveConeLoss_def (α β : ℝ) (θ : V) :
    concaveConeLoss α β θ = β - α * ‖θ‖ :=
  rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
@[simp]
theorem concaveConeLoss_zero (α β : ℝ) :
    concaveConeLoss α β (0 : V) = β := by
  simp [concaveConeLoss]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem concaveConeLoss_eq_add_convexConeLoss (α β : ℝ) (θ : V) :
    concaveConeLoss α β θ = β + convexConeLoss (-α) θ := by
  simp [concaveConeLoss, convexConeLoss, sub_eq_add_neg]

omit [CompleteSpace V] in
/-- For `α ≥ 0`, the inverted cone loss `E(θ) = β - α ‖θ‖` is concave on `V`. -/
theorem concaveOn_concaveConeLoss {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConcaveOn ℝ Set.univ (concaveConeLoss α β : V → ℝ) :=
  (concaveOn_const β convex_univ).sub (convexOn_convexConeLoss hα)

/-- Away from the origin, the concave cone loss `E(θ) = β - α ‖θ‖` has gradient
`-((α / ‖θ‖) • θ)`. -/
theorem hasGradientAt_concaveConeLoss_of_ne_zero {α β : ℝ} {θ : V} (hθ : θ ≠ 0) :
    HasGradientAt (concaveConeLoss α β) (-((α / ‖θ‖) • θ)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasGradientAt_convexConeLoss_of_ne_zero (α := -α) hθ).hasFDerivAt).const_add β
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    concaveConeLoss_eq_add_convexConeLoss α β y)).congr_fderiv ?_
  ext v
  simp [neg_div, neg_smul]

/-- Away from the origin, `lossGrad (concaveConeLoss α β) θ = -((α / ‖θ‖) • θ)`. -/
theorem lossGrad_concaveConeLoss_of_ne_zero {α β : ℝ} {θ : V} (hθ : θ ≠ 0) :
    lossGrad (concaveConeLoss α β) θ = -((α / ‖θ‖) • θ) :=
  HasGradientAt.lossGrad (hasGradientAt_concaveConeLoss_of_ne_zero hθ)

/-- Away from the origin, the loss gradient of `E(θ) = β - α ‖θ‖` has Fréchet derivative
`v ↦ -(α • (‖θ‖⁻¹ • v - (⟪θ, v⟫ / ‖θ‖³) • θ))`. -/
theorem hasFDerivAt_lossGrad_concaveConeLoss_of_ne_zero {α β : ℝ} {θ : V} (hθ : θ ≠ 0) :
    HasFDerivAt (lossGrad (concaveConeLoss α β))
      (-(α • (‖θ‖⁻¹ • ContinuousLinearMap.id ℝ V -
        ((‖θ‖ ^ 3)⁻¹ • innerSL ℝ θ).smulRight θ))) θ := by
  have hev : lossGrad (convexConeLoss (-α)) =ᶠ[𝓝 θ] lossGrad (concaveConeLoss α β) := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with y hy
    rw [lossGrad_convexConeLoss_of_ne_zero hy, lossGrad_concaveConeLoss_of_ne_zero hy,
      neg_div, neg_smul]
  have h1 := (hasFDerivAt_lossGrad_convexConeLoss_of_ne_zero (α := -α) hθ).congr_of_eventuallyEq
    hev.symm
  simpa [neg_smul] using h1

/-- Explicit formula for the Hessian of the concave cone loss `E(θ) = β - α ‖θ‖` away from the
origin: `H(θ) v = -α (v / ‖θ‖ - (⟪θ, v⟫ / ‖θ‖³) θ)`. -/
theorem lossHessian_concaveConeLoss_apply {α β : ℝ} {θ : V} (hθ : θ ≠ 0) (v : V) :
    lossHessian (concaveConeLoss α β) θ v =
      -(α • (‖θ‖⁻¹ • v - (⟪θ, v⟫_ℝ / ‖θ‖ ^ 3) • θ)) := by
  rw [HasFDerivAt.lossHessian (hasFDerivAt_lossGrad_concaveConeLoss_of_ne_zero hθ)]
  simp [div_eq_inv_mul]

/-- For the concave cone loss `E(θ) = β - α ‖θ‖`, `H(θ) g(θ) = 0` for all `θ ≠ 0`. -/
theorem lossHessian_apply_lossGrad_concaveConeLoss_of_ne_zero {α β : ℝ} {θ : V} (hθ : θ ≠ 0) :
    lossHessian (concaveConeLoss α β) θ (lossGrad (concaveConeLoss α β) θ) = 0 := by
  have hnorm_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [lossGrad_concaveConeLoss_of_ne_zero hθ, lossHessian_concaveConeLoss_apply hθ]
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_neg, smul_smul]
  have hscalar : ‖θ‖⁻¹ * (α / ‖θ‖) = α / ‖θ‖ * ‖θ‖ ^ 2 / ‖θ‖ ^ 3 := by
    field_simp
  rw [neg_div, neg_smul, ← hscalar, sub_self, smul_zero, neg_zero]

/-- The punctured space `{0}ᶜ ⊆ V` is a corridor for the concave cone loss `E(θ) = β - α ‖θ‖`. -/
theorem isCorridor_concaveConeLoss_compl_zero (α β : ℝ) :
    IsCorridor (concaveConeLoss α β : V → ℝ) {0}ᶜ := by
  refine isCorridor_of_lossHessian_apply_lossGrad_eq_zero
    (fun θ hθ ↦ (hasFDerivAt_lossGrad_concaveConeLoss_of_ne_zero hθ).differentiableAt)
    ?_ (fun θ hθ ↦ lossHessian_apply_lossGrad_concaveConeLoss_of_ne_zero hθ)
  intro θ hθ
  have hC2 : ContDiffAt ℝ 2 (concaveConeLoss α β : V → ℝ) θ :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hθ))
  exact (hC2.continuousAt_fderiv_gradient le_rfl).continuousWithinAt

/-! #### Ruled Surfaces and Counterexample to the Converse -/

/-- The loss surface of `E : V → ℝ` over `U ⊆ V` is a *ruled surface* if through every point
`(θ, E(θ))` with `θ ∈ U` there is a nondegenerate line `t ↦ (θ + t • d, E(θ) + t c)` in `V × ℝ`
that lies on the loss surface over `U` whenever the parameter segment from `θ` to `θ + t • d`
stays in `U`. -/
def IsRuledLossSurface (E : V → ℝ) (U : Set V) : Prop :=
  ∀ θ ∈ U, ∃ d : V, ∃ c : ℝ, (d ≠ 0 ∨ c ≠ 0) ∧
    ∀ t : ℝ, (∀ s ∈ segment ℝ (0 : ℝ) t, θ + s • d ∈ U) →
      (θ + t • d, E θ + t * c) ∈ lossSurface E U

omit [CompleteSpace V] in
theorem isRuledLossSurface_def (E : V → ℝ) (U : Set V) :
    IsRuledLossSurface E U ↔
      ∀ θ ∈ U, ∃ d : V, ∃ c : ℝ, (d ≠ 0 ∨ c ≠ 0) ∧
        ∀ t : ℝ, (∀ s ∈ segment ℝ (0 : ℝ) t, θ + s • d ∈ U) →
          (θ + t • d, E θ + t * c) ∈ lossSurface E U :=
  Iff.rfl

/-- Every corridor `U ⊆ V` on which `E` is differentiable with nonvanishing gradient defines a
ruled loss surface, ruled by the lifted lines of steepest descent. -/
theorem IsCorridor.isRuledLossSurface {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    (hGrad : ∀ x ∈ U, lossGrad E x ≠ 0) :
    IsRuledLossSurface E U := by
  intro θ hθ
  refine ⟨-lossGrad E θ, -‖lossGrad E θ‖ ^ 2, Or.inl (neg_ne_zero.mpr (hGrad θ hθ)),
    fun t hseg ↦ ?_⟩
  have hseg' : ∀ s ∈ segment ℝ (0 : ℝ) t, lineOfSteepestDescent E θ s ∈ U := by
    intro s hs
    simpa [lineOfSteepestDescent, smul_neg, sub_eq_add_neg] using hseg s hs
  have ht_mem : θ + t • (-lossGrad E θ) ∈ U := hseg t (right_mem_segment ℝ 0 t)
  have hloss := hC.apply_lineOfSteepestDescent_of_segment hE hθ hseg'
  refine ⟨ht_mem, ?_⟩
  simpa [lineOfSteepestDescent, smul_neg, sub_eq_add_neg, mul_neg] using hloss.symm

/-- For `α ≠ 0`, the convex cone loss `E(θ) = α ‖θ‖` on `{0}ᶜ` defines a ruled loss surface. -/
theorem isRuledLossSurface_convexConeLoss_compl_zero {α : ℝ} (hα : α ≠ 0) :
    IsRuledLossSurface (convexConeLoss α : V → ℝ) {0}ᶜ := by
  refine (isCorridor_convexConeLoss_compl_zero α).isRuledLossSurface
    (fun θ hθ ↦ (hasGradientAt_convexConeLoss_of_ne_zero hθ).differentiableAt) ?_
  intro θ hθ
  rw [lossGrad_convexConeLoss_of_ne_zero hθ]
  exact smul_ne_zero (div_ne_zero hα (norm_ne_zero_iff.mpr hθ)) hθ

/-- For `α ≠ 0`, the concave cone loss `E(θ) = β - α ‖θ‖` on `{0}ᶜ` defines a ruled loss surface. -/
theorem isRuledLossSurface_concaveConeLoss_compl_zero {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    IsRuledLossSurface (concaveConeLoss α β : V → ℝ) {0}ᶜ := by
  refine (isCorridor_concaveConeLoss_compl_zero α β).isRuledLossSurface
    (fun θ hθ ↦ (hasGradientAt_concaveConeLoss_of_ne_zero hθ).differentiableAt) ?_
  intro θ hθ
  rw [lossGrad_concaveConeLoss_of_ne_zero hθ, neg_ne_zero]
  exact smul_ne_zero (div_ne_zero hα (norm_ne_zero_iff.mpr hθ)) hθ

/-- The two-dimensional hyperbolic paraboloid loss `E(θ₀, θ₁) = θ₀ θ₁` on `ℝ²`, a classic doubly
ruled surface that is not a corridor. -/
def hyperbolicParaboloidLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ 0 * θ 1

theorem hyperbolicParaboloidLoss_def (θ : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicParaboloidLoss θ = θ 0 * θ 1 :=
  rfl

/-- The hyperbolic paraboloid `E(θ₀, θ₁) = θ₀ θ₁` defines a ruled loss surface on any subset
`U ⊆ ℝ²`. -/
theorem isRuledLossSurface_hyperbolicParaboloidLoss (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRuledLossSurface hyperbolicParaboloidLoss U := by
  intro θ _
  let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hd : d ≠ 0 := by
    intro h
    have : d 1 = 0 := by simp [h]
    simp [d] at this
  refine ⟨d, θ 0, Or.inl hd, fun t hseg ↦ ⟨hseg t (right_mem_segment ℝ 0 t), ?_⟩⟩
  simp only [hyperbolicParaboloidLoss, PiLp.add_apply, PiLp.smul_apply, d,
    PiLp.single_apply, Fin.zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
    mul_one]
  ring

/-- In particular, the hyperbolic paraboloid `E(θ₀, θ₁) = θ₀ θ₁` defines a ruled loss surface on
`{0}ᶜ ⊆ ℝ²`. -/
theorem isRuledLossSurface_hyperbolicParaboloidLoss_compl_zero :
    IsRuledLossSurface hyperbolicParaboloidLoss ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
  isRuledLossSurface_hyperbolicParaboloidLoss {0}ᶜ

/-- The gradient of `hyperbolicParaboloidLoss` at `θ = (θ₀, θ₁)` is `(θ₁, θ₀)`. -/
theorem hasGradientAt_hyperbolicParaboloidLoss (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt hyperbolicParaboloidLoss
      (θ 1 • EuclideanSpace.single 0 1 + θ 0 • EuclideanSpace.single 1 1) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  refine (h0.mul h1).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, PiLp.single_apply]
  ring

theorem lossGrad_hyperbolicParaboloidLoss (θ : EuclideanSpace ℝ (Fin 2)) :
    lossGrad hyperbolicParaboloidLoss θ =
      θ 1 • EuclideanSpace.single 0 1 + θ 0 • EuclideanSpace.single 1 1 :=
  HasGradientAt.lossGrad (hasGradientAt_hyperbolicParaboloidLoss θ)

/-- The converse of `IsCorridor.isRuledLossSurface` does not hold: the hyperbolic paraboloid
`E(θ₀, θ₁) = θ₀ θ₁` is a ruled loss surface on `{0}ᶜ ⊆ ℝ²`, but `{0}ᶜ` is not a corridor for
`hyperbolicParaboloidLoss`. -/
theorem not_isCorridor_hyperbolicParaboloidLoss_compl_zero :
    ¬ IsCorridor hyperbolicParaboloidLoss ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hC
  let θ₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hθ₀_0 : θ₀ 0 = 1 := by simp [θ₀]
  have hθ₀_1 : θ₀ 1 = 1 := by simp [θ₀]
  have hθ₀_ne : θ₀ ≠ 0 := by
    intro h
    have : θ₀ 0 = 0 := by simp [h]
    linarith
  have hg₀ : lossGrad hyperbolicParaboloidLoss θ₀ = θ₀ := by
    rw [lossGrad_hyperbolicParaboloidLoss, hθ₀_0, hθ₀_1, one_smul, one_smul]
  have hseg : ∀ s ∈ segment ℝ (0 : ℝ) (1 / 2 : ℝ),
      lineOfSteepestDescent hyperbolicParaboloidLoss θ₀ s ∈
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro s hs hzero
    rw [mem_singleton_iff] at hzero
    have hval : (lineOfSteepestDescent hyperbolicParaboloidLoss θ₀ s) 0 = 0 := by
      rw [hzero, PiLp.zero_apply]
    simp only [lineOfSteepestDescent, hg₀, PiLp.sub_apply, PiLp.smul_apply, hθ₀_0,
      smul_eq_mul, mul_one] at hval
    linarith [hs.2]
  have hlin := hC.apply_lineOfSteepestDescent_of_segment
    (fun x _ ↦ (hasGradientAt_hyperbolicParaboloidLoss x).differentiableAt)
    hθ₀_ne hseg
  have hnorm_sq : ‖lossGrad hyperbolicParaboloidLoss θ₀‖ ^ 2 = 2 := by
    rw [hg₀, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, hθ₀_0, hθ₀_1]
    norm_num
  have hLHS : hyperbolicParaboloidLoss
      (lineOfSteepestDescent hyperbolicParaboloidLoss θ₀ (1 / 2)) = 1 / 4 := by
    simp only [hyperbolicParaboloidLoss, lineOfSteepestDescent, hg₀, PiLp.sub_apply,
      PiLp.smul_apply, hθ₀_0, hθ₀_1, smul_eq_mul]
    norm_num
  have hRHS : hyperbolicParaboloidLoss θ₀ - (1 / 2 : ℝ) *
      ‖lossGrad hyperbolicParaboloidLoss θ₀‖ ^ 2 = 0 := by
    simp only [hyperbolicParaboloidLoss, hθ₀_0, hθ₀_1, hnorm_sq]
    norm_num
  linarith

/-! #### Multiple Corridors Glued Together -/

/-- An arbitrary union `⋃ i, U i` of open corridors `U i ⊆ V` on each of which `lossGrad E` is
differentiable with continuous Hessian `lossHessian E` is itself a corridor for `E`. -/
theorem isCorridor_iUnion {ι : Type*} {E : V → ℝ} {U : ι → Set V}
    (hOpen : ∀ i, IsOpen (U i))
    (hDiff : ∀ i, ∀ θ ∈ U i, DifferentiableAt ℝ (lossGrad E) θ)
    (hCont : ∀ i, ContinuousOn (lossHessian E) (U i))
    (hC : ∀ i, IsCorridor E (U i)) :
    IsCorridor E (⋃ i, U i) := by
  refine isCorridor_of_lossHessian_apply_lossGrad_eq_zero
    (fun θ hθ ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hθ; hDiff i θ hi)
    (fun θ hθ ↦ ?_)
    (fun θ hθ ↦ ?_)
  · rcases Set.mem_iUnion.mp hθ with ⟨i, hi⟩
    exact ((hCont i θ hi).continuousAt ((hOpen i).mem_nhds hi)).continuousWithinAt
  · rcases Set.mem_iUnion.mp hθ with ⟨i, hi⟩
    exact (hC i).lossHessian_apply_lossGrad_eq_zero (hOpen i) (hDiff i) θ hi

end Papers.arxiv_2402_08818

end
