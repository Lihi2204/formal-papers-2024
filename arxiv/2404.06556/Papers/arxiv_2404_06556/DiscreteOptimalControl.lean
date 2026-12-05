module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteMaximumPrinciple
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2404_06556.Defs
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General Discrete Optimal Control (Section 2)

Formalization of Section 2 (single-trajectory general discrete optimal control, reduced Hamiltonian,
and symplecticity) of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`, lines 118–267; the multi-trajectory ML
formulation `gendiscpropm` lives in `DiscreteMLOptimalControl`).

## Main declarations

- **Partial-derivative identities**: `fderiv_augmentedDiscreteHam_costate`,
  `gradient_discreteHam_costate`, `gradient_augmentedDiscreteHam_costate`,
  `fderiv_augmentedDiscreteHam_state`, `gradient_augmentedDiscreteHam_state`.
- **Single-trajectory Discrete Maximum Principle (Proposition `gendiscprop`)**:
  `discreteLinearizedConstraint`, `discrete_optimal_control_fritz_john`,
  `discrete_optimal_control_extremal`.
- **Reduced Hamiltonian, linearization, and symplecticity (Corollary `C:8.3`, eq. `eq8.13`)**:
  `reducedDiscreteHam`, `discrete_extremal_envelope`, `discrete_extremal_linearized`,
  `discrete_extremal_advance_symplectic`, `reducedDiscreteHam_advance_symplectic`.
- **Non-vacuity witnesses and statement discrepancy counterexamples**:
  `discrete_optimal_control_witness`, `reducedDiscreteHam_advance_symplectic_witness`,
  `gendiscprop_counterexample_abnormal`, `gendiscprop_counterexample_terminal_index`,
  `gendiscprop_counterexample_constant_sigma`.

## Source correspondence

Compiled source: `OptDeep_2024m2.tex` (`arXiv:2404.06556`):
- Proposition `\label{gendiscprop}` (L150–L223): `discrete_optimal_control_fritz_john`,
  `discrete_optimal_control_extremal`, and the partial-derivative identities L214–L221.
- Corollary `\label{C:8.3}` (L241–L253) and symplecticity `\label{eq8.13}` (L256–L267):
  `reducedDiscreteHam`, `discrete_extremal_envelope`, `discrete_extremal_linearized`,
  `discrete_extremal_advance_symplectic`, `reducedDiscreteHam_advance_symplectic`.

## Source notes

Three discrepancies in `gendiscprop` are documented under `## Formalization Notes` in
`Papers/arxiv_2404_06556/README.md` and witnessed here by `gendiscprop_counterexample_abnormal`,
`gendiscprop_counterexample_terminal_index`, and `gendiscprop_counterexample_constant_sigma`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators InnerProductSpace Topology Gradient ContDiff

namespace Papers.arxiv_2404_06556

/-! ### 0. Shared Calculus and Adjoint Helpers -/

section SharedCalculusHelpers

section NormedPartials
variable {E F G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- Chain rule helper for `HasFDerivAt` written with `fun y ↦ g (f y)`. -/
lemma hasFDerivAt_compFun {f : E → F} {g : F → G} {x : E} {f' : E →L[ℝ] F}
    {g' : F →L[ℝ] G} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) :
    HasFDerivAt (fun y ↦ g (f y)) (g'.comp f') x := hg.comp x hf

/-- Congruence helper for the derivative of `HasFDerivAt`. -/
lemma hasFDerivAt_congr_fderiv {f : E → F} {f₁' f₂' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f₁' x) (heq : f₁' = f₂') : HasFDerivAt f f₂' x := heq ▸ h

private lemma hasFDerivAt_mk_fst (x : E) (u : U) :
    HasFDerivAt (fun y : E ↦ (y, u)) (ContinuousLinearMap.inl ℝ E U) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x)

private lemma hasFDerivAt_mk_snd (x : E) (u : U) :
    HasFDerivAt (fun v : U ↦ (x, v)) (ContinuousLinearMap.inr ℝ E U) u :=
  (hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)

/-- First partial `HasFDerivAt` of a jointly differentiable map `E → U → F`. -/
lemma hasFDerivAt_fst_partial {f : E → U → F} {x : E} {u : U}
    (hf : DifferentiableAt ℝ (fun q : E × U ↦ f q.1 q.2) (x, u)) :
    HasFDerivAt (fun y ↦ f y u) (fderiv ℝ (fun y ↦ f y u) x) x :=
  (hasFDerivAt_compFun (hasFDerivAt_mk_fst x u) hf.hasFDerivAt).differentiableAt.hasFDerivAt

/-- Second partial `HasFDerivAt` of a jointly differentiable map `E → U → F`. -/
lemma hasFDerivAt_snd_partial {f : E → U → F} {x : E} {u : U}
    (hf : DifferentiableAt ℝ (fun q : E × U ↦ f q.1 q.2) (x, u)) :
    HasFDerivAt (fun v ↦ f x v) (fderiv ℝ (fun v ↦ f x v) u) u :=
  (hasFDerivAt_compFun (hasFDerivAt_mk_snd x u) hf.hasFDerivAt).differentiableAt.hasFDerivAt

/-- Joint `HasFDerivAt` expressed as `coprod` of partial `fderiv`s. -/
lemma hasFDerivAt_coprod_partials {f : E → U → F} {x : E} {u : U}
    (hf : DifferentiableAt ℝ (fun q : E × U ↦ f q.1 q.2) (x, u)) :
    HasFDerivAt (fun q : E × U ↦ f q.1 q.2)
      ((fderiv ℝ (fun y ↦ f y u) x).coprod (fderiv ℝ (fun v ↦ f x v) u)) (x, u) := by
  rw [(hasFDerivAt_compFun (hasFDerivAt_mk_fst x u) hf.hasFDerivAt).fderiv,
    (hasFDerivAt_compFun (hasFDerivAt_mk_snd x u) hf.hasFDerivAt).fderiv]
  exact hasFDerivAt_congr_fderiv hf.hasFDerivAt (by ext <;> simp)

private lemma hasStrictFDerivAt_coprod_partials {f : E → U → F} {x : E} {u : U}
    (hf : ContDiffAt ℝ 1 (fun q : E × U ↦ f q.1 q.2) (x, u)) :
    HasStrictFDerivAt (fun q : E × U ↦ f q.1 q.2)
      ((fderiv ℝ (fun y ↦ f y u) x).coprod (fderiv ℝ (fun v ↦ f x v) u)) (x, u) := by
  have hs := hf.hasStrictFDerivAt_fderiv one_ne_zero
  rwa [← hs.hasFDerivAt.unique (hasFDerivAt_coprod_partials (hf.differentiableAt one_ne_zero))]

end NormedPartials

/-- Coordinate projection of a finite-horizon control sequence. -/
abbrev ctrlProj (T m : ℕ) (k : Fin T) :
    (Fin T → EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.proj (R := ℝ) k

/-- Identify `∇ f x = v` from `HasFDerivAt f (toDual v) x`. -/
lemma gradient_eq_of_hasFDerivAt_toDual {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x) :
    ∇ f x = v := (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

private lemma gradient_eq_zero_of_hasFDerivAt_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt f (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) x) : ∇ f x = 0 := by
  rw [gradient, h.fderiv, map_zero]

private lemma fderiv_eq_zero_of_gradient_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∇ f x = 0) : fderiv ℝ f x = 0 := by
  simpa [map_zero] using congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) h

private lemma proj_toLp {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    EuclideanSpace.proj (𝕜 := ℝ) i (WithLp.toLp 2 f) = f i := rfl

/-- Sum of products rewritten as an inner product in `EuclideanSpace ℝ (Fin d)`. -/
lemma sum_mul_proj_eq_inner {d : ℕ} (c : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, c i * y i = ⟪WithLp.toLp 2 c, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `HasFDerivAt` of `y ↦ ⟪y, v⟫_ℝ`. -/
lemma hasFDerivAt_inner_right {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ⟪y, v⟫_ℝ) (InnerProductSpace.toDual ℝ _ v) w := by
  convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt (x := w) using 1
  ext y; simp [real_inner_comm]

/-- `HasFDerivAt` of `y ↦ ⟪v, y⟫_ℝ`. -/
lemma hasFDerivAt_inner_left {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ⟪v, y⟫_ℝ) (InnerProductSpace.toDual ℝ _ v) w :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt

private lemma hasStrictFDerivAt_dynamics_step {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hf : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.dynamics q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k)) (k : Fin P.horizon) :
    HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.dynamics q.1 q.2)
      ((fderiv ℝ (fun y ↦ P.dynamics y (Dynamics.extendFinControl u k.1))
          (P.trajectory (Dynamics.extendFinControl u) k.1)).coprod
        (fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) k.1) v)
          (Dynamics.extendFinControl u k.1)))
      (PaperLib.Dynamics.stateRollout (fun _ y v ↦ P.dynamics y v) P.x₀
        (Dynamics.extendFinControl u) k.1, u k) := by
  simpa only [P.trajectory_def, Dynamics.extendFinControl_apply_of_lt u k.2] using
    hasStrictFDerivAt_coprod_partials (hf k)

private lemma hasStrictFDerivAt_trajectory_horizon {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hf : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.dynamics q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k)) :
    HasStrictFDerivAt (fun w ↦ P.trajectory (Dynamics.extendFinControl w) P.horizon)
      (Dynamics.stateRolloutFDeriv
        (fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (Dynamics.extendFinControl u t))
          (P.trajectory (Dynamics.extendFinControl u) t))
        (fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
          (Dynamics.extendFinControl u t)) P.horizon P.horizon) u := by
  have h := Dynamics.hasStrictFDerivAt_stateRollout_fin (f := fun _ y v ↦ P.dynamics y v)
    (x₀ := P.x₀) (T := P.horizon) (u := u)
    (fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (Dynamics.extendFinControl u t))
      (P.trajectory (Dynamics.extendFinControl u) t))
    (fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
      (Dynamics.extendFinControl u t)) (fun k ↦ hasStrictFDerivAt_dynamics_step P u hf k) le_rfl
  convert h using 1; funext w; rw [P.trajectory_def]

private lemma discreteControlCost_eq_bolza {n m l : ℕ} (P : DiscreteControlProblem n m l) :
    discreteControlCost P = fun w ↦ Dynamics.discreteBolzaCost (fun _ y v ↦ P.cost y v)
      (fun _ ↦ 0) (fun _ y v ↦ P.dynamics y v) P.x₀ (Dynamics.extendFinControl w) P.horizon := by
  funext w; rw [discreteControlCost_apply, Dynamics.discreteBolzaCost_apply, add_zero,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [P.trajectory_def, ← Dynamics.extendFinControl_def w,
      Dynamics.extendFinControl_apply_of_lt w k.2]

private lemma differentiableAt_discreteControlCost {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hf : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.dynamics q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hg : ∀ k : Fin P.horizon, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.cost q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k)) :
    DifferentiableAt ℝ (discreteControlCost P) u := by
  rw [discreteControlCost_eq_bolza]
  exact (Dynamics.hasFDerivAt_discreteBolzaCost_fin (L := fun _ y v ↦ P.cost y v) (φ := fun _ ↦ 0)
    (f := fun _ y v ↦ P.dynamics y v) (x₀ := P.x₀) (T := P.horizon) (u := u)
    (Lx := fun t ↦ fderiv ℝ (fun y ↦ P.cost y (Dynamics.extendFinControl u t))
      (P.trajectory (Dynamics.extendFinControl u) t))
    (Lu := fun t ↦ fderiv ℝ (fun v ↦ P.cost (P.trajectory (Dynamics.extendFinControl u) t) v)
      (Dynamics.extendFinControl u t))
    (fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (Dynamics.extendFinControl u t))
      (P.trajectory (Dynamics.extendFinControl u) t))
    (fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
      (Dynamics.extendFinControl u t))
    (fun k ↦ by simpa only [P.trajectory_def, Dynamics.extendFinControl_apply_of_lt u k.2] using
      hasFDerivAt_coprod_partials (hg k))
    (fun k ↦ (hasStrictFDerivAt_dynamics_step P u hf k).hasFDerivAt)
    (hasFDerivAt_const (0 : ℝ) _)).differentiableAt

private lemma hasStrictFDerivAt_discreteControlCost {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hf : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.dynamics q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hg : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ P.cost q.1 q.2)
      (P.trajectory (Dynamics.extendFinControl u) k.1, u k)) :
    HasStrictFDerivAt (discreteControlCost P) (fderiv ℝ (discreteControlCost P) u) u := by
  set uExt := Dynamics.extendFinControl u; set x := P.trajectory uExt
  let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
  let fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t) v) (uExt t)
  have hS : HasStrictFDerivAt (discreteControlCost P)
      (∑ k : Fin P.horizon, ((fderiv ℝ (fun y ↦ P.cost y (u k))
            (PaperLib.Dynamics.stateRollout (fun _ y v ↦ P.dynamics y v) P.x₀ uExt k.1)).coprod
          (fderiv ℝ (fun v ↦ P.cost
            (PaperLib.Dynamics.stateRollout (fun _ y v ↦ P.dynamics y v) P.x₀ uExt k.1) v)
            (u k))).comp
          ((Dynamics.stateRolloutFDeriv fx fu P.horizon k.1).prod (ctrlProj P.horizon m k))) u := by
    have heq : discreteControlCost P = fun w ↦ ∑ k : Fin P.horizon, P.cost
        (PaperLib.Dynamics.stateRollout (fun _ y v ↦ P.dynamics y v) P.x₀
          (Dynamics.extendFinControl w) k.1) (w k) := funext fun w ↦ by
      rw [discreteControlCost_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [P.trajectory_def, ← Dynamics.extendFinControl_def]
    rw [heq]; refine HasStrictFDerivAt.fun_sum fun k _ ↦ ?_
    have hgk := hasStrictFDerivAt_coprod_partials (hg k)
    dsimp only [x] at hgk; rw [P.trajectory_def] at hgk
    have hroll := Dynamics.hasStrictFDerivAt_stateRollout_fin (f := fun _ y v ↦ P.dynamics y v)
      (x₀ := P.x₀) (T := P.horizon) (u := u) (fx := fx) (fu := fu)
      (fun j ↦ hasStrictFDerivAt_dynamics_step P u hf j) k.2.le
    exact hgk.comp u (hroll.prodMk (ctrlProj P.horizon m k).hasStrictFDerivAt)
  rwa [hS.hasFDerivAt.fderiv]

end SharedCalculusHelpers

/-! ### 1. Partial-Derivative Identities and Proposition `gendiscprop` (Section 2) -/

section DiscreteMaximumPrinciple

section HamPartials
variable {n m l : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l))
  (p x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin l))

/-- The costate Fréchet derivative of `augmentedDiscreteHam` agrees with that of `discreteHam`
(paper eqs. L216–L218). -/
theorem fderiv_augmentedDiscreteHam_costate :
    fderiv ℝ (fun y ↦ augmentedDiscreteHam f g h y x u σ) p =
      fderiv ℝ (fun y ↦ discreteHam f g y x u) p := by
  have heq : (fun y ↦ augmentedDiscreteHam f g h y x u σ) =
      fun y ↦ discreteHam f g y x u + ⟪σ, h u⟫_ℝ :=
    funext fun _ ↦ by rw [augmentedDiscreteHam_def, discreteHam_def]
  rw [heq, fderiv_add_const]

/-- The costate gradient of `discreteHam` equals `f(x, u)`. -/
theorem gradient_discreteHam_costate : ∇ (fun y ↦ discreteHam f g y x u) p = f x u := by
  refine gradient_eq_of_hasFDerivAt_toDual ?_
  rw [show (fun y ↦ discreteHam f g y x u) = fun y ↦ ⟪y, f x u⟫_ℝ - g x u from
    funext fun y ↦ discreteHam_apply f g y x u]
  exact (hasFDerivAt_inner_right (f x u) p).sub_const (g x u)

/-- The costate gradient of `augmentedDiscreteHam` agrees with that of `discreteHam`. -/
theorem gradient_augmentedDiscreteHam_costate :
    ∇ (fun y ↦ augmentedDiscreteHam f g h y x u σ) p = ∇ (fun y ↦ discreteHam f g y x u) p := by
  simp only [gradient, fderiv_augmentedDiscreteHam_costate]

/-- The state Fréchet derivative of `augmentedDiscreteHam` agrees with that of `discreteHam`
(paper eqs. L219–L221). -/
theorem fderiv_augmentedDiscreteHam_state :
    fderiv ℝ (fun y ↦ augmentedDiscreteHam f g h p y u σ) x =
      fderiv ℝ (fun y ↦ discreteHam f g p y u) x := by
  have heq : (fun y ↦ augmentedDiscreteHam f g h p y u σ) =
      fun y ↦ discreteHam f g p y u + ⟪σ, h u⟫_ℝ :=
    funext fun _ ↦ by rw [augmentedDiscreteHam_def, discreteHam_def]
  rw [heq, fderiv_add_const]

/-- The state gradient of `augmentedDiscreteHam` agrees with that of `discreteHam`. -/
theorem gradient_augmentedDiscreteHam_state :
    ∇ (fun y ↦ augmentedDiscreteHam f g h p y u σ) x = ∇ (fun y ↦ discreteHam f g p y u) x := by
  simp only [gradient, fderiv_augmentedDiscreteHam_state]

end HamPartials

private lemma discreteControl_extremal_of_dual_stationarity {n m l : ℕ}
    (P : DiscreteControlProblem n m l) (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (c : ℝ) (pN : EuclideanSpace ℝ (Fin n)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin l))
    (hfeas : P.IsFeasible u)
    (hf : ∀ k : Fin P.horizon,
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.dynamics q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hg : ∀ k : Fin P.horizon,
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.cost q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hh : ∀ k : Fin P.horizon, DifferentiableAt ℝ P.constraint (u k))
    (hstat : ∀ (k : Fin P.horizon) (v : EuclideanSpace ℝ (Fin m)),
      let uExt := Dynamics.extendFinControl u
      let x := P.trajectory uExt
      let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
      let fu := fun t ↦ fderiv ℝ (fun w ↦ P.dynamics (x t) w) (uExt t)
      c * fderiv ℝ (discreteControlCost P) u (Pi.single k v) -
        ⟪pN, Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon (Pi.single k v)⟫_ℝ -
        ⟪σ k, fderiv ℝ P.constraint (u k) v⟫_ℝ = 0) :
    let x := P.trajectory (Dynamics.extendFinControl u)
    ∃ p : ℕ → EuclideanSpace ℝ (Fin n),
      p P.horizon = pN ∧
      ∀ k : Fin P.horizon,
        x (k.1 + 1) =
          ∇ (fun y ↦ discreteHam P.dynamics (fun a b ↦ c * P.cost a b) y (x k.1) (u k))
            (p (k.1 + 1)) ∧
        x (k.1 + 1) = P.dynamics (x k.1) (u k) ∧
        p k.1 =
          ∇ (fun y ↦ discreteHam P.dynamics (fun a b ↦ c * P.cost a b) (p (k.1 + 1)) y (u k))
            (x k.1) ∧
        ∇ (fun v ↦ augmentedDiscreteHam P.dynamics (fun a b ↦ c * P.cost a b) P.constraint
          (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧
        P.constraint (u k) = 0 := by
  classical intro x; set uExt := Dynamics.extendFinControl u
  let gx := fun t ↦ fderiv ℝ (fun y ↦ P.cost y (uExt t)) (x t)
  let gu := fun t ↦ fderiv ℝ (fun v ↦ P.cost (x t) v) (uExt t)
  let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
  let fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t) v) (uExt t)
  let q := Dynamics.discreteAdjoint (fun t ↦ c • gx t) fx
    (-(InnerProductSpace.toDual ℝ _ pN)) P.horizon
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ -(InnerProductSpace.toDual ℝ _).symm (q t)
  have hq_eq : ∀ t, q t = -(InnerProductSpace.toDual ℝ _ (p t)) := fun t ↦ by simp [p]
  have hD_eq : (∑ k : Fin P.horizon, (c • gu k.1 + (q (k.1 + 1)).comp (fu k.1)).comp
      (ctrlProj P.horizon m k)) = c • fderiv ℝ (discreteControlCost P) u -
      (InnerProductSpace.toDual ℝ _ pN).comp
        (Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon) := by
    have h1 := Dynamics.hasFDerivAt_discreteBolzaCost_fin
      (L := fun _ y v ↦ c * P.cost y v) (φ := fun y ↦ -⟪pN, y⟫_ℝ)
      (f := fun _ y v ↦ P.dynamics y v) (x₀ := P.x₀) (T := P.horizon) (u := u)
      (Lx := fun t ↦ c • gx t) (Lu := fun t ↦ c • gu t) (fx := fx) (fu := fu)
      (pT := -(InnerProductSpace.toDual ℝ _ pN))
      (fun k ↦ by
        have hcop : c • ((gx k.1).coprod (gu k.1)) = (c • gx k.1).coprod (c • gu k.1) := by
          ext <;> simp
        rw [← hcop]
        simpa only [x, P.trajectory_def, uExt, Dynamics.extendFinControl_apply_of_lt u k.2, gx, gu]
          using (hasFDerivAt_coprod_partials (hg k)).const_mul c)
      (fun k ↦ (hasStrictFDerivAt_dynamics_step P u hf k).hasFDerivAt)
      ((hasFDerivAt_inner_left pN _).neg)
    have h2 : HasFDerivAt
        (fun w ↦ Dynamics.discreteBolzaCost (fun _ y v ↦ c * P.cost y v) (fun y ↦ -⟪pN, y⟫_ℝ)
          (fun _ y v ↦ P.dynamics y v) P.x₀ (Dynamics.extendFinControl w) P.horizon)
        (c • fderiv ℝ (discreteControlCost P) u - (InnerProductSpace.toDual ℝ _ pN).comp
          (Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon)) u := by
      have heq : (fun w ↦ Dynamics.discreteBolzaCost (fun _ y v ↦ c * P.cost y v)
            (fun y ↦ -⟪pN, y⟫_ℝ) (fun _ y v ↦ P.dynamics y v) P.x₀
            (Dynamics.extendFinControl w) P.horizon) =
          fun w ↦ c * discreteControlCost P w -
            ⟪pN, P.trajectory (Dynamics.extendFinControl w) P.horizon⟫_ℝ := funext fun w ↦ by
        simp only [discreteControlCost_eq_bolza, Dynamics.discreteBolzaCost_apply, add_zero,
          Finset.mul_sum, sub_eq_add_neg, P.trajectory_def]
      rw [heq]
      exact ((differentiableAt_discreteControlCost P u hf hg).hasFDerivAt.const_mul c).fun_sub
        (hasFDerivAt_compFun (hasStrictFDerivAt_trajectory_horizon P u hf).hasFDerivAt
          (hasFDerivAt_inner_left pN _))
    exact h1.unique h2
  refine ⟨p, by simp [p, q, Dynamics.discreteAdjoint_self], fun k ↦ ?_⟩
  have hx_succ : x (k.1 + 1) = P.dynamics (x k.1) (u k) := by
    simp only [x, P.trajectory_succ, Dynamics.extendFinControl_apply_of_lt u k.2]
  have hrec := Dynamics.discreteAdjoint_lt (fun t ↦ c • gx t) fx
    (-(InnerProductSpace.toDual ℝ _ pN)) k.2
  change q k.1 = c • gx k.1 + (q (k.1 + 1)).comp (fx k.1) at hrec
  rw [hq_eq k.1, hq_eq (k.1 + 1)] at hrec
  have hgrad_x : p k.1 =
      ∇ (fun y ↦ discreteHam P.dynamics (fun a b ↦ c * P.cost a b) (p (k.1 + 1)) y (u k))
        (x k.1) := by
    refine (gradient_eq_of_hasFDerivAt_toDual ?_).symm
    have heq : (fun y ↦ discreteHam P.dynamics (fun a b ↦ c * P.cost a b) (p (k.1 + 1)) y (u k)) =
        fun y ↦ ⟪p (k.1 + 1), P.dynamics y (u k)⟫_ℝ - c * P.cost y (u k) :=
      funext fun y ↦ discreteHam_apply _ _ _ _ _
    rw [heq]
    have h1 := hasFDerivAt_compFun (hasFDerivAt_fst_partial ((hf k).differentiableAt one_ne_zero))
      (hasFDerivAt_inner_left (p (k.1 + 1)) _)
    exact hasFDerivAt_congr_fderiv (h1.fun_sub ((hasFDerivAt_fst_partial (hg k)).const_mul c)) <| by
      ext y; have hy := congr_arg (fun φ : StrongDual ℝ _ ↦ φ y) hrec
      simp only [neg_apply, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, gx, fx, uExt, Dynamics.extendFinControl_apply_of_lt u k.2] at hy ⊢; linarith
  have hgrad_u : ∇ (fun v ↦ augmentedDiscreteHam P.dynamics (fun a b ↦ c * P.cost a b) P.constraint
      (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 := by
    refine gradient_eq_zero_of_hasFDerivAt_zero ?_
    have heq : (fun v ↦ augmentedDiscreteHam P.dynamics (fun a b ↦ c * P.cost a b) P.constraint
        (p (k.1 + 1)) (x k.1) v (σ k)) =
        fun v ↦ ⟪p (k.1 + 1), P.dynamics (x k.1) v⟫_ℝ - c * P.cost (x k.1) v +
          ⟪σ k, P.constraint v⟫_ℝ := funext fun v ↦ augmentedDiscreteHam_apply _ _ _ _ _ _ _
    rw [heq]
    have h1 := hasFDerivAt_compFun (hasFDerivAt_snd_partial ((hf k).differentiableAt one_ne_zero))
      (hasFDerivAt_inner_left (p (k.1 + 1)) _)
    have h2 := (hasFDerivAt_snd_partial (hg k)).const_mul c
    have h3 := hasFDerivAt_compFun (hh k).hasFDerivAt (hasFDerivAt_inner_left (σ k) _)
    exact hasFDerivAt_congr_fderiv ((h1.fun_sub h2).fun_add h3) <| by
      ext v; have hDδ := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (Pi.single k v)) hD_eq
      have hsum_q : ∑ j : Fin P.horizon,
          (c • gu j.1 + (q (j.1 + 1)).comp (fu j.1)) ((Pi.single k v : Fin P.horizon → _) j) =
          (c • gu k.1 + (q (k.1 + 1)).comp (fu k.1)) v := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul] at hDδ
      rw [hsum_q, hq_eq (k.1 + 1)] at hDδ; have hst := hstat k v
      simp only [zero_apply, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        gu, fu, uExt, Dynamics.extendFinControl_apply_of_lt u k.2] at hDδ ⊢; linarith
  exact ⟨by rw [gradient_discreteHam_costate, hx_succ], hx_succ, hgrad_x, hgrad_u,
    ((P.isFeasible_iff u).mp hfeas).1 k⟩

/-- Combined linearized constraint map `δu ↦ (k ↦ Dh(u_k)(δu_k), δx_N)` at a control sequence `u`
for `DiscreteControlProblem`. Surjectivity of this map is the exact LICQ regularity condition. -/
def discreteLinearizedConstraint {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    (Fin P.horizon → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin P.horizon → EuclideanSpace ℝ (Fin l)) × EuclideanSpace ℝ (Fin n) :=
  let uExt := Dynamics.extendFinControl u; let x := P.trajectory uExt
  let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
  let fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t) v) (uExt t)
  (ContinuousLinearMap.pi fun k : Fin P.horizon ↦
    (fderiv ℝ P.constraint (u k)).comp (ContinuousLinearMap.proj (R := ℝ) k)).prod
    (Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon)

/-- Definitional unfolding of `discreteLinearizedConstraint`. -/
theorem discreteLinearizedConstraint_def {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    discreteLinearizedConstraint P u =
      let uExt := Dynamics.extendFinControl u; let x := P.trajectory uExt
      let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
      let fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t) v) (uExt t)
      (ContinuousLinearMap.pi fun k : Fin P.horizon ↦
        (fderiv ℝ P.constraint (u k)).comp (ContinuousLinearMap.proj (R := ℝ) k)).prod
        (Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon) := by rfl

/-- Pointwise evaluation of `discreteLinearizedConstraint`. -/
@[simp]
lemma discreteLinearizedConstraint_apply {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u δu : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    discreteLinearizedConstraint P u δu =
      (fun k ↦ fderiv ℝ P.constraint (u k) (δu k),
        Dynamics.stateRolloutFDeriv
          (fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (Dynamics.extendFinControl u t))
            (P.trajectory (Dynamics.extendFinControl u) t))
          (fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
            (Dynamics.extendFinControl u t))
          P.horizon P.horizon δu) := by rfl

/-- **Fritz John Discrete Maximum Principle** (unconditional version of Proposition `gendiscprop`,
L150–L223): for any local minimizer `u` of `discreteControlCost P` on `{w | P.IsFeasible w}` with
`C¹` dynamics, running cost, and control constraint, there exist multipliers `(lam₀, p, σ)` with
`(lam₀, p P.horizon, σ) ≠ 0` satisfying the adjoint, state, and control stationarity equations with
abnormal-scaled cost `lam₀ * P.cost`. -/
theorem discrete_optimal_control_fritz_john {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hfeas : P.IsFeasible u)
    (hmin : IsLocalMinOn (discreteControlCost P) {w | P.IsFeasible w} u)
    (hf : ∀ k : Fin P.horizon,
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.dynamics q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hg : ∀ k : Fin P.horizon,
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.cost q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hh : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 P.constraint (u k)) :
    let x := P.trajectory (Dynamics.extendFinControl u)
    ∃ (lam₀ : ℝ) (p : ℕ → EuclideanSpace ℝ (Fin n)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin l)),
      (lam₀, p P.horizon, σ) ≠ 0 ∧
      ∀ k : Fin P.horizon,
        x (k.1 + 1) =
          ∇ (fun y ↦ discreteHam P.dynamics (fun a b ↦ lam₀ * P.cost a b) y (x k.1) (u k))
            (p (k.1 + 1)) ∧
        x (k.1 + 1) = P.dynamics (x k.1) (u k) ∧
        p k.1 =
          ∇ (fun y ↦ discreteHam P.dynamics (fun a b ↦ lam₀ * P.cost a b) (p (k.1 + 1)) y (u k))
            (x k.1) ∧
        ∇ (fun v ↦ augmentedDiscreteHam P.dynamics (fun a b ↦ lam₀ * P.cost a b) P.constraint
          (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧ P.constraint (u k) = 0 := by
  classical intro x
  let C : (Fin P.horizon → EuclideanSpace ℝ (Fin m)) →
      (Fin P.horizon → EuclideanSpace ℝ (Fin l)) × EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (fun k ↦ P.constraint (w k), P.trajectory (Dynamics.extendFinControl w) P.horizon)
  have hfeas_eq : {w | P.IsFeasible w} = {w | C w = C u} := by
    ext w; change P.IsFeasible w ↔ C w = C u; rw [P.isFeasible_iff]
    have hu_f := (P.isFeasible_iff u).mp hfeas
    simp only [C, Prod.mk.injEq, funext_iff, Dynamics.extendFinControl_def] at *
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ by rw [h1 k, hu_f.1 k], by rw [h2, hu_f.2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ by rw [h1 k, hu_f.1 k], by rw [h2, hu_f.2]⟩⟩
  have hC_s : HasStrictFDerivAt C (discreteLinearizedConstraint P u) u :=
    (hasStrictFDerivAt_pi.2 fun k : Fin P.horizon ↦
      ((hh k).hasStrictFDerivAt_fderiv one_ne_zero).comp u
        (ctrlProj P.horizon m k).hasStrictFDerivAt).prodMk
      (hasStrictFDerivAt_trajectory_horizon P u hf)
  have hextr : IsLocalExtrOn (discreteControlCost P) {w | C w = C u} u := hfeas_eq ▸ Or.inl hmin
  obtain ⟨Λ, lam₀, hΛ_ne, hΛ_eq⟩ := hextr.exists_linear_map_of_hasStrictFDerivAt hC_s
    (hasStrictFDerivAt_discreteControlCost P u hf hg)
  let pN : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ -Λ (0, EuclideanSpace.single i (1 : ℝ))
  let σ : Fin P.horizon → EuclideanSpace ℝ (Fin l) := fun k ↦
    WithLp.toLp 2 fun j ↦ -Λ (Pi.single k (EuclideanSpace.single j (1 : ℝ)), 0)
  have hΛ_repr : ∀ (c : Fin P.horizon → EuclideanSpace ℝ (Fin l)) (y : EuclideanSpace ℝ (Fin n)),
      Λ (c, y) = -(∑ k : Fin P.horizon, ⟪σ k, c k⟫_ℝ) - ⟪pN, y⟫_ℝ := fun c y ↦ by
    have hsplit : (c, y) =
        (∑ k : Fin P.horizon, ∑ j : Fin l,
          c k j • (Pi.single k (EuclideanSpace.single j (1 : ℝ)), (0 : _))) +
        ∑ i : Fin n, y i • ((0 : _), EuclideanSpace.single i (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
          add_zero]; ext k r; simp [Finset.sum_apply, Pi.single_apply]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
          zero_add]; ext j; simp [Pi.single_apply]
    rw [hsplit, map_add, map_sum, map_sum]; simp only [map_sum, map_smul, smul_eq_mul]
    have h1 : ∀ k : Fin P.horizon, ∑ j : Fin l,
        c k j * Λ (Pi.single k (EuclideanSpace.single j 1), 0) = -⟪σ k, c k⟫_ℝ := fun k ↦ by
      rw [← sum_mul_proj_eq_inner, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : Fin n, y i * Λ (0, EuclideanSpace.single i 1) = -⟪pN, y⟫_ℝ := by
      rw [← sum_mul_proj_eq_inner, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h1, h2, Finset.sum_neg_distrib]; ring
  obtain ⟨p, hpN, hext⟩ := discreteControl_extremal_of_dual_stationarity P u lam₀ pN σ hfeas hf
    (fun k ↦ (hg k).differentiableAt one_ne_zero) (fun k ↦ (hh k).differentiableAt one_ne_zero)
    fun k v ↦ by
      have hΛδ := hΛ_eq (Pi.single k v); rw [discreteLinearizedConstraint_apply, hΛ_repr] at hΛδ
      have hsum_σ : ∑ j : Fin P.horizon,
          ⟪σ j, fderiv ℝ P.constraint (u j) ((Pi.single k v : Fin P.horizon → _) j)⟫_ℝ =
          ⟪σ k, fderiv ℝ P.constraint (u k) v⟫_ℝ := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
      rw [hsum_σ, smul_eq_mul] at hΛδ; linarith
  refine ⟨lam₀, p, σ, fun hz ↦ ?_, hext⟩
  have hlam₀ : lam₀ = 0 := congr_arg Prod.fst hz
  have hpN0 : pN = 0 := hpN ▸ congr_arg (fun z ↦ z.2.1) hz
  have hσ0 : σ = 0 := congr_arg (fun z ↦ z.2.2) hz
  exact hΛ_ne (Prod.ext (LinearMap.ext fun ⟨c, y⟩ ↦ by rw [hΛ_repr, hpN0, hσ0]; simp) hlam₀)

/-- **Normal Discrete Maximum Principle** (Proposition `gendiscprop`, L150–L223, repaired with
joint LICQ regularity `Function.Surjective (discreteLinearizedConstraint P u)`, exact index
range `k : Fin P.horizon`, and time-varying `σ : Fin P.horizon → ℝˡ`; see `## Formalization Notes`
in `Papers/arxiv_2404_06556/README.md`): every regular local minimizer `u` of
`DiscreteControlProblem` admits costate and control multipliers `(p, σ)` satisfying the discrete
Hamiltonian extremal equations. -/
theorem discrete_optimal_control_extremal {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) (hfeas : P.IsFeasible u)
    (hmin : IsLocalMinOn (discreteControlCost P) {w | P.IsFeasible w} u)
    (hf : ∀ k : Fin P.horizon,
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.dynamics q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hg : ∀ k : Fin P.horizon,
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.cost q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1, u k))
    (hh : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 P.constraint (u k))
    (hreg : Function.Surjective (discreteLinearizedConstraint P u)) :
    let x := P.trajectory (Dynamics.extendFinControl u)
    ∃ (p : ℕ → EuclideanSpace ℝ (Fin n)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin l)),
      ∀ k : Fin P.horizon,
        x (k.1 + 1) =
          ∇ (fun y ↦ discreteHam P.dynamics P.cost y (x k.1) (u k)) (p (k.1 + 1)) ∧
        x (k.1 + 1) = P.dynamics (x k.1) (u k) ∧
        p k.1 =
          ∇ (fun y ↦ discreteHam P.dynamics P.cost (p (k.1 + 1)) y (u k)) (x k.1) ∧
        ∇ (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
          (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧ P.constraint (u k) = 0 := by
  classical intro x; set uExt := Dynamics.extendFinControl u
  let fx := fun t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t)) (x t)
  let fu := fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t) v) (uExt t)
  let NLP : Optimization.NonlinearProgram
      (Fin P.horizon → EuclideanSpace ℝ (Fin m)) ((Fin P.horizon × Fin l) ⊕ Fin n) Empty :=
    { obj := discreteControlCost P, ineqCon := Empty.elim, eqCon := fun idx w ↦ match idx with
        | Sum.inl (k, j) => P.constraint (w k) j
        | Sum.inr i => (P.trajectory (Dynamics.extendFinControl w) P.horizon - P.xN) i }
  have hfeas_set : NLP.feasibleSet = {w | P.IsFeasible w} := by
    ext w; change NLP.IsFeasible w ↔ P.IsFeasible w; rw [NLP.isFeasible_iff, P.isFeasible_iff]
    refine ⟨fun ⟨heq, _⟩ ↦ ⟨fun k ↦ PiLp.ext fun j ↦ heq (Sum.inl (k, j)), PiLp.ext fun i ↦ by
        simpa [NLP, sub_eq_zero, Dynamics.extendFinControl_def] using heq (Sum.inr i)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun idx ↦ ?_, fun e ↦ e.elim⟩⟩
    rcases idx with ⟨k, j⟩ | i
    · simp [NLP, h1 k]
    · simp [NLP, Dynamics.extendFinControl_def, h2]
  have hEq_s : ∀ idx : (Fin P.horizon × Fin l) ⊕ Fin n,
      HasStrictFDerivAt (NLP.eqCon idx)
        (match idx with
        | Sum.inl (k, j) =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ P.constraint (u k))).comp
            (ctrlProj P.horizon m k)
        | Sum.inr i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon)) u := by
    rintro (⟨k, j⟩ | i)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt.comp u <|
        ((hh k).hasStrictFDerivAt_fderiv one_ne_zero).comp u
          (ctrlProj P.horizon m k).hasStrictFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasStrictFDerivAt.comp u
        ((hasStrictFDerivAt_trajectory_horizon P u hf).sub_const P.xN)
  have hEq_fd : ∀ idx, fderiv ℝ (NLP.eqCon idx) u = _ := fun idx ↦ (hEq_s idx).hasFDerivAt.fderiv
  have hLICQ : NLP.HasLICQ u := by
    rw [NLP.hasLICQ_iff_forall_sum_eq_zero u]; intro μ _ _ hsum
    refine ⟨funext fun idx ↦ ?_, funext fun e ↦ e.elim⟩
    obtain ⟨δu, hδu⟩ := hreg (fun k ↦ WithLp.toLp 2 (fun j ↦ μ (Sum.inl (k, j))),
      WithLp.toLp 2 (fun i ↦ μ (Sum.inr i)))
    have hδ1 : ∀ k, fderiv ℝ P.constraint (u k) (δu k) =
        WithLp.toLp 2 (fun j ↦ μ (Sum.inl (k, j))) := fun k ↦ congr_fun (congr_arg Prod.fst hδu) k
    have hδ2 : Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon δu =
        WithLp.toLp 2 (fun i ↦ μ (Sum.inr i)) := congr_arg Prod.snd hδu
    have heval := congr_arg (fun φ : StrongDual ℝ _ ↦ φ δu) hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fintype.sum_sum_type,
      Fintype.sum_prod_type, FunLike.coe_sum, FunLike.coe_add, Finset.sum_apply, Pi.add_apply,
      smul_apply, zero_apply, smul_eq_mul, hEq_fd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hδ1, hδ2, proj_toLp, ← sq] at heval
    have h1 : 0 ≤ ∑ k : Fin P.horizon, ∑ j : Fin l, μ (Sum.inl (k, j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin n, μ (Sum.inr i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hzero := (add_eq_zero_iff_of_nonneg h1 h2).mp heval
    rcases idx with ⟨k, j⟩ | i
    · have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.1 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hk j (Finset.mem_univ j))
    · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hzero.2 i (Finset.mem_univ i))
  obtain ⟨μ, _, hkkt⟩ := NLP.exists_isKKTPoint_of_isLocalMinOn_hasLICQ
    (by rw [← NLP.mem_feasibleSet_iff, hfeas_set]; exact hfeas) (by rwa [hfeas_set])
    (differentiableAt_discreteControlCost P u hf hg)
    (fun idx ↦ by rw [hEq_fd idx]; exact hEq_s idx) (fun e ↦ e.elim) hLICQ
  let σ : Fin P.horizon → EuclideanSpace ℝ (Fin l) :=
    fun k ↦ WithLp.toLp 2 (fun j ↦ μ (Sum.inl (k, j)))
  let pN : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ μ (Sum.inr i))
  have hstat := hkkt.stationarity
  simp only [NLP, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
  obtain ⟨p, _, hext⟩ := discreteControl_extremal_of_dual_stationarity P u 1 pN σ hfeas hf hg
    (fun k ↦ (hh k).differentiableAt one_ne_zero) fun k v ↦ by
      have hstat_δ := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (Pi.single k v)) hstat
      simp only [sub_apply, zero_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply, smul_apply,
        smul_eq_mul] at hstat_δ
      have hsum_1 : ∑ j : Fin P.horizon, ∑ r : Fin l,
          μ (Sum.inl (j, r)) * fderiv ℝ (NLP.eqCon (Sum.inl (j, r))) u (Pi.single k v) =
          ⟪σ k, fderiv ℝ P.constraint (u k) v⟫_ℝ := by
        rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hEq_fd, Pi.single_eq_of_ne hjk])
          (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp only [hEq_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          PiLp.proj_apply, Pi.single_eq_same, sum_mul_proj_eq_inner, σ]
      have hsum_2 : ∑ i : Fin n,
          μ (Sum.inr i) * fderiv ℝ (NLP.eqCon (Sum.inr i)) u (Pi.single k v) =
          ⟪pN, Dynamics.stateRolloutFDeriv fx fu P.horizon P.horizon (Pi.single k v)⟫_ℝ := by
        simp only [hEq_fd, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          sum_mul_proj_eq_inner, pN]
      rw [hsum_1, hsum_2] at hstat_δ; rw [one_mul]; linarith
  refine ⟨p, σ, fun k ↦ ?_⟩; simpa only [show (fun a b ↦ (1 : ℝ) * P.cost a b) = P.cost from
    funext fun _ ↦ funext fun _ ↦ one_mul _] using hext k

end DiscreteMaximumPrinciple

/-! ### 2. Reduced Hamiltonian, Corollary `C:8.3`, and Symplecticity `eq8.13` -/

section ReducedHamiltonianAndSymplectic

section ReducedDefs
variable {n m l : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l))
  (uStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (σStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l))

/-- Reduced discrete Hamiltonian `H̃(p, x) = Ĥ(p, x, u*(p, x), σ*(p, x))` obtained by eliminating
the optimal control `u*(p, x)` and control multiplier `σ*(p, x)` from `augmentedDiscreteHam`. -/
def reducedDiscreteHam (p x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  augmentedDiscreteHam f g h p x (uStar p x) (σStar p x)

/-- Definitional unfolding of `reducedDiscreteHam`. -/
theorem reducedDiscreteHam_def :
    reducedDiscreteHam f g h uStar σStar =
      fun p x ↦ augmentedDiscreteHam f g h p x (uStar p x) (σStar p x) := by rfl

/-- Pointwise evaluation of `reducedDiscreteHam`. -/
@[simp]
lemma reducedDiscreteHam_apply (p x : EuclideanSpace ℝ (Fin n)) :
    reducedDiscreteHam f g h uStar σStar p x =
      augmentedDiscreteHam f g h p x (uStar p x) (σStar p x) := by rfl

end ReducedDefs

/-- **Envelope theorem for the reduced discrete Hamiltonian**: at any `(p, x)` where
`uStar p x` and `σStar p x` satisfy the control stationarity and constraint equations, the partial
`x`- and `p`-gradients of `reducedDiscreteHam` equal the partial gradients of `discreteHam` held at
fixed `u = uStar p x`. -/
theorem discrete_extremal_envelope {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)}
    {uStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {σStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {p x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f q.1 q.2) (x, uStar p x))
    (hg : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      g q.1 q.2) (x, uStar p x))
    (hh : DifferentiableAt ℝ h (uStar p x))
    (hu : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      uStar q.1 q.2) (p, x))
    (hσ : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      σStar q.1 q.2) (p, x))
    (hstat : ∇ (fun v ↦ augmentedDiscreteHam f g h p x v (σStar p x)) (uStar p x) = 0)
    (hcon : h (uStar p x) = 0) :
    ∇ (fun y ↦ reducedDiscreteHam f g h uStar σStar p y) x =
      ∇ (fun y ↦ discreteHam f g p y (uStar p x)) x ∧
    ∇ (fun q ↦ reducedDiscreteHam f g h uStar σStar q x) p =
      ∇ (fun q ↦ discreteHam f g q x (uStar p x)) p ∧
    ∇ (fun q ↦ reducedDiscreteHam f g h uStar σStar q x) p = f x (uStar p x) := by
  let u₀ := uStar p x; let σ₀ := σStar p x
  let fx := fderiv ℝ (fun y ↦ f y u₀) x; let fu := fderiv ℝ (fun v ↦ f x v) u₀
  let gx := fderiv ℝ (fun y ↦ g y u₀) x; let gu := fderiv ℝ (fun v ↦ g x v) u₀
  let Du := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    uStar q.1 q.2) (p, x)
  have hstat_fd : (InnerProductSpace.toDual ℝ _ p).comp fu - gu +
      (InnerProductSpace.toDual ℝ _ σ₀).comp (fderiv ℝ h u₀) = 0 := by
    have hHu : HasFDerivAt (fun v ↦ augmentedDiscreteHam f g h p x v σ₀)
        ((InnerProductSpace.toDual ℝ _ p).comp fu - gu +
          (InnerProductSpace.toDual ℝ _ σ₀).comp (fderiv ℝ h u₀)) u₀ := by
      have heq : (fun v ↦ augmentedDiscreteHam f g h p x v σ₀) =
          fun v ↦ ⟪p, f x v⟫_ℝ - g x v + ⟪σ₀, h v⟫_ℝ :=
        funext fun v ↦ augmentedDiscreteHam_apply f g h p x v σ₀
      rw [heq]
      exact ((hasFDerivAt_compFun (hasFDerivAt_snd_partial hf) (hasFDerivAt_inner_left p _)).fun_sub
        (hasFDerivAt_snd_partial hg)).fun_add
        (hasFDerivAt_compFun hh.hasFDerivAt (hasFDerivAt_inner_left σ₀ _))
    rw [← hHu.fderiv]; exact fderiv_eq_zero_of_gradient_eq_zero hstat
  have hH_x : HasFDerivAt (fun y ↦ discreteHam f g p y u₀)
      ((InnerProductSpace.toDual ℝ _ p).comp fx - gx) x := by
    have heq : (fun y ↦ discreteHam f g p y u₀) = fun y ↦ ⟪p, f y u₀⟫_ℝ - g y u₀ :=
      funext fun y ↦ discreteHam_apply f g p y u₀
    rw [heq]
    exact (hasFDerivAt_compFun (hasFDerivAt_fst_partial hf) (hasFDerivAt_inner_left p _)).fun_sub
      (hasFDerivAt_fst_partial hg)
  have hred_fd : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        reducedDiscreteHam f g h uStar σStar q.1 q.2)
      ((InnerProductSpace.toDual ℝ _ (f x u₀)).coprod
        ((InnerProductSpace.toDual ℝ _ p).comp fx - gx)) (p, x) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        reducedDiscreteHam f g h uStar σStar q.1 q.2) =
        fun q ↦ ⟪q.1, f q.2 (uStar q.1 q.2)⟫_ℝ - g q.2 (uStar q.1 q.2) +
          ⟪σStar q.1 q.2, h (uStar q.1 q.2)⟫_ℝ :=
      funext fun q ↦ by rw [reducedDiscreteHam_apply, augmentedDiscreteHam_apply]
    rw [heq]
    have hpair := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.prodMk hu.hasFDerivAt
    have hcomb := (((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.inner ℝ
        (hasFDerivAt_compFun hpair (hasFDerivAt_coprod_partials hf))).fun_sub
        (hasFDerivAt_compFun hpair (hasFDerivAt_coprod_partials hg))).fun_add
      (hσ.hasFDerivAt.inner ℝ (hasFDerivAt_compFun hu.hasFDerivAt hh.hasFDerivAt))
    exact hasFDerivAt_congr_fderiv hcomb <| ContinuousLinearMap.ext fun ⟨δp, δx⟩ ↦ by
      have hst := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (Du (δp, δx))) hstat_fd
      simp only [sub_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, inner_add_right,
        hcon, inner_zero_right, u₀, σ₀, fx, fu, gx, gu, Du] at hst ⊢
      rw [real_inner_comm δp (f x (uStar p x))]; linarith
  have hred_x : HasFDerivAt (fun y ↦ reducedDiscreteHam f g h uStar σStar p y)
      ((InnerProductSpace.toDual ℝ _ p).comp fx - gx) x :=
    hasFDerivAt_congr_fderiv (hred_fd.comp x (hasFDerivAt_mk_snd p x)) (by ext y; simp)
  have hred_p1 := hred_fd.comp p (hasFDerivAt_mk_fst p x)
  have hred_p : HasFDerivAt (fun q ↦ reducedDiscreteHam f g h uStar σStar q x)
      (InnerProductSpace.toDual ℝ _ (f x u₀)) p := hasFDerivAt_congr_fderiv hred_p1 (by ext q; simp)
  have hp_eq := gradient_eq_of_hasFDerivAt_toDual hred_p
  exact ⟨by rw [gradient, gradient, hred_x.fderiv, hH_x.fderiv],
    by rw [hp_eq, gradient_discreteHam_costate], hp_eq⟩

/-- **Linearized discrete extremal equations** (Corollary `C:8.3`, L241–L253): differentiating
`p_k = ∇_x H̃(p_{k+1}, x_k)` and `x_{k+1} = ∇_p H̃(p_{k+1}, x_k)` for a `C²` generating
Hamiltonian `H̃` along a differentiable advance map `Φ : (x_k, p_k) ↦ (x_{k+1}, p_{k+1})` yields
`dp_k = H̃_xx dx_k + H̃_xp dp_{k+1}` and `dx_{k+1} = H̃_px dx_k + H̃_pp dp_{k+1}`, together with
symmetry of `H̃_xx`, `H̃_pp` and adjointness `H̃_xp = (H̃_px)†` via Schwarz's theorem. -/
theorem discrete_extremal_linearized {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : ContDiffAt ℝ 2 H ((Φ z₀).2, z₀.1)) (hΦ : DifferentiableAt ℝ Φ z₀)
    (hEqP : ∀ᶠ z in 𝓝 z₀, z.2 = ∇ (fun y ↦ H ((Φ z).2, y)) z.1)
    (hEqX : ∀ᶠ z in 𝓝 z₀, (Φ z).1 = ∇ (fun q ↦ H (q, z.1)) (Φ z).2) :
    let pNext := (Φ z₀).2
    let xCur := z₀.1
    let Hxx := fderiv ℝ (fun y ↦ ∇ (fun y' ↦ H (pNext, y')) y) xCur
    let Hxp := fderiv ℝ (fun q ↦ ∇ (fun y' ↦ H (q, y')) xCur) pNext
    let Hpx := fderiv ℝ (fun y ↦ ∇ (fun q' ↦ H (q', y)) pNext) xCur
    let Hpp := fderiv ℝ (fun q ↦ ∇ (fun q' ↦ H (q', xCur)) q) pNext
    (∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      let dv := fderiv ℝ Φ z₀ v; v.2 = Hxx v.1 + Hxp dv.2 ∧ dv.1 = Hpx v.1 + Hpp dv.2) ∧
    (∀ a b, ⟪Hxx a, b⟫_ℝ = ⟪a, Hxx b⟫_ℝ) ∧
    (∀ a b, ⟪Hpp a, b⟫_ℝ = ⟪a, Hpp b⟫_ℝ) ∧
    (∀ a b, ⟪Hxp a, b⟫_ℝ = ⟪a, Hpx b⟫_ℝ) := by
  intro pNext xCur Hxx Hxp Hpx Hpp
  let V := EuclideanSpace ℝ (Fin n); let zH : V × V := (pNext, xCur)
  let πP : StrongDual ℝ (V × V) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ V (V × V) ℝ).flip (ContinuousLinearMap.inl ℝ V V))
  let πX : StrongDual ℝ (V × V) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ V (V × V) ℝ).flip (ContinuousLinearMap.inr ℝ V V))
  have hπP : ∀ (L : StrongDual ℝ (V × V)) (b : V), ⟪πP L, b⟫_ℝ = L (b, 0) := fun L b ↦ by
    change (InnerProductSpace.toDual ℝ V (πP L)) b = L (b, 0); simp [πP]
  have hπX : ∀ (L : StrongDual ℝ (V × V)) (b : V), ⟪πX L, b⟫_ℝ = L (0, b) := fun L b ↦ by
    change (InnerProductSpace.toDual ℝ V (πX L)) b = L (0, b); simp [πX]
  let gradP : V × V → V := fun q ↦ ∇ (fun q' ↦ H (q', q.2)) q.1
  let gradX : V × V → V := fun q ↦ ∇ (fun y' ↦ H (q.1, y')) q.2
  have hH_ev : ∀ᶠ q in 𝓝 zH, DifferentiableAt ℝ H q :=
    (hH.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt two_ne_zero
  have hgradP_ev : gradP =ᶠ[𝓝 zH] fun q ↦ πP (fderiv ℝ H q) := by
    filter_upwards [hH_ev] with q hq
    have hfd := hasFDerivAt_compFun (hasFDerivAt_mk_fst q.1 q.2) hq.hasFDerivAt
    change ∇ (fun q' : V ↦ H (q', q.2)) q.1 = πP (fderiv ℝ H q); rw [gradient, hfd.fderiv]; rfl
  have hgradX_ev : gradX =ᶠ[𝓝 zH] fun q ↦ πX (fderiv ℝ H q) := by
    filter_upwards [hH_ev] with q hq
    have hfd := hasFDerivAt_compFun (hasFDerivAt_mk_snd q.1 q.2) hq.hasFDerivAt
    change ∇ (fun y' : V ↦ H (q.1, y')) q.2 = πX (fderiv ℝ H q); rw [gradient, hfd.fderiv]; rfl
  have hDf : DifferentiableAt ℝ (fderiv ℝ H) zH :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let D2H := fderiv ℝ (fderiv ℝ H) zH
  have hgradP_fd : HasFDerivAt gradP (πP.comp D2H) zH :=
    (πP.hasFDerivAt.comp zH hDf.hasFDerivAt).congr_of_eventuallyEq hgradP_ev
  have hgradX_fd : HasFDerivAt gradX (πX.comp D2H) zH :=
    (πX.hasFDerivAt.comp zH hDf.hasFDerivAt).congr_of_eventuallyEq hgradX_ev
  have hHxx : Hxx = (πX.comp D2H).comp (ContinuousLinearMap.inr ℝ V V) :=
    (hasFDerivAt_compFun (hasFDerivAt_mk_snd pNext xCur) hgradX_fd).fderiv
  have hHxp : Hxp = (πX.comp D2H).comp (ContinuousLinearMap.inl ℝ V V) :=
    (hasFDerivAt_compFun (hasFDerivAt_mk_fst pNext xCur) hgradX_fd).fderiv
  have hHpx : Hpx = (πP.comp D2H).comp (ContinuousLinearMap.inr ℝ V V) :=
    (hasFDerivAt_compFun (hasFDerivAt_mk_snd pNext xCur) hgradP_fd).fderiv
  have hHpp : Hpp = (πP.comp D2H).comp (ContinuousLinearMap.inl ℝ V V) :=
    (hasFDerivAt_compFun (hasFDerivAt_mk_fst pNext xCur) hgradP_fd).fderiv
  have hsymm : IsSymmSndFDerivAt ℝ H zH := hH.isSymmSndFDerivAt (by simp)
  have hψ : HasFDerivAt (fun z : V × V ↦ ((Φ z).2, z.1))
      (((ContinuousLinearMap.snd ℝ V V).comp (fderiv ℝ Φ z₀)).prod
        (ContinuousLinearMap.fst ℝ V V)) z₀ :=
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp z₀ hΦ.hasFDerivAt).prodMk
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt
  have hlinP := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.unique
    ((hgradX_fd.comp z₀ hψ).congr_of_eventuallyEq (by filter_upwards [hEqP] with z hz; exact hz))
  have hlinX := ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp z₀ hΦ.hasFDerivAt).unique
    ((hgradP_fd.comp z₀ hψ).congr_of_eventuallyEq (by filter_upwards [hEqX] with z hz; exact hz))
  refine ⟨fun v ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hvP : v.2 = πX (D2H ((fderiv ℝ Φ z₀ v).2, v.1)) :=
      congr_arg (fun L : V × V →L[ℝ] V ↦ L v) hlinP
    have hvX : (fderiv ℝ Φ z₀ v).1 = πP (D2H ((fderiv ℝ Φ z₀ v).2, v.1)) :=
      congr_arg (fun L : V × V →L[ℝ] V ↦ L v) hlinX
    refine ⟨?_, ?_⟩
    · rw [hHxx, hHxp]; change v.2 = πX (D2H (0, v.1)) + πX (D2H ((fderiv ℝ Φ z₀ v).2, 0))
      rw [← map_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]; exact hvP
    · rw [hHpx, hHpp]
      change (fderiv ℝ Φ z₀ v).1 = πP (D2H (0, v.1)) + πP (D2H ((fderiv ℝ Φ z₀ v).2, 0))
      rw [← map_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]; exact hvX
  · rw [hHxx]; change ⟪πX (D2H (0, a)), b⟫_ℝ = ⟪a, πX (D2H (0, b))⟫_ℝ
    rw [hπX, real_inner_comm, hπX]; exact hsymm.eq (0, a) (0, b)
  · rw [hHpp]; change ⟪πP (D2H (a, 0)), b⟫_ℝ = ⟪a, πP (D2H (b, 0))⟫_ℝ
    rw [hπP, real_inner_comm, hπP]; exact hsymm.eq (a, 0) (b, 0)
  · rw [hHxp, hHpx]; change ⟪πX (D2H (a, 0)), b⟫_ℝ = ⟪a, πP (D2H (0, b))⟫_ℝ
    rw [hπX, real_inner_comm, hπP]; exact hsymm.eq (a, 0) (0, b)

/-- **Symplecticity of the discrete extremal advance map** (paper eq. `eq8.13`, L256–L267): any
differentiable advance map `Φ : (x_k, p_k) ↦ (x_{k+1}, p_{k+1})` solving the implicit
generating-Hamiltonian extremal equations preserves `TauCeti.stdSymplecticForm`. -/
theorem discrete_extremal_advance_symplectic {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hH : ContDiffAt ℝ 2 H ((Φ z₀).2, z₀.1)) (hΦ : DifferentiableAt ℝ Φ z₀)
    (hEqP : ∀ᶠ z in 𝓝 z₀, z.2 = ∇ (fun y ↦ H ((Φ z).2, y)) z.1)
    (hEqX : ∀ᶠ z in 𝓝 z₀, (Φ z).1 = ∇ (fun q ↦ H (q, z.1)) (Φ z).2)
    (v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TauCeti.stdSymplecticForm (fderiv ℝ Φ z₀ v) (fderiv ℝ Φ z₀ w) =
      TauCeti.stdSymplecticForm v w := by
  obtain ⟨hlin, hxx, hpp, hxp⟩ := discrete_extremal_linearized hH hΦ hEqP hEqX
  obtain ⟨hv2, hdv1⟩ := hlin v; obtain ⟨hw2, hdw1⟩ := hlin w
  simp only [TauCeti.stdSymplecticForm_apply, hdv1, hdw1, hv2, hw2, inner_add_left, inner_add_right]
  have h1 := hxx v.1 w.1; have h2 := hpp (fderiv ℝ Φ z₀ v).2 (fderiv ℝ Φ z₀ w).2
  have h3 : ⟪fderiv ℝ (fun y ↦ ∇ (fun q' ↦ H (q', y)) (Φ z₀).2) z₀.1 v.1, (fderiv ℝ Φ z₀ w).2⟫_ℝ =
      ⟪v.1, fderiv ℝ (fun q ↦ ∇ (fun y' ↦ H (q, y')) z₀.1) (Φ z₀).2 (fderiv ℝ Φ z₀ w).2⟫_ℝ := by
    rw [real_inner_comm, ← hxp, real_inner_comm]
  have h4 := hxp (fderiv ℝ Φ z₀ v).2 w.1; linarith

/-- **Symplecticity via the reduced discrete Hamiltonian**: combining `discrete_extremal_envelope`
with `discrete_extremal_advance_symplectic`, any differentiable advance map `Φ` solving the
constrained discrete extremal equations with smooth optimal control feedback `(uStar, σStar)`
preserves `TauCeti.stdSymplecticForm`. -/
theorem reducedDiscreteHam_advance_symplectic {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)}
    {uStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {σStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1))
    (hg : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      g q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1))
    (hh : ContDiffAt ℝ 2 h (uStar (Φ z₀).2 z₀.1))
    (hu : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      uStar q.1 q.2) ((Φ z₀).2, z₀.1))
    (hσ : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      σStar q.1 q.2) ((Φ z₀).2, z₀.1))
    (hstat : ∀ᶠ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 ((Φ z₀).2, z₀.1),
      ∇ (fun v ↦ augmentedDiscreteHam f g h q.1 q.2 v (σStar q.1 q.2)) (uStar q.1 q.2) = 0)
    (hcon : ∀ᶠ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 ((Φ z₀).2, z₀.1),
      h (uStar q.1 q.2) = 0)
    (hΦ : DifferentiableAt ℝ Φ z₀)
    (hEqP : ∀ᶠ z in 𝓝 z₀, z.2 = ∇ (fun y ↦ discreteHam f g (Φ z).2 y (uStar (Φ z).2 z.1)) z.1)
    (hEqX : ∀ᶠ z in 𝓝 z₀, (Φ z).1 = ∇ (fun q ↦ discreteHam f g q z.1 (uStar (Φ z).2 z.1)) (Φ z).2)
    (v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TauCeti.stdSymplecticForm (fderiv ℝ Φ z₀ v) (fderiv ℝ Φ z₀ w) =
      TauCeti.stdSymplecticForm v w := by
  let V := EuclideanSpace ℝ (Fin n)
  let Hred : V × V → ℝ := fun q ↦ reducedDiscreteHam f g h uStar σStar q.1 q.2
  let zH : V × V := ((Φ z₀).2, z₀.1)
  have hpair : ContDiffAt ℝ 2 (fun q : V × V ↦ (q.2, uStar q.1 q.2)) zH := contDiffAt_snd.prodMk hu
  have hHred : ContDiffAt ℝ 2 Hred zH := by
    have heq : Hred = fun q ↦ ⟪q.1, f q.2 (uStar q.1 q.2)⟫_ℝ - g q.2 (uStar q.1 q.2) +
        ⟪σStar q.1 q.2, h (uStar q.1 q.2)⟫_ℝ := funext fun q ↦ by simp [Hred]
    rw [heq]
    exact ((contDiffAt_fst.inner ℝ (hf.comp zH hpair)).sub (hg.comp zH hpair)).add
      (hσ.inner ℝ (hh.comp zH hu))
  have hψ_cont : ContinuousAt (fun z : V × V ↦ ((Φ z).2, z.1)) z₀ :=
    (continuousAt_snd.comp hΦ.continuousAt).prodMk continuousAt_fst
  have henv_ev : ∀ᶠ q : V × V in 𝓝 zH,
      ∇ (fun y ↦ Hred (q.1, y)) q.2 = ∇ (fun y ↦ discreteHam f g q.1 y (uStar q.1 q.2)) q.2 ∧
      ∇ (fun q' ↦ Hred (q', q.2)) q.1 =
        ∇ (fun q' ↦ discreteHam f g q' q.2 (uStar q.1 q.2)) q.1 := by
    filter_upwards [hpair.continuousAt.tendsto.eventually (hf.eventually (by simp)),
      hpair.continuousAt.tendsto.eventually (hg.eventually (by simp)),
      hu.continuousAt.tendsto.eventually (hh.eventually (by simp)),
      hu.eventually (by simp), hσ.eventually (by simp), hstat, hcon] with
      q hfq hgq hhq huq hσq hsq hcq
    have henv := discrete_extremal_envelope (hfq.differentiableAt two_ne_zero)
      (hgq.differentiableAt two_ne_zero) (hhq.differentiableAt two_ne_zero)
      (huq.differentiableAt two_ne_zero) (hσq.differentiableAt two_ne_zero) hsq hcq
    exact ⟨henv.1, henv.2.1⟩
  refine discrete_extremal_advance_symplectic hHred hΦ ?_ ?_ v w
  · filter_upwards [hEqP, hψ_cont.tendsto.eventually henv_ev] with z hz henv; rw [henv.1]; exact hz
  · filter_upwards [hEqX, hψ_cont.tendsto.eventually henv_ev] with z hz henv; rw [henv.2]; exact hz

end ReducedHamiltonianAndSymplectic

/-! ### 3. Non-Vacuity Witnesses and Statement Discrepancy Counterexamples -/

section WitnessesAndCounterexamples

/-- **Positive intended-domain non-vacuity witness** for `discrete_optimal_control_extremal`:
a 2-step problem (`N = 2, n = 2, m = 3, l = 1`) with linear dynamics, nonnegative quadratic cost,
linear submersion constraint, 2-dimensional affine feasible set, unique global minimizer `u`,
surjective `discreteLinearizedConstraint P u`, and nontrivial nonzero multipliers `(p, σ)`. -/
theorem discrete_optimal_control_witness :
    ∃ (P : DiscreteControlProblem 2 3 1) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 3)),
      P.horizon = 2 ∧ (∀ x v, 0 ≤ P.cost x v) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦
        P.dynamics q.1 q.2) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.constraint ∧ P.IsFeasible u ∧
      IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u ∧
      (∃ uAlt, P.IsFeasible uAlt ∧ discreteControlCost P u < discreteControlCost P uAlt) ∧
      Function.Surjective (discreteLinearizedConstraint P u) ∧
      ∃ (p : ℕ → EuclideanSpace ℝ (Fin 2)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin 1)),
        let x := P.trajectory (Dynamics.extendFinControl u)
        p P.horizon ≠ 0 ∧
        (∀ k : Fin P.horizon,
          x (k.1 + 1) =
            ∇ (fun y ↦ discreteHam P.dynamics P.cost y (x k.1) (u k)) (p (k.1 + 1)) ∧
          x (k.1 + 1) = P.dynamics (x k.1) (u k) ∧
          p k.1 =
            ∇ (fun y ↦ discreteHam P.dynamics P.cost (p (k.1 + 1)) y (u k)) (x k.1) ∧
          ∇ (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
            (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧
          P.constraint (u k) = 0) := by
  let proj3 : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ proj3 ⟨i.1, by omega⟩)
  let Hlin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ proj3 0 - proj3 2)
  let P : DiscreteControlProblem 2 3 1 :=
    { horizon := 2, horizon_pos := by omega, x₀ := 0, xN := WithLp.toLp 2 ![2, 2],
      dynamics := fun x v ↦ x + B v, cost := fun _ v ↦ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2,
      constraint := fun v ↦ Hlin v }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 1, 1]
  have hB : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 2), B v i = v ⟨i.1, by omega⟩ := fun _ _ ↦ rfl
  have hH : ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 1), Hlin v j = v 0 - v 2 := fun _ _ ↦ rfl
  have htraj2 : ∀ (w : Fin P.horizon → EuclideanSpace ℝ (Fin 3)),
      P.trajectory (Dynamics.extendFinControl w) 2 = B (w 0) + B (w 1) := fun w ↦ by
    simp [P, Dynamics.extendFinControl_apply_of_lt]
  have hfeas_u : P.IsFeasible u := by
    rw [P.isFeasible_iff]; refine ⟨fun _ ↦ PiLp.ext fun _ ↦ by simp [P, hH, u], ?_⟩
    rw [← Dynamics.extendFinControl_def u]; change P.trajectory (Dynamics.extendFinControl u) 2 = _
    rw [htraj2]; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [P, hB, u] <;> norm_num
  have hmin_u : IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u := by
    intro w hw; change P.IsFeasible w at hw; rw [P.isFeasible_iff] at hw
    have hc0 : w 0 0 = w 0 2 := sub_eq_zero.mp (by simpa [P, hH] using congr_arg (· 0) (hw.1 0))
    have hc1 : w 1 0 = w 1 2 := sub_eq_zero.mp (by simpa [P, hH] using congr_arg (· 0) (hw.1 1))
    have htw : B (w 0) + B (w 1) = P.xN := by
      rw [← htraj2 w]; simpa only [← Dynamics.extendFinControl_def w] using hw.2
    have hx0 : w 0 0 + w 1 0 = 2 := by simpa [P, hB] using congr_arg (· 0) htw
    have hx1 : w 0 1 + w 1 1 = 2 := by simpa [P, hB] using congr_arg (· 1) htw
    simp only [discreteControlCost_apply, Fin.sum_univ_two, P, u]; norm_num
    nlinarith [sq_nonneg (w 0 0 - 1), sq_nonneg (w 0 1 - 1)]
  have halt : ∃ uAlt, P.IsFeasible uAlt ∧ discreteControlCost P u < discreteControlCost P uAlt := by
    let uAlt : Fin P.horizon → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k.1 = 0 then 0 else WithLp.toLp 2 ![2, 2, 2]
    refine ⟨uAlt, ?_, by
      simp only [discreteControlCost_apply, Fin.sum_univ_two, P, u, uAlt]; norm_num⟩
    rw [P.isFeasible_iff]; refine ⟨fun k ↦ PiLp.ext fun _ ↦ by
      fin_cases k <;> simp [P, hH, uAlt], ?_⟩
    rw [← Dynamics.extendFinControl_def uAlt]
    change P.trajectory (Dynamics.extendFinControl uAlt) 2 = P.xN
    rw [htraj2]; refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [P, hB, uAlt]
  have hfd_dyn : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.dynamics q.1 q.2) :=
    contDiff_fst.add (B.contDiff.comp contDiff_snd)
  have hfd_cost : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.cost q.1 q.2) :=
    (((proj3 0).contDiff.comp contDiff_snd).pow 2 |>.add
      (((proj3 1).contDiff.comp contDiff_snd).pow 2)).add
      (((proj3 2).contDiff.comp contDiff_snd).pow 2)
  have hreg : Function.Surjective (discreteLinearizedConstraint P u) := by
    rintro ⟨r, y⟩; let δu : Fin P.horizon → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k.1 = 0 then WithLp.toLp 2 ![y 0, y 1, y 0 - r 0 0]
        else WithLp.toLp 2 ![0, 0, -(r 1 0)]
    refine ⟨δu, ?_⟩
    have hfx : ∀ t, fderiv ℝ (fun z ↦ P.dynamics z (Dynamics.extendFinControl u t))
        (P.trajectory (Dynamics.extendFinControl u) t) = ContinuousLinearMap.id ℝ _ :=
      fun _ ↦ ((hasFDerivAt_id _).add_const _).fderiv
    have hfu : ∀ t, fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
        (Dynamics.extendFinControl u t) = B := fun _ ↦ (B.hasFDerivAt.const_add _).fderiv
    have hcon : ∀ k, fderiv ℝ P.constraint (u k) = Hlin := fun _ ↦ Hlin.hasFDerivAt.fderiv
    rw [discreteLinearizedConstraint_apply]; refine Prod.ext (funext fun k ↦ PiLp.ext fun j ↦ by
      change (fderiv ℝ P.constraint (u k) (δu k)) j = r k j; rw [hcon k, hH]
      fin_cases k <;> fin_cases j <;> simp [δu]) (PiLp.ext fun i ↦ ?_)
    have hroll : Dynamics.stateRolloutFDeriv
        (fun t ↦ fderiv ℝ (fun z ↦ P.dynamics z (Dynamics.extendFinControl u t))
          (P.trajectory (Dynamics.extendFinControl u) t))
        (fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
          (Dynamics.extendFinControl u t)) P.horizon P.horizon δu = B (δu 0) + B (δu 1) := by
      change Dynamics.stateRolloutFDeriv _ _ 2 2 δu = B (δu 0) + B (δu 1)
      simp [hfx, hfu, Dynamics.stateRolloutFDeriv_succ_of_lt, Dynamics.stateRolloutFDeriv_zero]
    rw [hroll]; fin_cases i <;> simp [hB, δu]
  obtain ⟨p, σ, hext⟩ := discrete_optimal_control_extremal P u hfeas_u hmin_u.isLocalMinOn
    (fun _ ↦ hfd_dyn.contDiffAt.of_le le_top)
    (fun _ ↦ (hfd_cost.contDiffAt.of_le (m := 1) le_top).differentiableAt one_ne_zero)
    (fun _ ↦ Hlin.contDiff.contDiffAt.of_le le_top) hreg
  have hp2_ne : p P.horizon ≠ 0 := by
    intro hp0; let k1 : Fin P.horizon := ⟨1, show 1 < 2 by omega⟩
    have hH1 : HasFDerivAt (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
        (p 2) (P.trajectory (Dynamics.extendFinControl u) 1) v (σ k1))
        ((InnerProductSpace.toDual ℝ _ (p 2)).comp B -
          ((2 : ℝ) • proj3 0 + (2 : ℝ) • proj3 1 + (2 : ℝ) • proj3 2) +
          (InnerProductSpace.toDual ℝ _ (σ k1)).comp Hlin) (u k1) := by
      have heq : (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
          (p 2) (P.trajectory (Dynamics.extendFinControl u) 1) v (σ k1)) =
          fun v ↦ ⟪p 2, P.trajectory (Dynamics.extendFinControl u) 1 + B v⟫_ℝ -
            ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) + ⟪σ k1, Hlin v⟫_ℝ :=
        funext fun v ↦ augmentedDiscreteHam_apply _ _ _ _ _ _ _; rw [heq]
      have hsq : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v i) ^ 2)
          ((2 : ℝ) • proj3 i) (u k1) := fun i ↦ by
        have := (proj3 i).hasFDerivAt.pow (x := u k1) 2
        fin_cases i <;> simpa [proj3, u, smul_smul] using this
      exact ((hasFDerivAt_compFun (B.hasFDerivAt.const_add _)
          (hasFDerivAt_inner_left (p 2) _)).fun_sub
          (((hsq 0).fun_add (hsq 1)).fun_add (hsq 2))).fun_add
        (hasFDerivAt_compFun Hlin.hasFDerivAt (hasFDerivAt_inner_left (σ k1) _))
    have hzero := fderiv_eq_zero_of_gradient_eq_zero (hext k1).2.2.2.1; rw [hH1.fderiv] at hzero
    have he1 := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (WithLp.toLp 2 ![0, 1, 0])) hzero
    have hH0 : Hlin (WithLp.toLp 2 ![0, 1, 0]) = 0 := PiLp.ext fun _ ↦ by simp [hH]
    change p 2 = 0 at hp0; simp [hp0, hH0, proj3] at he1
  exact ⟨P, u, rfl, fun _ _ ↦ by positivity, hfd_dyn, hfd_cost, Hlin.contDiff, hfeas_u, hmin_u,
    halt, hreg, p, σ, hp2_ne, hext⟩

/-- **Positive intended-domain non-vacuity witness** for `reducedDiscreteHam_advance_symplectic`:
for `n = 1, m = 1, l = 0`, `f(x, u) = x + u`, `g(x, u) = (1 / 2) * u₀²`, `h = 0`,
`u*(p, x) = p`, `σ* = 0`, `Φ(x, p) = (x + p, p)`, and `z₀ = (1, 1)`, all ten hypotheses of
`reducedDiscreteHam_advance_symplectic` hold jointly with `u*(Φ z₀).2 z₀.1 ≠ 0`, `Φ z₀ ≠ z₀`,
and symplectic preservation on nontrivial tangent vectors. -/
theorem reducedDiscreteHam_advance_symplectic_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0))
      (uStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (σStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0))
      (Φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (z₀ v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        f q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1) ∧
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        g q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1) ∧
      ContDiffAt ℝ 2 h (uStar (Φ z₀).2 z₀.1) ∧
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        uStar q.1 q.2) ((Φ z₀).2, z₀.1) ∧
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        σStar q.1 q.2) ((Φ z₀).2, z₀.1) ∧
      (∀ᶠ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) in 𝓝 ((Φ z₀).2, z₀.1),
        ∇ (fun v ↦ augmentedDiscreteHam f g h q.1 q.2 v (σStar q.1 q.2))
          (uStar q.1 q.2) = 0) ∧
      (∀ᶠ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) in 𝓝 ((Φ z₀).2, z₀.1),
        h (uStar q.1 q.2) = 0) ∧
      DifferentiableAt ℝ Φ z₀ ∧
      (∀ᶠ z in 𝓝 z₀,
        z.2 = ∇ (fun y ↦ discreteHam f g (Φ z).2 y (uStar (Φ z).2 z.1)) z.1) ∧
      (∀ᶠ z in 𝓝 z₀,
        (Φ z).1 = ∇ (fun q ↦ discreteHam f g q z.1 (uStar (Φ z).2 z.1)) (Φ z).2) ∧
      uStar (Φ z₀).2 z₀.1 ≠ 0 ∧ Φ z₀ ≠ z₀ ∧
      v ≠ 0 ∧ w ≠ 0 ∧ TauCeti.stdSymplecticForm v w ≠ 0 ∧
      TauCeti.stdSymplecticForm (fderiv ℝ Φ z₀ v) (fderiv ℝ Φ z₀ w) =
        TauCeti.stdSymplecticForm v w := by
  let proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ x + u
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ u ↦ (1 / 2 : ℝ) * (u 0) ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let uStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p _ ↦ p
  let σStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) :=
    fun _ _ ↦ 0
  let Φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun (x, p) ↦ (x + p, p)
  let z₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (e₁, e₁)
  let v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (e₁, 0)
  let w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, e₁)
  have hf : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      f q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1) :=
    (contDiff_fst.add contDiff_snd).contDiffAt.of_le le_top
  have hg : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      g q.1 q.2) (z₀.1, uStar (Φ z₀).2 z₀.1) :=
    (contDiff_const.mul ((proj1.contDiff.comp contDiff_snd).pow 2)).contDiffAt.of_le le_top
  have hh : ContDiffAt ℝ 2 h (uStar (Φ z₀).2 z₀.1) := contDiff_const.contDiffAt
  have hu : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      uStar q.1 q.2) ((Φ z₀).2, z₀.1) := contDiff_fst.contDiffAt.of_le le_top
  have hσ : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      σStar q.1 q.2) ((Φ z₀).2, z₀.1) := contDiff_const.contDiffAt
  have hstat : ∀ᶠ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) in 𝓝 ((Φ z₀).2, z₀.1),
      ∇ (fun v ↦ augmentedDiscreteHam f g h q.1 q.2 v (σStar q.1 q.2)) (uStar q.1 q.2) = 0 :=
    Filter.Eventually.of_forall fun q ↦ gradient_eq_zero_of_hasFDerivAt_zero <| by
      have heq : (fun v ↦ augmentedDiscreteHam f g h q.1 q.2 v (σStar q.1 q.2)) =
          fun v ↦ ⟪q.1, q.2 + v⟫_ℝ - (1 / 2 : ℝ) * (v 0) ^ 2 := funext fun v ↦ by
        rw [augmentedDiscreteHam_apply]; simp [f, g, h]
      rw [heq]
      have h1 := hasFDerivAt_compFun ((hasFDerivAt_id (uStar q.1 q.2)).const_add q.2)
        (hasFDerivAt_inner_left q.1 _)
      have h2 := ((proj1.hasFDerivAt (x := uStar q.1 q.2)).pow 2).const_mul (1 / 2 : ℝ)
      refine hasFDerivAt_congr_fderiv (h1.fun_sub h2) (ContinuousLinearMap.ext fun y ↦ ?_)
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul, zero_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, proj1, PiLp.proj_apply, uStar]
      ring
  have hcon : ∀ᶠ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) in 𝓝 ((Φ z₀).2, z₀.1),
      h (uStar q.1 q.2) = 0 := Filter.Eventually.of_forall fun _ ↦ rfl
  have hΦ : DifferentiableAt ℝ Φ z₀ :=
    (differentiableAt_fst.add differentiableAt_snd).prodMk differentiableAt_snd
  have hEqP : ∀ᶠ z in 𝓝 z₀,
      z.2 = ∇ (fun y ↦ discreteHam f g (Φ z).2 y (uStar (Φ z).2 z.1)) z.1 :=
    Filter.Eventually.of_forall fun z ↦ Eq.symm <| gradient_eq_of_hasFDerivAt_toDual <| by
      have heq : (fun y ↦ discreteHam f g (Φ z).2 y (uStar (Φ z).2 z.1)) =
          fun y ↦ ⟪z.2, y⟫_ℝ + (⟪z.2, z.2⟫_ℝ - (1 / 2 : ℝ) * (z.2 0) ^ 2) := funext fun y ↦ by
        rw [discreteHam_apply]; simp [f, g, uStar, Φ, inner_add_right]; ring
      rw [heq]; exact (hasFDerivAt_inner_left z.2 z.1).add_const _
  have hEqX : ∀ᶠ z in 𝓝 z₀,
      (Φ z).1 = ∇ (fun q ↦ discreteHam f g q z.1 (uStar (Φ z).2 z.1)) (Φ z).2 :=
    Filter.Eventually.of_forall fun z ↦
      (gradient_discreteHam_costate f g (Φ z).2 z.1 (uStar (Φ z).2 z.1)).symm
  have hu_ne : uStar (Φ z₀).2 z₀.1 ≠ 0 := fun h0 ↦ by
    have := congr_arg (· (0 : Fin 1)) h0; simp [uStar, Φ, z₀, e₁] at this
  have hΦ_ne : Φ z₀ ≠ z₀ := fun h0 ↦ by
    have := congr_arg (fun q ↦ q.1 0) h0; simp [Φ, z₀, e₁] at this
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun q ↦ q.1 0) h0; simp [v, e₁] at this
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun q ↦ q.2 0) h0; simp [w, e₁] at this
  have hω_ne : TauCeti.stdSymplecticForm v w ≠ 0 := by
    simp [TauCeti.stdSymplecticForm_apply, v, w, e₁]
  exact ⟨f, g, h, uStar, σStar, Φ, z₀, v, w, hf, hg, hh, hu, hσ, hstat, hcon, hΦ, hEqP, hEqX,
    hu_ne, hΦ_ne, hv_ne, hw_ne, hω_ne,
    reducedDiscreteHam_advance_symplectic hf hg hh hu hσ hstat hcon hΦ hEqP hEqX v w⟩

/-- Extract vanishing scalar coefficient from zero gradient on `EuclideanSpace ℝ (Fin 1)`. -/
lemma coeff_eq_zero_of_hasFDerivAt_proj1 {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hfd : HasFDerivAt f (c • EuclideanSpace.proj (𝕜 := ℝ) 0) x) (hgrad : ∇ f x = 0) :
    c = 0 := by
  have hz := fderiv_eq_zero_of_gradient_eq_zero hgrad; rw [hfd.fderiv] at hz
  simpa using congr_arg (fun φ : StrongDual ℝ _ ↦ φ (WithLp.toLp 2 ![1])) hz

/-- **Statement discrepancy counterexample 1 (`gendiscprop`, abnormal minimizer)**: for
`N = 1, n = 1, m = 1, l = 0`, `X₀ = X₁ = 0`, `f(x, u) = u²`, and `g(x, u) = (u - 1)² ≥ 0`, every
standing assumption of Definition `prob8.1` holds and `u₀ = 0` is the unique global minimizer, yet
no normal costate `p₁` satisfies `∇_u Ĥ = 0`. -/
theorem gendiscprop_counterexample_abnormal :
    ∃ (P : DiscreteControlProblem 1 1 0) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 1)),
      P.horizon = 1 ∧ (∀ x v, 0 ≤ P.cost x v) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        P.dynamics q.1 q.2) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.constraint ∧ (∀ v, Function.Surjective (fderiv ℝ P.constraint v)) ∧
      P.IsFeasible u ∧ IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u ∧
      ¬ ∃ (p : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin 0)),
        ∇ (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
          (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
          (u ⟨0, P.horizon_pos⟩) = 0 := by
  let proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let toE1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let P : DiscreteControlProblem 1 1 0 :=
    { horizon := 1, horizon_pos := by omega, x₀ := 0, xN := 0,
      dynamics := fun _ v ↦ toE1 ((v 0) ^ 2), cost := fun _ v ↦ (v 0 - 1) ^ 2,
      constraint := fun _ ↦ 0 }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨P, u, rfl, fun _ _ ↦ sq_nonneg _,
    toE1.contDiff.comp ((proj1.contDiff.comp contDiff_snd).pow 2),
    ((proj1.contDiff.comp contDiff_snd).sub contDiff_const).pow 2, contDiff_const,
    fun _ _ ↦ ⟨0, PiLp.ext fun i ↦ Fin.elim0 i⟩,
    (P.isFeasible_iff u).mpr ⟨fun _ ↦ rfl, PiLp.ext fun i ↦ by fin_cases i; simp [P, toE1, u]⟩,
    fun w hw ↦ by
      change P.IsFeasible w at hw; rw [P.isFeasible_iff] at hw
      have hw0 : (w 0 0) ^ 2 = 0 := by
        simpa [P, P.trajectory_succ, P.trajectory_zero, toE1] using congr_arg (· 0) hw.2
      simp [discreteControlCost_apply, P, u, sq_eq_zero_iff.mp hw0], ?_⟩
  rintro ⟨p, σ, hstat⟩
  have hHu : HasFDerivAt (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
      (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
      ((2 : ℝ) • proj1) (u ⟨0, P.horizon_pos⟩) := by
    have heq : (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
        (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩)) =
        fun v ↦ p 1 0 * (v 0) ^ 2 - (v 0 - 1) ^ 2 := funext fun v ↦ by
      rw [augmentedDiscreteHam_apply]; simp [P, PiLp.inner_apply, toE1, mul_comm]
    rw [heq]
    have hd := ((proj1.hasFDerivAt.pow (x := u ⟨0, P.horizon_pos⟩) 2).const_mul (p 1 0)).fun_sub
      ((proj1.hasFDerivAt (x := u ⟨0, P.horizon_pos⟩) |>.sub_const (1 : ℝ)).pow 2)
    exact hasFDerivAt_congr_fderiv hd (by ext v; simp [u])
  have h20 : (2 : ℝ) = 0 := coeff_eq_zero_of_hasFDerivAt_proj1 hHu hstat; norm_num at h20

/-- **Statement discrepancy counterexample 2 (`gendiscprop`, terminal index `k = N` with
`p_{N+1} = 0`)**: for `N = 1, n = 1, m = 1, l = 0`, `X₀ = 0, X₁ = 1`, `f(x, u) = x + u`, and
`g(x, u) = u² ≥ 0`, `u₀ = 1` is a regular global minimizer whose control stationarity forces
`p₁ = 2`, refuting the `k = N` adjoint equation with `p_{N+1} = 0` in eq. `eq8.4`
(`p₁ = ∇_x H(0, x₁, v) = 0`). -/
theorem gendiscprop_counterexample_terminal_index :
    ∃ (P : DiscreteControlProblem 1 1 0) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 1)),
      P.horizon = 1 ∧ (∀ x v, 0 ≤ P.cost x v) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        P.dynamics q.1 q.2) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.constraint ∧ P.IsFeasible u ∧
      IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u ∧
      Function.Surjective (discreteLinearizedConstraint P u) ∧
      ∀ (p : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin 0)),
        ∇ (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
          (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
          (u ⟨0, P.horizon_pos⟩) = 0 →
        p 1 0 = 2 ∧
        ∀ v : EuclideanSpace ℝ (Fin 1),
          p 1 ≠ ∇ (fun y ↦ discreteHam P.dynamics P.cost 0 y v)
            (P.trajectory (Dynamics.extendFinControl u) 1) := by
  let proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let P : DiscreteControlProblem 1 1 0 :=
    { horizon := 1, horizon_pos := by omega, x₀ := 0, xN := WithLp.toLp 2 ![1],
      dynamics := fun x v ↦ x + v, cost := fun _ v ↦ (v 0) ^ 2, constraint := fun _ ↦ 0 }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have hreg : Function.Surjective (discreteLinearizedConstraint P u) := fun ⟨_, y⟩ ↦ ⟨fun _ ↦ y, by
    have hfx : ∀ t, fderiv ℝ (fun z ↦ P.dynamics z (Dynamics.extendFinControl u t))
        (P.trajectory (Dynamics.extendFinControl u) t) = ContinuousLinearMap.id ℝ _ :=
      fun _ ↦ ((hasFDerivAt_id _).add_const _).fderiv
    have hfu : ∀ t, fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
        (Dynamics.extendFinControl u t) = ContinuousLinearMap.id ℝ _ :=
      fun _ ↦ ((hasFDerivAt_id _).const_add _).fderiv
    rw [discreteLinearizedConstraint_apply]
    refine Prod.ext (funext fun _ ↦ PiLp.ext fun i ↦ Fin.elim0 i) ?_
    change Dynamics.stateRolloutFDeriv _ _ 1 1 (fun _ ↦ y) = y
    simp [hfx, hfu, Dynamics.stateRolloutFDeriv_succ_of_lt, Dynamics.stateRolloutFDeriv_zero]⟩
  refine ⟨P, u, rfl, fun _ _ ↦ sq_nonneg _, contDiff_fst.add contDiff_snd,
    (proj1.contDiff.comp contDiff_snd).pow 2, contDiff_const,
    (P.isFeasible_iff u).mpr ⟨fun _ ↦ rfl, PiLp.ext fun i ↦ by fin_cases i; simp [P, u]⟩,
    fun w hw ↦ by
      change P.IsFeasible w at hw; rw [P.isFeasible_iff] at hw
      have hw0 : w 0 0 = 1 := by
        simpa [P, P.trajectory_succ, P.trajectory_zero] using congr_arg (· 0) hw.2
      simp [discreteControlCost_apply, P, u, hw0], hreg, fun p σ hstat ↦ ?_⟩
  have hHu : HasFDerivAt (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
      (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
      ((p 1 0 - 2) • proj1) (u ⟨0, P.horizon_pos⟩) := by
    have heq : (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
        (p 1) (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩)) =
        fun v ↦ p 1 0 * v 0 - (v 0) ^ 2 := funext fun v ↦ by
      rw [augmentedDiscreteHam_apply]; simp [P, PiLp.inner_apply, mul_comm]
    rw [heq]
    have hd := (proj1.hasFDerivAt (x := u ⟨0, P.horizon_pos⟩) |>.const_mul (p 1 0)).fun_sub
      (proj1.hasFDerivAt.pow (x := u ⟨0, P.horizon_pos⟩) 2)
    exact hasFDerivAt_congr_fderiv hd (by ext v; simp [proj1, u]; ring)
  have hp1 : p 1 0 = 2 := sub_eq_zero.mp (coeff_eq_zero_of_hasFDerivAt_proj1 hHu hstat)
  refine ⟨hp1, fun v heq ↦ ?_⟩
  have hgrad0 : ∇ (fun y ↦ discreteHam P.dynamics P.cost 0 y v)
      (P.trajectory (Dynamics.extendFinControl u) 1) = 0 := by
    have hconst : (fun y ↦ discreteHam P.dynamics P.cost 0 y v) = fun _ ↦ -((v 0) ^ 2) :=
      funext fun y ↦ by rw [discreteHam_apply]; simp [P]
    rw [hconst]; exact gradient_eq_zero_of_hasFDerivAt_zero (hasFDerivAt_const (-((v 0) ^ 2)) _)
  rw [hgrad0] at heq; have h0 := congr_arg (· 0) heq; simp [hp1] at h0

/-- **Statement discrepancy counterexample 3 (`gendiscprop`, time-varying vs. constant multiplier
`σ`)**: for `N = 2, n = 1, m = 2, l = 1`, `X₀ = X₂ = 0`, `f(x, u) = x + u₁`,
`g(x, u) = (u₀ - x₀ - 1)² + u₁² ≥ 0`, and `h(u) = u₀`, every standing assumption of
Definition `prob8.1` and `discreteLinearizedConstraint` surjectivity hold at the unique global
minimizer `u₀ = (0, -1/3), u₁ = (0, 1/3)`, yet `σ 0` is forced to `-2` at `k = 0` and `-4/3` at
`k = 1`, refuting constant `σ ∈ ℝˡ` (L167–L176, L192). -/
theorem gendiscprop_counterexample_constant_sigma :
    ∃ (P : DiscreteControlProblem 1 2 1) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 2)),
      P.horizon = 2 ∧ (∀ x v, 0 ≤ P.cost x v) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        P.dynamics q.1 q.2) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.constraint ∧ (∀ v, Function.Surjective (fderiv ℝ P.constraint v)) ∧
      P.IsFeasible u ∧ IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u ∧
      Function.Surjective (discreteLinearizedConstraint P u) ∧
      ¬ ∃ (p : ℕ → EuclideanSpace ℝ (Fin 1)) (σ : EuclideanSpace ℝ (Fin 1)),
        ∀ k : Fin P.horizon,
          ∇ (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
            (p (k.1 + 1)) (P.trajectory (Dynamics.extendFinControl u) k.1) v σ) (u k) = 0 := by
  let proj2 : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let projX : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let toE1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let P : DiscreteControlProblem 1 2 1 :=
    { horizon := 2, horizon_pos := by omega, x₀ := 0, xN := 0,
      dynamics := fun x v ↦ x + toE1 (v 1),
      cost := fun x v ↦ (v 0 - x 0 - 1) ^ 2 + (v 1) ^ 2,
      constraint := fun v ↦ toE1 (v 0) }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, -1 / 3], WithLp.toLp 2 ![0, 1 / 3]]
  have htoE1_apply (r : ℝ) : toE1 r 0 = r := rfl
  have htraj1 (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      P.trajectory (Dynamics.extendFinControl w) 1 = toE1 (w 0 1) := by
    simp [P, Dynamics.extendFinControl_apply_of_lt]
  have htraj2 (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      P.trajectory (Dynamics.extendFinControl w) 2 = toE1 (w 0 1 + w 1 1) := by
    simp [P, Dynamics.extendFinControl_apply_of_lt, map_add]
  have hcon_eq : P.constraint = toE1.comp (proj2 0) := rfl
  have hcon_fd : ∀ v, fderiv ℝ P.constraint v = toE1.comp (proj2 0) := fun v ↦ by
    rw [hcon_eq]; exact (toE1.comp (proj2 0)).hasFDerivAt.fderiv
  have hsub : ∀ v, Function.Surjective (fderiv ℝ P.constraint v) := fun v y ↦
    ⟨WithLp.toLp 2 ![y 0, 0], PiLp.ext fun i ↦ by
      fin_cases i; rw [hcon_fd]; simp [proj2, htoE1_apply]⟩
  have hfeas_u : P.IsFeasible u := (P.isFeasible_iff u).mpr ⟨fun k ↦ PiLp.ext fun i ↦ by
    fin_cases k <;> fin_cases i <;> simp [P, u, toE1], by
    rw [← Dynamics.extendFinControl_def u]; change P.trajectory (Dynamics.extendFinControl u) 2 = 0
    rw [htraj2]; refine PiLp.ext fun i ↦ ?_; fin_cases i; simp [u, htoE1_apply]; norm_num⟩
  have hcost (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      discreteControlCost P w =
        (w 0 0 - 1) ^ 2 + (w 0 1) ^ 2 + ((w 1 0 - w 0 1 - 1) ^ 2 + (w 1 1) ^ 2) := by
    rw [discreteControlCost_apply, Fin.sum_univ_two]
    change P.cost (P.trajectory (Dynamics.extendFinControl w) 0) (w 0) +
      P.cost (P.trajectory (Dynamics.extendFinControl w) 1) (w 1) = _
    rw [P.trajectory_zero, htraj1]; simp [P, htoE1_apply]
  have hmin_u : IsMinOn (discreteControlCost P) {w | P.IsFeasible w} u := fun w hw ↦ by
    change P.IsFeasible w at hw; rw [P.isFeasible_iff] at hw
    have hw00 : w 0 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw.1 0)
    have hw10 : w 1 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw.1 1)
    have htw : P.trajectory (Dynamics.extendFinControl w) 2 = 0 := by
      simpa only [← Dynamics.extendFinControl_def w] using hw.2
    have hsum : w 0 1 + w 1 1 = 0 := by
      rw [htraj2] at htw; simpa [htoE1_apply] using congr_arg (· 0) htw
    change discreteControlCost P u ≤ discreteControlCost P w
    rw [hcost u, hcost w, hw00, hw10, show w 1 1 = -(w 0 1) by linarith]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.toLp_apply]
    norm_num; nlinarith [sq_nonneg (w 0 1 + 1 / 3)]
  have hreg : Function.Surjective (discreteLinearizedConstraint P u) := by
    rintro ⟨r, y⟩
    let δu : Fin P.horizon → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![r 0 0, y 0], WithLp.toLp 2 ![r 1 0, 0]]
    refine ⟨δu, ?_⟩
    have hfx : ∀ t, fderiv ℝ (fun z ↦ P.dynamics z (Dynamics.extendFinControl u t))
        (P.trajectory (Dynamics.extendFinControl u) t) = ContinuousLinearMap.id ℝ _ :=
      fun _ ↦ ((hasFDerivAt_id _).add_const _).fderiv
    have hfu : ∀ t, fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
        (Dynamics.extendFinControl u t) = toE1.comp (proj2 1) :=
      fun _ ↦ ((toE1.comp (proj2 1)).hasFDerivAt.const_add _).fderiv
    rw [discreteLinearizedConstraint_apply]
    refine Prod.ext (funext fun k ↦ PiLp.ext fun j ↦ by
      fin_cases j; change (fderiv ℝ P.constraint (u k) (δu k)) 0 = r k 0
      rw [hcon_fd]; fin_cases k <;> simp [δu, proj2, htoE1_apply]) (PiLp.ext fun i ↦ by
      fin_cases i
      have hroll : Dynamics.stateRolloutFDeriv
          (fun t ↦ fderiv ℝ (fun z ↦ P.dynamics z (Dynamics.extendFinControl u t))
            (P.trajectory (Dynamics.extendFinControl u) t))
          (fun t ↦ fderiv ℝ (fun v ↦ P.dynamics (P.trajectory (Dynamics.extendFinControl u) t) v)
            (Dynamics.extendFinControl u t)) P.horizon P.horizon δu =
          toE1 (δu 0 1) + toE1 (δu 1 1) := by
        change Dynamics.stateRolloutFDeriv _ _ 2 2 δu = _
        simp [hfx, hfu, Dynamics.stateRolloutFDeriv_succ_of_lt, Dynamics.stateRolloutFDeriv_zero,
          proj2]
      rw [hroll]; simp [δu, htoE1_apply])
  have hfd_dyn : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.dynamics q.1 q.2) :=
    contDiff_fst.add (toE1.contDiff.comp ((proj2 1).contDiff.comp contDiff_snd))
  have hfd_cost : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) :=
    ((((proj2 0).contDiff.comp contDiff_snd).sub (projX.contDiff.comp contDiff_fst)).sub
      contDiff_const).pow 2 |>.add (((proj2 1).contDiff.comp contDiff_snd).pow 2)
  refine ⟨P, u, rfl, fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), hfd_dyn, hfd_cost,
    (toE1.comp (proj2 0)).contDiff, hsub, hfeas_u, hmin_u, hreg, ?_⟩
  rintro ⟨p, σ, hstat⟩
  have hσ_eq : ∀ k : Fin P.horizon,
      2 * (P.trajectory (Dynamics.extendFinControl u) k.1 0 + 1) + σ 0 = 0 := by
    intro k; set xk := P.trajectory (Dynamics.extendFinControl u) k.1
    have hu0 : u k 0 = 0 := by fin_cases k <;> simp [u]
    have hHu : HasFDerivAt (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
        (p (k.1 + 1)) xk v σ)
        ((2 * (xk 0 + 1) + σ 0) • proj2 0 + (p (k.1 + 1) 0 - 2 * u k 1) • proj2 1) (u k) := by
      have heq : (fun v ↦ augmentedDiscreteHam P.dynamics P.cost P.constraint
          (p (k.1 + 1)) xk v σ) =
          fun v ↦ p (k.1 + 1) 0 * (xk 0 + v 1) - ((v 0 - xk 0 - 1) ^ 2 + (v 1) ^ 2) +
            σ 0 * v 0 := funext fun v ↦ by
        rw [augmentedDiscreteHam_apply]; simp [P, PiLp.inner_apply, htoE1_apply]; ring
      rw [heq]
      have hd := (((((proj2 1).hasFDerivAt (x := u k)).const_add (xk 0)).const_mul
          (p (k.1 + 1) 0)).fun_sub
        ((((((proj2 0).hasFDerivAt (x := u k)).sub_const (xk 0)).sub_const (1 : ℝ)).pow 2).fun_add
          ((proj2 1).hasFDerivAt.pow (x := u k) 2))).fun_add
        (((proj2 0).hasFDerivAt (x := u k)).const_mul (σ 0))
      exact hasFDerivAt_congr_fderiv hd (by ext v; simp [proj2, hu0]; ring)
    have hz := fderiv_eq_zero_of_gradient_eq_zero (hstat k); rw [hHu.fderiv] at hz
    simpa [proj2] using congr_arg (fun φ : StrongDual ℝ _ ↦ φ (WithLp.toLp 2 ![1, 0])) hz
  have h0 := hσ_eq ⟨0, show 0 < 2 by omega⟩
  have h1 := hσ_eq ⟨1, show 1 < 2 by omega⟩
  change 2 * (P.trajectory (Dynamics.extendFinControl u) 0 0 + 1) + σ 0 = 0 at h0
  change 2 * (P.trajectory (Dynamics.extendFinControl u) 1 0 + 1) + σ 0 = 0 at h1
  rw [P.trajectory_zero] at h0; rw [htraj1] at h1
  simp only [P, PiLp.zero_apply, htoE1_apply, u, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  linarith

end WitnessesAndCounterexamples

end Papers.arxiv_2404_06556
