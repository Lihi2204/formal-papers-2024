module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   "Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions",
   arXiv:2412.18284, https://arxiv.org/abs/2412.18284v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: local restoration of analytic pre-Schwarzian API definitions and lemmas.
   See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Basic.ENNReal.Real
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Locally Univalent Functions and the Analytic Pre-Schwarzian Norm on the Unit Disk

Local API for locally univalent holomorphic functions on `Metric.ball (0 : ℂ) 1`, their
pre-Schwarzian derivative `Complex.preSchwarzian`, and hyperbolic pre-Schwarzian norms.
-/

@[expose] public section

open Metric Set
open scoped ENNReal Topology

namespace Complex

/-- A function `f : ℂ → ℂ` is locally univalent on the unit disk `Metric.ball (0 : ℂ) 1` if it is
complex-differentiable on `Metric.ball (0 : ℂ) 1` with nonvanishing derivative there. -/
def IsLocallyUnivalent (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0

/-- Definitional characterization of `Complex.IsLocallyUnivalent`. -/
@[simp, grind =]
theorem isLocallyUnivalent_iff {f : ℂ → ℂ} :
    IsLocallyUnivalent f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
  Iff.rfl

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` from `Complex.IsLocallyUnivalent`. -/
theorem IsLocallyUnivalent.differentiableOn {f : ℂ → ℂ} (hf : IsLocallyUnivalent f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.1

/-- Nonvanishing derivative on `Metric.ball (0 : ℂ) 1` from `Complex.IsLocallyUnivalent`. -/
theorem IsLocallyUnivalent.deriv_ne_zero {f : ℂ → ℂ} (hf : IsLocallyUnivalent f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  hf.2 z hz

/-- Holomorphicity of `deriv f` on `Metric.ball (0 : ℂ) 1` from `Complex.IsLocallyUnivalent`. -/
theorem IsLocallyUnivalent.differentiableOn_deriv {f : ℂ → ℂ} (hf : IsLocallyUnivalent f) :
    DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
  hf.differentiableOn.deriv isOpen_ball

/-- Congruence of `Complex.IsLocallyUnivalent` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.congr {f g : ℂ → ℂ} (hf : IsLocallyUnivalent f)
    (heq : Set.EqOn f g (Metric.ball 0 1)) : IsLocallyUnivalent g := by
  refine ⟨hf.differentiableOn.congr heq.symm, fun z hz ↦ ?_⟩
  have hev : g =ᶠ[𝓝 z] f := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq.symm
  rw [hev.deriv_eq]
  exact hf.deriv_ne_zero hz

/-- The identity map is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem isLocallyUnivalent_id : IsLocallyUnivalent (id : ℂ → ℂ) :=
  ⟨differentiableOn_id, fun _ _ ↦ by simp⟩

/-- The squaring map `z ↦ z ^ 2` is not locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isLocallyUnivalent_sq : ¬ IsLocallyUnivalent (fun z : ℂ ↦ z ^ 2) := by
  intro h
  have h0 := h.deriv_ne_zero (mem_ball_self one_pos)
  have hd : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by simp
  exact h0 hd

/-- The analytic pre-Schwarzian derivative $P_f(z) = f''(z) / f'(z)$. -/
noncomputable def preSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv f) z / deriv f z

/-- Function-level unfolding of `Complex.preSchwarzian`. -/
theorem preSchwarzian_def (f : ℂ → ℂ) :
    preSchwarzian f = fun z ↦ deriv (deriv f) z / deriv f z :=
  rfl

/-- Pointwise evaluation of `Complex.preSchwarzian`. -/
@[simp, grind =]
theorem preSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = deriv (deriv f) z / deriv f z :=
  rfl

/-- Holomorphicity of `Complex.preSchwarzian f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLocallyUnivalent.differentiableOn_preSchwarzian {f : ℂ → ℂ}
    (hf : IsLocallyUnivalent f) : DifferentiableOn ℂ (preSchwarzian f) (Metric.ball 0 1) := by
  rw [preSchwarzian_def]
  exact (hf.differentiableOn_deriv.deriv isOpen_ball).div hf.differentiableOn_deriv
    fun _ hz ↦ hf.deriv_ne_zero hz

/-- The pre-Schwarzian derivative of the identity map vanishes everywhere. -/
@[simp]
theorem preSchwarzian_id (z : ℂ) : preSchwarzian (id : ℂ → ℂ) z = 0 := by
  rw [preSchwarzian_apply]
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) := funext fun w ↦ by simp
  rw [hd, deriv_const, zero_div]

/-- Congruence of `Complex.preSchwarzian` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_congr_ball {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : preSchwarzian f z = preSchwarzian g z := by
  have hev : f =ᶠ[𝓝 z] g := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq
  have hev' : deriv f =ᶠ[𝓝 z] deriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) heq)
  rw [preSchwarzian_apply, preSchwarzian_apply, hev.deriv_eq, hev'.deriv_eq]

/-- Extended nonnegative real hyperbolic pre-Schwarzian norm on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def preSchwarzianNormENNReal (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : Metric.ball (0 : ℂ) 1,
    ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖preSchwarzian f z‖)

/-- Definitional formula for `Complex.preSchwarzianNormENNReal`. -/
theorem preSchwarzianNormENNReal_def (f : ℂ → ℂ) :
    preSchwarzianNormENNReal f =
      ⨆ z : Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖preSchwarzian f z‖) :=
  rfl

/-- Hyperbolic pre-Schwarzian norm `sup_{z ∈ B(0, 1)} (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖`. -/
noncomputable def preSchwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `Complex.preSchwarzianNorm`. -/
theorem preSchwarzianNorm_def (f : ℂ → ℂ) :
    preSchwarzianNorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1) :=
  rfl

/-- Finiteness guard for the real supremum in `Complex.preSchwarzianNorm`. -/
def HasFinitePreSchwarzianNorm (f : ℂ → ℂ) : Prop :=
  BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `Complex.HasFinitePreSchwarzianNorm`. -/
theorem hasFinitePreSchwarzianNorm_def (f : ℂ → ℂ) :
    HasFinitePreSchwarzianNorm f ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1) :=
  Iff.rfl

/-- Pointwise hyperbolic pre-Schwarzian bound `(1 - ‖z‖ ^ 2) * ‖P_f(z)‖ ≤ A` on `B(0, 1)`. -/
def IsPreSchwarzianBoundedBy (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ A

/-- Definitional characterization of `Complex.IsPreSchwarzianBoundedBy`. -/
@[simp, grind =]
theorem isPreSchwarzianBoundedBy_iff {f : ℂ → ℂ} {A : ℝ} :
    IsPreSchwarzianBoundedBy f A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ A :=
  Iff.rfl

/-- `Complex.IsPreSchwarzianBoundedBy f A` implies `Complex.HasFinitePreSchwarzianNorm f`. -/
theorem IsPreSchwarzianBoundedBy.hasFinitePreSchwarzianNorm {f : ℂ → ℂ} {A : ℝ}
    (hA : IsPreSchwarzianBoundedBy f A) : HasFinitePreSchwarzianNorm f :=
  ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩

/-- `Complex.IsPreSchwarzianBoundedBy f A` implies `Complex.preSchwarzianNorm f ≤ A`. -/
theorem IsPreSchwarzianBoundedBy.preSchwarzianNorm_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsPreSchwarzianBoundedBy f A) : preSchwarzianNorm f ≤ A := by
  have hne :
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [preSchwarzianNorm_def]
  exact csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)

end Complex
