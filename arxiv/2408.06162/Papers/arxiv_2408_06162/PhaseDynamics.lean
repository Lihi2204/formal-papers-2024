module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alviu Rey Nasir, José Luís Da Silva, Jingle
   Magallanes, Herry Pribawanto Suryawan, Roshin Marielle Nasir-Britos, "A Kuramoto Model for
   the Bound State Aharonov-Bohm Effect", arXiv:2408.06162 (v1),
   https://arxiv.org/abs/2408.06162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06162.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Aharonov-Bohm Kuramoto Model: Phase Dynamics, Interference Limits, and Table 1

Formalization of phase-difference dynamics, reduced pathwise velocity equations, closed-form
solutions and uniqueness, interference limits as $\theta \to \pm\pi$, and Table 1 values for
Nasir et al., *A Kuramoto Model for the Bound State Aharonov-Bohm Effect* (`arXiv:2408.06162v1`).

## Main declarations
- `phaseDiff_hasDerivAt`, `phaseDiff_eq_of_init`, `phaseDiff_eq_path1`, `phaseDiff_eq_path2`,
  `phaseDiff_tendsto_two_pi_alpha`: phase-difference cancellation and $\theta \to \pi$ limit.
- `abKuramoto_reduced_path1`, `abKuramoto_reduced_path2`: reduced pathwise velocity equations.
- `abClosedFormZero₁`, `abClosedFormZero₁_def`, `abClosedFormZero₂`, `abClosedFormZero₂_def`,
  `abClosedFormNonzero₁`, `abClosedFormNonzero₁_def`, `abClosedFormNonzero₂`,
  `abClosedFormNonzero₂_def`, `exists_unique_abKuramoto_solution`: closed forms and uniqueness.
- `tendsto_abVelocityRatio_pi`, `tendsto_abVelocityRatio_neg_pi`, `tendsto_deriv_path1_pi`,
  `tendsto_deriv_path2_neg_pi`: limiting velocity ratios at interference.
- `limitVelocityRatio_neg_one`, `table1_n3_bounds`, ..., `table1_n118_bound`: Table 1 values.
-/

public section

namespace Papers.arxiv_2408_06162

/-! ### Phase-difference dynamics and interference phase shift -/

section PhaseDiff

/-- Scattering and coupling terms cancel identically in the derivative of $\Theta_2 - \Theta_1$.
-/
theorem phaseDiff_hasDerivAt {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂) (t : ℝ) :
    HasDerivAt (fun s ↦ Θ₂ s - Θ₁ s) (-2 * α * θ' t) t := by
  rw [isABKuramotoModel_iff] at h
  refine ((h.2 t).fun_sub (h.1 t)).congr_deriv ?_
  rw [Real.sin_neg]; ring

/-- Under `IsABKuramotoModel` with differentiable $\theta$ and $\theta(0) = 0$,
$\Theta_2(t) - \Theta_1(t) = (\Theta_2(0) - \Theta_1(0)) - 2\alpha\theta(t)$. -/
theorem phaseDiff_eq_of_init {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0) (t : ℝ) :
    Θ₂ t - Θ₁ t = (Θ₂ 0 - Θ₁ 0) - 2 * α * θ t := by
  let g : ℝ → ℝ := fun s ↦ Θ₂ s - Θ₁ s + 2 * α * θ s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    refine ((phaseDiff_hasDerivAt h s).fun_add ((hθ s).const_mul (2 * α))).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  dsimp [g] at hconst; rw [hθ0] at hconst; linarith

/-- For equal initial phases $\Theta_1(0) = \Theta_2(0)$ and $\theta(0) = 0$,
$\Theta_2(t) - \Theta_1(t) = -2\theta(t)\alpha$. -/
theorem phaseDiff_eq_path1 {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0)
    (hinit : Θ₁ 0 = Θ₂ 0) (t : ℝ) :
    Θ₂ t - Θ₁ t = -2 * θ t * α := by
  rw [phaseDiff_eq_of_init h hθ hθ0 t, hinit, sub_self, zero_sub]; ring

/-- Along Path 2 ($\theta_2 = -\theta$) with $\Theta_1(0) = \Theta_2(0)$ and $\theta(0) = 0$,
$\Theta_2(t) - \Theta_1(t) = 2\theta_2(t)\alpha$. -/
theorem phaseDiff_eq_path2 {α R k : ℝ} {θ θ' Θ₁ Θ₂ θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0)
    (hinit : Θ₁ 0 = Θ₂ 0) (t : ℝ) (hθ₂ : θ₂ t = -θ t) :
    Θ₂ t - Θ₁ t = 2 * θ₂ t * α := by
  rw [phaseDiff_eq_path1 h hθ hθ0 hinit t, hθ₂]; ring

/-- As $\theta \to \pi$, the interference phase difference $\Theta_1 - \Theta_2$ converges to
$2\pi\alpha$. -/
theorem phaseDiff_tendsto_two_pi_alpha {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    {F : Filter ℝ} (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0)
    (hinit : Θ₁ 0 = Θ₂ 0) (hlim : Filter.Tendsto θ F (nhds Real.pi)) :
    Filter.Tendsto (fun t ↦ Θ₁ t - Θ₂ t) F (nhds (2 * Real.pi * α)) := by
  have heq : (fun t ↦ Θ₁ t - Θ₂ t) = (fun t ↦ 2 * θ t * α) := by
    ext t; linarith [phaseDiff_eq_path1 h hθ hθ0 hinit t]
  rw [heq]; exact (hlim.const_mul 2).mul_const α

end PhaseDiff

/-! ### Reduced pathwise velocity equations -/

section ReducedEquations

/-- Reduced Path 1 equation:
$\dot{\Theta}_1(t) = \mathrm{abVelocityRatio}(\alpha, R, k, \theta(t))\,\dot{\theta}(t)$. -/
theorem abKuramoto_reduced_path1 {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0)
    (hinit : Θ₁ 0 = Θ₂ 0) (t : ℝ) :
    HasDerivAt Θ₁ (abVelocityRatio α R k (θ t) * θ' t) t := by
  have hdiff := phaseDiff_eq_path1 h hθ hθ0 hinit t
  rw [isABKuramotoModel_iff] at h
  refine (h.1 t).congr_deriv ?_
  rw [abVelocityRatio_def, hdiff]

/-- Reduced Path 2 equation:
$\dot{\Theta}_2(t) = \mathrm{abVelocityRatio}(\alpha, R, k, -\theta(t))\,(-\dot{\theta}(t))$. -/
theorem abKuramoto_reduced_path2 {α R k : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0)
    (hinit : Θ₁ 0 = Θ₂ 0) (t : ℝ) :
    HasDerivAt Θ₂ (abVelocityRatio α R k (-θ t) * (-θ' t)) t := by
  have hdiff := phaseDiff_eq_path1 h hθ hθ0 hinit t
  rw [isABKuramotoModel_iff] at h
  refine (h.2 t).congr_deriv ?_
  rw [abVelocityRatio_def, hdiff, show -2 * (-θ t) * α = 2 * θ t * α by ring,
    show -2 * θ t * α = -(2 * θ t * α) by ring]
  simp only [Real.sin_neg]; ring

end ReducedEquations

/-! ### Closed-form solutions and global uniqueness -/

section ClosedForm

/-- Closed-form solution for $\Theta_1$ when $\alpha = 0$. -/
noncomputable def abClosedFormZero₁ (R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a₁ + R * k * (Real.cos (θ t) - 1) + (1 / 2 : ℝ) * Real.sin (a₂ - a₁) * θ t

/-- Definitional unfolding of `abClosedFormZero₁`. -/
theorem abClosedFormZero₁_def (R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    abClosedFormZero₁ R k a₁ a₂ θ t =
      a₁ + R * k * (Real.cos (θ t) - 1) + (1 / 2 : ℝ) * Real.sin (a₂ - a₁) * θ t := by
  rfl

/-- Closed-form solution for $\Theta_2$ when $\alpha = 0$. -/
noncomputable def abClosedFormZero₂ (R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  abClosedFormZero₁ R k a₁ a₂ θ t + (a₂ - a₁)

/-- Definitional unfolding of `abClosedFormZero₂`. -/
theorem abClosedFormZero₂_def (R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    abClosedFormZero₂ R k a₁ a₂ θ t = abClosedFormZero₁ R k a₁ a₂ θ t + (a₂ - a₁) := by
  rfl

/-- Closed-form solution for $\Theta_1$ when $\alpha \neq 0$. -/
noncomputable def abClosedFormNonzero₁ (α R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a₁ + α * θ t + R * k * (Real.cos (θ t) - 1) +
    (1 / (4 * α)) * (Real.cos (a₂ - a₁ - 2 * α * θ t) - Real.cos (a₂ - a₁))

/-- Definitional unfolding of `abClosedFormNonzero₁`. -/
theorem abClosedFormNonzero₁_def (α R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    abClosedFormNonzero₁ α R k a₁ a₂ θ t =
      a₁ + α * θ t + R * k * (Real.cos (θ t) - 1) +
        (1 / (4 * α)) * (Real.cos (a₂ - a₁ - 2 * α * θ t) - Real.cos (a₂ - a₁)) := by
  rfl

/-- Closed-form solution for $\Theta_2$ when $\alpha \neq 0$. -/
noncomputable def abClosedFormNonzero₂ (α R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  abClosedFormNonzero₁ α R k a₁ a₂ θ t + (a₂ - a₁) - 2 * α * θ t

/-- Definitional unfolding of `abClosedFormNonzero₂`. -/
theorem abClosedFormNonzero₂_def (α R k a₁ a₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    abClosedFormNonzero₂ α R k a₁ a₂ θ t =
      abClosedFormNonzero₁ α R k a₁ a₂ θ t + (a₂ - a₁) - 2 * α * θ t := by
  rfl

/-- Explicit closed-form solution when $\alpha = 0$. -/
theorem abClosedFormZero_isABKuramotoModel (R k a₁ a₂ : ℝ) (θ θ' : ℝ → ℝ)
    (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t) (hθ0 : θ 0 = 0) :
    abClosedFormZero₁ R k a₁ a₂ θ 0 = a₁ ∧
      abClosedFormZero₂ R k a₁ a₂ θ 0 = a₂ ∧
      IsABKuramotoModel 0 R k θ θ'
        (abClosedFormZero₁ R k a₁ a₂ θ) (abClosedFormZero₂ R k a₁ a₂ θ) := by
  have hi1 : abClosedFormZero₁ R k a₁ a₂ θ 0 = a₁ := by
    rw [abClosedFormZero₁_def, hθ0, Real.cos_zero]; ring
  have hi2 : abClosedFormZero₂ R k a₁ a₂ θ 0 = a₂ := by
    rw [abClosedFormZero₂_def, hi1]; ring
  refine ⟨hi1, hi2, ?_⟩
  rw [isABKuramotoModel_iff]
  have h1 : ∀ t : ℝ, HasDerivAt (abClosedFormZero₁ R k a₁ a₂ θ)
      ((-R * k * Real.sin (θ t) + (1 / 2 : ℝ) * Real.sin (a₂ - a₁)) * θ' t) t := fun t ↦ by
    rw [funext (fun s ↦ abClosedFormZero₁_def R k a₁ a₂ θ s)]
    have hc := ((Real.hasDerivAt_cos (θ t)).comp t (hθ t)).sub_const 1
    refine ((hc.const_mul (R * k)).const_add a₁ |>.fun_add
      ((hθ t).const_mul ((1 / 2 : ℝ) * Real.sin (a₂ - a₁)))).congr_deriv ?_
    ring
  refine ⟨fun t ↦ (h1 t).congr_deriv ?_, fun t ↦ ?_⟩
  · rw [show abClosedFormZero₂ R k a₁ a₂ θ t - abClosedFormZero₁ R k a₁ a₂ θ t = a₂ - a₁ by
      rw [abClosedFormZero₂_def]; ring]
    ring
  · rw [funext (fun s ↦ abClosedFormZero₂_def R k a₁ a₂ θ s)]
    refine ((h1 t).add_const (a₂ - a₁)).congr_deriv ?_
    have hdiff : (fun s ↦ abClosedFormZero₁ R k a₁ a₂ θ s + (a₂ - a₁)) t -
        abClosedFormZero₁ R k a₁ a₂ θ t = a₂ - a₁ := by dsimp only; ring
    rw [hdiff, Real.sin_neg]; ring

/-- Explicit closed-form solution when $\alpha \neq 0$. -/
theorem abClosedFormNonzero_isABKuramotoModel {α : ℝ} (hα : α ≠ 0) (R k a₁ a₂ : ℝ)
    (θ θ' : ℝ → ℝ) (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t) (hθ0 : θ 0 = 0) :
    abClosedFormNonzero₁ α R k a₁ a₂ θ 0 = a₁ ∧
      abClosedFormNonzero₂ α R k a₁ a₂ θ 0 = a₂ ∧
      IsABKuramotoModel α R k θ θ'
        (abClosedFormNonzero₁ α R k a₁ a₂ θ) (abClosedFormNonzero₂ α R k a₁ a₂ θ) := by
  have hi1 : abClosedFormNonzero₁ α R k a₁ a₂ θ 0 = a₁ := by
    rw [abClosedFormNonzero₁_def, hθ0]; simp
  have hi2 : abClosedFormNonzero₂ α R k a₁ a₂ θ 0 = a₂ := by
    rw [abClosedFormNonzero₂_def, hi1, hθ0]; ring
  refine ⟨hi1, hi2, ?_⟩
  rw [isABKuramotoModel_iff]
  have h1 : ∀ t : ℝ, HasDerivAt (abClosedFormNonzero₁ α R k a₁ a₂ θ)
      ((α - R * k * Real.sin (θ t) +
        (1 / 2 : ℝ) * Real.sin (a₂ - a₁ - 2 * α * θ t)) * θ' t) t := fun t ↦ by
    rw [funext (fun s ↦ abClosedFormNonzero₁_def α R k a₁ a₂ θ s)]
    have hA := ((hθ t).const_mul α).const_add a₁
    have hB := (((Real.hasDerivAt_cos (θ t)).comp t (hθ t)).sub_const 1).const_mul (R * k)
    have harg : HasDerivAt (fun s ↦ a₂ - a₁ - 2 * α * θ s) (-(2 * α * θ' t)) t := by
      refine (((hθ t).const_mul (2 * α)).const_sub (a₂ - a₁)).congr_deriv ?_; ring
    have hC := (((Real.hasDerivAt_cos (a₂ - a₁ - 2 * α * θ t)).comp t harg).sub_const
      (Real.cos (a₂ - a₁))).const_mul (1 / (4 * α))
    refine ((hA.fun_add hB).fun_add hC).congr_deriv ?_; field_simp; ring
  refine ⟨fun t ↦ (h1 t).congr_deriv ?_, fun t ↦ ?_⟩
  · rw [show abClosedFormNonzero₂ α R k a₁ a₂ θ t -
        abClosedFormNonzero₁ α R k a₁ a₂ θ t = a₂ - a₁ - 2 * α * θ t by
      rw [abClosedFormNonzero₂_def]; ring]
  · rw [funext (fun s ↦ abClosedFormNonzero₂_def α R k a₁ a₂ θ s)]
    refine (((h1 t).add_const (a₂ - a₁)).fun_sub ((hθ t).const_mul (2 * α))).congr_deriv ?_
    have hdiff : (fun s ↦ abClosedFormNonzero₁ α R k a₁ a₂ θ s + (a₂ - a₁) - 2 * α * θ s) t -
        abClosedFormNonzero₁ α R k a₁ a₂ θ t = a₂ - a₁ - 2 * α * θ t := by dsimp only; ring
    rw [hdiff, Real.sin_neg]; ring

/-- Global uniqueness: solutions of `IsABKuramotoModel` with equal initial values agree on all of
$\mathbb{R}$. -/
theorem abKuramoto_unique_of_init {α R k : ℝ} {θ θ' Θ₁ Θ₂ Ψ₁ Ψ₂ : ℝ → ℝ}
    (h1 : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (h2 : IsABKuramotoModel α R k θ θ' Ψ₁ Ψ₂)
    (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t) (hθ0 : θ 0 = 0)
    (hi1 : Θ₁ 0 = Ψ₁ 0) (hi2 : Θ₂ 0 = Ψ₂ 0) :
    Θ₁ = Ψ₁ ∧ Θ₂ = Ψ₂ := by
  have hdiff_eq : ∀ t : ℝ, Θ₂ t - Θ₁ t = Ψ₂ t - Ψ₁ t := fun t ↦ by
    rw [phaseDiff_eq_of_init h1 hθ hθ0 t, phaseDiff_eq_of_init h2 hθ hθ0 t, hi1, hi2]
  have h1' := h1; have h2' := h2
  rw [isABKuramotoModel_iff] at h1' h2'
  have hsub1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Θ₁ s - Ψ₁ s) 0 t := fun t ↦ by
    refine ((h1'.1 t).fun_sub (h2'.1 t)).congr_deriv ?_
    rw [hdiff_eq t]; ring
  have hconst1 : ∀ t : ℝ, Θ₁ t - Ψ₁ t = Θ₁ 0 - Ψ₁ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hsub1 s).differentiableAt)
      (fun s ↦ (hsub1 s).deriv) t 0
  have hΘ₁ : Θ₁ = Ψ₁ := by ext t; linarith [hconst1 t, hi1]
  have hΘ₂ : Θ₂ = Ψ₂ := by ext t; linarith [hdiff_eq t, congrFun hΘ₁ t]
  exact ⟨hΘ₁, hΘ₂⟩

/-- Existence and uniqueness of solutions to `IsABKuramotoModel` for any differentiable $\theta$
with $\theta(0) = 0$ and prescribed initial values $(a_1, a_2)$. -/
theorem exists_unique_abKuramoto_solution (α R k a₁ a₂ : ℝ) (θ θ' : ℝ → ℝ)
    (hθ : ∀ t : ℝ, HasDerivAt θ (θ' t) t) (hθ0 : θ 0 = 0) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
      p.1 0 = a₁ ∧ p.2 0 = a₂ ∧ IsABKuramotoModel α R k θ θ' p.1 p.2 := by
  by_cases hα : α = 0
  · subst hα
    obtain ⟨hi1, hi2, hsol⟩ := abClosedFormZero_isABKuramotoModel R k a₁ a₂ θ θ' hθ hθ0
    refine ⟨(abClosedFormZero₁ R k a₁ a₂ θ, abClosedFormZero₂ R k a₁ a₂ θ),
      ⟨hi1, hi2, hsol⟩, fun p hp ↦ ?_⟩
    have hu := abKuramoto_unique_of_init hp.2.2 hsol hθ hθ0 (hp.1.trans hi1.symm)
      (hp.2.1.trans hi2.symm)
    exact Prod.ext hu.1 hu.2
  · obtain ⟨hi1, hi2, hsol⟩ :=
      abClosedFormNonzero_isABKuramotoModel hα R k a₁ a₂ θ θ' hθ hθ0
    refine ⟨(abClosedFormNonzero₁ α R k a₁ a₂ θ, abClosedFormNonzero₂ α R k a₁ a₂ θ),
      ⟨hi1, hi2, hsol⟩, fun p hp ↦ ?_⟩
    have hu := abKuramoto_unique_of_init hp.2.2 hsol hθ hθ0 (hp.1.trans hi1.symm)
      (hp.2.1.trans hi2.symm)
    exact Prod.ext hu.1 hu.2

end ClosedForm

/-! ### Limiting velocity ratios at interference -/

section InterferenceLimits

private theorem continuous_abVelocityRatio (α R k : ℝ) :
    Continuous (abVelocityRatio α R k) := by
  rw [funext (fun x ↦ abVelocityRatio_def α R k x)]
  exact (continuous_const.sub (continuous_const.mul Real.continuous_sin)).add
    (continuous_const.mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)))

/-- Limiting reduced velocity ratio as $\theta \to \pi$. -/
theorem tendsto_abVelocityRatio_pi (α R k : ℝ) :
    Filter.Tendsto (abVelocityRatio α R k) (nhds Real.pi) (nhds (limitVelocityRatio α)) := by
  have hval : abVelocityRatio α R k Real.pi = limitVelocityRatio α := by
    rw [abVelocityRatio_def, limitVelocityRatio_def, Real.sin_pi,
      show -2 * Real.pi * α = -(2 * Real.pi * α) by ring, Real.sin_neg]
    ring
  rw [← hval]; exact (continuous_abVelocityRatio α R k).tendsto Real.pi

/-- Limiting reduced velocity ratio as $\theta \to -\pi$. -/
theorem tendsto_abVelocityRatio_neg_pi (α R k : ℝ) :
    Filter.Tendsto (abVelocityRatio α R k) (nhds (-Real.pi))
      (nhds (α + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α))) := by
  have hval : abVelocityRatio α R k (-Real.pi) =
      α + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α) := by
    rw [abVelocityRatio_def, Real.sin_neg, Real.sin_pi,
      show -2 * (-Real.pi) * α = 2 * Real.pi * α by ring]
    ring
  rw [← hval]; exact (continuous_abVelocityRatio α R k).tendsto (-Real.pi)

/-- Product limit for Path 1 when $\theta \to \pi$ and $\theta' \to \omega_0$. -/
theorem tendsto_abVelocityRatio_mul_pi {α R k ω₀ : ℝ} {θ θ' : ℝ → ℝ} {F : Filter ℝ}
    (hθ : Filter.Tendsto θ F (nhds Real.pi)) (hθ' : Filter.Tendsto θ' F (nhds ω₀)) :
    Filter.Tendsto (fun t ↦ abVelocityRatio α R k (θ t) * θ' t) F
      (nhds (limitVelocityRatio α * ω₀)) :=
  ((tendsto_abVelocityRatio_pi α R k).comp hθ).mul hθ'

/-- Product limit for Path 2 when $\theta_2 \to -\pi$ and $\theta_2' \to \omega_0$. -/
theorem tendsto_abVelocityRatio_mul_neg_pi {α R k ω₀ : ℝ} {θ₂ θ₂' : ℝ → ℝ} {F : Filter ℝ}
    (hθ₂ : Filter.Tendsto θ₂ F (nhds (-Real.pi))) (hθ₂' : Filter.Tendsto θ₂' F (nhds ω₀)) :
    Filter.Tendsto (fun t ↦ abVelocityRatio α R k (θ₂ t) * θ₂' t) F
      (nhds ((α + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α)) * ω₀)) :=
  ((tendsto_abVelocityRatio_neg_pi α R k).comp hθ₂).mul hθ₂'

/-- Along a solution of `IsABKuramotoModel`, if $\theta \to \pi$ and $\theta' \to \omega_0$, then
$\dot{\Theta}_1 \to \mathrm{limitVelocityRatio}(\alpha)\,\omega_0$. -/
theorem tendsto_deriv_path1_pi {α R k ω₀ : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ} {F : Filter ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0) (hinit : Θ₁ 0 = Θ₂ 0)
    (hlim : Filter.Tendsto θ F (nhds Real.pi)) (hlim' : Filter.Tendsto θ' F (nhds ω₀)) :
    Filter.Tendsto (deriv Θ₁) F (nhds (limitVelocityRatio α * ω₀)) := by
  rw [show deriv Θ₁ = fun t ↦ abVelocityRatio α R k (θ t) * θ' t from
    funext fun t ↦ (abKuramoto_reduced_path1 h hθ hθ0 hinit t).deriv]
  exact tendsto_abVelocityRatio_mul_pi hlim hlim'

/-- Along a solution of `IsABKuramotoModel`, if $\theta \to \pi$ and $\theta' \to \omega_0$, then
$\dot{\Theta}_2 \to (\alpha + \frac{1}{2}\sin(2\pi\alpha))\,(-\omega_0)$. -/
theorem tendsto_deriv_path2_neg_pi {α R k ω₀ : ℝ} {θ θ' Θ₁ Θ₂ : ℝ → ℝ} {F : Filter ℝ}
    (h : IsABKuramotoModel α R k θ θ' Θ₁ Θ₂)
    (hθ : ∀ s : ℝ, HasDerivAt θ (θ' s) s) (hθ0 : θ 0 = 0) (hinit : Θ₁ 0 = Θ₂ 0)
    (hlim : Filter.Tendsto θ F (nhds Real.pi)) (hlim' : Filter.Tendsto θ' F (nhds ω₀)) :
    Filter.Tendsto (deriv Θ₂) F
      (nhds ((α + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * α)) * (-ω₀))) := by
  rw [show deriv Θ₂ = fun t ↦ abVelocityRatio α R k (-θ t) * (-θ' t) from
    funext fun t ↦ (abKuramoto_reduced_path2 h hθ hθ0 hinit t).deriv]
  exact tendsto_abVelocityRatio_mul_neg_pi hlim.neg hlim'.neg

end InterferenceLimits

/-! ### Exact values and certified numerical bounds for Table 1 -/

section Table1

private theorem limitVelocityRatio_neg_inv (n : ℝ) (hn : n ≠ 0) :
    limitVelocityRatio (-1 / n) = -1 / n + (1 / 2 : ℝ) * Real.sin (2 * Real.pi / n) := by
  rw [limitVelocityRatio_def, show 2 * Real.pi * (-1 / n) = -(2 * Real.pi / n) by field_simp,
    Real.sin_neg]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1$: `-1`. -/
theorem limitVelocityRatio_neg_one : limitVelocityRatio (-1) = -1 := by
  rw [limitVelocityRatio_def, show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring,
    Real.sin_neg, Real.sin_two_pi]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/2$: `-1/2`. -/
theorem limitVelocityRatio_neg_inv_two : limitVelocityRatio (-1 / 2) = -1 / 2 := by
  rw [limitVelocityRatio_neg_inv 2 two_ne_zero, show 2 * Real.pi / 2 = Real.pi by ring,
    Real.sin_pi]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/3$: `-1/3 + √3 / 4`. -/
theorem limitVelocityRatio_neg_inv_three :
    limitVelocityRatio (-1 / 3) = -1 / 3 + Real.sqrt 3 / 4 := by
  rw [limitVelocityRatio_neg_inv 3 (by norm_num),
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/4$: `1/4`. -/
theorem limitVelocityRatio_neg_inv_four : limitVelocityRatio (-1 / 4) = 1 / 4 := by
  rw [limitVelocityRatio_neg_inv 4 (by norm_num), show 2 * Real.pi / 4 = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/6$: `-1/6 + √3 / 4`. -/
theorem limitVelocityRatio_neg_inv_six :
    limitVelocityRatio (-1 / 6) = -1 / 6 + Real.sqrt 3 / 4 := by
  rw [limitVelocityRatio_neg_inv 6 (by norm_num), show 2 * Real.pi / 6 = Real.pi / 3 by ring,
    Real.sin_pi_div_three]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/8$: `-1/8 + √2 / 4`. -/
theorem limitVelocityRatio_neg_inv_eight :
    limitVelocityRatio (-1 / 8) = -1 / 8 + Real.sqrt 2 / 4 := by
  rw [limitVelocityRatio_neg_inv 8 (by norm_num), show 2 * Real.pi / 8 = Real.pi / 4 by ring,
    Real.sin_pi_div_four]
  ring

/-- Exact limiting velocity ratio at $\alpha = -1/12$: `1/6`. -/
theorem limitVelocityRatio_neg_inv_twelve : limitVelocityRatio (-1 / 12) = 1 / 6 := by
  rw [limitVelocityRatio_neg_inv 12 (by norm_num), show 2 * Real.pi / 12 = Real.pi / 6 by ring,
    Real.sin_pi_div_six]
  ring

/-- Three-decimal rounding certificate at $\alpha = -1/3$ ($\approx 0.09968$, reported `0.1`). -/
theorem table1_n3_bounds :
    (996 / 10000 : ℝ) < limitVelocityRatio (-1 / 3) ∧
      limitVelocityRatio (-1 / 3) < 997 / 10000 ∧
      |limitVelocityRatio (-1 / 3) - (1 / 10 : ℝ)| < 1 / 1000 := by
  have hlo : (17320 / 10000 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 3 < 17321 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [limitVelocityRatio_neg_inv_three]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Three-decimal rounding certificate at $\alpha = -1/6$ ($\approx 0.26635$, reported `0.266`).
-/
theorem table1_n6_bounds :
    (2663 / 10000 : ℝ) < limitVelocityRatio (-1 / 6) ∧
      limitVelocityRatio (-1 / 6) < 2664 / 10000 ∧
      |limitVelocityRatio (-1 / 6) - (266 / 1000 : ℝ)| < 1 / 1000 := by
  have hlo : (17320 / 10000 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 3 < 17321 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [limitVelocityRatio_neg_inv_six]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Three-decimal rounding certificate at $\alpha = -1/8$ ($\approx 0.22855$, reported `0.229`).
-/
theorem table1_n8_bounds :
    (2285 / 10000 : ℝ) < limitVelocityRatio (-1 / 8) ∧
      limitVelocityRatio (-1 / 8) < 2286 / 10000 ∧
      |limitVelocityRatio (-1 / 8) - (229 / 1000 : ℝ)| < 1 / 1000 := by
  have hlo : (14142 / 10000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 14143 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [limitVelocityRatio_neg_inv_eight]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Three-decimal rounding certificate at $\alpha = -1/12$ ($1/6$, reported `0.167`). -/
theorem table1_n12_bound : |limitVelocityRatio (-1 / 12) - (167 / 1000 : ℝ)| < 1 / 1000 := by
  rw [limitVelocityRatio_neg_inv_twelve, abs_lt]
  constructor <;> norm_num

private theorem sin_three_mul_bounds {y l u : ℝ} (hl0 : 0 ≤ l) (hly : l ≤ y) (hyu : y ≤ u)
    (hu : u ≤ 1 / 2)
    (hL0 : 0 ≤ l - l ^ 3 / 6 - u ^ 5 / 100)
    (hU : u - u ^ 3 / 6 + u ^ 5 / 100 ≤ 1 / 2) :
    3 * (l - l ^ 3 / 6 - u ^ 5 / 100) - 4 * (l - l ^ 3 / 6 - u ^ 5 / 100) ^ 3 ≤
      Real.sin (3 * y) ∧
      Real.sin (3 * y) ≤
        3 * (u - u ^ 3 / 6 + u ^ 5 / 100) - 4 * (u - u ^ 3 / 6 + u ^ 5 / 100) ^ 3 := by
  have hy0 : 0 ≤ y := hl0.trans hly
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hsb := Real.sin_bound hy1
  rw [abs_of_nonneg hy0, abs_le] at hsb
  have hpow : y ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hy0 hyu 5
  have hpoly_lo : l - l ^ 3 / 6 ≤ y - y ^ 3 / 6 := by
    have hfac : (y - y ^ 3 / 6) - (l - l ^ 3 / 6) =
        (y - l) * (1 - (l ^ 2 + l * y + y ^ 2) / 6) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hly) (show 0 ≤ 1 - (l ^ 2 + l * y + y ^ 2) / 6 by
      nlinarith)]
  have hpoly_hi : y - y ^ 3 / 6 ≤ u - u ^ 3 / 6 := by
    have hfac : (u - u ^ 3 / 6) - (y - y ^ 3 / 6) =
        (u - y) * (1 - (y ^ 2 + y * u + u ^ 2) / 6) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hyu) (show 0 ≤ 1 - (y ^ 2 + y * u + u ^ 2) / 6 by
      nlinarith)]
  set L : ℝ := l - l ^ 3 / 6 - u ^ 5 / 100
  set U : ℝ := u - u ^ 3 / 6 + u ^ 5 / 100
  set s : ℝ := Real.sin y
  have hsL : L ≤ s := by dsimp only [L]; linarith
  have hsU : s ≤ U := by dsimp only [U]; linarith
  rw [Real.sin_three_mul y]
  refine ⟨?_, ?_⟩
  · have hfac : (3 * s - 4 * s ^ 3) - (3 * L - 4 * L ^ 3) =
        (s - L) * (3 - 4 * (L ^ 2 + L * s + s ^ 2)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hsL) (show 0 ≤ 3 - 4 * (L ^ 2 + L * s + s ^ 2) by
      nlinarith)]
  · have hfac : (3 * U - 4 * U ^ 3) - (3 * s - 4 * s ^ 3) =
        (U - s) * (3 - 4 * (s ^ 2 + s * U + U ^ 2)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hsU) (show 0 ≤ 3 - 4 * (s ^ 2 + s * U + U ^ 2) by
      nlinarith)]

private theorem limitVelocityRatio_neg_inv_bound_via_three (n target : ℝ) (hn : 5 ≤ n)
    (hlo : |(-1 / n + (1 / 2 : ℝ) *
      (3 * ((2 * (3141592 / 1000000 : ℝ) / (3 * n)) -
        (2 * (3141592 / 1000000 : ℝ) / (3 * n)) ^ 3 / 6 -
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 5 / 100) -
       4 * ((2 * (3141592 / 1000000 : ℝ) / (3 * n)) -
        (2 * (3141592 / 1000000 : ℝ) / (3 * n)) ^ 3 / 6 -
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 5 / 100) ^ 3)) - target| < 1 / 1000)
    (hhi : |(-1 / n + (1 / 2 : ℝ) *
      (3 * ((2 * (3141593 / 1000000 : ℝ) / (3 * n)) -
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 3 / 6 +
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 5 / 100) -
       4 * ((2 * (3141593 / 1000000 : ℝ) / (3 * n)) -
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 3 / 6 +
        (2 * (3141593 / 1000000 : ℝ) / (3 * n)) ^ 5 / 100) ^ 3)) - target| < 1 / 1000) :
    |limitVelocityRatio (-1 / n) - target| < 1 / 1000 := by
  have hn0 : n ≠ 0 := by linarith
  have h3n : 0 < 3 * n := by linarith
  set l : ℝ := 2 * (3141592 / 1000000 : ℝ) / (3 * n)
  set u : ℝ := 2 * (3141593 / 1000000 : ℝ) / (3 * n)
  set y : ℝ := 2 * Real.pi / (3 * n)
  have hl0 : 0 ≤ l := by positivity
  have hly : l ≤ y := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_d6]) h3n.le
  have hyu : y ≤ u := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d6]) h3n.le
  have hu_le : u ≤ 42 / 100 := by
    have hdiv : u ≤ 2 * (3141593 / 1000000 : ℝ) / (3 * 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hu : u ≤ 1 / 2 := by linarith
  have hlu_ratio : (99 / 100 : ℝ) * u ≤ l := by
    dsimp [l, u]
    rw [show (99 / 100 : ℝ) * (2 * (3141593 / 1000000 : ℝ) / (3 * n)) =
        (99 / 100 * 2 * (3141593 / 1000000 : ℝ)) / (3 * n) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) h3n.le
  have hl_le_u : l ≤ u := hly.trans hyu
  have hu0 : 0 ≤ u := hl0.trans hl_le_u
  have hL0 : 0 ≤ l - l ^ 3 / 6 - u ^ 5 / 100 := by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hu_pow3 : u ^ 3 = u * u ^ 2 := by ring
    have hu_pow5 : u ^ 5 = u * u ^ 2 * u ^ 2 := by ring
    have hu_pow : u ^ 3 ≤ u * (1 / 4) := by nlinarith
    have hu_pow5' : u ^ 5 ≤ u * (1 / 16) := by nlinarith
    have hl_pow3 : l ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hl0 hl_le_u 3
    linarith
  have hU : u - u ^ 3 / 6 + u ^ 5 / 100 ≤ 1 / 2 := by
    have hu_pow3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu_pow5 : u ^ 5 ≤ (42 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu_le 5
    linarith [show ((42 / 100 : ℝ) ^ 5) / 100 ≤ 1 / 100 by norm_num]
  obtain ⟨hs_lo, hs_hi⟩ := sin_three_mul_bounds hl0 hly hyu hu hL0 hU
  have harg : 2 * Real.pi / n = 3 * y := by dsimp [y]; field_simp
  rw [limitVelocityRatio_neg_inv n hn0, harg]
  rw [abs_lt] at hlo hhi ⊢
  constructor <;> linarith

/-- Rational certificate at $\alpha = -1/5$ (reported `0.276`). -/
theorem table1_n5_bound : |limitVelocityRatio (-1 / 5) - (276 / 1000 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 5 (276 / 1000) (by norm_num)
    (by norm_num) (by norm_num)

/-- Rational certificate at $\alpha = -1/7$ (reported `0.248`). -/
theorem table1_n7_bound : |limitVelocityRatio (-1 / 7) - (248 / 1000 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 7 (248 / 1000) (by norm_num)
    (by norm_num) (by norm_num)

/-- Rational certificate at $\alpha = -1/9$ (reported `0.21`). -/
theorem table1_n9_bound : |limitVelocityRatio (-1 / 9) - (21 / 100 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 9 (21 / 100) (by norm_num)
    (by norm_num) (by norm_num)

/-- Rational certificate at $\alpha = -1/10$ (reported `0.194`). -/
theorem table1_n10_bound : |limitVelocityRatio (-1 / 10) - (194 / 1000 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 10 (194 / 1000) (by norm_num)
    (by norm_num) (by norm_num)

/-- Rational certificate at $\alpha = -1/11$ (reported `0.179`). -/
theorem table1_n11_bound : |limitVelocityRatio (-1 / 11) - (179 / 1000 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 11 (179 / 1000) (by norm_num)
    (by norm_num) (by norm_num)

/-- Rational certificate at $\alpha = -1/118$ (reported `0.018`). -/
theorem table1_n118_bound : |limitVelocityRatio (-1 / 118) - (18 / 1000 : ℝ)| < 1 / 1000 :=
  limitVelocityRatio_neg_inv_bound_via_three 118 (18 / 1000) (by norm_num)
    (by norm_num) (by norm_num)

end Table1

end Papers.arxiv_2408_06162
