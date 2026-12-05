module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12831.CylindricalClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Complete Local Classification of Constant-Curvature Cylindrical Surfaces

Complete local 4-branch classification of non-planar constant-curvature cylindrical surfaces with
rulings orthogonal to `euclid3UnitZ`, formalized under standard Lean axioms.

## Main declarations

* `xzCylindrical_constant_curvature_classification` (Cor. 3.3 `\label{c-cyl}` full 4-branch local
  classification for `K > 0` `cosh`/`sinh`, `K = 0`, and `K < 0`).

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 3, Corollary 3.3 (`\label{c-cyl}`, lines 323–344):
    `xzCylindrical_constant_curvature_classification`.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold MeasureTheory Module ParametricSurface Set
  TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Part 1: Riccati ODE uniqueness and 4-branch local classification (Corollary 3.3) -/

private theorem diffAt_of_contDiffOn' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ f t := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)

private theorem diffAt_deriv_of_contDiffOn' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F} (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.contDiffAt (hs.mem_nhds ht)).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)

private theorem riccati_unique_of_eq {a b K : ℝ} {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ∀ s ∈ Ioo a b, HasDerivAt w₁ (w₁ s ^ 2 - 2 * K) s)
    (hw₂ : ∀ s ∈ Ioo a b, HasDerivAt w₂ (w₂ s ^ 2 - 2 * K) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) (heq : w₁ s₀ = w₂ s₀) :
    ∀ s ∈ Ioo a b, w₁ s = w₂ s := by
  have hsum_cont : ContinuousOn (fun t ↦ w₁ t + w₂ t) (Ioo a b) := fun t ht ↦
    ((hw₁ t ht).continuousAt.add (hw₂ t ht).continuousAt).continuousWithinAt
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-(∫ t in s₀..s, (w₁ t + w₂ t))) * (w₁ s - w₂ s)
  have hΦ : ∀ s ∈ Ioo a b, HasDerivAt Φ 0 s := by
    intro s hs
    have hsub : uIcc s₀ s ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hs₀ hs
    have hint : IntervalIntegrable (fun t ↦ w₁ t + w₂ t) volume s₀ s :=
      (hsum_cont.mono hsub).intervalIntegrable
    have hca : ContinuousAt (fun t ↦ w₁ t + w₂ t) s :=
      (hw₁ s hs).continuousAt.add (hw₂ s hs).continuousAt
    have hmeas : StronglyMeasurableAtFilter (fun t ↦ w₁ t + w₂ t) (𝓝 s) volume :=
      hsum_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hI : HasDerivAt (fun u ↦ ∫ t in s₀..u, (w₁ t + w₂ t)) (w₁ s + w₂ s) s :=
      (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hca).hasDerivAt
    have hexp : HasDerivAt (fun u ↦ Real.exp (-(∫ t in s₀..u, (w₁ t + w₂ t))))
        (Real.exp (-(∫ t in s₀..s, (w₁ t + w₂ t))) * -(w₁ s + w₂ s)) s := by
      simpa [mul_comm] using hI.neg.exp
    convert hexp.mul ((hw₁ s hs).fun_sub (hw₂ s hs)) using 1; ring
  intro s hs
  have hconst : Φ s = Φ s₀ := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hΦ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hΦ t ht).deriv) hs hs₀
  have hΦ0 : Φ s₀ = 0 := by simp [Φ, heq]
  rw [hΦ0] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _))

private theorem riccati_ne_equilibrium_of_ne_at {a b K : ℝ} {w : ℝ → ℝ}
    (hw : ∀ s ∈ Ioo a b, HasDerivAt w (w s ^ 2 - 2 * K) s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hne : w s₀ ^ 2 - 2 * K ≠ 0) : ∀ s ∈ Ioo a b, w s ^ 2 - 2 * K ≠ 0 := by
  intro s₁ hs₁ h0
  have heq := riccati_unique_of_eq hw
    (fun t _ ↦ (hasDerivAt_const t (w s₁)).congr_deriv h0.symm) hs₁ rfl s₀ hs₀
  exact hne (by rw [heq]; exact h0)

private theorem exists_const_sign_on_Ioo {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo a b)) (hne : ∀ s ∈ Ioo a b, g s ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ Ioo a b, 0 < ε * g s := by
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
    rcases lt_or_gt_of_ne (hne s hs) with hs_neg | hs_pos
    · linarith
    · exfalso
      rcases isPreconnected_Ioo.intermediate_value hm hs hg ⟨hneg.le, hs_pos.le⟩ with ⟨t, ht, hgt⟩
      exact hne t ht hgt
  · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
    rcases lt_or_gt_of_ne (hne s hs) with hs_neg | hs_pos
    · exfalso
      rcases isPreconnected_Ioo.intermediate_value hs hm hg ⟨hs_neg.le, hpos.le⟩ with ⟨t, ht, hgt⟩
      exact hne t ht hgt
    · linarith

private theorem integrate_sign_sq_eq_on_Ioo {a b : ℝ} (hab : a < b) {x x₀ : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hx₀ : ContDiffOn ℝ ∞ x₀ (Ioo a b))
    (hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0)
    (hsq : ∀ s ∈ Ioo a b, deriv x s ^ 2 = deriv x₀ s ^ 2) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ c₀ : ℝ, ∀ s ∈ Ioo a b, x s = c₀ + ε * x₀ s := by
  have hx₀' : ∀ s ∈ Ioo a b, deriv x₀ s ≠ 0 := fun s hs h0 ↦
    hx' s hs (sq_eq_zero_iff.mp ((hsq s hs).trans (by rw [h0]; norm_num)))
  have hcont : ContinuousOn (fun s ↦ deriv x s / deriv x₀ s) (Ioo a b) := fun s hs ↦
    ((diffAt_deriv_of_contDiffOn' isOpen_Ioo hx hs).continuousAt.div
      (diffAt_deriv_of_contDiffOn' isOpen_Ioo hx₀ hs).continuousAt (hx₀' s hs)).continuousWithinAt
  have hne : ∀ s ∈ Ioo a b, deriv x s / deriv x₀ s ≠ 0 := fun s hs ↦
    div_ne_zero (hx' s hs) (hx₀' s hs)
  obtain ⟨ε, hε, hpos⟩ := exists_const_sign_on_Ioo hab hcont hne
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hderiv_eq : ∀ s ∈ Ioo a b, deriv (fun t ↦ x t - ε * x₀ t) s = 0 := by
    intro s hs
    have hdx := (diffAt_of_contDiffOn' isOpen_Ioo hx hs).hasDerivAt
    have hdx₀ := (diffAt_of_contDiffOn' isOpen_Ioo hx₀ hs).hasDerivAt
    rw [(hdx.fun_sub (hdx₀.const_mul ε)).deriv]
    have hfac : (deriv x s - ε * deriv x₀ s) * (deriv x s + ε * deriv x₀ s) = 0 := by
      linear_combination hsq s hs - deriv x₀ s ^ 2 * hε_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact h1
    · exfalso
      have hp := hpos s hs
      have hdiv : ε * (deriv x s / deriv x₀ s) =
          (ε * deriv x s * deriv x₀ s) / deriv x₀ s ^ 2 := by
        field_simp [hx₀' s hs]
      rw [hdiv, div_pos_iff_of_pos_right (sq_pos_of_ne_zero (hx₀' s hs))] at hp
      have hprod : ε * deriv x s * deriv x₀ s = -(deriv x₀ s ^ 2) := by
        linear_combination ε * deriv x₀ s * h2 - deriv x₀ s ^ 2 * hε_sq
      nlinarith [sq_pos_of_ne_zero (hx₀' s hs)]
  have hdiff_sub : DifferentiableOn ℝ (fun t ↦ x t - ε * x₀ t) (Ioo a b) :=
    (hx.differentiableOn (by simp)).sub ((hx₀.differentiableOn (by simp)).const_mul ε)
  obtain ⟨c₀, hc₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_sub
    hderiv_eq
  exact ⟨ε, hε, c₀, fun s hs ↦ by linarith [hc₀ s hs]⟩

private theorem integrate_deriv_eq_on_Ioo {a b : ℝ} {z z₁ : ℝ → ℝ}
    (hz : ContDiffOn ℝ ∞ z (Ioo a b)) (hz₁ : ContDiffOn ℝ ∞ z₁ (Ioo a b))
    (hdz : ∀ s ∈ Ioo a b, deriv z s = deriv z₁ s) :
    ∃ z₀ : ℝ, ∀ s ∈ Ioo a b, z s = z₀ + z₁ s := by
  obtain ⟨z₀, hz₀⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (hz.differentiableOn (by simp)) (hz₁.differentiableOn (by simp)) hdz
  exact ⟨z₀, fun s hs ↦ (hz₀ hs).trans (add_comm _ _)⟩

private theorem classify_pos_cosh_branch {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0)
    (hric : ∀ s ∈ Ioo a b, deriv (deriv z) s = deriv z s ^ 2 - 2 * K)
    (hlt_at : |deriv z ((a + b) / 2)| < Real.sqrt (2 * K)) :
    ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, s - c ∈ cylPosCoshDomain K ∧
        x s = x₀ + ε * cylPosCoshX K (s - c) ∧ z s = z₀ + cylPosCoshZ K (s - c) := by
  let α := Real.sqrt (2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  set s₀ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let u₀ := deriv z s₀ / α
  have hu₀_abs : |u₀| < 1 := by
    dsimp [u₀]; rw [abs_div, abs_of_pos hα, div_lt_one hα]; exact hlt_at
  have hu₀_mem : u₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hu₀_abs
  let c := s₀ + Real.artanh u₀ / α
  let z₁ : ℝ → ℝ := fun t ↦ cylPosCoshZ K (t - c)
  have hz₁_deriv : ∀ t : ℝ, HasDerivAt z₁ (-α * Real.tanh (α * (t - c))) t := fun t ↦ by
    refine ((hasDerivAt_cylPosCoshZ K (t - c)).comp t
      ((hasDerivAt_id t).fun_sub (hasDerivAt_const t c))).congr_deriv ?_
    dsimp [α]; ring
  have hz₁_ric : ∀ t : ℝ, HasDerivAt (deriv z₁) (deriv z₁ t ^ 2 - 2 * K) t := by
    intro t
    have hfn : deriv z₁ = fun r ↦ deriv (cylPosCoshZ K) (r - c) := funext fun r ↦ by
      rw [(hz₁_deriv r).deriv, deriv_cylPosCoshZ]
    have hhd : HasDerivAt (fun r ↦ deriv (cylPosCoshZ K) (r - c))
        (deriv (deriv (cylPosCoshZ K)) (t - c) * (1 - 0)) t :=
      ((diffAt_deriv_of_contDiffOn' isOpen_univ (contDiff_cylPosCoshZ K).contDiffOn
        (mem_univ _)).hasDerivAt).comp t ((hasDerivAt_id t).fun_sub (hasDerivAt_const t c))
    rw [hfn]; refine hhd.congr_deriv ?_
    rw [sub_zero, mul_one, deriv_deriv_cylPosCoshZ hK.le (t - c), deriv_cylPosCoshZ]
    dsimp only; rw [deriv_cylPosCoshZ]
  have hinit : deriv z s₀ = deriv z₁ s₀ := by
    rw [(hz₁_deriv s₀).deriv]
    have harg : α * (s₀ - c) = -Real.artanh u₀ := by
      dsimp [c]; field_simp [hα.ne']; ring
    rw [harg, Real.tanh_neg, Real.tanh_artanh hu₀_mem]
    dsimp [u₀]; field_simp [hα.ne']
  have hdz_eq : ∀ s ∈ Ioo a b, deriv z s = deriv z₁ s :=
    riccati_unique_of_eq
      (fun s hs ↦ by
        rw [← hric s hs]
        exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt)
      (fun s _ ↦ hz₁_ric s) hs₀ hinit
  have hdom : ∀ s ∈ Ioo a b, s - c ∈ cylPosCoshDomain K := by
    intro s hs
    rw [mem_cylPosCoshDomain_iff]
    have hdz_val : deriv z s = -α * Real.tanh (α * (s - c)) := by
      rw [hdz_eq s hs, (hz₁_deriv s).deriv]
    have hx_pos : 0 < deriv x s ^ 2 := sq_pos_of_ne_zero (hx' s hs)
    have hsq : deriv z s ^ 2 = 2 * K * Real.tanh (α * (s - c)) ^ 2 := by
      rw [hdz_val]; linear_combination Real.tanh (α * (s - c)) ^ 2 * hα_sq
    linarith [hunit s hs]
  have hz₁_cd : ContDiffOn ℝ ∞ z₁ (Ioo a b) :=
    (contDiff_cylPosCoshZ K).contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn
      fun _ _ ↦ mem_univ _
  obtain ⟨z₀, hz₀⟩ := integrate_deriv_eq_on_Ioo hz hz₁_cd hdz_eq
  let x₁ : ℝ → ℝ := fun t ↦ cylPosCoshX K (t - c)
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ (Ioo a b) :=
    (contDiffOn_cylPosCoshX hK).comp (contDiff_id.sub contDiff_const).contDiffOn hdom
  have hx₁_sq : ∀ s ∈ Ioo a b, deriv x s ^ 2 = deriv x₁ s ^ 2 := by
    intro s hs
    have hhd := (hasDerivAt_cylPosCoshX hK (hdom s hs)).comp s
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c))
    change HasDerivAt x₁ _ s at hhd
    have hdom_s := mem_cylPosCoshDomain_iff.mp (hdom s hs)
    rw [hhd.deriv, sub_zero, mul_one, Real.sq_sqrt (by linarith)]
    have hdz_val : deriv z s = -α * Real.tanh (α * (s - c)) := by
      rw [hdz_eq s hs, (hz₁_deriv s).deriv]
    have hdz_sq : deriv z s ^ 2 = 2 * K * Real.tanh (α * (s - c)) ^ 2 := by
      rw [hdz_val]; linear_combination Real.tanh (α * (s - c)) ^ 2 * hα_sq
    linarith [hunit s hs]
  obtain ⟨ε, hε, x₀, hx₀⟩ := integrate_sign_sq_eq_on_Ioo hab hx hx₁_cd hx' hx₁_sq
  exact ⟨ε, x₀, z₀, c, hε, fun s hs ↦ ⟨hdom s hs, hx₀ s hs, hz₀ s hs⟩⟩

private theorem classify_pos_sinh_branch {a b K : ℝ} (hab : a < b) (hK : 0 < K)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0)
    (hric : ∀ s ∈ Ioo a b, deriv (deriv z) s = deriv z s ^ 2 - 2 * K)
    (hgt_at : Real.sqrt (2 * K) < |deriv z ((a + b) / 2)|) :
    K < 1 / 2 ∧ ∃ (r₀ : ℝ), r₀ ∈ cylPosSinhDomain K ∧
      ∃ (ε σ x₀ z₀ c : ℝ), (ε = 1 ∨ ε = -1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylPosSinhDomain K ∧
        x s = x₀ + ε * cylPosSinhX r₀ K (σ * (s - c)) ∧
        z s = z₀ + cylPosSinhZ K (σ * (s - c)) := by
  let α := Real.sqrt (2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  set s₀ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hgt_all : ∀ s ∈ Ioo a b, α < |deriv z s| := by
    intro s hs
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn (fun t ↦ |deriv z t|) (Ioo a b) := fun t ht ↦
      (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz ht).continuousAt.abs.continuousWithinAt
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨t, ht, hzt⟩ := isPreconnected_Ioo.intermediate_value hs hs₀ hcont
        ⟨hlt.le, hgt_at.le⟩
      have hsq : deriv z t ^ 2 - 2 * K = 0 := by
        dsimp only at hzt
        have h1 : |deriv z t| ^ 2 = α ^ 2 := by rw [hzt]
        rw [sq_abs, hα_sq] at h1; linarith
      have hne_s₀ : deriv z s₀ ^ 2 - 2 * K ≠ 0 := by
        have h1 : α ^ 2 < |deriv z s₀| ^ 2 := pow_lt_pow_left₀ hgt_at hα.le two_ne_zero
        rw [hα_sq, sq_abs] at h1; linarith
      exact riccati_ne_equilibrium_of_ne_at (fun r hr ↦ by
        rw [← hric r hr]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hr).hasDerivAt)
        hs₀ hne_s₀ t ht hsq
    · have hsq : deriv z s ^ 2 - 2 * K = 0 := by
        have h1 : |deriv z s| ^ 2 = α ^ 2 := by rw [heq]
        rw [sq_abs, hα_sq] at h1; linarith
      have hne_s₀ : deriv z s₀ ^ 2 - 2 * K ≠ 0 := by
        have h1 : α ^ 2 < |deriv z s₀| ^ 2 := pow_lt_pow_left₀ hgt_at hα.le two_ne_zero
        rw [hα_sq, sq_abs] at h1; linarith
      exact riccati_ne_equilibrium_of_ne_at (fun r hr ↦ by
        rw [← hric r hr]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hr).hasDerivAt)
        hs₀ hne_s₀ s hs hsq
  have hdz_ne : ∀ s ∈ Ioo a b, deriv z s ≠ 0 := fun s hs ↦
    abs_pos.mp (lt_trans hα (hgt_all s hs))
  have hK1 : K < 1 / 2 := by
    have h1 : α ^ 2 < |deriv z s₀| ^ 2 := pow_lt_pow_left₀ hgt_at hα.le two_ne_zero
    rw [hα_sq, sq_abs] at h1
    nlinarith [hunit s₀ hs₀, sq_nonneg (deriv x s₀)]
  have hu_mem : ∀ s ∈ Ioo a b, -α / deriv z s ∈ Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_neg, abs_of_pos hα, div_lt_one (abs_pos.mpr (hdz_ne s hs))]
    exact hgt_all s hs
  have hc_const : ∃ c : ℝ, ∀ s ∈ Ioo a b, s - Real.artanh (-α / deriv z s) / α = c := by
    let ψ : ℝ → ℝ := fun s ↦ s - Real.artanh (-α / deriv z s) / α
    have hψ_deriv : ∀ s ∈ Ioo a b, HasDerivAt ψ 0 s := by
      intro s hs
      have hw : HasDerivAt (deriv z) (deriv z s ^ 2 - 2 * K) s := by
        rw [← hric s hs]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt
      have hquot : HasDerivAt (fun t ↦ -α / deriv z t)
          ((0 * deriv z s - -α * (deriv z s ^ 2 - 2 * K)) / deriv z s ^ 2) s :=
        (hasDerivAt_const s (-α)).fun_div hw (hdz_ne s hs)
      have hart : HasDerivAt (fun t ↦ Real.artanh (-α / deriv z t))
          ((1 - (-α / deriv z s) ^ 2)⁻¹ *
            ((0 * deriv z s - -α * (deriv z s ^ 2 - 2 * K)) / deriv z s ^ 2)) s :=
        hquot.artanh (hu_mem s hs)
      refine ((hasDerivAt_id s).fun_sub (hart.div_const α)).congr_deriv ?_
      have hden_ne : deriv z s ^ 2 - 2 * K ≠ 0 := by
        have h1 : α ^ 2 < |deriv z s| ^ 2 := pow_lt_pow_left₀ (hgt_all s hs) hα.le two_ne_zero
        rw [hα_sq, sq_abs] at h1; linarith
      have h1sub : 1 - (-α / deriv z s) ^ 2 = (deriv z s ^ 2 - 2 * K) / deriv z s ^ 2 := by
        rw [div_pow, neg_sq, hα_sq]; field_simp [hdz_ne s hs]
      rw [h1sub]; field_simp [hα.ne', hdz_ne s hs, hden_ne]; ring
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hψ_deriv s hs).deriv)
    exact ⟨c, fun s hs ↦ hc s hs⟩
  obtain ⟨c, hc⟩ := hc_const
  have hsc_eq : ∀ s ∈ Ioo a b, α * (s - c) = Real.artanh (-α / deriv z s) := fun s hs ↦ by
    have h1 : s - Real.artanh (-α / deriv z s) / α = c := hc s hs
    have h2 : α * (s - Real.artanh (-α / deriv z s) / α) = α * c := congrArg (α * ·) h1
    rw [mul_sub, mul_div_cancel₀ _ hα.ne'] at h2; linarith
  have hsc_ne : ∀ s ∈ Ioo a b, s - c ≠ 0 := fun s hs h0 ↦ by
    have h1 := hsc_eq s hs; rw [h0, mul_zero] at h1
    have hth := congrArg Real.tanh h1.symm
    rw [Real.tanh_artanh (hu_mem s hs), Real.tanh_zero] at hth
    exact div_ne_zero (neg_ne_zero.mpr hα.ne') (hdz_ne s hs) hth
  obtain ⟨σ, hσ, hσ_pos⟩ := exists_const_sign_on_Ioo hab (g := fun t : ℝ ↦ t - c)
    (continuous_id.sub continuous_const).continuousOn hsc_ne
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let z₁ : ℝ → ℝ := fun t ↦ cylPosSinhZ K (σ * (t - c))
  have hz₁_deriv : ∀ s ∈ Ioo a b, HasDerivAt z₁ (deriv z s) s := by
    intro s hs
    have hsc_d : HasDerivAt (fun t ↦ σ * (t - c)) σ s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c)).const_mul σ
    have hhd := (hasDerivAt_cylPosSinhZ hK (hσ_pos s hs)).comp s hsc_d
    refine hhd.congr_deriv ?_
    have hcs : (Real.cosh (α * (σ * (s - c))) / Real.sinh (α * (σ * (s - c)))) * σ =
        Real.cosh (α * (s - c)) / Real.sinh (α * (s - c)) := by
      rcases hσ with rfl | rfl
      · simp
      · rw [show α * (-1 * (s - c)) = -(α * (s - c)) by ring, Real.cosh_neg, Real.sinh_neg]; ring
    have hval : (-Real.sqrt (2 * K) *
          (Real.cosh (Real.sqrt (2 * K) * (σ * (s - c))) /
            Real.sinh (Real.sqrt (2 * K) * (σ * (s - c))))) * σ =
        -α * (Real.cosh (α * (s - c)) / Real.sinh (α * (s - c))) := by
      change (-α * (Real.cosh (α * (σ * (s - c))) / Real.sinh (α * (σ * (s - c))))) * σ = _
      linear_combination -α * hcs
    rw [hval, hsc_eq s hs, ← inv_div, ← Real.tanh_eq_sinh_div_cosh, Real.tanh_artanh (hu_mem s hs),
      inv_div]
    field_simp [hα.ne']
  have hz₁_cd : ContDiffOn ℝ ∞ z₁ (Ioo a b) :=
    (contDiffOn_cylPosSinhZ_Ioi hK).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hσ_pos
  obtain ⟨z₀, hz₀⟩ := integrate_deriv_eq_on_Ioo hz hz₁_cd fun s hs ↦ (hz₁_deriv s hs).deriv.symm
  have hdom : ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylPosSinhDomain K := by
    intro s hs
    rw [mem_cylPosSinhDomain_iff]
    refine ⟨hσ_pos s hs, ?_⟩
    have hsc_d : HasDerivAt (fun t ↦ σ * (t - c)) σ s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c)).const_mul σ
    have hdz_eq : deriv z s = (-α * (Real.cosh (α * (σ * (s - c))) /
        Real.sinh (α * (σ * (s - c))))) * σ :=
      (hz₁_deriv s hs).deriv.symm.trans
        ((hasDerivAt_cylPosSinhZ hK (hσ_pos s hs)).comp s hsc_d).deriv
    have hdz_sq : deriv z s ^ 2 =
        2 * K * (Real.cosh (α * (σ * (s - c))) ^ 2 / Real.sinh (α * (σ * (s - c))) ^ 2) := by
      rw [hdz_eq, mul_pow, hσ_sq, mul_one, mul_pow, div_pow, neg_sq]
      linear_combination (Real.cosh (α * (σ * (s - c))) ^ 2 /
        Real.sinh (α * (σ * (s - c))) ^ 2) * hα_sq
    have hsh_pos : 0 < Real.sinh (α * (σ * (s - c))) :=
      Real.sinh_pos_iff.mpr (mul_pos hα (hσ_pos s hs))
    have hx_pos : 0 < deriv x s ^ 2 := sq_pos_of_ne_zero (hx' s hs)
    have hdz_mul : deriv z s ^ 2 * Real.sinh (α * (σ * (s - c))) ^ 2 =
        2 * K * Real.cosh (α * (σ * (s - c))) ^ 2 := by
      rw [hdz_sq, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero 2 hsh_pos.ne')]
    have hdz_lt1 : deriv z s ^ 2 < 1 := by linarith [hunit s hs]
    have hlt := mul_lt_mul_of_pos_right hdz_lt1 (pow_pos hsh_pos 2)
    rw [hdz_mul, one_mul] at hlt
    exact hlt
  let r₀ := σ * (s₀ - c)
  have hr₀ : r₀ ∈ cylPosSinhDomain K := hdom s₀ hs₀
  let x₁ : ℝ → ℝ := fun t ↦ cylPosSinhX r₀ K (σ * (t - c))
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ (Ioo a b) :=
    (contDiffOn_cylPosSinhX hK hK1 hr₀).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hdom
  have hx₁_sq : ∀ s ∈ Ioo a b, deriv x s ^ 2 = deriv x₁ s ^ 2 := by
    intro s hs
    have hsc_d : HasDerivAt (fun t ↦ σ * (t - c)) σ s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c)).const_mul σ
    have hhd := (hasDerivAt_cylPosSinhX hK hK1 hr₀ (hdom s hs)).comp s hsc_d
    change HasDerivAt x₁ _ s at hhd
    have hs_mem := mem_cylPosSinhDomain_iff.mp (hdom s hs)
    have hsh_pos : 0 < Real.sinh (α * (σ * (s - c))) :=
      Real.sinh_pos_iff.mpr (mul_pos hα hs_mem.1)
    have hrad : 0 ≤ 1 - 2 * K * (Real.cosh (α * (σ * (s - c))) /
        Real.sinh (α * (σ * (s - c)))) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, sub_nonneg, div_le_one (by positivity)]
      exact hs_mem.2.le
    rw [hhd.deriv, mul_pow, hσ_sq, mul_one, Real.sq_sqrt hrad]
    have hdz_eq : deriv z s = (-α * (Real.cosh (α * (σ * (s - c))) /
        Real.sinh (α * (σ * (s - c))))) * σ :=
      (hz₁_deriv s hs).deriv.symm.trans
        ((hasDerivAt_cylPosSinhZ hK (hσ_pos s hs)).comp s hsc_d).deriv
    have hdz_sq : deriv z s ^ 2 =
        2 * K * (Real.cosh (α * (σ * (s - c))) / Real.sinh (α * (σ * (s - c)))) ^ 2 := by
      rw [hdz_eq, mul_pow, hσ_sq, mul_one]
      linear_combination (Real.cosh (α * (σ * (s - c))) /
        Real.sinh (α * (σ * (s - c)))) ^ 2 * hα_sq
    linarith [hunit s hs]
  obtain ⟨ε, hε, x₀, hx₀⟩ := integrate_sign_sq_eq_on_Ioo hab hx hx₁_cd hx' hx₁_sq
  exact ⟨hK1, r₀, hr₀, ε, σ, x₀, z₀, c, hε, hσ, fun s hs ↦ ⟨hdom s hs, hx₀ s hs, hz₀ s hs⟩⟩

private theorem classify_zero_branch {a b : ℝ} (hab : a < b)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0)
    (hric : ∀ s ∈ Ioo a b, deriv (deriv z) s = deriv z s ^ 2)
    (hne_at : ∀ s ∈ Ioo a b, deriv z s ≠ 0) :
    ∃ ε σ x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylZeroDomain ∧
        x s = x₀ + ε * cylZeroX 1 (σ * (s - c)) ∧
        z s = z₀ + cylZeroZ (σ * (s - c)) := by
  let ψ : ℝ → ℝ := fun s ↦ s + 1 / deriv z s
  have hψ_deriv : ∀ s ∈ Ioo a b, HasDerivAt ψ 0 s := by
    intro s hs
    have hw : HasDerivAt (deriv z) (deriv z s ^ 2) s := by
      rw [← hric s hs]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt
    have hinv := (hasDerivAt_const s (1 : ℝ)).fun_div hw (hne_at s hs)
    refine ((hasDerivAt_id s).fun_add hinv).congr_deriv ?_
    field_simp [hne_at s hs]; ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hψ_deriv s hs).deriv)
  have hdz_form : ∀ s ∈ Ioo a b, s - c = -(1 / deriv z s) := fun s hs ↦ by
    have h1 : s + 1 / deriv z s = c := hc s hs
    linarith
  have hsc_ne : ∀ s ∈ Ioo a b, s - c ≠ 0 := fun s hs ↦ by
    rw [hdz_form s hs]; exact neg_ne_zero.mpr (one_div_ne_zero (hne_at s hs))
  obtain ⟨σ, hσ, hσ_pos⟩ := exists_const_sign_on_Ioo hab (g := fun t : ℝ ↦ t - c)
    (continuous_id.sub continuous_const).continuousOn hsc_ne
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdom : ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylZeroDomain := by
    intro s hs
    rw [mem_cylZeroDomain_iff]
    have hx_pos : 0 < deriv x s ^ 2 := sq_pos_of_ne_zero (hx' s hs)
    have hdz_sq_lt : deriv z s ^ 2 < 1 := by linarith [hunit s hs]
    have hsc_sq : (σ * (s - c)) ^ 2 = 1 / deriv z s ^ 2 := by
      rw [mul_pow, hσ_sq, one_mul, hdz_form s hs]; ring
    have hgt1 : 1 < (σ * (s - c)) ^ 2 := by
      rw [hsc_sq, one_lt_div (sq_pos_of_ne_zero (hne_at s hs))]; exact hdz_sq_lt
    nlinarith [hσ_pos s hs]
  let z₁ : ℝ → ℝ := fun t ↦ cylZeroZ (σ * (t - c))
  have hz₁_deriv : ∀ s ∈ Ioo a b, HasDerivAt z₁ (deriv z s) s := by
    intro s hs
    have hsc_d : HasDerivAt (fun t ↦ σ * (t - c)) σ s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c)).const_mul σ
    have hhd := (hasDerivAt_cylZeroZ (hσ_pos s hs).ne').comp s hsc_d
    refine hhd.congr_deriv ?_
    have hsc := hdz_form s hs
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hsc]; field_simp [hσ_ne, hne_at s hs]
  have hz₁_cd : ContDiffOn ℝ ∞ z₁ (Ioo a b) :=
    contDiffOn_cylZeroZ.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hdom
  obtain ⟨z₀, hz₀⟩ := integrate_deriv_eq_on_Ioo hz hz₁_cd fun s hs ↦ (hz₁_deriv s hs).deriv.symm
  let x₁ : ℝ → ℝ := fun t ↦ cylZeroX 1 (σ * (t - c))
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ (Ioo a b) :=
    (contDiffOn_cylZeroX 1).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hdom
  have hx₁_sq : ∀ s ∈ Ioo a b, deriv x s ^ 2 = deriv x₁ s ^ 2 := by
    intro s hs
    have hsc_d : HasDerivAt (fun t ↦ σ * (t - c)) σ s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c)).const_mul σ
    have h1_lt : 1 < σ * (s - c) := mem_cylZeroDomain_iff.mp (hdom s hs)
    have hhd := (hasDerivAt_cylZeroX 1 h1_lt).comp s hsc_d
    change HasDerivAt x₁ _ s at hhd
    have hsc_ne0 : σ * (s - c) ≠ 0 := (hσ_pos s hs).ne'
    have hsq : Real.sqrt ((σ * (s - c)) ^ 2 - 1) ^ 2 = (σ * (s - c)) ^ 2 - 1 :=
      Real.sq_sqrt (by nlinarith)
    rw [hhd.deriv, mul_pow, hσ_sq, mul_one, div_pow, mul_pow, neg_sq, one_pow, one_mul, hsq]
    have hdz_eq : deriv z s = (-1 / (σ * (s - c))) * σ :=
      (hz₁_deriv s hs).deriv.symm.trans ((hasDerivAt_cylZeroZ hsc_ne0).comp s hsc_d).deriv
    have hdz_sq : deriv z s ^ 2 = 1 / (σ * (s - c)) ^ 2 := by
      rw [hdz_eq, mul_pow, hσ_sq, mul_one, div_pow, neg_sq, one_pow]
    have hx_rhs : ((σ * (s - c)) ^ 2 - 1) / (σ * (s - c)) ^ 2 = 1 - deriv z s ^ 2 := by
      rw [hdz_sq, sub_div, div_self (pow_ne_zero 2 hsc_ne0)]
    linarith [hunit s hs]
  obtain ⟨ε, hε, x₀, hx₀⟩ := integrate_sign_sq_eq_on_Ioo hab hx hx₁_cd hx' hx₁_sq
  exact ⟨ε, σ, x₀, z₀, c, hε, hσ, fun s hs ↦ ⟨hdom s hs, hx₀ s hs, hz₀ s hs⟩⟩

private theorem classify_neg_branch {a b K : ℝ} (hab : a < b) (hK : K < 0)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0)
    (hric : ∀ s ∈ Ioo a b, deriv (deriv z) s = deriv z s ^ 2 - 2 * K) :
    ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, s - c ∈ cylNegDomain K ∧
        x s = x₀ + ε * cylNegX K (s - c) ∧ z s = z₀ + cylNegZ K (s - c) := by
  let α := Real.sqrt (-2 * K)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = -2 * K := Real.sq_sqrt (by linarith)
  let ψ : ℝ → ℝ := fun s ↦ s - Real.arctan (deriv z s / α) / α
  have hψ_deriv : ∀ s ∈ Ioo a b, HasDerivAt ψ 0 s := by
    intro s hs
    have hw : HasDerivAt (deriv z) (deriv z s ^ 2 - 2 * K) s := by
      rw [← hric s hs]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt
    have hdiv : HasDerivAt (fun t ↦ deriv z t / α) ((deriv z s ^ 2 - 2 * K) / α) s :=
      hw.div_const α
    refine ((hasDerivAt_id s).fun_sub (hdiv.arctan.div_const α)).congr_deriv ?_
    have hpos : 0 < deriv z s ^ 2 - 2 * K := by nlinarith [sq_nonneg (deriv z s)]
    have h1add : 1 + (deriv z s / α) ^ 2 = (deriv z s ^ 2 - 2 * K) / (-2 * K) := by
      rw [div_pow, hα_sq]; field_simp [hK.ne]; ring
    rw [h1add]; field_simp [hα.ne', hpos.ne', hK.ne]; rw [hα_sq]; ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hψ_deriv s hs).deriv)
  have hsc_eq : ∀ s ∈ Ioo a b, α * (s - c) = Real.arctan (deriv z s / α) := fun s hs ↦ by
    have h1 : s - Real.arctan (deriv z s / α) / α = c := hc s hs
    field_simp [hα.ne'] at h1; linarith
  have hstrip : ∀ s ∈ Ioo a b, |α * (s - c)| < Real.pi / 2 := fun s hs ↦ by
    rw [hsc_eq s hs, abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hdz_tan : ∀ s ∈ Ioo a b, deriv z s = α * Real.tan (α * (s - c)) := fun s hs ↦ by
    rw [hsc_eq s hs, Real.tan_arctan]; field_simp [hα.ne']
  have hdom : ∀ s ∈ Ioo a b, s - c ∈ cylNegDomain K := by
    intro s hs
    rw [mem_cylNegDomain_iff]
    refine ⟨hstrip s hs, ?_⟩
    have hx_pos : 0 < deriv x s ^ 2 := sq_pos_of_ne_zero (hx' s hs)
    have hdz_sq : deriv z s ^ 2 = -2 * K * Real.tan (α * (s - c)) ^ 2 := by
      rw [hdz_tan s hs]; linear_combination Real.tan (α * (s - c)) ^ 2 * hα_sq
    linarith [hunit s hs]
  let z₁ : ℝ → ℝ := fun t ↦ cylNegZ K (t - c)
  have hz₁_deriv : ∀ s ∈ Ioo a b, HasDerivAt z₁ (deriv z s) s := by
    intro s hs
    have hhd := (hasDerivAt_cylNegZ K (hstrip s hs)).comp s
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c))
    refine hhd.congr_deriv ?_
    rw [hdz_tan s hs]; dsimp [α]; ring
  have hz₁_cd : ContDiffOn ℝ ∞ z₁ (Ioo a b) :=
    (contDiffOn_cylNegZ K).comp (contDiff_id.sub contDiff_const).contDiffOn hdom
  obtain ⟨z₀, hz₀⟩ := integrate_deriv_eq_on_Ioo hz hz₁_cd fun s hs ↦ (hz₁_deriv s hs).deriv.symm
  let x₁ : ℝ → ℝ := fun t ↦ cylNegX K (t - c)
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ (Ioo a b) :=
    (contDiffOn_cylNegX hK).comp (contDiff_id.sub contDiff_const).contDiffOn hdom
  have hx₁_sq : ∀ s ∈ Ioo a b, deriv x s ^ 2 = deriv x₁ s ^ 2 := by
    intro s hs
    have hhd := (hasDerivAt_cylNegX hK (hdom s hs)).comp s
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s c))
    change HasDerivAt x₁ _ s at hhd
    have hdom_s := (mem_cylNegDomain_iff.mp (hdom s hs)).2
    rw [hhd.deriv, sub_zero, mul_one, Real.sq_sqrt (by linarith)]
    have hdz_sq : deriv z s ^ 2 = -2 * K * Real.tan (α * (s - c)) ^ 2 := by
      rw [hdz_tan s hs]; linear_combination Real.tan (α * (s - c)) ^ 2 * hα_sq
    linarith [hunit s hs]
  obtain ⟨ε, hε, x₀, hx₀⟩ := integrate_sign_sq_eq_on_Ioo hab hx hx₁_cd hx' hx₁_sq
  exact ⟨ε, x₀, z₀, c, hε, fun s hs ↦ ⟨hdom s hs, hx₀ s hs, hz₀ s hs⟩⟩

/-- **Complete 4-branch local classification of non-planar constant-curvature `xz`-cylindrical
surfaces**:
Let `(x, z)` be a smooth unit-speed generating curve on a nonempty open interval `Ioo a b` (`a < b`)
which is non-planar (`¬ IsPlanarXzCurveOn x z (Ioo a b)`), and suppose that the orthogonal-ruling
cylindrical surface `xzCylindricalSurface x z` has constant canonical snm-sectional curvature `K`
with respect to `euclid3UnitZ`. Then up to horizontal/vertical translations `(x₀, z₀)`, horizontal
reflection `ε ∈ {1, -1}`, and arc-length shift/reflection:
1. **`K > 0` (`cosh`-branch)**: `x(s) = x₀ + ε cylPosCoshX K (s - c)` and
   `z(s) = z₀ + cylPosCoshZ K (s - c)` with `s - c ∈ cylPosCoshDomain K`, OR
2. **`0 < K < 1 / 2` (`sinh`-branch)**: `K < 1 / 2`, `x(s) = x₀ + ε cylPosSinhX r₀ K (σ (s - c))`,
   and `z(s) = z₀ + cylPosSinhZ K (σ (s - c))` with `σ (s - c) ∈ cylPosSinhDomain K`, OR
3. **`K = 0`**: `x(s) = x₀ + ε cylZeroX 1 (σ (s - c))`
   (`= x₀ ± (arctan(√((σ(s - c))² - 1)) - √((σ(s - c))² - 1))`) and
   `z(s) = z₀ + cylZeroZ (σ (s - c))` with `σ (s - c) ∈ cylZeroDomain`, OR
4. **`K < 0`**: `x(s) = x₀ + ε cylNegX K (s - c)` and `z(s) = z₀ + cylNegZ K (s - c)` with
   `s - c ∈ cylNegDomain K`. -/
theorem xzCylindrical_constant_curvature_classification {a b K : ℝ} (hab : a < b)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hnonplanar : ¬ IsPlanarXzCurveOn x z (Ioo a b))
    {hσ : ContDiffOn ℝ ∞ (xzCylindricalSurface x z)
      (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (xzCylindricalSurface x z) q ≠ 0}
    (hK : ∀ p : cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (cylindricalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (xzCylindricalSurface x z) hσ hreg euclid3UnitZ p = K) :
    (0 < K ∧ ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, s - c ∈ cylPosCoshDomain K ∧
        x s = x₀ + ε * cylPosCoshX K (s - c) ∧ z s = z₀ + cylPosCoshZ K (s - c)) ∨
    (0 < K ∧ K < 1 / 2 ∧ ∃ (r₀ : ℝ), r₀ ∈ cylPosSinhDomain K ∧
      ∃ (ε σ x₀ z₀ c : ℝ), (ε = 1 ∨ ε = -1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylPosSinhDomain K ∧
        x s = x₀ + ε * cylPosSinhX r₀ K (σ * (s - c)) ∧
        z s = z₀ + cylPosSinhZ K (σ * (s - c))) ∨
    (K = 0 ∧ ∃ ε σ x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Ioo a b, σ * (s - c) ∈ cylZeroDomain ∧
        x s = x₀ + ε * cylZeroX 1 (σ * (s - c)) ∧ z s = z₀ + cylZeroZ (σ * (s - c))) ∨
    (K < 0 ∧ ∃ ε x₀ z₀ c : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo a b, s - c ∈ cylNegDomain K ∧
        x s = x₀ + ε * cylNegX K (s - c) ∧ z s = z₀ + cylNegZ K (s - c)) := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hric : ∀ s ∈ Ioo a b, deriv (deriv z) s = deriv z s ^ 2 - 2 * K :=
    (surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff
      (I := I) hx hz hunit hσ hreg K).mp hK
  have hnot_all_z''_zero : ¬ ∀ s ∈ Ioo a b, deriv (deriv z) s = 0 := fun hall ↦
    hnonplanar ((isPlanarXzCurveOn_iff_deriv_deriv_z_eq_zero isOpen_Ioo hx hz hunit).mpr hall)
  push Not at hnot_all_z''_zero
  obtain ⟨s_np, hs_np, hz''_ne⟩ := hnot_all_z''_zero
  have hne_eq : ∀ s ∈ Ioo a b, deriv z s ^ 2 - 2 * K ≠ 0 :=
    riccati_ne_equilibrium_of_ne_at
      (fun s hs ↦ by
        rw [← hric s hs]; exact (diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt)
      hs_np (by rwa [← hric s_np hs_np])
  have hx' : ∀ s ∈ Ioo a b, deriv x s ≠ 0 := by
    intro s hs h0
    have hdz_sq : deriv z s ^ 2 = 1 := by nlinarith [hunit s hs]
    have hd_sq : HasDerivAt (fun t ↦ deriv x t ^ 2 + deriv z t ^ 2)
        (2 * deriv x s * deriv (deriv x) s + 2 * deriv z s * deriv (deriv z) s) s := by
      convert (((diffAt_deriv_of_contDiffOn' isOpen_Ioo hx hs).hasDerivAt.pow 2).fun_add
        ((diffAt_deriv_of_contDiffOn' isOpen_Ioo hz hs).hasDerivAt.pow 2)) using 1
      push_cast; ring
    have hd_one := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hunit r hr)
    have horth := hd_sq.unique hd_one
    rw [h0, mul_zero, zero_mul, zero_add] at horth
    have hdz_ne : deriv z s ≠ 0 := fun hdz0 ↦ by rw [hdz0] at hdz_sq; norm_num at hdz_sq
    have hz''0 : deriv (deriv z) s = 0 :=
      (mul_eq_zero.mp horth).resolve_left (mul_ne_zero two_ne_zero hdz_ne)
    exact hne_eq s hs (by rw [← hric s hs]; exact hz''0)
  set s₀ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  rcases lt_trichotomy K 0 with hK_neg | rfl | hK_pos
  · exact Or.inr (Or.inr (Or.inr ⟨hK_neg, classify_neg_branch hab hK_neg hx hz hunit hx' hric⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, classify_zero_branch hab hx hz hunit hx'
      (fun s hs ↦ by simpa using hric s hs) fun s hs h0 ↦ hne_eq s hs (by simp [h0])⟩))
  · have hne_abs : |deriv z s₀| ≠ Real.sqrt (2 * K) := fun heq ↦ hne_eq s₀ hs₀ (by
      have h1 : |deriv z s₀| ^ 2 = Real.sqrt (2 * K) ^ 2 := by rw [heq]
      rw [sq_abs, Real.sq_sqrt (by positivity)] at h1; linarith)
    rcases lt_or_gt_of_ne hne_abs with hlt | hgt
    · exact Or.inl ⟨hK_pos, classify_pos_cosh_branch hab hK_pos hx hz hunit hx' hric hlt⟩
    · exact Or.inr (Or.inl ⟨hK_pos, classify_pos_sinh_branch hab hK_pos hx hz hunit hx' hric hgt⟩)

end

end Papers.arxiv_2405_12831

end
