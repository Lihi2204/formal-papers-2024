module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Preliminaries for Generalized Rosenau-KdV Travelling Waves

Basic properties of the monostable reaction function `g`, strict convexity from `f'' > 0`,
bounds and unique extremum `uBar` on `[u_+, u_-]`, and the partial-derivative monotonicity lemmas
for the eigenvalues `\chi_\pm` at `(u_+, 0)` and `\theta_+` at `(u_-, 0)`.

## Main declarations

- Reaction function properties: `reactionG_alt`, `reactionG_uPlus`, `reactionG_uMinus`,
  `contDiff_reactionG`, `strictConvexOn_of_iteratedDeriv_two_pos`, `reactionG_neg_on_Ioo`,
  `deriv_reactionG_uPlus_neg`, `deriv_reactionG_uMinus_pos`, `exists_unique_minimizer_reactionG`,
  `maxNegG_pos`, `linear_lower_bound_reactionG_left`, `linearThreshold_pos`,
  `linearThreshold_strictMono`, `integral_abs_reactionG_pos`.
- Eigenvalue monotonicity: `chiMinus_lt_chiPlus`, `chiPlus_lt_zero`,
  `hasDerivAt_chiPlus_delta`, `hasDerivAt_chiPlus_eps`, `hasDerivAt_chiMinus_delta`,
  `hasDerivAt_chiMinus_eps`, `chiPlus_strictAnti_delta`, `chiPlus_strictMono_eps`,
  `chiMinus_strictMono_delta`, `chiMinus_strictAnti_eps`, `thetaPlus_pos`,
  `hasDerivAt_thetaPlus_eps`, `hasDerivAt_thetaPlus_delta`, `thetaPlus_strictAnti_eps`,
  `thetaPlus_strictAnti_delta`.

## Source correspondence

- `MBCG.tex`, `\label{prelim}` (arXiv:2408.14631):
  - `(\ref{gv})`: `reactionG_alt`, `reactionG_neg_on_Ioo`.
  - Lemma `\label{rot}` (`(\ref{pd})`, `(\ref{pe})`): `hasDerivAt_chiPlus_delta`,
    `hasDerivAt_chiPlus_eps`, `hasDerivAt_chiMinus_delta`, `hasDerivAt_chiMinus_eps` and strict
    monotonicity corollaries.
  - Lemma `\label{rot1}` (`(\ref{thp})`): `hasDerivAt_thetaPlus_eps`,
    `hasDerivAt_thetaPlus_delta`, `thetaPlus_strictAnti_eps`, `thetaPlus_strictAnti_delta`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2408_14631

/-! ### 1. Convexity, Derivatives, and Sign Structure of `reactionG` -/

section ReactionG

/-- Alternative representation `g(v) = f(v) - f(u_+) - \lambda (v - u_+)`. -/
theorem reactionG_alt {f : ℝ → ℝ} {uPlus uMinus : ℝ} (hu : uPlus ≠ uMinus) (v : ℝ) :
    reactionG f uPlus uMinus v = f v - f uPlus - waveSpeed f uPlus uMinus * (v - uPlus) := by
  have hsub : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hu
  simp only [reactionG_apply, waveSpeed_apply]
  field_simp [hsub]
  ring

theorem reactionG_uMinus (f : ℝ → ℝ) (uPlus uMinus : ℝ) :
    reactionG f uPlus uMinus uMinus = 0 := by
  simp [reactionG_apply]

theorem reactionG_uPlus {f : ℝ → ℝ} {uPlus uMinus : ℝ} (hu : uPlus ≠ uMinus) :
    reactionG f uPlus uMinus uPlus = 0 := by
  rw [reactionG_alt hu uPlus]; ring

theorem contDiff_reactionG {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (uPlus uMinus : ℝ) : ContDiff ℝ n (reactionG f uPlus uMinus) := by
  rw [reactionG_def]
  exact (hf.sub contDiff_const).sub (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem hasDerivAt_reactionG {f : ℝ → ℝ} (hf : Differentiable ℝ f) (uPlus uMinus v : ℝ) :
    HasDerivAt (reactionG f uPlus uMinus) (deriv f v - waveSpeed f uPlus uMinus) v := by
  rw [reactionG_def]
  have h1 : HasDerivAt (fun x ↦ f x - f uMinus) (deriv f v) v :=
    (hf v).hasDerivAt.sub_const (f uMinus)
  have h2 : HasDerivAt (fun x ↦ waveSpeed f uPlus uMinus * (x - uMinus))
      (waveSpeed f uPlus uMinus * 1) v :=
    ((hasDerivAt_id v).sub_const uMinus).const_mul (waveSpeed f uPlus uMinus)
  simpa using h1.fun_sub h2

theorem deriv_reactionG {f : ℝ → ℝ} (hf : Differentiable ℝ f) (uPlus uMinus v : ℝ) :
    deriv (reactionG f uPlus uMinus) v = deriv f v - waveSpeed f uPlus uMinus :=
  (hasDerivAt_reactionG hf uPlus uMinus v).deriv

theorem hasDerivAt_deriv_reactionG {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (uPlus uMinus v : ℝ) :
    HasDerivAt (deriv (reactionG f uPlus uMinus)) (iteratedDeriv 2 f v) v := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hfun : deriv (reactionG f uPlus uMinus) = fun x ↦ deriv f x - waveSpeed f uPlus uMinus :=
    funext (deriv_reactionG hf1 uPlus uMinus)
  rw [hfun]
  have h := (hf2 v).hasDerivAt.sub_const (waveSpeed f uPlus uMinus)
  have h2 : iteratedDeriv 2 f v = deriv (deriv f) v := by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
  rwa [h2]

theorem iteratedDeriv_two_reactionG {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (uPlus uMinus v : ℝ) :
    iteratedDeriv 2 (reactionG f uPlus uMinus) v = iteratedDeriv 2 f v := by
  rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one,
    (hasDerivAt_deriv_reactionG hf uPlus uMinus v).deriv]

/-- A `C^2` function on `ℝ` with strictly positive second derivative everywhere is strictly
convex on `ℝ`. -/
theorem strictConvexOn_of_iteratedDeriv_two_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) : StrictConvexOn ℝ univ f := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hderiv_mono : StrictMono (deriv f) := by
    refine strictMono_of_deriv_pos ?_
    intro x
    have h2 : iteratedDeriv 2 f x = deriv (deriv f) x := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [← h2]
    exact hf_pos x
  exact hderiv_mono.strictConvexOn_univ_of_deriv hf1.continuous

/-- Strict positivity of `g''(v) = f''(v)` implies `g` is strictly convex on `ℝ`. -/
theorem strictConvexOn_reactionG {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) (uPlus uMinus : ℝ) :
    StrictConvexOn ℝ univ (reactionG f uPlus uMinus) := by
  refine strictConvexOn_of_iteratedDeriv_two_pos (contDiff_reactionG hf uPlus uMinus) ?_
  intro u
  rw [iteratedDeriv_two_reactionG hf uPlus uMinus u]
  exact hf_pos u

/-- On `(u_+, u_-)`, the reaction function `g` is strictly negative. -/
theorem reactionG_neg_on_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus v : ℝ} (hu : uPlus < uMinus)
    (hv : v ∈ Ioo uPlus uMinus) : reactionG f uPlus uMinus v < 0 := by
  have hconv := strictConvexOn_reactionG hf hf_pos uPlus uMinus
  set t : ℝ := (v - uPlus) / (uMinus - uPlus)
  have hden : 0 < uMinus - uPlus := sub_pos.mpr hu
  have ht0 : 0 < t := div_pos (sub_pos.mpr hv.1) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hv.2 uPlus)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hv_eq : (1 - t) • uPlus + t • uMinus = v := by
    simp only [smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  have hlt := hconv.2 (mem_univ uPlus) (mem_univ uMinus) hu.ne h1t ht0 (by ring)
  rw [hv_eq, reactionG_uPlus hu.ne, reactionG_uMinus] at hlt
  simpa using hlt

/-- At `u_+`, `g'(u_+) < 0` (so `\lambda - f'(u_+) = -g'(u_+) > 0`). -/
theorem deriv_reactionG_uPlus_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    deriv (reactionG f uPlus uMinus) uPlus < 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hconv : StrictConvexOn ℝ univ f := strictConvexOn_of_iteratedDeriv_two_pos hf hf_pos
  have h_slope : deriv f uPlus < (f uMinus - f uPlus) / (uMinus - uPlus) := by
    have hlt := hconv.deriv_lt_slope (mem_univ uPlus) (mem_univ uMinus) hu (hf1 uPlus)
    simpa [slope_def_field] using hlt
  have hwave : (f uMinus - f uPlus) / (uMinus - uPlus) = waveSpeed f uPlus uMinus := by
    rw [waveSpeed_apply]
    have hne : uMinus - uPlus ≠ 0 := sub_ne_zero.mpr hu.ne'
    have hne' : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hu.ne
    field_simp [hne, hne']
    ring
  rw [deriv_reactionG hf1]
  linarith

/-- At `u_-`, `0 < g'(u_-)` (making `(u_-, 0)` a saddle equilibrium). -/
theorem deriv_reactionG_uMinus_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    0 < deriv (reactionG f uPlus uMinus) uMinus := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hconv : StrictConvexOn ℝ univ f := strictConvexOn_of_iteratedDeriv_two_pos hf hf_pos
  have h_slope : (f uMinus - f uPlus) / (uMinus - uPlus) < deriv f uMinus := by
    have hlt := hconv.slope_lt_deriv (mem_univ uPlus) (mem_univ uMinus) hu (hf1 uMinus)
    simpa [slope_def_field] using hlt
  have hwave : (f uMinus - f uPlus) / (uMinus - uPlus) = waveSpeed f uPlus uMinus := by
    rw [waveSpeed_apply]
    have hne : uMinus - uPlus ≠ 0 := sub_ne_zero.mpr hu.ne'
    have hne' : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hu.ne
    field_simp [hne, hne']
    ring
  rw [deriv_reactionG hf1]
  linarith

/-- Unique minimizer `\bar{u} \in (u_+, u_-)` of `g`, where `g'(\bar{u}) = 0`, `g' < 0` on
`[u_+, \bar{u})`, `g' > 0` on `(\bar{u}, u_-]`, and `-g(\bar{u}) = S > 0`. -/
theorem exists_unique_minimizer_reactionG {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    ∃! uBar : ℝ, uBar ∈ Ioo uPlus uMinus ∧ deriv (reactionG f uPlus uMinus) uBar = 0 ∧
      (∀ v ∈ Ico uPlus uBar, deriv (reactionG f uPlus uMinus) v < 0) ∧
      (∀ v ∈ Ioc uBar uMinus, 0 < deriv (reactionG f uPlus uMinus) v) ∧
      (∀ v ∈ Icc uPlus uMinus, reactionG f uPlus uMinus uBar ≤ reactionG f uPlus uMinus v) ∧
      maxNegG f uPlus uMinus = -reactionG f uPlus uMinus uBar := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgc : ContDiff ℝ 2 (reactionG f uPlus uMinus) := contDiff_reactionG hf uPlus uMinus
  have hg1 : Differentiable ℝ (reactionG f uPlus uMinus) := hgc.differentiable (by norm_num)
  have hg'_cont : Continuous (deriv (reactionG f uPlus uMinus)) :=
    hgc.continuous_deriv (by norm_num)
  have hg'_mono : StrictMono (deriv (reactionG f uPlus uMinus)) :=
    strictMono_of_deriv_pos fun x ↦ by
      have h2 : iteratedDeriv 2 (reactionG f uPlus uMinus) x =
          deriv (deriv (reactionG f uPlus uMinus)) x := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [← h2, iteratedDeriv_two_reactionG hf uPlus uMinus x]
      exact hf_pos x
  have hneg : deriv (reactionG f uPlus uMinus) uPlus < 0 :=
    deriv_reactionG_uPlus_neg hf hf_pos hu
  have hpos : 0 < deriv (reactionG f uPlus uMinus) uMinus :=
    deriv_reactionG_uMinus_pos hf hf_pos hu
  obtain ⟨uBar, huBar_mem, huBar_zero⟩ := intermediate_value_Ioo hu.le hg'_cont.continuousOn
    ⟨hneg, hpos⟩
  have hlt : ∀ v ∈ Ico uPlus uBar, deriv (reactionG f uPlus uMinus) v < 0 := fun v hv ↦ by
    rw [← huBar_zero]; exact hg'_mono hv.2
  have hgt : ∀ v ∈ Ioc uBar uMinus, 0 < deriv (reactionG f uPlus uMinus) v := fun v hv ↦ by
    rw [← huBar_zero]; exact hg'_mono hv.1
  have hanti : AntitoneOn (reactionG f uPlus uMinus) (Icc uPlus uBar) :=
    antitoneOn_of_deriv_nonpos (convex_Icc uPlus uBar) hg1.continuous.continuousOn
      hg1.differentiableOn fun x hx ↦ by
        have hx' := interior_Icc (a := uPlus) (b := uBar) ▸ hx
        exact (hlt x ⟨hx'.1.le, hx'.2⟩).le
  have hmono : MonotoneOn (reactionG f uPlus uMinus) (Icc uBar uMinus) :=
    monotoneOn_of_deriv_nonneg (convex_Icc uBar uMinus) hg1.continuous.continuousOn
      hg1.differentiableOn fun x hx ↦ by
        have hx' := interior_Icc (a := uBar) (b := uMinus) ▸ hx
        exact (hgt x ⟨hx'.1, hx'.2.le⟩).le
  have hmin : ∀ v ∈ Icc uPlus uMinus,
      reactionG f uPlus uMinus uBar ≤ reactionG f uPlus uMinus v := fun v hv ↦ by
    rcases le_or_gt v uBar with hvb | hvb
    · exact hanti ⟨hv.1, hvb⟩ ⟨huBar_mem.1.le, le_rfl⟩ hvb
    · exact hmono ⟨le_rfl, huBar_mem.2.le⟩ ⟨hvb.le, hv.2⟩ hvb.le
  have hS : maxNegG f uPlus uMinus = -reactionG f uPlus uMinus uBar := by
    rw [maxNegG_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨-reactionG f uPlus uMinus uBar,
        ⟨uBar, ⟨huBar_mem.1.le, huBar_mem.2.le⟩, rfl⟩⟩ ?_
      rintro y ⟨v, hv, rfl⟩
      exact neg_le_neg (hmin v hv)
    · refine le_csSup ?_ ⟨uBar, ⟨huBar_mem.1.le, huBar_mem.2.le⟩, rfl⟩
      exact (isCompact_Icc.image hg1.continuous.neg).bddAbove
  refine ⟨uBar, ⟨huBar_mem, huBar_zero, hlt, hgt, hmin, hS⟩, fun u' ⟨_, hu'0, _⟩ ↦ ?_⟩
  exact hg'_mono.injective (hu'0.trans huBar_zero.symm)

theorem maxNegG_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    0 < maxNegG f uPlus uMinus := by
  obtain ⟨uBar, ⟨huBar_mem, -, -, -, -, hS⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  rw [hS, neg_pos]
  exact reactionG_neg_on_Ioo hf hf_pos hu huBar_mem

/-- On `[u_+, \bar{u}]`, `-g(v) \ge c (v - u_+)` for a uniform constant `c > 0`. -/
theorem linear_lower_bound_reactionG_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    ∃ uBar ∈ Ioo uPlus uMinus, ∃ c > 0,
      ∀ v ∈ Icc uPlus uBar, c * (v - uPlus) ≤ -reactionG f uPlus uMinus v := by
  obtain ⟨uBar, ⟨huBar_mem, -, -, -, -, _⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  have hg_conv := strictConvexOn_reactionG hf hf_pos uPlus uMinus
  have hneg_bar : 0 < -reactionG f uPlus uMinus uBar :=
    neg_pos.mpr (reactionG_neg_on_Ioo hf hf_pos hu huBar_mem)
  set c : ℝ := (-reactionG f uPlus uMinus uBar) / (uBar - uPlus)
  have hc : 0 < c := div_pos hneg_bar (sub_pos.mpr huBar_mem.1)
  refine ⟨uBar, huBar_mem, c, hc, fun v hv ↦ ?_⟩
  rcases eq_or_lt_of_le hv.1 with hv_eq | hv_pos
  · rw [← hv_eq, reactionG_uPlus hu.ne]; simp
  · have hden : 0 < uBar - uPlus := sub_pos.mpr huBar_mem.1
    set t : ℝ := (v - uPlus) / (uBar - uPlus)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hv_pos) hden
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hv.2 uPlus)
    have hv_eq : (1 - t) • uPlus + t • uBar = v := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hcv := hg_conv.convexOn.2 (mem_univ uPlus) (mem_univ uBar)
      (sub_nonneg.mpr ht1) ht0.le (by ring)
    rw [hv_eq, reactionG_uPlus hu.ne, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    have hmul : c * (v - uPlus) = -(t * reactionG f uPlus uMinus uBar) := by
      simp only [c, t]; field_simp [hden.ne']
    linarith

theorem linearThreshold_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) : 0 < linearThreshold f uPlus uMinus δ := by
  rw [linearThreshold_def]
  have ha : 0 < -deriv (reactionG f uPlus uMinus) uPlus :=
    neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  positivity

theorem linearThreshold_strictMono {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    StrictMonoOn (linearThreshold f uPlus uMinus) (Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  simp only [linearThreshold_def]
  have ha : 0 < Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu))
  have hsq : Real.sqrt δ₁ < Real.sqrt δ₂ := Real.sqrt_lt_sqrt hδ₁.le hlt
  nlinarith

theorem integral_abs_reactionG_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    0 < ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| := by
  have hg_cont : Continuous (fun s ↦ |reactionG f uPlus uMinus s|) :=
    (contDiff_reactionG hf uPlus uMinus).continuous.abs
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hg_cont.intervalIntegrable uPlus uMinus) ?_ hu
  intro s hs
  exact abs_pos.mpr (reactionG_neg_on_Ioo hf hf_pos hu hs).ne

end ReactionG

/-! ### 2. Eigenvalue Identities and Partial Derivative Lemmas (`rot` and `rot1`) -/

section Eigenvalues

private lemma chi_disc_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    0 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ := by
  have hε₀ : 0 < linearThreshold f uPlus uMinus δ := linearThreshold_pos hf hf_pos hu hδ
  have hε_pos : 0 < ε := hε₀.trans hε
  have ha : 0 < -deriv (reactionG f uPlus uMinus) uPlus :=
    neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hsq : (linearThreshold f uPlus uMinus δ) ^ 2 < ε ^ 2 := by nlinarith
  rw [linearThreshold_def] at hsq
  have hlin_sq : (2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 =
      4 * δ * (-deriv (reactionG f uPlus uMinus) uPlus) := by
    calc _ = 4 * (Real.sqrt δ) ^ 2 * (Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 := by
          ring
      _ = 4 * δ * (-deriv (reactionG f uPlus uMinus) uPlus) := by
          rw [Real.sq_sqrt hδ.le, Real.sq_sqrt ha.le]
  rw [hlin_sq] at hsq
  have hnum : 0 < ε ^ 2 + 4 * δ * deriv (reactionG f uPlus uMinus) uPlus := by linarith
  have heq : (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ =
      (ε ^ 2 + 4 * δ * deriv (reactionG f uPlus uMinus) uPlus) / δ ^ 2 := by
    field_simp [hδ.ne']
  rw [heq]
  exact div_pos hnum (sq_pos_of_pos hδ)

private lemma chi_disc_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ ≤ ε) :
    0 ≤ (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ := by
  rcases eq_or_lt_of_le hε with rfl | hlt
  · have ha : 0 ≤ -deriv (reactionG f uPlus uMinus) uPlus :=
      (neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)).le
    rw [linearThreshold_def]
    have h1 : (2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus) / δ) ^ 2 +
        4 * deriv (reactionG f uPlus uMinus) uPlus / δ = 0 := by
      have hs : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
      have ha' : (Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 =
          -deriv (reactionG f uPlus uMinus) uPlus := Real.sq_sqrt ha
      have hnum : (2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 =
          -4 * deriv (reactionG f uPlus uMinus) uPlus * δ := by
        calc (2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2
            = 4 * (Real.sqrt δ) ^ 2 *
                (Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 := by ring
          _ = 4 * δ * (-deriv (reactionG f uPlus uMinus) uPlus) := by rw [hs, ha']
          _ = -4 * deriv (reactionG f uPlus uMinus) uPlus * δ := by ring
      rw [div_pow, hnum]
      field_simp [hδ.ne']
      ring
    linarith
  · exact (chi_disc_pos hf hf_pos hu hδ hlt).le

theorem chiMinus_lt_chiPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    chiMinus f uPlus uMinus δ ε < chiPlus f uPlus uMinus δ ε := by
  rw [chiMinus_def, chiPlus_def]
  have hpos := Real.sqrt_pos.mpr (chi_disc_pos hf hf_pos hu hδ hε)
  linarith

theorem chiMinus_le_chiPlus (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) :
    chiMinus f uPlus uMinus δ ε ≤ chiPlus f uPlus uMinus δ ε := by
  rw [chiMinus_def, chiPlus_def]
  have hnn : 0 ≤ Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ) :=
    Real.sqrt_nonneg _
  linarith

theorem chiPlus_lt_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ ≤ ε) :
    chiPlus f uPlus uMinus δ ε < 0 := by
  rw [chiPlus_def]
  have hε₀ : 0 < linearThreshold f uPlus uMinus δ := linearThreshold_pos hf hf_pos hu hδ
  have hε_pos : 0 < ε := hε₀.trans_le hε
  have hg_neg : deriv (reactionG f uPlus uMinus) uPlus < 0 :=
    deriv_reactionG_uPlus_neg hf hf_pos hu
  have hlt : (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < (ε / δ) ^ 2 := by
    have : 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < 0 :=
      div_neg_of_neg_of_pos (by linarith) hδ
    linarith
  have hsqrt :
      Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ) < ε / δ := by
    have h1 := Real.sqrt_lt_sqrt (chi_disc_nonneg hf hf_pos hu hδ hε) hlt
    rwa [Real.sqrt_sq (div_pos hε_pos hδ).le] at h1
  have hneg_div : -ε / δ = -(ε / δ) := by ring
  linarith

theorem chiMinus_add_chiPlus (f : ℝ → ℝ) (uPlus uMinus δ ε : ℝ) :
    chiMinus f uPlus uMinus δ ε + chiPlus f uPlus uMinus δ ε = -ε / δ := by
  rw [chiMinus_def, chiPlus_def]; ring

theorem chiMinus_mul_chiPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ ≤ ε) :
    chiMinus f uPlus uMinus δ ε * chiPlus f uPlus uMinus δ ε =
      -deriv (reactionG f uPlus uMinus) uPlus / δ := by
  rw [chiMinus_def, chiPlus_def]
  have hdisc := chi_disc_nonneg hf hf_pos hu hδ hε
  have heq : (1 / 2 * (-ε / δ - Real.sqrt ((ε / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uPlus / δ))) *
      (1 / 2 * (-ε / δ + Real.sqrt ((ε / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uPlus / δ))) =
      1 / 4 * ((-ε / δ) ^ 2 - (Real.sqrt ((ε / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uPlus / δ)) ^ 2) := by ring
  rw [heq, Real.sq_sqrt hdisc]
  ring

theorem chiPlus_quadratic {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ ≤ ε) :
    chiPlus f uPlus uMinus δ ε ^ 2 + (ε / δ) * chiPlus f uPlus uMinus δ ε -
      deriv (reactionG f uPlus uMinus) uPlus / δ = 0 := by
  have hsum := chiMinus_add_chiPlus f uPlus uMinus δ ε
  have hprod := chiMinus_mul_chiPlus hf hf_pos hu hδ hε
  linear_combination (chiPlus f uPlus uMinus δ ε) * hsum - hprod

theorem chiMinus_quadratic {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ ≤ ε) :
    chiMinus f uPlus uMinus δ ε ^ 2 + (ε / δ) * chiMinus f uPlus uMinus δ ε -
      deriv (reactionG f uPlus uMinus) uPlus / δ = 0 := by
  have hsum := chiMinus_add_chiPlus f uPlus uMinus δ ε
  have hprod := chiMinus_mul_chiPlus hf hf_pos hu hδ hε
  linear_combination (chiMinus f uPlus uMinus δ ε) * hsum - hprod

theorem chiPlus_eq_chiMinus_at_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) :
    chiPlus f uPlus uMinus δ (linearThreshold f uPlus uMinus δ) =
      -linearThreshold f uPlus uMinus δ / (2 * δ) ∧
    chiMinus f uPlus uMinus δ (linearThreshold f uPlus uMinus δ) =
      -linearThreshold f uPlus uMinus δ / (2 * δ) := by
  set ε₀ := linearThreshold f uPlus uMinus δ
  have hdisc : (ε₀ / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ = 0 := by
    have ha : 0 ≤ -deriv (reactionG f uPlus uMinus) uPlus :=
      (neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)).le
    have h1 : ε₀ ^ 2 = -4 * deriv (reactionG f uPlus uMinus) uPlus * δ := by
      simp only [ε₀, linearThreshold_def]
      calc (2 * Real.sqrt δ * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2
          = 4 * (Real.sqrt δ) ^ 2 *
              (Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) ^ 2 := by ring
        _ = 4 * δ * (-deriv (reactionG f uPlus uMinus) uPlus) := by
              rw [Real.sq_sqrt hδ.le, Real.sq_sqrt ha]
        _ = -4 * deriv (reactionG f uPlus uMinus) uPlus * δ := by ring
    rw [div_pow, h1]
    field_simp [hδ.ne']
    ring
  simp only [chiPlus_def, chiMinus_def, hdisc, Real.sqrt_zero, add_zero, sub_zero]
  constructor <;> ring

/-- Strict monotonicity of `\chi_+(\delta, \epsilon)` and `\chi_-(\delta, \epsilon)`:
for `\epsilon > \epsilon_0(\delta)` and `\delta > 0`,
`\partial\chi_+ / \partial\delta < 0`, `\partial\chi_+ / \partial\epsilon > 0`,
`\partial\chi_- / \partial\delta > 0`, and `\partial\chi_- / \partial\epsilon < 0`. -/
theorem hasDerivAt_chiPlus_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun x ↦ chiPlus f uPlus uMinus x ε) d δ := by
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hdisc : 0 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ :=
    chi_disc_pos hf hf_pos hu hδ hε
  set S : ℝ := Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ)
  have hS : 0 < S := Real.sqrt_pos.mpr hdisc
  have h1 : HasDerivAt (fun x : ℝ ↦ (ε / x) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / x)
      ((-2 * ε ^ 2 / δ ^ 3) + (-4 * deriv (reactionG f uPlus uMinus) uPlus / δ ^ 2)) δ := by
    have hd_inv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(δ ^ 2)⁻¹) δ := hasDerivAt_inv hδ.ne'
    have hsq : HasDerivAt (fun x : ℝ ↦ (ε / x) ^ 2) (2 * (ε / δ) * (ε * -(δ ^ 2)⁻¹)) δ := by
      simpa [div_eq_mul_inv] using (hd_inv.const_mul ε).fun_pow 2
    have hl : HasDerivAt (fun x : ℝ ↦ 4 * deriv (reactionG f uPlus uMinus) uPlus / x)
        (4 * deriv (reactionG f uPlus uMinus) uPlus * -(δ ^ 2)⁻¹) δ := by
      simpa [div_eq_mul_inv] using hd_inv.const_mul (4 * deriv (reactionG f uPlus uMinus) uPlus)
    convert hsq.add hl using 1
    field_simp [hδ.ne']
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((ε / x) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uPlus / x))
      (((-2 * ε ^ 2 / δ ^ 3) + (-4 * deriv (reactionG f uPlus uMinus) uPlus / δ ^ 2)) /
        (2 * S)) δ := h1.sqrt hdisc.ne'
  have hneg : HasDerivAt (fun x : ℝ ↦ -ε / x) (ε / δ ^ 2) δ := by
    have := (hasDerivAt_inv hδ.ne').const_mul (-ε)
    convert this using 1 <;> simp [div_eq_mul_inv]
  have hchi : HasDerivAt (fun x ↦ chiPlus f uPlus uMinus x ε)
      ((1 / 2) * (ε / δ ^ 2 + (((-2 * ε ^ 2 / δ ^ 3) +
        (-4 * deriv (reactionG f uPlus uMinus) uPlus / δ ^ 2)) / (2 * S)))) δ := by
    simpa [chiPlus_def] using (hneg.add hsqrt).const_mul (1 / 2 : ℝ)
  refine ⟨_, ?_, hchi⟩
  have hS_lt : S < ε / δ := by
    have hlt : (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < (ε / δ) ^ 2 := by
      have : 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < 0 :=
        div_neg_of_neg_of_pos (by linarith) hδ
      linarith
    have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu hδ).trans hε
    have h0 := Real.sqrt_lt_sqrt hdisc.le hlt
    rwa [Real.sqrt_sq (div_pos hε_pos hδ).le] at h0
  have hS2 : S ^ 2 = (ε / δ) ^ 2 - 4 * a / δ := by
    rw [Real.sq_sqrt hdisc.le]; simp [a]; ring
  have hnum_neg : ε * S - ε ^ 2 / δ + 2 * a < 0 := by
    have hS_pos : 0 < S := hS
    have h1 : ε ^ 2 / δ - 2 * a = (ε ^ 2 - 2 * δ * a) / δ := by field_simp [hδ.ne']
    have h2 : (ε * S) ^ 2 = ε ^ 2 * ((ε / δ) ^ 2 - 4 * a / δ) := by rw [← hS2]; ring
    have h3 : (ε ^ 2 / δ - 2 * a) ^ 2 - (ε * S) ^ 2 = 4 * a ^ 2 := by
      rw [h2]; field_simp [hδ.ne']; ring
    have h4 : 0 < ε ^ 2 / δ - 2 * a := by
      have hε_sq : 4 * δ * a < ε ^ 2 := by
        have hlin : (linearThreshold f uPlus uMinus δ) ^ 2 < ε ^ 2 := by
          have := linearThreshold_pos hf hf_pos hu hδ; nlinarith
        rw [linearThreshold_def] at hlin
        have hls : (2 * Real.sqrt δ * Real.sqrt a) ^ 2 = 4 * δ * a := by
          calc _ = 4 * (Real.sqrt δ) ^ 2 * (Real.sqrt a) ^ 2 := by ring
            _ = 4 * δ * a := by rw [Real.sq_sqrt hδ.le, Real.sq_sqrt ha.le]
        simpa [a, hls] using hlin
      have hda : 0 < 2 * δ * a := by positivity
      have h42 : 4 * δ * a = 2 * (2 * δ * a) := by ring
      rw [h1]
      exact div_pos (by linarith) hδ
    have h5 : (ε * S) ^ 2 < (ε ^ 2 / δ - 2 * a) ^ 2 := by nlinarith [sq_pos_of_pos ha]
    nlinarith [mul_pos ((linearThreshold_pos hf hf_pos hu hδ).trans hε) hS_pos]
  have h_eq : (1 / 2 : ℝ) * (ε / δ ^ 2 + (((-2 * ε ^ 2 / δ ^ 3) +
      (-4 * deriv (reactionG f uPlus uMinus) uPlus / δ ^ 2)) / (2 * S))) =
      (ε * S - ε ^ 2 / δ + 2 * a) / (2 * δ ^ 2 * S) := by
    simp only [a]; field_simp [hδ.ne', hS.ne']; ring
  rw [h_eq]
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

theorem hasDerivAt_chiPlus_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun x ↦ chiPlus f uPlus uMinus δ x) d ε := by
  have hdisc : 0 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ :=
    chi_disc_pos hf hf_pos hu hδ hε
  set S : ℝ := Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ)
  have hS : 0 < S := Real.sqrt_pos.mpr hdisc
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ)
      (2 * (ε / δ) * (1 / δ)) ε := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x / δ) (1 / δ) ε := (hasDerivAt_id ε).div_const δ
    simpa using (hlin.pow 2).add_const (4 * deriv (reactionG f uPlus uMinus) uPlus / δ)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uPlus / δ)) ((2 * (ε / δ) * (1 / δ)) / (2 * S)) ε :=
    h1.sqrt hdisc.ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / δ) (-1 / δ) ε := by
    simpa [neg_div] using ((hasDerivAt_id ε).neg).div_const δ
  have hchi : HasDerivAt (fun x : ℝ ↦ chiPlus f uPlus uMinus δ x)
      ((1 / 2) * (-1 / δ + (2 * (ε / δ) * (1 / δ)) / (2 * S))) ε := by
    simpa [chiPlus_def] using (hlin.add hsqrt).const_mul (1 / 2 : ℝ)
  refine ⟨_, ?_, hchi⟩
  have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu hδ).trans hε
  have hS_lt : S < ε / δ := by
    have hlt : (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < (ε / δ) ^ 2 := by
      have : 4 * deriv (reactionG f uPlus uMinus) uPlus / δ < 0 :=
        div_neg_of_neg_of_pos (by linarith [deriv_reactionG_uPlus_neg hf hf_pos hu]) hδ
      linarith
    have h0 := Real.sqrt_lt_sqrt hdisc.le hlt
    rwa [Real.sqrt_sq (div_pos hε_pos hδ).le] at h0
  have heq : (1 / 2 : ℝ) * (-1 / δ + (2 * (ε / δ) * (1 / δ)) / (2 * S)) =
      (ε / δ - S) / (2 * δ * S) := by
    field_simp [hδ.ne', hS.ne']; ring
  rw [heq]
  exact div_pos (by linarith) (by positivity)

theorem hasDerivAt_chiMinus_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun x ↦ chiMinus f uPlus uMinus x ε) d δ := by
  obtain ⟨dP, hdP_lt, hdP⟩ := hasDerivAt_chiPlus_delta hf hf_pos hu hδ hε
  have hsum : (fun x : ℝ ↦ chiMinus f uPlus uMinus x ε) =
      fun x ↦ -ε / x - chiPlus f uPlus uMinus x ε := by
    funext x; linarith [chiMinus_add_chiPlus f uPlus uMinus x ε]
  have hneg : HasDerivAt (fun x : ℝ ↦ -ε / x) (ε / δ ^ 2) δ := by
    have := (hasDerivAt_inv hδ.ne').const_mul (-ε)
    convert this using 1 <;> simp [div_eq_mul_inv]
  rw [hsum]
  refine ⟨ε / δ ^ 2 - dP, ?_, hneg.sub hdP⟩
  have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu hδ).trans hε
  linarith [div_pos hε_pos (sq_pos_of_pos hδ)]

theorem hasDerivAt_chiMinus_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : linearThreshold f uPlus uMinus δ < ε) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun x ↦ chiMinus f uPlus uMinus δ x) d ε := by
  obtain ⟨dP, hdP_pos, hdP⟩ := hasDerivAt_chiPlus_eps hf hf_pos hu hδ hε
  have hsum : (fun x : ℝ ↦ chiMinus f uPlus uMinus δ x) =
      fun x ↦ -x / δ - chiPlus f uPlus uMinus δ x := by
    funext x; linarith [chiMinus_add_chiPlus f uPlus uMinus δ x]
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / δ) (-1 / δ) ε := by
    simpa [neg_div] using ((hasDerivAt_id ε).neg).div_const δ
  rw [hsum]
  refine ⟨-1 / δ - dP, ?_, hlin.sub hdP⟩
  have : -1 / δ < 0 := div_neg_of_neg_of_pos (by norm_num) hδ
  linarith

theorem chiPlus_strictMono_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε₁ ε₂ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε₁ : linearThreshold f uPlus uMinus δ ≤ ε₁) (hlt : ε₁ < ε₂) :
    chiPlus f uPlus uMinus δ ε₁ < chiPlus f uPlus uMinus δ ε₂ := by
  have hderiv : ∀ x ∈ Ioo ε₁ ε₂,
      0 < deriv (fun y ↦ chiPlus f uPlus uMinus δ y) x := fun x hx ↦ by
    obtain ⟨d, hd, hdx⟩ := hasDerivAt_chiPlus_eps hf hf_pos hu hδ (hε₁.trans_lt hx.1)
    rwa [hdx.deriv]
  have hcont : ContinuousOn (fun y ↦ chiPlus f uPlus uMinus δ y) (Icc ε₁ ε₂) := by
    simp only [chiPlus_def]
    refine ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) _) ?_
    refine ContinuousOn.add (continuousOn_id.neg.div_const δ) ?_
    exact ContinuousOn.sqrt (((continuousOn_id.div_const δ).pow 2).add continuousOn_const)
  have hmono : StrictMonoOn (fun y ↦ chiPlus f uPlus uMinus δ y) (Icc ε₁ ε₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc ε₁ ε₂) hcont fun x hx ↦
      hderiv x (interior_Icc (a := ε₁) (b := ε₂) ▸ hx)
  exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

theorem chiMinus_strictAnti_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε₁ ε₂ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε₁ : linearThreshold f uPlus uMinus δ ≤ ε₁) (hlt : ε₁ < ε₂) :
    chiMinus f uPlus uMinus δ ε₂ < chiMinus f uPlus uMinus δ ε₁ := by
  have hsum₁ := chiMinus_add_chiPlus f uPlus uMinus δ ε₁
  have hsum₂ := chiMinus_add_chiPlus f uPlus uMinus δ ε₂
  have hP := chiPlus_strictMono_eps hf hf_pos hu hδ hε₁ hlt
  have hd : -ε₂ / δ < -ε₁ / δ := by rw [div_lt_div_iff_of_pos_right hδ]; linarith
  linarith

theorem chiPlus_strictAnti_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ₁ δ₂ ε : ℝ} (hu : uPlus < uMinus)
    (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) (hε : linearThreshold f uPlus uMinus δ₂ ≤ ε) :
    chiPlus f uPlus uMinus δ₂ ε < chiPlus f uPlus uMinus δ₁ ε := by
  have hlin₁ : linearThreshold f uPlus uMinus δ₁ < linearThreshold f uPlus uMinus δ₂ :=
    linearThreshold_strictMono hf hf_pos hu hδ₁ (hδ₁.trans hlt) hlt
  have hcont : ContinuousOn (fun x ↦ chiPlus f uPlus uMinus x ε) (Icc δ₁ δ₂) := by
    simp only [chiPlus_def]
    refine ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) _) ?_
    have hne : ∀ x ∈ Icc δ₁ δ₂, x ≠ 0 := fun x hx ↦ (hδ₁.trans_le hx.1).ne'
    refine ContinuousOn.add (continuousOn_const.div continuousOn_id hne) ?_
    exact ContinuousOn.sqrt (((continuousOn_const.div continuousOn_id hne).pow 2).add
      (continuousOn_const.div continuousOn_id hne))
  have hderiv : ∀ x ∈ Ioo δ₁ δ₂, deriv (fun y ↦ chiPlus f uPlus uMinus y ε) x < 0 := fun x hx ↦ by
    have hx₀ : 0 < x := hδ₁.trans hx.1
    have hεx : linearThreshold f uPlus uMinus x < ε :=
      (linearThreshold_strictMono hf hf_pos hu hx₀ (hδ₁.trans hlt) hx.2).trans_le hε
    obtain ⟨d, hd, hdx⟩ := hasDerivAt_chiPlus_delta hf hf_pos hu hx₀ hεx
    rwa [hdx.deriv]
  have hanti : StrictAntiOn (fun y ↦ chiPlus f uPlus uMinus y ε) (Icc δ₁ δ₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc δ₁ δ₂) hcont fun x hx ↦
      hderiv x (interior_Icc (a := δ₁) (b := δ₂) ▸ hx)
  exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

theorem chiMinus_strictMono_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ₁ δ₂ ε : ℝ} (hu : uPlus < uMinus)
    (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) (hε : linearThreshold f uPlus uMinus δ₂ ≤ ε) :
    chiMinus f uPlus uMinus δ₁ ε < chiMinus f uPlus uMinus δ₂ ε := by
  have hsum₁ := chiMinus_add_chiPlus f uPlus uMinus δ₁ ε
  have hsum₂ := chiMinus_add_chiPlus f uPlus uMinus δ₂ ε
  have hP := chiPlus_strictAnti_delta hf hf_pos hu hδ₁ hlt hε
  have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu (hδ₁.trans hlt)).trans_le hε
  have h1 : -ε / δ₁ < -ε / δ₂ := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hε_pos hδ₁ hlt
  linarith

/-- For all positive `\epsilon` and `\delta`, `\theta_+ > 0`,
`\partial\theta_+ / \partial\epsilon < 0`, and `\partial\theta_+ / \partial\delta < 0`. -/
theorem thetaPlus_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) : 0 < thetaPlus f uPlus uMinus δ ε := by
  rw [thetaPlus_def]
  have hb : 0 < deriv (reactionG f uPlus uMinus) uMinus :=
    deriv_reactionG_uMinus_pos hf hf_pos hu
  have hdisc : (ε / δ) ^ 2 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ := by
    linarith [div_pos (by linarith : 0 < 4 * deriv (reactionG f uPlus uMinus) uMinus) hδ]
  have hnn : 0 ≤ (ε / δ) ^ 2 := sq_nonneg _
  have hlt :
      |ε / δ| < Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt hnn hdisc
  have hneg_div : -ε / δ = -(ε / δ) := by ring
  linarith [le_abs_self (ε / δ), neg_le_abs (ε / δ)]

theorem thetaPlus_quadratic {f : ℝ → ℝ} {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) (hδ : 0 < δ) :
    thetaPlus f uPlus uMinus δ ε ^ 2 + (ε / δ) * thetaPlus f uPlus uMinus δ ε -
      deriv (reactionG f uPlus uMinus) uMinus / δ = 0 := by
  rw [thetaPlus_def]
  have hb : 0 ≤ 4 * deriv (reactionG f uPlus uMinus) uMinus / δ :=
    div_nonneg (by linarith [deriv_reactionG_uMinus_pos hf hf_pos hu]) hδ.le
  have hdisc : 0 ≤ (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ :=
    add_nonneg (sq_nonneg _) hb
  have hsq : (Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ)) ^ 2 =
      (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ := Real.sq_sqrt hdisc
  calc _ = 1 / 4 * ((Real.sqrt ((ε / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uMinus / δ)) ^ 2 - (ε / δ) ^ 2 -
      4 * deriv (reactionG f uPlus uMinus) uMinus / δ) := by ring
    _ = 0 := by rw [hsq]; ring

theorem thetaPlus_lt_div {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : 0 < ε) :
    thetaPlus f uPlus uMinus δ ε < deriv (reactionG f uPlus uMinus) uMinus / ε := by
  have hθ : 0 < thetaPlus f uPlus uMinus δ ε := thetaPlus_pos hf hf_pos hu hδ
  have hq := thetaPlus_quadratic (ε := ε) hu hf hf_pos hδ
  have hsq : 0 < thetaPlus f uPlus uMinus δ ε ^ 2 := sq_pos_of_pos hθ
  have h1 : (ε / δ) * thetaPlus f uPlus uMinus δ ε <
      deriv (reactionG f uPlus uMinus) uMinus / δ := by linarith
  have h2 : ε * thetaPlus f uPlus uMinus δ ε < deriv (reactionG f uPlus uMinus) uMinus := by
    have hm := mul_lt_mul_of_pos_right h1 hδ
    have hL : (ε / δ) * thetaPlus f uPlus uMinus δ ε * δ =
        ε * thetaPlus f uPlus uMinus δ ε := by
      field_simp [hδ.ne']
    rwa [hL, div_mul_cancel₀ _ hδ.ne'] at hm
  exact (lt_div_iff₀' hε).mpr h2

theorem hasDerivAt_thetaPlus_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun x ↦ thetaPlus f uPlus uMinus δ x) d ε := by
  have hb : 0 < deriv (reactionG f uPlus uMinus) uMinus :=
    deriv_reactionG_uMinus_pos hf hf_pos hu
  have hdisc : 0 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by linarith) hδ)
  set S : ℝ := Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ)
  have hS : 0 < S := Real.sqrt_pos.mpr hdisc
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ)
      (2 * (ε / δ) * (1 / δ)) ε := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x / δ) (1 / δ) ε := (hasDerivAt_id ε).div_const δ
    simpa using (hlin.pow 2).add_const (4 * deriv (reactionG f uPlus uMinus) uMinus / δ)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x / δ) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uMinus / δ)) ((2 * (ε / δ) * (1 / δ)) / (2 * S)) ε :=
    h1.sqrt hdisc.ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / δ) (-1 / δ) ε := by
    simpa [neg_div] using ((hasDerivAt_id ε).neg).div_const δ
  have hth : HasDerivAt (fun x ↦ thetaPlus f uPlus uMinus δ x)
      ((1 / 2) * (-1 / δ + (2 * (ε / δ) * (1 / δ)) / (2 * S))) ε := by
    simpa [thetaPlus_def] using (hlin.add hsqrt).const_mul (1 / 2 : ℝ)
  refine ⟨_, ?_, hth⟩
  have hlt : (ε / δ) ^ 2 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ := by
    linarith [div_pos (by linarith : 0 < 4 * deriv (reactionG f uPlus uMinus) uMinus) hδ]
  have hS_gt : ε / δ < S := by
    have h0 := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq (div_pos hε hδ).le] at h0
  have heq : (1 / 2 : ℝ) * (-1 / δ + (2 * (ε / δ) * (1 / δ)) / (2 * S)) =
      (ε / δ - S) / (2 * δ * S) := by
    field_simp [hδ.ne', hS.ne']; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem hasDerivAt_thetaPlus_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun x ↦ thetaPlus f uPlus uMinus x ε) d δ := by
  have hb : 0 < deriv (reactionG f uPlus uMinus) uMinus :=
    deriv_reactionG_uMinus_pos hf hf_pos hu
  have hdisc : 0 < (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by linarith) hδ)
  set S : ℝ := Real.sqrt ((ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ)
  have hS : 0 < S := Real.sqrt_pos.mpr hdisc
  have hd_inv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(δ ^ 2)⁻¹) δ := hasDerivAt_inv hδ.ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ (ε / x) ^ 2) (2 * (ε / δ) * (ε * -(δ ^ 2)⁻¹)) δ := by
    simpa [div_eq_mul_inv] using (hd_inv.const_mul ε).fun_pow 2
  have hl : HasDerivAt (fun x : ℝ ↦ 4 * deriv (reactionG f uPlus uMinus) uMinus / x)
      (4 * deriv (reactionG f uPlus uMinus) uMinus * -(δ ^ 2)⁻¹) δ := by
    simpa [div_eq_mul_inv] using hd_inv.const_mul (4 * deriv (reactionG f uPlus uMinus) uMinus)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((ε / x) ^ 2 +
      4 * deriv (reactionG f uPlus uMinus) uMinus / x))
      ((2 * (ε / δ) * (ε * -(δ ^ 2)⁻¹) +
        4 * deriv (reactionG f uPlus uMinus) uMinus * -(δ ^ 2)⁻¹) / (2 * S)) δ :=
    (hsq.add hl).sqrt hdisc.ne'
  have hneg : HasDerivAt (fun x : ℝ ↦ -ε / x) (ε / δ ^ 2) δ := by
    have := (hasDerivAt_inv hδ.ne').const_mul (-ε)
    convert this using 1 <;> simp [div_eq_mul_inv]
  have hth : HasDerivAt (fun x : ℝ ↦ thetaPlus f uPlus uMinus x ε)
      ((1 / 2) * (ε / δ ^ 2 + (2 * (ε / δ) * (ε * -(δ ^ 2)⁻¹) +
        4 * deriv (reactionG f uPlus uMinus) uMinus * -(δ ^ 2)⁻¹) / (2 * S))) δ := by
    simpa [thetaPlus_def] using (hneg.add hsqrt).const_mul (1 / 2 : ℝ)
  refine ⟨_, ?_, hth⟩
  have hS2 : S ^ 2 = (ε / δ) ^ 2 + 4 * deriv (reactionG f uPlus uMinus) uMinus / δ :=
    Real.sq_sqrt hdisc.le
  have hnum_neg : ε * S - ε ^ 2 / δ - 2 * deriv (reactionG f uPlus uMinus) uMinus < 0 := by
    have h1 : (ε * S) ^ 2 = ε ^ 2 * ((ε / δ) ^ 2 +
        4 * deriv (reactionG f uPlus uMinus) uMinus / δ) := by rw [← hS2]; ring
    have h2 : (ε ^ 2 / δ + 2 * deriv (reactionG f uPlus uMinus) uMinus) ^ 2 - (ε * S) ^ 2 =
        4 * deriv (reactionG f uPlus uMinus) uMinus ^ 2 := by
      rw [h1]; field_simp [hδ.ne']; ring
    have hpos_sum : 0 < ε ^ 2 / δ + 2 * deriv (reactionG f uPlus uMinus) uMinus := by positivity
    have hlt : (ε * S) ^ 2 < (ε ^ 2 / δ + 2 * deriv (reactionG f uPlus uMinus) uMinus) ^ 2 := by
      nlinarith [sq_pos_of_pos hb]
    nlinarith [mul_pos hε hS]
  have heq : (1 / 2 : ℝ) * (ε / δ ^ 2 + (2 * (ε / δ) * (ε * -(δ ^ 2)⁻¹) +
      4 * deriv (reactionG f uPlus uMinus) uMinus * -(δ ^ 2)⁻¹) / (2 * S)) =
      (ε * S - ε ^ 2 / δ - 2 * deriv (reactionG f uPlus uMinus) uMinus) / (2 * δ ^ 2 * S) := by
    field_simp [hδ.ne', hS.ne']; ring
  rw [heq]
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

theorem thetaPlus_strictAnti_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) : StrictAntiOn (fun ε ↦ thetaPlus f uPlus uMinus δ ε) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · simp only [thetaPlus_def]
    refine ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) _) ?_
    refine ContinuousOn.add (continuousOn_id.neg.div_const δ) ?_
    exact ContinuousOn.sqrt (((continuousOn_id.div_const δ).pow 2).add continuousOn_const)
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    obtain ⟨d, hd, hdx⟩ := hasDerivAt_thetaPlus_eps hf hf_pos hu hδ hx'
    rwa [hdx.deriv]

theorem thetaPlus_strictAnti_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus ε : ℝ} (hu : uPlus < uMinus)
    (hε : 0 < ε) : StrictAntiOn (fun δ ↦ thetaPlus f uPlus uMinus δ ε) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · simp only [thetaPlus_def]
    refine ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) _) ?_
    have hne : ∀ x ∈ Ioi (0 : ℝ), x ≠ 0 := fun x hx ↦ (mem_Ioi.mp hx).ne'
    refine ContinuousOn.add (continuousOn_const.div continuousOn_id hne) ?_
    exact ContinuousOn.sqrt (((continuousOn_const.div continuousOn_id hne).pow 2).add
      (continuousOn_const.div continuousOn_id hne))
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    obtain ⟨d, hd, hdx⟩ := hasDerivAt_thetaPlus_delta hf hf_pos hu hx' hε
    rwa [hdx.deriv]

end Eigenvalues

end Papers.arxiv_2408_14631

end
