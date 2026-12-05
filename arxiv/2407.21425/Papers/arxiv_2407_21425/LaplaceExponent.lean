module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.LevyProcess.AlphaStableProcess
public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Papers.arxiv_2407_21425.LatticeCone

import PaperLib.Probability.GaussianCorrelation.Laplace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral

/-!
# Compensated Jump Laplace Kernel, Power-Law Characterization, and Stable Uniqueness

Analytic estimates and characterization theorems for compensated jump Laplace exponents
`J_ρ(b) = ∫_{(0, ∞)} (e^{-b v} - 1 + b v) ρ(dv)` in `arXiv:2407.21425v1`:
1. Convexity, monotonicity, quadratic-linear two-sided comparison, and scaling bounds
   `min(1, t²) H(z) ≤ H(t z) ≤ max(1, t²) H(z)` for `H(z) = e^{-z} - 1 + z`
   (`\label{lem oszacownaia na funkcje podcalkowa}`).
2. Growth bounds `min(1, t²) J_ρ(z) ≤ J_ρ(t z) ≤ max(1, t²) J_ρ(z)` and continuity of `J_ρ`
   (`\label{lem oszacownaia na wzrost transformaty}`).
3. Power-law characterization `J_ρ(b) = C b^α` with `C > 0` and `α ∈ (1, 2)` from two
   incommensurable multiplicative scalings (`\label{lem o charakteryzacji f potegowej}`).
4. Uniqueness of radial Lévy measures via `J_ρ` (Feller's uniqueness theorem) and identification
   of `J_μ(b) = C b^α` (`α ∈ (1, 2)`) with `ProbabilityTheory.alphaStableLevyMeasure α σ`.

## Main declarations

* `Papers.«arxiv-2407.21425».laplaceJumpKernel`
* `Papers.«arxiv-2407.21425».laplaceJumpKernel_mul_bounds`
* `Papers.«arxiv-2407.21425».IsRadialLevyMeasure`
* `Papers.«arxiv-2407.21425».radialLaplaceExponent`
* `Papers.«arxiv-2407.21425».radialLaplaceExponent_mul_bounds`
* `Papers.«arxiv-2407.21425».power_law_of_two_incommensurable_scalings`
* `Papers.«arxiv-2407.21425».eq_of_radialLaplaceExponent_eq`
* `Papers.«arxiv-2407.21425».eq_alphaStableLevyMeasure_of_radialLaplaceExponent_eq`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.2 (Lemma 3.9 `\label{lem oszacownaia na funkcje podcalkowa}`,
  Corollary 3.10 `\label{lem oszacownaia na wzrost transformaty}`, Lemma 3.13
  `\label{lem o charakteryzacji f potegowej}`) and Section 3.3 (Feller's Laplace transform
  uniqueness on `[0, ∞)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_21425

/-! ### Elementary inequalities for `H(z) = exp (-z) - 1 + z` -/

section JumpKernel

/-- The compensated Laplace jump kernel `H(z) = e^{-z} - 1 + z`. -/
def laplaceJumpKernel (z : ℝ) : ℝ := Real.exp (-z) - 1 + z

theorem laplaceJumpKernel_def (z : ℝ) :
    laplaceJumpKernel z = Real.exp (-z) - 1 + z := rfl

@[simp, grind =]
theorem laplaceJumpKernel_zero : laplaceJumpKernel 0 = 0 := by
  simp [laplaceJumpKernel]

@[fun_prop]
theorem continuous_laplaceJumpKernel : Continuous laplaceJumpKernel := by
  unfold laplaceJumpKernel; fun_prop

@[fun_prop]
theorem measurable_laplaceJumpKernel : Measurable laplaceJumpKernel :=
  continuous_laplaceJumpKernel.measurable

/-- `laplaceJumpKernel z ≥ 0` for every real `z`. -/
theorem laplaceJumpKernel_nonneg (z : ℝ) : 0 ≤ laplaceJumpKernel z := by
  have h := Real.add_one_le_exp (-z)
  unfold laplaceJumpKernel; linarith

/-- `laplaceJumpKernel z > 0` for every `z ≠ 0`. -/
theorem laplaceJumpKernel_pos {z : ℝ} (hz : z ≠ 0) : 0 < laplaceJumpKernel z := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hz)
  unfold laplaceJumpKernel; linarith

private lemma hasDerivAt_laplaceJumpKernel (z : ℝ) :
    HasDerivAt laplaceJumpKernel (1 - Real.exp (-z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_id z).neg.exp)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x) (-Real.exp (-z) + 1) z :=
    (h1.sub_const 1).add (hasDerivAt_id z)
  have hfun : laplaceJumpKernel = fun x : ℝ ↦ Real.exp (-x) - 1 + x := rfl
  rw [hfun]; convert h2 using 1; ring

/-- `laplaceJumpKernel` is strictly increasing on `[0, ∞)` (Lemma 3.9). -/
theorem strictMonoOn_laplaceJumpKernel : StrictMonoOn laplaceJumpKernel (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_laplaceJumpKernel.continuousOn ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_laplaceJumpKernel x).deriv]
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- `laplaceJumpKernel` is monotone on `[0, ∞)`. -/
theorem monotoneOn_laplaceJumpKernel : MonotoneOn laplaceJumpKernel (Set.Ici 0) :=
  strictMonoOn_laplaceJumpKernel.monotoneOn

/-- `laplaceJumpKernel` is convex on `ℝ` (hence on `[0, ∞)`, Lemma 3.9). -/
theorem convexOn_laplaceJumpKernel : ConvexOn ℝ Set.univ laplaceJumpKernel := by
  have hd1 : deriv laplaceJumpKernel = fun t ↦ 1 - Real.exp (-t) :=
    funext fun t ↦ (hasDerivAt_laplaceJumpKernel t).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).neg.exp).const_sub 1
  refine convexOn_of_deriv2_nonneg convex_univ continuous_laplaceJumpKernel.continuousOn
    (fun x _ ↦ (hasDerivAt_laplaceJumpKernel x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · rw [hd1]; exact (hd2 x).differentiableAt.differentiableWithinAt
  · rw [Function.iterate_succ_apply, Function.iterate_one, hd1, (hd2 x).deriv]
    exact (Real.exp_pos _).le

/-- Upper bound `H(z) ≤ z ^ 2 / 2` for `z ≥ 0`. -/
theorem laplaceJumpKernel_le_half_sq {z : ℝ} (hz : 0 ≤ z) :
    laplaceJumpKernel z ≤ z ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - laplaceJumpKernel x
  have hd : ∀ x : ℝ, HasDerivAt g (x - (1 - Real.exp (-x))) x := fun x ↦ by
    have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_laplaceJumpKernel x)
    have hfun : g = fun y : ℝ ↦ y ^ 2 / 2 - laplaceJumpKernel y := rfl
    rw [hfun]; convert h1 using 1; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hd x).deriv]
    have hnn := laplaceJumpKernel_nonneg x
    unfold laplaceJumpKernel at hnn; linarith
  have h0 : g 0 ≤ g z := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [g] at h0; simp at h0; linarith

/-- Upper bound `H(z) ≤ z` for `z ≥ 0`. -/
theorem laplaceJumpKernel_le_self {z : ℝ} (hz : 0 ≤ z) :
    laplaceJumpKernel z ≤ z := by
  have h1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold laplaceJumpKernel; linarith

/-- Combined upper bound `H(z) ≤ min z (z ^ 2)` for `z ≥ 0`. -/
theorem laplaceJumpKernel_le_min_sq_self {z : ℝ} (hz : 0 ≤ z) :
    laplaceJumpKernel z ≤ min z (z ^ 2) :=
  le_min (laplaceJumpKernel_le_self hz)
    ((laplaceJumpKernel_le_half_sq hz).trans (by nlinarith [sq_nonneg z]))

/-- Lower bound `z ^ 2 / 2 - z ^ 3 / 6 ≤ H(z)` for `z ≥ 0`. -/
theorem half_sq_sub_sixth_cube_le_laplaceJumpKernel {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / 2 - z ^ 3 / 6 ≤ laplaceJumpKernel z := by
  let g : ℝ → ℝ := fun x ↦ laplaceJumpKernel x - (x ^ 2 / 2 - x ^ 3 / 6)
  have hd : ∀ x : ℝ, HasDerivAt g (1 - Real.exp (-x) - (x - x ^ 2 / 2)) x := fun x ↦ by
    have h1 := (hasDerivAt_laplaceJumpKernel x).sub
      (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 6))
    have hfun : g = fun y : ℝ ↦ laplaceJumpKernel y - (y ^ 2 / 2 - y ^ 3 / 6) := rfl
    rw [hfun]; convert h1 using 1; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hd x).deriv]
    have hle := laplaceJumpKernel_le_half_sq (le_of_lt (by simpa using hx))
    unfold laplaceJumpKernel at hle; linarith
  have h0 : g 0 ≤ g z := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [g] at h0; simp at h0; linarith

/-- Combined lower bound `(1 / 6) * min z (z ^ 2) ≤ H(z)` for `z ≥ 0`. -/
theorem one_sixth_min_sq_self_le_laplaceJumpKernel {z : ℝ} (hz : 0 ≤ z) :
    (1 / 6 : ℝ) * min z (z ^ 2) ≤ laplaceJumpKernel z := by
  by_cases hz1 : z ≤ 1
  · have hmin : min z (z ^ 2) = z ^ 2 := min_eq_right (by nlinarith)
    rw [hmin]
    have hcube : z ^ 3 ≤ z ^ 2 := by nlinarith [sq_nonneg z]
    have hlow := half_sq_sub_sixth_cube_le_laplaceJumpKernel hz
    nlinarith
  · push Not at hz1
    have hmin : min z (z ^ 2) = z := min_eq_left (by nlinarith)
    rw [hmin]
    by_cases hz2 : z ≤ 2
    · have hlow := half_sq_sub_sixth_cube_le_laplaceJumpKernel hz
      have hquad : (1 / 6 : ℝ) * z ≤ z ^ 2 / 2 - z ^ 3 / 6 := by
        nlinarith [sq_nonneg (z - 3 / 2)]
      linarith
    · push Not at hz2
      have hexp_nn : 0 ≤ Real.exp (-z) := (Real.exp_pos (-z)).le
      unfold laplaceJumpKernel
      linarith

private lemma mul_one_sub_exp_neg_le_two_kernel {s : ℝ} (hs : 0 ≤ s) :
    s * (1 - Real.exp (-s)) ≤ 2 * laplaceJumpKernel s := by
  let f : ℝ → ℝ := fun x ↦ 2 * laplaceJumpKernel x - x * (1 - Real.exp (-x))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 - (1 + x) * Real.exp (-x)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * laplaceJumpKernel y)
        (2 * (1 - Real.exp (-x))) x := (hasDerivAt_laplaceJumpKernel x).const_mul 2
    have hd2 : HasDerivAt (fun y : ℝ ↦ y * (1 - Real.exp (-y)))
        (1 * (1 - Real.exp (-x)) + x * Real.exp (-x)) x := by
      have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).neg.exp).const_sub 1)
      convert h using 1
      · ext y; simp
      · simp [mul_neg]
    have hfun : f = fun y : ℝ ↦ 2 * laplaceJumpKernel y - y * (1 - Real.exp (-y)) := rfl
    rw [hfun]; convert hd1.sub hd2 using 1; ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hf_deriv x).deriv]
    have hx_nn : 0 ≤ x := le_of_lt (by simpa using hx)
    have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hmul : (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h0 : f 0 ≤ f s := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  dsimp [f] at h0; simp at h0; linarith

private lemma laplaceJumpKernel_mul_le_sq_of_one_le {z t : ℝ} (hz : 0 ≤ z) (ht : 1 ≤ t) :
    laplaceJumpKernel (t * z) ≤ t ^ 2 * laplaceJumpKernel z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  let g : ℝ → ℝ := fun u ↦ laplaceJumpKernel (u * z) / u ^ 2
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine ContinuousOn.div
      (continuous_laplaceJumpKernel.comp (continuous_id.mul continuous_const)).continuousOn
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (ne_of_gt hu)
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g
        (((u * z) * (1 - Real.exp (-(u * z))) - 2 * laplaceJumpKernel (u * z)) / u ^ 3) u := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hnum : HasDerivAt (fun s : ℝ ↦ laplaceJumpKernel (s * z))
        ((1 - Real.exp (-(u * z))) * z) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_laplaceJumpKernel (u * z)).comp u ((hasDerivAt_id u).mul_const z)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    convert hnum.div hden (pow_ne_zero 2 hu_ne) using 1
    field_simp [hu_ne]
  have hg_anti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hg_cont
      (fun u hu ↦ (hg_deriv u (by simpa using hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioi] at hu
    rw [(hg_deriv u hu).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg (le_of_lt hu) 3)
    have hle := mul_one_sub_exp_neg_le_two_kernel (mul_nonneg (le_of_lt hu) hz_pos.le)
    linarith
  have hle : g t ≤ g 1 := hg_anti zero_lt_one (lt_of_lt_of_le zero_lt_one ht) ht
  dsimp [g] at hle; simp only [one_mul, one_pow, div_one] at hle
  rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht))] at hle
  linarith [show laplaceJumpKernel z * t ^ 2 = t ^ 2 * laplaceJumpKernel z by ring]

/-- **Lemma 3.9 (`\label{lem oszacownaia na funkcje podcalkowa}`)**: for `z ≥ 0` and `t > 0`,
`min(1, t²) H(z) ≤ H(t z) ≤ max(1, t²) H(z)`. -/
theorem laplaceJumpKernel_mul_bounds {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    min 1 (t ^ 2) * laplaceJumpKernel z ≤ laplaceJumpKernel (t * z) ∧
      laplaceJumpKernel (t * z) ≤ max 1 (t ^ 2) * laplaceJumpKernel z := by
  by_cases ht1 : 1 ≤ t
  · have ht_sq : 1 ≤ t ^ 2 := by nlinarith
    rw [min_eq_left ht_sq, max_eq_right ht_sq, one_mul]
    exact ⟨monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr hz)
        (Set.mem_Ici.mpr (mul_nonneg ht.le hz)) (le_mul_of_one_le_left hz ht1),
      laplaceJumpKernel_mul_le_sq_of_one_le hz ht1⟩
  · push Not at ht1
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right ht_sq, max_eq_left ht_sq, one_mul]
    have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1.le
    have htz_nn : 0 ≤ t * z := mul_nonneg ht.le hz
    have h1 := laplaceJumpKernel_mul_le_sq_of_one_le htz_nn hinv
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, inv_pow,
      le_inv_mul_iff₀ (sq_pos_of_pos ht)] at h1
    refine ⟨h1, ?_⟩
    exact monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr htz_nn) (Set.mem_Ici.mpr hz)
      (mul_le_of_le_one_left hz ht1.le)

/-- Super-homogeneity `t H(z) ≤ H(t z)` for `z ≥ 0` and `1 ≤ t`. -/
theorem mul_laplaceJumpKernel_le_of_one_le {z t : ℝ} (hz : 0 ≤ z) (ht : 1 ≤ t) :
    t * laplaceJumpKernel z ≤ laplaceJumpKernel (t * z) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  rcases ht.eq_or_lt with rfl | ht_gt
  · simp
  have hconv := convexOn_laplaceJumpKernel.secant_mono_aux1 (x := 0) (y := z) (z := t * z)
    trivial trivial hz_pos (lt_mul_of_one_lt_left hz_pos ht_gt)
  simp only [laplaceJumpKernel_zero, sub_zero] at hconv
  have h1 : t * z * laplaceJumpKernel z = t * laplaceJumpKernel z * z := by ring
  have h2 : (t * z - z) * 0 + z * laplaceJumpKernel (t * z) = laplaceJumpKernel (t * z) * z := by
    ring
  have hcancel : (t * laplaceJumpKernel z) * z ≤ laplaceJumpKernel (t * z) * z := by linarith
  exact le_of_mul_le_mul_right hcancel hz_pos

end JumpKernel

/-! ### Radial Laplace exponent `J_ρ(b)` and growth estimates -/

section RadialLaplace

/-- A nonnegative Borel measure `ρ` on `ℝ` is a **radial Lévy martingale measure** if it is
concentrated on `(0, ∞)` and integrates `min(v², v)` on `(0, ∞)` (`\label{Ro}`). -/
def IsRadialLevyMeasure (ρ : Measure ℝ) : Prop :=
  ρ (Set.Iic 0) = 0 ∧ IntegrableOn (fun v : ℝ ↦ min (v ^ 2) v) (Set.Ioi 0) ρ

theorem isRadialLevyMeasure_def (ρ : Measure ℝ) :
    IsRadialLevyMeasure ρ ↔
      ρ (Set.Iic 0) = 0 ∧ IntegrableOn (fun v : ℝ ↦ min (v ^ 2) v) (Set.Ioi 0) ρ := Iff.rfl

/-- The compensated Laplace exponent `J_ρ(b) = ∫_{(0, ∞)} (e^{-b v} - 1 + b v) ρ(dv)`
(`\label{funkcja Jot}`). -/
def radialLaplaceExponent (ρ : Measure ℝ) (b : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), laplaceJumpKernel (b * v) ∂ρ

theorem radialLaplaceExponent_def (ρ : Measure ℝ) (b : ℝ) :
    radialLaplaceExponent ρ b = ∫ v in Set.Ioi (0 : ℝ), laplaceJumpKernel (b * v) ∂ρ := rfl

@[simp]
theorem radialLaplaceExponent_zero (ρ : Measure ℝ) :
    radialLaplaceExponent ρ 0 = 0 := by
  simp [radialLaplaceExponent]

/-- `radialLaplaceExponent ρ b ≥ 0` for all `ρ` and `b`. -/
theorem radialLaplaceExponent_nonneg (ρ : Measure ℝ) (b : ℝ) :
    0 ≤ radialLaplaceExponent ρ b :=
  integral_nonneg fun _ ↦ laplaceJumpKernel_nonneg _

/-- Integrability of `v ↦ laplaceJumpKernel (b * v)` on `(0, ∞)` for `b ≥ 0`. -/
theorem integrableOn_laplaceJumpKernel_Ioi {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun v : ℝ ↦ laplaceJumpKernel (b * v)) (Set.Ioi 0) ρ := by
  refine (hρ.2.const_mul (max 1 (b ^ 2))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_eq_abs, abs_of_nonneg (laplaceJumpKernel_nonneg _)]
  have hle : laplaceJumpKernel (b * v) ≤ max 1 (b ^ 2) * laplaceJumpKernel v := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [laplaceJumpKernel_nonneg v]
    · exact (laplaceJumpKernel_mul_bounds hv.le hb_pos).2
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [min_comm]
  exact laplaceJumpKernel_le_min_sq_self hv.le

/-- Monotonicity of `radialLaplaceExponent` in the measure `ρ`. -/
theorem radialLaplaceExponent_mono_measure {ρ₁ ρ₂ : Measure ℝ} (hle : ρ₁ ≤ ρ₂)
    (hρ₂ : IsRadialLevyMeasure ρ₂) {b : ℝ} (hb : 0 ≤ b) :
    radialLaplaceExponent ρ₁ b ≤ radialLaplaceExponent ρ₂ b :=
  integral_mono_measure (Measure.restrict_mono_measure hle (Set.Ioi 0))
    (ae_of_all _ fun _ ↦ laplaceJumpKernel_nonneg _)
    (integrableOn_laplaceJumpKernel_Ioi hρ₂ hb)

/-- **Corollary 3.10 (`\label{lem oszacownaia na wzrost transformaty}`)**: for `z ≥ 0` and `t > 0`,
`min(1, t²) J_ρ(z) ≤ J_ρ(t z) ≤ max(1, t²) J_ρ(z)`. -/
theorem radialLaplaceExponent_mul_bounds {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    min 1 (t ^ 2) * radialLaplaceExponent ρ z ≤ radialLaplaceExponent ρ (t * z) ∧
      radialLaplaceExponent ρ (t * z) ≤ max 1 (t ^ 2) * radialLaplaceExponent ρ z := by
  have hint_z := integrableOn_laplaceJumpKernel_Ioi hρ hz
  have hint_tz := integrableOn_laplaceJumpKernel_Ioi hρ (mul_nonneg ht.le hz)
  rw [radialLaplaceExponent_def, radialLaplaceExponent_def, ← integral_const_mul,
    ← integral_const_mul]
  refine ⟨integral_mono_ae (hint_z.const_mul _) hint_tz ?_,
    integral_mono_ae hint_tz (hint_z.const_mul _) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    simpa [mul_assoc] using (laplaceJumpKernel_mul_bounds (mul_nonneg hz hv.le) ht).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    simpa [mul_assoc] using (laplaceJumpKernel_mul_bounds (mul_nonneg hz hv.le) ht).2

/-- `radialLaplaceExponent ρ b = 0` for `b > 0` iff `ρ (Set.Ioi 0) = 0`. -/
theorem radialLaplaceExponent_eq_zero_iff {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b : ℝ} (hb : 0 < b) :
    radialLaplaceExponent ρ b = 0 ↔ ρ (Set.Ioi 0) = 0 := by
  rw [radialLaplaceExponent_def, integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ laplaceJumpKernel_nonneg _)
    (integrableOn_laplaceJumpKernel_Ioi hρ hb.le)]
  constructor
  · intro hae
    rw [← Measure.restrict_apply_self]
    refine measure_mono_null (s := Set.Ioi (0 : ℝ)) ?_ (ae_iff.mp hae)
    intro v (hv : 0 < v)
    simp only [Set.mem_ofPred_eq]
    exact (laplaceJumpKernel_pos (mul_ne_zero hb.ne' hv.ne')).ne'
  · intro h0
    have hres : ρ.restrict (Set.Ioi (0 : ℝ)) = 0 := Measure.restrict_eq_zero.mpr h0
    rw [hres]; rfl

/-- Strict positivity of `radialLaplaceExponent ρ b` for `b > 0` when `ρ (Set.Ioi 0) ≠ 0`. -/
theorem radialLaplaceExponent_pos {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    (hne : ρ (Set.Ioi 0) ≠ 0) {b : ℝ} (hb : 0 < b) :
    0 < radialLaplaceExponent ρ b :=
  lt_of_le_of_ne (radialLaplaceExponent_nonneg ρ b)
    (Ne.symm (mt (radialLaplaceExponent_eq_zero_iff hρ hb).mp hne))

/-- `radialLaplaceExponent ρ` is strictly increasing on `[0, ∞)` when `ρ (Set.Ioi 0) ≠ 0`. -/
theorem strictMonoOn_radialLaplaceExponent {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    (hne : ρ (Set.Ioi 0) ≠ 0) :
    StrictMonoOn (radialLaplaceExponent ρ) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases (Set.mem_Ici.mp ha).eq_or_lt with rfl | ha_pos
  · rw [radialLaplaceExponent_zero]
    exact radialLaplaceExponent_pos hρ hne hab
  · have ht : 1 < b / a := (one_lt_div ha_pos).mpr hab
    have h1 := (radialLaplaceExponent_mul_bounds hρ ha_pos.le (by positivity : 0 < b / a)).1
    rw [div_mul_cancel₀ _ ha_pos.ne', min_eq_left (by nlinarith), one_mul] at h1
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    have hdiff : ∫ v in Set.Ioi (0 : ℝ),
        (laplaceJumpKernel (b * v) - laplaceJumpKernel (a * v)) ∂ρ = 0 := by
      rw [integral_sub (integrableOn_laplaceJumpKernel_Ioi hρ (Set.mem_Ici.mp hb))
        (integrableOn_laplaceJumpKernel_Ioi hρ ha_pos.le), ← radialLaplaceExponent_def,
        ← radialLaplaceExponent_def, heq, sub_self]
    have hae_diff := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ sub_nonneg.mpr
        (monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr (mul_nonneg ha_pos.le hv.le))
          (Set.mem_Ici.mpr (mul_nonneg (Set.mem_Ici.mp hb) hv.le))
          (mul_le_mul_of_nonneg_right hab.le hv.le)))
      ((integrableOn_laplaceJumpKernel_Ioi hρ (Set.mem_Ici.mp hb)).sub
        (integrableOn_laplaceJumpKernel_Ioi hρ ha_pos.le))).mp hdiff
    refine hne ?_
    rw [← Measure.restrict_apply_self]
    refine measure_mono_null (s := Set.Ioi (0 : ℝ)) ?_ (ae_iff.mp hae_diff)
    intro v (hv : 0 < v)
    simp only [Set.mem_ofPred_eq]
    exact sub_ne_zero.mpr (strictMonoOn_laplaceJumpKernel
      (Set.mem_Ici.mpr (mul_nonneg ha_pos.le hv.le))
      (Set.mem_Ici.mpr (mul_nonneg (Set.mem_Ici.mp hb) hv.le))
      (mul_lt_mul_of_pos_right hab hv)).ne'

/-- Continuity of `radialLaplaceExponent ρ` on `[0, ∞)`. -/
theorem continuousOn_radialLaplaceExponent {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ) :
    ContinuousOn (radialLaplaceExponent ρ) (Set.Ici 0) := by
  intro b₀ hb₀
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun v ↦ max 1 ((b₀ + 1) ^ 2) * min (v ^ 2) v)
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (hρ.2.const_mul _) ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : b₀ < b₀ + 1)),
      self_mem_nhdsWithin] with b (hb1 : b < b₀ + 1) (hb0 : 0 ≤ b)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_eq_abs, abs_of_nonneg (laplaceJumpKernel_nonneg _)]
    have hle1 : laplaceJumpKernel (b * v) ≤ laplaceJumpKernel ((b₀ + 1) * v) :=
      monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr (mul_nonneg hb0 hv.le))
        (Set.mem_Ici.mpr (mul_nonneg (by linarith [Set.mem_Ici.mp hb₀]) hv.le))
        (mul_le_mul_of_nonneg_right hb1.le hv.le)
    have hle2 : laplaceJumpKernel ((b₀ + 1) * v) ≤
        max 1 ((b₀ + 1) ^ 2) * laplaceJumpKernel v :=
      (laplaceJumpKernel_mul_bounds hv.le (by linarith [Set.mem_Ici.mp hb₀])).2
    refine (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [min_comm]; exact laplaceJumpKernel_le_min_sq_self hv.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact ((continuous_laplaceJumpKernel.comp
      (continuous_id.mul continuous_const)).tendsto b₀).mono_left nhdsWithin_le_nhds

end RadialLaplace

/-! ### Power-law characterization from two incommensurable scalings (Lemma 3.13) -/

section PowerLawCharacterization

private lemma radialLaplaceExponent_zpow_mul {ρ : Measure ℝ}
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hscale : ∀ b ≥ 0, radialLaplaceExponent ρ (β * b) = η * radialLaplaceExponent ρ b)
    (m : ℤ) {b : ℝ} (hb : 0 ≤ b) :
    radialLaplaceExponent ρ (β ^ m * b) = η ^ m * radialLaplaceExponent ρ b := by
  have hinv : ∀ c ≥ 0, radialLaplaceExponent ρ (β⁻¹ * c) = η⁻¹ * radialLaplaceExponent ρ c := by
    intro c hc
    have h1 := hscale (β⁻¹ * c) (mul_nonneg (inv_nonneg.mpr hβ.le) hc)
    rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h1
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
  induction m generalizing b with
  | zero => simp
  | succ n ih =>
    rw [zpow_add₀ hβ.ne', zpow_one, zpow_add₀ hη.ne', zpow_one, mul_comm (β ^ (n : ℤ)) β,
      mul_assoc, hscale _ (mul_nonneg (zpow_nonneg hβ.le _) hb), ih hb]
    ring
  | pred n ih =>
    rw [zpow_sub_one₀ hβ.ne', zpow_sub_one₀ hη.ne', mul_comm (β ^ (-(n : ℤ))) β⁻¹,
      mul_assoc, hinv _ (mul_nonneg (zpow_nonneg hβ.le _) hb), ih hb]
    ring

private lemma tendsto_radialLaplaceExponent_div_sq_atTop {ρ : Measure ℝ}
    (hρ : IsRadialLevyMeasure ρ) :
    Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ t / t ^ 2) atTop (𝓝 0) := by
  have hrew : ∀ᶠ t : ℝ in atTop,
      radialLaplaceExponent ρ t / t ^ 2 =
        ∫ v in Set.Ioi (0 : ℝ), (laplaceJumpKernel (t * v) / t ^ 2) ∂ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [radialLaplaceExponent_def, ← integral_div]
  rw [tendsto_congr' hrew]
  have hzero : (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) ∂ρ := by simp
  conv_rhs => rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun v ↦ min (v ^ 2) v)
    (Eventually.of_forall fun t ↦
      (by fun_prop : Continuous fun v ↦ laplaceJumpKernel (t * v) / t ^ 2).aestronglyMeasurable)
    ?_ hρ.2 ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (laplaceJumpKernel_nonneg _) (sq_nonneg t))]
    have h1 : laplaceJumpKernel (t * v) / t ^ 2 ≤ laplaceJumpKernel v := by
      rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht)),
        mul_comm (laplaceJumpKernel v)]
      exact laplaceJumpKernel_mul_le_sq_of_one_le hv.le ht
    refine h1.trans ?_
    rw [min_comm]; exact laplaceJumpKernel_le_min_sq_self hv.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hpow2 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    have hlim : Tendsto (fun t : ℝ ↦ (Real.exp (-(t * v)) - 1 + t * v) / t ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(t * v)) / t ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hpow2
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg t)),
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg t))
          (Real.exp_le_one_iff.mpr (by nlinarith))
      have h2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) atTop (𝓝 0) := by
        simpa [one_div] using hpow2
      have h3 : Tendsto (fun t : ℝ ↦ (t * v) / t ^ 2) atTop (𝓝 0) := by
        have heq : ∀ᶠ t : ℝ in atTop, (t * v) / t ^ 2 = v * t⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
          field_simp [ht.ne']
        rw [tendsto_congr' heq]
        simpa using (tendsto_const_nhds (x := v)).mul tendsto_inv_atTop_zero
      have hcomb := (h1.sub h2).add h3
      simp only [sub_zero, add_zero] at hcomb
      refine hcomb.congr fun t ↦ ?_; ring
    simpa [laplaceJumpKernel] using hlim

private lemma tendsto_radialLaplaceExponent_div_id_nhdsWithin_zero {ρ : Measure ℝ}
    (hρ : IsRadialLevyMeasure ρ) :
    Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ t / t) (𝓝[>] 0) (𝓝 0) := by
  have hrew : ∀ᶠ t : ℝ in 𝓝[>] 0,
      radialLaplaceExponent ρ t / t =
        ∫ v in Set.Ioi (0 : ℝ), (laplaceJumpKernel (t * v) / t) ∂ρ := by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [radialLaplaceExponent_def, ← integral_div]
  rw [tendsto_congr' hrew]
  have hzero : (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) ∂ρ := by simp
  conv_rhs => rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun v ↦ min (v ^ 2) v)
    (Eventually.of_forall fun t ↦
      (by fun_prop : Continuous fun v ↦ laplaceJumpKernel (t * v) / t).aestronglyMeasurable)
    ?_ hρ.2 ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t
      (ht1 : t < 1) (ht0 : 0 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (laplaceJumpKernel_nonneg _) ht0.le),
      div_le_iff₀ ht0]
    have hle1 : laplaceJumpKernel (t * v) ≤ laplaceJumpKernel v :=
      monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr (mul_nonneg ht0.le hv.le))
        (Set.mem_Ici.mpr hv.le) (mul_le_of_le_one_left hv.le ht1.le)
    have hle2 : laplaceJumpKernel (t * v) ≤ t * (v ^ 2) := by
      have hq := laplaceJumpKernel_le_half_sq (mul_nonneg ht0.le hv.le)
      nlinarith [sq_nonneg v]
    have hle3 : laplaceJumpKernel (t * v) ≤ v * t := by
      linarith [laplaceJumpKernel_le_self (mul_nonneg ht0.le hv.le)]
    rw [min_mul_of_nonneg _ _ ht0.le]
    exact le_min (by linarith) (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    have hderiv : HasDerivAt (laplaceJumpKernel ∘ fun y : ℝ ↦ y * v) 0 0 := by
      simpa using (hasDerivAt_laplaceJumpKernel (0 * v)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).mul_const v)
    have hslope := hderiv.tendsto_slope_zero
    simp only [Function.comp_apply, laplaceJumpKernel_zero, sub_zero, zero_mul, smul_eq_mul,
      inv_mul_eq_div] at hslope
    simpa only [zero_add] using
      hslope.mono_left (nhdsWithin_mono (0 : ℝ) fun (_ : ℝ) (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')

/-- **Lemma 3.13 (`\label{lem o charakteryzacji f potegowej}`)**: if `J_ρ(β b) = η J_ρ(b)` and
`J_ρ(γ b) = θ J_ρ(b)` for all `b ≥ 0` with `β, γ > 1`, `η, θ > 1`, and `ln β / ln γ ∉ ℚ`, and
`ρ (Set.Ioi 0) ≠ 0`, then `J_ρ(b) = C * b ^ α` for all `b ≥ 0`, with `C > 0` and `α ∈ (1, 2)`. -/
theorem power_law_of_two_incommensurable_scalings {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    (hne : ρ (Set.Ioi 0) ≠ 0) {β γ η θ : ℝ} (hβ : 1 < β) (hγ : 1 < γ)
    (hirr : Irrational (Real.log β / Real.log γ)) (hη : 1 < η) (hθ : 1 < θ)
    (hscale_β : ∀ b ≥ 0, radialLaplaceExponent ρ (β * b) = η * radialLaplaceExponent ρ b)
    (hscale_γ : ∀ b ≥ 0, radialLaplaceExponent ρ (γ * b) = θ * radialLaplaceExponent ρ b) :
    ∃ C > 0, ∃ α ∈ Set.Ioo (1 : ℝ) 2, ∀ b ≥ 0, radialLaplaceExponent ρ b = C * b ^ α := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ
  have hlogη : 0 < Real.log η := Real.log_pos hη
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ
  have hJ1_pos : 0 < radialLaplaceExponent ρ 1 := radialLaplaceExponent_pos hρ hne zero_lt_one
  have hcomb : ∀ (m n : ℤ) {b : ℝ}, 0 ≤ b →
      radialLaplaceExponent ρ (Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) * b) =
        Real.exp ((m : ℝ) * Real.log η + (n : ℝ) * Real.log θ) * radialLaplaceExponent ρ b := by
    intro m n b hb
    have h1 : Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) = β ^ m * γ ^ n := by
      rw [Real.exp_add, mul_comm (m : ℝ) (Real.log β), Real.exp_mul, Real.exp_log hβ_pos,
        Real.rpow_intCast, mul_comm (n : ℝ) (Real.log γ), Real.exp_mul, Real.exp_log hγ_pos,
        Real.rpow_intCast]
    have h2 : Real.exp ((m : ℝ) * Real.log η + (n : ℝ) * Real.log θ) = η ^ m * θ ^ n := by
      rw [Real.exp_add, mul_comm (m : ℝ) (Real.log η), Real.exp_mul, Real.exp_log hη_pos,
        Real.rpow_intCast, mul_comm (n : ℝ) (Real.log θ), Real.exp_mul, Real.exp_log hθ_pos,
        Real.rpow_intCast]
    rw [h1, h2, mul_assoc, radialLaplaceExponent_zpow_mul hβ_pos hη_pos hscale_β m
        (mul_nonneg (zpow_nonneg hγ_pos.le _) hb),
      radialLaplaceExponent_zpow_mul hγ_pos hθ_pos hscale_γ n hb, mul_assoc]
  have hdense : Dense (intLinearSpanPair (Real.log β) (Real.log γ)) :=
    dense_intLinearSpanPair hlogβ hlogγ hirr
  have hratio_eq : Real.log β / Real.log γ = Real.log η / Real.log θ := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ₀ := min (min (Real.log β / 2) (Real.log γ / 2))
      (ε / (1 / Real.log γ + 2 / Real.log θ))
    have hδ₀ : 0 < δ₀ := by
      have hden : 0 < 1 / Real.log γ + 2 / Real.log θ := by positivity
      exact lt_min (lt_min (half_pos hlogβ) (half_pos hlogγ)) (div_pos hε hden)
    obtain ⟨x, hx_ball, m, n, rfl⟩ := Metric.dense_iff.mp hdense
      (Real.log β + δ₀ / 2) (δ₀ / 2) (half_pos hδ₀)
    rw [Metric.mem_ball, Real.dist_eq] at hx_ball
    let m' : ℤ := m - 1
    let n' : ℤ := -n
    have hdiff : |(m' : ℝ) * Real.log β - (n' : ℝ) * Real.log γ| < δ₀ := by
      have heq : (m' : ℝ) * Real.log β - (n' : ℝ) * Real.log γ =
          (((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) - (Real.log β + δ₀ / 2)) + δ₀ / 2 := by
        dsimp [m', n']; push_cast; ring
      rw [heq]
      calc |(((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) - (Real.log β + δ₀ / 2)) + δ₀ / 2|
          ≤ |(m : ℝ) * Real.log β + (n : ℝ) * Real.log γ - (Real.log β + δ₀ / 2)| +
              |δ₀ / 2| := abs_add_le _ _
        _ < δ₀ / 2 + δ₀ / 2 := by rw [abs_of_pos (half_pos hδ₀)]; linarith
        _ = δ₀ := add_halves δ₀
    have hm'_ne : m' ≠ 0 := by
      intro hm0
      rw [hm0, Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul,
        abs_of_pos hlogγ] at hdiff
      have hn_ne : n' ≠ 0 := by
        intro hn0
        have hm1 : m = 1 := by omega
        have hn0' : n = 0 := by omega
        rw [hm1, hn0'] at hx_ball
        push_cast at hx_ball
        have hcalc : (1 : ℝ) * Real.log β + 0 * Real.log γ - (Real.log β + δ₀ / 2) = -(δ₀ / 2) := by
          ring
        rw [hcalc, abs_neg, abs_of_pos (half_pos hδ₀)] at hx_ball
        linarith
      have h1_le : (1 : ℝ) ≤ |(n' : ℝ)| := by
        rcases lt_trichotomy n' 0 with hn | hn | hn
        · have hle : (n' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
          rw [abs_of_neg (by linarith)]; linarith
        · exact absurd hn hn_ne
        · have hge : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn
          rw [abs_of_pos (by linarith)]; exact hge
      have hle1 : Real.log γ ≤ |(n' : ℝ)| * Real.log γ := le_mul_of_one_le_left hlogγ.le h1_le
      have hle2 : δ₀ ≤ Real.log γ / 2 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hm'_ge : (1 : ℝ) ≤ |(m' : ℝ)| := by
      rcases lt_trichotomy m' 0 with hm | hm | hm
      · have hle : (m' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
        rw [abs_of_neg (by linarith)]; linarith
      · exact absurd hm hm'_ne
      · have hge : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm
        rw [abs_of_pos (by linarith)]; exact hge
    have h1 : |(m' : ℝ) * Real.log β - (n' : ℝ) * Real.log γ| ≤ δ₀ := hdiff.le
    let t := Real.exp ((m' : ℝ) * Real.log β - (n' : ℝ) * Real.log γ)
    let z := Real.exp ((n' : ℝ) * Real.log γ)
    have ht_pos : 0 < t := Real.exp_pos _
    have hz_pos : 0 < z := Real.exp_pos _
    have hbounds := radialLaplaceExponent_mul_bounds hρ hz_pos.le ht_pos
    have htz_eq : t * z = Real.exp ((m' : ℝ) * Real.log β + (0 : ℤ) * Real.log γ) * 1 := by
      dsimp [t, z]; rw [← Real.exp_add]; simp
    have hz_eq : z = Real.exp ((0 : ℤ) * Real.log β + (n' : ℝ) * Real.log γ) * 1 := by
      dsimp [z]; simp
    rw [htz_eq, hcomb m' 0 zero_le_one] at hbounds
    rw [hz_eq, hcomb 0 n' zero_le_one] at hbounds
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hbounds
    have hlo_exp : Real.exp (-2 * δ₀) ≤
        Real.exp ((m' : ℝ) * Real.log η - (n' : ℝ) * Real.log θ) := by
      have hmin_ge : Real.exp (-2 * δ₀) ≤ min 1 (t ^ 2) := by
        refine le_min (Real.exp_le_one_iff.mpr (by linarith)) ?_
        dsimp [t]; rw [← Real.exp_nat_mul]; push_cast
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h1).1])
      have hmul1 : (Real.exp (-2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ)) *
          radialLaplaceExponent ρ 1 ≤
          Real.exp ((m' : ℝ) * Real.log η) * radialLaplaceExponent ρ 1 := by
        have hstep := (mul_le_mul_of_nonneg_right hmin_ge (by positivity)).trans hbounds.1
        linarith [show Real.exp (-2 * δ₀) *
          (Real.exp ((n' : ℝ) * Real.log θ) * radialLaplaceExponent ρ 1) =
          (Real.exp (-2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ)) *
            radialLaplaceExponent ρ 1 by ring]
      have hmul2 : Real.exp (-2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ) ≤
          Real.exp ((m' : ℝ) * Real.log η) :=
        le_of_mul_le_mul_right hmul1 hJ1_pos
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hmul2
    have hhi_exp : Real.exp ((m' : ℝ) * Real.log η - (n' : ℝ) * Real.log θ) ≤
        Real.exp (2 * δ₀) := by
      have hmax_le : max 1 (t ^ 2) ≤ Real.exp (2 * δ₀) := by
        refine max_le (Real.one_le_exp (by linarith)) ?_
        dsimp [t]; rw [← Real.exp_nat_mul]; push_cast
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h1).2])
      have hmul1 : Real.exp ((m' : ℝ) * Real.log η) * radialLaplaceExponent ρ 1 ≤
          (Real.exp (2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ)) *
            radialLaplaceExponent ρ 1 := by
        have hstep := hbounds.2.trans (mul_le_mul_of_nonneg_right hmax_le (by positivity))
        linarith [show Real.exp (2 * δ₀) *
          (Real.exp ((n' : ℝ) * Real.log θ) * radialLaplaceExponent ρ 1) =
          (Real.exp (2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ)) *
            radialLaplaceExponent ρ 1 by ring]
      have hmul2 : Real.exp ((m' : ℝ) * Real.log η) ≤
          Real.exp (2 * δ₀) * Real.exp ((n' : ℝ) * Real.log θ) :=
        le_of_mul_le_mul_right hmul1 hJ1_pos
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hmul2
    have h2 : |(m' : ℝ) * Real.log η - (n' : ℝ) * Real.log θ| ≤ 2 * δ₀ := by
      rw [abs_le]
      exact ⟨by linarith [Real.exp_le_exp.mp hlo_exp], by linarith [Real.exp_le_exp.mp hhi_exp]⟩
    have hq1 : |Real.log β / Real.log γ - (n' : ℝ) / (m' : ℝ)| ≤ δ₀ / Real.log γ := by
      have hm'_real_ne : (m' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm'_ne
      have heq : Real.log β / Real.log γ - (n' : ℝ) / (m' : ℝ) =
          ((m' : ℝ) * Real.log β - (n' : ℝ) * Real.log γ) / ((m' : ℝ) * Real.log γ) := by
        field_simp [hlogγ.ne', hm'_real_ne]
      rw [heq, abs_div, abs_mul, abs_of_pos hlogγ]
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left hδ₀.le hlogγ
        (le_mul_of_one_le_left hlogγ.le hm'_ge)
    have hq2 : |Real.log η / Real.log θ - (n' : ℝ) / (m' : ℝ)| ≤ 2 * δ₀ / Real.log θ := by
      have hm'_real_ne : (m' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm'_ne
      have heq : Real.log η / Real.log θ - (n' : ℝ) / (m' : ℝ) =
          ((m' : ℝ) * Real.log η - (n' : ℝ) * Real.log θ) / ((m' : ℝ) * Real.log θ) := by
        field_simp [hlogθ.ne', hm'_real_ne]
      rw [heq, abs_div, abs_mul, abs_of_pos hlogθ]
      refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hlogθ
        (le_mul_of_one_le_left hlogθ.le hm'_ge)
    have htri : |Real.log β / Real.log γ - Real.log η / Real.log θ| ≤
        δ₀ * (1 / Real.log γ + 2 / Real.log θ) := by
      calc |Real.log β / Real.log γ - Real.log η / Real.log θ|
          = |(Real.log β / Real.log γ - (n' : ℝ) / (m' : ℝ)) -
              (Real.log η / Real.log θ - (n' : ℝ) / (m' : ℝ))| := by ring_nf
        _ ≤ |Real.log β / Real.log γ - (n' : ℝ) / (m' : ℝ)| +
              |Real.log η / Real.log θ - (n' : ℝ) / (m' : ℝ)| := abs_sub _ _
        _ ≤ δ₀ / Real.log γ + 2 * δ₀ / Real.log θ := add_le_add hq1 hq2
        _ = δ₀ * (1 / Real.log γ + 2 / Real.log θ) := by ring
    have hden : 0 < 1 / Real.log γ + 2 / Real.log θ := by positivity
    have hδ₀_le : δ₀ ≤ ε / (1 / Real.log γ + 2 / Real.log θ) := min_le_right _ _
    exact htri.trans ((mul_le_mul_of_nonneg_right hδ₀_le hden.le).trans_eq
      (div_mul_cancel₀ ε hden.ne'))
  let α : ℝ := Real.log η / Real.log β
  have hα_pos : 0 < α := div_pos hlogη hlogβ
  have hα_eq2 : α = Real.log θ / Real.log γ := by
    dsimp [α]; rw [div_eq_div_iff hlogβ.ne' hlogγ.ne']
    have := (div_eq_div_iff hlogγ.ne' hlogθ.ne').mp hratio_eq
    linarith
  have hpow_dense : ∀ m n : ℤ,
      radialLaplaceExponent ρ (Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ)) =
        radialLaplaceExponent ρ 1 *
          (Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ)) ^ α := by
    intro m n
    have h := hcomb m n zero_le_one
    rw [mul_one] at h
    rw [h, mul_comm, ← Real.exp_mul]
    congr 2
    have hlogη' : Real.log η = α * Real.log β := by dsimp [α]; field_simp [hlogβ.ne']
    have hlogθ' : Real.log θ = α * Real.log γ := by rw [hα_eq2]; field_simp [hlogγ.ne']
    rw [hlogη', hlogθ']; ring
  have hpow_all : ∀ b ≥ 0, radialLaplaceExponent ρ b = radialLaplaceExponent ρ 1 * b ^ α := by
    intro b hb
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [Real.zero_rpow hα_pos.ne']
    let S : Set ℝ := Set.range fun p : ℤ × ℤ ↦
      Real.exp ((p.1 : ℝ) * Real.log β + (p.2 : ℝ) * Real.log γ)
    have hb_clos : b ∈ closure S := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      have harg_gt : 1 < 1 + ε / (2 * b) :=
        lt_add_of_pos_right 1 (div_pos hε (mul_pos two_pos hb_pos))
      obtain ⟨u, hu_ball, m, n, rfl⟩ := Metric.dense_iff.mp hdense (Real.log b)
        (Real.log (1 + ε / (2 * b))) (Real.log_pos harg_gt)
      rw [Metric.mem_ball, Real.dist_eq] at hu_ball
      refine ⟨Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ), ⟨(m, n), rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := (abs_lt.mp hu_ball).1
      have h2 := (abs_lt.mp hu_ball).2
      have hexp_hi : Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) < b + ε := by
        have := Real.exp_lt_exp.mpr (show (m : ℝ) * Real.log β + (n : ℝ) * Real.log γ <
          Real.log b + Real.log (1 + ε / (2 * b)) by linarith)
        rw [Real.exp_add (Real.log b) (Real.log _), Real.exp_log hb_pos,
          Real.exp_log (zero_lt_one.trans harg_gt)] at this
        have hcalc : b * (1 + ε / (2 * b)) = b + ε / 2 := by field_simp [hb_pos.ne']
        linarith
      have hexp_lo : b - ε < Real.exp ((m : ℝ) * Real.log β + (n : ℝ) * Real.log γ) := by
        have := Real.exp_lt_exp.mpr (show Real.log b - Real.log (1 + ε / (2 * b)) <
          (m : ℝ) * Real.log β + (n : ℝ) * Real.log γ by linarith)
        rw [sub_eq_add_neg, Real.exp_add (Real.log b) (-Real.log _), Real.exp_log hb_pos,
          Real.exp_neg, Real.exp_log (zero_lt_one.trans harg_gt)] at this
        have hmul_pos : 0 < 1 + ε / (2 * b) := by positivity
        have hle : b - ε < b * (1 + ε / (2 * b))⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ hmul_pos]
          by_cases hyε : b ≤ ε
          · nlinarith [show 0 < ε / (2 * b) by positivity]
          · push Not at hyε
            have hcalc : (b - ε) * (1 + ε / (2 * b)) =
                b - ε / 2 - ε ^ 2 / (2 * b) := by field_simp [hb_pos.ne']; ring
            nlinarith [show 0 < ε ^ 2 / (2 * b) by positivity]
        linarith
      exact ⟨by linarith, by linarith⟩
    have hcont1 : ContinuousOn (radialLaplaceExponent ρ) (Set.Ici 0) :=
      continuousOn_radialLaplaceExponent hρ
    have hcont2 : ContinuousOn (fun x : ℝ ↦ radialLaplaceExponent ρ 1 * x ^ α) (Set.Ici 0) :=
      continuousOn_const.mul (Continuous.continuousOn (Real.continuous_rpow_const hα_pos.le))
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hb_clos
    have hu_nn : ∀ k : ℕ, u k ∈ Set.Ici (0 : ℝ) := fun k ↦ by
      obtain ⟨⟨m, n⟩, hmn⟩ := hu_mem k
      rw [← hmn]; exact Set.mem_Ici.mpr (Real.exp_pos _).le
    have heq_u : ∀ k : ℕ,
        radialLaplaceExponent ρ (u k) = radialLaplaceExponent ρ 1 * (u k) ^ α := fun k ↦ by
      obtain ⟨⟨m, n⟩, hmn⟩ := hu_mem k
      rw [← hmn]; exact hpow_dense m n
    have hu_within : Tendsto u atTop (𝓝[Set.Ici (0 : ℝ)] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall hu_nn)
    have ht1 : Tendsto (fun k ↦ radialLaplaceExponent ρ (u k)) atTop
        (𝓝 (radialLaplaceExponent ρ b)) :=
      (hcont1 b hb).tendsto.comp hu_within
    have ht2 : Tendsto (fun k ↦ radialLaplaceExponent ρ 1 * (u k) ^ α) atTop
        (𝓝 (radialLaplaceExponent ρ 1 * b ^ α)) :=
      (hcont2 b hb).tendsto.comp hu_within
    exact tendsto_nhds_unique ht1 (ht2.congr fun k ↦ (heq_u k).symm)
  have hα_lt_two : α < 2 := by
    have hlim1 : Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ t / t ^ 2) atTop (𝓝 0) :=
      tendsto_radialLaplaceExponent_div_sq_atTop hρ
    have hlim2 : Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ 1 * t ^ (α - 2)) atTop (𝓝 0) := by
      refine hlim1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
      rw [hpow_all t ht.le, mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht]
      norm_num
    by_contra hge2
    push Not at hge2
    have hge_const : ∀ᶠ t : ℝ in atTop, radialLaplaceExponent ρ 1 ≤
        radialLaplaceExponent ρ 1 * t ^ (α - 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
      exact le_mul_of_one_le_right hJ1_pos.le (Real.one_le_rpow ht (by linarith))
    have hle0 := ge_of_tendsto hlim2 hge_const
    linarith
  have hone_lt_α : 1 < α := by
    have hlim1 : Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ t / t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_radialLaplaceExponent_div_id_nhdsWithin_zero hρ
    have hlim2 : Tendsto (fun t : ℝ ↦ radialLaplaceExponent ρ 1 * t ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
      refine hlim1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      calc radialLaplaceExponent ρ t / t
          = radialLaplaceExponent ρ 1 * (t ^ α / t ^ (1 : ℝ)) := by
            rw [hpow_all t ht.le, Real.rpow_one]; ring
        _ = radialLaplaceExponent ρ 1 * t ^ (α - 1) := by rw [← Real.rpow_sub ht]
    by_contra hle1
    push Not at hle1
    have hge_const : ∀ᶠ t : ℝ in 𝓝[>] 0, radialLaplaceExponent ρ 1 ≤
        radialLaplaceExponent ρ 1 * t ^ (α - 1) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t
        (ht1 : t < 1) (ht0 : 0 < t)
      have hinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1.le
      have hpow1 : 1 ≤ (t⁻¹) ^ (1 - α) := Real.one_le_rpow hinv1 (by linarith)
      have hpow2 : (t⁻¹) ^ (1 - α) = t ^ (α - 1) := by
        rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; congr 1; ring
      exact le_mul_of_one_le_right hJ1_pos.le (by linarith)
    have hle0 := ge_of_tendsto hlim2 hge_const
    linarith
  exact ⟨radialLaplaceExponent ρ 1, hJ1_pos, α, ⟨hone_lt_α, hα_lt_two⟩, hpow_all⟩

end PowerLawCharacterization

/-! ### Uniqueness of radial Lévy measures and identification of `α`-stable measures -/

section LaplaceUniquenessAndStable

private lemma integrableOn_mul_one_sub_exp_neg_Ioi {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun v : ℝ ↦ v * (1 - Real.exp (-(b * v)))) (Set.Ioi 0) ρ := by
  refine (hρ.2.const_mul (max 1 b)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  have h1 : 0 ≤ 1 - Real.exp (-(b * v)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(b * v) ≤ 0)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.le h1)]
  have hle1 : v * (1 - Real.exp (-(b * v))) ≤ v * (b * v) := by
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    linarith [Real.add_one_le_exp (-(b * v))]
  have hle2 : v * (1 - Real.exp (-(b * v))) ≤ v :=
    mul_le_of_le_one_right hv.le (by linarith [Real.exp_pos (-(b * v))])
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 b)]
  refine le_min ?_ ?_
  · calc v * (1 - Real.exp (-(b * v))) ≤ b * v ^ 2 := by
          linarith [show v * (b * v) = b * v ^ 2 by ring]
      _ ≤ max 1 b * v ^ 2 := mul_le_mul_of_nonneg_right (le_max_right 1 b) (sq_nonneg v)
  · exact hle2.trans (le_mul_of_one_le_left hv.le (le_max_left 1 b))

private lemma integrableOn_sq_mul_exp_neg_Ioi {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v : ℝ ↦ v ^ 2 * Real.exp (-(b * v))) (Set.Ioi 0) ρ := by
  refine (hρ.2.const_mul (max 1 b⁻¹)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_pos _).le),
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 b⁻¹)]
  refine le_min ?_ ?_
  · calc v ^ 2 * Real.exp (-(b * v)) ≤ v ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (sq_nonneg v)
      _ = v ^ 2 := mul_one _
      _ ≤ max 1 b⁻¹ * v ^ 2 := le_mul_of_one_le_left (sq_nonneg v) (le_max_left 1 b⁻¹)
  · have hexp : b * v ≤ Real.exp (b * v) := by linarith [Real.add_one_le_exp (b * v)]
    have hmul : v ^ 2 * Real.exp (-(b * v)) ≤ b⁻¹ * v := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      calc v ^ 2 = (b⁻¹ * v) * (b * v) := by field_simp [hb.ne']
        _ ≤ (b⁻¹ * v) * Real.exp (b * v) := mul_le_mul_of_nonneg_left hexp (by positivity)
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right 1 b⁻¹) hv.le)

private lemma hasDerivAt_radialLaplaceExponent {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b₀ : ℝ} (hb₀ : 0 < b₀) :
    HasDerivAt (radialLaplaceExponent ρ)
      (∫ v in Set.Ioi (0 : ℝ), v * (1 - Real.exp (-(b₀ * v))) ∂ρ) b₀ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ.restrict (Set.Ioi 0))
    (F := fun b v ↦ laplaceJumpKernel (b * v))
    (F' := fun b v ↦ v * (1 - Real.exp (-(b * v))))
    (x₀ := b₀) (s := Set.Ioo (b₀ / 2) (b₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (bound := fun v ↦ max 1 (b₀ + 1) * min (v ^ 2) v)
    (Eventually.of_forall fun b ↦ by fun_prop)
    (integrableOn_laplaceJumpKernel_Ioi hρ hb₀.le)
    (by fun_prop) ?_ (hρ.2.const_mul _) ?_
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    intro b hb
    have hb_nn : 0 ≤ b := by linarith [hb.1]
    have h1 : 0 ≤ 1 - Real.exp (-(b * v)) := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(b * v) ≤ 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.le h1),
      mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 (b₀ + 1))]
    refine le_min ?_ ?_
    · have hexp := Real.add_one_le_exp (-(b * v))
      have hmul : v * (1 - Real.exp (-(b * v))) ≤ v * (b * v) :=
        mul_le_mul_of_nonneg_left (by linarith) hv.le
      have hsq : v * (b * v) = b * v ^ 2 := by ring
      have hle1 : v * (1 - Real.exp (-(b * v))) ≤ b * v ^ 2 := by linarith
      exact hle1.trans (mul_le_mul_of_nonneg_right (le_trans hb.2.le (le_max_right 1 (b₀ + 1)))
        (sq_nonneg v))
    · exact (mul_le_of_le_one_right hv.le (by linarith [Real.exp_pos (-(b * v))])).trans
        (le_mul_of_one_le_left hv.le (le_max_left 1 (b₀ + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    intro b _
    have hd : HasDerivAt (fun x : ℝ ↦ laplaceJumpKernel (x * v))
        ((1 - Real.exp (-(b * v))) * v) b := by
      simpa [Function.comp_def] using
        (hasDerivAt_laplaceJumpKernel (b * v)).comp b ((hasDerivAt_id b).mul_const v)
    convert hd using 1; ring

private lemma hasDerivAt_deriv_radialLaplaceExponent {ρ : Measure ℝ} (hρ : IsRadialLevyMeasure ρ)
    {b₀ : ℝ} (hb₀ : 0 < b₀) :
    HasDerivAt (fun b : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ), v * (1 - Real.exp (-(b * v))) ∂ρ)
      (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Real.exp (-(b₀ * v)) ∂ρ) b₀ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ.restrict (Set.Ioi 0))
    (F := fun b v ↦ v * (1 - Real.exp (-(b * v))))
    (F' := fun b v ↦ v ^ 2 * Real.exp (-(b * v)))
    (x₀ := b₀) (s := Set.Ioo (b₀ / 2) (b₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (bound := fun v ↦ max 1 (b₀ / 2)⁻¹ * min (v ^ 2) v)
    (Eventually.of_forall fun b ↦ by fun_prop)
    (integrableOn_mul_one_sub_exp_neg_Ioi hρ hb₀.le)
    (by fun_prop) ?_ (hρ.2.const_mul _) ?_
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    intro b hb
    have hb_pos : 0 < b := lt_trans (half_pos hb₀) hb.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_pos _).le),
      mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 (b₀ / 2)⁻¹)]
    refine le_min ?_ ?_
    · calc v ^ 2 * Real.exp (-(b * v)) ≤ v ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (sq_nonneg v)
        _ = v ^ 2 := mul_one _
        _ ≤ max 1 (b₀ / 2)⁻¹ * v ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg v) (le_max_left 1 (b₀ / 2)⁻¹)
    · have hexp : (b₀ / 2) * v ≤ Real.exp ((b₀ / 2) * v) := by
        linarith [Real.add_one_le_exp ((b₀ / 2) * v)]
      have hexp2 : Real.exp (-(b * v)) ≤ Real.exp (-((b₀ / 2) * v)) :=
        Real.exp_le_exp.mpr (by nlinarith [hb.1])
      have hmul : v ^ 2 * Real.exp (-(b * v)) ≤ (b₀ / 2)⁻¹ * v := by
        refine (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg v)).trans ?_
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hb02 : b₀ / 2 ≠ 0 := (half_pos hb₀).ne'
        calc v ^ 2 = ((b₀ / 2)⁻¹ * v) * ((b₀ / 2) * v) := by field_simp [hb02]
          _ ≤ ((b₀ / 2)⁻¹ * v) * Real.exp ((b₀ / 2) * v) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (b₀ / 2)⁻¹) hv.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    intro b _
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * v)))
        (-Real.exp (-(b * v)) * v) b := by
      simpa using (((hasDerivAt_id b).mul_const v).neg.exp)
    have hd2 := (hd1.const_sub 1).const_mul v
    convert hd2 using 1; ring

/-- **Feller's uniqueness theorem for compensated jump Laplace exponents on `(0, ∞)`**:
two radial Lévy measures `ρ₁, ρ₂` with equal `radialLaplaceExponent` on `[0, ∞)` are equal. -/
theorem eq_of_radialLaplaceExponent_eq {ρ₁ ρ₂ : Measure ℝ}
    (hρ₁ : IsRadialLevyMeasure ρ₁) (hρ₂ : IsRadialLevyMeasure ρ₂)
    (heq : ∀ b ≥ 0, radialLaplaceExponent ρ₁ b = radialLaplaceExponent ρ₂ b) :
    ρ₁ = ρ₂ := by
  have hd1 : ∀ b > 0, (∫ v in Set.Ioi (0 : ℝ), v * (1 - Real.exp (-(b * v))) ∂ρ₁) =
      ∫ v in Set.Ioi (0 : ℝ), v * (1 - Real.exp (-(b * v))) ∂ρ₂ := by
    intro b hb
    have h1 := (hasDerivAt_radialLaplaceExponent hρ₁ hb).deriv
    have h2 := (hasDerivAt_radialLaplaceExponent hρ₂ hb).deriv
    have hcongr : Set.EqOn (radialLaplaceExponent ρ₁) (radialLaplaceExponent ρ₂) (Set.Ioi 0) :=
      fun x hx ↦ heq x (le_of_lt hx)
    have hderiv_eq : deriv (radialLaplaceExponent ρ₁) b = deriv (radialLaplaceExponent ρ₂) b :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hb) hcongr)
    linarith
  have hd2 : ∀ b > 0, (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Real.exp (-(b * v)) ∂ρ₁) =
      ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Real.exp (-(b * v)) ∂ρ₂ := by
    intro b hb
    have h1 := (hasDerivAt_deriv_radialLaplaceExponent hρ₁ hb).deriv
    have h2 := (hasDerivAt_deriv_radialLaplaceExponent hρ₂ hb).deriv
    have hderiv_eq : deriv (fun x : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
        v * (1 - Real.exp (-(x * v))) ∂ρ₁) b =
        deriv (fun x : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
          v * (1 - Real.exp (-(x * v))) ∂ρ₂) b :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hb)
        fun x hx ↦ hd1 x hx)
    linarith
  let w : ℝ → ℝ := fun v ↦ v ^ 2 * Real.exp (-v)
  let w_nn : ℝ → ℝ≥0 := fun v ↦ ⟨w v, mul_nonneg (sq_nonneg v) (Real.exp_pos _).le⟩
  have hw_meas : Measurable w := by fun_prop
  have hw_nn_meas : Measurable w_nn := hw_meas.subtype_mk
  have hw_ofReal : (fun v ↦ ENNReal.ofReal (w v)) = fun v ↦ (w_nn v : ℝ≥0∞) := by
    ext v; change ENNReal.ofReal (w_nn v : ℝ) = (w_nn v : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal
  have hw_pos : ∀ v ∈ Set.Ioi (0 : ℝ), 0 < w v := fun v (hv : 0 < v) ↦ by
    dsimp [w]; positivity
  let emb : ℝ → (Fin 1 → ℝ) := fun v _ ↦ v
  have hemb_meas : Measurable emb := measurable_pi_iff.mpr fun _ ↦ measurable_id
  let ν₁ : Measure (Fin 1 → ℝ) :=
    ((ρ₁.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)).map emb
  let ν₂ : Measure (Fin 1 → ℝ) :=
    ((ρ₂.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)).map emb
  have hfin (ρ : Measure ℝ) (hρ : IsRadialLevyMeasure ρ) :
      IsFiniteMeasure ((ρ.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := integrableOn_sq_mul_exp_neg_Ioi hρ zero_lt_one
    simpa [w, HasFiniteIntegral, Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _)
      (Real.exp_pos _).le)] using hint.hasFiniteIntegral
  have : IsFiniteMeasure ((ρ₁.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)) :=
    hfin ρ₁ hρ₁
  have : IsFiniteMeasure ((ρ₂.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)) :=
    hfin ρ₂ hρ₂
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ emb
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ emb
  have hsupp (ρ : Measure ℝ) :
      ∀ᵐ u ∂(((ρ.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)).map emb),
        ∀ i : Fin 1, 0 ≤ u i := by
    have hmset : MeasurableSet (Set.univ.pi fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
    have hae_set :
        ∀ᵐ u ∂(((ρ.restrict (Set.Ioi 0)).withDensity fun v ↦ ENNReal.ofReal (w v)).map emb),
          u ∈ Set.univ.pi fun _ : Fin 1 ↦ Set.Ici (0 : ℝ) := by
      have hmset' : MeasurableSet
          {u : Fin 1 → ℝ | u ∈ Set.univ.pi fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)} := hmset
      have hmeas_c : MeasurableSet
          {v : ℝ | emb v ∉ Set.univ.pi fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)} :=
        (hmset.preimage hemb_meas).compl
      rw [ae_map_iff hemb_meas.aemeasurable hmset', ae_iff, withDensity_apply _ hmeas_c]
      refine setLIntegral_measure_zero _ _ ?_
      rw [Measure.restrict_apply hmeas_c]
      have hdisj : Disjoint {v : ℝ | emb v ∉ Set.univ.pi fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)}
          (Set.Ioi (0 : ℝ)) := by
        rw [Set.disjoint_right]
        intro v (hv : 0 < v) hnot
        apply hnot
        simp only [emb, Set.mem_univ_pi, Set.mem_Ici]
        intro _; exact hv.le
      rw [hdisj.inter_eq, measure_empty]
    filter_upwards [hae_set] with u hu i
    exact hu i (Set.mem_univ i)
  have hν_eq : ν₁ = ν₂ := by
    refine ProbabilityTheory.eq_of_laplace_nonneg_orthant (hsupp ρ₁) (hsupp ρ₂) fun lam hlam ↦ ?_
    have hl0 : 0 ≤ lam 0 := hlam 0
    have hint_f (ρ : Measure ℝ) :
        ∫ u, Real.exp (- ∑ i : Fin 1, lam i * u i) ∂(((ρ.restrict (Set.Ioi 0)).withDensity
          fun v ↦ ENNReal.ofReal (w v)).map emb) =
        ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Real.exp (-((1 + lam 0) * v)) ∂ρ := by
      have hm_exp : Measurable fun u : Fin 1 → ℝ ↦ Real.exp (-∑ i : Fin 1, lam i * u i) :=
        Real.measurable_exp.comp
          (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (measurable_pi_apply i)).neg
      rw [integral_map hemb_meas.aemeasurable hm_exp.aestronglyMeasurable, hw_ofReal,
        integral_withDensity_eq_integral_smul hw_nn_meas]
      change (∫ v in Set.Ioi (0 : ℝ), w v * Real.exp (-∑ i : Fin 1, lam i * emb v i) ∂ρ) = _
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      simp only [emb, Fin.sum_univ_one, w]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hint_f ρ₁, hint_f ρ₂]
    exact hd2 (1 + lam 0) (by linarith)
  have hwd_eq : (ρ₁.restrict (Set.Ioi 0)).withDensity (fun v ↦ ENNReal.ofReal (w v)) =
      (ρ₂.restrict (Set.Ioi 0)).withDensity (fun v ↦ ENNReal.ofReal (w v)) := by
    ext A hA
    have hpre : emb ⁻¹' (emb '' A) = A := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image, emb]
      exact ⟨fun ⟨x, hx, hxe⟩ ↦ by have := congr_fun hxe 0; simpa [← this] using hx,
        fun hv ↦ ⟨v, hv, rfl⟩⟩
    have himg : MeasurableSet (emb '' A) := by
      have heq : emb '' A = {u : Fin 1 → ℝ | u 0 ∈ A} := by
        ext u; simp only [Set.mem_image, emb, Set.mem_ofPred_eq]
        exact ⟨fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu] using hv,
          fun hu ↦ ⟨u 0, hu, funext fun i ↦ by fin_cases i; rfl⟩⟩
      rw [heq]; exact hA.preimage (measurable_pi_apply 0)
    have h1 := congrArg (fun m : Measure (Fin 1 → ℝ) ↦ m (emb '' A)) hν_eq
    rwa [Measure.map_apply hemb_meas himg, Measure.map_apply hemb_meas himg, hpre] at h1
  have hcancel : ∀ (ρ : Measure ℝ),
      ((ρ.restrict (Set.Ioi 0)).withDensity (fun v ↦ ENNReal.ofReal (w v))).withDensity
        (fun v ↦ ENNReal.ofReal (w v)⁻¹) = ρ.restrict (Set.Ioi 0) := fun ρ ↦ by
    have hinv_meas : Measurable (fun v : ℝ ↦ (w v)⁻¹) := hw_meas.inv
    have hae : ((fun v ↦ ENNReal.ofReal (w v)) * (fun v ↦ ENNReal.ofReal (w v)⁻¹))
        =ᵐ[ρ.restrict (Set.Ioi 0)] 1 :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ by
        dsimp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (hw_pos v hv).le, mul_inv_cancel₀ (hw_pos v hv).ne',
          ENNReal.ofReal_one]
    rw [← withDensity_mul _ hw_meas.ennreal_ofReal hinv_meas.ennreal_ofReal,
      withDensity_congr_ae hae, withDensity_one]
  have hres_eq : ρ₁.restrict (Set.Ioi 0) = ρ₂.restrict (Set.Ioi 0) := by
    rw [← hcancel ρ₁, ← hcancel ρ₂, hwd_eq]
  have huniv_decomp (ρ : Measure ℝ) (hρ : IsRadialLevyMeasure ρ) :
      ρ = ρ.restrict (Set.Ioi 0) := by
    ext A hA
    rw [Measure.restrict_apply hA]
    have hunion : A = (A ∩ Set.Ioi 0) ∪ (A ∩ Set.Iic 0) := by
      ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
      rcases le_or_gt v 0 with hv | hv <;> simp [hv]
    conv_lhs => rw [hunion]
    refine le_antisymm ?_ (measure_mono Set.subset_union_left)
    calc ρ ((A ∩ Set.Ioi 0) ∪ (A ∩ Set.Iic 0))
        ≤ ρ (A ∩ Set.Ioi 0) + ρ (A ∩ Set.Iic 0) := measure_union_le _ _
      _ ≤ ρ (A ∩ Set.Ioi 0) + ρ (Set.Iic 0) :=
          add_le_add_right (measure_mono Set.inter_subset_right) _
      _ = ρ (A ∩ Set.Ioi 0) := by rw [hρ.1, add_zero]
  rw [huniv_decomp ρ₁ hρ₁, huniv_decomp ρ₂ hρ₂, hres_eq]

/-- `TauCeti.Probability.stableLevyMeasure α 1` for `α ∈ (1, 2)` is a radial Lévy martingale
measure on `(0, ∞)`. -/
theorem isRadialLevyMeasure_stableLevyMeasure_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsRadialLevyMeasure (TauCeti.Probability.stableLevyMeasure α 1) := by
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨zero_lt_one.trans hα1, hα2⟩
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.stableLevyMeasure_def, withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
    by_cases h0 : x = 0; · simp [h0]
    rw [TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) h0,
      ite_eq_right (not_lt.mpr hx)]; simp
  · let d_nn : ℝ → ℝ≥0 := fun v ↦
      ⟨TauCeti.Probability.stableLevyDensity α 1 v,
        TauCeti.Probability.stableLevyDensity_nonneg α 1 v⟩
    have hd_nn_meas : Measurable d_nn :=
      (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).subtype_mk
    have hd_ofReal : (fun v ↦ ENNReal.ofReal (TauCeti.Probability.stableLevyDensity α 1 v)) =
        fun v ↦ (d_nn v : ℝ≥0∞) := by
      ext v; change ENNReal.ofReal (d_nn v : ℝ) = (d_nn v : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal
    rw [TauCeti.Probability.stableLevyMeasure_def, IntegrableOn,
      restrict_withDensity measurableSet_Ioi, hd_ofReal,
      integrable_withDensity_iff_integrable_smul hd_nn_meas]
    let Cα := Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi * (1 + 1)
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
      ext v; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hv ↦ (lt_or_ge v 1).imp (fun h ↦ ⟨hv, h⟩) id,
        fun h ↦ h.elim And.left (fun hv1 ↦ zero_lt_one.trans_le hv1)⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hpow : IntegrableOn (fun v : ℝ ↦ Cα * v ^ (1 - α)) (Set.Ioo 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul Cα
      refine hpow.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
      change Cα * v ^ (1 - α) = TauCeti.Probability.stableLevyDensity α 1 v * min (v ^ 2) v
      have hmin : min (v ^ 2) v = v ^ 2 := min_eq_left (by nlinarith [hv.1, hv.2])
      rw [hmin, TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hv.1.ne',
        ite_eq_left hv.1, abs_of_pos hv.1, div_eq_mul_inv,
        ← Real.rpow_natCast v 2, mul_assoc _ (v ^ (-(α + 1))), ← Real.rpow_add hv.1]
      dsimp [Cα]; congr 2; ring
    · have hpow : IntegrableOn (fun v : ℝ ↦ Cα * v ^ (-α)) (Set.Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith))).const_mul Cα
      refine hpow.congr_fun (fun v (hv : 1 ≤ v) ↦ ?_) measurableSet_Ici
      have hv_pos : 0 < v := zero_lt_one.trans_le hv
      change Cα * v ^ (-α) = TauCeti.Probability.stableLevyDensity α 1 v * min (v ^ 2) v
      have hmin : min (v ^ 2) v = v := min_eq_right (by nlinarith)
      rw [hmin, TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hv_pos.ne',
        ite_eq_left hv_pos, abs_of_pos hv_pos, div_eq_mul_inv, mul_assoc _ (v ^ (-(α + 1)))]
      have hv_pow : v ^ (-(α + 1)) * v = v ^ (-α) := by
        calc v ^ (-(α + 1)) * v = v ^ (-(α + 1)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = v ^ (-(α + 1) + 1) := (Real.rpow_add hv_pos _ _).symm
          _ = v ^ (-α) := by congr 1; ring
      rw [hv_pow]
      dsimp [Cα]; ring

private lemma radialLaplaceExponent_stableLevyMeasure_one_scaling {α b : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hb : 0 < b) :
    radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) b =
      b ^ α * radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) 1 := by
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨zero_lt_one.trans hα1, hα2⟩
  have hα0 : 0 < α := zero_lt_one.trans hα1
  let d_nn : ℝ → ℝ≥0 := fun v ↦
    ⟨TauCeti.Probability.stableLevyDensity α 1 v,
      TauCeti.Probability.stableLevyDensity_nonneg α 1 v⟩
  have hd_nn_meas : Measurable d_nn :=
    (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).subtype_mk
  have hd_ofReal : (fun v ↦ ENNReal.ofReal (TauCeti.Probability.stableLevyDensity α 1 v)) =
      fun v ↦ (d_nn v : ℝ≥0∞) := by
    ext v; change ENNReal.ofReal (d_nn v : ℝ) = (d_nn v : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal
  rw [radialLaplaceExponent_def, radialLaplaceExponent_def,
    TauCeti.Probability.stableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    hd_ofReal,
    integral_withDensity_eq_integral_smul hd_nn_meas,
    integral_withDensity_eq_integral_smul hd_nn_meas]
  change (∫ v in Set.Ioi (0 : ℝ),
      TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v)) =
    b ^ α * ∫ v in Set.Ioi (0 : ℝ),
      TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (1 * v)
  simp_rw [← integral_indicator measurableSet_Ioi]
  have hsub := Measure.integral_comp_mul_left
    ((Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v))) b⁻¹
  have hsub' : ∫ x, (Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v)) x =
      b⁻¹ * ∫ x, (Set.Ioi (0 : ℝ)).indicator
        (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v))
        (b⁻¹ * x) := by
    rw [hsub, smul_eq_mul]
    simp only [abs_of_pos hb, inv_inv, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have hlhs : b⁻¹ * ∫ x, (Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v))
      (b⁻¹ * x) =
      ∫ x, b⁻¹ * (Set.Ioi (0 : ℝ)).indicator
        (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (b * v))
        (b⁻¹ * x) := by
    simp only [← smul_eq_mul]
    exact (integral_const_mul (b⁻¹) _).symm
  have hrhs : b ^ α * ∫ x, (Set.Ioi (0 : ℝ)).indicator
      (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (1 * v)) x =
      ∫ x, b ^ α * (Set.Ioi (0 : ℝ)).indicator
        (fun v : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 v * laplaceJumpKernel (1 * v))
        x := by
    simp only [← smul_eq_mul]
    exact (integral_const_mul (b ^ α) _).symm
  rw [hsub', hlhs, hrhs]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : 0 < u
  · have hbu : 0 < b⁻¹ * u := mul_pos (inv_pos.mpr hb) hu
    rw [Set.indicator_of_mem hbu, Set.indicator_of_mem hu,
      TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hbu.ne',
      TauCeti.Probability.stableLevyDensity_of_ne_zero hα02 (by norm_num) hu.ne',
      ite_eq_left hbu, ite_eq_left hu, abs_of_pos hbu, abs_of_pos hu,
      ← mul_assoc b b⁻¹ u, mul_inv_cancel₀ hb.ne', one_mul,
      Real.mul_rpow (inv_nonneg.mpr hb.le) hu.le, Real.inv_rpow hb.le,
      ← Real.rpow_neg hb.le, neg_neg]
    have hpow : b⁻¹ * b ^ (α + 1) = b ^ α := by
      rw [Real.rpow_add hb, Real.rpow_one]
      field_simp [hb.ne']
    calc b⁻¹ * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi * (1 + 1) *
          (b ^ (α + 1) * u ^ (-(α + 1))) * laplaceJumpKernel u)
        = (b⁻¹ * b ^ (α + 1)) * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi *
            (1 + 1) * u ^ (-(α + 1)) * laplaceJumpKernel u) := by ring
      _ = b ^ α * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi *
            (1 + 1) * u ^ (-(α + 1)) * laplaceJumpKernel u) := by rw [hpow]
  · have hbu : ¬ (0 < b⁻¹ * u) := fun h ↦ hu (pos_of_mul_pos_right h (inv_nonneg.mpr hb.le))
    rw [Set.indicator_of_notMem hbu, Set.indicator_of_notMem hu, mul_zero, mul_zero]

/-- Exact compensated Laplace exponent of `TauCeti.Probability.stableLevyMeasure α 1` for
`α ∈ (1, 2)` and `b ≥ 0`. -/
theorem radialLaplaceExponent_stableLevyMeasure_one {α b : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hb : 0 ≤ b) :
    radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) b =
      -(Real.cos (Real.pi * α / 2))⁻¹ * b ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨hα0, hα2⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [Real.zero_rpow hα0.ne']
  have hrad := isRadialLevyMeasure_stableLevyMeasure_one hα1 hα2
  have hsub_sin_int : IntegrableOn (fun v : ℝ ↦ v - Real.sin v) (Set.Ioi 0)
      (TauCeti.Probability.stableLevyMeasure α 1) := by
    refine (hrad.2.const_mul 2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hnn : 0 ≤ v - Real.sin v := sub_nonneg.mpr (Real.sin_le hv.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_min_of_nonneg _ _ zero_le_two]
    refine le_min ?_ ?_
    · by_cases hv2 : v ≤ 2
      · have hcube : v - Real.sin v ≤ v ^ 3 / 4 := by
          linarith [Real.sin_gt_sub_cube hv]
        nlinarith [sq_nonneg v]
      · push Not at hv2
        have hsin_ge : -1 ≤ Real.sin v := Real.neg_one_le_sin v
        nlinarith
    · have hsin_ge : -1 ≤ Real.sin v := Real.neg_one_le_sin v
      by_cases hv1 : v ≤ 1
      · have hcube : v - Real.sin v ≤ v ^ 3 / 4 := by
          linarith [Real.sin_gt_sub_cube hv]
        nlinarith [sq_nonneg v]
      · push Not at hv1; linarith
  have htau (c : ℝ) (hc : 0 < c) :
      ∫ v in Set.Ioi (0 : ℝ), (Real.exp (-(c * v)) - 1 + c * Real.sin v)
        ∂TauCeti.Probability.stableLevyMeasure α 1 =
      c * Real.tan (Real.pi * α / 2) - c ^ α / Real.cos (Real.pi * α / 2) := by
    have h1 := TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
      hα02 hα1.ne' (by norm_num : |(1 : ℝ)| = 1) (by linarith : 1 * (-c) ≤ 0)
    have hnull : (TauCeti.Probability.stableLevyMeasure α 1) (Set.Iic 0) = 0 := hrad.1
    have hint_all : Integrable (fun x : ℝ ↦ Real.exp (-c * x) - 1 + c * Real.sin x)
        (TauCeti.Probability.stableLevyMeasure α 1) := by
      simpa [neg_mul] using
        TauCeti.Probability.integrable_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure
          (α := α) (β := 1) (t := -c)
          (TauCeti.Probability.ae_mul_nonpos_stableLevyMeasure (α := α) (β := 1)
            (t := -c) (by norm_num) (by linarith))
    have hsplit : ∫ x, (Real.exp (-c * x) - 1 + c * Real.sin x)
        ∂TauCeti.Probability.stableLevyMeasure α 1 =
        ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-c * x) - 1 + c * Real.sin x)
          ∂TauCeti.Probability.stableLevyMeasure α 1 := by
      rw [← integral_add_compl measurableSet_Ioi hint_all, Set.compl_Ioi,
        Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, add_zero]
    simp_rw [← neg_mul]
    rw [← hsplit]
    have h1' : ∫ x, (Real.exp (-c * x) - 1 + c * Real.sin x)
        ∂TauCeti.Probability.stableLevyMeasure α 1 =
        -(1 * -c) * Real.tan (Real.pi * α / 2) - |(-c)| ^ α / Real.cos (Real.pi * α / 2) := by
      convert h1 using 2; ext x; ring
    rw [h1', abs_neg, abs_of_pos hc]
    ring
  let A := radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) 1 +
    (Real.cos (Real.pi * α / 2))⁻¹
  let B := Real.tan (Real.pi * α / 2) +
    ∫ v in Set.Ioi (0 : ℝ), (v - Real.sin v) ∂TauCeti.Probability.stableLevyMeasure α 1
  have hAB : ∀ c > 0, c ^ (α - 1) * A = B := by
    intro c hc
    have hdiff : radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) c -
        ∫ v in Set.Ioi (0 : ℝ), (Real.exp (-(c * v)) - 1 + c * Real.sin v)
          ∂TauCeti.Probability.stableLevyMeasure α 1 =
        c * ∫ v in Set.Ioi (0 : ℝ), (v - Real.sin v)
          ∂TauCeti.Probability.stableLevyMeasure α 1 := by
      have hint_sin : IntegrableOn (fun v : ℝ ↦ Real.exp (-(c * v)) - 1 + c * Real.sin v)
          (Set.Ioi 0) (TauCeti.Probability.stableLevyMeasure α 1) := by
        have h1 := (integrableOn_laplaceJumpKernel_Ioi hrad hc.le).sub (hsub_sin_int.const_mul c)
        refine h1.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
        dsimp only [Pi.sub_apply]; unfold laplaceJumpKernel; ring
      rw [radialLaplaceExponent_def, ← integral_sub (integrableOn_laplaceJumpKernel_Ioi hrad hc.le)
        hint_sin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      unfold laplaceJumpKernel; ring
    rw [radialLaplaceExponent_stableLevyMeasure_one_scaling hα1 hα2 hc, htau c hc] at hdiff
    have hmul : c * (c ^ (α - 1) * A) = c * B := by
      have hcpow : c * c ^ (α - 1) = c ^ α := by
        calc c * c ^ (α - 1) = c ^ (1 : ℝ) * c ^ (α - 1) := by rw [Real.rpow_one]
          _ = c ^ (1 + (α - 1)) := (Real.rpow_add hc _ _).symm
          _ = c ^ α := by congr 1; ring
      dsimp [A, B]
      calc c * (c ^ (α - 1) * (radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) 1 +
            (Real.cos (Real.pi * α / 2))⁻¹))
          = c ^ α * radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) 1 +
              c ^ α * (Real.cos (Real.pi * α / 2))⁻¹ := by
            rw [← mul_assoc, hcpow]; ring
        _ = c * (Real.tan (Real.pi * α / 2) +
              ∫ v in Set.Ioi (0 : ℝ), (v - Real.sin v)
                ∂TauCeti.Probability.stableLevyMeasure α 1) := by
            linarith [show c ^ α / Real.cos (Real.pi * α / 2) =
              c ^ α * (Real.cos (Real.pi * α / 2))⁻¹ from div_eq_mul_inv _ _]
    exact mul_left_cancel₀ hc.ne' hmul
  have hB0 : B = 0 := by
    have hlim : Tendsto (fun c : ℝ ↦ c ^ (α - 1) * A) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun c : ℝ ↦ c ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun c : ℝ ↦ c ^ (α - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
          (Real.continuous_rpow_const (by linarith : 0 ≤ α - 1)).continuousWithinAt.tendsto
        rwa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h0
      simpa using h1.mul_const A
    have hlim' : Tendsto (fun _ : ℝ ↦ B) (𝓝[>] 0) (𝓝 0) :=
      hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun c hc ↦ hAB c hc)
    have hconst : Tendsto (fun _ : ℝ ↦ B) (𝓝[>] 0) (𝓝 B) := tendsto_const_nhds
    exact tendsto_nhds_unique hconst hlim'
  have hA0 : A = 0 := by
    have h1 := hAB 1 zero_lt_one
    rw [Real.one_rpow, one_mul, hB0] at h1
    exact h1
  have hJ1 : radialLaplaceExponent (TauCeti.Probability.stableLevyMeasure α 1) 1 =
      -(Real.cos (Real.pi * α / 2))⁻¹ := by
    dsimp [A] at hA0; linarith
  rw [radialLaplaceExponent_stableLevyMeasure_one_scaling hα1 hα2 hb_pos, hJ1, mul_comm]

/-- **Identification of `α`-stable radial Lévy measures (`α ∈ (1, 2)`)**: if `μ` is a radial
Lévy measure whose `radialLaplaceExponent` satisfies `J_μ(b) = C * b ^ α` for all `b ≥ 0` with
`1 < α < 2` and `C > 0`, then `μ` equals `ProbabilityTheory.alphaStableLevyMeasure α σ` for a
unique `σ > 0`. -/
theorem eq_alphaStableLevyMeasure_of_radialLaplaceExponent_eq {μ : Measure ℝ}
    (hμ : IsRadialLevyMeasure μ) {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (hJ : ∀ b ≥ 0, radialLaplaceExponent μ b = C * b ^ α) :
    ∃ σ > 0, μ = ProbabilityTheory.alphaStableLevyMeasure α σ := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hcos_neg : Real.cos (Real.pi * α / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hα1])
      (by nlinarith [Real.pi_pos, hα2])
  have hkappa_pos : 0 < -(Real.cos (Real.pi * α / 2))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hcos_neg)
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [mul_lt_mul_of_pos_left hα2 Real.pi_pos])
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  let c₀ := Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let σ := C / (c₀ * (-(Real.cos (Real.pi * α / 2))⁻¹))
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, ?_⟩
  have hsmul : ProbabilityTheory.alphaStableLevyMeasure α σ =
      ENNReal.ofReal (σ * c₀) • TauCeti.Probability.stableLevyMeasure α 1 := by
    have h1 := ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 hσ_pos
    convert h1 using 3; dsimp [c₀]; ring
  have hrad_stab : IsRadialLevyMeasure (ProbabilityTheory.alphaStableLevyMeasure α σ) := by
    have h1 := isRadialLevyMeasure_stableLevyMeasure_one hα1 hα2
    rw [hsmul]
    refine ⟨?_, ?_⟩
    · simp [h1.1]
    · rw [IntegrableOn, Measure.restrict_smul]
      exact h1.2.smul_measure ENNReal.ofReal_ne_top
  refine eq_of_radialLaplaceExponent_eq hμ hrad_stab fun b hb ↦ ?_
  rw [hJ b hb, hsmul, radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg hσ_pos.le hc₀_pos.le), smul_eq_mul,
    ← radialLaplaceExponent_def, radialLaplaceExponent_stableLevyMeasure_one hα1 hα2 hb]
  dsimp [σ]
  have hne1 : c₀ * -(Real.cos (Real.pi * α / 2))⁻¹ ≠ 0 := by positivity
  have hne2 : Real.cos (Real.pi * α / 2) ≠ 0 := hcos_neg.ne
  calc C * b ^ α = (C / (c₀ * -(Real.cos (Real.pi * α / 2))⁻¹) * c₀) *
        (-(Real.cos (Real.pi * α / 2))⁻¹ * b ^ α) := by field_simp [hne1, hne2]

end LaplaceUniquenessAndStable

end Papers.arxiv_2407_21425
