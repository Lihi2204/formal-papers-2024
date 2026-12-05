module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Difference Stencil Consistency Counterexample and Taylor Bounds (`arXiv:2406.18793`)

Continuous finite-difference stencil functions (`fdCenterFun`, `fdSecondFun`, `fdThirdFun`),
explicit `C²` kink witness `c2KinkWitness` showing `C²` regularity is insufficient for
consistency of the five-point third-difference stencil (`c2_insufficient_for_fdThird_consistency`),
and sharp Taylor truncation error bounds of order `O(Δt)` in time and `O(Δx²)` in space for
forward, midpoint, centered first, second, and third differences, verified under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff Nat Pointwise

section ConsistencyDisproofAndTaylor

/-- Continuous centered first-difference stencil `(g(x + h) - g(x - h)) / (2 h)`. -/
noncomputable def fdCenterFun (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (g (x + h) - g (x - h)) / ((2 * h : ℝ) : ℂ)
theorem fdCenterFun_def (h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    fdCenterFun h g x = (g (x + h) - g (x - h)) / ((2 * h : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem fdCenterFun_apply (h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    fdCenterFun h g x = (g (x + h) - g (x - h)) / ((2 * h : ℝ) : ℂ) := by rfl

/-- Continuous centered second-difference stencil `(g(x + h) - 2 g(x) + g(x - h)) / h²`. -/
noncomputable def fdSecondFun (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (g (x + h) - 2 * g x + g (x - h)) / (h : ℂ) ^ 2
theorem fdSecondFun_def (h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    fdSecondFun h g x = (g (x + h) - 2 * g x + g (x - h)) / (h : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem fdSecondFun_apply (h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    fdSecondFun h g x = (g (x + h) - 2 * g x + g (x - h)) / (h : ℂ) ^ 2 := by rfl

/-- Continuous centered five-point third-difference stencil. -/
noncomputable def fdThirdFun (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 2 : ℂ) * g (x + 2 * h) - g (x + h) + g (x - h) - (1 / 2 : ℂ) * g (x - 2 * h)) / (h : ℂ) ^ 3
theorem fdThirdFun_def (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : fdThirdFun h g x =
    ((1 / 2 : ℂ) * g (x + 2 * h) - g (x + h) + g (x - h) - (1 / 2 : ℂ) * g (x - 2 * h)) /
      (h : ℂ) ^ 3 := by rfl
@[simp, grind =] theorem fdThirdFun_apply (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : fdThirdFun h g x =
    ((1 / 2 : ℂ) * g (x + 2 * h) - g (x + h) + g (x - h) - (1 / 2 : ℂ) * g (x - 2 * h)) /
      (h : ℂ) ^ 3 := by rfl

/-- Explicit `C²(ℝ)` function `x ↦ max(0, x - 1/2)³` whose third derivative jumps at `1 / 2`. -/
noncomputable def c2KinkWitness (x : ℝ) : ℂ :=
  if x ≤ (1 / 2 : ℝ) then 0 else (((x - 1 / 2) ^ 3 : ℝ) : ℂ)
theorem c2KinkWitness_def (x : ℝ) :
    c2KinkWitness x = if x ≤ (1 / 2 : ℝ) then 0 else (((x - 1 / 2) ^ 3 : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem c2KinkWitness_apply (x : ℝ) :
    c2KinkWitness x = if x ≤ (1 / 2 : ℝ) then 0 else (((x - 1 / 2) ^ 3 : ℝ) : ℂ) := by rfl

private lemma hasDerivAt_posPow_zero (c : ℝ) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ if y ≤ 0 then (0 : ℝ) else c * y ^ (k + 2)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (fun t ↦ ?_) (by simpa [zero_pow (Nat.succ_ne_zero k)] using
    ((continuous_const.mul (continuous_abs.pow (k + 1)) : Continuous fun t : ℝ ↦
      |c| * |t| ^ (k + 1)).tendsto 0).mono_left nhdsWithin_le_nhds)
  simp only [zero_add, le_refl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  split_ifs with ht
  · rw [mul_zero, abs_zero]
    exact mul_nonneg (abs_nonneg c) (pow_nonneg (abs_nonneg t) _)
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [show t⁻¹ * (c * t ^ (k + 2)) = c * t ^ (k + 1) by field_simp [ht0]; ring,
        abs_mul, abs_pow]; rfl

private lemma deriv_posPow_of_real (c : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fun z : ℝ ↦ if z ≤ (1 / 2 : ℝ) then (0 : ℂ)
      else ((c * (z - 1 / 2) ^ (n + 2) : ℝ) : ℂ)) x =
      if x ≤ (1 / 2 : ℝ) then 0 else (((c * (n + 2 : ℕ) * (x - 1 / 2) ^ (n + 1)) : ℝ) : ℂ) := by
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hx.le h]
    refine ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hx] with z hz
    rw [ite_eq_left_iff.2 fun h ↦ absurd (mem_Iio.1 hz).le h]
  · simp only [le_refl, ↓reduceIte]
    have hs : HasDerivAt (fun z : ℝ ↦ z - 1 / 2) 1 (1 / 2) :=
      ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).congr_deriv (by ring)
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      ((hasDerivAt_posPow_zero c n).comp_of_eq (1 / 2 : ℝ) hs (by norm_num))).congr_of_eventuallyEq
      ?_).deriv.trans (by simp)
    filter_upwards with z; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    split_ifs with h1 h2 <;> first | rfl | linarith
  · rw [ite_eq_right_iff.2 fun h ↦ absurd hx (not_lt.2 h)]
    have hs : HasDerivAt (fun z : ℝ ↦ z - 1 / 2) 1 x :=
      ((hasDerivAt_id' x).sub_const (1 / 2)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun z : ℝ ↦ c * (z - 1 / 2) ^ (n + 2))
        (c * ((n + 2 : ℕ) : ℝ) * (x - 1 / 2) ^ (n + 1)) x :=
      ((hs.pow (n + 2)).const_mul c).congr_deriv (by push_cast; ring)
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsub).congr_of_eventuallyEq
      ?_).deriv.trans (by simp)
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simp only [Function.comp_apply, Complex.ofRealCLM_apply]
    exact ite_eq_right_iff.2 fun h ↦ absurd (mem_Ioi.1 hz) (not_lt.2 h)

/-- `c2KinkWitness` belongs to `C²(ℝ; ℂ)`. -/
theorem contDiff_two_c2KinkWitness : ContDiff ℝ 2 c2KinkWitness := by
  let f₀ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1 * y ^ 3
  let f₁ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 3 * y ^ 2
  let f₂ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 6 * y
  have hf₂ : ContDiff ℝ 0 f₂ := contDiff_zero.2 <|
    continuous_const.if_le (continuous_const.mul continuous_id) continuous_id continuous_const
      fun y hy ↦ by subst hy; ring
  have hd₁ : ∀ y : ℝ, HasDerivAt f₁ (f₂ y) y := fun y ↦ by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hy] with z hz; simp [f₁, le_of_lt hz])).congr_deriv
        (by simp [f₂, le_of_lt hy])
    · simpa [f₁, f₂] using hasDerivAt_posPow_zero 3 0
    · exact (((hasDerivAt_pow 2 y).const_mul 3).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hy] with z hz; simp [f₁, not_le.2 hz])).congr_deriv
        (by simp [f₂, not_le.2 hy]; ring)
  have hd₀ : ∀ y : ℝ, HasDerivAt f₀ (f₁ y) y := fun y ↦ by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hy] with z hz; simp [f₀, le_of_lt hz])).congr_deriv
        (by simp [f₁, le_of_lt hy])
    · simpa [f₀, f₁] using hasDerivAt_posPow_zero 1 1
    · exact (((hasDerivAt_pow 3 y).const_mul 1).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hy] with z hz; simp [f₀, not_le.2 hz])).congr_deriv
        (by simp [f₁, not_le.2 hy])
  have hf₁ : ContDiff ℝ ((0 : ℕ) + 1 : ℕ∞ω) f₁ := contDiff_succ_iff_deriv.2
    ⟨fun y ↦ (hd₁ y).differentiableAt, fun h ↦ by simp at h, (funext fun y ↦ (hd₁ y).deriv) ▸ hf₂⟩
  have hf₀ : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) f₀ := contDiff_succ_iff_deriv.2
    ⟨fun y ↦ (hd₀ y).differentiableAt, fun h ↦ by simp at h, (funext fun y ↦ (hd₀ y).deriv) ▸ hf₁⟩
  have heq : c2KinkWitness = fun x ↦ Complex.ofRealCLM (f₀ (x - 1 / 2)) := by
    ext x; simp only [c2KinkWitness_apply, f₀, one_mul, Complex.ofRealCLM_apply]
    split_ifs with h1 h2 <;> first | rfl | linarith
  rw [heq]; exact Complex.ofRealCLM.contDiff.comp (hf₀.comp (contDiff_id.sub contDiff_const))

/-- `C²` regularity is insufficient for `O(h²)` consistency of `fdThirdFun`: `c2KinkWitness`
is `C²` yet `fdThirdFun h c2KinkWitness (1/2) = 3` for all `h > 0` while `u'''(1/2) = 0`. -/
theorem c2_insufficient_for_fdThird_consistency :
    ContDiff ℝ 2 c2KinkWitness ∧
      ¬ DifferentiableAt ℝ (iteratedDeriv 2 c2KinkWitness) (1 / 2) ∧
      iteratedDeriv 3 c2KinkWitness (1 / 2) = 0 ∧
      (∀ dxStep : ℝ, 0 < dxStep → fdThirdFun dxStep c2KinkWitness (1 / 2) = 3) ∧
      ¬ ∃ C : ℝ, ∀ dxStep : ℝ, 0 < dxStep →
        ‖fdThirdFun dxStep c2KinkWitness (1 / 2) - iteratedDeriv 3 c2KinkWitness (1 / 2)‖ ≤
          C * dxStep ^ 2 := by
  have hd1 : deriv c2KinkWitness = fun x : ℝ ↦
      if x ≤ (1 / 2 : ℝ) then 0 else ((3 * (x - 1 / 2) ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
    have := deriv_posPow_of_real 1 1 x
    rw [show (fun z : ℝ ↦ if z ≤ (1 / 2 : ℝ) then (0 : ℂ)
        else ((1 * (z - 1 / 2) ^ (1 + 2) : ℝ) : ℂ)) = c2KinkWitness from
      funext fun z ↦ by simp [c2KinkWitness_apply]] at this
    rw [this]; split_ifs <;> push_cast <;> ring
  have hd2 : iteratedDeriv 2 c2KinkWitness = fun x : ℝ ↦
      if x ≤ (1 / 2 : ℝ) then 0 else ((6 * (x - 1 / 2) : ℝ) : ℂ) := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have := deriv_posPow_of_real 3 0 x
    simp only [Nat.cast_ofNat, zero_add, pow_one] at this
    rw [this]; split_ifs <;> push_cast <;> ring
  have hndiff : ¬ DifferentiableAt ℝ (iteratedDeriv 2 c2KinkWitness) (1 / 2) := fun hd ↦ by
    have hda := hd.hasDerivAt; rw [hd2] at hda
    have hL : HasDerivWithinAt (fun x : ℝ ↦ if x ≤ (1 / 2 : ℝ) then (0 : ℂ)
        else ((6 * (x - 1 / 2) : ℝ) : ℂ)) 0 (Iic (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_const (1 / 2) (Iic (1 / 2)) (0 : ℂ)).congr
        (fun x hx ↦ ite_eq_left_iff.2 fun h ↦ absurd (mem_Iic.1 hx) h)
        (ite_eq_left_iff.2 fun h ↦ absurd le_rfl h)
    have hR : HasDerivWithinAt (fun x : ℝ ↦ if x ≤ (1 / 2 : ℝ) then (0 : ℂ)
        else ((6 * (x - 1 / 2) : ℝ) : ℂ)) 6 (Ici (1 / 2)) (1 / 2) := by
      have hlinR : HasDerivAt (fun x : ℝ ↦ 6 * (x - 1 / 2)) 6 (1 / 2) :=
        (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul 6).congr_deriv (by ring)
      have hlin : HasDerivAt (fun x : ℝ ↦ ((6 * (x - 1 / 2) : ℝ) : ℂ)) 6 (1 / 2) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hlinR).congr_deriv (by simp)
      exact hlin.hasDerivWithinAt.congr (fun x hx ↦ by
        split_ifs with h
        · rw [show x = 1 / 2 by linarith [mem_Ici.1 hx]]; simp
        · rfl) (by simp)
    have eq0 := (uniqueDiffWithinAt_Iic (1 / 2)).eq_deriv _ hda.hasDerivWithinAt hL
    have eq6 := (uniqueDiffWithinAt_Ici (1 / 2)).eq_deriv _ hda.hasDerivWithinAt hR
    rw [eq0] at eq6
    norm_num at eq6
  have hd3_zero : iteratedDeriv 3 c2KinkWitness (1 / 2) = 0 := by
    rw [iteratedDeriv_succ]; exact deriv_zero_of_not_differentiableAt hndiff
  have hsten : ∀ dxStep : ℝ, 0 < dxStep → fdThirdFun dxStep c2KinkWitness (1 / 2) = 3 :=
    fun dxStep hdx ↦ by
      simp only [fdThirdFun_apply, c2KinkWitness_apply,
        ite_eq_right_iff.2 fun h ↦ absurd (by linarith : (1 / 2 : ℝ) < 1 / 2 + 2 * dxStep)
          (not_lt.2 h),
        ite_eq_right_iff.2 fun h ↦ absurd (by linarith : (1 / 2 : ℝ) < 1 / 2 + dxStep)
          (not_lt.2 h),
        ite_eq_left_iff.2 fun h ↦ absurd (by linarith : (1 / 2 : ℝ) - dxStep ≤ 1 / 2) h,
        ite_eq_left_iff.2 fun h ↦ absurd (by linarith : (1 / 2 : ℝ) - 2 * dxStep ≤ 1 / 2) h]
      push_cast; field_simp [Complex.ofReal_ne_zero.2 hdx.ne']; ring
  refine ⟨contDiff_two_c2KinkWitness, hndiff, hd3_zero, hsten, fun ⟨C, hC⟩ ↦ ?_⟩
  let h : ℝ := min (1 / 2) (1 / (|C| + 1))
  have hh_pos : 0 < h := lt_min (by norm_num) (one_div_pos.2 (by positivity))
  have hbd := hC h hh_pos; rw [hsten h hh_pos, hd3_zero, sub_zero, Complex.norm_ofNat] at hbd
  have h1 : (|C| + 1) * h ≤ 1 := by
    have := min_le_right (1 / 2 : ℝ) (1 / (|C| + 1))
    rwa [le_div_iff₀ (by positivity : 0 < |C| + 1), mul_comm] at this
  have hCh2 : C * h ^ 2 ≤ 1 / 2 := calc
    C * h ^ 2 ≤ |C| * (h * h) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ ((|C| + 1) * h) * h := by nlinarith [hh_pos]
    _ ≤ 1 * (1 / 2) := mul_le_mul h1 (min_le_left _ _) hh_pos.le zero_le_one
    _ = 1 / 2 := one_mul _
  linarith

private lemma iteratedDerivWithin_Icc_subset {g : ℝ → ℂ} {s t : Set ℝ} {n : ℕ} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hg : ContDiffOn ℝ n g t)
    (hx : x ∈ s) : iteratedDerivWithin n g s x = iteratedDerivWithin n g t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hg hx]

private lemma taylor_integral_Icc_eq {g : ℝ → ℂ} {a b x₀ y : ℝ} {n : ℕ} (hab : a < b)
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b) :
    g y - taylorWithinEval g n (Icc a b) x₀ y =
      ∫ τ in x₀..y, ((y - τ) ^ n / n !) • iteratedDerivWithin (n + 1) g (Icc a b) τ := by
  rcases eq_or_ne x₀ y with rfl | hne
  · simp
  · have hsub := uIcc_subset_Icc hx₀ hy
    have hpoly : taylorWithinEval g n (uIcc x₀ y) x₀ y = taylorWithinEval g n (Icc a b) x₀ y := by
      simp only [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hk) |>.trans (Nat.le_succ n)
      rw [iteratedDerivWithin_Icc_subset hsub (uniqueDiffOn_uIcc hne) (uniqueDiffOn_Icc hab)
        (hg.of_le (by exact_mod_cast hk_le)) left_mem_uIcc]
    rw [← hpoly, taylor_integral_remainder (hg.mono hsub)]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [iteratedDerivWithin_Icc_subset hsub (uniqueDiffOn_uIcc hne) (uniqueDiffOn_Icc hab) hg hτ]

private lemma integral_sub_pow_div_fact {a b : ℝ} (n : ℕ) :
    ∫ τ in a..b, (b - τ) ^ n / (n ! : ℝ) = (b - a) ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hd : ∀ τ ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -((b - s) ^ (n + 1) / ((n + 1)! : ℝ)))
      ((b - τ) ^ n / (n ! : ℝ)) τ := fun τ _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1) τ :=
      ((hasDerivAt_const τ b).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
    have h1 := hsub.pow (n + 1)
    refine (h1.div_const ((n + 1)! : ℝ)).neg.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]; push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ : ℝ ↦ (b - τ) ^ n / (n ! : ℝ)).intervalIntegrable a b)]
  simp [sub_self, zero_pow (Nat.succ_ne_zero n)]

private lemma norm_sub_taylorWithinEval_Icc_le {g : ℝ → ℂ} {a b x₀ y M : ℝ} {n : ℕ}
    (hab : a < b) (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hM : ∀ z ∈ Icc a b, ‖iteratedDerivWithin (n + 1) g (Icc a b) z‖ ≤ M) :
    ‖g y - taylorWithinEval g n (Icc a b) x₀ y‖ ≤ M * |y - x₀| ^ (n + 1) / ((n + 1)! : ℝ) := by
  rw [taylor_integral_Icc_eq hab hg hx₀ hy]
  rcases le_total x₀ y with hle | hle
  · have hbound : ∀ τ ∈ Ioc x₀ y, ‖((y - τ) ^ n / (n ! : ℝ)) •
        iteratedDerivWithin (n + 1) g (Icc a b) τ‖ ≤ ((y - τ) ^ n / (n ! : ℝ)) * M := fun τ hτ ↦ by
      have hn : 0 ≤ (y - τ) ^ n / (n ! : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.2 hτ.2) n) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hM τ ⟨hx₀.1.trans hτ.1.le, hτ.2.trans hy.2⟩) hn
    calc _ ≤ ∫ τ in x₀..y, ((y - τ) ^ n / (n ! : ℝ)) * M :=
          intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall hbound)
            ((by fun_prop : Continuous fun τ : ℝ ↦
              ((y - τ) ^ n / (n ! : ℝ)) * M).intervalIntegrable _ _)
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_sub_pow_div_fact,
            abs_of_nonneg (sub_nonneg.2 hle)]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint_left : ∫ τ in y..x₀, (τ - y) ^ n / (n ! : ℝ) =
        (x₀ - y) ^ (n + 1) / ((n + 1)! : ℝ) := by
      have hd : ∀ τ ∈ uIcc y x₀, HasDerivAt (fun s : ℝ ↦ (s - y) ^ (n + 1) / ((n + 1)! : ℝ))
          ((τ - y) ^ n / (n ! : ℝ)) τ := fun τ _ ↦ by
        have h1 := (((hasDerivAt_id' τ).sub_const y).congr_deriv (by ring) :
          HasDerivAt (fun s ↦ s - y) 1 τ).pow (n + 1)
        refine (h1.div_const ((n + 1)! : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]; push_cast; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun τ : ℝ ↦ (τ - y) ^ n / (n ! : ℝ)).intervalIntegrable _ _)]
      simp [sub_self, zero_pow (Nat.succ_ne_zero n)]
    have hbound : ∀ τ ∈ Ioc y x₀, ‖((y - τ) ^ n / (n ! : ℝ)) •
        iteratedDerivWithin (n + 1) g (Icc a b) τ‖ ≤ ((τ - y) ^ n / (n ! : ℝ)) * M := fun τ hτ ↦ by
      have hn : 0 ≤ (τ - y) ^ n / (n ! : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.2 hτ.1.le) n) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hτ.1.le), abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM τ ⟨hy.1.trans hτ.1.le, hτ.2.trans hx₀.2⟩) hn
    calc _ ≤ ∫ τ in y..x₀, ((τ - y) ^ n / (n ! : ℝ)) * M :=
          intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall hbound)
            ((by fun_prop : Continuous fun τ : ℝ ↦
              ((τ - y) ^ n / (n ! : ℝ)) * M).intervalIntegrable _ _)
      _ = _ := by rw [intervalIntegral.integral_mul_const, hint_left, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 hle)]; ring

/-- Taylor vanishing bound on `[a, b]` when derivatives up to order `n` vanish at `x₀`:
`‖g y‖ ≤ M * |y - x₀|^(n + 1) / (n + 1)!`. -/
theorem norm_le_of_vanish_Icc {g : ℝ → ℂ} {a b x₀ y M : ℝ} {n : ℕ}
    (hab : a < b) (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hvan : ∀ m ≤ n, iteratedDerivWithin m g (Icc a b) x₀ = 0)
    (hM : ∀ z ∈ Icc a b, ‖iteratedDerivWithin (n + 1) g (Icc a b) z‖ ≤ M) :
    ‖g y‖ ≤ M * |y - x₀| ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hpoly : taylorWithinEval g n (Icc a b) x₀ y = 0 := by
    simp only [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hvan k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), smul_zero]
  simpa only [hpoly, sub_zero] using norm_sub_taylorWithinEval_Icc_le hab hg hx₀ hy hM

/-- Second-order bound on `‖iteratedDerivWithin 3 g (Icc a b) y‖` when `g ∈ C⁵([a, b])`
vanishes to order `4` at `x₀ ∈ [a, b]`: `‖g'''(y)‖ ≤ M * |y - x₀|² / 2`. -/
theorem norm_iteratedDerivWithin_three_le_of_vanish_four_Icc
    {g : ℝ → ℂ} {a b x₀ y M : ℝ} (hab : a < b) (hg : ContDiffOn ℝ 5 g (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hvan : ∀ m ≤ 4, iteratedDerivWithin m g (Icc a b) x₀ = 0)
    (hM : ∀ z ∈ Icc a b, ‖iteratedDerivWithin 5 g (Icc a b) z‖ ≤ M) :
    ‖iteratedDerivWithin 3 g (Icc a b) y‖ ≤ M * |y - x₀| ^ 2 / 2 := by
  have hu := uniqueDiffOn_Icc hab
  let g₃ : ℝ → ℂ := iteratedDerivWithin 3 g (Icc a b)
  have hg₃ : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ) g₃ (Icc a b) := by
    have h1 : ContDiffOn ℝ 4 (iteratedDerivWithin 1 g (Icc a b)) (Icc a b) := by
      simpa only [iteratedDerivWithin_one] using hg.derivWithin hu (by norm_num)
    have h2 : ContDiffOn ℝ 3 (iteratedDerivWithin 2 g (Icc a b)) (Icc a b) := by
      rw [show iteratedDerivWithin 2 g (Icc a b) =
        derivWithin (iteratedDerivWithin 1 g (Icc a b)) (Icc a b) from iteratedDerivWithin_succ]
      exact h1.derivWithin hu (by norm_num)
    have h3 : ContDiffOn ℝ 2 g₃ (Icc a b) := by
      rw [show g₃ = derivWithin (iteratedDerivWithin 2 g (Icc a b)) (Icc a b) from
        iteratedDerivWithin_succ]
      exact h2.derivWithin hu (by norm_num)
    simpa using h3
  have hvan₃ : ∀ m ≤ 1, iteratedDerivWithin m g₃ (Icc a b) x₀ = 0 := fun m hm ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
    · simpa only [iteratedDerivWithin_zero] using hvan 3 (by decide)
    · simpa only [iteratedDerivWithin_one, g₃, ← iteratedDerivWithin_succ] using hvan 4 (by decide)
  have hM₃ : ∀ z ∈ Icc a b, ‖iteratedDerivWithin (1 + 1) g₃ (Icc a b) z‖ ≤ M := fun z hz ↦ by
    have heq : iteratedDerivWithin 2 g₃ (Icc a b) z = iteratedDerivWithin 5 g (Icc a b) z := by
      simp only [g₃, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    simpa only [heq] using hM z hz
  have hrem := norm_le_of_vanish_Icc (n := 1) hab hg₃ hx₀ hy hvan₃ hM₃
  simpa only [show ((1 + 1 : ℕ)! : ℝ) = 2 by norm_num] using hrem

/-- First-order Taylor truncation bound for forward difference vs `derivWithin` on `[t, t + Δt]`. -/
theorem norm_forwardDiff_sub_derivWithin_le {f : ℝ → ℂ} {t dtStep M₂ : ℝ} (hdt : 0 < dtStep)
    (hf : ContDiffOn ℝ 2 f (Icc t (t + dtStep)))
    (hM₂ : ∀ s ∈ Icc t (t + dtStep), ‖iteratedDerivWithin 2 f (Icc t (t + dtStep)) s‖ ≤ M₂) :
    ‖(f (t + dtStep) - f t) / (dtStep : ℂ) - derivWithin f (Icc t (t + dtStep)) t‖ ≤
      (M₂ / 2) * dtStep := by
  have hrem := norm_sub_taylorWithinEval_Icc_le (n := 1) (by linarith) hf
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hM₂
  have heval : taylorWithinEval f 1 (Icc t (t + dtStep)) t (t + dtStep) =
      f t + (dtStep : ℂ) * derivWithin f (Icc t (t + dtStep)) t := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one, Complex.real_smul]
  rw [heval, add_sub_cancel_left, abs_of_pos hdt, show (2 ! : ℝ) = 2 by norm_num] at hrem
  rw [show (f (t + dtStep) - f t) / (dtStep : ℂ) - derivWithin f (Icc t (t + dtStep)) t =
      (f (t + dtStep) - (f t + (dtStep : ℂ) * derivWithin f (Icc t (t + dtStep)) t)) /
        (dtStep : ℂ) by field_simp [Complex.ofReal_ne_zero.2 hdt.ne']; ring,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt]
  calc _ ≤ (M₂ * dtStep ^ 2 / 2) / dtStep := by gcongr
    _ = _ := by field_simp [hdt.ne']

/-- First-order Taylor truncation bound for forward difference vs `deriv` when differentiable. -/
theorem norm_forwardDiff_sub_deriv_le {f : ℝ → ℂ} {t dtStep M₂ : ℝ} (hdt : 0 < dtStep)
    (hf : ContDiffOn ℝ 2 f (Icc t (t + dtStep))) (hdf : DifferentiableAt ℝ f t)
    (hM₂ : ∀ s ∈ Icc t (t + dtStep), ‖iteratedDerivWithin 2 f (Icc t (t + dtStep)) s‖ ≤ M₂) :
    ‖(f (t + dtStep) - f t) / (dtStep : ℂ) - deriv f t‖ ≤ (M₂ / 2) * dtStep := by
  rw [← hdf.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by linarith : t < t + dtStep) t ⟨le_rfl, by linarith⟩)]
  exact norm_forwardDiff_sub_derivWithin_le hdt hf hM₂

/-- First-order bound `‖(f(t + Δt) + f(t)) / 2 - f(t)‖ ≤ (M₁ / 2) Δt`. -/
theorem norm_midpoint_sub_left_le {f : ℝ → ℂ} {t dtStep M₁ : ℝ} (hdt : 0 ≤ dtStep)
    (hf : ContDiffOn ℝ 1 f (Icc t (t + dtStep)))
    (hM₁ : ∀ s ∈ Icc t (t + dtStep), ‖derivWithin f (Icc t (t + dtStep)) s‖ ≤ M₁) :
    ‖(f (t + dtStep) + f t) / 2 - f t‖ ≤ (M₁ / 2) * dtStep := by
  rcases eq_or_lt_of_le hdt with rfl | hdt_pos
  · simp
  · have hrem := norm_sub_taylorWithinEval_Icc_le (a := t) (b := t + dtStep) (n := 0)
      (by linarith) (by simpa using hf) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      fun s hs ↦ by
        simpa only [zero_add, iteratedDerivWithin_one] using hM₁ s hs
    simp only [taylor_within_zero_eval, add_sub_cancel_left, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one, abs_of_pos hdt_pos] at hrem
    calc ‖(f (t + dtStep) + f t) / 2 - f t‖
        = ‖f (t + dtStep) - f t‖ / 2 := by
          rw [show (f (t + dtStep) + f t) / 2 - f t = (f (t + dtStep) - f t) / 2 by ring,
            norm_div, Complex.norm_ofNat]
      _ ≤ (M₁ * dtStep) / 2 := by gcongr
      _ = (M₁ / 2) * dtStep := by ring

/-- Second-order Taylor truncation bound for centered first difference `fdCenterFun`. -/
theorem norm_fdCenterFun_sub_deriv_le {g : ℝ → ℂ} {x h M₃ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 3 g (Icc (x - h) (x + h)))
    (hM₃ : ∀ y ∈ Icc (x - h) (x + h), ‖iteratedDerivWithin 3 g (Icc (x - h) (x + h)) y‖ ≤ M₃) :
    ‖fdCenterFun h g x - deriv g x‖ ≤ (M₃ / 6) * h ^ 2 := by
  set s := Icc (x - h) (x + h); have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hrp := norm_sub_taylorWithinEval_Icc_le (n := 2) (by linarith) hg hx_mem
    ⟨by linarith, le_rfl⟩ hM₃
  have hrm := norm_sub_taylorWithinEval_Icc_le (n := 2) (by linarith) hg hx_mem
    ⟨le_rfl, by linarith⟩ hM₃
  have hd1 : iteratedDerivWithin 1 g s x = deriv g x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      ((hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)) hx_mem,
      iteratedDeriv_one]
  set R_p := g (x + h) - taylorWithinEval g 2 s x (x + h)
  set R_m := g (x - h) - taylorWithinEval g 2 s x (x - h)
  have halg : fdCenterFun h g x - deriv g x = (R_p - R_m) / ((2 * h : ℝ) : ℂ) := by
    simp only [fdCenterFun_apply, R_p, R_m, taylorWithinEval_succ, taylor_within_zero_eval, hd1,
      Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hh.ne']; ring
  rw [add_sub_cancel_left, abs_of_pos hh, show (3 ! : ℝ) = 6 by norm_num] at hrp
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh, show (3 ! : ℝ) = 6 by norm_num] at hrm
  rw [halg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖R_p - R_m‖ / (2 * h) ≤ (‖R_p‖ + ‖R_m‖) / (2 * h) := by gcongr; exact norm_sub_le _ _
    _ ≤ (M₃ * h ^ 3 / 6 + M₃ * h ^ 3 / 6) / (2 * h) := by gcongr
    _ = _ := by field_simp [hh.ne']; ring

/-- Second-order Taylor truncation bound for centered second difference `fdSecondFun`. -/
theorem norm_fdSecondFun_sub_iteratedDeriv_two_le {g : ℝ → ℂ} {x h M₄ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 4 g (Icc (x - h) (x + h)))
    (hM₄ : ∀ y ∈ Icc (x - h) (x + h), ‖iteratedDerivWithin 4 g (Icc (x - h) (x + h)) y‖ ≤ M₄) :
    ‖fdSecondFun h g x - iteratedDeriv 2 g x‖ ≤ (M₄ / 12) * h ^ 2 := by
  set s := Icc (x - h) (x + h); have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hrp := norm_sub_taylorWithinEval_Icc_le (n := 3) (by linarith) hg hx_mem
    ⟨by linarith, le_rfl⟩ hM₄
  have hrm := norm_sub_taylorWithinEval_Icc_le (n := 3) (by linarith) hg hx_mem
    ⟨le_rfl, by linarith⟩ hM₄
  have hd2 : iteratedDerivWithin 2 g s x = iteratedDeriv 2 g x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      ((hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)) hx_mem
  set R_p := g (x + h) - taylorWithinEval g 3 s x (x + h)
  set R_m := g (x - h) - taylorWithinEval g 3 s x (x - h)
  have halg : fdSecondFun h g x - iteratedDeriv 2 g x = (R_p + R_m) / (h : ℂ) ^ 2 := by
    simp only [fdSecondFun_apply, R_p, R_m, taylorWithinEval_succ, taylor_within_zero_eval, hd2,
      Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hh.ne']; ring
  rw [add_sub_cancel_left, abs_of_pos hh, show (4 ! : ℝ) = 24 by norm_num] at hrp
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh, show (4 ! : ℝ) = 24 by norm_num] at hrm
  rw [halg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc ‖R_p + R_m‖ / h ^ 2 ≤ (‖R_p‖ + ‖R_m‖) / h ^ 2 := by gcongr; exact norm_add_le _ _
    _ ≤ (M₄ * h ^ 4 / 24 + M₄ * h ^ 4 / 24) / h ^ 2 := by gcongr
    _ = _ := by field_simp [hh.ne']; ring

private lemma norm_fdThird_half_right_rem_le {g : ℝ → ℂ} {x h M₅ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 5 g (Icc x (x + 2 * h)))
    (hM₅ : ∀ y ∈ Icc x (x + 2 * h), ‖iteratedDerivWithin 5 g (Icc x (x + 2 * h)) y‖ ≤ M₅) :
    ‖(1 / 2 : ℝ) • (g (x + 2 * h) - taylorWithinEval g 4 (Icc x (x + 2 * h)) x (x + 2 * h)) -
      (g (x + h) - taylorWithinEval g 4 (Icc x (x + 2 * h)) x (x + h))‖ ≤ (M₅ / 8) * h ^ 5 := by
  set s := Icc x (x + 2 * h); have hx : x ∈ s := ⟨le_rfl, by linarith⟩
  have hM0 : 0 ≤ M₅ := le_trans (norm_nonneg _) (hM₅ x hx)
  set G5 := iteratedDerivWithin 5 g s
  have hG5 : ContinuousOn G5 s :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hR2 : g (x + 2 * h) - taylorWithinEval g 4 s x (x + 2 * h) =
      ∫ τ in x..(x + 2 * h), ((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ :=
    taylor_integral_Icc_eq (n := 4) (by linarith) hg hx ⟨by linarith, le_rfl⟩
  have hR1 : g (x + h) - taylorWithinEval g 4 s x (x + h) =
      ∫ τ in x..(x + h), ((x + h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ :=
    taylor_integral_Icc_eq (n := 4) (by linarith) hg hx ⟨by linarith, by linarith⟩
  have hI2a : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ))
      volume x (x + h) :=
    (ContinuousOn.smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (uIcc x (x + h)))
      ((by fun_prop : ContinuousOn (fun τ : ℝ ↦ (x + 2 * h - τ) ^ 4 / (4 ! : ℝ))
        (uIcc x (x + h))).smul
        (hG5.mono (uIcc_subset_Icc hx ⟨by linarith, by linarith⟩)))).intervalIntegrable
  have hI2b : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ))
      volume (x + h) (x + 2 * h) :=
    (ContinuousOn.smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (uIcc (x + h) (x + 2 * h)))
      ((by fun_prop : ContinuousOn (fun τ : ℝ ↦ (x + 2 * h - τ) ^ 4 / (4 ! : ℝ))
        (uIcc (x + h) (x + 2 * h))).smul
        (hG5.mono
          (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)))).intervalIntegrable
  have hI1 : IntervalIntegrable (fun τ ↦ ((x + h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) volume x (x + h) :=
    ((by fun_prop : ContinuousOn (fun τ : ℝ ↦ (x + h - τ) ^ 4 / (4 ! : ℝ)) (uIcc x (x + h))).smul
      (hG5.mono (uIcc_subset_Icc hx ⟨by linarith, by linarith⟩))).intervalIntegrable
  have hsplit : (1 / 2 : ℝ) • (g (x + 2 * h) - taylorWithinEval g 4 s x (x + 2 * h)) -
      (g (x + h) - taylorWithinEval g 4 s x (x + h)) =
      (∫ τ in x..(x + h), ((1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) -
        ((x + h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ)) +
      ∫ τ in (x + h)..(x + 2 * h), (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) := by
    rw [hR2, hR1, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add_adjacent_intervals hI2a hI2b, add_sub_right_comm]
    congr 1; exact (intervalIntegral.integral_sub hI2a hI1).symm
  rw [hsplit]
  have hb1 : ‖∫ τ in x..(x + h), ((1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) -
      ((x + h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ)‖ ≤
      ∫ τ in x..(x + h), ((x + 2 * h - τ) ^ 4 / 48 - (x + h - τ) ^ 4 / 24) * M₅ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_) ((by fun_prop : Continuous fun τ : ℝ ↦
        ((x + 2 * h - τ) ^ 4 / 48 - (x + h - τ) ^ 4 / 24) * M₅).intervalIntegrable _ _)
    have hcomb : (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) -
        ((x + h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ =
        ((x + 2 * h - τ) ^ 4 / 48 - (x + h - τ) ^ 4 / 24) • G5 τ := by
      rw [smul_smul, ← sub_smul]; congr 1; norm_num [Nat.factorial]; ring
    have hpos_ker : 0 ≤ (x + 2 * h - τ) ^ 4 / 48 - (x + h - τ) ^ 4 / 24 := by
      set a := x + h - τ; have ha : 0 ≤ a := sub_nonneg.2 hτ.2
      have hsq : 2 * a ^ 2 ≤ (a + h) ^ 2 := by
        have : a ≤ x + h - x := by dsimp only [a]; linarith [hτ.1]
        nlinarith [ha, hh]
      rw [show x + 2 * h - τ = a + h by dsimp only [a]; ring]
      nlinarith [hsq, sq_nonneg a, sq_nonneg (a + h)]
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos_ker]
    exact mul_le_mul_of_nonneg_left (hM₅ τ ⟨hτ.1.le, by linarith [hτ.2]⟩) hpos_ker
  have hb2 : ‖∫ τ in (x + h)..(x + 2 * h),
      (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ)‖ ≤
      ∫ τ in (x + h)..(x + 2 * h), ((x + 2 * h - τ) ^ 4 / 48) * M₅ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun τ hτ ↦ ?_) ((by fun_prop : Continuous fun τ : ℝ ↦
        ((x + 2 * h - τ) ^ 4 / 48) * M₅).intervalIntegrable _ _)
    have hcomb : (1 / 2 : ℝ) • (((x + 2 * h - τ) ^ 4 / (4 ! : ℝ)) • G5 τ) =
        ((x + 2 * h - τ) ^ 4 / 48) • G5 τ := by
      rw [smul_smul]; congr 1; norm_num [Nat.factorial]; ring
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM₅ τ ⟨by linarith [hτ.1], hτ.2⟩) (by positivity)
  have heval_int : (∫ τ in x..(x + h), ((x + 2 * h - τ) ^ 4 / 48 - (x + h - τ) ^ 4 / 24) * M₅) +
      (∫ τ in (x + h)..(x + 2 * h), ((x + 2 * h - τ) ^ 4 / 48) * M₅) = (M₅ / 8) * h ^ 5 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun τ : ℝ ↦ (x + 2 * h - τ) ^ 4 / 48).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun τ : ℝ ↦ (x + h - τ) ^ 4 / 24).intervalIntegrable _ _)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := x) (b := x + h) (c := x + 2 * h)
      ((by fun_prop : Continuous fun τ : ℝ ↦ (x + 2 * h - τ) ^ 4 / 48).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun τ : ℝ ↦ (x + 2 * h - τ) ^ 4 / 48).intervalIntegrable _ _)
    have hi1 : ∫ τ in x..(x + 2 * h), (x + 2 * h - τ) ^ 4 / 48 = (2 * h) ^ 5 / 240 := by
      have := integral_sub_pow_div_fact (a := x) (b := x + 2 * h) 4
      simp only [show (4 ! : ℝ) = 24 by norm_num, show (5 ! : ℝ) = 120 by norm_num,
        add_sub_cancel_left] at this
      rw [show (fun τ ↦ (x + 2 * h - τ) ^ 4 / 48) =
        fun τ ↦ (1 / 2 : ℝ) * ((x + 2 * h - τ) ^ 4 / 24) by ext; ring,
        intervalIntegral.integral_const_mul, this]; ring
    have hi2 : ∫ τ in x..(x + h), (x + h - τ) ^ 4 / 24 = h ^ 5 / 120 := by
      simpa [show (4 ! : ℝ) = 24 by norm_num, show (5 ! : ℝ) = 120 by norm_num] using
        integral_sub_pow_div_fact (a := x) (b := x + h) 4
    rw [hi1] at hadd
    rw [hi2]
    have hsum : (∫ τ in x..(x + h), (x + 2 * h - τ) ^ 4 / 48) - h ^ 5 / 120 +
        (∫ τ in (x + h)..(x + 2 * h), (x + 2 * h - τ) ^ 4 / 48) = h ^ 5 / 8 := by
      calc _ = ((∫ τ in x..(x + h), (x + 2 * h - τ) ^ 4 / 48) +
            ∫ τ in (x + h)..(x + 2 * h), (x + 2 * h - τ) ^ 4 / 48) - h ^ 5 / 120 := by ring
        _ = (2 * h) ^ 5 / 240 - h ^ 5 / 120 := by rw [hadd]
        _ = h ^ 5 / 8 := by ring
    calc _ = ((∫ τ in x..(x + h), (x + 2 * h - τ) ^ 4 / 48) - h ^ 5 / 120 +
            ∫ τ in (x + h)..(x + 2 * h), (x + 2 * h - τ) ^ 4 / 48) * M₅ := by ring
      _ = (h ^ 5 / 8) * M₅ := by rw [hsum]
      _ = (M₅ / 8) * h ^ 5 := by ring
  exact (norm_add_le _ _).trans (by linarith [hb1, hb2, heval_int])

/-- Second-order Taylor truncation bound for the five-point third difference `fdThirdFun`. -/
theorem norm_fdThirdFun_sub_iteratedDeriv_three_le {g : ℝ → ℂ} {x h M₅ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 5 g (Icc (x - 2 * h) (x + 2 * h)))
    (hM₅ : ∀ y ∈ Icc (x - 2 * h) (x + 2 * h),
      ‖iteratedDerivWithin 5 g (Icc (x - 2 * h) (x + 2 * h)) y‖ ≤ M₅) :
    ‖fdThirdFun h g x - iteratedDeriv 3 g x‖ ≤ (M₅ / 4) * h ^ 2 := by
  set s := Icc (x - 2 * h) (x + 2 * h); have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have hd3 : iteratedDerivWithin 3 g s x = iteratedDeriv 3 g x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      ((hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)) hx_mem
  set R : ℝ → ℂ := fun y ↦ g y - taylorWithinEval g 4 s x y
  have halg : fdThirdFun h g x - iteratedDeriv 3 g x =
      (((1 / 2 : ℝ) • R (x + 2 * h) - R (x + h)) +
        (R (x - h) - (1 / 2 : ℝ) • R (x - 2 * h))) / (h : ℂ) ^ 3 := by
    simp only [fdThirdFun_apply, R, taylorWithinEval_succ, taylor_within_zero_eval, hd3,
      Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hh.ne']; ring
  have hsubR : Icc x (x + 2 * h) ⊆ s := Icc_subset_Icc (by linarith) le_rfl
  have hright : ‖(1 / 2 : ℝ) • R (x + 2 * h) - R (x + h)‖ ≤ (M₅ / 8) * h ^ 5 := by
    have hpoly : ∀ y ∈ Icc x (x + 2 * h),
        taylorWithinEval g 4 (Icc x (x + 2 * h)) x y = taylorWithinEval g 4 s x y := fun y _ ↦ by
      simp only [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk5 : k ≤ 5 := by have := Finset.mem_range.1 hk; omega
      rw [iteratedDerivWithin_Icc_subset hsubR (uniqueDiffOn_Icc (by linarith))
        (uniqueDiffOn_Icc (by linarith)) (hg.of_le (by exact_mod_cast hk5)) ⟨le_rfl, by linarith⟩]
    have hbd := norm_fdThird_half_right_rem_le hh (hg.mono hsubR) fun y hy ↦ by
      rw [iteratedDerivWithin_Icc_subset hsubR (uniqueDiffOn_Icc (by linarith))
        (uniqueDiffOn_Icc (by linarith)) hg hy]; exact hM₅ y (hsubR hy)
    simpa only [R, hpoly (x + 2 * h) ⟨by linarith, le_rfl⟩,
      hpoly (x + h) ⟨by linarith, by linarith⟩] using hbd
  have hleft : ‖R (x - h) - (1 / 2 : ℝ) • R (x - 2 * h)‖ ≤ (M₅ / 8) * h ^ 5 := by
    let g_ : ℝ → ℂ := fun y ↦ g (-y)
    have hneg_s : -s = Icc (-(x + 2 * h)) (-(x - 2 * h)) := by
      ext z; simp only [Set.mem_neg, s, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hsNeg : Icc (-x) (-x + 2 * h) ⊆ -s := by
      rw [hneg_s]; exact Icc_subset_Icc (by linarith) (by linarith)
    have huns : UniqueDiffOn ℝ (-s) := by rw [hneg_s]; exact uniqueDiffOn_Icc (by linarith)
    have hg_neg : ContDiffOn ℝ 5 g_ (-s) := by
      have hcomp : g_ = g ∘ (-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by ext y; simp [g_]
      rw [hcomp]
      exact (hg.comp_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)).mono
        fun y hy ↦ by simpa using hy
    have hM5L : ∀ y ∈ Icc (-x) (-x + 2 * h),
        ‖iteratedDerivWithin 5 g_ (Icc (-x) (-x + 2 * h)) y‖ ≤ M₅ := fun y hy ↦ by
      rw [iteratedDerivWithin_Icc_subset hsNeg (uniqueDiffOn_Icc (by linarith)) huns hg_neg hy,
        iteratedDerivWithin_comp_neg, neg_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact hM₅ (-y) (by simpa [Set.mem_neg] using hsNeg hy)
    have hpoly_neg : ∀ y ∈ Icc (-x) (-x + 2 * h),
        taylorWithinEval g_ 4 (Icc (-x) (-x + 2 * h)) (-x) y = taylorWithinEval g 4 s x (-y) :=
      fun y _ ↦ by
        simp only [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk5 : k ≤ 5 := by have := Finset.mem_range.1 hk; omega
        rw [iteratedDerivWithin_Icc_subset hsNeg (uniqueDiffOn_Icc (by linarith)) huns
            (hg_neg.of_le (by exact_mod_cast hk5)) ⟨le_rfl, by linarith⟩,
          iteratedDerivWithin_comp_neg]
        simp_rw [neg_neg, smul_smul]
        congr 1
        rw [show (-y - x : ℝ) = (-1 : ℝ) * (y + x) by ring, mul_pow]
        ring
    have hbd := norm_fdThird_half_right_rem_le (x := -x) hh (hg_neg.mono hsNeg) hM5L
    have heq_neg : -((1 / 2 : ℝ) • (g_ (-x + 2 * h) -
          taylorWithinEval g_ 4 (Icc (-x) (-x + 2 * h)) (-x) (-x + 2 * h)) -
          (g_ (-x + h) - taylorWithinEval g_ 4 (Icc (-x) (-x + 2 * h)) (-x) (-x + h))) =
        R (x - h) - (1 / 2 : ℝ) • R (x - 2 * h) := by
      rw [hpoly_neg (-x + 2 * h) ⟨by linarith, le_rfl⟩,
        hpoly_neg (-x + h) ⟨by linarith, by linarith⟩]
      dsimp only [g_, R]
      rw [show -(-x + 2 * h) = x - 2 * h by ring, show -(-x + h) = x - h by ring]; abel
    rw [← heq_neg, norm_neg]; exact hbd
  rw [halg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc _ ≤ ((M₅ / 8) * h ^ 5 + (M₅ / 8) * h ^ 5) / h ^ 3 := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add hright hleft)
    _ = _ := by field_simp [hh.ne']; ring
end ConsistencyDisproofAndTaylor

end Papers.arxiv_2406_18793
