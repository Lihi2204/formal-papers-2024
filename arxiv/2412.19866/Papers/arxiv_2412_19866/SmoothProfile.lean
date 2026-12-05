module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2412_19866.FourierPNT
public import Papers.arxiv_2412_19866.ZetaBounds

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Compactly Supported Profiles and Bandlimited Bounds for the PNT Error Term

This auxiliary module builds the one-sided smooth compactly supported profile `profileReal δ R`,
its inverse Fourier transform `phiSchwartz`, and its smooth bandlimited truncation `psiTrunc`
used in `Papers.arxiv_2412_19866.Panaitopol` to establish the super-logarithmic Prime Number
Theorem error bound $\psi(x) - x = O(x / (\log x)^M)$:

- `cutoffR`, `cutoffL`, `profileReal`: smooth transitions built from `Real.smoothTransition`.
- `phiSchwartz`: inverse Fourier transform of the rescaled smooth profile.
- `psiTrunc` and `errSchwartz`: smooth cutoff to `[-2T, 2T]` and remainder.
- `exists_errSchwartz_lorentz_bound`: uniform `(δ² T²)⁻¹ (1 + v²)⁻¹` bound on `𝓕 (errSchwartz)`.
- `exists_contour_integral_bound`: `K`-fold integration by parts bound on
  `∫ t, zetaLogDerivReg (1 + t * I) * psiTrunc t * z^(t * I)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform SchwartzMap
open scoped Topology ContDiff

namespace Papers.arxiv_2412_19866

/-! ### Part 1: Smooth Cutoff Functions and Derivative Bounds -/

/-- Smooth right cutoff equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
noncomputable def cutoffR (v : ℝ) : ℝ :=
  Real.smoothTransition (1 - v)

/-- Smooth left cutoff equal to `0` on `(-∞, -1]` and `1` on `[0, ∞)`. -/
noncomputable def cutoffL (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 1)

private noncomputable def bumpChi (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 2) * Real.smoothTransition (2 - v)

private lemma contDiff_cutoffR : ContDiff ℝ ∞ cutoffR :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma contDiff_cutoffL : ContDiff ℝ ∞ cutoffL :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

private lemma contDiff_bumpChi : ContDiff ℝ ∞ bumpChi :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- `cutoffR` is nonnegative. -/
theorem cutoffR_nonneg (v : ℝ) : 0 ≤ cutoffR v :=
  Real.smoothTransition.nonneg _

/-- `cutoffR` is bounded above by `1`. -/
theorem cutoffR_le_one (v : ℝ) : cutoffR v ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `cutoffR v = 1` whenever `v ≤ 0`. -/
theorem cutoffR_eq_one_of_nonpos {v : ℝ} (hv : v ≤ 0) : cutoffR v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `cutoffR v = 0` whenever `1 ≤ v`. -/
theorem cutoffR_eq_zero_of_one_le {v : ℝ} (hv : 1 ≤ v) : cutoffR v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoffL_nonneg (v : ℝ) : 0 ≤ cutoffL v :=
  Real.smoothTransition.nonneg _

private lemma cutoffL_le_one (v : ℝ) : cutoffL v ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoffL_eq_zero_of_le_neg_one {v : ℝ} (hv : v ≤ -1) : cutoffL v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `cutoffL v = 1` whenever `0 ≤ v`. -/
theorem cutoffL_eq_one_of_nonneg {v : ℝ} (hv : 0 ≤ v) : cutoffL v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma bumpChi_nonneg (v : ℝ) : 0 ≤ bumpChi v :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bumpChi_le_one (v : ℝ) : bumpChi v ≤ 1 := by
  unfold bumpChi
  calc Real.smoothTransition (v + 2) * Real.smoothTransition (2 - v)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma bumpChi_eq_one_of_abs_le_one {v : ℝ} (hv : |v| ≤ 1) : bumpChi v = 1 := by
  have h1 : -1 ≤ v := neg_le_of_abs_le hv
  have h2 : v ≤ 1 := le_of_abs_le hv
  unfold bumpChi
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma bumpChi_eq_zero_of_two_le_abs {v : ℝ} (hv : 2 ≤ |v|) : bumpChi v = 0 := by
  unfold bumpChi
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - v) (by linarith), mul_zero]
  · rw [abs_of_neg hv0] at hv
    rw [Real.smoothTransition.zero_of_nonpos (x := v + 2) (by linarith), zero_mul]

private lemma hasCompactSupport_bumpChi : HasCompactSupport bumpChi :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun v hv ↦ by
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have habs : 2 ≤ |v| := by
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hv (bumpChi_eq_zero_of_two_le_abs habs)

private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) : ∀ {f : ℝ → E}, HasCompactSupport f → HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => intro f hf; simpa using hf
  | succ m ih =>
    intro f hf
    rw [iteratedDeriv_succ']
    exact ih hf.deriv

private lemma iteratedDeriv_ofReal_comp (k : ℕ) :
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x : ℝ,
      iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k with
  | zero => intro f _ x; simp
  | succ k ih =>
    intro f hf x
    have hderiv : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ) := by
      ext t
      exact ((hf.differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv
    have hdf : ContDiff ℝ ∞ (deriv f) :=
      ((contDiff_succ_iff_deriv (F := ℝ) (n := ∞)).mp (by simpa using hf)).2.2
    rw [iteratedDeriv_succ', hderiv, ih hdf x, ← iteratedDeriv_succ']

private lemma iteratedDeriv_exp (k : ℕ) (u : ℝ) :
    iteratedDeriv k Real.exp u = Real.exp u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Real.deriv_exp, ih]

private lemma iteratedDeriv_const_zero {m : ℕ} (hm : 1 ≤ m) (c x : ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ c) x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  rw [iteratedDeriv_succ']
  have h0 : deriv (fun _ : ℝ ↦ c) = 0 := by ext t; simp
  rw [h0]
  simp

private lemma iteratedDeriv_smoothTransition_eq_zero_of_notMem_Icc {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    iteratedDeriv m Real.smoothTransition x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [heq.iteratedDeriv_eq m, iteratedDeriv_const_zero hm]
  · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [heq.iteratedDeriv_eq m, iteratedDeriv_const_zero hm]

private lemma exists_bound_iteratedDeriv_smoothTransition (m : ℕ) :
    ∃ B > 0, ∀ x : ℝ, |iteratedDeriv m Real.smoothTransition x| ≤ B := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  · have hcont : Continuous (iteratedDeriv m Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (m : ℕ∞))).continuous_iteratedDeriv m le_rfl
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hcont.continuousOn
    refine ⟨max B 0 + 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h1 := hB x hx
      rw [Real.norm_eq_abs] at h1
      linarith [le_max_left B 0]
    · rw [iteratedDeriv_smoothTransition_eq_zero_of_notMem_Icc (Nat.one_le_iff_ne_zero.mpr hm) hx,
        abs_zero]
      positivity

private lemma exists_bound_iteratedDeriv_bumpChi (m : ℕ) :
    ∃ B > 0, ∀ v : ℝ, |iteratedDeriv m bumpChi v| ≤ B := by
  have hcont : Continuous (iteratedDeriv m bumpChi) :=
    contDiff_bumpChi.continuous_iteratedDeriv m (by exact_mod_cast le_top)
  have hsupp : HasCompactSupport (iteratedDeriv m bumpChi) :=
    hasCompactSupport_iteratedDeriv m hasCompactSupport_bumpChi
  obtain ⟨v₀, hv₀⟩ := hcont.abs.exists_forall_ge_of_hasCompactSupport hsupp.abs
  exact ⟨|iteratedDeriv m bumpChi v₀| + 1, by positivity, fun v ↦ by linarith [hv₀ v]⟩

private lemma exists_bound_iteratedDeriv_bumpChi_le (N : ℕ) :
    ∃ B > 0, ∀ m ≤ N, ∀ v : ℝ, |iteratedDeriv m bumpChi v| ≤ B := by
  induction N with
  | zero =>
    obtain ⟨B, hB, h⟩ := exists_bound_iteratedDeriv_bumpChi 0
    exact ⟨B, hB, fun m hm v ↦ by rw [Nat.le_zero.mp hm]; exact h v⟩
  | succ N ih =>
    obtain ⟨B₁, hB₁, h₁⟩ := ih
    obtain ⟨B₂, hB₂, h₂⟩ := exists_bound_iteratedDeriv_bumpChi (N + 1)
    refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), fun m hm v ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact (h₁ m (Nat.lt_succ_iff.mp hlt) v).trans (le_max_left _ _)
    · exact (h₂ v).trans (le_max_right _ _)

/-! ### Part 2: Smooth Profile and Inverse Fourier Transform Bounds -/

/-- One-sided smooth compactly supported profile `e^u * cutoffL (u + R) * cutoffR (u / δ)`. -/
noncomputable def profileReal (δ R u : ℝ) : ℝ :=
  Real.exp u * cutoffL (u + R) * cutoffR (u / δ)

private noncomputable def smoothProfile (δ R w : ℝ) : ℂ :=
  (profileReal δ R (2 * Real.pi * w) : ℂ)

/-- `profileReal δ R` is infinitely differentiable. -/
theorem contDiff_profileReal (δ R : ℝ) : ContDiff ℝ ∞ (profileReal δ R) := by
  unfold profileReal
  have h1 : ContDiff ℝ ∞ (fun u : ℝ ↦ cutoffL (u + R)) :=
    contDiff_cutoffL.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun u : ℝ ↦ cutoffR (u / δ)) :=
    contDiff_cutoffR.comp (contDiff_id.div_const δ)
  exact ((Real.contDiff_exp.of_le le_top).mul h1).mul h2

private lemma contDiff_smoothProfile (δ R : ℝ) : ContDiff ℝ ∞ (smoothProfile δ R) :=
  (Complex.ofRealCLM.contDiff.of_le le_top).comp
    ((contDiff_profileReal δ R).comp (contDiff_const.mul contDiff_id))

/-- Defining formula for `profileReal δ R u`. -/
theorem profileReal_eq (δ R u : ℝ) :
    profileReal δ R u = Real.exp u * cutoffL (u + R) * cutoffR (u / δ) := by rfl

/-- `profileReal δ R u` is nonnegative. -/
theorem profileReal_nonneg (δ R u : ℝ) : 0 ≤ profileReal δ R u :=
  mul_nonneg (mul_nonneg (Real.exp_nonneg u) (cutoffL_nonneg _)) (cutoffR_nonneg _)

/-- `profileReal δ R u` is bounded above by `Real.exp u`. -/
theorem profileReal_le_exp (δ R u : ℝ) : profileReal δ R u ≤ Real.exp u := by
  unfold profileReal
  calc Real.exp u * cutoffL (u + R) * cutoffR (u / δ)
      ≤ Real.exp u * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (cutoffL_le_one _) (Real.exp_nonneg u))
          (cutoffR_le_one _) (cutoffR_nonneg _) (by positivity)
    _ = Real.exp u := by ring

private lemma profileReal_eq_zero_of_le {δ R u : ℝ} (hu : u ≤ -R - 1) :
    profileReal δ R u = 0 := by
  unfold profileReal
  rw [cutoffL_eq_zero_of_le_neg_one (by linarith), mul_zero, zero_mul]

/-- `profileReal δ R u` vanishes for `u ≥ δ` (`0 < δ`). -/
theorem profileReal_eq_zero_of_ge {δ R u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    profileReal δ R u = 0 := by
  unfold profileReal
  have h1 : 1 ≤ u / δ := (one_le_div hδ).mpr hu
  rw [cutoffR_eq_zero_of_one_le h1, mul_zero]

/-- `profileReal δ R` has compact support (contained in `[-R - 1, δ]`) when `0 < δ`. -/
theorem hasCompactSupport_profileReal {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    HasCompactSupport (profileReal δ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R - 1) (b := δ))
    fun u hu ↦ by
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact hu (profileReal_eq_zero_of_le h.le)
      · exact hu (profileReal_eq_zero_of_ge hδ h.le)

private lemma hasCompactSupport_smoothProfile {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    HasCompactSupport (smoothProfile δ R) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hcomp : HasCompactSupport (fun w : ℝ ↦ profileReal δ R (2 * Real.pi * w)) :=
    (hasCompactSupport_profileReal hδ R).comp_homeomorph (Homeomorph.mulLeft₀ _ hpi)
  exact hcomp.comp_left Complex.ofReal_zero

private noncomputable def smoothProfileSchwartz {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_smoothProfile hδ R).toSchwartzMap (contDiff_smoothProfile δ R)

/-- Inverse Fourier transform of the rescaled smooth profile `w ↦ profileReal δ R (2πw)`. -/
noncomputable def phiSchwartz {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (smoothProfileSchwartz hδ R)

/-- Evaluation of `𝓕 (phiSchwartz hδ R)` at `fourierScale * u` recovers `profileReal δ R u`. -/
theorem fourier_phiSchwartz_apply {δ : ℝ} (hδ : 0 < δ) (R u : ℝ) :
    (𝓕 (phiSchwartz hδ R)) (fourierScale * u) = (profileReal δ R u : ℂ) := by
  have hinv : 𝓕 (phiSchwartz hδ R) = smoothProfileSchwartz hδ R :=
    FourierInvPair.fourier_fourierInv_eq (smoothProfileSchwartz hδ R)
  rw [hinv]
  change (profileReal δ R (2 * Real.pi * (Real.pi⁻¹ * 2⁻¹ * u)) : ℂ) = _
  congr 2
  field_simp [Real.pi_ne_zero]

private lemma abs_pow_mul_exp_le_exp_half (c : ℕ) {u : ℝ} (hu : u ≤ 1) :
    |u| ^ c * Real.exp u ≤
      ((c.factorial : ℝ) * 2 ^ c + Real.exp 1) * Real.exp ((2 : ℝ)⁻¹ * u) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · set v : ℝ := -u
    have hv : 0 ≤ v := neg_nonneg.mpr hu0
    have hexp_ge : (v / 2) ^ c / (c.factorial : ℝ) ≤ Real.exp (v / 2) :=
      Real.pow_div_factorial_le_exp (v / 2) (by positivity) c
    have hpow : v ^ c ≤ (c.factorial : ℝ) * 2 ^ c * Real.exp (v / 2) := by
      have hfac : (0 : ℝ) < c.factorial := Nat.cast_pos.mpr (Nat.factorial_pos c)
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hexp_ge
      linarith
    have habs : |u| = v := abs_of_nonpos hu0
    rw [habs]
    have hsplit : Real.exp u = Real.exp (-(v / 2)) * Real.exp (-(v / 2)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [v]
      ring
    have hcancel : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : v ^ c * Real.exp u ≤ (c.factorial : ℝ) * 2 ^ c * Real.exp (-(v / 2)) := by
      calc v ^ c * Real.exp u
          ≤ ((c.factorial : ℝ) * 2 ^ c * Real.exp (v / 2)) *
              (Real.exp (-(v / 2)) * Real.exp (-(v / 2))) := by
            rw [← hsplit]
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg u)
        _ = (c.factorial : ℝ) * 2 ^ c * (Real.exp (v / 2) * Real.exp (-(v / 2))) *
              Real.exp (-(v / 2)) := by ring
        _ = (c.factorial : ℝ) * 2 ^ c * Real.exp (-(v / 2)) := by rw [hcancel, mul_one]
    have hneg : -(v / 2) = (2 : ℝ)⁻¹ * u := by dsimp only [v]; ring
    rw [hneg] at h1
    have h2 : 0 ≤ Real.exp 1 * Real.exp ((2 : ℝ)⁻¹ * u) := by positivity
    linarith
  · rw [abs_of_pos hu0]
    have hpow : u ^ c ≤ 1 := pow_le_one₀ hu0.le hu
    have hexp_le : Real.exp u ≤ Real.exp 1 * Real.exp ((2 : ℝ)⁻¹ * u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1 : u ^ c * Real.exp u ≤ Real.exp 1 * Real.exp ((2 : ℝ)⁻¹ * u) := by
      calc u ^ c * Real.exp u ≤ 1 * Real.exp u :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg u)
        _ = Real.exp u := one_mul _
        _ ≤ Real.exp 1 * Real.exp ((2 : ℝ)⁻¹ * u) := hexp_le
    have h2 : 0 ≤ (c.factorial : ℝ) * 2 ^ c * Real.exp ((2 : ℝ)⁻¹ * u) := by positivity
    linarith

private lemma exists_uniform_bound_iteratedDeriv_phiSchwartz (c : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ (R : ℝ) (t : ℝ),
      ‖iteratedDeriv c (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖ ≤ C := by
  set M_c : ℝ := (c.factorial : ℝ) * 2 ^ c + Real.exp 1
  set C : ℝ := (2 * Real.pi)⁻¹ * (M_c * (2 * Real.exp (2⁻¹ : ℝ))) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {δ} hδ hδ1 R t ↦ ?_⟩
  rw [phiSchwartz, iteratedDeriv_fourierInv_eq c]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_le :
      ‖∫ w : ℝ, ((2 * Real.pi * I * (w : ℂ)) ^ c * smoothProfileSchwartz hδ R w) *
          Complex.exp ((2 * Real.pi * t : ℝ) * (w : ℂ) * I)‖ ≤
        ∫ w : ℝ, |2 * Real.pi * w| ^ c * profileReal δ R (2 * Real.pi * w) := by
    calc ‖∫ w : ℝ, _‖
        ≤ ∫ w : ℝ, ‖((2 * Real.pi * I * (w : ℂ)) ^ c * smoothProfileSchwartz hδ R w) *
            Complex.exp ((2 * Real.pi * t : ℝ) * (w : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, |2 * Real.pi * w| ^ c * profileReal δ R (2 * Real.pi * w) := by
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          dsimp only
          have hsm : smoothProfileSchwartz hδ R w =
              (profileReal δ R (2 * Real.pi * w) : ℂ) := rfl
          rw [hsm, norm_mul, norm_mul, norm_pow,
            show ((2 * Real.pi * t : ℝ) : ℂ) * (w : ℂ) * I =
              (((2 * Real.pi * t * w : ℝ) : ℂ) * I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (profileReal_nonneg δ R _)]
          congr 2
          rw [show 2 * (Real.pi : ℂ) * I * (w : ℂ) = (((2 * Real.pi * w : ℝ) : ℂ) * I) by
            push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
  have hsub :
      ∫ w : ℝ, |2 * Real.pi * w| ^ c * profileReal δ R (2 * Real.pi * w) =
        (2 * Real.pi)⁻¹ * ∫ u : ℝ, |u| ^ c * profileReal δ R u := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ ↦ |u| ^ c * profileReal δ R u)
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr h2pi_pos), smul_eq_mul] at h
    exact h
  have hIic :
      ∫ u : ℝ, |u| ^ c * profileReal δ R u =
        ∫ u in Iic (1 : ℝ), |u| ^ c * profileReal δ R u := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).symm
    rw [mem_Iic, not_le] at hu
    rw [profileReal_eq_zero_of_ge hδ (hδ1.trans hu.le), mul_zero]
  have hint_exp : IntegrableOn (fun u : ℝ ↦ M_c * Real.exp ((2 : ℝ)⁻¹ * u)) (Iic 1) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) 1).const_mul M_c
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ |u| ^ c * profileReal δ R u) (Iic 1) := by
    have hcont : Continuous (fun u : ℝ ↦ |u| ^ c * profileReal δ R u) :=
      (continuous_abs.pow c).mul (contDiff_profileReal δ R).continuous
    have hsupp : HasCompactSupport (fun u : ℝ ↦ |u| ^ c * profileReal δ R u) :=
      (hasCompactSupport_profileReal hδ R).mul_left
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hmono : ∫ u in Iic (1 : ℝ), |u| ^ c * profileReal δ R u ≤
      M_c * (2 * Real.exp (2⁻¹ : ℝ)) := by
    calc ∫ u in Iic (1 : ℝ), |u| ^ c * profileReal δ R u
        ≤ ∫ u in Iic (1 : ℝ), M_c * Real.exp ((2 : ℝ)⁻¹ * u) := by
          refine setIntegral_mono_on hint_lhs hint_exp measurableSet_Iic fun u hu ↦ ?_
          calc |u| ^ c * profileReal δ R u
              ≤ |u| ^ c * Real.exp u :=
                mul_le_mul_of_nonneg_left (profileReal_le_exp δ R u) (by positivity)
            _ ≤ M_c * Real.exp ((2 : ℝ)⁻¹ * u) := abs_pow_mul_exp_le_exp_half c hu
      _ = M_c * ∫ u in Iic (1 : ℝ), Real.exp ((2 : ℝ)⁻¹ * u) := integral_const_mul M_c _
      _ = M_c * (Real.exp ((2 : ℝ)⁻¹ * 1) / (2 : ℝ)⁻¹) := by
          rw [integral_exp_mul_Iic (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) 1]
      _ = M_c * (2 * Real.exp (2⁻¹ : ℝ)) := by ring_nf
  calc ‖∫ w : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * ∫ u in Iic (1 : ℝ), |u| ^ c * profileReal δ R u := by
        rw [← hIic, ← hsub]; exact hnorm_le
    _ ≤ (2 * Real.pi)⁻¹ * (M_c * (2 * Real.exp (2⁻¹ : ℝ))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ C := by dsimp only [C]; linarith

private lemma exists_uniform_bound_iteratedDeriv_phiSchwartz_le (N : ℕ) :
    ∃ C > 0, ∀ c ≤ N, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ (R : ℝ) (t : ℝ),
      ‖iteratedDeriv c (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_uniform_bound_iteratedDeriv_phiSchwartz 0
    exact ⟨C, hC, fun c hc {δ} hδ hδ1 R t ↦ by rw [Nat.le_zero.mp hc]; exact h hδ hδ1 R t⟩
  | succ N ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih
    obtain ⟨C₂, hC₂, h₂⟩ := exists_uniform_bound_iteratedDeriv_phiSchwartz (N + 1)
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun c hc {δ} hδ hδ1 R t ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hc with hlt | rfl
    · exact (h₁ c (Nat.lt_succ_iff.mp hlt) hδ hδ1 R t).trans (le_max_left _ _)
    · exact (h₂ hδ hδ1 R t).trans (le_max_right _ _)

private lemma exists_bound_iteratedDeriv_profileLeft :
    ∃ M_A > 0, ∀ j ≤ 2, ∀ r ≤ 3, ∀ (R : ℝ) {u : ℝ}, u ≤ 1 →
      |iteratedDeriv r (fun s : ℝ ↦ s ^ j * Real.exp s * cutoffL (s + R)) u| ≤
        M_A * (1 + u ^ 2) * Real.exp u := by
  obtain ⟨B₀, hB₀, hst₀⟩ := exists_bound_iteratedDeriv_smoothTransition 0
  obtain ⟨B₁, hB₁, hst₁⟩ := exists_bound_iteratedDeriv_smoothTransition 1
  obtain ⟨B₂, hB₂, hst₂⟩ := exists_bound_iteratedDeriv_smoothTransition 2
  obtain ⟨B₃, hB₃, hst₃⟩ := exists_bound_iteratedDeriv_smoothTransition 3
  set B : ℝ := max (max B₀ B₁) (max B₂ B₃)
  have hB_pos : 0 < B := lt_of_lt_of_le hB₀ ((le_max_left _ _).trans (le_max_left _ _))
  have hst : ∀ m ≤ 3, ∀ x : ℝ, |iteratedDeriv m Real.smoothTransition x| ≤ B := by
    intro m hm x
    interval_cases m
    · exact (hst₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hst₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hst₂ x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hst₃ x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpow_le : ∀ n ≤ 2, ∀ u : ℝ, |u| ^ n ≤ 1 + u ^ 2 := by
    intro n hn u
    interval_cases n
    · simp only [pow_zero, le_add_iff_nonneg_right]; positivity
    · simp only [pow_one]
      have : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs u]
    · rw [sq_abs]; linarith
  refine ⟨128 * B, by positivity, fun j hj r hr R u _ ↦ ?_⟩
  have hf1 : ContDiff ℝ ∞ (fun s : ℝ ↦ s ^ j * Real.exp s) :=
    (contDiff_id.pow j).mul (Real.contDiff_exp.of_le le_top)
  have hf2 : ContDiff ℝ ∞ (fun s : ℝ ↦ cutoffL (s + R)) :=
    contDiff_cutoffL.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_fun_mul (hf1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hf2.contDiffAt.of_le (by exact_mod_cast le_top))]
  have hcutL (k : ℕ) (hk : k ≤ 3) :
      |iteratedDeriv k (fun s : ℝ ↦ cutoffL (s + R)) u| ≤ B := by
    have heq : (fun s : ℝ ↦ cutoffL (s + R)) =
        fun s : ℝ ↦ Real.smoothTransition (s + (R + 1)) := by
      ext s; unfold cutoffL; ring_nf
    rw [heq, iteratedDeriv_comp_add_const]
    exact hst k hk (u + (R + 1))
  have hpolyExp (p : ℕ) (hp : p ≤ 3) :
      |iteratedDeriv p (fun s : ℝ ↦ s ^ j * Real.exp s) u| ≤
        16 * (1 + u ^ 2) * Real.exp u := by
    have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ s ^ j) := contDiff_id.pow j
    rw [iteratedDeriv_fun_mul (hpow_cd.contDiffAt.of_le (by exact_mod_cast le_top))
      (Real.contDiff_exp.contDiffAt.of_le le_top)]
    calc |∑ q ∈ Finset.range (p + 1),
            (p.choose q : ℝ) * iteratedDeriv q (fun s : ℝ ↦ s ^ j) u *
              iteratedDeriv (p - q) Real.exp u|
        ≤ ∑ q ∈ Finset.range (p + 1),
            |(p.choose q : ℝ) * iteratedDeriv q (fun s : ℝ ↦ s ^ j) u *
              iteratedDeriv (p - q) Real.exp u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.range (p + 1), (p.choose q : ℝ) * (2 * (1 + u ^ 2) * Real.exp u) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [iteratedDeriv_pow, iteratedDeriv_exp, abs_mul, abs_mul, abs_mul,
            Nat.abs_cast, Nat.abs_cast, abs_pow, abs_of_pos (Real.exp_pos u)]
          have hdesc : (j.descFactorial q : ℝ) ≤ 2 := by
            have hnat : j.descFactorial q ≤ 2 := by
              interval_cases j <;> rcases q with _ | _ | _ | q <;> simp [Nat.descFactorial]
            exact_mod_cast hnat
          have hpow : |u| ^ (j - q) ≤ 1 + u ^ 2 := hpow_le (j - q) (by omega) u
          have hprod : (j.descFactorial q : ℝ) * |u| ^ (j - q) ≤ 2 * (1 + u ^ 2) :=
            mul_le_mul hdesc hpow (by positivity) (by norm_num)
          have hmul : (p.choose q : ℝ) * ((j.descFactorial q : ℝ) * |u| ^ (j - q)) * Real.exp u ≤
              (p.choose q : ℝ) * (2 * (1 + u ^ 2)) * Real.exp u := by gcongr
          linarith
      _ = (∑ q ∈ Finset.range (p + 1), (p.choose q : ℝ)) * (2 * (1 + u ^ 2) * Real.exp u) := by
          rw [← Finset.sum_mul]
      _ ≤ 8 * (2 * (1 + u ^ 2) * Real.exp u) := by
          have hsum : ∑ q ∈ Finset.range (p + 1), (p.choose q : ℝ) = 2 ^ p := by
            exact_mod_cast Nat.sum_range_choose p
          rw [hsum]
          have h2p : (2 ^ p : ℝ) ≤ 8 := by interval_cases p <;> norm_num
          gcongr
      _ = 16 * (1 + u ^ 2) * Real.exp u := by ring
  calc |∑ p ∈ Finset.range (r + 1),
          (r.choose p : ℝ) * iteratedDeriv p (fun s : ℝ ↦ s ^ j * Real.exp s) u *
            iteratedDeriv (r - p) (fun s : ℝ ↦ cutoffL (s + R)) u|
      ≤ ∑ p ∈ Finset.range (r + 1),
          |(r.choose p : ℝ) * iteratedDeriv p (fun s : ℝ ↦ s ^ j * Real.exp s) u *
            iteratedDeriv (r - p) (fun s : ℝ ↦ cutoffL (s + R)) u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range (r + 1),
          (r.choose p : ℝ) * (16 * B * (1 + u ^ 2) * Real.exp u) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have h1 := hpolyExp p (hp_le.trans hr)
        have h2 := hcutL (r - p) (by omega)
        have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (r.choose p))
        linarith
    _ = (∑ p ∈ Finset.range (r + 1), (r.choose p : ℝ)) * (16 * B * (1 + u ^ 2) * Real.exp u) := by
        rw [← Finset.sum_mul]
    _ ≤ 8 * (16 * B * (1 + u ^ 2) * Real.exp u) := by
        have hsum : ∑ p ∈ Finset.range (r + 1), (r.choose p : ℝ) = 2 ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hsum]
        have h2r : (2 ^ r : ℝ) ≤ 8 := by interval_cases r <;> norm_num
        gcongr
    _ = 128 * B * (1 + u ^ 2) * Real.exp u := by ring

private lemma exists_tail_bound_phiSchwartz :
    ∃ C_tail > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ (R : ℝ) (j : ℕ), j ≤ 2 →
      ∀ {t : ℝ}, t ≠ 0 →
        ‖iteratedDeriv j (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖ ≤
          C_tail / (δ ^ 2 * |t| ^ 3) := by
  obtain ⟨M_A, hM_A, hA⟩ := exists_bound_iteratedDeriv_profileLeft
  obtain ⟨B₁, hB₁, hst₁⟩ := exists_bound_iteratedDeriv_smoothTransition 1
  obtain ⟨B₂, hB₂, hst₂⟩ := exists_bound_iteratedDeriv_smoothTransition 2
  obtain ⟨B₃, hB₃, hst₃⟩ := exists_bound_iteratedDeriv_smoothTransition 3
  set B_R : ℝ := max (max B₁ B₂) B₃
  have hBR_pos : 0 < B_R := lt_of_lt_of_le hB₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hstR : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ x : ℝ,
      |iteratedDeriv m Real.smoothTransition x| ≤ B_R := by
    intro m hm1 hm3 x
    interval_cases m
    · exact (hst₁ x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hst₂ x).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hst₃ x).trans (le_max_right _ _)
  set I_exp : ℝ := (1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * (2 * Real.exp (2⁻¹ : ℝ))
  set C_0 : ℝ := M_A * I_exp
  set C_1 : ℝ := 8 * (M_A * (2 * Real.exp 1) * B_R)
  set C_tail : ℝ := (2 * Real.pi)⁻¹ * (C_0 + C_1) + 1
  have hC_tail : 0 < C_tail := by positivity
  refine ⟨C_tail, hC_tail, fun {δ} hδ hδ1 R j hj {t} ht ↦ ?_⟩
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [phiSchwartz, iteratedDeriv_fourierInv_eq j]
  set F : ℝ → ℂ := fun w ↦ (2 * Real.pi * I * (w : ℂ)) ^ j * smoothProfileSchwartz hδ R w
  set G : ℝ → ℝ := fun u ↦ u ^ j * profileReal δ R u
  have hF_eq (w : ℝ) : F w = I ^ j * ((G (2 * Real.pi * w) : ℝ) : ℂ) := by
    dsimp only [F, G]
    have hsm : smoothProfileSchwartz hδ R w = (profileReal δ R (2 * Real.pi * w) : ℂ) := rfl
    rw [hsm]
    push_cast
    ring
  have hG_smooth : ContDiff ℝ ∞ G := (contDiff_id.pow j).mul (contDiff_profileReal δ R)
  have hF_smooth : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ (fun w : ℝ ↦ (2 * Real.pi * I * (w : ℂ)) ^ j) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top)).pow j
    exact h1.mul (contDiff_smoothProfile δ R)
  have hF_supp : HasCompactSupport F := (hasCompactSupport_smoothProfile hδ R).mul_left
  have hL : 2 * Real.pi * t ≠ 0 := mul_ne_zero h2pi_pos.ne' ht
  have hibp := norm_integral_mul_cexp_I_le 3 hF_smooth hF_supp hL
  have hdF (w : ℝ) :
      ‖iteratedDeriv 3 F w‖ = (2 * Real.pi) ^ 3 * |iteratedDeriv 3 G (2 * Real.pi * w)| := by
    have hFeq : F = fun w : ℝ ↦ I ^ j * ((G (2 * Real.pi * w) : ℝ) : ℂ) := funext hF_eq
    have hG2 : ContDiff ℝ ∞ (fun w : ℝ ↦ G (2 * Real.pi * w)) :=
      hG_smooth.comp (contDiff_const.mul contDiff_id)
    rw [hFeq, iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_comp 3 hG2 w,
      iteratedDeriv_comp_const_mul (hG_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (2 * Real.pi)]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_of_pos h2pi_pos]
  have hint_F : ∫ w : ℝ, ‖iteratedDeriv 3 F w‖ =
      (2 * Real.pi) ^ 2 * ∫ u : ℝ, |iteratedDeriv 3 G u| := by
    have h1 : ∫ w : ℝ, ‖iteratedDeriv 3 F w‖ =
        (2 * Real.pi) ^ 3 * ∫ w : ℝ, |iteratedDeriv 3 G (2 * Real.pi * w)| := by
      simp_rw [hdF]
      exact integral_const_mul _ _
    have h2 : ∫ w : ℝ, |iteratedDeriv 3 G (2 * Real.pi * w)| =
        (2 * Real.pi)⁻¹ * ∫ u : ℝ, |iteratedDeriv 3 G u| := by
      have h := Measure.integral_comp_mul_left (fun u : ℝ ↦ |iteratedDeriv 3 G u|) (2 * Real.pi)
      rw [abs_of_pos (inv_pos.mpr h2pi_pos), smul_eq_mul] at h
      exact h
    rw [h1, h2]
    field_simp [Real.pi_ne_zero]
  set A : ℝ → ℝ := fun s ↦ s ^ j * Real.exp s * cutoffL (s + R)
  set B_fn : ℝ → ℝ := fun s ↦ cutoffR (s / δ)
  have hA_smooth : ContDiff ℝ ∞ A :=
    ((contDiff_id.pow j).mul (Real.contDiff_exp.of_le le_top)).mul
      (contDiff_cutoffL.comp (contDiff_id.add contDiff_const))
  have hB_smooth : ContDiff ℝ ∞ B_fn :=
    contDiff_cutoffR.comp (contDiff_id.div_const δ)
  have hG_prod : G = fun s ↦ A s * B_fn s := by
    ext s; dsimp only [G, A, B_fn]; unfold profileReal; ring
  have hdB (m : ℕ) (u : ℝ) :
      |iteratedDeriv m B_fn u| = δ⁻¹ ^ m * |iteratedDeriv m Real.smoothTransition (1 - u / δ)| := by
    have h1 : B_fn = fun s ↦ (fun v ↦ Real.smoothTransition (1 - v)) (δ⁻¹ * s) := by
      ext s; dsimp only [B_fn]; unfold cutoffR; rw [div_eq_inv_mul]
    have hg : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.smoothTransition (1 - v)) :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
    rw [h1, iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)) δ⁻¹,
      iteratedDeriv_comp_const_sub]
    dsimp only
    rw [smul_eq_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, div_eq_inv_mul]
  have hdG_le (u : ℝ) :
      |iteratedDeriv 3 G u| ≤
        (if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) +
        (if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0) := by
    rw [hG_prod, iteratedDeriv_fun_mul (hA_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hB_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hle : |∑ m ∈ Finset.range 4,
          (Nat.choose 3 m : ℝ) * iteratedDeriv m A u * iteratedDeriv (3 - m) B_fn u| ≤
        ∑ m ∈ Finset.range 4,
          (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u| := by
      calc |∑ m ∈ Finset.range 4, _|
          ≤ ∑ m ∈ Finset.range 4,
              |(Nat.choose 3 m : ℝ) * iteratedDeriv m A u * iteratedDeriv (3 - m) B_fn u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_mul, Nat.abs_cast]
    have hsplit : ∑ m ∈ Finset.range 4,
          (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u| =
        (∑ m ∈ Finset.range 3,
          (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u|) +
        (Nat.choose 3 3 : ℝ) * |iteratedDeriv 3 A u| * |iteratedDeriv (3 - 3) B_fn u| :=
      Finset.sum_range_succ _ 3
    have hm3 : (Nat.choose 3 3 : ℝ) * |iteratedDeriv 3 A u| * |iteratedDeriv (3 - 3) B_fn u| ≤
        if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0 := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
      split_ifs with hu1
      · calc |iteratedDeriv 3 A u| * |B_fn u|
            ≤ (M_A * (1 + u ^ 2) * Real.exp u) * 1 := by
              refine mul_le_mul (hA j hj 3 le_rfl R hu1) ?_ (abs_nonneg _) (by positivity)
              rw [abs_of_nonneg (cutoffR_nonneg _)]
              exact cutoffR_le_one _
          _ = M_A * (1 + u ^ 2) * Real.exp u := mul_one _
      · have hgt : δ ≤ u := hδ1.trans (le_of_not_ge hu1)
        have hB0 : B_fn u = 0 := cutoffR_eq_zero_of_one_le ((one_le_div hδ).mpr hgt)
        rw [hB0, abs_zero, mul_zero]
    have hm012 : ∑ m ∈ Finset.range 3,
          (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u| ≤
        if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0 := by
      split_ifs with hu
      · have hu1 : u ≤ 1 := hu.2.trans hδ1
        have hpoly : (1 + u ^ 2) * Real.exp u ≤ 2 * Real.exp 1 := by
          have h1 : 1 + u ^ 2 ≤ 2 := by nlinarith [hu.1, hu1]
          have h2 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu1
          exact mul_le_mul h1 h2 (Real.exp_nonneg u) (by norm_num)
        calc ∑ m ∈ Finset.range 3,
                (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u|
            ≤ ∑ m ∈ Finset.range 3,
                (Nat.choose 3 m : ℝ) * (M_A * (2 * Real.exp 1) * B_R / δ ^ 3) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_lt : m < 3 := Finset.mem_range.mp hm
              have h1 : |iteratedDeriv m A u| ≤ M_A * (2 * Real.exp 1) :=
                (hA j hj m (by omega) R hu1).trans (by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly hM_A.le)
              have h2 : |iteratedDeriv (3 - m) B_fn u| ≤ B_R / δ ^ 3 := by
                rw [hdB (3 - m) u]
                have hinv_ge : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
                have hpow_le : δ⁻¹ ^ (3 - m) ≤ δ⁻¹ ^ 3 :=
                  pow_le_pow_right₀ hinv_ge (by omega)
                have hst_bd := hstR (3 - m) (by omega) (by omega) (1 - u / δ)
                calc δ⁻¹ ^ (3 - m) *
                      |iteratedDeriv (3 - m) Real.smoothTransition (1 - u / δ)|
                    ≤ δ⁻¹ ^ 3 * B_R := mul_le_mul hpow_le hst_bd (abs_nonneg _) (by positivity)
                  _ = B_R * δ⁻¹ ^ 3 := mul_comm _ _
                  _ = B_R / δ ^ 3 := by rw [inv_pow, div_eq_mul_inv]
              have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Nat.choose 3 m))
              calc (Nat.choose 3 m : ℝ) * |iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u|
                  = (Nat.choose 3 m : ℝ) *
                      (|iteratedDeriv m A u| * |iteratedDeriv (3 - m) B_fn u|) :=
                    mul_assoc _ _ _
                _ ≤ (Nat.choose 3 m : ℝ) * (M_A * (2 * Real.exp 1) * (B_R / δ ^ 3)) := hmul
                _ = (Nat.choose 3 m : ℝ) * (M_A * (2 * Real.exp 1) * B_R / δ ^ 3) := by ring
          _ = (∑ m ∈ Finset.range 3, (Nat.choose 3 m : ℝ)) *
                (M_A * (2 * Real.exp 1) * B_R / δ ^ 3) := by rw [← Finset.sum_mul]
          _ ≤ 8 * (M_A * (2 * Real.exp 1) * B_R / δ ^ 3) := by
              have hsum : ∑ m ∈ Finset.range 3, (Nat.choose 3 m : ℝ) = 7 := by
                simp [Finset.sum_range_succ]; norm_num
              rw [hsum]; gcongr; norm_num
          _ = C_1 / δ ^ 3 := by dsimp only [C_1]; ring
      · refine le_of_eq (Finset.sum_eq_zero fun m hm ↦ ?_)
        have hm_lt : m < 3 := Finset.mem_range.mp hm
        have hnot : 1 - u / δ ∉ Icc (0 : ℝ) 1 := by
          intro hmem
          apply hu
          rw [mem_Icc] at hmem ⊢
          constructor
          · have h0 : 0 ≤ u / δ := by linarith [hmem.2]
            exact ((div_nonneg_iff.mp h0).resolve_right (fun h ↦ not_lt_of_ge h.2 hδ)).1
          · exact (div_le_one hδ).mp (by linarith [hmem.1])
        have h0 : |iteratedDeriv (3 - m) B_fn u| = 0 := by
          rw [hdB (3 - m) u,
            iteratedDeriv_smoothTransition_eq_zero_of_notMem_Icc (by omega) hnot,
            abs_zero, mul_zero]
        rw [h0, mul_zero]
    exact hle.trans (by linarith [hsplit, hm3, hm012])
  have hint_G : Integrable (fun u : ℝ ↦ |iteratedDeriv 3 G u|) :=
    ((hG_smooth.continuous_iteratedDeriv 3
      (WithTop.coe_le_coe.mpr le_top)).abs).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv 3 ((hasCompactSupport_profileReal hδ R).mul_left)).abs
  have hint_piece1 :
      Integrable (fun u : ℝ ↦ if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) := by
    have hdom_on : IntegrableOn (fun u : ℝ ↦
        M_A * ((2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u)) (Iic 1) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) 1).const_mul _
    have hdom : Integrable (fun u : ℝ ↦
        (Iic (1 : ℝ)).indicator (fun u ↦ M_A * ((2 * 4 + Real.exp 1) + (1 + Real.exp 1)) *
          Real.exp ((2 : ℝ)⁻¹ * u)) u) :=
      hdom_on.integrable_indicator measurableSet_Iic
    have heq : (fun u : ℝ ↦ if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) =
        (Iic (1 : ℝ)).indicator (fun u ↦ M_A * (1 + u ^ 2) * Real.exp u) := by
      ext u; simp [Set.indicator]
    rw [heq]
    refine hdom.mono' ?_ (.of_forall fun u ↦ ?_)
    · exact (show Continuous fun u : ℝ ↦ M_A * (1 + u ^ 2) * Real.exp u by
        fun_prop).aestronglyMeasurable.indicator measurableSet_Iic
    · rw [Real.norm_eq_abs]
      by_cases hu : u ≤ 1
      · simp only [Set.indicator_of_mem (mem_Iic.mpr hu)]
        rw [abs_of_nonneg (by positivity)]
        have h0 := abs_pow_mul_exp_le_exp_half 0 hu
        have h2 := abs_pow_mul_exp_le_exp_half 2 hu
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
          sq_abs, Nat.factorial_two, Nat.cast_ofNat] at h0 h2
        have hsum : (1 + u ^ 2) * Real.exp u ≤
            ((2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u) := by
          have : (1 + u ^ 2) * Real.exp u = Real.exp u + u ^ 2 * Real.exp u := by ring
          rw [this]; linarith
        calc M_A * (1 + u ^ 2) * Real.exp u
            = M_A * ((1 + u ^ 2) * Real.exp u) := mul_assoc _ _ _
          _ ≤ M_A * (((2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u)) :=
              mul_le_mul_of_nonneg_left hsum hM_A.le
          _ = _ := by ring
      · simp [Set.indicator_of_notMem (show u ∉ Iic (1 : ℝ) from hu)]
  have hint_piece2 : Integrable (fun u : ℝ ↦ if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0) := by
    have heq : (fun u : ℝ ↦ if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0) =
        (Icc (0 : ℝ) δ).indicator (fun _ ↦ C_1 / δ ^ 3) := by
      ext u; simp [Set.indicator]
    rw [heq]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hI1 : ∫ u : ℝ, (if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) ≤ C_0 := by
    have heq : (fun u : ℝ ↦ if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) =
        (Iic (1 : ℝ)).indicator (fun u ↦ M_A * (1 + u ^ 2) * Real.exp u) := by
      ext u; simp [Set.indicator]
    rw [heq, integral_indicator measurableSet_Iic]
    have hdom_on : IntegrableOn (fun u : ℝ ↦
        M_A * (1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u)) (Iic 1) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) 1).const_mul _
    have hlhs_on : IntegrableOn (fun u : ℝ ↦ M_A * (1 + u ^ 2) * Real.exp u) (Iic 1) := by
      rw [← integrable_indicator_iff measurableSet_Iic]
      exact heq ▸ hint_piece1
    calc ∫ u in Iic (1 : ℝ), M_A * (1 + u ^ 2) * Real.exp u
        ≤ ∫ u in Iic (1 : ℝ),
            M_A * (1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u) := by
          refine setIntegral_mono_on hlhs_on hdom_on measurableSet_Iic fun u hu ↦ ?_
          have h0 := abs_pow_mul_exp_le_exp_half 0 hu
          have h2 := abs_pow_mul_exp_le_exp_half 2 hu
          simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
            sq_abs, Nat.factorial_two, Nat.cast_ofNat] at h0 h2
          have hpos : 0 ≤ Real.exp ((2 : ℝ)⁻¹ * u) := Real.exp_nonneg _
          have hsum : (1 + u ^ 2) * Real.exp u ≤
              (1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) * Real.exp ((2 : ℝ)⁻¹ * u) := by
            have : (1 + u ^ 2) * Real.exp u = Real.exp u + u ^ 2 * Real.exp u := by ring
            rw [this]; linarith
          calc M_A * (1 + u ^ 2) * Real.exp u
              = M_A * ((1 + u ^ 2) * Real.exp u) := mul_assoc _ _ _
            _ ≤ M_A * ((1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) *
                  Real.exp ((2 : ℝ)⁻¹ * u)) := mul_le_mul_of_nonneg_left hsum hM_A.le
            _ = _ := by ring
      _ = M_A * (1 + (2 * 4 + Real.exp 1) + (1 + Real.exp 1)) *
            ∫ u in Iic (1 : ℝ), Real.exp ((2 : ℝ)⁻¹ * u) := integral_const_mul _ _
      _ = C_0 := by
          rw [integral_exp_mul_Iic (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) 1]
          dsimp only [C_0, I_exp]; ring
  have hI2 : ∫ u : ℝ, (if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0) = C_1 / δ ^ 2 := by
    have heq : (fun u : ℝ ↦ if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0) =
        (Icc (0 : ℝ) δ).indicator (fun _ ↦ C_1 / δ ^ 3) := by
      ext u; simp [Set.indicator]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le, smul_eq_mul]
    field_simp [hδ.ne']
  have hIntG : ∫ u : ℝ, |iteratedDeriv 3 G u| ≤ (C_0 + C_1) / δ ^ 2 := by
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    have hC0_le : C_0 ≤ C_0 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show 0 ≤ C_0 by positivity]
    calc ∫ u : ℝ, |iteratedDeriv 3 G u|
        ≤ ∫ u : ℝ, ((if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) +
            (if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0)) :=
          integral_mono hint_G (hint_piece1.add hint_piece2) hdG_le
      _ = (∫ u : ℝ, if u ≤ 1 then M_A * (1 + u ^ 2) * Real.exp u else 0) +
            ∫ u : ℝ, if u ∈ Icc (0 : ℝ) δ then C_1 / δ ^ 3 else 0 :=
          integral_add hint_piece1 hint_piece2
      _ ≤ C_0 + C_1 / δ ^ 2 := add_le_add hI1 hI2.le
      _ ≤ C_0 / δ ^ 2 + C_1 / δ ^ 2 := by linarith
      _ = (C_0 + C_1) / δ ^ 2 := by ring
  calc ‖∫ w : ℝ, F w * Complex.exp ((2 * Real.pi * t : ℝ) * (w : ℂ) * I)‖
      ≤ |2 * Real.pi * t|⁻¹ ^ 3 * ∫ w : ℝ, ‖iteratedDeriv 3 F w‖ := hibp
    _ = |2 * Real.pi * t|⁻¹ ^ 3 * ((2 * Real.pi) ^ 2 * ∫ u : ℝ, |iteratedDeriv 3 G u|) := by
        rw [hint_F]
    _ = (2 * Real.pi)⁻¹ * |t|⁻¹ ^ 3 * ∫ u : ℝ, |iteratedDeriv 3 G u| := by
        rw [abs_mul, abs_of_pos h2pi_pos, mul_inv, mul_pow]
        field_simp [Real.pi_ne_zero, abs_ne_zero.mpr ht]
    _ ≤ (2 * Real.pi)⁻¹ * |t|⁻¹ ^ 3 * ((C_0 + C_1) / δ ^ 2) := by
        gcongr
    _ = ((2 * Real.pi)⁻¹ * (C_0 + C_1)) / (δ ^ 2 * |t| ^ 3) := by
        rw [inv_pow]; field_simp [hδ.ne', abs_ne_zero.mpr ht]
    _ ≤ C_tail / (δ ^ 2 * |t| ^ 3) := by
        gcongr
        dsimp only [C_tail]; linarith

/-! ### Part 3: Bandlimited Truncation, Lorentz Tail Bound, and Contour IBP Bound -/

private noncomputable def psiTruncFun {δ : ℝ} (hδ : 0 < δ) (R T t : ℝ) : ℂ :=
  (bumpChi (t / T) : ℂ) * phiSchwartz hδ R t

private lemma contDiff_psiTruncFun {δ : ℝ} (hδ : 0 < δ) (R T : ℝ) :
    ContDiff ℝ ∞ (psiTruncFun hδ R T) :=
  ((Complex.ofRealCLM.contDiff.of_le le_top).comp
    (contDiff_bumpChi.comp (contDiff_id.div_const T))).mul
    ((phiSchwartz hδ R).smooth ⊤)

private lemma hasCompactSupport_psiTruncFun {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (psiTruncFun hδ R T) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * T)) (b := 2 * T))
    fun t ht ↦ ?_
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have habs : 2 ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (by simp [psiTruncFun, bumpChi_eq_zero_of_two_le_abs habs])

/-- Smooth bandlimited truncation of `phiSchwartz hδ R` supported in `[-2T, 2T]`. -/
noncomputable def psiTrunc {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {T : ℝ} (hT : 0 < T) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_psiTruncFun hδ R hT).toSchwartzMap (contDiff_psiTruncFun hδ R T)

/-- `psiTrunc hδ R hT` has compact support. -/
theorem hasCompactSupport_psiTrunc {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (psiTrunc hδ R hT) :=
  hasCompactSupport_psiTruncFun hδ R hT

/-- High-frequency remainder `phiSchwartz hδ R - psiTrunc hδ R hT`. -/
noncomputable def errSchwartz {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {T : ℝ} (hT : 0 < T) : 𝓢(ℝ, ℂ) :=
  phiSchwartz hδ R - psiTrunc hδ R hT

/-- Decomposition `phiSchwartz = psiTrunc + errSchwartz`. -/
theorem phiSchwartz_eq_psiTrunc_add_errSchwartz {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {T : ℝ} (hT : 0 < T) :
    phiSchwartz hδ R = psiTrunc hδ R hT + errSchwartz hδ R hT := by
  dsimp only [errSchwartz]; abel

private lemma inv_abs_cube_ae_eq_indicator {T : ℝ} (hT : 0 < T) :
    (fun t : ℝ ↦ if T ≤ |t| then |t|⁻¹ ^ 3 else (0 : ℝ)) =ᵐ[volume]
      (Iio (-T) ∪ Ioi T).indicator (fun t : ℝ ↦ |t|⁻¹ ^ 3) := by
  have hne : ({-T, T} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.toFinite {-T, T}).measure_zero volume
  filter_upwards [hne] with t ht
  have ht1 : t ≠ -T := fun h ↦ ht (by simp [h])
  have ht2 : t ≠ T := fun h ↦ ht (by simp [h])
  by_cases hge : T ≤ |t|
  · have hgt : T < |t| := lt_of_le_of_ne hge fun h ↦ by
      rcases eq_or_eq_neg_of_abs_eq h.symm with rfl | rfl
      · exact ht2 rfl
      · exact ht1 rfl
    have hmem : t ∈ Iio (-T) ∪ Ioi T := by
      rcases lt_abs.mp hgt with h | h
      · exact Or.inr h
      · exact Or.inl (show t < -T by linarith)
    simp [hge, Set.indicator_of_mem hmem]
  · have hnot : t ∉ Iio (-T) ∪ Ioi T := by
      rintro (h | h)
      · rw [mem_Iio] at h
        exact hge (by rw [abs_of_neg (by linarith)]; linarith)
      · rw [mem_Ioi] at h
        exact hge (by rw [abs_of_pos (by linarith)]; linarith)
    simp [hge, Set.indicator_of_notMem hnot]

private lemma integrableOn_inv_abs_cube_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ |t|⁻¹ ^ 3) (Ioi T) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := lt_trans hT ht
  dsimp only
  rw [abs_of_pos ht0, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, inv_pow]

private lemma integrableOn_inv_abs_cube_Iio {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ |t|⁻¹ ^ 3) (Iio (-T)) := by
  rw [← integrable_indicator_iff measurableSet_Iio]
  refine ((integrableOn_inv_abs_cube_Ioi hT).integrable_indicator
    measurableSet_Ioi).comp_neg.congr (.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Iio (-T)
  · have hnt : -t ∈ Ioi T := by rw [mem_Iio] at ht; rw [mem_Ioi]; linarith
    simp [Set.indicator_of_mem ht, Set.indicator_of_mem hnt]
  · have hnt : -t ∉ Ioi T := by rw [mem_Iio] at ht; rw [mem_Ioi]; linarith
    simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]

private lemma integrable_inv_abs_cube_of_ge {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ if T ≤ |t| then |t|⁻¹ ^ 3 else (0 : ℝ)) := by
  have hunion : IntegrableOn (fun t : ℝ ↦ |t|⁻¹ ^ 3) (Iio (-T) ∪ Ioi T) :=
    (integrableOn_inv_abs_cube_Iio hT).union (integrableOn_inv_abs_cube_Ioi hT)
  have hint_ind : Integrable ((Iio (-T) ∪ Ioi T).indicator (fun t : ℝ ↦ |t|⁻¹ ^ 3)) :=
    hunion.integrable_indicator (measurableSet_Iio.union measurableSet_Ioi)
  exact hint_ind.congr (inv_abs_cube_ae_eq_indicator hT).symm

private lemma integral_inv_abs_cube_of_ge {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ, (if T ≤ |t| then |t|⁻¹ ^ 3 else (0 : ℝ)) = T⁻¹ ^ 2 := by
  have hIoi : ∫ t in Ioi T, t ^ (-3 : ℝ) = (2 : ℝ)⁻¹ * T⁻¹ ^ 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT]
    have h1 : (-3 : ℝ) + 1 = -(2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hT.le, Real.rpow_two, inv_pow]
    ring
  have hIoi_eq : ∫ t in Ioi T, |t|⁻¹ ^ 3 = (2 : ℝ)⁻¹ * T⁻¹ ^ 2 := by
    rw [← hIoi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans hT ht
    rw [abs_of_pos ht0, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow]
  have hIio_eq : ∫ t in Iio (-T), |t|⁻¹ ^ 3 = (2 : ℝ)⁻¹ * T⁻¹ ^ 2 := by
    have hneg := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (Ioi T).indicator (fun s ↦ |s|⁻¹ ^ 3) t) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← integral_indicator measurableSet_Iio, ← hIoi_eq, ← integral_indicator measurableSet_Ioi,
      ← hneg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Iio (-T)
    · have hnt : -t ∈ Ioi T := by rw [mem_Iio] at ht; rw [mem_Ioi]; linarith
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem hnt]
    · have hnt : -t ∉ Ioi T := by rw [mem_Iio] at ht; rw [mem_Ioi]; linarith
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]
  have hdisj : Disjoint (Iio (-T)) (Ioi T) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    rw [mem_Iio] at h1; rw [mem_Ioi] at h2; linarith
  rw [integral_congr_ae (inv_abs_cube_ae_eq_indicator hT),
    integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
    setIntegral_union hdisj measurableSet_Ioi (integrableOn_inv_abs_cube_Iio hT)
      (integrableOn_inv_abs_cube_Ioi hT), hIio_eq, hIoi_eq]
  ring

/-- Uniform Lorentz-type bound on `𝓕 (errSchwartz hδ R hT)` for `δ ∈ (0, 1]`, `R : ℝ`, `T ≥ 1`. -/
theorem exists_errSchwartz_lorentz_bound :
    ∃ C_E > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ (R : ℝ) {T : ℝ} (hT : 1 ≤ T) (v : ℝ),
      ‖(𝓕 (errSchwartz hδ R (lt_of_lt_of_le zero_lt_one hT))) v‖ ≤
        (C_E / (δ ^ 2 * T ^ 2)) * (1 + v ^ 2)⁻¹ := by
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_tail_bound_phiSchwartz
  obtain ⟨B_χ, hB_χ, hχ⟩ := exists_bound_iteratedDeriv_bumpChi_le 2
  set C_2 : ℝ := (1 + 2 * B_χ + B_χ) * C_tail
  set C_E : ℝ := C_tail + (2 * Real.pi)⁻¹ ^ 2 * C_2
  have hC_E : 0 < C_E := by positivity
  refine ⟨C_E, hC_E, fun {δ} hδ hδ1 R {T} hT v ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  set E : 𝓢(ℝ, ℂ) := errSchwartz hδ R hT_pos
  have hE_eq (t : ℝ) : E t = (1 - (bumpChi (t / T) : ℂ)) * phiSchwartz hδ R t := by
    change phiSchwartz hδ R t - (bumpChi (t / T) : ℂ) * phiSchwartz hδ R t = _
    ring
  have hE_zero_on : ∀ t : ℝ, |t| < T → E =ᶠ[𝓝 t] 0 := by
    intro t ht
    have hmem : Ioo (-T) T ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2])
    filter_upwards [hmem] with u hu
    have habs : |u / T| ≤ 1 := by
      rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
      exact (abs_lt.mpr hu).le
    rw [hE_eq u, bumpChi_eq_one_of_abs_le_one habs]
    simp
  have hnorm0 (t : ℝ) :
      ‖E t‖ ≤ if T ≤ |t| then (C_tail / δ ^ 2) * |t|⁻¹ ^ 3 else 0 := by
    split_ifs with ht
    · have ht_ne : t ≠ 0 := by
        intro h0; rw [h0, abs_zero] at ht; linarith
      rw [hE_eq t, norm_mul]
      have h1 : ‖(1 : ℂ) - (bumpChi (t / T) : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - (bumpChi (t / T) : ℂ) = ((1 - bumpChi (t / T) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (bumpChi_le_one _))]
        linarith [bumpChi_nonneg (t / T)]
      have h2 := htail hδ hδ1 R 0 (by omega) ht_ne
      rw [iteratedDeriv_zero] at h2
      calc ‖(1 : ℂ) - (bumpChi (t / T) : ℂ)‖ * ‖phiSchwartz hδ R t‖
          ≤ 1 * (C_tail / (δ ^ 2 * |t| ^ 3)) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = (C_tail / δ ^ 2) * |t|⁻¹ ^ 3 := by rw [one_mul, inv_pow]; ring
    · have h0 := (hE_zero_on t (lt_of_not_ge ht)).self_of_nhds
      rw [h0, Pi.zero_apply, norm_zero]
  have hnorm2 (t : ℝ) :
      ‖iteratedDeriv 2 (fun u : ℝ ↦ E u) t‖ ≤
        if T ≤ |t| then (C_2 / δ ^ 2) * |t|⁻¹ ^ 3 else 0 := by
    split_ifs with ht
    · have ht_ne : t ≠ 0 := by
        intro h0; rw [h0, abs_zero] at ht; linarith
      set W : ℝ → ℂ := fun u ↦ (1 - bumpChi (u / T) : ℂ)
      have hW_smooth : ContDiff ℝ ∞ W :=
        contDiff_const.sub ((Complex.ofRealCLM.contDiff.of_le le_top).comp
          (contDiff_bumpChi.comp (contDiff_id.div_const T)))
      have hφ_smooth : ContDiff ℝ ∞ (fun u : ℝ ↦ (phiSchwartz hδ R) u) :=
        (phiSchwartz hδ R).smooth ⊤
      have hE_fn : (fun u : ℝ ↦ E u) = fun u ↦ W u * phiSchwartz hδ R u := funext hE_eq
      rw [hE_fn, iteratedDeriv_fun_mul (hW_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hφ_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hdW (m : ℕ) (hm : m ≤ 2) :
          ‖iteratedDeriv m W t‖ ≤ if m = 0 then 1 else B_χ := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [↓reduceIte, iteratedDeriv_zero, W]
          rw [show (1 : ℂ) - (bumpChi (t / T) : ℂ) = ((1 - bumpChi (t / T) : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (bumpChi_le_one _))]
          linarith [bumpChi_nonneg (t / T)]
        · simp only [hm0, ↓reduceIte, W]
          have h1 : iteratedDeriv m (fun u : ℝ ↦ (1 : ℂ) - (bumpChi (u / T) : ℂ)) t =
              -iteratedDeriv m (fun u : ℝ ↦ (bumpChi (u / T) : ℂ)) t := by
            rw [iteratedDeriv_const_sub (Nat.pos_of_ne_zero hm0), iteratedDeriv_neg]
          have hbc : ContDiff ℝ ∞ (fun u : ℝ ↦ bumpChi (u / T)) :=
            contDiff_bumpChi.comp (contDiff_id.div_const T)
          rw [h1, norm_neg, iteratedDeriv_ofReal_comp m hbc t,
            Complex.norm_real, Real.norm_eq_abs]
          have hdiv : (fun u : ℝ ↦ bumpChi (u / T)) = fun u : ℝ ↦ bumpChi (T⁻¹ * u) := by
            ext u; rw [div_eq_inv_mul]
          rw [hdiv, iteratedDeriv_comp_const_mul
            (contDiff_bumpChi.of_le (by exact_mod_cast le_top)) T⁻¹,
            abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hT_pos)]
          have hTinv : T⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hT)
          calc T⁻¹ ^ m * |iteratedDeriv m bumpChi (T⁻¹ * t)|
              ≤ 1 * B_χ := mul_le_mul hTinv (hχ m hm _) (abs_nonneg _) zero_le_one
            _ = B_χ := one_mul _
      calc ‖∑ m ∈ Finset.range 3,
              (Nat.choose 2 m : ℂ) * iteratedDeriv m W t *
                iteratedDeriv (2 - m) (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖
          ≤ ∑ m ∈ Finset.range 3,
              ‖(Nat.choose 2 m : ℂ) * iteratedDeriv m W t *
                iteratedDeriv (2 - m) (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range 3,
              (Nat.choose 2 m : ℝ) * (if m = 0 then 1 else B_χ) *
                (C_tail / (δ ^ 2 * |t| ^ 3)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_le : m ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have h1 := hdW m hm_le
            have h2 := htail hδ hδ1 R (2 - m) (by omega) ht_ne
            have h12 : ‖iteratedDeriv m W t‖ *
                ‖iteratedDeriv (2 - m) (fun u : ℝ ↦ (phiSchwartz hδ R) u) t‖ ≤
                (if m = 0 then 1 else B_χ) * (C_tail / (δ ^ 2 * |t| ^ 3)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by split_ifs <;> positivity)
            have hmul := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (Nat.choose 2 m))
            linarith
        _ = (C_2 / δ ^ 2) * |t|⁻¹ ^ 3 := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.choose, Nat.cast_one, ↓reduceIte, one_ne_zero, show (2 : ℕ) ≠ 0 by decide]
            dsimp only [C_2]
            rw [inv_pow]
            ring
    · have h0 := (hE_zero_on t (lt_of_not_ge ht)).iteratedDeriv_eq 2
      have hz : iteratedDeriv 2 (0 : ℝ → ℂ) t = 0 := by simp
      rw [h0, hz, norm_zero]
  have hint_abs := integrable_inv_abs_cube_of_ge hT_pos
  have hI0 : ∫ t : ℝ, ‖E t‖ ≤ C_tail / (δ ^ 2 * T ^ 2) := by
    have hmul (t : ℝ) : (if T ≤ |t| then (C_tail / δ ^ 2) * |t|⁻¹ ^ 3 else 0) =
        (C_tail / δ ^ 2) * (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) := by
      split_ifs <;> ring
    calc ∫ t : ℝ, ‖E t‖
        ≤ ∫ t : ℝ, (C_tail / δ ^ 2) * (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) :=
          integral_mono E.integrable.norm (hint_abs.const_mul _) fun t ↦ by
            rw [← hmul t]; exact hnorm0 t
      _ = (C_tail / δ ^ 2) * ∫ t : ℝ, (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) :=
          integral_const_mul _ _
      _ = (C_tail / δ ^ 2) * T⁻¹ ^ 2 := by rw [integral_inv_abs_cube_of_ge hT_pos]
      _ = C_tail / (δ ^ 2 * T ^ 2) := by rw [inv_pow]; ring
  have hI2 : ∫ t : ℝ, ‖iteratedDeriv 2 (fun u : ℝ ↦ E u) t‖ ≤ C_2 / (δ ^ 2 * T ^ 2) := by
    have hint_d2 : Integrable fun t : ℝ ↦ ‖iteratedDeriv 2 (fun u : ℝ ↦ E u) t‖ := by
      have h1 : Integrable (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E)) :=
        SchwartzMap.integrable _
      have heq : (fun t : ℝ ↦ ‖(LineDeriv.lineDerivOp (1 : ℝ)
            (LineDeriv.lineDerivOp (1 : ℝ) E)) t‖) =
          fun t : ℝ ↦ ‖iteratedDeriv 2 (fun u : ℝ ↦ E u) t‖ := by
        ext t
        have hd1 (f : 𝓢(ℝ, ℂ)) (x : ℝ) : LineDeriv.lineDerivOp (1 : ℝ) f x = deriv f x := by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
            f.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
          simp
        have hf1 : (LineDeriv.lineDerivOp (1 : ℝ) E : ℝ → ℂ) = deriv E := funext (hd1 E)
        rw [hd1, hf1, iteratedDeriv_succ, iteratedDeriv_one]
      exact heq ▸ h1.norm
    have hmul (t : ℝ) : (if T ≤ |t| then (C_2 / δ ^ 2) * |t|⁻¹ ^ 3 else 0) =
        (C_2 / δ ^ 2) * (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) := by
      split_ifs <;> ring
    calc ∫ t : ℝ, ‖iteratedDeriv 2 (fun u : ℝ ↦ E u) t‖
        ≤ ∫ t : ℝ, (C_2 / δ ^ 2) * (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) :=
          integral_mono hint_d2 (hint_abs.const_mul _) fun t ↦ by
            rw [← hmul t]; exact hnorm2 t
      _ = (C_2 / δ ^ 2) * ∫ t : ℝ, (if T ≤ |t| then |t|⁻¹ ^ 3 else 0) :=
          integral_const_mul _ _
      _ = (C_2 / δ ^ 2) * T⁻¹ ^ 2 := by rw [integral_inv_abs_cube_of_ge hT_pos]
      _ = C_2 / (δ ^ 2 * T ^ 2) := by rw [inv_pow]; ring
  have hbd := norm_fourier_mul_one_add_sq_le E v
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + v ^ 2), mul_comm]
  calc (1 + v ^ 2) * ‖(𝓕 E) v‖
      ≤ (∫ t : ℝ, ‖E t‖) +
          (2 * Real.pi)⁻¹ ^ 2 * ∫ t : ℝ, ‖iteratedDeriv 2 (fun u ↦ E u) t‖ := hbd
    _ ≤ C_tail / (δ ^ 2 * T ^ 2) + (2 * Real.pi)⁻¹ ^ 2 * (C_2 / (δ ^ 2 * T ^ 2)) := by
        gcongr
    _ = C_E / (δ ^ 2 * T ^ 2) := by dsimp only [C_E]; ring

private lemma exists_uniform_bound_zetaLogDerivReg_le (N : ℕ) :
    ∃ C > 0, ∀ a ≤ N, ∀ t : ℝ,
      ‖iteratedDeriv a (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) t‖ ≤
        C * (Real.log (|t| + 3)) ^ (9 * N + 9) := by
  induction N with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_bound_iteratedDeriv_zetaLogDerivReg_line 0
    exact ⟨C, hC, fun a ha t ↦ by rw [Nat.le_zero.mp ha]; exact h t⟩
  | succ N ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih
    obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_iteratedDeriv_zetaLogDerivReg_line (N + 1)
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun a ha t ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
    rcases Nat.lt_or_eq_of_le ha with hlt | rfl
    · have hlog1 : 1 ≤ Real.log (|t| + 3) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1)
          (by linarith [Real.exp_one_lt_d9, abs_nonneg t])
      have hpow : (Real.log (|t| + 3)) ^ (9 * N + 9) ≤
          (Real.log (|t| + 3)) ^ (9 * (N + 1) + 9) :=
        pow_le_pow_right₀ hlog1 (by omega)
      calc ‖iteratedDeriv a (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) t‖
          ≤ C₁ * (Real.log (|t| + 3)) ^ (9 * N + 9) := h₁ a (Nat.lt_succ_iff.mp hlt) t
        _ ≤ max C₁ C₂ * (Real.log (|t| + 3)) ^ (9 * (N + 1) + 9) :=
            mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
    · exact (h₂ t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- `K`-fold integration by parts bound for the oscillatory contour integral on `psiTrunc`. -/
theorem exists_contour_integral_bound (K : ℕ) :
    ∃ C_K > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 → ∀ (R : ℝ) {T : ℝ} (hT : 1 ≤ T)
      {z : ℝ}, 1 < z →
        ‖∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) *
            psiTrunc hδ R (lt_of_lt_of_le zero_lt_one hT) t * (z : ℂ) ^ ((t : ℂ) * I)‖ ≤
          C_K * T * (Real.log (2 * T + 3)) ^ (9 * K + 9) / (Real.log z) ^ K := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_uniform_bound_zetaLogDerivReg_le K
  obtain ⟨B_χ, hB_χ, hχ⟩ := exists_bound_iteratedDeriv_bumpChi_le K
  obtain ⟨C_φ, hC_φ, hφ⟩ := exists_uniform_bound_iteratedDeriv_phiSchwartz_le K
  set M_K : ℝ := (2 ^ K : ℝ) * (2 ^ K : ℝ) * C_G * B_χ * C_φ
  set C_K : ℝ := 4 * M_K
  have hC_K : 0 < C_K := by positivity
  refine ⟨C_K, hC_K, fun {δ} hδ hδ1 R {T} hT {z} hz ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hz_pos : 0 < z := lt_trans zero_lt_one hz
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  set G_line : ℝ → ℂ := fun t ↦ zetaLogDerivReg (1 + (t : ℂ) * I)
  set B_scaled : ℝ → ℂ := fun t ↦ (bumpChi (t / T) : ℂ)
  set F : ℝ → ℂ := fun t ↦ G_line t * psiTrunc hδ R hT_pos t
  have hF_smooth : ContDiff ℝ ∞ F :=
    contDiff_zetaLogDerivReg_line.mul (contDiff_psiTruncFun hδ R T)
  have hF_supp : HasCompactSupport F := (hasCompactSupport_psiTruncFun hδ R hT_pos).mul_left
  have hexp_eq (t : ℝ) :
      (z : ℂ) ^ ((t : ℂ) * I) = Complex.exp ((Real.log z : ℂ) * (t : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz_pos.ne'),
      ← Complex.ofReal_log hz_pos.le]
    congr 1; ring
  have hInt_eq :
      ∫ t : ℝ, G_line t * psiTrunc hδ R hT_pos t * (z : ℂ) ^ ((t : ℂ) * I) =
        ∫ t : ℝ, F t * Complex.exp ((Real.log z : ℂ) * (t : ℂ) * I) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [F]; rw [hexp_eq t]
  rw [hInt_eq]
  have hibp := norm_integral_mul_cexp_I_le K hF_smooth hF_supp hlogz_pos.ne'
  rw [abs_of_pos hlogz_pos] at hibp
  have hB_smooth : ContDiff ℝ ∞ B_scaled :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp
      (contDiff_bumpChi.comp (contDiff_id.div_const T))
  have hφ_smooth : ContDiff ℝ ∞ (fun u : ℝ ↦ (phiSchwartz hδ R) u) :=
    (phiSchwartz hδ R).smooth ⊤
  have hlog2T_nn : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  have hderiv_bd (t : ℝ) (ht : |t| ≤ 2 * T) :
      ‖iteratedDeriv K F t‖ ≤ M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9) := by
    have hF_eq : F = fun u ↦ G_line u * (B_scaled u * phiSchwartz hδ R u) := rfl
    rw [hF_eq, iteratedDeriv_fun_mul
      (contDiff_zetaLogDerivReg_line.contDiffAt.of_le (by exact_mod_cast le_top))
      ((hB_smooth.mul hφ_smooth).contDiffAt.of_le (by exact_mod_cast le_top))]
    have hBφ (r : ℕ) (hr : r ≤ K) :
        ‖iteratedDeriv r (fun u ↦ B_scaled u * phiSchwartz hδ R u) t‖ ≤
          (2 ^ K : ℝ) * B_χ * C_φ := by
      rw [iteratedDeriv_fun_mul (hB_smooth.contDiffAt.of_le (by exact_mod_cast le_top))
        (hφ_smooth.contDiffAt.of_le (by exact_mod_cast le_top))]
      calc ‖∑ b ∈ Finset.range (r + 1),
              (r.choose b : ℂ) * iteratedDeriv b B_scaled t *
                iteratedDeriv (r - b) (fun u ↦ phiSchwartz hδ R u) t‖
          ≤ ∑ b ∈ Finset.range (r + 1),
              ‖(r.choose b : ℂ) * iteratedDeriv b B_scaled t *
                iteratedDeriv (r - b) (fun u ↦ phiSchwartz hδ R u) t‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ Finset.range (r + 1), (r.choose b : ℝ) * (B_χ * C_φ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb_le : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have h1 : ‖iteratedDeriv b B_scaled t‖ ≤ B_χ := by
              dsimp only [B_scaled]
              have hbc : ContDiff ℝ ∞ (fun u : ℝ ↦ bumpChi (u / T)) :=
                contDiff_bumpChi.comp (contDiff_id.div_const T)
              rw [iteratedDeriv_ofReal_comp b hbc t, Complex.norm_real, Real.norm_eq_abs]
              have hdiv : (fun u : ℝ ↦ bumpChi (u / T)) = fun u : ℝ ↦ bumpChi (T⁻¹ * u) := by
                ext u; rw [div_eq_inv_mul]
              rw [hdiv, iteratedDeriv_comp_const_mul
                (contDiff_bumpChi.of_le (by exact_mod_cast le_top)) T⁻¹,
                abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hT_pos)]
              calc T⁻¹ ^ b * |iteratedDeriv b bumpChi (T⁻¹ * t)|
                  ≤ 1 * B_χ := mul_le_mul (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hT))
                    (hχ b (hb_le.trans hr) _) (abs_nonneg _) zero_le_one
                _ = B_χ := one_mul _
            have h2 := hφ (r - b) (by omega) hδ hδ1 R t
            have h12 := mul_le_mul h1 h2 (norm_nonneg _) hB_χ.le
            have hmul := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (r.choose b))
            linarith
        _ = (∑ b ∈ Finset.range (r + 1), (r.choose b : ℝ)) * (B_χ * C_φ) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 ^ K : ℝ) * (B_χ * C_φ) := by
            have hsum : ∑ b ∈ Finset.range (r + 1), (r.choose b : ℝ) = 2 ^ r := by
              exact_mod_cast Nat.sum_range_choose r
            rw [hsum]
            gcongr
            norm_num
        _ = (2 ^ K : ℝ) * B_χ * C_φ := by ring
    calc ‖∑ a ∈ Finset.range (K + 1),
            (K.choose a : ℂ) * iteratedDeriv a G_line t *
              iteratedDeriv (K - a) (fun u ↦ B_scaled u * phiSchwartz hδ R u) t‖
        ≤ ∑ a ∈ Finset.range (K + 1),
            ‖(K.choose a : ℂ) * iteratedDeriv a G_line t *
              iteratedDeriv (K - a) (fun u ↦ B_scaled u * phiSchwartz hδ R u) t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range (K + 1),
            (K.choose a : ℝ) * (C_G * (Real.log (2 * T + 3)) ^ (9 * K + 9) *
              ((2 ^ K : ℝ) * B_χ * C_φ)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_le : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hlog_mono : Real.log (|t| + 3) ≤ Real.log (2 * T + 3) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (|t| + 3) :=
            Real.log_nonneg (by linarith [abs_nonneg t])
          have h1 : ‖iteratedDeriv a G_line t‖ ≤ C_G * (Real.log (2 * T + 3)) ^ (9 * K + 9) :=
            (hG a ha_le t).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hlog_nn hlog_mono _) hC_G.le)
          have h2 := hBφ (K - a) (by omega)
          have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (K.choose a))
          linarith
      _ = (∑ a ∈ Finset.range (K + 1), (K.choose a : ℝ)) *
            (C_G * (Real.log (2 * T + 3)) ^ (9 * K + 9) * ((2 ^ K : ℝ) * B_χ * C_φ)) := by
          rw [← Finset.sum_mul]
      _ = M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9) := by
          have hsum : ∑ a ∈ Finset.range (K + 1), (K.choose a : ℝ) = 2 ^ K := by
            exact_mod_cast Nat.sum_range_choose K
          rw [hsum]; dsimp only [M_K]; ring
  have hzero_out : ∀ t : ℝ, t ∉ Icc (-(2 * T)) (2 * T) → ‖iteratedDeriv K F t‖ = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have hgt : 2 * T < |t| := by
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hmem : {u : ℝ | 2 * T < |u|} ∈ 𝓝 t :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : F =ᶠ[𝓝 t] 0 := by
      filter_upwards [hmem] with u hu
      have habs : 2 ≤ |u / T| := by
        rw [abs_div, abs_of_pos hT_pos, le_div_iff₀ hT_pos]
        exact hu.le
      change G_line u * ((bumpChi (u / T) : ℂ) * phiSchwartz hδ R u) = 0
      rw [bumpChi_eq_zero_of_two_le_abs habs]
      simp
    rw [hev.iteratedDeriv_eq K, show iteratedDeriv K (0 : ℝ → ℂ) t = 0 by simp, norm_zero]
  have hInt_norm :
      ∫ t : ℝ, ‖iteratedDeriv K F t‖ ≤
        4 * T * (M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hint_on :
        IntegrableOn (fun t : ℝ ↦ ‖iteratedDeriv K F t‖) (Icc (-(2 * T)) (2 * T)) :=
      ((hF_smooth.continuous_iteratedDeriv K
        (by exact_mod_cast le_top)).norm).continuousOn.integrableOn_Icc
    calc ∫ t in Icc (-(2 * T)) (2 * T), ‖iteratedDeriv K F t‖
        ≤ ∫ _ in Icc (-(2 * T)) (2 * T), M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9) := by
          refine setIntegral_mono_on hint_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun t ht ↦ hderiv_bd t (abs_le.mpr ht)
      _ = 4 * T * (M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9)) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
            show 2 * T - -(2 * T) = 4 * T by ring,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  calc ‖∫ t : ℝ, F t * Complex.exp ((Real.log z : ℂ) * (t : ℂ) * I)‖
      ≤ (Real.log z)⁻¹ ^ K * ∫ t : ℝ, ‖iteratedDeriv K F t‖ := hibp
    _ ≤ (Real.log z)⁻¹ ^ K * (4 * T * (M_K * (Real.log (2 * T + 3)) ^ (9 * K + 9))) :=
        mul_le_mul_of_nonneg_left hInt_norm (by positivity)
    _ = C_K * T * (Real.log (2 * T + 3)) ^ (9 * K + 9) / (Real.log z) ^ K := by
        dsimp only [C_K]; rw [inv_pow]; ring

end Papers.arxiv_2412_19866
