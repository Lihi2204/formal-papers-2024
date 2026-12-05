module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Multiplicative Relative Error and Exponential Taylor Truncation

Formalization of the complex relative error relation `ApproxRelErr` via complex logarithms and the
exponential Taylor truncation error estimate `norm_exp_sub_taylorSum_le`.

## Main declarations

* `Papers.arxiv_2406_04179.ApproxRelErr`, `Papers.arxiv_2406_04179.approxRelErr_def`,
  `Papers.arxiv_2406_04179.approxRelErr_iff`, `Papers.arxiv_2406_04179.approxRelErr_exp`,
  `Papers.arxiv_2406_04179.approxRelErr_self`, `Papers.arxiv_2406_04179.ApproxRelErr.symm`,
  `Papers.arxiv_2406_04179.ApproxRelErr.trans`, `Papers.arxiv_2406_04179.ApproxRelErr.mono`,
  `Papers.arxiv_2406_04179.ApproxRelErr.mul`, `Papers.arxiv_2406_04179.ApproxRelErr.mul_exp`,
  `Papers.arxiv_2406_04179.ApproxRelErr.mul_const`,
  `Papers.arxiv_2406_04179.approxRelErr_of_norm_sub_div_le`: complex multiplicative relative
  error predicate and algebra.
* `Papers.arxiv_2406_04179.norm_exp_sub_taylorSum_le`: exponential Taylor truncation error
  `≤ Real.exp (-2 * ρ)` for `0 < ρ`, `5 * ρ ≤ N`, and `‖z‖ ≤ ρ`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section 1 complex relative error definition (lines 92–93): `ApproxRelErr` and its API.
* Lemma (5.4) (lines 470–476): `norm_exp_sub_taylorSum_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open scoped Nat

/-! ### 1. Complex Relative Error Predicate -/

section ApproxRelErr

/-- Complex relative error predicate: `z₁ ≠ 0` approximates `z₂ ≠ 0` within relative error `ε`
if `z₁ = Complex.exp w₁` and `z₂ = Complex.exp w₂` for some `w₁, w₂ : ℂ` with `‖w₁ - w₂‖ ≤ ε`. -/
def ApproxRelErr (z₁ z₂ : ℂ) (ε : ℝ) : Prop :=
  z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ ∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε

/-- Definitional characterization of `ApproxRelErr`. -/
theorem approxRelErr_def (z₁ z₂ : ℂ) (ε : ℝ) :
    ApproxRelErr z₁ z₂ ε ↔
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧
        ∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε :=
  Iff.rfl

@[simp]
theorem approxRelErr_iff (z₁ z₂ : ℂ) (ε : ℝ) :
    ApproxRelErr z₁ z₂ ε ↔
      ∃ w₁ w₂ : ℂ, z₁ = Complex.exp w₁ ∧ z₂ = Complex.exp w₂ ∧ ‖w₁ - w₂‖ ≤ ε :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨w₁, w₂, hw₁, hw₂, hle⟩ ↦
    ⟨hw₁ ▸ Complex.exp_ne_zero w₁, hw₂ ▸ Complex.exp_ne_zero w₂, w₁, w₂, hw₁, hw₂, hle⟩⟩

/-- Left operand of `ApproxRelErr` is nonzero. -/
theorem ApproxRelErr.ne_zero_left {z₁ z₂ : ℂ} {ε : ℝ} (h : ApproxRelErr z₁ z₂ ε) : z₁ ≠ 0 :=
  h.1

/-- Right operand of `ApproxRelErr` is nonzero. -/
theorem ApproxRelErr.ne_zero_right {z₁ z₂ : ℂ} {ε : ℝ} (h : ApproxRelErr z₁ z₂ ε) : z₂ ≠ 0 :=
  h.2.1

/-- Two exponentials whose exponents differ by at most `ε` satisfy `ApproxRelErr`. -/
theorem approxRelErr_exp {w₁ w₂ : ℂ} {ε : ℝ} (h : ‖w₁ - w₂‖ ≤ ε) :
    ApproxRelErr (Complex.exp w₁) (Complex.exp w₂) ε :=
  (approxRelErr_iff _ _ _).mpr ⟨w₁, w₂, rfl, rfl, h⟩

/-- Any nonzero complex number approximates itself within any nonnegative relative error `ε`. -/
theorem approxRelErr_self {z : ℂ} {ε : ℝ} (hz : z ≠ 0) (hε : 0 ≤ ε) : ApproxRelErr z z ε :=
  (approxRelErr_iff _ _ _).mpr
    ⟨Complex.log z, Complex.log z, (Complex.exp_log hz).symm, (Complex.exp_log hz).symm,
      by simpa using hε⟩

/-- Symmetry of `ApproxRelErr`. -/
theorem ApproxRelErr.symm {z₁ z₂ : ℂ} {ε : ℝ} (h : ApproxRelErr z₁ z₂ ε) :
    ApproxRelErr z₂ z₁ ε := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hle⟩ := (approxRelErr_iff _ _ _).mp h
  exact (approxRelErr_iff _ _ _).mpr ⟨w₂, w₁, hw₂, hw₁, by simpa [norm_sub_rev] using hle⟩

/-- Triangle inequality for `ApproxRelErr` (invariant under `2πiℤ` branch shifts). -/
theorem ApproxRelErr.trans {z₁ z₂ z₃ : ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ApproxRelErr z₁ z₂ ε₁) (h₂ : ApproxRelErr z₂ z₃ ε₂) :
    ApproxRelErr z₁ z₃ (ε₁ + ε₂) := by
  obtain ⟨w₁, w₂, hw₁, hw₂, h12⟩ := (approxRelErr_iff _ _ _).mp h₁
  obtain ⟨w₂', w₃, hw₂', hw₃, h23⟩ := (approxRelErr_iff _ _ _).mp h₂
  have hexp : Complex.exp (w₃ + (w₂ - w₂')) = z₃ := by
    rw [Complex.exp_add, Complex.exp_sub, ← hw₂, ← hw₂', div_self h₁.ne_zero_right, mul_one,
      ← hw₃]
  refine (approxRelErr_iff _ _ _).mpr ⟨w₁, w₃ + (w₂ - w₂'), hw₁, hexp.symm, ?_⟩
  have hsub : w₁ - (w₃ + (w₂ - w₂')) = (w₁ - w₂) + (w₂' - w₃) := by ring
  rw [hsub]
  exact (norm_add_le _ _).trans (add_le_add h12 h23)

/-- Monotonicity of `ApproxRelErr` in the error bound. -/
theorem ApproxRelErr.mono {z₁ z₂ : ℂ} {ε₁ ε₂ : ℝ}
    (h : ApproxRelErr z₁ z₂ ε₁) (hε : ε₁ ≤ ε₂) : ApproxRelErr z₁ z₂ ε₂ := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hle⟩ := (approxRelErr_iff _ _ _).mp h
  exact (approxRelErr_iff _ _ _).mpr ⟨w₁, w₂, hw₁, hw₂, hle.trans hε⟩

/-- Product compatibility for `ApproxRelErr`. -/
theorem ApproxRelErr.mul {z₁ z₂ u₁ u₂ : ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ApproxRelErr z₁ z₂ ε₁) (h₂ : ApproxRelErr u₁ u₂ ε₂) :
    ApproxRelErr (z₁ * u₁) (z₂ * u₂) (ε₁ + ε₂) := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hle₁⟩ := (approxRelErr_iff _ _ _).mp h₁
  obtain ⟨v₁, v₂, hv₁, hv₂, hle₂⟩ := (approxRelErr_iff _ _ _).mp h₂
  refine (approxRelErr_iff _ _ _).mpr ⟨w₁ + v₁, w₂ + v₂, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, ← hw₁, ← hv₁]
  · rw [Complex.exp_add, ← hw₂, ← hv₂]
  · have hsub : (w₁ + v₁) - (w₂ + v₂) = (w₁ - w₂) + (v₁ - v₂) := by ring
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add hle₁ hle₂)

/-- Scaling both numbers by `Complex.exp c` preserves `ApproxRelErr`. -/
theorem ApproxRelErr.mul_exp {z₁ z₂ : ℂ} {ε : ℝ} (h : ApproxRelErr z₁ z₂ ε) (c : ℂ) :
    ApproxRelErr (Complex.exp c * z₁) (Complex.exp c * z₂) ε := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hle⟩ := (approxRelErr_iff _ _ _).mp h
  refine (approxRelErr_iff _ _ _).mpr ⟨c + w₁, c + w₂, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, ← hw₁]
  · rw [Complex.exp_add, ← hw₂]
  · simpa [add_sub_add_left_eq_sub] using hle

/-- Scaling both numbers by any nonzero `c : ℂ` preserves `ApproxRelErr`. -/
theorem ApproxRelErr.mul_const {z₁ z₂ : ℂ} {ε : ℝ}
    (h : ApproxRelErr z₁ z₂ ε) {c : ℂ} (hc : c ≠ 0) :
    ApproxRelErr (c * z₁) (c * z₂) ε := by
  simpa [Complex.exp_log hc] using h.mul_exp (Complex.log c)

private lemma norm_log_one_add_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u)‖ ≤ 2 * ‖u‖ := by
  let f : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ) * u)
  let f' : ℝ → ℂ := fun t ↦ u / (1 + (t : ℂ) * u)
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * u ∈ Complex.slitPlane := by
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖u‖ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hu (norm_nonneg u) zero_le_one
        _ = 1 / 2 := one_mul _
    have hre : 0 < (1 + (t : ℂ) * u).re := by
      have h1 : -‖(t : ℂ) * u‖ ≤ ((t : ℂ) * u).re := by
        linarith [abs_le.mp (Complex.abs_re_le_norm ((t : ℂ) * u))]
      simp only [Complex.add_re, Complex.one_re]
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * u) u t := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.mul_const u).const_add 1
    exact hlin.clog_real (hslit t ht)
  have hcont : ContinuousOn f' (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.div (continuous_const.add ?_).continuousOn fun t ht ↦ ?_
    · exact Complex.continuous_ofReal.mul continuous_const
    · exact Complex.slitPlane_ne_zero (hslit t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hf1 : f 1 = Complex.log (1 + u) := by simp [f]
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf1, hf0, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f' t‖ ≤ 2 * ‖u‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      calc t * ‖u‖ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hu (norm_nonneg u) zero_le_one
        _ = 1 / 2 := one_mul _
    have hnorm : 1 / 2 ≤ ‖1 + (t : ℂ) * u‖ := by
      have hre : 1 / 2 ≤ (1 + (t : ℂ) * u).re := by
        have h1 : -‖(t : ℂ) * u‖ ≤ ((t : ℂ) * u).re := by
          linarith [abs_le.mp (Complex.abs_re_le_norm ((t : ℂ) * u))]
        simp only [Complex.add_re, Complex.one_re]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [show f' t = u / (1 + (t : ℂ) * u) from rfl, Complex.norm_div]
    calc ‖u‖ / ‖1 + (t : ℂ) * u‖ ≤ ‖u‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg u) hpos hnorm
      _ = 2 * ‖u‖ := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

/-- Converting a relative norm bound `‖z₁ - z₂‖ / ‖z₂‖ ≤ min (1 / 2) (ε / 2)` into
`ApproxRelErr z₁ z₂ ε`. (Nonnegativity `0 ≤ ε` follows automatically from the bound.) -/
theorem approxRelErr_of_norm_sub_div_le {z₁ z₂ : ℂ} {ε : ℝ} (hz₂ : z₂ ≠ 0)
    (h : ‖z₁ - z₂‖ / ‖z₂‖ ≤ min (1 / 2) (ε / 2)) : ApproxRelErr z₁ z₂ ε := by
  let u : ℂ := (z₁ - z₂) / z₂
  have hu_norm : ‖u‖ = ‖z₁ - z₂‖ / ‖z₂‖ := Complex.norm_div _ _
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_norm ▸ h.trans (min_le_left _ _)
  have hu_eps : ‖u‖ ≤ ε / 2 := hu_norm ▸ h.trans (min_le_right _ _)
  have h1u : 1 + u = z₁ / z₂ := by
    simp only [u]
    field_simp
    ring
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have hnorm0 : ‖(1 : ℂ) + u‖ = 0 := by simp [h0]
    have hge : 1 / 2 ≤ ‖(1 : ℂ) + u‖ := by
      have : (1 : ℝ) - ‖u‖ ≤ ‖(1 : ℂ) + u‖ := by
        simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-u)
      linarith
    linarith
  have hz1_div : z₁ / z₂ ≠ 0 := h1u ▸ h1u_ne
  refine (approxRelErr_iff _ _ _).mpr ⟨Complex.log z₂ + Complex.log (z₁ / z₂), Complex.log z₂,
    ?_, (Complex.exp_log hz₂).symm, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hz₂, Complex.exp_log hz1_div, mul_div_cancel₀ _ hz₂]
  · rw [add_sub_cancel_left, ← h1u]
    exact (norm_log_one_add_le hu_half).trans (by linarith)

end ApproxRelErr

/-! ### 2. Exponential Taylor Truncation Error -/

section ExpTaylor

/-- For `ρ > 0`, `N ≥ 5 * ρ`, and `‖z‖ ≤ ρ`, the degree-`N` Taylor polynomial of `Complex.exp z`
approximates `Complex.exp z` within additive error `Real.exp (-2 * ρ)`. -/
theorem norm_exp_sub_taylorSum_le {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (hN : 5 * ρ ≤ (N : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range (N + 1), z ^ k / (k ! : ℂ)‖ ≤ Real.exp (-2 * ρ) := by
  have hρ0 : 0 ≤ ρ := hρ.le
  have hden : 0 < (N : ℝ) + 2 := by linarith
  have hdiv : ‖z‖ / ((N + 1).succ : ℝ) ≤ 1 / 2 := by
    have hsucc : ((N + 1).succ : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    rw [hsucc, div_le_iff₀ hden]
    linarith
  have hexp := Complex.exp_bound' (x := z) (n := N + 1) hdiv
  have hstep1 : ‖z‖ ^ (N + 1) / ((N + 1)! : ℝ) * 2 ≤
      2 * (ρ ^ (N + 1) / ((N + 1)! : ℝ)) := by
    rw [mul_comm _ 2]
    gcongr
  have hstep2 : 2 * (ρ ^ (N + 1) / ((N + 1)! : ℝ)) =
      (2 / 3) * (3⁻¹ : ℝ) ^ N * ((3 * ρ) ^ (N + 1) / ((N + 1)! : ℝ)) := by
    rw [mul_pow, pow_succ (3 : ℝ) N, inv_pow]
    field_simp
  have hpow_exp : (3 * ρ) ^ (N + 1) / ((N + 1)! : ℝ) ≤ Real.exp (3 * ρ) := by
    have hterm := Finset.single_le_sum
      (f := fun m ↦ (3 * ρ) ^ m / (m ! : ℝ))
      (fun m _ ↦ div_nonneg (pow_nonneg (by positivity) m) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
    exact hterm.trans (Real.sum_le_exp_of_nonneg (by positivity) (N + 2))
  have hpow_3 : (3⁻¹ : ℝ) ^ N ≤ Real.exp (-5 * Real.log 3 * ρ) := by
    have h3inv : (3⁻¹ : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log 3) := by
      have h3e : (3⁻¹ : ℝ) = Real.exp (-Real.log 3) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
      rw [h3e, ← Real.exp_nat_mul]
      ring_nf
    rw [h3inv, Real.exp_le_exp]
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith
  have hcomb : (2 / 3) * (3⁻¹ : ℝ) ^ N * ((3 * ρ) ^ (N + 1) / ((N + 1)! : ℝ)) ≤
      Real.exp ((3 - 5 * Real.log 3) * ρ) := by
    have h1 : (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ N ≤ 1 * Real.exp (-5 * Real.log 3 * ρ) :=
      mul_le_mul (by norm_num) hpow_3 (by positivity) zero_le_one
    calc (2 / 3) * (3⁻¹ : ℝ) ^ N * ((3 * ρ) ^ (N + 1) / ((N + 1)! : ℝ))
        ≤ (1 * Real.exp (-5 * Real.log 3 * ρ)) * Real.exp (3 * ρ) :=
          mul_le_mul h1 hpow_exp (by positivity) (by positivity)
      _ = Real.exp ((3 - 5 * Real.log 3) * ρ) := by
          rw [one_mul, ← Real.exp_add]
          ring_nf
  have hfinal : Real.exp ((3 - 5 * Real.log 3) * ρ) ≤ Real.exp (-2 * ρ) := by
    rw [Real.exp_le_exp]
    have hcoeff : 3 - 5 * Real.log 3 ≤ -2 := by linarith [Real.log_three_gt_d9]
    exact mul_le_mul_of_nonneg_right hcoeff hρ0
  calc ‖Complex.exp z - ∑ k ∈ Finset.range (N + 1), z ^ k / (k ! : ℂ)‖
      ≤ ‖z‖ ^ (N + 1) / ((N + 1)! : ℝ) * 2 := hexp
    _ ≤ 2 * (ρ ^ (N + 1) / ((N + 1)! : ℝ)) := hstep1
    _ = (2 / 3) * (3⁻¹ : ℝ) ^ N * ((3 * ρ) ^ (N + 1) / ((N + 1)! : ℝ)) := hstep2
    _ ≤ Real.exp ((3 - 5 * Real.log 3) * ρ) := hcomb
    _ ≤ Real.exp (-2 * ρ) := hfinal

end ExpTaylor

end Papers.arxiv_2406_04179
