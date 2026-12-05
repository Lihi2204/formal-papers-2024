module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2DiscreteSVD

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Source-Set Regularity, Ansatz Projection, and Discretization Error Bounds

Sobolev-type source sets, $C^1([0, 1])$ and $C^2([0, 1])$ Fourier-series regularity, orthogonal
ansatz projection `deriv2Proj`, and $O((m + 1)^{-2})$ and $O((m + 1)^{-4})$ discretization error
bounds from Griebel and Jahn (2025) (`arXiv:2401.16250`).

## Main declarations

- `deriv2SourceSet`, `mem_deriv2SourceSet`, `norm_le_of_mem_deriv2SourceSet`,
  `norm_sq_le_pi_rpow_of_mem_deriv2SourceSet`
- `deriv2SeriesFun`, `deriv2SeriesDerivFun`, `deriv2SeriesSecondDerivFun`,
  `hasDerivAt_deriv2SeriesFun`, `hasDerivAt_deriv2SeriesDerivFun`, `deriv2SeriesFun_ae_eq`,
  `intervalIntegral_deriv2SeriesDerivFun_sq_le`,
  `intervalIntegral_deriv2SeriesSecondDerivFun_sq_le`,
  `intervalIntegral_deriv2IntegralDeriv_sq_le`
- `deriv2Proj`, `deriv2Proj_eq_starProjection_orthogonal_ker`,
  `inner_sub_deriv2Proj_eq_zero_of_mem_span_hatFunL2`,
  `inner_sub_deriv2Proj_eq_zero_of_mem_span_kernelSliceL2`
- `norm_sub_deriv2Proj_sq_le_deriv`, `norm_sub_deriv2Proj_sq_le`,
  `norm_sub_deriv2Proj_sq_le_secondDeriv`, `norm_sub_deriv2Proj_sq_le_of_gt_five_fourths`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e2c}`): `deriv2SourceSet`, `deriv2Proj`,
  `deriv2Proj_eq_starProjection_orthogonal_ker`
- `\label{s3:s1}` (`\eqref{s2:e1}`, `\eqref{s2:err1}`): `hasDerivAt_deriv2SeriesFun`,
  `intervalIntegral_deriv2SeriesDerivFun_sq_le`, `norm_sub_deriv2Proj_sq_le_deriv`,
  `norm_sub_deriv2Proj_sq_le`
- `\label{rem:disc:err}`: `hasDerivAt_deriv2SeriesDerivFun`,
  `intervalIntegral_deriv2SeriesSecondDerivFun_sq_le`, `norm_sub_deriv2Proj_sq_le_secondDeriv`,
  `norm_sub_deriv2Proj_sq_le_of_gt_five_fourths`
- `\label{t2}` (exact data regularity `‖g'‖ ≤ ρ`): `intervalIntegral_deriv2IntegralDeriv_sq_le`,
  `intervalIntegral_deriv2IntegralDeriv_sq_le_of_mem_deriv2SourceSet`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory
open scoped BigOperators InnerProductSpace Real Topology

/-! ### Source Set and Singular Value Estimates -/

section SourceSet

/-- Sobolev-type source set `𝒳_{s,ρ} = (K^* K)^{s/2}(B_{L²}(0, ρ))` for `deriv2Op`. -/
def deriv2SourceSet (s ρ : ℝ) : Set (Lp ℝ 2 unitIccMeasure) :=
  {f | ∃ h : Lp ℝ 2 unitIccMeasure, ‖h‖ ≤ ρ ∧
    ∀ j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ = (deriv2SingularValue j ^ 2) ^ (s / 2) * ⟪sinBasisL2 j, h⟫_ℝ}
theorem deriv2SourceSet_def (s ρ : ℝ) :
    deriv2SourceSet s ρ = {f | ∃ h : Lp ℝ 2 unitIccMeasure, ‖h‖ ≤ ρ ∧
      ∀ j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ =
        (deriv2SingularValue j ^ 2) ^ (s / 2) * ⟪sinBasisL2 j, h⟫_ℝ} := by rfl
@[simp, grind =]
theorem mem_deriv2SourceSet {s ρ : ℝ} {f : Lp ℝ 2 unitIccMeasure} :
    f ∈ deriv2SourceSet s ρ ↔ ∃ h : Lp ℝ 2 unitIccMeasure, ‖h‖ ≤ ρ ∧
      ∀ j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ =
        (deriv2SingularValue j ^ 2) ^ (s / 2) * ⟪sinBasisL2 j, h⟫_ℝ := by rfl

/-- Zero belongs to `deriv2SourceSet s ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_deriv2SourceSet {s ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Lp ℝ 2 unitIccMeasure) ∈ deriv2SourceSet s ρ := by
  exact ⟨0, by simpa using hρ, fun j ↦ by simp⟩

/-- Simplifies `(deriv2SingularValue j ^ 2) ^ (s / 2)` to `deriv2SingularValue j ^ s`. -/
theorem deriv2SingularValue_sq_rpow_half (j : ℕ) (s : ℝ) :
    (deriv2SingularValue j ^ 2) ^ (s / 2) = deriv2SingularValue j ^ s := by
  have hpos : 0 < deriv2SingularValue j := deriv2SingularValue_pos j
  rw [← Real.rpow_natCast (deriv2SingularValue j) 2, ← Real.rpow_mul hpos.le]; congr 1; ring

/-- Explicit negative-power form `((j + 1) * π) ^ (-2 * s)` of `deriv2SingularValue j ^ s`. -/
theorem deriv2SingularValue_rpow_eq (j : ℕ) (s : ℝ) :
    deriv2SingularValue j ^ s = (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (-2 * s) := by
  have hbase : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
  rw [deriv2SingularValue_def, ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) * Real.pi) 2,
    ← Real.rpow_neg hbase.le, ← Real.rpow_mul hbase.le]; ring_nf

/-- Every continuous singular value of `deriv2Op` is at most `1`. -/
theorem deriv2SingularValue_le_one (j : ℕ) : deriv2SingularValue j ≤ 1 := by
  rw [deriv2SingularValue_def]
  have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [Real.pi_gt_three]))

/-- Monotonicity: `deriv2SingularValue` is antitone on `ℕ`. -/
theorem deriv2SingularValue_antitone : Antitone deriv2SingularValue := fun i j hij ↦ by
  rw [deriv2SingularValue_def, deriv2SingularValue_def]
  have hi : 0 < ((i + 1 : ℕ) : ℝ) * Real.pi := by positivity
  gcongr

/-- Sharp `L²`-norm-squared bound `‖f‖ ^ 2 ≤ π ^ (-4 * s) * ρ ^ 2` on `deriv2SourceSet s ρ`
(`0 ≤ s`). -/
theorem norm_sq_le_pi_rpow_of_mem_deriv2SourceSet {s ρ : ℝ} (hs : 0 ≤ s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f‖ ^ 2 ≤ Real.pi ^ (-4 * s) * ρ ^ 2 := by
  rcases hf with ⟨h, hhρ, hcoeff⟩
  have hterm : ∀ j : ℕ, ‖⟪sinBasisL2 j, f⟫_ℝ‖ ^ 2 ≤
      Real.pi ^ (-4 * s) * ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 := fun j ↦ by
    rw [hcoeff j, deriv2SingularValue_sq_rpow_half, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, mul_pow]
    have hle0 : deriv2SingularValue j ^ s ≤ deriv2SingularValue 0 ^ s :=
      Real.rpow_le_rpow (deriv2SingularValue_pos j).le
        (deriv2SingularValue_antitone (Nat.zero_le j)) hs
    have h0eq : (deriv2SingularValue 0 ^ s) ^ 2 = Real.pi ^ (-4 * s) := by
      rw [deriv2SingularValue_rpow_eq 0 s, show ((0 + 1 : ℕ) : ℝ) * Real.pi = Real.pi by simp,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    have hsq : (deriv2SingularValue j ^ s) ^ 2 ≤ Real.pi ^ (-4 * s) := by
      rw [← h0eq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (deriv2SingularValue_pos j).le s) hle0 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ‖f‖ ^ 2 = ∑' j, ‖⟪sinBasisL2 j, f⟫_ℝ‖ ^ 2 := (sinBasisL2.tsum_norm_sq_inner f).symm
    _ ≤ ∑' j, Real.pi ^ (-4 * s) * ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 :=
        Summable.tsum_le_tsum hterm (sinBasisL2.summable_norm_sq_inner f)
          ((sinBasisL2.summable_norm_sq_inner h).mul_left _)
    _ = Real.pi ^ (-4 * s) * ‖h‖ ^ 2 := by
        rw [tsum_mul_left, sinBasisL2.tsum_norm_sq_inner h]
    _ ≤ Real.pi ^ (-4 * s) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hhρ 2) (by positivity)

/-- Every element of `deriv2SourceSet s ρ` with `0 ≤ s` has `L²` norm at most `ρ`. -/
theorem norm_le_of_mem_deriv2SourceSet {s ρ : ℝ} (hs : 0 ≤ s) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ deriv2SourceSet s ρ) : ‖f‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := by rcases hf with ⟨h, hhρ, _⟩; exact (norm_nonneg h).trans hhρ
  have hpi : Real.pi ^ (-4 * s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hsq : ‖f‖ ^ 2 ≤ ρ ^ 2 := (norm_sq_le_pi_rpow_of_mem_deriv2SourceSet hs hf).trans
    (mul_le_of_le_one_left (sq_nonneg ρ) hpi)
  exact (sq_le_sq₀ (norm_nonneg f) hρ0).1 hsq

end SourceSet

/-! ### Fourier Sine Series Smoothness (`C¹` and `C²`) and Derivative `L²` Bounds -/

section FourierSeriesSmoothness

/-- Interval Cauchy–Schwarz inequality `(∫ t in a..b, |f t|) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2`
for continuous functions on `[a, b]`. -/
theorem intervalIntegral_abs_sq_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ t in a..b, |f t|) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlen : 0 < b - a := sub_pos.2 hlt
    have hf_abs : IntervalIntegrable (fun t ↦ |f t|) volume a b :=
      hf.abs.intervalIntegrable_of_Icc hab
    have hf_sq : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
      continuousOn_const.intervalIntegrable
    let t : ℝ := (∫ x in a..b, |f x|) / (b - a)
    have hnonneg : 0 ≤ ∫ x in a..b, (t - |f x|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexpand : (fun x ↦ (t - |f x|) ^ 2) =
        fun x ↦ t ^ 2 * 1 - (2 * t) * |f x| + (f x) ^ 2 := funext fun x ↦ by
      calc (t - |f x|) ^ 2 = t ^ 2 * 1 - 2 * t * |f x| + |f x| ^ 2 := by ring
        _ = t ^ 2 * 1 - 2 * t * |f x| + (f x) ^ 2 := by rw [sq_abs]
    rw [hexpand, intervalIntegral.integral_add ((hc.const_mul (t ^ 2)).sub (hf_abs.const_mul _))
      hf_sq, intervalIntegral.integral_sub (hc.const_mul (t ^ 2)) (hf_abs.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_one] at hnonneg
    have ht_mul : t * (b - a) = ∫ x in a..b, |f x| := div_mul_cancel₀ _ hlen.ne'
    have hsq_eq : t ^ 2 * (b - a) = (∫ x in a..b, |f x|) ^ 2 / (b - a) := by
      dsimp only [t]; field_simp [hlen.ne']
    have hquad : t ^ 2 * (b - a) - 2 * t * (∫ x in a..b, |f x|) = -(t ^ 2 * (b - a)) := by
      rw [← ht_mul]; ring
    rw [mul_comm]; exact (div_le_iff₀ hlen).1 (by linarith)

/-- Cauchy–Schwarz inequality `(∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2)`. -/
theorem sq_tsum_mul_le_tsum_sq_mul_tsum_sq {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ a n ^ 2)) (hb : Summable (fun n ↦ b n ^ 2))
    (hab : Summable (fun n ↦ a n * b n)) :
    (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2) := by
  refine le_of_tendsto_of_tendsto (hab.hasSum.tendsto_sum_nat.pow 2)
    (ha.hasSum.tendsto_sum_nat.mul hb.hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall fun N ↦ Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b)

private def cosBasisFun (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x)

private lemma integral_cosBasisFun_mul_cosBasisFun (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, cosBasisFun i x * cosBasisFun j x = if i = j then 1 else 0 := by
  have hcos_int : ∀ m : ℤ, m ≠ 0 →
      ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = 0 := fun m hm ↦ by
    have hm_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Real.pi_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
          (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
      exact (((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x hd).div_const
        ((m : ℝ) * Real.pi)).congr_deriv (by field_simp [hm_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x ↦ Real.cos ((m : ℝ) * Real.pi * x)).intervalIntegrable 0 1)]
    simp [Real.sin_int_mul_pi]
  have hprod : ∀ x : ℝ, cosBasisFun i x * cosBasisFun j x =
      Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * x) +
        Real.cos ((((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
    dsimp only [cosBasisFun]
    have ha : ((i + 1 : ℕ) : ℝ) * Real.pi * x - ((j + 1 : ℕ) : ℝ) * Real.pi * x =
        (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
    have hb : ((i + 1 : ℕ) : ℝ) * Real.pi * x + ((j + 1 : ℕ) : ℝ) * Real.pi * x =
        (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
    have hcos : Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * x) +
        Real.cos ((((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) =
        2 * Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi * x) *
          Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) := by
      rw [← ha, ← hb, Real.cos_sub, Real.cos_add]; ring
    rw [hcos, show Real.sqrt 2 * Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi * x) *
        (Real.sqrt 2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x)) =
        (Real.sqrt 2 * Real.sqrt 2) *
          (Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi * x) *
            Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x)) by ring,
      Real.mul_self_sqrt (by norm_num)]; ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    hcos_int ((i : ℤ) + (j : ℤ) + 2) (by omega), add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · rw [hcos_int ((i : ℤ) - (j : ℤ)) (by omega), ite_eq_right_iff.2 (by tauto)]

private lemma integral_tsum_ortho_sq {φ : ℕ → ℝ → ℝ} (hφ_cont : ∀ j, Continuous (φ j))
    (hφ_bnd : ∀ j x, |φ j x| ≤ Real.sqrt 2)
    (hφ_orth : ∀ i j, ∫ x in (0 : ℝ)..1, φ i x * φ j x = if i = j then 1 else 0)
    {b : ℕ → ℝ} (hb : Summable (fun j ↦ |b j|)) :
    (∑' j, b j ^ 2) = ∫ x in (0 : ℝ)..1, (∑' j, b j * φ j x) ^ 2 ∧
      Continuous (fun x ↦ ∑' j, b j * φ j x) := by
  have hu : Summable (fun j ↦ Real.sqrt 2 * |b j|) := hb.mul_left (Real.sqrt 2)
  have hbound : ∀ (j : ℕ) (x : ℝ), ‖b j * φ j x‖ ≤ Real.sqrt 2 * |b j| := fun j x ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_bnd j x) (abs_nonneg _)
  have hcont : Continuous (fun x ↦ ∑' j, b j * φ j x) :=
    continuous_tsum (fun j ↦ continuous_const.mul (hφ_cont j)) hu hbound
  let M : ℝ := ∑' j, Real.sqrt 2 * |b j|
  have hS_bound : ∀ N x, |∑ j ∈ Finset.range N, b j * φ j x| ≤ M := fun N x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      simpa [Real.norm_eq_abs] using hbound j x).trans
      (hu.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
  have hpart_cont : ∀ N : ℕ, Continuous fun x ↦ (∑ j ∈ Finset.range N, b j * φ j x) ^ 2 :=
    fun N ↦ by fun_prop
  have hsq_tendsto : Filter.Tendsto
      (fun N ↦ ∫ x in (0 : ℝ)..1, (∑ j ∈ Finset.range N, b j * φ j x) ^ 2)
      Filter.atTop (𝓝 (∫ x in (0 : ℝ)..1, (∑' j, b j * φ j x) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun N ↦ (hpart_cont N).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact sq_le_sq' (by linarith [hS_bound N x, abs_nonneg (∑ j ∈ Finset.range N, b j * φ j x)])
          (hS_bound N x))
      (ae_of_all _ fun x ↦ ((hu.of_norm_bounded fun j ↦ hbound j x).hasSum.tendsto_sum_nat).pow 2)
  have hpart_eq : ∀ N : ℕ,
      ∫ x in (0 : ℝ)..1, (∑ j ∈ Finset.range N, b j * φ j x) ^ 2 =
        ∑ j ∈ Finset.range N, b j ^ 2 := fun N ↦ by
    have hsq_sum : ∀ x, (∑ j ∈ Finset.range N, b j * φ j x) ^ 2 =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (b i * b j) * (φ i x * φ j x) := fun x ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsq_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (by fun_prop : Continuous fun x ↦
        ∑ j ∈ Finset.range N, (b i * b j) * (φ i x * φ j x)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun x ↦ (b i * b j) * (φ i x * φ j x)).intervalIntegrable 0 1]
    simp_rw [intervalIntegral.integral_const_mul, hφ_orth]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (fun h ↦ absurd hi h)]
    simp [sq]
  have hb_sq : Summable (fun j ↦ b j ^ 2) := by
    refine summable_of_sum_le (c := M ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    calc ∑ j ∈ s, b j ^ 2 ≤ ∑ j ∈ Finset.range N, b j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ sq_nonneg _
      _ = ∫ x in (0 : ℝ)..1, (∑ j ∈ Finset.range N, b j * φ j x) ^ 2 := (hpart_eq N).symm
      _ ≤ ∫ _ in (0 : ℝ)..1, M ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hpart_cont N).intervalIntegrable 0 1)
            (continuousOn_const.intervalIntegrable) fun x _ ↦ by
              rw [← sq_abs]
              exact sq_le_sq'
                (by linarith [hS_bound N x, abs_nonneg (∑ j ∈ Finset.range N, b j * φ j x)])
                (hS_bound N x)
      _ = M ^ 2 := by simp
  exact ⟨tendsto_nhds_unique
    (hb_sq.hasSum.tendsto_sum_nat.congr fun N ↦ (hpart_eq N).symm) hsq_tendsto, hcont⟩

private lemma integral_tsum_cosBasisFun_sq {b : ℕ → ℝ} (hb : Summable (fun j ↦ |b j|)) :
    (∑' j, b j ^ 2) = ∫ x in (0 : ℝ)..1, (∑' j, b j * cosBasisFun j x) ^ 2 ∧
      Continuous (fun x ↦ ∑' j, b j * cosBasisFun j x) :=
  integral_tsum_ortho_sq (fun j ↦ by unfold cosBasisFun; fun_prop)
    (fun j x ↦ by
      rw [cosBasisFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))
    integral_cosBasisFun_mul_cosBasisFun hb

private lemma integral_tsum_sinBasisFun_sq {b : ℕ → ℝ} (hb : Summable (fun j ↦ |b j|)) :
    (∑' j, b j ^ 2) = ∫ x in (0 : ℝ)..1, (∑' j, b j * sinBasisFun j x) ^ 2 ∧
      Continuous (fun x ↦ ∑' j, b j * sinBasisFun j x) :=
  integral_tsum_ortho_sq continuous_sinBasisFun
    (fun j x ↦ by
      rw [sinBasisFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _))
    integral_sinBasisFun_mul_sinBasisFun hb

private lemma hasDerivAt_tsum_sinBasisFun {a : ℕ → ℝ}
    (ha : Summable (fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * |a j|)) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑' j, a j * sinBasisFun j t)
      (∑' j, ((j + 1 : ℕ) : ℝ) * Real.pi * a j * cosBasisFun j x) x := by
  let u : ℕ → ℝ := fun j ↦ Real.sqrt 2 * (((j + 1 : ℕ) : ℝ) * Real.pi * |a j|)
  have hu : Summable u := ha.mul_left (Real.sqrt 2)
  have hg : ∀ (j : ℕ) (y : ℝ), HasDerivAt (fun t ↦ a j * sinBasisFun j t)
      (((j + 1 : ℕ) : ℝ) * Real.pi * a j * cosBasisFun j y) y := fun j y ↦ by
    have hfun : (fun t ↦ a j * sinBasisFun j t) = fun t ↦
        (a j * Real.sqrt 2) * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t) := funext fun t ↦ by
      rw [sinBasisFun_def]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * t)
        (((j + 1 : ℕ) : ℝ) * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (((j + 1 : ℕ) : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_sin (((j + 1 : ℕ) : ℝ) * Real.pi * y)).comp y hd).const_mul
      (a j * Real.sqrt 2)).congr_deriv (by dsimp only [cosBasisFun]; ring)
  have hg' : ∀ (j : ℕ) (y : ℝ),
      ‖((j + 1 : ℕ) : ℝ) * Real.pi * a j * cosBasisFun j y‖ ≤ u j := fun j y ↦ by
    dsimp only [u, cosBasisFun]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc ((j + 1 : ℕ) : ℝ) * Real.pi * |a j| *
          (Real.sqrt 2 * |Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * y)|)
        ≤ ((j + 1 : ℕ) : ℝ) * Real.pi * |a j| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)) (by positivity)
      _ = Real.sqrt 2 * (((j + 1 : ℕ) : ℝ) * Real.pi * |a j|) := by ring
  have hg0 : Summable fun j ↦ a j * sinBasisFun j 0 := by simp [sinBasisFun_def]
  exact hasDerivAt_tsum hu hg hg' hg0 x

private lemma hasDerivAt_tsum_cosBasisFun {b : ℕ → ℝ} (hb0 : Summable (fun j ↦ |b j|))
    (hb : Summable (fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * |b j|)) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑' j, b j * cosBasisFun j t)
      (∑' j, -(((j + 1 : ℕ) : ℝ) * Real.pi * b j) * sinBasisFun j x) x := by
  let u : ℕ → ℝ := fun j ↦ Real.sqrt 2 * (((j + 1 : ℕ) : ℝ) * Real.pi * |b j|)
  have hu : Summable u := hb.mul_left (Real.sqrt 2)
  have hg : ∀ (j : ℕ) (y : ℝ), HasDerivAt (fun t ↦ b j * cosBasisFun j t)
      (-(((j + 1 : ℕ) : ℝ) * Real.pi * b j) * sinBasisFun j y) y := fun j y ↦ by
    have hfun : (fun t ↦ b j * cosBasisFun j t) = fun t ↦
        (b j * Real.sqrt 2) * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * t) := funext fun t ↦ by
      dsimp only [cosBasisFun]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * t)
        (((j + 1 : ℕ) : ℝ) * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (((j + 1 : ℕ) : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_cos (((j + 1 : ℕ) : ℝ) * Real.pi * y)).comp y hd).const_mul
      (b j * Real.sqrt 2)).congr_deriv (by rw [sinBasisFun_def]; ring)
  have hg' : ∀ (j : ℕ) (y : ℝ),
      ‖-(((j + 1 : ℕ) : ℝ) * Real.pi * b j) * sinBasisFun j y‖ ≤ u j := fun j y ↦ by
    dsimp only [u]; rw [sinBasisFun_def, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc ((j + 1 : ℕ) : ℝ) * Real.pi * |b j| *
          (Real.sqrt 2 * |Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * y)|)
        ≤ ((j + 1 : ℕ) : ℝ) * Real.pi * |b j| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2)) (by positivity)
      _ = Real.sqrt 2 * (((j + 1 : ℕ) : ℝ) * Real.pi * |b j|) := by ring
  have hg0 : Summable fun j ↦ b j * cosBasisFun j 0 :=
    (hb0.mul_left (Real.sqrt 2)).of_norm_bounded fun j ↦ by
      simp [cosBasisFun, abs_of_nonneg (Real.sqrt_nonneg 2), mul_comm]
  exact hasDerivAt_tsum hu hg hg' hg0 x

/-- Canonical Fourier sine series expansion of `f ∈ L²([0, 1])`. -/
def deriv2SeriesFun (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j x
theorem deriv2SeriesFun_def (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2SeriesFun f x = ∑' j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j x := by rfl
@[simp] theorem deriv2SeriesFun_zero (f : Lp ℝ 2 unitIccMeasure) : deriv2SeriesFun f 0 = 0 := by
  simp [deriv2SeriesFun_def, sinBasisFun_def]
@[simp] theorem deriv2SeriesFun_one (f : Lp ℝ 2 unitIccMeasure) : deriv2SeriesFun f 1 = 0 := by
  simp_rw [deriv2SeriesFun_def, sinBasisFun_def, mul_one, Real.sin_nat_mul_pi, mul_zero, tsum_zero]

/-- Termwise first derivative of the Fourier sine series expansion of `f ∈ L²([0, 1])`. -/
def deriv2SeriesDerivFun (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ *
    (Real.sqrt 2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x))
theorem deriv2SeriesDerivFun_def (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2SeriesDerivFun f x = ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ *
      (Real.sqrt 2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x)) := by rfl

/-- Termwise second derivative of the Fourier sine series expansion of `f ∈ L²([0, 1])`. -/
def deriv2SeriesSecondDerivFun (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  ∑' j : ℕ, -((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * ⟪sinBasisL2 j, f⟫_ℝ) * sinBasisFun j x
theorem deriv2SeriesSecondDerivFun_def (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    deriv2SeriesSecondDerivFun f x =
      ∑' j : ℕ, -((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * ⟪sinBasisL2 j, f⟫_ℝ) *
        sinBasisFun j x := by rfl

private lemma summable_rpow_mul_inner_of_mem_deriv2SourceSet {k s ρ : ℝ} (hks : k + 1 / 2 < 2 * s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * Real.pi) ^ k * |⟪sinBasisL2 j, f⟫_ℝ|) := by
  rcases hf with ⟨h, _, hcoeff⟩
  have hp : 1 < 4 * s - 2 * k := by linarith
  have hnat_summ : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ (4 * s - 2 * k)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (4 * s - 2 * k)) 1).2
      (Real.summable_one_div_nat_rpow.2 hp)
  have hpow_summ : Summable (fun j : ℕ ↦
      ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ (k - 2 * s)) ^ 2) := by
    have heq : (fun j : ℕ ↦ ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ (k - 2 * s)) ^ 2) =
        fun j : ℕ ↦ Real.pi ^ (-(4 * s - 2 * k)) * (1 / ((j + 1 : ℕ) : ℝ) ^ (4 * s - 2 * k)) := by
      ext j
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hjp.le, Real.mul_rpow hj.le Real.pi_pos.le,
        one_div, ← Real.rpow_neg hj.le,
        show (k - 2 * s) * (2 : ℕ) = -(4 * s - 2 * k) by norm_num; ring]; ring
    rw [heq]; exact hnat_summ.mul_left _
  have hsum_maj : Summable (fun j : ℕ ↦
      (‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 + ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ (k - 2 * s)) ^ 2) / 2) :=
    ((sinBasisL2.summable_norm_sq_inner h).add hpow_summ).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hsum_maj
  have hjp : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
  rw [hcoeff j, deriv2SingularValue_sq_rpow_half, deriv2SingularValue_rpow_eq, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hjp _), ← mul_assoc, ← Real.rpow_add hjp,
    show k + -2 * s = k - 2 * s by ring, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|⟪sinBasisL2 j, h⟫_ℝ| - (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (k - 2 * s))]

private lemma summable_pi_mul_inner_of_mem_deriv2SourceSet {s ρ : ℝ} (hs : 3 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * |⟪sinBasisL2 j, f⟫_ℝ|) := by
  simpa only [Real.rpow_one] using
    summable_rpow_mul_inner_of_mem_deriv2SourceSet (k := 1) (by linarith) hf

private lemma summable_pi_sq_mul_inner_of_mem_deriv2SourceSet {s ρ : ℝ} (hs : 5 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * |⟪sinBasisL2 j, f⟫_ℝ|) := by
  simpa only [Real.rpow_two] using
    summable_rpow_mul_inner_of_mem_deriv2SourceSet (k := 2) (by linarith) hf

/-- Every `f ∈ deriv2SourceSet s ρ` with `3 / 4 < s` has `C¹` representative `deriv2SeriesFun f`
with derivative `deriv2SeriesDerivFun f`. -/
theorem hasDerivAt_deriv2SeriesFun {s ρ : ℝ} (hs : 3 / 4 < s) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ deriv2SourceSet s ρ) (x : ℝ) :
    HasDerivAt (deriv2SeriesFun f) (deriv2SeriesDerivFun f x) x := by
  change HasDerivAt (fun t ↦ ∑' j : ℕ, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j t) _ x
  simpa only [deriv2SeriesDerivFun_def, cosBasisFun] using
    hasDerivAt_tsum_sinBasisFun (summable_pi_mul_inner_of_mem_deriv2SourceSet hs hf) x

/-- Continuity of `deriv2SeriesDerivFun f` on `ℝ` for `f ∈ deriv2SourceSet s ρ` with `3 / 4 < s`. -/
theorem continuous_deriv2SeriesDerivFun {s ρ : ℝ} (hs : 3 / 4 < s) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ deriv2SourceSet s ρ) : Continuous (deriv2SeriesDerivFun f) := by
  have hb : Summable (fun j : ℕ ↦ |((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ|) :=
    (summable_pi_mul_inner_of_mem_deriv2SourceSet hs hf).congr fun j ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi)]
  exact (integral_tsum_cosBasisFun_sq hb).2

/-- Every `f ∈ deriv2SourceSet s ρ` with `5 / 4 < s` has `C²` representative `deriv2SeriesFun f`,
with `deriv2SeriesDerivFun f` differentiable everywhere with derivative
`deriv2SeriesSecondDerivFun f`. -/
theorem hasDerivAt_deriv2SeriesDerivFun {s ρ : ℝ} (hs : 5 / 4 < s) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ deriv2SourceSet s ρ) (x : ℝ) :
    HasDerivAt (deriv2SeriesDerivFun f) (deriv2SeriesSecondDerivFun f x) x := by
  have hb0 : Summable (fun j : ℕ ↦ |((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ|) :=
    (summable_pi_mul_inner_of_mem_deriv2SourceSet (by linarith) hf).congr fun j ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi)]
  have hb1 : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * Real.pi *
      |((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ|) :=
    (summable_pi_sq_mul_inner_of_mem_deriv2SourceSet hs hf).congr fun j ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi)]; ring
  have h := hasDerivAt_tsum_cosBasisFun hb0 hb1 x
  change HasDerivAt (fun t ↦ ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ) *
    cosBasisFun j t) _ x at h
  exact h.congr_deriv (tsum_congr fun j ↦ by ring)

/-- Continuity of `deriv2SeriesSecondDerivFun f` for `f ∈ deriv2SourceSet s ρ` with `5 / 4 < s`. -/
theorem continuous_deriv2SeriesSecondDerivFun {s ρ : ℝ} (hs : 5 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    Continuous (deriv2SeriesSecondDerivFun f) := by
  have hb : Summable (fun j : ℕ ↦ |-((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * ⟪sinBasisL2 j, f⟫_ℝ)|) :=
    (summable_pi_sq_mul_inner_of_mem_deriv2SourceSet hs hf).congr fun j ↦ by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2)]
  exact (integral_tsum_sinBasisFun_sq hb).2

/-- `deriv2SeriesFun f` represents `f` almost everywhere on `[0, 1]` when `3 / 4 < s`. -/
theorem deriv2SeriesFun_ae_eq {s ρ : ℝ} (hs : 3 / 4 < s) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ deriv2SourceSet s ρ) :
    deriv2SeriesFun f =ᵐ[unitIccMeasure] (f : ℝ → ℝ) := by
  have hcont : Continuous (deriv2SeriesFun f) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_deriv2SeriesFun hs hf x).continuousAt
  have hmem : MemLp (deriv2SeriesFun f) 2 unitIccMeasure :=
    memLp_unitIccMeasure_of_continuousOn hcont.continuousOn
  let g : Lp ℝ 2 unitIccMeasure := hmem.toLp (deriv2SeriesFun f)
  have hsum_c : Summable (fun j : ℕ ↦ |⟪sinBasisL2 j, f⟫_ℝ|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ by
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [Real.pi_gt_three]))
      (summable_pi_mul_inner_of_mem_deriv2SourceSet hs hf)
  have hu : Summable (fun j : ℕ ↦ Real.sqrt 2 * |⟪sinBasisL2 j, f⟫_ℝ|) :=
    hsum_c.mul_left (Real.sqrt 2)
  have hbound : ∀ j y, ‖⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y‖ ≤
      Real.sqrt 2 * |⟪sinBasisL2 j, f⟫_ℝ| := fun j y ↦ by
    rw [sinBasisFun_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc |⟪sinBasisL2 j, f⟫_ℝ| * (Real.sqrt 2 * |Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * y)|)
        ≤ |⟪sinBasisL2 j, f⟫_ℝ| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2)) (abs_nonneg _)
      _ = Real.sqrt 2 * |⟪sinBasisL2 j, f⟫_ℝ| := by ring
  have hg_inner : ∀ n : ℕ, ⟪sinBasisL2 n, g⟫_ℝ = ⟪sinBasisL2 n, f⟫_ℝ := fun n ↦ by
    rw [inner_sinBasisL2_left n g, intervalIntegral_mul_ae_eq hmem.coeFn_toLp]
    let M : ℝ := ∑' j, Real.sqrt 2 * |⟪sinBasisL2 j, f⟫_ℝ|
    have hS_bound : ∀ N y, |∑ j ∈ Finset.range N, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y| ≤ M :=
      fun N y ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hbound j y).trans
          (hu.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
    have hpart_tendsto : Filter.Tendsto
        (fun N ↦ ∫ y in (0 : ℝ)..1, sinBasisFun n y *
          ∑ j ∈ Finset.range N, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y)
        Filter.atTop (𝓝 (∫ y in (0 : ℝ)..1, sinBasisFun n y * deriv2SeriesFun f y)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Real.sqrt 2 * M)
        (fun N ↦ (by fun_prop : Continuous fun y ↦ sinBasisFun n y *
          ∑ j ∈ Finset.range N, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, sinBasisFun_def, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg 2)]
          calc Real.sqrt 2 * |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)| *
                |∑ j ∈ Finset.range N, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y|
              ≤ Real.sqrt 2 * 1 * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2))
                  (hS_bound N y) (abs_nonneg _) (by positivity)
            _ = Real.sqrt 2 * M := by ring)
        (ae_of_all _ fun y ↦ tendsto_const_nhds.mul
          ((hu.of_norm_bounded fun j ↦ hbound j y).hasSum.tendsto_sum_nat))
    have hpart_val : ∀ N, n < N →
        ∫ y in (0 : ℝ)..1, sinBasisFun n y *
          ∑ j ∈ Finset.range N, ⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y = ⟪sinBasisL2 n, f⟫_ℝ := by
      intro N hnN
      simp_rw [Finset.mul_sum, show ∀ y j, sinBasisFun n y *
          (⟪sinBasisL2 j, f⟫_ℝ * sinBasisFun j y) =
          ⟪sinBasisL2 j, f⟫_ℝ * (sinBasisFun n y * sinBasisFun j y) from fun _ _ ↦ by ring]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        (by fun_prop : Continuous fun y ↦
          ⟪sinBasisL2 j, f⟫_ℝ * (sinBasisFun n y * sinBasisFun j y)).intervalIntegrable 0 1]
      simp_rw [intervalIntegral.integral_const_mul, integral_sinBasisFun_mul_sinBasisFun]
      rw [Finset.sum_eq_single n (fun j _ hjn ↦ by simp [Ne.symm hjn])
        (fun hnot ↦ absurd (Finset.mem_range.2 hnN) hnot)]; simp
    exact tendsto_nhds_unique hpart_tendsto
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨n + 1, fun N hN ↦
        (hpart_val N hN).symm⟩))
  have hgf : g = f := by
    apply sinBasisL2.repr.injective
    ext n; simp only [HilbertBasis.repr_apply_apply, hg_inner n]
  dsimp only [g] at hgf
  filter_upwards [hmem.coeFn_toLp] with x hx; rw [← hx, hgf]

/-- `L²([0, 1])` bound `∫ x in 0..1, (deriv2SeriesDerivFun f x) ^ 2 ≤ ρ ^ 2` for `3 / 4 < s`. -/
theorem intervalIntegral_deriv2SeriesDerivFun_sq_le {s ρ : ℝ} (hs : 3 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2 ≤ ρ ^ 2 := by
  have hpi_summ := summable_pi_mul_inner_of_mem_deriv2SourceSet hs hf
  rcases hf with ⟨h, hhρ, hcoeff⟩
  let b : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * ⟪sinBasisL2 j, f⟫_ℝ
  have hb_abs : Summable (fun j ↦ |b j|) := hpi_summ.congr fun j ↦ by
    dsimp only [b]; rw [abs_mul, abs_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi)]
  have hL2 := (integral_tsum_cosBasisFun_sq hb_abs).1
  change (∑' j, b j ^ 2) = ∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2 at hL2
  rw [← hL2]
  have hterm : ∀ j : ℕ, b j ^ 2 ≤ ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 := fun j ↦ by
    have hjp : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith [Real.pi_gt_three]
    dsimp only [b]
    rw [hcoeff j, deriv2SingularValue_sq_rpow_half, deriv2SingularValue_rpow_eq,
      ← mul_assoc, ← Real.rpow_one_add' hjp.le (by linarith),
      show (1 : ℝ) + -2 * s = 1 - 2 * s by ring, mul_pow, Real.norm_eq_abs, sq_abs]
    have hpow_le : (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (1 - 2 * s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [Real.rpow_nonneg hjp.le (1 - 2 * s)])
  have hb_sq : Summable (fun j ↦ b j ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (sinBasisL2.summable_norm_sq_inner h)
  calc ∑' j, b j ^ 2 ≤ ∑' j, ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 :=
        Summable.tsum_le_tsum hterm hb_sq (sinBasisL2.summable_norm_sq_inner h)
    _ = ‖h‖ ^ 2 := sinBasisL2.tsum_norm_sq_inner h
    _ ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hhρ 2

/-- `L²([0, 1])` bound `∫ x in 0..1, (deriv2SeriesSecondDerivFun f x) ^ 2 ≤ ρ ^ 2` for
`5 / 4 < s`. -/
theorem intervalIntegral_deriv2SeriesSecondDerivFun_sq_le {s ρ : ℝ} (hs : 5 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∫ x in (0 : ℝ)..1, (deriv2SeriesSecondDerivFun f x) ^ 2 ≤ ρ ^ 2 := by
  have hpi_summ := summable_pi_sq_mul_inner_of_mem_deriv2SourceSet hs hf
  rcases hf with ⟨h, hhρ, hcoeff⟩
  let b : ℕ → ℝ := fun j ↦ -((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * ⟪sinBasisL2 j, f⟫_ℝ)
  have hb_abs : Summable (fun j ↦ |b j|) := hpi_summ.congr fun j ↦ by
    dsimp only [b]
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2)]
  have hL2 := (integral_tsum_sinBasisFun_sq hb_abs).1
  change (∑' j, b j ^ 2) = ∫ x in (0 : ℝ)..1, (deriv2SeriesSecondDerivFun f x) ^ 2 at hL2
  rw [← hL2]
  have hterm : ∀ j : ℕ, b j ^ 2 ≤ ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 := fun j ↦ by
    have hjp : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith [Real.pi_gt_three]
    dsimp only [b]
    rw [neg_sq, hcoeff j, deriv2SingularValue_sq_rpow_half, deriv2SingularValue_rpow_eq,
      ← mul_assoc, ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) * Real.pi) 2, ← Real.rpow_add hjp,
      show ((2 : ℕ) : ℝ) + -2 * s = 2 - 2 * s by push_cast; ring,
      mul_pow, Real.norm_eq_abs, sq_abs]
    have hpow_le : (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 - 2 * s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [Real.rpow_nonneg hjp.le (2 - 2 * s)])
  have hb_sq : Summable (fun j ↦ b j ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (sinBasisL2.summable_norm_sq_inner h)
  calc ∑' j, b j ^ 2 ≤ ∑' j, ‖⟪sinBasisL2 j, h⟫_ℝ‖ ^ 2 :=
        Summable.tsum_le_tsum hterm hb_sq (sinBasisL2.summable_norm_sq_inner h)
    _ = ‖h‖ ^ 2 := sinBasisL2.tsum_norm_sq_inner h
    _ ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg h) hhρ 2

/-- `L²([0, 1])` bound `∫ x in 0..1, (deriv2IntegralDeriv f x) ^ 2 ≤ ‖f‖ ^ 2` for `g = Kf`. -/
theorem intervalIntegral_deriv2IntegralDeriv_sq_le (f : Lp ℝ 2 unitIccMeasure) :
    ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 ≤ ‖f‖ ^ 2 := by
  let a : ℕ → ℝ := fun j ↦ deriv2SingularValue j * ⟪sinBasisL2 j, f⟫_ℝ
  let b : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * a j
  have hpi_summ : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * Real.pi * |a j|) := by
    have hinv_summ : Summable (fun j : ℕ ↦ (1 / (((j + 1 : ℕ) : ℝ) * Real.pi)) ^ 2) := by
      have h1 : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
          (Real.summable_one_div_nat_pow.2 one_lt_two)
      rw [show (fun j : ℕ ↦ (1 / (((j + 1 : ℕ) : ℝ) * Real.pi)) ^ 2) =
        fun j : ℕ ↦ (Real.pi ^ 2)⁻¹ * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) from funext fun _ ↦ by ring]
      exact h1.mul_left _
    have hmaj : Summable (fun j : ℕ ↦
        (‖⟪sinBasisL2 j, f⟫_ℝ‖ ^ 2 + (1 / (((j + 1 : ℕ) : ℝ) * Real.pi)) ^ 2) / 2) :=
      ((sinBasisL2.summable_norm_sq_inner f).add hinv_summ).div_const 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hmaj
    have hjp : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
    dsimp only [a]
    rw [abs_mul, abs_of_pos (deriv2SingularValue_pos j), deriv2SingularValue_def,
      show ((j + 1 : ℕ) : ℝ) * Real.pi *
          (((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2)⁻¹ * |⟪sinBasisL2 j, f⟫_ℝ|) =
        (1 / (((j + 1 : ℕ) : ℝ) * Real.pi)) * |⟪sinBasisL2 j, f⟫_ℝ| by field_simp [hjp.ne'],
      Real.norm_eq_abs]
    nlinarith [sq_nonneg (|⟪sinBasisL2 j, f⟫_ℝ| - 1 / (((j + 1 : ℕ) : ℝ) * Real.pi))]
  have hrep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      deriv2Integral f x = ∑' j : ℕ, a j * sinBasisFun j x := fun x hx ↦ by
    let kSlice := kernelSliceL2 deriv2Kernel x (continuous_deriv2Kernel_left x).continuousOn
    rw [deriv2Integral_def,
      ← inner_kernelSliceL2_left deriv2Kernel x (continuous_deriv2Kernel_left x).continuousOn f]
    have hsum := sinBasisL2.hasSum_inner_mul_inner kSlice f
    rw [show (fun j : ℕ ↦ ⟪kSlice, sinBasisL2 j⟫_ℝ * ⟪sinBasisL2 j, f⟫_ℝ) =
      fun j : ℕ ↦ a j * sinBasisFun j x from funext fun j ↦ by
        rw [inner_kernelSliceL2_left, ← deriv2Integral_def, deriv2Integral_sinBasisL2 j hx]
        dsimp only [a]; ring] at hsum
    exact hsum.tsum_eq.symm
  have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv2IntegralDeriv f x = ∑' j : ℕ, b j * cosBasisFun j x := fun x hx ↦
    ((hasDerivAt_deriv2Integral f hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        (hrep t (Set.Ioo_subset_Icc_self ht)).symm)).unique (hasDerivAt_tsum_sinBasisFun hpi_summ x)
  have hb_abs : Summable (fun j : ℕ ↦ |b j|) := hpi_summ.congr fun j ↦ by
    dsimp only [b]
    rw [eq_comm, abs_mul, abs_of_pos (by positivity : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi)]
  have hint_eq : ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 =
      ∫ x in (0 : ℝ)..1, (∑' j, b j * cosBasisFun j x) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
      have h := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
    filter_upwards [ae_imp_of_ae_restrict hae] with x hx hx_mem
    rw [hderiv_eq x (hx (by simpa [Set.uIoc_of_le zero_le_one] using hx_mem))]
  rw [hint_eq, ← (integral_tsum_cosBasisFun_sq hb_abs).1]
  have hterm : ∀ j : ℕ, b j ^ 2 ≤ ‖⟪sinBasisL2 j, f⟫_ℝ‖ ^ 2 := fun j ↦ by
    have hjp : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith [Real.pi_gt_three]
    dsimp only [b, a]; rw [deriv2SingularValue_def,
      show ((j + 1 : ℕ) : ℝ) * Real.pi *
          (((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2)⁻¹ * ⟪sinBasisL2 j, f⟫_ℝ) =
        (((j + 1 : ℕ) : ℝ) * Real.pi)⁻¹ * ⟪sinBasisL2 j, f⟫_ℝ by field_simp [hjp.ne'],
      mul_pow, Real.norm_eq_abs, sq_abs]
    have hle : (((j + 1 : ℕ) : ℝ) * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [inv_nonneg.2 hjp.le])
  have hb_sq : Summable (fun j ↦ b j ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (sinBasisL2.summable_norm_sq_inner f)
  calc ∑' j, b j ^ 2 ≤ ∑' j, ‖⟪sinBasisL2 j, f⟫_ℝ‖ ^ 2 :=
        Summable.tsum_le_tsum hterm hb_sq (sinBasisL2.summable_norm_sq_inner f)
    _ = ‖f‖ ^ 2 := sinBasisL2.tsum_norm_sq_inner f

/-- Bound `∫ x in 0..1, (deriv2IntegralDeriv f x) ^ 2 ≤ ρ ^ 2` for `f ∈ deriv2SourceSet s ρ`
(`0 ≤ s`). -/
theorem intervalIntegral_deriv2IntegralDeriv_sq_le_of_mem_deriv2SourceSet {s ρ : ℝ} (hs : 0 ≤ s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 ≤ ρ ^ 2 :=
  (intervalIntegral_deriv2IntegralDeriv_sq_le f).trans
    (pow_le_pow_left₀ (norm_nonneg f) (norm_le_of_mem_deriv2SourceSet hs hf) 2)

end FourierSeriesSmoothness

/-! ### Orthogonal Projection `deriv2Proj` and Hat-Spline Discretization Bounds -/

section DiscretizationBounds

/-- Orthogonal projection `P_{\mathcal{N}(K_m)^\perp}` onto the `m`-dimensional ansatz subspace
spanned by `deriv2DiscreteV m` (equivalently kernel slices or hat functions). -/
def deriv2Proj (m : ℕ) : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  ∑ j : Fin m, (innerSL ℝ (deriv2DiscreteV m j)).smulRight (deriv2DiscreteV m j)
theorem deriv2Proj_def (m : ℕ) :
    deriv2Proj m =
      ∑ j : Fin m, (innerSL ℝ (deriv2DiscreteV m j)).smulRight (deriv2DiscreteV m j) := by rfl
@[simp] theorem deriv2Proj_apply (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    deriv2Proj m f = ∑ j : Fin m, ⟪deriv2DiscreteV m j, f⟫_ℝ • deriv2DiscreteV m j := by
  rw [deriv2Proj_def, sum_apply]; rfl
theorem deriv2Proj_apply_comm (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    deriv2Proj m f = ∑ j : Fin m, ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j := by
  rw [deriv2Proj_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]

/-- `deriv2Proj m` agrees with Mathlib's `starProjection` onto `(ker (deriv2SemiDiscreteOp m))ᗮ`. -/
theorem deriv2Proj_eq_starProjection_orthogonal_ker (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    deriv2Proj m f =
      (LinearMap.ker (deriv2SemiDiscreteOp m :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ.starProjection f := by
  rw [deriv2Proj_apply_comm, starProjection_orthogonal_ker_deriv2SemiDiscreteOp]

/-- `deriv2Proj m f` belongs to the hat-function span `span(hatFunL2 m)`. -/
theorem deriv2Proj_mem_span_hatFunL2 (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    deriv2Proj m f ∈ Submodule.span ℝ (Set.range (hatFunL2 m)) := by
  rw [← span_deriv2DiscreteV_eq_span_hatFunL2, deriv2Proj_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `deriv2Proj m f` belongs to the kernel-slice span `span{κ(ξ_{lm}, ·)}`. -/
theorem deriv2Proj_mem_span_kernelSliceL2 (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    deriv2Proj m f ∈ Submodule.span ℝ (Set.range fun l : Fin m ↦
      kernelSliceL2 deriv2Kernel (uniformGrid m l)
        (continuous_deriv2Kernel_left _).continuousOn) := by
  rw [← span_deriv2DiscreteV_eq_span_kernelSliceL2, deriv2Proj_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Projection residual `f - deriv2Proj m f` is orthogonal to every `deriv2DiscreteV m j`. -/
theorem inner_sub_deriv2Proj_deriv2DiscreteV (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (j : Fin m) :
    ⟪f - deriv2Proj m f, deriv2DiscreteV m j⟫_ℝ = 0 := by
  rw [inner_sub_left, deriv2Proj_apply_comm, sum_inner]
  simp only [inner_smul_left, orthonormal_iff_ite.1 (orthonormal_deriv2DiscreteV m) _ j,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, conj_trivial,
    sub_self]

/-- Orthogonality of `f - deriv2Proj m f` to the hat-spline subspace `span(hatFunL2 m)`. -/
theorem inner_sub_deriv2Proj_eq_zero_of_mem_span_hatFunL2 (m : ℕ) (f g : Lp ℝ 2 unitIccMeasure)
    (hg : g ∈ Submodule.span ℝ (Set.range (hatFunL2 m))) :
    ⟪f - deriv2Proj m f, g⟫_ℝ = 0 := by
  rw [← span_deriv2DiscreteV_eq_span_hatFunL2] at hg
  refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ inner_sub_deriv2Proj_deriv2DiscreteV m f j)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hg

/-- Orthogonality of `f - deriv2Proj m f` to the kernel-slice subspace `span{κ(ξ_{lm}, ·)}`. -/
theorem inner_sub_deriv2Proj_eq_zero_of_mem_span_kernelSliceL2 (m : ℕ)
    (f g : Lp ℝ 2 unitIccMeasure)
    (hg : g ∈ Submodule.span ℝ (Set.range fun l : Fin m ↦
      kernelSliceL2 deriv2Kernel (uniformGrid m l)
        (continuous_deriv2Kernel_left _).continuousOn)) :
    ⟪f - deriv2Proj m f, g⟫_ℝ = 0 := by
  rw [← span_deriv2DiscreteV_eq_span_kernelSliceL2, span_deriv2DiscreteV_eq_span_hatFunL2] at hg
  exact inner_sub_deriv2Proj_eq_zero_of_mem_span_hatFunL2 m f g hg

/-- Best-approximation property of `deriv2Proj m` over `span(hatFunL2 m)`. -/
theorem norm_sub_deriv2Proj_sq_le_of_mem_span_hatFunL2 (m : ℕ) (f g : Lp ℝ 2 unitIccMeasure)
    (hg : g ∈ Submodule.span ℝ (Set.range (hatFunL2 m))) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
  have horth : ⟪f - deriv2Proj m f, deriv2Proj m f - g⟫_ℝ = 0 :=
    inner_sub_deriv2Proj_eq_zero_of_mem_span_hatFunL2 m f _
      (Submodule.sub_mem _ (deriv2Proj_mem_span_hatFunL2 m f) hg)
  have hsplit : f - g = (f - deriv2Proj m f) + (deriv2Proj m f - g) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖deriv2Proj m f - g‖]

private lemma intervalIntegral_sq_le_of_zero_left {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu0 : u a = 0) (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Set.Icc a b)) :
    ∫ x in a..b, (u x) ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in a..b, (u' t) ^ 2 := by
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hpt : ∀ x ∈ Set.Icc a b,
      (u x) ^ 2 ≤ (x - a) * ∫ t in a..b, (u' t) ^ 2 := fun x hx ↦ by
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hftc : ∫ t in a..x, u' t = u x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hu t (hsub (by rwa [Set.uIcc_of_le hx.1] at ht)))
        ((hu'.mono hsub).intervalIntegrable_of_Icc hx.1), hu0, sub_zero]
    calc (u x) ^ 2 = |∫ t in a..x, u' t| ^ 2 := by rw [hftc, sq_abs]
      _ ≤ (∫ t in a..x, |u' t|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (intervalIntegral.abs_integral_le_integral_abs (a := a) (b := x) (μ := volume) hx.1) 2
      _ ≤ (x - a) * ∫ t in a..x, (u' t) ^ 2 :=
          intervalIntegral_abs_sq_le hx.1 (hu'.mono hsub)
      _ ≤ (x - a) * ∫ t in a..b, (u' t) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
              (.of_forall fun _ ↦ sq_nonneg _) ((hu'.pow 2).intervalIntegrable_of_Icc hab))
            (sub_nonneg.2 hx.1)
  calc ∫ x in a..b, (u x) ^ 2
      ≤ ∫ x in a..b, (x - a) * ∫ t in a..b, (u' t) ^ 2 :=
        intervalIntegral.integral_mono_on hab ((hu_cont.pow 2).intervalIntegrable_of_Icc hab)
          ((by fun_prop : Continuous fun x ↦
            (x - a) * ∫ t in a..b, (u' t) ^ 2).intervalIntegrable a b) hpt
    _ = ((b - a) ^ 2 / 2) * ∫ t in a..b, (u' t) ^ 2 := by
        rw [intervalIntegral.integral_mul_const]
        have hd : ∀ x ∈ Set.uIcc a b,
            HasDerivAt (fun x ↦ (x - a) ^ 2 / 2) (x - a) x := fun x _ ↦
          ((((hasDerivAt_id x).sub_const a).pow 2).div_const 2).congr_deriv (by dsimp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x ↦ x - a).intervalIntegrable a b)]; ring

private lemma secant_subinterval_sq_le_deriv {F F' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Set.Icc a b)) :
    ∫ x in a..b, (F x - (F a + ((F b - F a) / (b - a)) * (x - a))) ^ 2 ≤
      ((b - a) ^ 2 / 2) * ∫ t in a..b, (F' t) ^ 2 := by
  have hlen : b - a ≠ 0 := (sub_pos.2 hab).ne'
  set c : ℝ := (F b - F a) / (b - a)
  let u : ℝ → ℝ := fun x ↦ F x - (F a + c * (x - a))
  let u' : ℝ → ℝ := fun x ↦ F' x - c
  have hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x := fun x hx ↦
    (hF x hx).sub (((hasDerivAt_const x (F a)).add
      (((hasDerivAt_id x).sub_const a).const_mul c)).congr_deriv (by ring))
  have hu' : ContinuousOn u' (Set.Icc a b) := hF'.sub continuousOn_const
  have hint_F' : ∫ t in a..b, F' t = c * (b - a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF t (by rwa [Set.uIcc_of_le hab.le] at ht))
      (hF'.intervalIntegrable_of_Icc hab.le)]
    dsimp only [c]; exact (div_mul_cancel₀ _ hlen).symm
  have hu'_sq : ∫ t in a..b, (u' t) ^ 2 ≤ ∫ t in a..b, (F' t) ^ 2 := by
    have hexp : (fun t ↦ (u' t) ^ 2) = fun t ↦ (F' t) ^ 2 - (2 * c) * F' t + c ^ 2 :=
      funext fun t ↦ by dsimp only [u']; ring
    have hf2 : IntervalIntegrable (fun t ↦ (F' t) ^ 2) volume a b :=
      (hF'.pow 2).intervalIntegrable_of_Icc hab.le
    have hf1 : IntervalIntegrable (fun t ↦ (2 * c) * F' t) volume a b :=
      (hF'.intervalIntegrable_of_Icc hab.le).const_mul (2 * c)
    have hc2 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume a b := intervalIntegrable_const
    rw [hexp, intervalIntegral.integral_add (hf2.sub hf1) hc2,
      intervalIntegral.integral_sub hf2 hf1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hint_F']
    nlinarith [sub_pos.2 hab, sq_nonneg c]
  exact (intervalIntegral_sq_le_of_zero_left hab.le (by simp [u]) hu hu').trans
    (mul_le_mul_of_nonneg_left hu'_sq (by positivity))

private lemma secant_subinterval_sq_le_secondDeriv {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hF'' : ContinuousOn F'' (Set.Icc a b)) :
    ∫ x in a..b, (F x - (F a + ((F b - F a) / (b - a)) * (x - a))) ^ 2 ≤
      ((b - a) ^ 4 / 4) * ∫ s in a..b, (F'' s) ^ 2 := by
  have hlen : b - a ≠ 0 := (sub_pos.2 hab).ne'
  set c : ℝ := (F b - F a) / (b - a)
  let u : ℝ → ℝ := fun x ↦ F x - (F a + c * (x - a))
  let u' : ℝ → ℝ := fun x ↦ F' x - c
  have hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x := fun x hx ↦
    (hF x hx).sub (((hasDerivAt_const x (F a)).add
      (((hasDerivAt_id x).sub_const a).const_mul c)).congr_deriv (by ring))
  have hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (F'' x) x := fun x hx ↦ (hF' x hx).sub_const c
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.Icc a b) := fun x hx ↦
    (hu' x hx).continuousAt.continuousWithinAt
  have huab : u a = u b := by
    dsimp only [u, c]; rw [sub_self, mul_zero, add_zero, sub_self, div_mul_cancel₀ _ hlen]; ring
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hab hu_cont huab
    fun x hx ↦ hu x (Set.Ioo_subset_Icc_self hx)
  have hright : ∫ t in ξ..b, (u' t) ^ 2 ≤ ((b - ξ) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2 :=
    (intervalIntegral_sq_le_of_zero_left hξ.2.le hξ0
      (fun x hx ↦ hu' x (Set.Icc_subset_Icc_left hξ.1.le hx))
      (hF''.mono (Set.Icc_subset_Icc_left hξ.1.le))).trans
      (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hξ.1.le hξ.2.le le_rfl
          (.of_forall fun _ ↦ sq_nonneg _) ((hF''.pow 2).intervalIntegrable_of_Icc hab.le))
        (by positivity))
  let v : ℝ → ℝ := fun y ↦ u' (ξ - y)
  let v' : ℝ → ℝ := fun y ↦ -F'' (ξ - y)
  have hv : ∀ y ∈ Set.Icc 0 (ξ - a), HasDerivAt v (v' y) y := fun y hy ↦ by
    have hmem : ξ - y ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1, hξ.2]⟩
    exact ((hu' (ξ - y) hmem).comp y ((hasDerivAt_const y ξ).sub (hasDerivAt_id y))).congr_deriv
      (by simp [v'])
  have hv' : ContinuousOn v' (Set.Icc 0 (ξ - a)) :=
    (hF''.comp ((by fun_prop : Continuous fun y : ℝ ↦ ξ - y).continuousOn)
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1, hξ.2]⟩).neg
  have hleft : ∫ t in a..ξ, (u' t) ^ 2 ≤ ((ξ - a) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2 := by
    have hcomp1 : ∫ y in (0 : ℝ)..(ξ - a), (v y) ^ 2 = ∫ t in a..ξ, (u' t) ^ 2 := by
      dsimp only [v]
      rw [intervalIntegral.integral_comp_sub_left (fun t ↦ (u' t) ^ 2) ξ, sub_sub_cancel, sub_zero]
    have hcomp2 : ∫ y in (0 : ℝ)..(ξ - a), (v' y) ^ 2 = ∫ s in a..ξ, (F'' s) ^ 2 := by
      simp_rw [v', neg_sq]
      rw [intervalIntegral.integral_comp_sub_left (fun s ↦ (F'' s) ^ 2) ξ, sub_sub_cancel, sub_zero]
    have hv_bound := intervalIntegral_sq_le_of_zero_left (sub_nonneg.2 hξ.1.le)
      (by simp [v, hξ0]) hv hv'
    rw [hcomp1, hcomp2, sub_zero] at hv_bound
    exact hv_bound.trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hξ.1.le hξ.2.le
        (.of_forall fun _ ↦ sq_nonneg _) ((hF''.pow 2).intervalIntegrable_of_Icc hab.le))
      (by positivity))
  have hu'_all : ∫ t in a..b, (u' t) ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2 := by
    have haξ : IntervalIntegrable (fun t ↦ (u' t) ^ 2) volume a ξ :=
      ((hu'_cont.mono (Set.Icc_subset_Icc_right hξ.2.le)).pow 2).intervalIntegrable_of_Icc hξ.1.le
    have hξb : IntervalIntegrable (fun t ↦ (u' t) ^ 2) volume ξ b :=
      ((hu'_cont.mono (Set.Icc_subset_Icc_left hξ.1.le)).pow 2).intervalIntegrable_of_Icc hξ.2.le
    rw [← intervalIntegral.integral_add_adjacent_intervals haξ hξb]
    have hsum_sq : (ξ - a) ^ 2 / 2 + (b - ξ) ^ 2 / 2 ≤ (b - a) ^ 2 / 2 := by
      nlinarith [hξ.1, hξ.2]
    calc (∫ t in a..ξ, (u' t) ^ 2) + ∫ t in ξ..b, (u' t) ^ 2
        ≤ ((ξ - a) ^ 2 / 2 + (b - ξ) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2 := by linarith
      _ ≤ ((b - a) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_sq
            (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  calc ∫ x in a..b, (u x) ^ 2
      ≤ ((b - a) ^ 2 / 2) * ∫ t in a..b, (u' t) ^ 2 :=
        intervalIntegral_sq_le_of_zero_left hab.le (by simp [u]) hu hu'_cont
    _ ≤ ((b - a) ^ 2 / 2) * (((b - a) ^ 2 / 2) * ∫ s in a..b, (F'' s) ^ 2) :=
        mul_le_mul_of_nonneg_left hu'_all (by positivity)
    _ = ((b - a) ^ 4 / 4) * ∫ s in a..b, (F'' s) ^ 2 := by ring

private def hatInterp (m : ℕ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ l : Fin m, F (uniformGrid m l) * hatFun m l y

private def hatInterpL2 (m : ℕ) (F : ℝ → ℝ) : Lp ℝ 2 unitIccMeasure :=
  ∑ l : Fin m, F (uniformGrid m l) • hatFunL2 m l

private lemma coeFn_hatInterpL2 (m : ℕ) (F : ℝ → ℝ) :
    (hatInterpL2 m F : ℝ → ℝ) =ᵐ[unitIccMeasure] hatInterp m F := by
  have hsum : ∀ s : Finset (Fin m),
      (∑ l ∈ s, F (uniformGrid m l) • hatFunL2 m l : Lp ℝ 2 unitIccMeasure) =ᵐ[unitIccMeasure]
        fun y ↦ ∑ l ∈ s, F (uniformGrid m l) * hatFun m l y := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 unitIccMeasure
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (F (uniformGrid m a) • hatFunL2 m a)
          (∑ l ∈ s, F (uniformGrid m l) • hatFunL2 m l),
          Lp.coeFn_smul (F (uniformGrid m a)) (hatFunL2 m a),
          coeFn_hatFunL2 m a, ih] with y hadd hsmul hhat hs
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hhat, hs, Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma hatInterp_eq_secant (m : ℕ) {F : ℝ → ℝ} (h0 : F 0 = 0) (h1 : F 1 = 0)
    {k : ℕ} (hk : k < m + 1) {y : ℝ}
    (hy1 : (k : ℝ) / (m + 1 : ℝ) ≤ y) (hy2 : y ≤ ((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) :
    hatInterp m F y = F ((k : ℝ) / (m + 1 : ℝ)) +
      ((F (((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) - F ((k : ℝ) / (m + 1 : ℝ))) /
        ((((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) - (k : ℝ) / (m + 1 : ℝ))) *
          (y - (k : ℝ) / (m + 1 : ℝ)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  set p : ℕ → ℝ := fun t ↦ (t : ℝ) / (m + 1 : ℝ)
  set s : ℝ := y * (m + 1 : ℝ) - k
  have hterm : ∀ l : Fin m, F (uniformGrid m l) * hatFun m l y =
      (if k = l.1 then F (uniformGrid m l) * s else 0) +
        (if k = l.1 + 1 then F (uniformGrid m l) * (1 - s) else 0) := fun l ↦ by
    rw [hatFun_on_Icc m l k hy1 hy2]
    by_cases hkl : k = l.1
    · subst hkl; rw [ite_eq_left_iff.2 (by omega), ite_eq_left_iff.2 (by omega),
        ite_eq_right_iff.2 (by omega)]; simp [s]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkl), ite_eq_right_iff.2 (fun h ↦ absurd h hkl)]
      by_cases hkl1 : k = l.1 + 1
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hkl1 h), ite_eq_left_iff.2 (fun h ↦ absurd hkl1 h)]
        have hval : (l.1 : ℝ) + 2 - y * (m + 1 : ℝ) = 1 - s := by
          dsimp [s]; have : (l.1 : ℝ) + 2 = k + 1 := by exact_mod_cast (by omega : l.1 + 2 = k + 1)
          linarith
        rw [zero_add, hval]
      · simp [hkl1]
  have hs1 : ∑ l : Fin m, (if k = l.1 then F (uniformGrid m l) * s else 0) = F (p (k + 1)) * s := by
    by_cases hkm : k < m
    · let l₀ : Fin m := ⟨k, hkm⟩
      rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ite_eq_right_iff.2 fun h ↦
          absurd (Fin.ext (by dsimp [l₀]; omega)) hl) (fun h ↦ absurd (Finset.mem_univ l₀) h),
        ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]; simp [l₀, uniformGrid_def, p]
    · have hkeq : k = m := by omega
      have hp1 : p (m + 1) = 1 := by simp only [p]; push_cast; exact div_self hm1
      rw [hkeq, Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.2 (by omega), hp1, h1, zero_mul]
  have hs2 : ∑ l : Fin m, (if k = l.1 + 1 then F (uniformGrid m l) * (1 - s) else 0) =
      F (p k) * (1 - s) := by
    by_cases hk0 : k = 0
    · subst hk0; rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.2 (by omega)]
      simp [p, h0]
    · let l₀ : Fin m := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ite_eq_right_iff.2 fun h ↦
          absurd (Fin.ext (by dsimp [l₀]; omega)) hl) (fun h ↦ absurd (Finset.mem_univ l₀) h),
        ite_eq_left_iff.2 (fun h ↦ absurd (by dsimp [l₀]; omega) h)]
      simp [l₀, uniformGrid_def, p, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
  change ∑ l : Fin m, F (uniformGrid m l) * hatFun m l y =
    F (p k) + ((F (p (k + 1)) - F (p k)) / (p (k + 1) - p k)) * (y - p k)
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib, hs1, hs2]
  have hp_diff : p (k + 1) - p k = (m + 1 : ℝ)⁻¹ := by
    simp only [p]; push_cast; field_simp [hm1]; ring
  have hy_diff : (y - p k) / (p (k + 1) - p k) = s := by
    rw [hp_diff, div_inv_eq_mul]; simp only [p, s]; field_simp [hm1]
  have hsec : ((F (p (k + 1)) - F (p k)) / (p (k + 1) - p k)) * (y - p k) =
      (F (p (k + 1)) - F (p k)) * s := by
    rw [← hy_diff]; ring
  rw [hsec]; ring

private lemma norm_sub_deriv2Proj_sq_le_hatInterp_sum (m : ℕ) {s ρ : ℝ} (hs : 3 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤ ∑ k ∈ Finset.range (m + 1),
      ∫ y in ((k : ℝ) / (m + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)),
        (deriv2SeriesFun f y - hatInterp m (deriv2SeriesFun f) y) ^ 2 := by
  let F := deriv2SeriesFun f
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_deriv2SeriesFun hs hf x).continuousAt
  have hI_cont : Continuous (hatInterp m F) := by unfold hatInterp; fun_prop
  have hmem : hatInterpL2 m F ∈ Submodule.span ℝ (Set.range (hatFunL2 m)) :=
    Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hnorm : ‖f - hatInterpL2 m F‖ ^ 2 = ∫ y in (0 : ℝ)..1, (F y - hatInterp m F y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_unitIccMeasure_eq_intervalIntegral]
    refine intervalIntegral.integral_congr_ae ?_
    let g : ℝ → ℝ := (f - hatInterpL2 m F : Lp ℝ 2 unitIccMeasure)
    have hae : g =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun y ↦ F y - hatInterp m F y := by
      rw [← unitIccMeasure_eq_Ioc]
      filter_upwards [Lp.coeFn_sub f (hatInterpL2 m F), (deriv2SeriesFun_ae_eq hs hf).symm,
        coeFn_hatInterpL2 m F] with y hsub hF hI
      change (f - hatInterpL2 m F : Lp ℝ 2 unitIccMeasure) y = _
      rw [hsub, Pi.sub_apply, hF, hI]
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_imp_of_ae_restrict hae] with y hy hy_mem
    change ⟪g y, g y⟫_ℝ = _; simp [hy hy_mem, sq]
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / (m + 1 : ℝ)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hsplit := (intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m + 1)
    (f := fun y ↦ (F y - hatInterp m F y) ^ 2) (μ := volume) fun k _ ↦
      (((hF_cont.sub hI_cont).pow 2).intervalIntegrable _ _)).symm
  rw [show p 0 = 0 by simp [p], show p (m + 1) = 1 by simp [p, div_self hm1]] at hsplit
  exact (norm_sub_deriv2Proj_sq_le_of_mem_span_hatFunL2 m f (hatInterpL2 m F) hmem).trans_eq
    (hnorm.trans hsplit)

/-- Discretization error bound `‖f - deriv2Proj m f‖ ^ 2 ≤ ‖f'‖_{L²}² / (2 (m + 1)²)` for
`f ∈ deriv2SourceSet s ρ` with `3 / 4 < s`. -/
theorem norm_sub_deriv2Proj_sq_le_deriv (m : ℕ) {s ρ : ℝ} (hs : 3 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤
      (∫ x in (0 : ℝ)..1, (deriv2SeriesDerivFun f x) ^ 2) / (2 * (m + 1 : ℝ) ^ 2) := by
  let F := deriv2SeriesFun f; let F' := deriv2SeriesDerivFun f
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / (m + 1 : ℝ)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hF'_cont := continuous_deriv2SeriesDerivFun hs hf
  have hk_bound : ∀ k ∈ Finset.range (m + 1),
      ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 ≤
        (1 / (2 * (m + 1 : ℝ) ^ 2)) * ∫ t in p k..p (k + 1), (F' t) ^ 2 := fun k hk ↦ by
    have hpk_lt : p k < p (k + 1) := by
      simp only [p]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k)
        (by positivity)
    have hcongr : ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 =
        ∫ y in p k..p (k + 1),
          (F y - (F (p k) + ((F (p (k + 1)) - F (p k)) / (p (k + 1) - p k)) * (y - p k))) ^ 2 :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hpk_lt.le] at hy
        rw [hatInterp_eq_secant m (deriv2SeriesFun_zero f) (deriv2SeriesFun_one f)
          (Finset.mem_range.1 hk) hy.1 hy.2]
    have hlen : (p (k + 1) - p k) ^ 2 / 2 = 1 / (2 * (m + 1 : ℝ) ^ 2) := by
      simp only [p]; push_cast; field_simp [hm1]; ring
    rw [hcongr, ← hlen]
    exact secant_subinterval_sq_le_deriv hpk_lt
      (fun x _ ↦ hasDerivAt_deriv2SeriesFun hs hf x) hF'_cont.continuousOn
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m + 1)
    (f := fun t ↦ (F' t) ^ 2) (μ := volume) fun k _ ↦ (hF'_cont.pow 2).intervalIntegrable _ _
  rw [show p 0 = 0 by simp [p], show p (m + 1) = 1 by simp [p, div_self hm1]] at hsplit
  calc ‖f - deriv2Proj m f‖ ^ 2
      ≤ ∑ k ∈ Finset.range (m + 1), ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 :=
        norm_sub_deriv2Proj_sq_le_hatInterp_sum m hs hf
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          (1 / (2 * (m + 1 : ℝ) ^ 2)) * ∫ t in p k..p (k + 1), (F' t) ^ 2 :=
        Finset.sum_le_sum hk_bound
    _ = (∫ x in (0 : ℝ)..1, (F' x) ^ 2) / (2 * (m + 1 : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, hsplit]; ring

/-- Uniform source-set discretization bound `‖f - deriv2Proj m f‖ ^ 2 ≤ ρ ^ 2 / (2 (m + 1)²)` for
`f ∈ deriv2SourceSet s ρ` with `3 / 4 < s`. -/
theorem norm_sub_deriv2Proj_sq_le (m : ℕ) {s ρ : ℝ} (hs : 3 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤ ρ ^ 2 / (2 * (m + 1 : ℝ) ^ 2) :=
  (norm_sub_deriv2Proj_sq_le_deriv m hs hf).trans
    (div_le_div_of_nonneg_right (intervalIntegral_deriv2SeriesDerivFun_sq_le hs hf) (by positivity))

/-- Improved `O((m + 1)⁻⁴)` discretization bound in terms of `‖f''‖_{L²}²` when `5 / 4 < s`. -/
theorem norm_sub_deriv2Proj_sq_le_secondDeriv (m : ℕ) {s ρ : ℝ} (hs : 5 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤
      (∫ x in (0 : ℝ)..1, (deriv2SeriesSecondDerivFun f x) ^ 2) / (4 * (m + 1 : ℝ) ^ 4) := by
  let F := deriv2SeriesFun f; let F'' := deriv2SeriesSecondDerivFun f
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / (m + 1 : ℝ)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hs1 : 3 / 4 < s := by linarith
  have hF''_cont := continuous_deriv2SeriesSecondDerivFun hs hf
  have hk_bound : ∀ k ∈ Finset.range (m + 1),
      ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 ≤
        (1 / (4 * (m + 1 : ℝ) ^ 4)) * ∫ t in p k..p (k + 1), (F'' t) ^ 2 := fun k hk ↦ by
    have hpk_lt : p k < p (k + 1) := by
      simp only [p]; exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k)
        (by positivity)
    have hcongr : ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 =
        ∫ y in p k..p (k + 1),
          (F y - (F (p k) + ((F (p (k + 1)) - F (p k)) / (p (k + 1) - p k)) * (y - p k))) ^ 2 :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hpk_lt.le] at hy
        rw [hatInterp_eq_secant m (deriv2SeriesFun_zero f) (deriv2SeriesFun_one f)
          (Finset.mem_range.1 hk) hy.1 hy.2]
    have hlen : (p (k + 1) - p k) ^ 4 / 4 = 1 / (4 * (m + 1 : ℝ) ^ 4) := by
      simp only [p]; push_cast; field_simp [hm1]; ring
    rw [hcongr, ← hlen]
    exact secant_subinterval_sq_le_secondDeriv hpk_lt
      (fun x _ ↦ hasDerivAt_deriv2SeriesFun hs1 hf x)
      (fun x _ ↦ hasDerivAt_deriv2SeriesDerivFun hs hf x) hF''_cont.continuousOn
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m + 1)
    (f := fun t ↦ (F'' t) ^ 2) (μ := volume) fun k _ ↦ (hF''_cont.pow 2).intervalIntegrable _ _
  rw [show p 0 = 0 by simp [p], show p (m + 1) = 1 by simp [p, div_self hm1]] at hsplit
  calc ‖f - deriv2Proj m f‖ ^ 2
      ≤ ∑ k ∈ Finset.range (m + 1), ∫ y in p k..p (k + 1), (F y - hatInterp m F y) ^ 2 :=
        norm_sub_deriv2Proj_sq_le_hatInterp_sum m hs1 hf
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          (1 / (4 * (m + 1 : ℝ) ^ 4)) * ∫ t in p k..p (k + 1), (F'' t) ^ 2 :=
        Finset.sum_le_sum hk_bound
    _ = (∫ x in (0 : ℝ)..1, (F'' x) ^ 2) / (4 * (m + 1 : ℝ) ^ 4) := by
        rw [← Finset.mul_sum, hsplit]; ring

/-- Uniform `O((m + 1)⁻⁴)` discretization bound `‖f - deriv2Proj m f‖ ^ 2 ≤ ρ ^ 2 / (4 (m + 1)⁴)`
for `f ∈ deriv2SourceSet s ρ` with `5 / 4 < s`. -/
theorem norm_sub_deriv2Proj_sq_le_of_gt_five_fourths (m : ℕ) {s ρ : ℝ} (hs : 5 / 4 < s)
    {f : Lp ℝ 2 unitIccMeasure} (hf : f ∈ deriv2SourceSet s ρ) :
    ‖f - deriv2Proj m f‖ ^ 2 ≤ ρ ^ 2 / (4 * (m + 1 : ℝ) ^ 4) :=
  (norm_sub_deriv2Proj_sq_le_secondDeriv m hs hf).trans
    (div_le_div_of_nonneg_right (intervalIntegral_deriv2SeriesSecondDerivFun_sq_le hs hf)
      (by positivity))

end DiscretizationBounds

end Papers.arxiv_2401_16250
