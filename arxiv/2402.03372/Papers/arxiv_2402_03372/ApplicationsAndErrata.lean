module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Saleh, "On a Simple Continuation for
   Partial Sums", arXiv:2402.03372 (v1), https://arxiv.org/abs/2402.03372. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2402_03372.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Applications of Partial-Sum Continuations and Source Discrepancies

This module formalizes Section 4 of Kamal Saleh's *On a Simple Continuation for Partial Sums*
(`arXiv:2402.03372v1`), together with compiling counterexamples documenting sign and coefficient
discrepancies in the compiled source text (`README.md#formalization-notes`).

## Main declarations

- Section 4.1 (`ref.tex:111-120`): `harmonicCont_eq_tsum`, `harmonicCont_nat_eq_harmonic`,
  `harmonicCont_eq_digamma_add_eulerMascheroni`, `genHarmonicCont_eq_zeta_sub_tsum`,
  `genHarmonicCont_eq_zeta_sub_hurwitzZeta`, `altHarmonicCont_eq_tsum`,
  `altHarmonicCont_nat_eq_sum`, `altHarmonicCont_half_int`, `altHarmonicCont_reflection`,
  `exists_altHarmonicCont_root_in_Ioo`, `theorem_4_1_altHarmonicCont_root_asymptotics`,
  `theorem_4_1_altHarmonicCont_root_fract`.
- Section 4.2 (`ref.tex:121-126`): `euler_maclaurin_first_order_int`,
  `integral_derivApprox_eq_integral`.
- Section 4.3 (`ref.tex:127-154`): `antidiffContSumLower_eq_antidiffContSum`,
  `antidiffContSum_int_interval`, `antidiffContSum_one_eq`, `antidiffContSum_quadratic_eq`,
  `integral_harmonicCont_zero_one`, `antidiffContSum_inv_eq`, `antidiffContSum_inv_eq_log_Gamma`,
  `integral_genHarmonicCont_zero_one`, `antidiffContSum_inv_pow_eq`,
  `bernoulli_powerSeries_contSum`, `bernoulli_shifted_powerSeries_contSum`.
- Compiling source discrepancy counterexamples (`ref.tex:65, 94, 100, 102, 149`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_03372

/-! ### Auxiliary summability, sign, trigonometric, and digamma helpers -/

private lemma sum_range_sub_self (G : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (G (k + 1) - G k)) = G N - G 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_range_sub_add_one (g : ℝ → ℝ) (c : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (g ((k : ℝ) + c + 1) - g ((k : ℝ) + c))) = g (c + (N : ℝ)) - g c := by
  rw [show (∑ k ∈ Finset.range N, (g ((k : ℝ) + c + 1) - g ((k : ℝ) + c))) =
    ∑ k ∈ Finset.range N, (g (((k + 1 : ℕ) : ℝ) + c) - g ((k : ℝ) + c)) from
    Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf,
    sum_range_sub_self (fun k : ℕ ↦ g ((k : ℝ) + c)) N]; simp [add_comm]

private lemma tendsto_inv_pow_add_const_zero (c : ℝ) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun N : ℕ ↦ (((N : ℝ) + c) ^ p)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hp).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c))))

private lemma hasSum_inv_pow_sub_add_one {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p ≠ 0) :
    HasSum (fun k : ℕ ↦ (((k : ℝ) + c) ^ p)⁻¹ - (((k : ℝ) + c + 1) ^ p)⁻¹) ((c ^ p)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [show ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((((k : ℝ) + c) ^ p)⁻¹ - (((k : ℝ) + c + 1) ^ p)⁻¹)) =
        (c ^ p)⁻¹ - (((N : ℝ) + c) ^ p)⁻¹ from fun N ↦ by
      have h := sum_range_sub_add_one (fun t : ℝ ↦ (t ^ p)⁻¹) c N
      rw [show (∑ k ∈ Finset.range N, ((((k : ℝ) + c) ^ p)⁻¹ - (((k : ℝ) + c + 1) ^ p)⁻¹)) =
        -(∑ k ∈ Finset.range N, ((((k : ℝ) + c + 1) ^ p)⁻¹ - (((k : ℝ) + c) ^ p)⁻¹)) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, h]; ring]
    simpa using (tendsto_const_nhds (x := (c ^ p)⁻¹)).sub (tendsto_inv_pow_add_const_zero c hp)
  · exact fun _ ↦ sub_nonneg.mpr
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) p))

private lemma neg_one_pow_two_mul_add_one (j : ℕ) : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]

private lemma neg_one_pow_two_mul_add_two (j : ℕ) : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ, neg_one_pow_two_mul_add_one]; norm_num

private lemma cot_neg_eq (θ : ℝ) : Real.cot (-θ) = -Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg]; ring

private lemma cot_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    Real.cot (θ + (k : ℝ) * Real.pi) = Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  field_simp [zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]

private lemma tendsto_add_int_add_one {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) (m : ℤ) :
    Tendsto (fun N : ℕ ↦ f ((N : ℝ) + (m : ℝ) + 1)) atTop (𝓝 L) := by
  let d : ℕ := (-m).toNat; let c : ℕ := ((d : ℤ) + m).toNat
  have hcd : (c : ℤ) = (d : ℤ) + m := Int.toNat_of_nonneg (by omega)
  rw [← tendsto_add_atTop_iff_nat d]
  refine (hf.comp (tendsto_add_atTop_nat c)).congr fun N ↦ ?_
  have hr : (((N + c : ℕ) : ℤ) : ℝ) = (((N + d : ℕ) : ℤ) + m : ℝ) := by
    exact_mod_cast (show ((N + c : ℕ) : ℤ) = ((N + d : ℕ) : ℤ) + m by push_cast; omega)
  simp only [Int.cast_natCast] at hr; dsimp only [Function.comp_apply]; rw [hr]

private lemma summable_inv_nat_add_one_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ m)⁻¹ :=
  ((Real.summable_one_div_nat_pow.mpr (by exact_mod_cast (by omega : 1 < m))).comp_injective
    (add_left_injective 1)).congr fun k ↦ by
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]

private lemma riemannZeta_nat_re_eq_tsum {m : ℕ} (hm : 2 ≤ m) :
    (riemannZeta m).re = ∑' k : ℕ, (((k : ℝ) + 1) ^ m)⁻¹ := by
  have hz := congrArg Complex.re
    (zeta_eq_tsum_one_div_nat_add_one_cpow (s := (m : ℂ)) (by simp [show 1 < m by omega]))
  rw [show (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (m : ℂ)) =
    fun n : ℕ ↦ (((((n : ℝ) + 1) ^ m)⁻¹ : ℝ) : ℂ) from by
    ext n; rw [Complex.cpow_natCast]; push_cast; ring_nf,
    ← Complex.ofReal_tsum, Complex.ofReal_re] at hz; exact hz

private lemma tendsto_sum_range_const_mul {g : ℕ → ℕ → ℝ} {L : ℝ}
    (hg : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ g N k) atTop (𝓝 L)) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range n, g N k) atTop (𝓝 ((n : ℝ) * L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ,
      show ((n + 1 : ℕ) : ℝ) * L = (n : ℝ) * L + L by push_cast; ring]
    exact ih.add (hg n)

private lemma real_digamma_two_mul {x : ℝ} (hx : ∀ m : ℕ, 2 * x ≠ -(m : ℝ)) :
    Real.digamma (2 * x) =
      (1 / 2) * (Real.digamma x + Real.digamma (x + 1 / 2)) + Real.log 2 := by
  have hd := congrArg Complex.re (Complex.digamma_two_mul (s := (x : ℂ)) fun m hm ↦
    hx m (by exact_mod_cast hm))
  rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
    show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) by simp, Complex.digamma_ofReal,
    Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_re] at hd
  exact hd

private lemma real_digamma_one_sub {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Real.digamma (1 - x) = Real.digamma x + Real.pi * Real.cot (Real.pi * x) := by
  have hr := congrArg Complex.re (Complex.digamma_one_sub (s := (x : ℂ)) fun n h ↦
    hx n (by exact_mod_cast h))
  have hcot : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) =
      ((Real.pi * Real.cot (Real.pi * x) : ℝ) : ℂ) := by
    rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul, Real.cot_eq_cos_div_sin]
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, hcot, Complex.digamma_ofReal,
    Complex.digamma_ofReal, ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_re] at hr
  exact hr

private lemma integrableOn_tsum_Ioc_of_norm_le {p q : ℝ} {g : ℕ → ℝ → ℝ}
    (hmeas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Set.Ioc p q)))
    {u : ℕ → ℝ} (hu : Summable u)
    (hbae : ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc p q), ‖g k t‖ ≤ u k) :
    IntegrableOn (fun t : ℝ ↦ ∑' k : ℕ, g k t) (Set.Ioc p q) volume := by
  have hall := ae_all_iff.mpr hbae
  have haes : AEStronglyMeasurable (fun t : ℝ ↦ ∑' k : ℕ, g k t)
      (volume.restrict (Set.Ioc p q)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hmeas k)
      (by filter_upwards [hall] with t ht
          exact (Summable.of_norm_bounded hu ht).hasSum.tendsto_sum_nat)
  refine (integrableOn_const (C := ∑' k : ℕ, u k) (hs := measure_Ioc_lt_top.ne)).mono' haes ?_
  filter_upwards [hall] with t ht
  exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hu ht).norm).trans
    ((Summable.of_norm_bounded hu ht).norm.tsum_le_tsum ht hu)

private lemma intervalIntegral_tsum_of_norm_le {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ k : ℕ, Continuous (g k)) (a b : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ t ∈ Set.uIcc a b, ‖g k t‖ ≤ u k) :
    IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, g k t) volume a b ∧
    HasSum (fun k : ℕ ↦ ∫ t in a..b, g k t) (∫ t in a..b, ∑' k : ℕ, g k t) := by
  have haux : ∀ p q : ℝ, p ≤ q → (∀ k : ℕ, ∀ t ∈ Set.uIcc p q, ‖g k t‖ ≤ u k) →
      IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, g k t) volume p q ∧
      HasSum (fun k : ℕ ↦ ∫ t in p..q, g k t) (∫ t in p..q, ∑' k : ℕ, g k t) := by
    intro p q hpq hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    simp_rw [intervalIntegral.integral_of_le hpq]
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Set.Ioc p q)) :=
      fun k ↦ (hg_cont k).aestronglyMeasurable
    have hbae : ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc p q), ‖g k t‖ ≤ u k := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hb k t (by rw [Set.uIcc_of_le hpq]; exact Set.Ioc_subset_Icc_self ht)
    refine ⟨integrableOn_tsum_Ioc_of_norm_le hmeas hu hbae,
      MeasureTheory.hasSum_integral_of_dominated_convergence (fun k _ ↦ u k)
        hmeas hbae (Filter.Eventually.of_forall fun _ ↦ hu)
        (integrableOn_const (C := ∑' k : ℕ, u k) (hs := measure_Ioc_lt_top.ne)) ?_⟩
    filter_upwards [ae_all_iff.mpr hbae] with t ht; exact (Summable.of_norm_bounded hu ht).hasSum
  rcases le_total a b with hle | hle
  · exact haux a b hle hbound
  · obtain ⟨hii, hhas⟩ := haux b a hle fun k t ht ↦ hbound k t (Set.uIcc_comm b a ▸ ht)
    rw [intervalIntegral.integral_symm b a]; simp_rw [intervalIntegral.integral_symm b a]
    exact ⟨hii.symm, hhas.neg⟩

private lemma continuousOn_polygamma_add_one (m : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ContinuousOn (fun t : ℝ ↦ Real.polygamma m (t + 1)) (Set.uIcc a b) := by
  intro t ht; rw [Set.uIcc_eq_union] at ht
  have ht_gt : -1 < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  exact ((Real.differentiableAt_polygamma m (x := t + 1) fun k ↦ by linarith).continuousAt.comp
    (f := fun s : ℝ ↦ s + 1) (by fun_prop)).continuousWithinAt

/-- Evaluation of `contSumOne f L` at a natural number `n` when `f (k + 1) → L` as `k → ∞` and
the defining difference series is summable. -/
private theorem contSumOne_nat_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) (n : ℕ)
    (hsumm : Summable fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1)) :
    contSumOne f L (n : ℝ) = ∑ k ∈ Finset.range n, f ((k : ℝ) + 1) := by
  rw [contSumOne_def]
  have hpart (N : ℕ) :
      (∑ k ∈ Finset.range N, (f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) =
        (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) -
          ∑ k ∈ Finset.range n, f (((N + k : ℕ) : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib,
      show (∑ k ∈ Finset.range N, f ((k : ℝ) + (n : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, f (((n + k : ℕ) : ℝ) + 1) from
        Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf]
    have h1 := Finset.sum_range_add (fun m : ℕ ↦ f ((m : ℝ) + 1)) N n
    have h2 := Finset.sum_range_add (fun m : ℕ ↦ f ((m : ℝ) + 1)) n N
    rw [Nat.add_comm N n] at h1; linarith
  have ht1 : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1)))
      atTop (𝓝 ((∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) - (n : ℝ) * L)) := by
    simp_rw [hpart]
    exact (tendsto_const_nhds (x := ∑ k ∈ Finset.range n, f ((k : ℝ) + 1))).sub
      (tendsto_sum_range_const_mul (fun k ↦ hf.comp (tendsto_add_atTop_nat k)) n)
  linarith [tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ht1]

/-! ### Section 4.1: Analytic Continuations -/

/-- Series representation $H_x = \sum_{k=0}^\infty \frac{x}{(k+1)(k+1+x)}$ for
$x \notin \{-1, -2, \dots\}$. -/
theorem harmonicCont_eq_tsum {x : ℝ} (hx : ∀ k : ℕ, (k : ℝ) + 1 + x ≠ 0) :
    harmonicCont x = ∑' k : ℕ, x / (((k : ℝ) + 1) * ((k : ℝ) + 1 + x)) := by
  rw [harmonicCont_def, contSumOne_def, zero_mul, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hkx' : (k : ℝ) + 1 + x ≠ 0 := hx k
  have hkx : (k : ℝ) + x + 1 ≠ 0 := by rw [add_right_comm]; exact hkx'
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, hkx, hkx']; ring

/-- Summability of the defining difference series of `harmonicCont x` away from negative
integers. -/
theorem summable_harmonicCont_term {x : ℝ} (hx : ∀ k : ℕ, (k : ℝ) + 1 + x ≠ 0) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + x + 1)⁻¹ := by
  rw [show (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + x + 1)⁻¹) =
    fun k : ℕ ↦ x / (((k : ℝ) + 1) * ((k : ℝ) + 1 + x)) from funext fun k ↦ by
    have hkx' : (k : ℝ) + 1 + x ≠ 0 := hx k
    have hkx : (k : ℝ) + x + 1 ≠ 0 := by rw [add_right_comm]; exact hkx'
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, hkx, hkx']; ring]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  have hshift : Summable fun k : ℕ ↦
      x / ((((k + N : ℕ) : ℝ) + 1) * (((k + N : ℕ) : ℝ) + 1 + x)) := by
    refine Summable.of_norm_bounded
      ((summable_inv_nat_add_one_pow le_rfl).mul_left (2 * |x|)) fun k ↦ ?_
    have hkN : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left N k)
    have hk1_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
    have hhalf : (((k + N : ℕ) : ℝ) + 1) / 2 ≤ ((k + N : ℕ) : ℝ) + 1 + x := by
      linarith [neg_abs_le x]
    have hden2_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 + x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk1_pos, abs_of_pos hden2_pos]
    have hk_le : (k : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) + 1 := by push_cast; linarith
    calc |x| / ((((k + N : ℕ) : ℝ) + 1) * (((k + N : ℕ) : ℝ) + 1 + x)) ≤
          |x| / ((((k : ℝ) + 1) ^ 2) / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg x) (by positivity) (by nlinarith)
      _ = 2 * |x| * (((k : ℝ) + 1) ^ 2)⁻¹ := by field_simp
  rw [← summable_nat_add_iff N]; exact hshift.congr fun k ↦ by push_cast; ring_nf

private lemma real_digamma_eq_gaussSeries {y : ℝ} (hy : 0 < y) :
    Real.digamma y =
      -Real.eulerMascheroniConstant + ∑' n : ℕ, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + y)⁻¹) := by
  have hgauss := congrArg Complex.re (Complex.digamma_eq_gaussSeries (s := (y : ℂ)) fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith)
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    show (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) - 1 / ((y : ℂ) + (n : ℂ)))) =
      fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + y)⁻¹ : ℝ) : ℂ) from by ext n; push_cast; ring_nf,
    ← Complex.ofReal_tsum, Complex.ofReal_re] at hgauss; exact hgauss

private lemma summable_real_gaussSeries {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + y)⁻¹ :=
  (summable_harmonicCont_term (x := y - 1) fun k ↦ by linarith).congr fun k ↦ by ring_nf

private lemma real_digamma_sub_digamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.digamma b - Real.digamma a = ∑' j : ℕ, (((j : ℝ) + a)⁻¹ - ((j : ℝ) + b)⁻¹) := by
  rw [real_digamma_eq_gaussSeries hb, real_digamma_eq_gaussSeries ha]
  have hsub := (summable_real_gaussSeries hb).tsum_sub (summable_real_gaussSeries ha)
  rw [show (∑' j : ℕ, ((((j : ℝ) + 1)⁻¹ - ((j : ℝ) + b)⁻¹) -
    (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + a)⁻¹))) =
    ∑' j : ℕ, (((j : ℝ) + a)⁻¹ - ((j : ℝ) + b)⁻¹) from tsum_congr fun j ↦ by ring] at hsub
  linarith

/-- At natural numbers $n$, `harmonicCont n` agrees with the $n$-th harmonic number. -/
theorem harmonicCont_nat_eq_harmonic (n : ℕ) : harmonicCont (n : ℝ) = (harmonic n : ℝ) := by
  rw [harmonicCont_def, contSumOne_nat_of_tendsto
    (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div _) n
    (summable_harmonicCont_term fun k ↦ by positivity), harmonic, Rat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Digamma identity $H_x = \psi(x + 1) + \gamma$ for all $x > -1$. -/
theorem harmonicCont_eq_digamma_add_eulerMascheroni {x : ℝ} (hx : -1 < x) :
    harmonicCont x = Real.digamma (x + 1) + Real.eulerMascheroniConstant := by
  have hgauss := real_digamma_eq_gaussSeries (by linarith : 0 < x + 1)
  rw [show (∑' n : ℕ, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + (x + 1))⁻¹)) =
    ∑' n : ℕ, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + x + 1)⁻¹) from tsum_congr fun n ↦ by ring_nf] at hgauss
  rw [harmonicCont_def, contSumOne_def]; linarith

/-- Series representation $H_x^{(m)} = \zeta(m) - \sum_{k=0}^\infty \frac{1}{(k + 1 + x)^m}$
for integers $m \ge 2$ and $x > 0$. -/
theorem genHarmonicCont_eq_zeta_sub_tsum {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    genHarmonicCont m x = (riemannZeta m).re - ∑' k : ℕ, (((k : ℝ) + 1 + x) ^ m)⁻¹ := by
  have hsum1 := summable_inv_nat_add_one_pow hm
  have hsum2 : Summable fun k : ℕ ↦ (((k : ℝ) + x + 1) ^ m)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)) hsum1
  rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add, hsum1.tsum_sub hsum2,
    riemannZeta_nat_re_eq_tsum hm]; congr 1; exact tsum_congr fun k ↦ by ring_nf

/-- Hurwitz zeta representation $H_x^{(m)} = \zeta(m) - \zeta(m, x) + \frac{1}{x^m}$ for
integers $m \ge 2$ and $0 < x \le 1$. -/
theorem genHarmonicCont_eq_zeta_sub_hurwitzZeta {m : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    genHarmonicCont m x =
      (riemannZeta m).re - (HurwitzZeta.hurwitzZeta (x : UnitAddCircle) m).re + (x ^ m)⁻¹ := by
  have hhurw := congrArg Complex.re
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := x) ⟨hx0.le, hx1⟩ (s := (m : ℂ))
      (by simp [show 1 < m by omega])).tsum_eq
  rw [show (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + (x : ℂ)) ^ (m : ℂ)) =
    fun n : ℕ ↦ (((((n : ℝ) + x) ^ m)⁻¹ : ℝ) : ℂ) from by
    ext n; rw [Complex.cpow_natCast]; push_cast; ring_nf,
    ← Complex.ofReal_tsum, Complex.ofReal_re] at hhurw
  have hs0 : Summable fun n : ℕ ↦ (((n : ℝ) + x) ^ m)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m))
      (summable_inv_nat_add_one_pow hm)
  rw [hs0.tsum_eq_zero_add] at hhurw; simp only [Nat.cast_zero, zero_add] at hhurw
  rw [show (∑' i : ℕ, ((((i + 1 : ℕ) : ℝ) + x) ^ m)⁻¹) =
    ∑' i : ℕ, (((i : ℝ) + 1 + x) ^ m)⁻¹ from tsum_congr fun i ↦ by push_cast; ring_nf] at hhurw
  rw [genHarmonicCont_eq_zeta_sub_tsum hm hx0]; linarith

private lemma altHarmonic_pair_eq (j : ℕ) {y : ℝ} (hy : 0 < y) :
    (-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + y) +
      (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + y) =
      (-1 / 2) * (((j : ℝ) + (y + 1) / 2)⁻¹ - ((j : ℝ) + (y + 2) / 2)⁻¹) := by
  field_simp [show 2 * (j : ℝ) + 1 + y ≠ 0 by positivity,
    show 2 * (j : ℝ) + 2 + y ≠ 0 by positivity,
    show (j : ℝ) + (y + 1) / 2 ≠ 0 by positivity, show (j : ℝ) + (y + 2) / 2 ≠ 0 by positivity]
  rw [neg_one_pow_two_mul_add_one, neg_one_pow_two_mul_add_two]; ring

private lemma summable_altHarmonic_pair {y : ℝ} (hy : 0 < y) :
    Summable fun j : ℕ ↦ (-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + y) +
      (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + y) :=
  (((summable_real_gaussSeries (y := (y + 2) / 2) (by positivity)).sub
    (summable_real_gaussSeries (y := (y + 1) / 2) (by positivity))).mul_left (-1 / 2)).congr
    fun j ↦ by rw [altHarmonic_pair_eq j hy]; ring

/-- Paired alternating series representation of $\bar{H}_x$ for $x > 0$:
$\bar{H}_x = \ln 2 + \cos(\pi x) \sum_{j=0}^\infty
\left(\frac{(-1)^{2j+1}}{2j+1+x} + \frac{(-1)^{2j+2}}{2j+2+x}\right)$. -/
theorem altHarmonicCont_eq_tsum {x : ℝ} (hx : 0 < x) :
    altHarmonicCont x = Real.log 2 + Real.cos (Real.pi * x) *
      ∑' j : ℕ, ((-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + x) +
        (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + x)) := by
  rw [altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx.ne')]
  have hdiff :=
    real_digamma_sub_digamma (by linarith : 0 < (x + 1) / 2) (by linarith : 0 < (x + 2) / 2)
  have hrec : Real.digamma ((x + 2) / 2) = Real.digamma (x / 2) + 2 / x := by
    rw [show (x + 2) / 2 = x / 2 + 1 by ring, Real.digamma_apply_add_one fun m ↦ by linarith]
    field_simp
  simp_rw [altHarmonic_pair_eq _ hx, tsum_mul_left]; rw [← hdiff, hrec]; ring_nf

/-- Value of $\bar{H}_1 = 1$. -/
theorem altHarmonicCont_one : altHarmonicCont 1 = 1 := by
  rw [altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  have hdup := real_digamma_two_mul (x := 1 / 2) (by intro m; linarith)
  rw [show 2 * ((1 : ℝ) / 2) = 1 by norm_num, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at hdup
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one, Real.cos_pi]; linarith

/-- At natural numbers $n$, $\bar{H}_n = \sum_{k=1}^n \frac{(-1)^{k+1}}{k}$. -/
theorem altHarmonicCont_nat_eq_sum (n : ℕ) :
    altHarmonicCont (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : altHarmonicCont ((n + 1 : ℕ) : ℝ) =
        altHarmonicCont (n : ℝ) + (-1 : ℝ) ^ (n + 2) / ((n + 1 : ℕ) : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [altHarmonicCont_one]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [altHarmonicCont_eq_tsum hnp1_pos, altHarmonicCont_eq_tsum hn_pos,
          show Real.pi * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.pi by ring,
          Real.cos_nat_mul_pi, show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring,
          Real.cos_nat_mul_pi]
        set U : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + (n : ℝ)) +
          (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + (n : ℝ))
        set S : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + ((n + 1 : ℕ) : ℝ)) +
          (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + ((n + 1 : ℕ) : ℝ))
        have htel := ((hasSum_inv_pow_sub_add_one (by positivity : 0 < ((n : ℝ) + 1) / 2)
          one_ne_zero).mul_left (1 / 2)).tsum_eq
        have htel_eq : (∑' j : ℕ, (((2 * (j : ℝ) + 1 + (n : ℝ))⁻¹) -
            ((2 * (j : ℝ) + 3 + (n : ℝ))⁻¹))) = ((n : ℝ) + 1)⁻¹ := by
          rw [show (fun j : ℕ ↦ (((2 * (j : ℝ) + 1 + (n : ℝ))⁻¹) -
              ((2 * (j : ℝ) + 3 + (n : ℝ))⁻¹))) = fun j : ℕ ↦ (1 / 2) *
              ((((j : ℝ) + ((n : ℝ) + 1) / 2) ^ 1)⁻¹ -
                (((j : ℝ) + ((n : ℝ) + 1) / 2 + 1) ^ 1)⁻¹) from funext fun j ↦ by
              simp only [pow_one]; field_simp [show 2 * (j : ℝ) + 1 + (n : ℝ) ≠ 0 by positivity,
                show 2 * (j : ℝ) + 3 + (n : ℝ) ≠ 0 by positivity]; ring, htel]
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        have hadd : (∑' j : ℕ, (U j + S j)) = -(((n : ℝ) + 1)⁻¹) := by
          rw [show (fun j : ℕ ↦ U j + S j) = fun j : ℕ ↦ -(((2 * (j : ℝ) + 1 + (n : ℝ))⁻¹) -
              ((2 * (j : ℝ) + 3 + (n : ℝ))⁻¹)) from funext fun j ↦ by
              dsimp [U, S]; rw [neg_one_pow_two_mul_add_one, neg_one_pow_two_mul_add_two]
              push_cast; ring, tsum_neg, htel_eq]
        rw [(summable_altHarmonic_pair hn_pos).tsum_add
          (summable_altHarmonic_pair hnp1_pos)] at hadd
        have hU : (∑' j : ℕ, U j) = -(((n : ℝ) + 1)⁻¹) - ∑' j : ℕ, S j := by
          dsimp [U, S] at hadd ⊢; linarith
        rw [hU, show (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n by rw [pow_succ]; ring,
          show (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n by rw [pow_succ, pow_succ]; ring]
        push_cast; ring
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Half-integer identity $\bar{H}_{k + 1/2} = \ln 2$ for every $k \in \mathbb{Z}$. -/
theorem altHarmonicCont_half_int (k : ℤ) : altHarmonicCont ((k : ℝ) + 1 / 2) = Real.log 2 := by
  have hne : (k : ℝ) + 1 / 2 ≠ 0 := fun h ↦ by
    have h2 : (2 * k + 1 : ℤ) = 0 := by
      exact_mod_cast (show ((2 * k + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
    omega
  rw [altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    show Real.pi * ((k : ℝ) + 1 / 2) = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
    Real.cos_add_int_mul_pi, Real.cos_pi_div_two]; ring

/-- Reflection formula for the alternating harmonic continuation (`ref.tex:119`):
$\bar{H}_x - \bar{H}_{2 - x} =
\pi \cot(\pi x) - \frac{x^2 - 2x + 2}{x(x^2 - 3x + 2)}\cos(\pi x)$. -/
theorem altHarmonicCont_reflection {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    altHarmonicCont x - altHarmonicCont (2 - x) =
      Real.pi * Real.cot (Real.pi * x) -
        ((x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))) * Real.cos (Real.pi * x) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hx1 : x ≠ 1 := by simpa using hx 1
  have hx2 : x ≠ 2 := by simpa using hx 2
  have h2x0 : 2 - x ≠ 0 := sub_ne_zero.mpr hx2.symm
  rw [altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
    altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2x0),
    show Real.pi * (2 - x) = 2 * Real.pi - Real.pi * x by ring, Real.cos_two_pi_sub]
  have hdup1 : (1 / 2) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) =
      Real.digamma x - Real.digamma (x / 2) - Real.log 2 := by
    have hd := real_digamma_two_mul (x := x / 2) fun m hm ↦ hx (-m) (by push_cast; linarith)
    rw [show 2 * (x / 2) = x by ring, show x / 2 + 1 / 2 = (x + 1) / 2 by ring] at hd; linarith
  have hdup2 : (1 / 2) * (Real.digamma (((2 - x) + 1) / 2) - Real.digamma ((2 - x) / 2)) =
      Real.digamma (2 - x) - Real.digamma (1 - x / 2) - Real.log 2 := by
    have hd := real_digamma_two_mul (x := (2 - x) / 2) fun m hm ↦
      hx (2 + m) (by push_cast; linarith)
    have hs2 : (2 - x) / 2 = 1 - x / 2 := by ring
    rw [show 2 * ((2 - x) / 2) = 2 - x by ring,
      show (2 - x) / 2 + 1 / 2 = ((2 - x) + 1) / 2 by ring, hs2] at hd; rw [hs2]; linarith
  have hrefl1 : Real.digamma (2 - x) =
      Real.digamma x + Real.pi * Real.cot (Real.pi * x) + 1 / (1 - x) := by
    rw [show 2 - x = (1 - x) + 1 by ring,
      Real.digamma_apply_add_one fun m h ↦ hx (1 + m) (by push_cast; linarith),
      real_digamma_one_sub hx]
  have hrefl2 : Real.digamma (1 - x / 2) =
      Real.digamma (x / 2) + Real.pi * Real.cot (Real.pi * (x / 2)) :=
    real_digamma_one_sub fun n h ↦ hx (2 * n) (by push_cast; linarith)
  have htrig : Real.cos (Real.pi * x) * (-Real.cot (Real.pi * x) + Real.cot (Real.pi * (x / 2))) =
      Real.cot (Real.pi * x) := by
    have hsin_half : Real.sin (Real.pi * (x / 2)) ≠ 0 := by
      rw [ne_eq, Real.sin_eq_zero_iff]; rintro ⟨n, hn⟩; apply hx (2 * n)
      have hmul : (n : ℝ) = x / 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      push_cast; linarith
    have hcos_half : Real.cos (Real.pi * (x / 2)) ≠ 0 := by
      rw [ne_eq, Real.cos_eq_zero_iff]; rintro ⟨n, hn⟩; apply hx (2 * n + 1)
      have hmul : 2 * (n : ℝ) + 1 = x := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      push_cast; linarith
    rw [show Real.pi * x = 2 * (Real.pi * (x / 2)) by ring, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul]
    field_simp [hsin_half, hcos_half]; ring
  have hrat : (-1 / (1 - x) - 1 / x + 1 / (2 - x)) * Real.cos (Real.pi * x) =
      -((x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))) * Real.cos (Real.pi * x) := by
    congr 1; rw [show x * (x ^ 2 - 3 * x + 2) = x * (x - 1) * (x - 2) by ring]
    field_simp [sub_ne_zero.mpr hx1.symm, sub_ne_zero.mpr hx1, hx0, h2x0, sub_ne_zero.mpr hx2]; ring
  rw [hdup1, hdup2, hrefl1, hrefl2]
  have halg : Real.log 2 + Real.cos (Real.pi * x) *
      (Real.digamma x - Real.digamma (x / 2) - Real.log 2 - 1 / x) -
      (Real.log 2 + Real.cos (Real.pi * x) *
        (Real.digamma x + Real.pi * Real.cot (Real.pi * x) + 1 / (1 - x) -
          (Real.digamma (x / 2) + Real.pi * Real.cot (Real.pi * (x / 2))) - Real.log 2 -
          1 / (2 - x))) =
      Real.pi * (Real.cos (Real.pi * x) *
        (-Real.cot (Real.pi * x) + Real.cot (Real.pi * (x / 2)))) +
        (-1 / (1 - x) - 1 / x + 1 / (2 - x)) * Real.cos (Real.pi * x) := by ring
  rw [halg, htrig, hrat]; ring

private lemma abs_altHarmonicCont_sub_log_two_le {y : ℝ} (hy : 0 < y) :
    |altHarmonicCont y - Real.log 2| ≤ y⁻¹ := by
  rw [altHarmonicCont_eq_tsum hy, add_sub_cancel_left, abs_mul]
  have hterm_eq :
      (fun j : ℕ ↦ ((-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + y) +
        (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + y))) =
        fun j : ℕ ↦ -(((2 * (j : ℝ) + 1 + y) * (2 * (j : ℝ) + 2 + y))⁻¹) := by
    ext j; rw [neg_one_pow_two_mul_add_one, neg_one_pow_two_mul_add_two]
    field_simp [show 2 * (j : ℝ) + 1 + y ≠ 0 by positivity,
      show 2 * (j : ℝ) + 2 + y ≠ 0 by positivity]; ring
  have htel : HasSum (fun j : ℕ ↦ (((j : ℝ) + y) ^ 1)⁻¹ - (((j : ℝ) + y + 1) ^ 1)⁻¹) y⁻¹ := by
    simpa only [pow_one] using hasSum_inv_pow_sub_add_one hy one_ne_zero
  have hsum_le :
      |∑' j : ℕ, ((-1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1 + y) +
        (-1 : ℝ) ^ (2 * j + 2) / (2 * (j : ℝ) + 2 + y))| ≤ y⁻¹ := by
    rw [hterm_eq, tsum_neg, abs_neg]
    have hbound : ∀ j : ℕ, (((2 * (j : ℝ) + 1 + y) * (2 * (j : ℝ) + 2 + y))⁻¹) ≤
        ((((j : ℝ) + y) ^ 1)⁻¹ - (((j : ℝ) + y + 1) ^ 1)⁻¹) := fun j ↦ by
      rw [show (((j : ℝ) + y) ^ 1)⁻¹ - (((j : ℝ) + y + 1) ^ 1)⁻¹ =
        (((j : ℝ) + y) * ((j : ℝ) + y + 1))⁻¹ by
          simp only [pow_one]; field_simp [show (j : ℝ) + y ≠ 0 by positivity,
            show (j : ℝ) + y + 1 ≠ 0 by positivity]; ring]
      exact inv_anti₀ (by positivity) (by nlinarith)
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity), ← htel.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound htel.summable).tsum_le_tsum
      hbound htel.summable
  exact (mul_le_mul (Real.abs_cos_le_one _) hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma not_int_of_mem_neg_Ioo {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ))) (k : ℤ) : x ≠ (k : ℝ) := by
  rintro rfl; have h1 : -(n : ℤ) - 1 < k := by exact_mod_cast hx.1
  have h2 : k < -(n : ℤ) := by exact_mod_cast hx.2
  omega

private lemma abs_rat_cos_le_five_div {x c : ℝ} (hc_pos : 0 < c) (hc1 : 1 ≤ c) (hxc : x < -c) :
    |((x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))) * Real.cos (Real.pi * x)| ≤ 5 * c⁻¹ := by
  have hx1 : x < -1 := by linarith
  have hden_neg : x * (x ^ 2 - 3 * x + 2) < 0 := by
    rw [show x * (x ^ 2 - 3 * x + 2) = x * (x - 1) * (x - 2) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  have hrat : |(x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))| ≤ 5 * c⁻¹ := by
    rw [abs_div, abs_of_pos (by nlinarith), abs_of_neg hden_neg, div_le_iff₀ (neg_pos.mpr hden_neg)]
    have h3 : c * x ^ 2 ≤ -(x * (x ^ 2 - 3 * x + 2)) := by nlinarith
    have hcub : 5 * x ^ 2 ≤ 5 * c⁻¹ * (-(x * (x ^ 2 - 3 * x + 2))) := by
      calc 5 * x ^ 2 = 5 * c⁻¹ * (c * x ^ 2) := by field_simp [hc_pos.ne']
        _ ≤ 5 * c⁻¹ * (-(x * (x ^ 2 - 3 * x + 2))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsq1 : (0 : ℝ) < (x + 1) ^ 2 := sq_pos_of_neg (by linarith)
    have hsq2 : (1 : ℝ) < x ^ 2 := by nlinarith
    nlinarith
  rw [abs_mul]
  exact (mul_le_mul hrat (Real.abs_cos_le_one (Real.pi * x))
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- Existence of a zero of $\bar{H}_x$ in each negative unit interval $(-n - 1, -n)$ for $n \ge 1$
(Theorem 4.1, `ref.tex:115-120`). -/
theorem exists_altHarmonicCont_root_in_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)), altHarmonicCont x = 0 := by
  have hcont : ContinuousOn altHarmonicCont (Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ))) := fun x hx ↦ by
    have hx0 : x ≠ 0 := by simpa using not_int_of_mem_neg_Ioo hx 0
    have hpg0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
    have hd1 : ContinuousAt Real.digamma ((x + 1) / 2) := by
      rw [← hpg0]; exact (Real.differentiableAt_polygamma 0 (x := (x + 1) / 2)
        fun m h ↦ not_int_of_mem_neg_Ioo hx (-(2 * (m : ℤ) + 1))
          (by push_cast; linarith)).continuousAt
    have hd2 : ContinuousAt Real.digamma (x / 2) := by
      rw [← hpg0]; exact (Real.differentiableAt_polygamma 0 (x := x / 2)
        fun m h ↦ not_int_of_mem_neg_Ioo hx (-(2 * (m : ℤ))) (by push_cast; linarith)).continuousAt
    have heq : altHarmonicCont =ᶠ[𝓝 x] fun t : ℝ ↦ Real.log 2 + Real.cos (Real.pi * t) *
        ((1 / 2) * (Real.digamma ((t + 1) / 2) - Real.digamma (t / 2)) - 1 / t) := by
      filter_upwards [eventually_ne_nhds hx0] with t ht
      rw [altHarmonicCont_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_congr heq]; fun_prop (disch := assumption)
  have hbound_rest : ∀ x ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)),
      |altHarmonicCont (2 - x) -
        ((x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))) * Real.cos (Real.pi * x)| ≤ 7 := by
    intro x hx; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := abs_altHarmonicCont_sub_log_two_le (by linarith [hx.2] : 0 < 2 - x)
    have hlog2 : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos (Real.log_pos one_lt_two)]; linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hH2x : |altHarmonicCont (2 - x)| ≤ 2 := by
      have hinv : (2 - x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hx.2])
      linarith [abs_sub_abs_le_abs_sub (altHarmonicCont (2 - x)) (Real.log 2)]
    have hrcos := abs_rat_cos_le_five_div zero_lt_one le_rfl (by linarith [hx.2] : x < -1)
    rw [inv_one, mul_one] at hrcos
    linarith [abs_sub (altHarmonicCont (2 - x))
      (((x ^ 2 - 2 * x + 2) / (x * (x ^ 2 - 3 * x + 2))) * Real.cos (Real.pi * x))]
  obtain ⟨δ, hδ_pos, hδ_lt, hcot_big⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 8 < Real.pi * Real.cot (Real.pi * δ) := by
    have hsin_nhds : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sin
        ((by simpa using Real.continuous_sin.tendsto (0 : ℝ) :
          Tendsto Real.sin (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.two_le_pi])
    have h1 : Tendsto (fun u : ℝ ↦ Real.cos u / Real.sin u) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
        ((by simpa using Real.continuous_cos.tendsto (0 : ℝ) :
          Tendsto Real.cos (𝓝 (0 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)
        (tendsto_inv_nhdsGT_zero.comp hsin_nhds)
    have h2 : Tendsto (fun t : ℝ ↦ Real.pi * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.pi * t).tendsto (0 : ℝ) :
          Tendsto (fun t : ℝ ↦ Real.pi * t) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos Real.pi_pos ht
    have ht : Tendsto (fun t : ℝ ↦ Real.pi * Real.cot (Real.pi * t)) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [Real.cot_eq_cos_div_sin] using (Tendsto.const_mul_atTop Real.pi_pos (h1.comp h2))
    obtain ⟨δ, hδ8, hδmem⟩ := ((ht.eventually (eventually_gt_atTop 8)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨δ, hδmem.1, hδmem.2, hδ8⟩
  set a : ℝ := -(n : ℝ) - 1 + δ; set b : ℝ := -(n : ℝ) - δ
  have ha_mem : a ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)) := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)) := ⟨by linarith, by linarith⟩
  have hHa : 0 < altHarmonicCont a := by
    have hr := altHarmonicCont_reflection (not_int_of_mem_neg_Ioo ha_mem)
    have hcot_a : Real.cot (Real.pi * a) = Real.cot (Real.pi * δ) := by
      rw [show Real.pi * a = Real.pi * δ + (-(n : ℤ) - 1 : ℤ) * Real.pi by
        dsimp [a]; push_cast; ring, cot_add_int_mul_pi]
    rw [hcot_a] at hr; linarith [(abs_le.mp (hbound_rest a ha_mem)).1]
  have hHb : altHarmonicCont b < 0 := by
    have hr := altHarmonicCont_reflection (not_int_of_mem_neg_Ioo hb_mem)
    have hcot_b : Real.cot (Real.pi * b) = -Real.cot (Real.pi * δ) := by
      rw [show Real.pi * b = -(Real.pi * δ) + (-(n : ℤ) : ℤ) * Real.pi by
        dsimp [b]; push_cast; ring, cot_add_int_mul_pi, cot_neg_eq]
    rw [hcot_b] at hr; linarith [(abs_le.mp (hbound_rest b hb_mem)).2]
  have hsub : Set.Icc a b ⊆ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)) := fun x hx ↦
    ⟨by linarith [hx.1, ha_mem.1], by linarith [hx.2, hb_mem.2]⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' (by dsimp [a, b]; linarith)
    (hcont.mono hsub) ⟨hHb.le, hHa.le⟩
  exact ⟨x, hsub hxIcc, hx0⟩

/-- **Theorem 4.1 (`ref.tex:115-120`, signed fractional offset)**: For any sequence $r_n \in
(-n - 1, -n)$ of negative roots of $\bar{H}_x$,
$\lim_{n \to \infty} (r_n + n) = -\frac{1}{\pi}\arctan\!\left(\frac{\pi}{\ln 2}\right)$. -/
theorem theorem_4_1_altHarmonicCont_root_asymptotics {r : ℕ → ℝ}
    (hr_mem : ∀ n : ℕ, 1 ≤ n → r n ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)))
    (hr_root : ∀ n : ℕ, 1 ≤ n → altHarmonicCont (r n) = 0) :
    Tendsto (fun n : ℕ ↦ r n + (n : ℝ)) atTop
      (𝓝 (-(1 / Real.pi) * Real.arctan (Real.pi / Real.log 2))) := by
  let t : ℕ → ℝ := fun n ↦ -(n : ℝ) - r n
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hH_2r : Tendsto (fun n : ℕ ↦ altHarmonicCont (2 - r n)) atTop (𝓝 (Real.log 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Filter.Tendsto.squeeze' (tendsto_const_nhds (x := (0 : ℝ))) hinv_nat
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs]
    exact (abs_altHarmonicCont_sub_log_two_le (y := 2 - r n)
      (by linarith [(hr_mem n hn).2])).trans (inv_anti₀ hn_pos (by linarith [(hr_mem n hn).2]))
  have hR_lim :
      Tendsto (fun n : ℕ ↦
        (((r n) ^ 2 - 2 * r n + 2) / (r n * ((r n) ^ 2 - 3 * r n + 2))) *
          Real.cos (Real.pi * r n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Filter.Tendsto.squeeze' (tendsto_const_nhds (x := (0 : ℝ)))
      (by simpa using hinv_nat.const_mul (5 : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_rat_cos_le_five_div (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn)
      (hr_mem n hn).2
  have hcot_lim :
      Tendsto (fun n : ℕ ↦ Real.cot (Real.pi * t n)) atTop (𝓝 (Real.log 2 / Real.pi)) := by
    have hev : (fun n : ℕ ↦ Real.pi * (-Real.cot (Real.pi * t n))) =ᶠ[atTop]
        fun n : ℕ ↦ -altHarmonicCont (2 - r n) +
          (((r n) ^ 2 - 2 * r n + 2) / (r n * ((r n) ^ 2 - 3 * r n + 2))) *
            Real.cos (Real.pi * r n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hrefl := altHarmonicCont_reflection (not_int_of_mem_neg_Ioo (hr_mem n hn))
      have hcot_r : Real.cot (Real.pi * r n) = -Real.cot (Real.pi * t n) := by
        rw [show Real.pi * r n = -(Real.pi * t n) + (-(n : ℤ) : ℤ) * Real.pi by
          dsimp [t]; push_cast; ring, cot_add_int_mul_pi, cot_neg_eq]
      rw [hr_root n hn, zero_sub, hcot_r] at hrefl; linarith
    have hdiv := ((hH_2r.neg.add hR_lim).congr' hev.symm).const_mul (-(Real.pi⁻¹))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rwa [show (fun n : ℕ ↦ -(Real.pi⁻¹) * (Real.pi * (-Real.cot (Real.pi * t n)))) =
        fun n : ℕ ↦ Real.cot (Real.pi * t n) from funext fun n ↦ by field_simp [hpi],
      show -(Real.pi⁻¹) * (-Real.log 2 + 0) = Real.log 2 / Real.pi by
        rw [div_eq_mul_inv]; ring] at hdiv
  have ht_lim : Tendsto t atTop (𝓝 ((1 / Real.pi) * Real.arctan (Real.pi / Real.log 2))) := by
    have harctan := (Real.continuous_arctan.continuousAt.tendsto).comp hcot_lim
    have hev : (fun n : ℕ ↦ Real.arctan (Real.cot (Real.pi * t n))) =ᶠ[atTop]
        fun n : ℕ ↦ Real.pi / 2 - Real.pi * t n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : Real.cot (Real.pi * t n) = Real.tan (Real.pi / 2 - Real.pi * t n) := by
        rw [Real.tan_pi_div_two_sub, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
      have ht_pos : 0 < t n := by dsimp [t]; linarith [(hr_mem n hn).2]
      have ht_lt1 : t n < 1 := by dsimp [t]; linarith [(hr_mem n hn).1]
      rw [h1, Real.arctan_tan (by linarith [mul_lt_mul_of_pos_left ht_lt1 Real.pi_pos])
        (by linarith [mul_pos Real.pi_pos ht_pos])]
    have hlin := (harctan.congr' hev).const_sub (Real.pi / 2)
    have hinv_atan := Real.arctan_inv_of_pos (div_pos (Real.log_pos one_lt_two) Real.pi_pos)
    rw [show (Real.log 2 / Real.pi)⁻¹ = Real.pi / Real.log 2 by field_simp] at hinv_atan
    have hlim2 :
        Tendsto (fun n : ℕ ↦ Real.pi * t n) atTop (𝓝 (Real.arctan (Real.pi / Real.log 2))) := by
      rwa [show (fun n : ℕ ↦ Real.pi / 2 - (Real.pi / 2 - Real.pi * t n)) =
          fun n : ℕ ↦ Real.pi * t n from funext fun n ↦ by ring,
        show Real.pi / 2 - Real.arctan (Real.log 2 / Real.pi) =
          Real.arctan (Real.pi / Real.log 2) by linarith] at hlin
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul := hlim2.const_mul (1 / Real.pi)
    rwa [show (fun n : ℕ ↦ (1 / Real.pi) * (Real.pi * t n)) = t from
      funext fun n ↦ by field_simp [hpi]] at hmul
  have hneg := ht_lim.neg
  rwa [show (fun n : ℕ ↦ -t n) = fun n : ℕ ↦ r n + (n : ℝ) from funext fun n ↦ by dsimp [t]; ring,
    show -((1 / Real.pi) * Real.arctan (Real.pi / Real.log 2)) =
      -(1 / Real.pi) * Real.arctan (Real.pi / Real.log 2) by ring] at hneg

/-- **Theorem 4.1 (`ref.tex:115-120`, Mathlib `Int.fract` convention)**: For any sequence $r_n \in
(-n - 1, -n)$ of negative roots of $\bar{H}_x$,
$\lim_{n \to \infty} \mathrm{fract}(r_n) = 1 - \frac{1}{\pi}\arctan(\pi / \ln 2)$. -/
theorem theorem_4_1_altHarmonicCont_root_fract {r : ℕ → ℝ}
    (hr_mem : ∀ n : ℕ, 1 ≤ n → r n ∈ Set.Ioo (-(n : ℝ) - 1) (-(n : ℝ)))
    (hr_root : ∀ n : ℕ, 1 ≤ n → altHarmonicCont (r n) = 0) :
    Tendsto (fun n : ℕ ↦ Int.fract (r n)) atTop
      (𝓝 (1 - (1 / Real.pi) * Real.arctan (Real.pi / Real.log 2))) := by
  have hbase := (theorem_4_1_altHarmonicCont_root_asymptotics hr_mem hr_root).const_add 1
  rw [show (1 : ℝ) + -(1 / Real.pi) * Real.arctan (Real.pi / Real.log 2) =
    1 - (1 / Real.pi) * Real.arctan (Real.pi / Real.log 2) by ring] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfl : ⌊r n⌋ = -(n : ℤ) - 1 := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [(hr_mem n hn).1], by push_cast; linarith [(hr_mem n hn).2]⟩
  rw [Int.fract, hfl]; push_cast; ring

/-! ### Section 4.2: Function Approximation -/

private lemma ae_ne_right_Ioc (a b : ℝ) : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc a b), t ≠ b := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t ht _; exact ht

private lemma euler_maclaurin_unit_step {k : ℤ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (k : ℝ) ((k : ℝ) + 1))) :
    IntervalIntegrable (fun t : ℝ ↦ f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t)
      volume (k : ℝ) ((k : ℝ) + 1) ∧
    (∫ t in (k : ℝ)..((k : ℝ) + 1), (f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t)) =
      (f (k : ℝ) + f ((k : ℝ) + 1)) / 2 := by
  have hle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hae : (fun t : ℝ ↦ f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t) =ᶠ[
      ae (volume.restrict (Set.uIoc (k : ℝ) ((k : ℝ) + 1)))]
      fun t : ℝ ↦ f t + (t - (k : ℝ) - 1 / 2) * f' t := by
    rw [Set.uIoc_of_le hle]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_right_Ioc (k : ℝ) ((k : ℝ) + 1)]
      with t ht htk1
    rw [Int.floor_eq_iff.mpr ⟨ht.1.le, lt_of_le_of_ne ht.2 htk1⟩]
  have hf_int : IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hle fun x hx ↦
      (hderiv x hx).continuousAt.continuousWithinAt
  have hlin_int : IntervalIntegrable (fun t : ℝ ↦ (t - (k : ℝ) - 1 / 2) * f' t) volume
      (k : ℝ) ((k : ℝ) + 1) := ContinuousOn.intervalIntegrable_of_Icc hle
    ((by fun_prop : Continuous fun t : ℝ ↦ t - (k : ℝ) - 1 / 2).continuousOn.mul hf')
  refine ⟨(hf_int.add hlin_int).congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae),
    intervalIntegral.integral_add hf_int hlin_int]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ t - (k : ℝ) - 1 / 2) (u' := fun _ ↦ 1) (v := f) (v' := f')
    (fun x _ ↦ ((hasDerivAt_id' x).sub_const (k : ℝ)).sub_const (1 / 2))
    (fun x hx ↦ hderiv x (by rwa [Set.uIcc_of_le hle] at hx))
    intervalIntegrable_const (ContinuousOn.intervalIntegrable_of_Icc hle hf')
  simp only [one_mul, add_sub_cancel_left] at hibp; linarith

/-- First-order Euler–Maclaurin summation formula (`ref.tex:122`) on `[a, b]`. -/
theorem euler_maclaurin_first_order_int {a b : ℤ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ k ∈ Finset.Icc a b, f (k : ℝ) =
      (∫ t in (a : ℝ)..(b : ℝ), (f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t)) +
        (f (a : ℝ) + f (b : ℝ)) / 2 := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
  suffices hmain :
      IntervalIntegrable (fun t : ℝ ↦ f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t)
        volume (a : ℝ) ((a + (n : ℤ) : ℤ) : ℝ) ∧
      ∑ k ∈ Finset.Icc a (a + (n : ℤ)), f (k : ℝ) =
        (∫ t in (a : ℝ)..((a + (n : ℤ) : ℤ) : ℝ), (f t + (t - (⌊t⌋ : ℝ) - 1 / 2) * f' t)) +
          (f (a : ℝ) + f ((a + (n : ℤ) : ℤ) : ℝ)) / 2 from hmain.2
  induction n with
  | zero => simp
  | succ n ih =>
    have hab' : a ≤ a + (n : ℤ) := by omega
    have ha_le : (a : ℝ) ≤ ((a + (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hab'
    have hcast : ((a + (n : ℤ) : ℤ) : ℝ) + 1 = ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have hsub : Set.Icc (a : ℝ) ((a + (n : ℤ) : ℤ) : ℝ) ⊆
        Set.Icc (a : ℝ) ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨hint_prev, hsum_prev⟩ := ih hab' (fun x hx ↦ hderiv x (hsub hx)) (hf'.mono hsub)
    have hstep_sub : Set.Icc (((a + (n : ℤ) : ℤ) : ℝ)) (((a + (n : ℤ) : ℤ) : ℝ) + 1) ⊆
        Set.Icc (a : ℝ) ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := fun x hx ↦
      ⟨ha_le.trans hx.1, by linarith [hx.2]⟩
    obtain ⟨hint_step, hval_step⟩ := euler_maclaurin_unit_step (k := a + (n : ℤ))
      (fun x hx ↦ hderiv x (hstep_sub hx)) (hf'.mono hstep_sub)
    rw [hcast] at hint_step hval_step
    have hIcc : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine ⟨hint_prev.trans hint_step, ?_⟩
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hsum_prev,
      ← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step, hval_step]; ring

private lemma derivApprox_unit_step {m : ℤ} {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ≥ (m : ℝ), DifferentiableAt ℝ f x) (hf' : ContinuousOn (deriv f) (Set.Ici (m : ℝ)))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), ‖deriv f ((k : ℝ) + x + 1)‖ ≤ u k) :
    IntervalIntegrable (derivApprox f L) volume (m : ℝ) ((m : ℝ) + 1) ∧
    (∫ x in (m : ℝ)..((m : ℝ) + 1), derivApprox f L x) = ∫ x in (m : ℝ)..((m : ℝ) + 1), f x := by
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hfl_ae : derivApprox f L =ᶠ[ae (volume.restrict (Set.uIoc (m : ℝ) ((m : ℝ) + 1)))]
      fun x : ℝ ↦ ((m : ℝ) - x) * deriv f x + (L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1)) := by
    rw [Set.uIoc_of_le hle]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_right_Ioc (m : ℝ) ((m : ℝ) + 1)]
      with x hx hxm1
    rw [derivApprox_def, Int.floor_eq_iff.mpr ⟨hx.1.le, lt_of_le_of_ne hx.2 hxm1⟩]
  let F : ℕ → ℝ → ℝ := fun k x ↦ deriv f ((k : ℝ) + x + 1)
  have hF_cont : ∀ k : ℕ, ContinuousOn (F k) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun k ↦
    hf'.comp (by fun_prop : Continuous fun x : ℝ ↦ (k : ℝ) + x + 1).continuousOn
      fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1]
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1))) := fun k ↦
    ((hF_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound_ae : ∀ k : ℕ,
      ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1)), ‖F k x‖ ≤ u k := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hbound k x (Set.Ioc_subset_Icc_self hx)
  have hdom_has := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ u k) hF_meas h_bound_ae (Filter.Eventually.of_forall fun _ ↦ hu)
    (integrableOn_const (C := ∑' k : ℕ, u k) (hs := measure_Ioc_lt_top.ne))
    (by filter_upwards [ae_all_iff.mpr h_bound_ae] with x hx
        exact (Summable.of_norm_bounded hu hx).hasSum)
  have htsum_ii : IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℕ, F k x)
      volume (m : ℝ) ((m : ℝ) + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact integrableOn_tsum_Ioc_of_norm_le hF_meas hu h_bound_ae
  have hterm_val : ∀ k : ℕ, (∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), F k x) =
      f ((k : ℝ) + ((m : ℝ) + 1) + 1) - f ((k : ℝ) + ((m : ℝ) + 1)) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ f ((k : ℝ) + x + 1)) (f' := F k) (a := (m : ℝ)) (b := (m : ℝ) + 1)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hle] at hx
        simpa only [F, Function.comp_def, id_eq, mul_one] using
          (hf ((k : ℝ) + x + 1) (by linarith [hx.1])).hasDerivAt.comp x
            (((hasDerivAt_id' x).const_add (k : ℝ)).add_const 1))
      (ContinuousOn.intervalIntegrable_of_Icc hle (hF_cont k))
    convert hftc using 2; ring_nf
  have htsum_eq : (∫ x in (m : ℝ)..((m : ℝ) + 1), ∑' k : ℕ, F k x) = L - f ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_of_le hle]
    have ht1 : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, ∫ x in Set.Ioc (m : ℝ) ((m : ℝ) + 1), F k x)
        atTop (𝓝 (L - f ((m : ℝ) + 1))) := by
      simp_rw [hterm_val, sum_range_sub_add_one f ((m : ℝ) + 1)]
      exact ((tendsto_add_int_add_one hlim m).congr fun N ↦ by ring_nf).sub
        (tendsto_const_nhds (x := f ((m : ℝ) + 1)))
    exact tendsto_nhds_unique hdom_has.tendsto_sum_nat ht1
  have hlin_ii : IntervalIntegrable (fun x : ℝ ↦ ((m : ℝ) - x) * deriv f x)
      volume (m : ℝ) ((m : ℝ) + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hle ((by fun_prop :
      Continuous fun x : ℝ ↦ (m : ℝ) - x).continuousOn.mul (hf'.mono fun x hx ↦ hx.1))
  refine ⟨(hlin_ii.add (intervalIntegrable_const.sub htsum_ii)).congr_ae hfl_ae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hfl_ae),
    intervalIntegral.integral_add hlin_ii (intervalIntegrable_const.sub htsum_ii),
    intervalIntegral.integral_sub intervalIntegrable_const htsum_ii,
    intervalIntegral.integral_const, smul_eq_mul, htsum_eq]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ ↦ (m : ℝ) - x) (u' := fun _ ↦ -1) (v := f) (v' := deriv f)
    (fun x _ ↦ ((hasDerivAt_id' x).const_sub (m : ℝ)))
    (fun x hx ↦ by rw [Set.uIcc_of_le hle] at hx; exact (hf x hx.1).hasDerivAt)
    intervalIntegrable_const (ContinuousOn.intervalIntegrable_of_Icc hle (hf'.mono fun x hx ↦ hx.1))
  simp only [sub_self, zero_mul, neg_mul, one_mul, intervalIntegral.integral_neg] at hibp; linarith

/-- Preservation of definite integrals over integer intervals `[a, b]` by `derivApprox`
(`ref.tex:124`). -/
theorem integral_derivApprox_eq_integral {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ≥ (a : ℝ), DifferentiableAt ℝ f x) (hf' : ContinuousOn (deriv f) (Set.Ici (a : ℝ)))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), ‖deriv f ((k : ℝ) + x + 1)‖ ≤ u k) :
    ∫ x in (a : ℝ)..(b : ℝ), derivApprox f L x = ∫ x in (a : ℝ)..(b : ℝ), f x := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
  suffices hmain : IntervalIntegrable (derivApprox f L) volume (a : ℝ) ((a + (n : ℤ) : ℤ) : ℝ) ∧
      (∫ x in (a : ℝ)..((a + (n : ℤ) : ℤ) : ℝ), derivApprox f L x) =
        ∫ x in (a : ℝ)..((a + (n : ℤ) : ℤ) : ℝ), f x from hmain.2
  induction n with
  | zero => simp
  | succ n ih =>
    have hab' : a ≤ a + (n : ℤ) := by omega
    have ha_le : (a : ℝ) ≤ ((a + (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hab'
    have hcast : ((a + (n : ℤ) : ℤ) : ℝ) + 1 = ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have hsub : Set.Icc (a : ℝ) ((a + (n : ℤ) : ℤ) : ℝ) ⊆
        Set.Icc (a : ℝ) ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨hint_prev, heq_prev⟩ := ih hab' fun k x hx ↦ hbound k x (hsub hx)
    have hstep_sub : Set.Icc (((a + (n : ℤ) : ℤ) : ℝ)) (((a + (n : ℤ) : ℤ) : ℝ) + 1) ⊆
        Set.Icc (a : ℝ) ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := fun x hx ↦
      ⟨ha_le.trans hx.1, by linarith [hx.2]⟩
    obtain ⟨hint_step, heq_step⟩ := derivApprox_unit_step (m := a + (n : ℤ))
      (fun x hx ↦ hf x (by linarith))
      (hf'.mono fun x hx ↦ by simp only [Set.mem_Ici] at hx ⊢; linarith)
      hlim hu (fun k x hx ↦ hbound k x (hstep_sub hx))
    rw [hcast] at hint_step heq_step
    have hf_cont : ContinuousOn f (Set.Icc (a : ℝ) ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) :=
      fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt
    refine ⟨hint_prev.trans hint_step, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step, heq_prev, heq_step,
      intervalIntegral.integral_add_adjacent_intervals (b := ((a + (n : ℤ) : ℤ) : ℝ))
        (ContinuousOn.intervalIntegrable_of_Icc ha_le (hf_cont.mono hsub))
        (ContinuousOn.intervalIntegrable_of_Icc (by linarith)
          (hf_cont.mono fun x hx ↦ ⟨ha_le.trans hx.1, hx.2⟩))]

/-! ### Section 4.3: Summing Integrals -/

private lemma integral_contSum_upper_hasSum {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f) (y b : ℝ) {u : ℕ → ℝ}
    (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ t ∈ Set.uIcc (y - 1) b, ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k) :
    HasSum (fun k : ℕ ↦ f ((k : ℝ) + y) * (b - y + 1) - (F ((k : ℝ) + b + 1) - F ((k : ℝ) + y)))
      ((∫ t in (y - 1)..b, contSum f L y t) - (L / 2) * (b - y + 1) ^ 2) := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)
  obtain ⟨tsum_ii, hdom⟩ :=
    intervalIntegral_tsum_of_norm_le (fun _ ↦ by fun_prop) (y - 1) b hu hbound
  have hterm : ∀ k : ℕ, (∫ t in (y - 1)..b, g k t) =
      f ((k : ℝ) + y) * (b - y + 1) - (F ((k : ℝ) + b + 1) - F ((k : ℝ) + y)) := fun k ↦ by
    have hc : Continuous fun t : ℝ ↦ f ((k : ℝ) + t + 1) := by fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ F ((k : ℝ) + t + 1)) (f' := fun t : ℝ ↦ f ((k : ℝ) + t + 1))
        (a := y - 1) (b := b)
        (fun t _ ↦ by simpa only [Function.comp_def, id_eq, mul_one] using
          (hderiv ((k : ℝ) + t + 1)).comp t (((hasDerivAt_id' t).const_add (k : ℝ)).add_const 1))
        (hc.intervalIntegrable _ _),
      show (k : ℝ) + (y - 1) + 1 = (k : ℝ) + y by ring, show b - (y - 1) = b - y + 1 by ring]; ring
  have hlin_cont : Continuous fun t : ℝ ↦ L * (t - y + 1) := by fun_prop
  have hlin_int : (∫ t in (y - 1)..b, L * (t - y + 1)) = (L / 2) * (b - y + 1) ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (L / 2) * (t - y + 1) ^ 2) (f' := fun t : ℝ ↦ L * (t - y + 1))
      (a := y - 1) (b := b)
      (fun t _ ↦ by
        convert ((((hasDerivAt_id' t).sub_const y |>.add_const 1).pow 2).const_mul (L / 2)) using 1
        ring)
      (hlin_cont.intervalIntegrable _ _)
    rw [hftc, show (L / 2) * ((y - 1) - y + 1) ^ 2 = 0 by ring]; ring
  have hsplit : (∫ t in (y - 1)..b, contSum f L y t) =
      (L / 2) * (b - y + 1) ^ 2 + ∫ t in (y - 1)..b, ∑' k : ℕ, g k t := by
    rw [show (fun t : ℝ ↦ contSum f L y t) = fun t : ℝ ↦ L * (t - y + 1) + ∑' k : ℕ, g k t from
      funext fun t ↦ contSum_def f L y t,
      intervalIntegral.integral_add (hlin_cont.intervalIntegrable _ _) tsum_ii, hlin_int]
  rw [show (fun k : ℕ ↦ f ((k : ℝ) + y) * (b - y + 1) - (F ((k : ℝ) + b + 1) - F ((k : ℝ) + y))) =
    fun k : ℕ ↦ ∫ t in (y - 1)..b, g k t from funext fun k ↦ (hterm k).symm,
    hsplit, add_sub_cancel_left]; exact hdom

private lemma integral_contSum_lower_hasSum {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (a x : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ s ∈ Set.uIcc x (a - 1),
      ‖f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + s + 1)‖ ≤ u k) :
    HasSum
      (fun k : ℕ ↦ (F ((k : ℝ) + a) - F ((k : ℝ) + x + 1)) + f ((k : ℝ) + x + 1) * (x - a + 1))
      ((∫ t in (x + 1)..a, contSum f L t x) + (L / 2) * (x - a + 1) ^ 2) := by
  have hrefl : (∫ t in (x + 1)..a, contSum f L t x) =
      -(∫ s in ((x + 1) - 1)..(a - 1), contSum f L (x + 1) s) := by
    rw [show (fun t : ℝ ↦ contSum f L t x) = fun t : ℝ ↦ -contSum f L (x + 1) (t - 1) from
      funext fun t ↦ contSum_reflection f L t x,
      intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right]
  have hsum_eq :
      -((∫ t in ((x + 1) - 1)..(a - 1), contSum f L (x + 1) t) -
          (L / 2) * (a - 1 - (x + 1) + 1) ^ 2) =
        (∫ t in (x + 1)..a, contSum f L t x) + (L / 2) * (x - a + 1) ^ 2 := by rw [hrefl]; ring
  rw [← hsum_eq]
  exact ((integral_contSum_upper_hasSum (L := L) hderiv hf_cont (x + 1) (a - 1) hu
    (by simpa [add_sub_cancel_right] using hbound)).neg).congr_fun
    fun k ↦ by rw [show (k : ℝ) + (a - 1) + 1 = (k : ℝ) + a by ring]; ring_nf

private lemma tendsto_antidiffContSum_partial {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (y x : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound1 : ∀ k : ℕ, ∀ t ∈ Set.uIcc (y - 1) x, ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hbound2 : ∀ k : ℕ, ∀ t ∈ Set.uIcc (y - 1) y, ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k) :
    Tendsto (fun N : ℕ ↦ (L / 2) * (x - y) * (x - y + 1) + F (y + (N : ℝ)) * (x - y + 1) +
        ∑ k ∈ Finset.range N, (F ((k : ℝ) + y) - F ((k : ℝ) + x + 1)))
      atTop (𝓝 (antidiffContSum f F L y x)) := by
  rw [antidiffContSum_def]
  have h1 :=
    (integral_contSum_upper_hasSum (L := L) hderiv hf_cont y x hu hbound1).tendsto_sum_nat
  have h2 :=
    (integral_contSum_upper_hasSum (L := L) hderiv hf_cont y y hu hbound2).tendsto_sum_nat
  rw [show (∫ t in (y - 1)..x, contSum f L y t) +
      (F y - ∫ t in (y - 1)..y, contSum f L y t) * (x - y + 1) =
    (∫ t in (y - 1)..x, contSum f L y t) - (L / 2) * (x - y + 1) ^ 2 +
      (F y - ((∫ t in (y - 1)..y, contSum f L y t) - (L / 2) * (y - y + 1) ^ 2)) *
        (x - y + 1) + (L / 2) * (x - y) * (x - y + 1) by ring]
  refine ((h1.add (((tendsto_const_nhds (x := F y)).sub h2).mul_const (x - y + 1))).add
    (tendsto_const_nhds (x := (L / 2) * (x - y) * (x - y + 1)))).congr' ?_
  filter_upwards with N
  have ht := sum_range_sub_add_one F y N
  simp_rw [Finset.sum_sub_distrib] at ht
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_self, zero_add, mul_one]
  rw [show (∑ k ∈ Finset.range N, F ((k : ℝ) + y + 1)) -
    ∑ k ∈ Finset.range N, F ((k : ℝ) + y) = F (y + (N : ℝ)) - F y by linarith]
  ring

private lemma tendsto_antidiffContSumLower_partial {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (y x : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound1 : ∀ k : ℕ, ∀ s ∈ Set.uIcc x (y - 1),
      ‖f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + s + 1)‖ ≤ u k)
    (hbound2 : ∀ k : ℕ, ∀ s ∈ Set.uIcc x (x - 1),
      ‖f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + s + 1)‖ ≤ u k) :
    Tendsto (fun N : ℕ ↦ -(L / 2) * (x - y) * (x - y + 1) + F (x + (N : ℝ)) * (x - y + 1) +
        ∑ k ∈ Finset.range N, (F ((k : ℝ) + y) - F ((k : ℝ) + x + 1)))
      atTop (𝓝 (antidiffContSumLower f F L y x)) := by
  rw [antidiffContSumLower_def]
  have h1 :=
    (integral_contSum_lower_hasSum (L := L) hderiv hf_cont y x hu hbound1).tendsto_sum_nat
  have h2 :=
    (integral_contSum_lower_hasSum (L := L) hderiv hf_cont x x hu hbound2).tendsto_sum_nat
  rw [show (∫ t in (x + 1)..y, contSum f L t x) +
      (F x + ∫ t in x..(x + 1), contSum f L t x) * (x - y + 1) =
    (∫ t in (x + 1)..y, contSum f L t x) + (L / 2) * (x - y + 1) ^ 2 +
      (F x - ((∫ t in (x + 1)..x, contSum f L t x) + (L / 2) * (x - x + 1) ^ 2)) *
        (x - y + 1) + (-(L / 2) * (x - y) * (x - y + 1)) by
    rw [intervalIntegral.integral_symm (x + 1) x]; ring]
  refine ((h1.add (((tendsto_const_nhds (x := F x)).sub h2).mul_const (x - y + 1))).add
    (tendsto_const_nhds (x := -(L / 2) * (x - y) * (x - y + 1)))).congr' ?_
  filter_upwards with N
  have ht := sum_range_sub_add_one F x N
  simp_rw [Finset.sum_sub_distrib] at ht
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sub_self, zero_add, mul_one]
  rw [show (∑ k ∈ Finset.range N, F ((k : ℝ) + x)) -
    ∑ k ∈ Finset.range N, F ((k : ℝ) + x + 1) = F x - F (x + (N : ℝ)) by linarith]
  ring

private lemma tendsto_antidiff_shift_sub {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (p q : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k : ℕ, ∀ s ∈ Set.uIcc p q, ‖f ((k : ℝ) + 1) - f (s + (k : ℝ))‖ ≤ u k) :
    Tendsto (fun N : ℕ ↦ F (q + (N : ℝ)) - F (p + (N : ℝ))) atTop (𝓝 (L * (q - p))) := by
  have hftc : ∀ N : ℕ, F (q + (N : ℝ)) - F (p + (N : ℝ)) = ∫ s in p..q, f (s + (N : ℝ)) := fun N ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ F (s + (N : ℝ))) (f' := fun s : ℝ ↦ f (s + (N : ℝ))) (a := p) (b := q)
      (fun s _ ↦ by simpa only [Function.comp_def, id_eq, mul_one] using
        (hderiv (s + (N : ℝ))).comp s ((hasDerivAt_id' s).add_const (N : ℝ)))
      ((by fun_prop : Continuous fun s : ℝ ↦ f (s + (N : ℝ))).intervalIntegrable _ _)).symm
  simp_rw [hftc]; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Filter.Tendsto.squeeze' (tendsto_const_nhds (x := (0 : ℝ)))
    ((((tendsto_iff_norm_sub_tendsto_zero.mp hlim).add hu.tendsto_atTop_zero).mul_const
      |q - p|).trans_eq (congrArg 𝓝 (by ring)))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun N ↦ ?_)
  have hc : Continuous fun s : ℝ ↦ f (s + (N : ℝ)) := by fun_prop
  rw [show (∫ s in p..q, f (s + (N : ℝ))) - L * (q - p) = ∫ s in p..q, (f (s + (N : ℝ)) - L) by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  have h1 : ‖f (s + (N : ℝ)) - f ((N : ℝ) + 1)‖ ≤ u N := by
    rw [norm_sub_rev]; exact hbound N s (Set.Ioc_subset_Icc_self hs)
  linarith [norm_sub_le_norm_sub_add_norm_sub (f (s + (N : ℝ))) (f ((N : ℝ) + 1)) L]

/-- Equivalence of lower-bound and upper-bound antiderivative summation formulas (`ref.tex:152`). -/
theorem antidiffContSumLower_eq_antidiffContSum {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (y x : ℝ) {u : ℕ → ℝ} (hu : Summable u)
    (hbound_u1 : ∀ k : ℕ, ∀ t ∈ Set.uIcc (y - 1) x, ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hbound_u2 : ∀ k : ℕ, ∀ t ∈ Set.uIcc (y - 1) y, ‖f ((k : ℝ) + y) - f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hbound_l1 : ∀ k : ℕ, ∀ s ∈ Set.uIcc x (y - 1),
      ‖f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + s + 1)‖ ≤ u k)
    (hbound_l2 : ∀ k : ℕ, ∀ s ∈ Set.uIcc x (x - 1),
      ‖f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + s + 1)‖ ≤ u k)
    (hbound_unif : ∀ k : ℕ, ∀ s ∈ Set.uIcc y x, ‖f ((k : ℝ) + 1) - f (s + (k : ℝ))‖ ≤ u k) :
    antidiffContSumLower f F L y x = antidiffContSum f F L y x := by
  have ht_up := tendsto_antidiffContSum_partial (L := L) hderiv hf_cont y x hu hbound_u1 hbound_u2
  have ht_lo :=
    tendsto_antidiffContSumLower_partial (L := L) hderiv hf_cont y x hu hbound_l1 hbound_l2
  have hmul := ((tendsto_const_nhds (x := L * (x - y))).sub
    (tendsto_antidiff_shift_sub hderiv hf_cont hlim y x hu hbound_unif)).mul_const (x - y + 1)
  rw [sub_self, zero_mul] at hmul
  linarith [tendsto_nhds_unique (ht_up.sub ht_lo) (hmul.congr fun N ↦ by ring)]

/-- Evaluation of `antidiffContSum f F L a b` on an integer interval `[a, b]` (`ref.tex:149`). -/
theorem antidiffContSum_int_interval {f F : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (f t) t) (hf_cont : Continuous f)
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    {a b : ℤ} (hab : a ≤ b) {u : ℕ → ℝ} (hu : Summable u)
    (hbound_u1 : ∀ k : ℕ, ∀ t ∈ Set.uIcc ((a : ℝ) - 1) (b : ℝ),
      ‖f ((k : ℝ) + (a : ℝ)) - f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hbound_u2 : ∀ k : ℕ, ∀ t ∈ Set.uIcc ((a : ℝ) - 1) (a : ℝ),
      ‖f ((k : ℝ) + (a : ℝ)) - f ((k : ℝ) + t + 1)‖ ≤ u k)
    (hbound_unif : ∀ k : ℕ, ∀ s ∈ Set.uIcc (a : ℝ) (b : ℝ),
      ‖f ((k : ℝ) + 1) - f (s + (k : ℝ))‖ ≤ u k) :
    antidiffContSum f F L (a : ℝ) (b : ℝ) = ∑ k ∈ Finset.Icc a b, F (k : ℝ) := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hab
  induction n with
  | zero => rw [antidiffContSum_def]; simp
  | succ n ih =>
    have hab' : a ≤ a + (n : ℤ) := by omega
    have hle_step : (((a + (n : ℤ) : ℤ) : ℝ)) ≤ (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
      exact_mod_cast (show a + (n : ℤ) ≤ a + ((n + 1 : ℕ) : ℤ) by omega)
    have hsub1 : Set.uIcc ((a : ℝ) - 1) (((a + (n : ℤ) : ℤ) : ℝ)) ⊆
        Set.uIcc ((a : ℝ) - 1) (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (show a - 1 ≤ a + (n : ℤ) by omega)),
        Set.uIcc_of_le (by exact_mod_cast (show a - 1 ≤ a + ((n + 1 : ℕ) : ℤ) by omega))]
      exact fun t ht ↦ ⟨ht.1, ht.2.trans hle_step⟩
    have hsub_u : Set.uIcc (a : ℝ) (((a + (n : ℤ) : ℤ) : ℝ)) ⊆
        Set.uIcc (a : ℝ) (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hab'), Set.uIcc_of_le (by exact_mod_cast hab)]
      exact fun s hs ↦ ⟨hs.1, hs.2.trans hle_step⟩
    have hprev := ih hab' (fun k t ht ↦ hbound_u1 k t (hsub1 ht))
      (fun k s hs ↦ hbound_unif k s (hsub_u hs))
    set m : ℤ := a + (n : ℤ)
    have hmp1 : ((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (m : ℝ) + 1 := by dsimp [m]; push_cast; ring
    have ht1 := tendsto_antidiffContSum_partial (L := L) hderiv hf_cont (a : ℝ) ((m : ℝ) + 1) hu
      (by rwa [← hmp1]) hbound_u2
    have ht2 := tendsto_antidiffContSum_partial (L := L) hderiv hf_cont (a : ℝ) (m : ℝ) hu
      (fun k t ht ↦ hbound_u1 k t (hsub1 ht)) hbound_u2
    have hsh := tendsto_antidiff_shift_sub hderiv hf_cont hlim (a : ℝ) ((m : ℝ) + 1) hu
      (fun k s hs ↦ hbound_unif k s (by rwa [hmp1]))
    have hcomb := (ht1.sub ht2).add hsh
    have hpart (N : ℕ) :
        ((L / 2) * (((m : ℝ) + 1) - (a : ℝ)) * (((m : ℝ) + 1) - (a : ℝ) + 1) +
            F ((a : ℝ) + (N : ℝ)) * (((m : ℝ) + 1) - (a : ℝ) + 1) +
            ∑ k ∈ Finset.range N, (F ((k : ℝ) + (a : ℝ)) - F ((k : ℝ) + ((m : ℝ) + 1) + 1))) -
          ((L / 2) * ((m : ℝ) - (a : ℝ)) * ((m : ℝ) - (a : ℝ) + 1) +
            F ((a : ℝ) + (N : ℝ)) * ((m : ℝ) - (a : ℝ) + 1) +
            ∑ k ∈ Finset.range N, (F ((k : ℝ) + (a : ℝ)) - F ((k : ℝ) + (m : ℝ) + 1))) +
          (F (((m : ℝ) + 1) + (N : ℝ)) - F ((a : ℝ) + (N : ℝ))) =
          L * (((m : ℝ) + 1) - (a : ℝ)) + F ((m : ℝ) + 1) := by
      simp_rw [Finset.sum_sub_distrib,
        show ∀ k : ℕ, F ((k : ℝ) + (m : ℝ) + 1) = F ((k : ℝ) + ((m : ℝ) + 1)) from
          fun _ ↦ by ring_nf]
      have ht := sum_range_sub_add_one F ((m : ℝ) + 1) N
      simp_rw [Finset.sum_sub_distrib] at ht
      linarith [show (L / 2) * (((m : ℝ) + 1) - (a : ℝ)) *
        (((m : ℝ) + 1) - (a : ℝ) + 1) - (L / 2) * ((m : ℝ) - (a : ℝ)) * ((m : ℝ) - (a : ℝ) + 1) =
        L * (((m : ℝ) + 1) - (a : ℝ)) by ring]
    simp_rw [hpart] at hcomb
    have hstep := tendsto_nhds_unique tendsto_const_nhds hcomb
    have hIcc : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, m]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, m]; omega), hmp1]
    dsimp [m] at hstep ⊢; rw [hprev] at hstep; linarith

/-- Antiderivative summation application for $f(t) = 1$, $F(t) = t$ (`ref.tex:149`). -/
theorem antidiffContSum_one_eq (x : ℝ) :
    antidiffContSum (fun _ ↦ 1) (fun t ↦ t) 1 1 x = (x ^ 2 + x) / 2 := by
  rw [antidiffContSum_def]; simp_rw [contSum_def, sub_self, tsum_zero, add_zero]
  have hint : ∀ b : ℝ, (∫ t in (0 : ℝ)..b, (1 : ℝ) * (t - 1 + 1)) = b ^ 2 / 2 := fun b ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ (1 : ℝ) * (t - 1 + 1)) (a := 0) (b := b)
      (fun t _ ↦ by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 : ℝ) * (t - 1 + 1)).intervalIntegrable _ _)]; ring
  rw [hint x, hint 1]; ring

/-- Repeated antiderivative summation application for $\sum_{k=1}^t k = \frac{t^2 + t}{2}$ and
$F(t) = \frac{t^2}{2}$ (`ref.tex:149`). -/
theorem antidiffContSum_quadratic_eq (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (t ^ 2 + t) / 2) +
      ((fun t : ℝ ↦ t ^ 2 / 2) 1 - ∫ t in (0 : ℝ)..1, (t ^ 2 + t) / 2) * x =
      x * (x + 1) * (2 * x + 1) / 12 := by
  have hint : ∀ b : ℝ, (∫ t in (0 : ℝ)..b, (t ^ 2 + t) / 2) = b ^ 3 / 6 + b ^ 2 / 4 := fun b ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 3 / 6 + t ^ 2 / 4) (f' := fun t : ℝ ↦ (t ^ 2 + t) / 2) (a := 0) (b := b)
      (fun t _ ↦ by
        convert ((hasDerivAt_pow 3 t).div_const 6).add ((hasDerivAt_pow 2 t).div_const 4) using 1
        ring)
      (((continuous_id.pow 2).add continuous_id).div_const 2 |>.intervalIntegrable _ _)]; ring
  rw [hint x, hint 1]; ring

private lemma integral_harmonicCont_zero_eq {x : ℝ} (hx : -1 < x) :
    (∫ t in (0 : ℝ)..x, harmonicCont t) =
      Real.log (Real.Gamma (x + 1)) + Real.eulerMascheroniConstant * x := by
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      Real.polygamma 0 (t + 1) + Real.eulerMascheroniConstant) fun t ht ↦ by
    rw [Set.uIcc_eq_union] at ht; dsimp only; rw [Real.polygamma_zero]
    exact harmonicCont_eq_digamma_add_eulerMascheroni
      (by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Real.log (Real.Gamma (t + 1)) + Real.eulerMascheroniConstant * t)
    (f' := fun t : ℝ ↦ Real.polygamma 0 (t + 1) + Real.eulerMascheroniConstant) (a := 0) (b := x)
    (fun t ht ↦ by
      rw [Set.uIcc_eq_union] at ht
      have ht_gt : -1 < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hd := (Real.hasDerivAt_log_Gamma fun m ↦ by linarith).comp t
        ((hasDerivAt_id' t).add_const 1)
      rw [Real.polygamma_zero]
      convert hd.add ((hasDerivAt_id' t).const_mul Real.eulerMascheroniConstant) using 1 <;>
        first | rfl | ring)
    (((continuousOn_polygamma_add_one 0 (by norm_num) hx).add
      continuousOn_const).intervalIntegrable)
  simpa only [zero_add, Real.Gamma_one, Real.log_one, mul_zero, add_zero, sub_zero] using hftc

/-- Unit integral of the harmonic continuation: $\int_0^1 H_t\,dt = \gamma$ (`ref.tex:104, 149`). -/
private theorem integral_harmonicCont_zero_one :
    (∫ t in (0 : ℝ)..1, harmonicCont t) = Real.eulerMascheroniConstant := by
  rw [integral_harmonicCont_zero_eq (by norm_num : (-1 : ℝ) < 1),
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.log_one]; ring

/-- Antiderivative summation application for $f(t) = t^{-1}$, $F(t) = \ln t$ (`ref.tex:149`). -/
theorem antidiffContSum_inv_eq (x : ℝ) :
    antidiffContSum (fun t ↦ t⁻¹) Real.log 0 1 x =
      (∫ t in (0 : ℝ)..x, harmonicCont t) - Real.eulerMascheroniConstant * x := by
  have hcs : ∀ t : ℝ, contSum (fun s : ℝ ↦ s⁻¹) 0 1 t = harmonicCont t := fun t ↦ by
    rw [contSum_def, harmonicCont_def, contSumOne_def]; simp only [zero_mul, zero_add]
  rw [antidiffContSum_def]
  simp_rw [hcs, sub_self, Real.log_one, integral_harmonicCont_zero_one]; ring

/-- Log-Gamma form of the reciprocal antiderivative continuation (`ref.tex:149`). -/
theorem antidiffContSum_inv_eq_log_Gamma {x : ℝ} (hx : -1 < x) :
    antidiffContSum (fun t ↦ t⁻¹) Real.log 0 1 x = Real.log (Real.Gamma (x + 1)) := by
  rw [antidiffContSum_inv_eq x, integral_harmonicCont_zero_eq hx]; ring

private lemma genHarmonicCont_eq_zeta_sub_polygamma {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : -1 < x) :
    genHarmonicCont m x = (riemannZeta m).re -
      ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) * Real.polygamma (m - 1) (x + 1) := by
  have hpoly := Real.hasSum_polygamma_of_pos (m := m - 1) (by omega) (by linarith : 0 < x + 1)
  have hfac : (((m - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_eq : (m - 1) + 1 = m := by omega
  have hscale : ∀ k : ℕ, (((k : ℝ) + x + 1) ^ m)⁻¹ =
      ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) *
        ((-1 : ℝ) ^ ((m - 1) + 1) * ((m - 1).factorial : ℝ) /
          (x + 1 + (k : ℝ)) ^ ((m - 1) + 1)) := fun k ↦ by
    rw [show (x + 1 + (k : ℝ)) ^ ((m - 1) + 1) = ((k : ℝ) + x + 1) ^ m by
      rw [hm_eq]; ring_nf, hm_eq]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (((k : ℝ) + x + 1) ^ m)⁻¹ =
          (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (((m - 1).factorial : ℝ) / ((m - 1).factorial : ℝ))) *
            (((k : ℝ) + x + 1) ^ m)⁻¹ := by rw [hsq, div_self hfac, mul_one, one_mul]
      _ = _ := by ring
  have hscaled := hpoly.mul_left ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ))
  have hsum2 : Summable fun k : ℕ ↦ (((k : ℝ) + x + 1) ^ m)⁻¹ :=
    hscaled.summable.congr fun k ↦ (hscale k).symm
  rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add,
    (summable_inv_nat_add_one_pow hm).tsum_sub hsum2, riemannZeta_nat_re_eq_tsum hm,
    ← hscaled.tsum_eq]
  congr 1; exact tsum_congr hscale

/-- Antiderivative identity for generalized harmonic numbers (`ref.tex:149`, repaired
coefficient $-\frac{1}{m - 1}$): for integers $m \ge 2$ and $x > -1$,
$-\frac{1}{m - 1} H_x^{(m - 1)} = \int_0^x H_t^{(m)}\,dt - \zeta(m) x$. -/
theorem antidiffContSum_inv_pow_eq {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : -1 < x) :
    -(1 / ((m : ℝ) - 1)) * genHarmonicCont (m - 1) x =
      (∫ t in (0 : ℝ)..x, genHarmonicCont m t) - (riemannZeta m).re * x := by
  let c : ℝ := (-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      (riemannZeta m).re - c * Real.polygamma (m - 1) (t + 1)) fun t ht ↦ by
    rw [Set.uIcc_eq_union] at ht
    exact genHarmonicCont_eq_zeta_sub_polygamma hm (by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (riemannZeta m).re * t - c * Real.polygamma (m - 2) (t + 1))
    (f' := fun t : ℝ ↦ (riemannZeta m).re - c * Real.polygamma (m - 1) (t + 1)) (a := 0) (b := x)
    (fun t ht ↦ by
      rw [Set.uIcc_eq_union] at ht
      have ht_gt : -1 < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hd :=
        (Real.differentiableAt_polygamma (m - 2) (x := t + 1) fun k ↦ by linarith).hasDerivAt
      rw [← Real.polygamma_succ, show m - 2 + 1 = m - 1 by omega] at hd
      convert ((hasDerivAt_id' t).const_mul (riemannZeta m).re).sub
        ((hd.comp t ((hasDerivAt_id' t).add_const 1)).const_mul c) using 1 <;>
        first | rfl | ring)
    ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_polygamma_add_one (m - 1) (by norm_num) hx))).intervalIntegrable)
  rw [hftc]; simp only [mul_zero, zero_add]
  have hdiff_poly : c * (Real.polygamma (m - 2) (x + 1) - Real.polygamma (m - 2) 1) =
      (1 / ((m : ℝ) - 1)) * genHarmonicCont (m - 1) x := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · simp only [Nat.sub_self, Real.polygamma_zero, Real.digamma_one, Nat.reduceSub]
      have hH1 : genHarmonicCont 1 x = harmonicCont x := by
        rw [genHarmonicCont_def, harmonicCont_def]; simp
      rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, hH1,
        harmonicCont_eq_digamma_add_eulerMascheroni hx]
      dsimp [c]; simp only [Nat.cast_one, div_one]; norm_num
    · have h1 := genHarmonicCont_eq_zeta_sub_polygamma (by omega : 2 ≤ m - 1) hx
      have h0 := genHarmonicCont_eq_zeta_sub_polygamma (by omega : 2 ≤ m - 1)
        (by norm_num : (-1 : ℝ) < 0)
      rw [genHarmonicCont_zero, zero_add, show m - 1 - 1 = m - 2 by omega] at h0
      rw [show m - 1 - 1 = m - 2 by omega] at h1
      have hH : genHarmonicCont (m - 1) x =
          -(((-1 : ℝ) ^ (m - 1) / (((m - 2).factorial : ℝ))) * Real.polygamma (m - 2) (x + 1) -
            ((-1 : ℝ) ^ (m - 1) / (((m - 2).factorial : ℝ))) * Real.polygamma (m - 2) 1) := by
        linarith
      have hfac_rel : (((m - 1).factorial : ℝ)) = ((m : ℝ) - 1) * (((m - 2).factorial : ℝ)) := by
        rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (((m - 2 + 1 : ℕ) : ℝ)) = (m : ℝ) - 1 by
            rw [show m - 2 + 1 = m - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]]
      have hsign_rel : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]; ring_nf
      have hfac2 : (((m - 2).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm_sub1 : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      dsimp [c]; rw [hfac_rel, hsign_rel, hH]; field_simp [hfac2, hm_sub1]
  linarith

/-- Unit integral of the generalized harmonic continuation for $m \ge 2$
(`ref.tex:104`, repaired). -/
private theorem integral_genHarmonicCont_zero_one {m : ℕ} (hm : 2 ≤ m) :
    (∫ t in (0 : ℝ)..1, genHarmonicCont m t) = (riemannZeta m).re - 1 / ((m : ℝ) - 1) := by
  have h1 := antidiffContSum_inv_pow_eq hm (by norm_num : (-1 : ℝ) < 1)
  have hH1 : genHarmonicCont (m - 1) 1 = 1 := by
    rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add]
    have hhas := hasSum_inv_pow_sub_add_one zero_lt_one (by omega : m - 1 ≠ 0)
    rw [one_pow, inv_one] at hhas; exact hhas.tsum_eq
  rw [hH1, mul_one, mul_one] at h1; linarith

private lemma sum_Icc_nat_pow_bernoulli (n i : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ i) =
      (1 / ((i : ℝ) + 1)) * ∑ k ∈ Finset.range (i + 1),
        (((i + 1).choose k : ℝ) * (bernoulli' k : ℝ) * (n : ℝ) ^ (i - k + 1)) := by
  have hreal : ((∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ) ^ i : ℚ) : ℝ) =
      ((∑ r ∈ Finset.range (i + 1), bernoulli' r * ((i + 1).choose r : ℚ) *
        (n : ℚ) ^ (i + 1 - r) / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast sum_Ico_pow n i
  rw [show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, Rat.cast_sum, Rat.cast_sum] at hreal
  simp only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one] at hreal
  rw [hreal, ← Finset.sum_div, one_div, div_eq_inv_mul]
  refine congrArg (((i : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [show i + 1 - k = i - k + 1 by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega]; ring

private lemma sum_Icc_sub_bernoulli {y x : ℕ} (hy : 1 ≤ y) (hyx : y ≤ x) (i : ℕ) :
    (∑ k ∈ Finset.Icc y x, (k : ℝ) ^ i) =
      (1 / ((i : ℝ) + 1)) * ∑ k ∈ Finset.range (i + 1),
        (((i + 1).choose k : ℝ) * (bernoulli' k : ℝ) *
          ((x : ℝ) ^ (i - k + 1) - ((y : ℝ) - 1) ^ (i - k + 1))) := by
  have hsum_u := Finset.sum_union (s₁ := Finset.Icc 1 (y - 1)) (s₂ := Finset.Icc y x)
    (Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by simp only [Finset.mem_Icc] at ha1 ha2; omega)
    (f := fun k : ℕ ↦ (k : ℝ) ^ i)
  rw [show Finset.Icc 1 (y - 1) ∪ Finset.Icc y x = Finset.Icc 1 x from by
    ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega] at hsum_u
  have hsplit : (∑ k ∈ Finset.Icc y x, (k : ℝ) ^ i) =
      (∑ k ∈ Finset.Icc 1 x, (k : ℝ) ^ i) - ∑ k ∈ Finset.Icc 1 (y - 1), (k : ℝ) ^ i := by linarith
  rw [hsplit, sum_Icc_nat_pow_bernoulli x i, sum_Icc_nat_pow_bernoulli (y - 1) i,
    show ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 by rw [Nat.cast_sub hy, Nat.cast_one],
    ← mul_sub, ← Finset.sum_sub_distrib, one_div]
  exact congrArg (((i : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Faulhaber–Bernoulli continuation for a function $f(t) = \sum_{i=0}^\infty c_i t^i$ on
integers $1 \le y \le x$ (`ref.tex:150`). -/
theorem bernoulli_powerSeries_contSum {f : ℝ → ℝ} {c : ℕ → ℝ} {y x : ℕ}
    (hy : 1 ≤ y) (hyx : y ≤ x)
    (hf : ∀ k ∈ Finset.Icc y x, HasSum (fun i : ℕ ↦ c i * (k : ℝ) ^ i) (f (k : ℝ))) :
    ∑ k ∈ Finset.Icc y x, f (k : ℝ) =
      ∑' i : ℕ, (c i / ((i : ℝ) + 1)) * ∑ k ∈ Finset.range (i + 1),
        (((i + 1).choose k : ℝ) * (bernoulli' k : ℝ) *
          ((x : ℝ) ^ (i - k + 1) - ((y : ℝ) - 1) ^ (i - k + 1))) := by
  rw [Finset.sum_congr rfl fun k hk ↦ (hf k hk).tsum_eq.symm,
    ← Summable.tsum_finsetSum fun k hk ↦ (hf k hk).summable]
  exact tsum_congr fun i ↦ by rw [← Finset.mul_sum, sum_Icc_sub_bernoulli hy hyx i]; ring

/-- Shifted Faulhaber–Bernoulli continuation for $f(t) = \sum_{j=0}^\infty c_j (t - a)^j$ around
$a \ne 0$ on integers $1 \le y \le x$ (`ref.tex:150`). -/
theorem bernoulli_shifted_powerSeries_contSum {f : ℝ → ℝ} {c : ℕ → ℝ} {a : ℝ} (ha : a ≠ 0)
    {y x : ℕ} (hy : 1 ≤ y) (hyx : y ≤ x)
    (hf : ∀ k ∈ Finset.Icc y x, HasSum (fun j : ℕ ↦ c j * ((k : ℝ) - a) ^ j) (f (k : ℝ))) :
    ∑ k ∈ Finset.Icc y x, f (k : ℝ) =
      ∑' j : ℕ, c j * (-a) ^ j * ∑ i ∈ Finset.range (j + 1),
        ((-a)⁻¹ ^ i / ((i : ℝ) + 1)) * (j.choose i : ℝ) * ∑ k ∈ Finset.range (i + 1),
          (((i + 1).choose k : ℝ) * (bernoulli' k : ℝ) *
            ((x : ℝ) ^ (i - k + 1) - ((y : ℝ) - 1) ^ (i - k + 1))) := by
  rw [Finset.sum_congr rfl fun k hk ↦ (hf k hk).tsum_eq.symm,
    ← Summable.tsum_finsetSum fun k hk ↦ (hf k hk).summable]
  refine tsum_congr fun j ↦ ?_
  have hbinom : ∀ k : ℕ, ((k : ℝ) - a) ^ j =
      (-a) ^ j * ∑ i ∈ Finset.range (j + 1), (-a)⁻¹ ^ i * (j.choose i : ℝ) * (k : ℝ) ^ i := by
    intro k; rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (-a) ^ j * (-a)⁻¹ ^ i = (-a) ^ (j - i) := by
      rw [show (-a) ^ j = (-a) ^ (j - i) * (-a) ^ i by rw [← pow_add, Nat.sub_add_cancel hij],
        mul_assoc, ← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr ha), one_pow, mul_one]
    calc (k : ℝ) ^ i * (-a) ^ (j - i) * (j.choose i : ℝ) =
        ((-a) ^ j * (-a)⁻¹ ^ i) * (j.choose i : ℝ) * (k : ℝ) ^ i := by rw [hpow]; ring
      _ = (-a) ^ j * ((-a)⁻¹ ^ i * (j.choose i : ℝ) * (k : ℝ) ^ i) := by ring
  simp_rw [hbinom, ← mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.mul_sum, sum_Icc_sub_bernoulli hy hyx i]; ring

end Papers.arxiv_2402_03372
