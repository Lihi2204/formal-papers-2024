module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.JacksonKernel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jackson-Kernel Moment-Matching Pair for Moderate-`ε` `ℓ₁` Distance

This module proves the explicit cosine Fourier expansion of `|cos φ - cos θ₀|` and constructs the
moderate-`ε` moment-matching pair `l1_jackson_pair_regime2` for the `Ω(k / (ε² log k))` lower bound
on `ℓ₁` and Pauli diamond distance estimation.
-/

open scoped BigOperators

namespace Papers.arxiv_2403_09033

public section

private lemma sum_Icc_cos_two_mul_abs_le (a K : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    |∑ m ∈ Finset.Icc a (a + K), Real.cos (2 * (m : ℝ) * θ)| ≤ 1 / Real.sin θ := by
  have htele : 2 * Real.sin θ * ∑ m ∈ Finset.Icc a (a + K), Real.cos (2 * (m : ℝ) * θ) =
      Real.sin ((2 * ((a + K : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (a : ℝ) - 1) * θ) := by
    induction K with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have h1 := Real.sin_add (2 * (a : ℝ) * θ) θ
      have h2 := Real.sin_sub (2 * (a : ℝ) * θ) θ
      have ha1 : (2 * (a : ℝ) + 1) * θ = 2 * (a : ℝ) * θ + θ := by ring
      have ha2 : (2 * (a : ℝ) - 1) * θ = 2 * (a : ℝ) * θ - θ := by ring
      rw [ha1, ha2, h1, h2]; ring
    | succ K ih =>
      have hIcc : Finset.Icc a (a + (K + 1)) = insert (a + (K + 1)) (Finset.Icc a (a + K)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + (K + 1) ∉ Finset.Icc a (a + K) := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      have h1 := Real.sin_add (2 * ((a + (K + 1) : ℕ) : ℝ) * θ) θ
      have h2 := Real.sin_sub (2 * ((a + (K + 1) : ℕ) : ℝ) * θ) θ
      have ha1 : (2 * ((a + (K + 1) : ℕ) : ℝ) + 1) * θ =
          2 * ((a + (K + 1) : ℕ) : ℝ) * θ + θ := by ring
      have ha2 : (2 * ((a + K : ℕ) : ℝ) + 1) * θ =
          2 * ((a + (K + 1) : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, h1, h2]; ring
  have habs_mul : |2 * Real.sin θ * ∑ m ∈ Finset.Icc a (a + K), Real.cos (2 * (m : ℝ) * θ)| ≤
    2 := by
    rw [htele]
    have hs1 := Real.abs_sin_le_one ((2 * ((a + K : ℕ) : ℝ) + 1) * θ)
    have hs2 := Real.abs_sin_le_one ((2 * (a : ℝ) - 1) * θ)
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin θ)] at habs_mul
  rw [le_div_iff₀ hsin]
  linarith

private lemma sum_Icc_cos_sq_ge (a K : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    ((K + 1 : ℕ) : ℝ) / 2 - 1 / (2 * Real.sin θ) ≤
      ∑ m ∈ Finset.Icc a (a + K), (Real.cos ((m : ℝ) * θ)) ^ 2 := by
  have hpt : ∀ m : ℕ, (Real.cos ((m : ℝ) * θ)) ^ 2 = (1 + Real.cos (2 * (m : ℝ) * θ)) / 2 :=
    fun m => by
      have h := Real.cos_two_mul ((m : ℝ) * θ)
      rw [show 2 * ((m : ℝ) * θ) = 2 * (m : ℝ) * θ by ring] at h
      linarith
  simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show a + K + 1 - a = K + 1 by omega, nsmul_eq_mul, mul_one]
  have hbd := (abs_le.mp (sum_Icc_cos_two_mul_abs_le a K hsin)).1
  have hdiv : -(1 / Real.sin θ) / 2 = -(1 / (2 * Real.sin θ)) := by ring
  linarith

private lemma abs_int_real_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
  · conv_lhs => rw [h]
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]

private lemma int_natAbs_sq_real (n : ℤ) : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
  rw [← abs_int_real_eq_natAbs, sq_abs]

private noncomputable def absCosSubCosMap (θ₀ : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  let fR : ℝ → ℂ := fun x => Complex.ofReal |Real.cos x - Real.cos θ₀|
  have hper : Function.Periodic fR (2 * Real.pi) := fun x => by
    simp [fR, Real.cos_add_two_pi]
  ⟨hper.lift, continuous_coinduced_dom.mpr (by
    have hcont : Continuous fR :=
      Complex.continuous_ofReal.comp
        (continuous_abs.comp (Real.continuous_cos.sub continuous_const))
    exact hcont.congr fun x => (hper.lift_coe x).symm)⟩

private lemma absCosSubCosMap_coe (θ₀ x : ℝ) :
    absCosSubCosMap θ₀ (x : AddCircle (2 * Real.pi)) =
      Complex.ofReal |Real.cos x - Real.cos θ₀| :=
  rfl

private lemma absCosSubCosMap_fourierCoeff (h2pi : Fact (0 < 2 * Real.pi)) {θ₀ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) {n : ℤ} (hn : 2 ≤ n.natAbs) :
    @fourierCoeff (2 * Real.pi) h2pi _ _ _ (absCosSubCosMap θ₀) n = Complex.ofReal
      ((2 / (Real.pi * ((n : ℝ) ^ 2 - 1))) *
        (Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ) -
          Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀)) := by
  have : Fact (0 < 2 * Real.pi) := h2pi
  have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hn_r_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hna : (2 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
  have hsq_eq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := int_natAbs_sq_real n
  have h1mn2 : (1 : ℂ) - (n : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have hn2 : (n : ℝ) ^ 2 = 1 := by
      have hsq : ((n : ℂ) ^ 2).re = (n : ℝ) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      have hre' := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hsq] at hre'
      linarith
    nlinarith only [hna, hsq_eq, hn2]
  have hn2m1_r : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hna, hsq_eq]
  rw [fourierCoeff_eq_intervalIntegral (absCosSubCosMap θ₀) n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let efn : ℝ → ℂ := fun x => Complex.exp (-((n : ℂ) * (x : ℂ) * Complex.I))
  have hfourier_eq : ∀ x : ℝ,
      (fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi))) •
        absCosSubCosMap θ₀ (x : AddCircle (2 * Real.pi)) =
      efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| := fun x => by
    rw [absCosSubCosMap_coe, smul_eq_mul, fourier_coe_apply]
    dsimp only [efn]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  simp_rw [hfourier_eq]
  let F : ℝ → ℂ := fun x =>
    efn x * ((Complex.sin (x : ℂ) - Complex.I * (n : ℂ) * Complex.cos (x : ℂ)) /
        (1 - (n : ℂ) ^ 2) +
      Complex.cos (θ₀ : ℂ) / (Complex.I * (n : ℂ)))
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F (efn x * (Complex.cos (x : ℂ) - Complex.cos (θ₀ : ℂ))) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -((n : ℂ) * (t : ℂ) * Complex.I))
        (-((n : ℂ) * Complex.I)) x := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      convert ((hc.const_mul (n : ℂ)).mul_const Complex.I).neg using 1; ring
    have he : HasDerivAt efn (efn x * -((n : ℂ) * Complex.I)) x := h1.cexp
    have hcos : HasDerivAt (fun t : ℝ => Complex.cos (t : ℂ)) (-Complex.sin (x : ℂ)) x := by
      simpa using (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal
    have hsin : HasDerivAt (fun t : ℝ => Complex.sin (t : ℂ)) (Complex.cos (x : ℂ)) x := by
      simpa using (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal
    have h2 : HasDerivAt
        (fun t : ℝ => (Complex.sin (t : ℂ) - Complex.I * (n : ℂ) * Complex.cos (t : ℂ)) /
            (1 - (n : ℂ) ^ 2) + Complex.cos (θ₀ : ℂ) / (Complex.I * (n : ℂ)))
        ((Complex.cos (x : ℂ) + Complex.I * (n : ℂ) * Complex.sin (x : ℂ)) /
          (1 - (n : ℂ) ^ 2)) x := by
      have hd := ((hsin.sub (hcos.const_mul (Complex.I * (n : ℂ)))).div_const
        (1 - (n : ℂ) ^ 2)).add_const (Complex.cos (θ₀ : ℂ) / (Complex.I * (n : ℂ)))
      convert hd using 1; ring
    have hmul := he.mul h2
    convert hmul using 1
    have hIn : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hn_ne
    field_simp [h1mn2, hIn]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; simp only [hI2]; ring
  have hcont_base : Continuous fun x : ℝ => efn x * (Complex.cos (x : ℂ) -
    Complex.cos (θ₀ : ℂ)) :=
    by dsimp only [efn]; fun_prop
  have hcont_abs : Continuous fun x : ℝ => efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| := by
    dsimp only [efn]; fun_prop
  have hsplit1 : ∫ x in (-Real.pi)..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
      (∫ x in (-Real.pi)..(-θ₀), efn x * Complex.ofReal |Real.cos x - Real.cos θ₀|) +
      (∫ x in (-θ₀)..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable _ _) (hcont_abs.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ x in (-θ₀)..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
      (∫ x in (-θ₀)..θ₀, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀|) +
      (∫ x in θ₀..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable _ _) (hcont_abs.intervalIntegrable _ _)).symm
  have hleft : ∫ x in (-Real.pi)..(-θ₀), efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
      -(F (-θ₀) - F (-Real.pi)) := by
    have hcongr : ∫ x in (-Real.pi)..(-θ₀), efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
        ∫ x in (-Real.pi)..(-θ₀), -(efn x * (Complex.cos (x : ℂ) - Complex.cos (θ₀ : ℂ))) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rcases hx with ⟨hx1, hx2⟩
      have hle : Real.cos x ≤ Real.cos θ₀ := by
        rw [← Real.cos_neg x]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      rw [abs_of_nonpos (by linarith), Complex.ofReal_neg, Complex.ofReal_sub,
        Complex.ofReal_cos, Complex.ofReal_cos]
      ring
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
        (hcont_base.intervalIntegrable _ _)]
  have hmid : ∫ x in (-θ₀)..θ₀, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
      F θ₀ - F (-θ₀) := by
    have hcongr : ∫ x in (-θ₀)..θ₀, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
        ∫ x in (-θ₀)..θ₀, efn x * (Complex.cos (x : ℂ) - Complex.cos (θ₀ : ℂ)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hge : Real.cos θ₀ ≤ Real.cos x := by
        rw [← Real.cos_abs x]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [abs_le.mpr hx]⟩
          ⟨hθ₀_pos.le, by linarith⟩ (abs_le.mpr hx)
      rw [abs_of_nonneg (by linarith), Complex.ofReal_sub, Complex.ofReal_cos, Complex.ofReal_cos]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hcont_base.intervalIntegrable _ _)]
  have hright : ∫ x in θ₀..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
      -(F Real.pi - F θ₀) := by
    have hcongr : ∫ x in θ₀..Real.pi, efn x * Complex.ofReal |Real.cos x - Real.cos θ₀| =
        ∫ x in θ₀..Real.pi, -(efn x * (Complex.cos (x : ℂ) - Complex.cos (θ₀ : ℂ))) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rcases hx with ⟨hx1, hx2⟩
      have hle : Real.cos x ≤ Real.cos θ₀ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith, hx2⟩ hx1
      rw [abs_of_nonpos (by linarith), Complex.ofReal_neg, Complex.ofReal_sub,
        Complex.ofReal_cos, Complex.ofReal_cos]
      ring
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
        (hcont_base.intervalIntegrable _ _)]
  have hF_per : F Real.pi = F (-Real.pi) := by
    have he_per : efn Real.pi = efn (-Real.pi) := by
      dsimp only [efn]
      have hdiff : -((n : ℂ) * (Real.pi : ℂ) * Complex.I) =
          -((n : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) +
            ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [F, he_per, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_neg, Real.cos_neg,
      Real.sin_pi, neg_zero]
  rw [hsplit1, hsplit2, hleft, hmid, hright, hF_per]
  have hcomb : -(F (-θ₀) - F (-Real.pi)) + (F θ₀ - F (-θ₀) + -(F (-Real.pi) - F θ₀)) =
      2 * (F θ₀ - F (-θ₀)) := by ring
  rw [hcomb]
  have he_pos : efn θ₀ = (Real.cos ((n : ℝ) * θ₀) : ℂ) -
      Complex.I * (Real.sin ((n : ℝ) * θ₀) : ℂ) := by
    dsimp only [efn]
    rw [show -((n : ℂ) * (θ₀ : ℂ) * Complex.I) =
        ((-((n : ℝ) * θ₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have he_neg : efn (-θ₀) = (Real.cos ((n : ℝ) * θ₀) : ℂ) +
      Complex.I * (Real.sin ((n : ℝ) * θ₀) : ℂ) := by
    dsimp only [efn]
    rw [show -((n : ℂ) * ((-θ₀ : ℝ) : ℂ) * Complex.I) =
        (((n : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hdiff_F : F θ₀ - F (-θ₀) =
      Complex.ofReal ((2 / ((n : ℝ) ^ 2 - 1)) *
        (Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ) -
          Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀)) := by
    simp only [F, he_pos, he_neg, Complex.ofReal_neg, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      Real.sin_neg, Real.cos_neg]
    have hIn : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hn_ne
    have hn2m1_c : (n : ℂ) ^ 2 - 1 ≠ 0 := fun h => h1mn2 (by linear_combination -h)
    push_cast
    field_simp [h1mn2, hIn, hn_ne, hn2m1_c]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    ring_nf; simp only [hI3]; ring
  rw [hdiff_F, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast; field_simp [hpi, hn2m1_r, hn_r_ne]

private lemma summable_four_div_pi_sq_sub_one :
    Summable fun m : ℕ => if 2 ≤ m then 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) else 0 := by
  have htele : Summable fun m : ℕ =>
      if 2 ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) else 0 := by
    have hshift : Summable fun n : ℕ =>
        (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
      refine summable_of_sum_range_le (c := 1)
        (fun n => div_nonneg (by norm_num) (mul_nonneg (by positivity) (by push_cast; linarith)))
        fun K => ?_
      have hsum : ∑ n ∈ Finset.range K,
          (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
          1 - 1 / ((K + 1 : ℕ) : ℝ) := by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub]; field_simp [h1, h2]; push_cast; ring
      rw [hsum]; linarith [show (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) by positivity]
    rw [← summable_nat_add_iff 2]
    exact hshift.congr fun n => by simp [show 2 ≤ n + 2 by omega]
  refine (htele.mul_left (4 / Real.pi)).of_nonneg_of_le (fun m => by
    split_ifs with hm
    · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by nlinarith))
    · exact le_rfl) fun m => ?_
  split_ifs with hm
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
    have hpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    rw [mul_one_div, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hpos)
      (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  · simp

private lemma abs_cos_sub_cos_tail_le {L : ℕ} (hL : 2 ≤ L) :
    let S : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
    Summable (fun n : ℤ => if n ∉ S then 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0) ∧
    (∑' n : ℤ, if n ∉ S then 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0) ≤
      16 / (Real.pi * (L : ℝ)) := by
  intro S
  have hsumm_nat := summable_four_div_pi_sq_sub_one
  have hdom : Summable fun n : ℤ =>
      if n ∉ S then 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0 := by
    have h1 : Summable fun n : ℤ => if 2 ≤ n.natAbs then
        4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0 := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hsumm_nat.congr fun n => by simp, hsumm_nat.congr fun n => by simp⟩
    refine h1.of_nonneg_of_le (fun n => ?_) fun n => ?_
    · by_cases hn : n ∈ S
      · simp [hn]
      · simp only [hn, not_false_eq_true, ↓reduceIte]
        have h2 : 2 ≤ n.natAbs := by simp only [S, Finset.mem_Icc] at hn; omega
        have hna : (2 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast h2
        exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by nlinarith only [hna]))
    · by_cases hn : n ∈ S
      · simp only [hn, not_true_eq_false, ↓reduceIte]
        by_cases h2 : 2 ≤ n.natAbs
        · simp only [h2, ↓reduceIte]
          have hna : (2 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast h2
          exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by nlinarith only [hna]))
        · simp [h2]
      · have h2 : 2 ≤ n.natAbs := by simp only [S, Finset.mem_Icc] at hn; omega
        simp [hn, h2]
  refine ⟨hdom, ?_⟩
  have hp_summ : Summable fun k : ℕ => 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1)) := by
    have h := (summable_nat_add_iff (L + 1)).mpr hsumm_nat
    exact h.congr fun k => by simp [show 2 ≤ k + (L + 1) by omega]
  have hpos_s : Summable fun m : ℕ =>
      if ((m : ℤ) ∉ S) then 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) else 0 := by
    have h := (summable_int_iff_summable_nat_and_neg.mp hdom).1
    exact h.congr fun m => by simp
  have hneg_s : Summable fun m : ℕ =>
      if (-(m + 1 : ℕ) : ℤ) ∉ S then 4 / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) else 0 := by
    have h := (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hdom).2
    refine h.congr fun m => ?_
    have habs : (-(m + 1 : ℕ) : ℤ).natAbs = m + 1 := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    simp only [habs]
  have hsplit_int :
      (∑' n : ℤ, if n ∉ S then 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0) =
        (∑' m : ℕ, if ((m : ℤ) ∉ S) then 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) else 0) +
        (∑' m : ℕ, if (-(m + 1 : ℕ) : ℤ) ∉ S then
          4 / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) else 0) := by
    have hsum_eq := tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ => if n ∉ S then 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) else 0)
      ((summable_int_iff_summable_nat_and_neg.mp hdom).1)
      ((summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hdom).2)
    rw [hsum_eq]
    refine congrArg₂ (· + ·) (tsum_congr fun m => by simp) (tsum_congr fun m => ?_)
    have hneg' : -((m : ℤ) + 1) = (-(m + 1 : ℕ) : ℤ) := by omega
    have habs : (-(m + 1 : ℕ) : ℤ).natAbs = m + 1 := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    rw [hneg', habs]
  have h1 : (∑' m : ℕ, if ((m : ℤ) ∉ S) then 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) else 0) =
      ∑' k : ℕ, 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1)) := by
    rw [← hpos_s.sum_add_tsum_nat_add (L + 1)]
    have hhead : ∑ m ∈ Finset.range (L + 1),
        (if ((m : ℤ) ∉ S) then 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_range] at hm
        have hmem : (m : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
        simp only [hmem, not_true_eq_false, ↓reduceIte]
    rw [hhead, zero_add]
    refine tsum_congr fun k => ?_
    have hnot : ((k + (L + 1) : ℕ) : ℤ) ∉ S := by simp only [S, Finset.mem_Icc]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte]
  have h2 : (∑' m : ℕ, if (-(m + 1 : ℕ) : ℤ) ∉ S then
        4 / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) else 0) =
      ∑' k : ℕ, 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1)) := by
    rw [← hneg_s.sum_add_tsum_nat_add L]
    have hhead : ∑ m ∈ Finset.range L,
        (if (-(m + 1 : ℕ) : ℤ) ∉ S then 4 / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_range] at hm
        have hmem : (-(m + 1 : ℕ) : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
        simp only [hmem, not_true_eq_false, ↓reduceIte]
    rw [hhead, zero_add]
    refine tsum_congr fun k => ?_
    have hadd : k + L + 1 = k + (L + 1) := by omega
    have hnot : (-(k + (L + 1) : ℕ) : ℤ) ∉ S := by simp only [S, Finset.mem_Icc]; omega
    rw [hadd]
    simp only [hnot, not_false_eq_true, ↓reduceIte]
  rw [hsplit_int, h1, h2]
  have htsum_le : ∑' k : ℕ, 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1)) ≤
      8 / (Real.pi * (L : ℝ)) := by
    refine hp_summ.tsum_le_of_sum_range_le fun K => ?_
    have hbound_k : ∀ k : ℕ, 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1)) ≤
        (4 / Real.pi) * (1 / ((k + L : ℕ) : ℝ) - 1 / ((k + L + 1 : ℕ) : ℝ)) := fun k => by
      have hm : (2 : ℝ) ≤ ((k + (L + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + (L + 1))
      have ha : (0 : ℝ) < ((k + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : (0 : ℝ) < ((k + L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq_m : ((k + (L + 1) : ℕ) : ℝ) = ((k + L + 1 : ℕ) : ℝ) := by push_cast; ring
      have hdiff : 1 / ((k + L : ℕ) : ℝ) - 1 / ((k + L + 1 : ℕ) : ℝ) =
          1 / (((k + L : ℕ) : ℝ) * ((k + L + 1 : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']; push_cast; ring
      rw [hdiff, heq_m, mul_one_div, div_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have hkl : ((k + L : ℕ) : ℝ) = ((k + L + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hkl]; nlinarith
    calc ∑ k ∈ Finset.range K, 4 / (Real.pi * ((((k + (L + 1) : ℕ) : ℝ) ^ 2) - 1))
        ≤ ∑ k ∈ Finset.range K,
            (4 / Real.pi) * (1 / ((k + L : ℕ) : ℝ) - 1 / ((k + L + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => hbound_k k
      _ = (4 / Real.pi) * ∑ k ∈ Finset.range K,
            (1 / ((k + L : ℕ) : ℝ) - 1 / ((k + L + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ = (4 / Real.pi) * (1 / (L : ℝ) - 1 / ((K + L : ℕ) : ℝ)) := by
          congr 1
          induction K with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
      _ ≤ 8 / (Real.pi * (L : ℝ)) := by
          have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
          have h1' : 1 / (L : ℝ) - 1 / ((K + L : ℕ) : ℝ) ≤ 1 / (L : ℝ) := by
            linarith [show (0 : ℝ) ≤ 1 / ((K + L : ℕ) : ℝ) by positivity]
          calc (4 / Real.pi) * (1 / (L : ℝ) - 1 / ((K + L : ℕ) : ℝ))
              ≤ (4 / Real.pi) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left h1' (by positivity)
            _ = 4 / (Real.pi * (L : ℝ)) := by ring
            _ ≤ 8 / (Real.pi * (L : ℝ)) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h16 : 8 / (Real.pi * (L : ℝ)) + 8 / (Real.pi * (L : ℝ)) = 16 / (Real.pi * (L : ℝ)) := by ring
  linarith only [htsum_le, h16]

/-- Cosine Fourier approximation of `|cos φ - cos θ₀|` on `ℝ` for `0 < θ₀ < π / 2`:
separates out the `|n| ≤ 1` modes `c₀ + c₁ e^{i φ} + c_{-1} e^{-i φ}` (which vanish against
`jacksonWeight d`) and gives explicit `m ≥ 2` cosine terms up to `16 / (π * L)` error. -/
private lemma abs_cos_sub_cos_approx {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ c0 c1 cm1 : ℂ, ∀ φ : ℝ,
      |(|Real.cos φ - Real.cos θ₀|) -
          ((c0 + c1 * Complex.exp (Complex.I * (φ : ℂ)) +
            cm1 * Complex.exp (-(Complex.I * (φ : ℂ)))).re +
          ∑ m ∈ Finset.Icc 2 L,
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) * Real.cos ((m : ℝ) * φ))| ≤
        16 / (Real.pi * (L : ℝ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
  let g := absCosSubCosMap θ₀
  have hcoeff : ∀ n : ℤ, 2 ≤ n.natAbs →
      fourierCoeff g n = Complex.ofReal
        ((2 / (Real.pi * ((n : ℝ) ^ 2 - 1))) *
          (Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ) -
            Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀)) := fun n hn =>
    absCosSubCosMap_fourierCoeff ⟨h2pi_pos⟩ hθ₀_pos hθ₀_lt hn
  have hbound_n : ∀ n : ℤ, 2 ≤ n.natAbs →
      ‖fourierCoeff g n‖ ≤ 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) := fun n hn => by
    rw [hcoeff n hn, Complex.norm_real, Real.norm_eq_abs]
    have hna : (2 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
    have hsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := (int_natAbs_sq_real n).symm
    have hden_pos : 0 < Real.pi * ((n.natAbs : ℝ) ^ 2 - 1) :=
      mul_pos Real.pi_pos (by nlinarith only [hna])
    rw [hsq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden_pos]
    have hinner : |Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ) -
        Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀| ≤ 2 := by
      have h1 : |Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_int_real_eq_natAbs]
        have hs := Real.abs_sin_le_one ((n : ℝ) * θ₀)
        have hc := Real.abs_cos_le_one θ₀
        have hnum : |Real.sin ((n : ℝ) * θ₀)| * |Real.cos θ₀| ≤ 1 := by
          nlinarith [abs_nonneg (Real.sin ((n : ℝ) * θ₀)), abs_nonneg (Real.cos θ₀)]
        exact (div_le_one (by linarith)).mpr (by linarith)
      have h2 : |Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀| ≤ 1 := by
        rw [abs_mul]
        have hc := Real.abs_cos_le_one ((n : ℝ) * θ₀)
        have hs := Real.abs_sin_le_one θ₀
        nlinarith [abs_nonneg (Real.cos ((n : ℝ) * θ₀)), abs_nonneg (Real.sin θ₀)]
      exact (abs_sub _ _).trans (by linarith)
    calc 2 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) *
            |Real.sin ((n : ℝ) * θ₀) * Real.cos θ₀ / (n : ℝ) -
              Real.cos ((n : ℝ) * θ₀) * Real.sin θ₀|
        ≤ 2 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) * 2 :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 4 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1)) := by ring
  have hsumm_nat := summable_four_div_pi_sq_sub_one
  have hsumm_g : Summable (fourierCoeff g) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 2]
      refine ((summable_nat_add_iff 2).mpr hsumm_nat).of_norm_bounded fun k => ?_
      have hb := hbound_n ((k + 2 : ℕ) : ℤ) (by rw [Int.natAbs_natCast]; omega)
      rw [Int.natAbs_natCast] at hb
      simpa [show 2 ≤ k + 2 by omega] using hb
    · rw [← summable_nat_add_iff 2]
      refine ((summable_nat_add_iff 2).mpr hsumm_nat).of_norm_bounded fun k => ?_
      have hb := hbound_n (-((k + 2 : ℕ) : ℤ)) (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)
      rw [Int.natAbs_neg, Int.natAbs_natCast] at hb
      simpa [show 2 ≤ k + 2 by omega] using hb
  refine ⟨fourierCoeff g 0, fourierCoeff g 1, fourierCoeff g (-1), fun φ => ?_⟩
  have hseries := hasSum_fourier_series_of_summable hsumm_g
  have hhasSum : HasSum (fun n : ℤ =>
      fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)))
      (Complex.ofReal |Real.cos φ - Real.cos θ₀|) := by
    have hev := (ContinuousMap.evalCLM ℂ (φ : AddCircle (2 * Real.pi))).hasSum hseries
    have hg_val : g (φ : AddCircle (2 * Real.pi)) = Complex.ofReal |Real.cos φ - Real.cos θ₀| :=
      absCosSubCosMap_coe θ₀ φ
    simpa [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hg_val] using hev
  let S : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hf_val : ∀ n : ℤ,
      fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := fun n => by
    simp only [fourier_coe_apply]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  have hf_norm : ∀ n : ℤ,
      ‖fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi))‖ = 1 := fun n => by
    rw [hf_val, show Complex.I * (n : ℂ) * (φ : ℂ) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hfin_eq :
      (∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi))).re =
        (fourierCoeff g 0 + fourierCoeff g 1 * Complex.exp (Complex.I * (φ : ℂ)) +
          fourierCoeff g (-1) * Complex.exp (-(Complex.I * (φ : ℂ)))).re +
        ∑ m ∈ Finset.Icc 2 L,
          (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
              Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) * Real.cos ((m : ℝ) * φ) := by
    let lowS : Finset ℤ := {0, 1, -1}
    let posS : Finset ℤ := (Finset.Icc 2 L).image (fun m : ℕ => (m : ℤ))
    let negS : Finset ℤ := (Finset.Icc 2 L).image (fun m : ℕ => -(m : ℤ))
    have hdecomp : S = lowS ∪ (posS ∪ negS) := by
      ext n
      simp only [S, lowS, posS, negS, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hn
        by_cases h0 : n = 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : n = 1
          · exact Or.inl (Or.inr (Or.inl h1))
          · by_cases hm1 : n = -1
            · exact Or.inl (Or.inr (Or.inr hm1))
            · right
              by_cases hp : 0 < n
              · left; exact ⟨n.toNat, by omega, by omega⟩
              · right; exact ⟨(-n).toNat, by omega, by omega⟩
      · rintro ((rfl | rfl | rfl) | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hdisj1 : Disjoint lowS (posS ∪ negS) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [lowS, posS, negS, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_image, Finset.mem_Icc] at hn1 hn2
      rcases hn1 with rfl | rfl | rfl <;> rcases hn2 with ⟨m, hm, h⟩ | ⟨m, hm, h⟩ <;> omega
    have hdisj2 : Disjoint posS negS := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [posS, negS, Finset.mem_image, Finset.mem_Icc] at hn1 hn2
      rcases hn1 with ⟨m1, hm1, rfl⟩; rcases hn2 with ⟨m2, hm2, h⟩; omega
    rw [hdecomp, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Complex.add_re, Complex.add_re]
    have hlow : ∑ n ∈ lowS,
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
        fourierCoeff g 0 + fourierCoeff g 1 * Complex.exp (Complex.I * (φ : ℂ)) +
          fourierCoeff g (-1) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
      dsimp only [lowS]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [hf_val, smul_eq_mul]
      norm_num
      ring
    rw [hlow]
    have hpos : ∑ n ∈ posS,
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
        ∑ m ∈ Finset.Icc 2 L,
          Complex.ofReal ((2 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
              Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀)) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      dsimp only [posS]
      rw [Finset.sum_image (fun x _ y _ hxy => Nat.cast_injective hxy)]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [smul_eq_mul, hf_val, hcoeff (m : ℤ) (by simpa using hm.1)]
      simp
    have hneg : ∑ n ∈ negS,
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
        ∑ m ∈ Finset.Icc 2 L,
          Complex.ofReal ((2 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
              Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀)) *
            Complex.exp (-(Complex.I * (m : ℂ) * (φ : ℂ))) := by
      dsimp only [negS]
      rw [Finset.sum_image (fun x _ y _ hxy => Nat.cast_injective (neg_inj.mp hxy))]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [smul_eq_mul, hf_val, hcoeff (-(m : ℤ)) (by simpa using hm.1)]
      congr 1
      · congr 1
        simp only [Int.cast_neg, Int.cast_natCast, neg_sq, neg_mul, Real.sin_neg, Real.cos_neg,
          neg_div_neg_eq]
      · congr 1; push_cast; ring
    rw [hpos, hneg, ← Complex.add_re, ← Finset.sum_add_distrib, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_add]
    have hcos_e : Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) +
        Complex.exp (-(Complex.I * (m : ℂ) * (φ : ℂ))) =
        Complex.ofReal (2 * Real.cos ((m : ℝ) * φ)) := by
      rw [show Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        show -((((m : ℝ) * φ : ℝ) : ℂ) * Complex.I) = ((-((m : ℝ) * φ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hcos_e, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hnorm_diff :
      |(|Real.cos φ - Real.cos θ₀|) -
        (∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n
          (φ : AddCircle (2 * Real.pi))).re| ≤
      ‖Complex.ofReal |Real.cos φ - Real.cos θ₀| -
        ∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n
          (φ : AddCircle (2 * Real.pi))‖ := by
    rw [show |Real.cos φ - Real.cos θ₀| -
        (∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n
          (φ : AddCircle (2 * Real.pi))).re =
        (Complex.ofReal |Real.cos φ - Real.cos θ₀| -
          ∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n
            (φ : AddCircle (2 * Real.pi))).re by simp]
    exact Complex.abs_re_le_norm _
  rw [← hfin_eq]
  refine hnorm_diff.trans ?_
  have hsub_tsum :
      Complex.ofReal |Real.cos φ - Real.cos θ₀| -
        ∑ n ∈ S, fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
      ∑' n : ℤ, if n ∉ S then
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) else 0 := by
    have hs_all : Summable fun n : ℤ =>
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) :=
      hhasSum.summable
    have hfin_eq' : ∑ n ∈ S, fourierCoeff g n •
          fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) =
        ∑' n : ℤ, if n ∈ S then
          fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) else 0 := by
      rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
      exact Finset.sum_congr rfl fun n hn => by simp [hn]
    have hs_fin : Summable fun n : ℤ => if n ∈ S then
        fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi)) else 0 :=
      summable_of_ne_finset_zero (s := S) (fun n hn => by simp [hn])
    rw [← hhasSum.tsum_eq, hfin_eq', ← hs_all.tsum_sub hs_fin]
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ S <;> simp [hn]
  rw [hsub_tsum]
  have hs_tail : Summable fun n : ℤ =>
      ‖if n ∉ S then fourierCoeff g n • fourier (T := 2 * Real.pi) n (φ : AddCircle (2 * Real.pi))
        else 0‖ := by
    refine (hsumm_g.norm).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n ∈ S
    · simp [hn]
    · simp only [hn, not_false_eq_true, ↓reduceIte, norm_smul, hf_norm, mul_one, le_rfl]
  obtain ⟨hdom, htail_le⟩ := abs_cos_sub_cos_tail_le hL
  refine (norm_tsum_le_tsum_norm hs_tail).trans ?_
  refine (Summable.tsum_le_tsum (fun n => ?_) hs_tail hdom).trans htail_le
  by_cases hn : n ∈ S
  · have hn' : n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := hn
    simp only [hn, hn', not_true_eq_false, ↓reduceIte, norm_zero, le_rfl]
  · have hn' : n ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) := hn
    simp only [hn, hn', not_false_eq_true, ↓reduceIte, norm_smul, hf_norm, mul_one]
    have h2 : 2 ≤ n.natAbs := by simp only [S, Finset.mem_Icc] at hn; omega
    exact hbound_n n h2

private lemma regime2_main_lb {d L : ℕ} (hd : 16384 ≤ d) (hL : 4 * d ≤ L) {θ₀ : ℝ}
    (hsin_pos : 0 < Real.sin θ₀) (hsin_ge_d : 8192 / (d : ℝ) ≤ Real.sin θ₀) :
    Real.sin θ₀ / (512 * (d : ℝ)) ≤
      ∑ m ∈ Finset.Icc (d + 2) L,
        (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
          ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) *
          (∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let W : ℕ → ℝ := fun m =>
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)
  have hsub : Finset.Icc (3 * d) (3 * d + d / 2) ⊆ Finset.Icc (d + 2) L := by
    intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  have hnn : ∀ m ∈ Finset.Icc (d + 2) L,
      0 ≤ (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
        ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m := fun m hm => by
    rw [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hWnn : 0 ≤ W m := by
      simpa [W] using sum_jacksonWeight_cos_nonneg (d := d) (by omega) (m : ℤ)
    exact mul_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (by nlinarith only [hm2])))
        (mul_nonneg (sq_nonneg _) hsin_pos.le))
      hWnn
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm)
  have hcos_sum : (d : ℝ) / 8 ≤ ∑ m ∈ Finset.Icc (3 * d) (3 * d + d / 2),
      (Real.cos ((m : ℝ) * θ₀)) ^ 2 := by
    have h1 := sum_Icc_cos_sq_ge (3 * d) (d / 2) hsin_pos
    have hcard : (d : ℝ) / 2 ≤ ((d / 2 + 1 : ℕ) : ℝ) := by
      have hnat : d ≤ 2 * (d / 2 + 1) := by omega
      have hreal : (d : ℝ) ≤ 2 * ((d / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have hinv : 1 / (2 * Real.sin θ₀) ≤ (d : ℝ) / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h8192 : (8192 : ℝ) ≤ Real.sin θ₀ * (d : ℝ) := (div_le_iff₀ hd_pos).mp hsin_ge_d
      linarith only [h8192]
    linarith only [h1, hcard, hinv]
  have hslice :
      ((1 / (16 * (d : ℝ) ^ 2)) * Real.sin θ₀ * (1 / 4)) *
          ∑ m ∈ Finset.Icc (3 * d) (3 * d + d / 2), (Real.cos ((m : ℝ) * θ₀)) ^ 2 ≤
        ∑ m ∈ Finset.Icc (3 * d) (3 * d + d / 2),
          (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hm_le : (m : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * d)
    have hden_pos : 0 < Real.pi * ((m : ℝ) ^ 2 - 1) := mul_pos Real.pi_pos (by nlinarith only [hm2])
    have h4pi : 1 / (16 * (d : ℝ) ^ 2) ≤ 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hmsq : (m : ℝ) ^ 2 - 1 ≤ 16 * (d : ℝ) ^ 2 := by nlinarith only [hm2, hm_le]
      nlinarith only [Real.pi_pos, hpi4, hmsq]
    have hW_ge : 1 / 4 ≤ W m := sum_jacksonWeight_cos_ge_quarter (by omega) hm.1 hm.2
    have hcs_nn : 0 ≤ (Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀ :=
      mul_nonneg (sq_nonneg _) hsin_pos.le
    calc (1 / (16 * (d : ℝ) ^ 2)) * Real.sin θ₀ * (1 / 4) * (Real.cos ((m : ℝ) * θ₀)) ^ 2
        = (1 / (16 * (d : ℝ) ^ 2)) * ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * (1 / 4) := by
          ring
      _ ≤ (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4pi hcs_nn) hW_ge (by norm_num) (by positivity)
  calc Real.sin θ₀ / (512 * (d : ℝ))
      = ((1 / (16 * (d : ℝ) ^ 2)) * Real.sin θ₀ * (1 / 4)) * ((d : ℝ) / 8) := by
        field_simp [hd_pos.ne']; ring
    _ ≤ ((1 / (16 * (d : ℝ) ^ 2)) * Real.sin θ₀ * (1 / 4)) *
          ∑ m ∈ Finset.Icc (3 * d) (3 * d + d / 2), (Real.cos ((m : ℝ) * θ₀)) ^ 2 :=
        mul_le_mul_of_nonneg_left hcos_sum (by positivity)
    _ ≤ _ := hslice

private lemma regime2_cross_le {d L : ℕ} (hd : 16384 ≤ d) (hL : d + 2 ≤ L) (θ₀ : ℝ) :
    |∑ m ∈ Finset.Icc (d + 2) L,
        (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
          (Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ)) *
          (∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j))| ≤
      2 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have habs_w : ∑ j : Fin (6 * d), |jacksonWeight d j| = 2 := sum_abs_jacksonWeight (by omega)
  let W : ℕ → ℝ := fun m =>
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)
  have hW_le : ∀ m : ℕ, |W m| ≤ 2 := fun m => by
    calc |W m| ≤ ∑ j : Fin (6 * d), |jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (6 * d), |jacksonWeight d j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ = 2 := habs_w
  calc |∑ m ∈ Finset.Icc (d + 2) L,
          (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ)) * W m|
      ≤ ∑ m ∈ Finset.Icc (d + 2) L,
          (8 / Real.pi) * (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [Finset.mem_Icc] at hm
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        have hden_pos : 0 < Real.pi * ((m : ℝ) ^ 2 - 1) :=
          mul_pos Real.pi_pos (by nlinarith only [hm2])
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos hden_pos, abs_div, abs_of_pos (by linarith : (0 : ℝ) < m)]
        have htrig : |Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀| ≤ 1 := by
          rw [abs_mul, abs_mul]
          have hs := Real.abs_sin_le_one ((m : ℝ) * θ₀)
          have hc1 := Real.abs_cos_le_one ((m : ℝ) * θ₀)
          have hc2 := Real.abs_cos_le_one θ₀
          have h12 : |Real.sin ((m : ℝ) * θ₀)| * |Real.cos ((m : ℝ) * θ₀)| ≤ 1 := by
            nlinarith [abs_nonneg (Real.sin ((m : ℝ) * θ₀)), abs_nonneg (Real.cos ((m : ℝ) * θ₀))]
          nlinarith [mul_nonneg (abs_nonneg (Real.sin ((m : ℝ) * θ₀)))
            (abs_nonneg (Real.cos ((m : ℝ) * θ₀))), abs_nonneg (Real.cos θ₀)]
        calc 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) *
              (|Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀| / (m : ℝ)) *
              |W m|
            ≤ 4 / (Real.pi * ((m : ℝ) ^ 2 - 1)) * (1 / (m : ℝ)) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right htrig (by linarith)) (by positivity))
                (hW_le m) (abs_nonneg _) (by positivity)
          _ = (8 / Real.pi) * (1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) := by
              have hm0 : (m : ℝ) ≠ 0 := by linarith
              have hm21 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hm2]
              field_simp [Real.pi_pos.ne', hm0, hm21]; ring
    _ = (8 / Real.pi) * ∑ m ∈ Finset.Icc (d + 2) L, 1 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ (8 / Real.pi) * (1 / (2 * (d : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have htele : ∀ n : ℕ, 1 ≤ n →
            ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) =
              1 / 4 - 1 / (2 * (n : ℝ) * ((n : ℝ) + 1)) := fun n hn => by
          induction n with
          | zero => omega
          | succ k ih =>
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · simp; norm_num
            · have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
              rw [hIcc, Finset.sum_insert hnot, ih hk]
              have h1 : (k : ℝ) ≠ 0 := by positivity
              have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have h3 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              have hfac : ((k + 1 : ℕ) : ℝ) ^ 2 - 1 = (k : ℝ) * ((k + 2 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hfac]; push_cast; field_simp [h1, h2, h3]; ring
        have hsplit : Finset.Icc 2 L = Finset.Icc 2 (d + 1) ∪ Finset.Icc (d + 2) L := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 2 (d + 1)) (Finset.Icc (d + 2) L) := by
          rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        have hsum_eq : ∑ m ∈ Finset.Icc (d + 2) L, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) =
            1 / (2 * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1)) -
              1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) := by
          have := Finset.sum_union hdisj (f :=
            fun m : ℕ => (1 : ℝ) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)))
          rw [← hsplit, htele L (by omega), htele (d + 1) (by omega)] at this
          linarith
        rw [hsum_eq]
        have h1 : 1 / (2 * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1)) ≤
          1 / (2 * (d : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith [hd_pos]
        linarith [show (0 : ℝ) ≤ 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) by positivity]
    _ ≤ 2 / (d : ℝ) ^ 2 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h8 : 8 / Real.pi ≤ 4 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        calc (8 / Real.pi) * (1 / (2 * (d : ℝ) ^ 2))
            ≤ 4 * (1 / (2 * (d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = 2 / (d : ℝ) ^ 2 := by ring

/-- `ℓ₁`-distance moment-matching pair (Regime 2: moderate `ε`,
`1 / (4096 * d) < ε ≤ 1 / (16384 * 16384)` with `d ≥ 16384`):
exact moments `0..d`, mean `1`, nonnegative values `v_j ≤ 32 * (16384 * ε * d)²`, and
`E_{μ₋}[|v - 1|] - E_{μ₊}[|v - 1|] ≥ 4 * ε`. -/
theorem l1_jackson_pair_regime2 {d : ℕ} (hd : 16384 ≤ d) {ε : ℝ}
    (hε_lo : 1 / (4096 * (d : ℝ)) < ε) (hε_hi : ε ≤ 1 / (16384 * 16384 : ℝ)) :
    ∃ (μP μM v : Fin (6 * d) → ℝ),
      (∀ j, 0 ≤ μP j) ∧ (∑ j : Fin (6 * d), μP j = 1) ∧
      (∀ j, 0 ≤ μM j) ∧ (∑ j : Fin (6 * d), μM j = 1) ∧
      (∀ j, 0 ≤ v j ∧ v j ≤ 32 * (16384 * ε * (d : ℝ)) ^ 2) ∧
      (∑ j : Fin (6 * d), μP j * v j = 1) ∧
      (∑ j : Fin (6 * d), μM j * v j = 1) ∧
      (∀ r ≤ d, ∑ j : Fin (6 * d), μP j * v j ^ r = ∑ j : Fin (6 * d), μM j * v j ^ r) ∧
      (4 * ε ≤
        (∑ j : Fin (6 * d), μM j * |v j - 1|) - (∑ j : Fin (6 * d), μP j * |v j - 1|)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd16 : (16384 : ℝ) ≤ d := by exact_mod_cast hd
  have hε_pos : 0 < ε := lt_trans (by positivity) hε_lo
  let θ₀ : ℝ := 1 / (16384 * ε * (d : ℝ))
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt_quarter : θ₀ < 1 / 4 := by
    dsimp only [θ₀]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4096 * (d : ℝ))).mp hε_lo
    linarith
  have hθ₀_lt_pi2 : θ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hθ₀_ge : 16384 / (d : ℝ) ≤ θ₀ := by
    dsimp only [θ₀]
    rw [div_le_div_iff₀ hd_pos (by positivity)]
    have h1 : 16384 * 16384 * ε ≤ 1 := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16384 * 16384)).mp hε_hi
      linarith
    nlinarith
  have hsin_ge : θ₀ / 2 ≤ Real.sin θ₀ := by
    have h1 := Real.mul_le_sin hθ₀_pos.le hθ₀_lt_pi2.le
    have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith
  have hsin_pos : 0 < Real.sin θ₀ := by linarith
  have hsin_ge_d : 8192 / (d : ℝ) ≤ Real.sin θ₀ := by
    have hhalf : 8192 / (d : ℝ) = (16384 / (d : ℝ)) / 2 := by ring
    linarith
  have hb1_eq : jacksonCoeff d 1 = (2 * (d : ℝ) ^ 2 - 2) / (2 * (d : ℝ) ^ 2 + 1) :=
    jacksonCoeff_one (by omega)
  have hb1_ge_half : 1 / 2 ≤ jacksonCoeff d 1 := by
    rw [hb1_eq, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hb1_le_one : jacksonCoeff d 1 ≤ 1 := by
    rw [hb1_eq, div_le_one (by positivity)]; linarith
  have h1mb1_le : 1 - jacksonCoeff d 1 ≤ 3 / (2 * (d : ℝ) ^ 2) := by
    rw [hb1_eq]
    have hden : (0 : ℝ) < 2 * (d : ℝ) ^ 2 + 1 := by positivity
    rw [show 1 - (2 * (d : ℝ) ^ 2 - 2) / (2 * (d : ℝ) ^ 2 + 1) =
        3 / (2 * (d : ℝ) ^ 2 + 1) by field_simp [hden.ne']; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h1mcos_ge : θ₀ ^ 2 / 8 ≤ 1 - Real.cos θ₀ := by
    have hhalf : 1 - Real.cos θ₀ = 2 * (Real.sin (θ₀ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ₀ / 2)
      rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
      have hs := Real.sin_sq_add_cos_sq (θ₀ / 2)
      linarith
    rw [hhalf]
    have hsin2 : θ₀ / 4 ≤ Real.sin (θ₀ / 2) := by
      have h1 := Real.mul_le_sin (by positivity) (by linarith : θ₀ / 2 ≤ Real.pi / 2)
      have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      nlinarith
    have hsq : (θ₀ / 4) ^ 2 ≤ (Real.sin (θ₀ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hsin2 2
    nlinarith
  have h1mcos_le : 1 - Real.cos θ₀ ≤ θ₀ ^ 2 / 2 := by
    have hhalf : 1 - Real.cos θ₀ = 2 * (Real.sin (θ₀ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ₀ / 2)
      rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
      have hs := Real.sin_sq_add_cos_sq (θ₀ / 2)
      linarith
    rw [hhalf]
    have hsin_le : Real.sin (θ₀ / 2) ≤ θ₀ / 2 := Real.sin_le (by positivity)
    have hsin_nn : 0 ≤ Real.sin (θ₀ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith)
    have hsq : (Real.sin (θ₀ / 2)) ^ 2 ≤ (θ₀ / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
    nlinarith
  let denom : ℝ := 1 - jacksonCoeff d 1 * Real.cos θ₀
  have hdenom_ge : θ₀ ^ 2 / 16 ≤ denom := by
    have hdecomp : denom = (1 - jacksonCoeff d 1) + jacksonCoeff d 1 * (1 - Real.cos θ₀) := by
      dsimp only [denom]; ring
    rw [hdecomp]
    nlinarith
  have hdenom_pos : 0 < denom := lt_of_lt_of_le (by positivity) hdenom_ge
  have hdenom_le : denom ≤ θ₀ ^ 2 := by
    have hdecomp : denom = (1 - jacksonCoeff d 1) + jacksonCoeff d 1 * (1 - Real.cos θ₀) := by
      dsimp only [denom]; ring
    rw [hdecomp]
    have hsq_ge : (16384 / (d : ℝ)) ^ 2 ≤ θ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hθ₀_ge 2
    have h3 : 3 / (2 * (d : ℝ) ^ 2) ≤ θ₀ ^ 2 / 2 := by
      have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
      have hnum : 3 / (2 * (d : ℝ) ^ 2) ≤ (16384 / (d : ℝ)) ^ 2 / 2 := by
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hd2]
      linarith
    nlinarith [show 0 ≤ 1 - Real.cos θ₀ by linarith [Real.cos_le_one θ₀]]
  let v : Fin (6 * d) → ℝ := fun j => (1 - Real.cos (θ₀ + jacksonAngle d j)) / denom
  have hv_aff : ∀ j, v j = 1 / denom + (-(1 / denom)) * Real.cos (θ₀ + jacksonAngle d j) :=
    fun j => by
    simp only [v]; ring
  have hv_bounds : ∀ j, 0 ≤ v j ∧ v j ≤ 32 * (16384 * ε * (d : ℝ)) ^ 2 := fun j => by
    constructor
    · exact div_nonneg (by linarith [Real.cos_le_one (θ₀ + jacksonAngle d j)]) hdenom_pos.le
    · have hnum : 1 - Real.cos (θ₀ + jacksonAngle d j) ≤ 2 := by
        linarith [Real.neg_one_le_cos (θ₀ + jacksonAngle d j)]
      calc v j ≤ 2 / denom := div_le_div_of_nonneg_right hnum hdenom_pos.le
        _ ≤ 2 / (θ₀ ^ 2 / 16) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom_ge
        _ = 32 * (16384 * ε * (d : ℝ)) ^ 2 := by
            dsimp only [θ₀]; field_simp [show 16384 * ε * (d : ℝ) ≠ 0 by positivity]; ring
  have hmeanP : ∑ j : Fin (6 * d), jacksonMuP d j * v j = 1 := by
    simp_rw [v, mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one, Finset.sum_sub_distrib,
      sum_jacksonMuP (d := d) (by omega), sum_jacksonMuP_cos_add (d := d) (by omega) θ₀]
    exact div_self hdenom_pos.ne'
  have hmom : ∀ r ≤ d,
      ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r = ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r :=
    fun r hr => by
      suffices h : ∑ j : Fin (6 * d), jacksonMuP d j * v j ^ r -
          ∑ j : Fin (6 * d), jacksonMuM d j * v j ^ r = 0 by linarith
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, jacksonMuP_sub_jacksonMuM, hv_aff]
      exact sum_jacksonWeight_affine_pow_eq_zero (by omega) θ₀ _ _ hr
  have hmeanM : ∑ j : Fin (6 * d), jacksonMuM d j * v j = 1 := by
    have h1 := hmom 1 (by omega)
    simp only [pow_one] at h1; linarith
  refine ⟨jacksonMuP d, jacksonMuM d, v, jacksonMuP_nonneg d, sum_jacksonMuP (by omega),
    jacksonMuM_nonneg d, sum_jacksonMuM (by omega), hv_bounds, hmeanP, hmeanM, hmom, ?_⟩
  -- Relate `∑ (μM - μP) |v_j - 1|` to `(-∑ w_j |cos(θ₀ + u_j) - cos θ₀|) / denom`.
  have habs_w : ∑ j : Fin (6 * d), |jacksonWeight d j| = 2 := sum_abs_jacksonWeight (by omega)
  have hshift_diff :
      |(∑ j : Fin (6 * d), jacksonMuM d j * |v j - 1| -
          ∑ j : Fin (6 * d), jacksonMuP d j * |v j - 1|) -
        (∑ j : Fin (6 * d), (-jacksonWeight d j) * |Real.cos (θ₀ +
          jacksonAngle d j) - Real.cos θ₀|) /
          denom| ≤
      3 / ((d : ℝ) ^ 2 * denom) := by
    have hcomb :
        (∑ j : Fin (6 * d), jacksonMuM d j * |v j - 1| -
            ∑ j : Fin (6 * d), jacksonMuP d j * |v j - 1|) -
          (∑ j : Fin (6 * d), (-jacksonWeight d j) *
            |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀|) / denom =
        (∑ j : Fin (6 * d), (-jacksonWeight d j) *
          (|Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| -
            |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀|)) / denom := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv_m1 : |v j - 1| =
          |Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| / denom := by
        have h1 : v j - 1 = -(Real.cos (θ₀ + jacksonAngle d j) -
            jacksonCoeff d 1 * Real.cos θ₀) / denom := by
          have hden_ne : 1 - jacksonCoeff d 1 * Real.cos θ₀ ≠ 0 := hdenom_pos.ne'
          simp only [v, denom]; field_simp [hden_ne]; ring
        rw [h1, abs_div, abs_neg, abs_of_pos hdenom_pos]
      rw [hv_m1]
      have hsub := jacksonMuP_sub_jacksonMuM d j
      have hden_ne : denom ≠ 0 := hdenom_pos.ne'
      field_simp [hden_ne]
      linear_combination
        -|Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| * hsub
    rw [hcomb, abs_div, abs_of_pos hdenom_pos]
    have hnum_le :
        |∑ j : Fin (6 * d), (-jacksonWeight d j) *
          (|Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| -
            |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀|)| ≤ 3 / (d : ℝ) ^ 2 := by
      calc |∑ j : Fin (6 * d), (-jacksonWeight d j) *
              (|Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| -
                |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀|)|
          ≤ ∑ j : Fin (6 * d), |jacksonWeight d j| * (1 - jacksonCoeff d 1) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_neg]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have htri := abs_abs_sub_abs_le_abs_sub
              (Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀)
              (Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀)
            have hdiff : (Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀) -
                (Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀) =
                (1 - jacksonCoeff d 1) * Real.cos θ₀ := by ring
            have h1mb1_nn : 0 ≤ 1 - jacksonCoeff d 1 := by linarith only [hb1_le_one]
            rw [hdiff, abs_mul, abs_of_nonneg h1mb1_nn] at htri
            exact htri.trans (mul_le_of_le_one_right h1mb1_nn (Real.abs_cos_le_one _))
        _ = 2 * (1 - jacksonCoeff d 1) := by rw [← Finset.sum_mul, habs_w]
        _ ≤ 3 / (d : ℝ) ^ 2 := by
            have hmul : 2 * (3 / (2 * (d : ℝ) ^ 2)) = 3 / (d : ℝ) ^ 2 := by ring
            linarith only [h1mb1_le, hmul]
    calc |∑ j : Fin (6 * d), (-jacksonWeight d j) *
            (|Real.cos (θ₀ + jacksonAngle d j) - jacksonCoeff d 1 * Real.cos θ₀| -
              |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀|)| / denom
        ≤ (3 / (d : ℝ) ^ 2) / denom := div_le_div_of_nonneg_right hnum_le hdenom_pos.le
      _ = 3 / ((d : ℝ) ^ 2 * denom) := by rw [div_div]
  -- Lower bound `∑ (-w_j) |cos(θ₀ + u_j) - cos θ₀|` via `abs_cos_sub_cos_approx` at `L := 10000 * d
  -- ^ 2`.
  let L : ℕ := 10000 * d ^ 2
  obtain ⟨c0, c1, cm1, happrox⟩ := abs_cos_sub_cos_approx hθ₀_pos hθ₀_lt_pi2 (L := L)
    (by dsimp only [L]; nlinarith)
  let W : ℕ → ℝ := fun m =>
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)
  have hW_cos_shift : ∀ m : ℕ,
      ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j)) =
        Real.cos ((m : ℝ) * θ₀) * W m := fun m => by
    have hpt : ∀ j : Fin (6 * d),
        jacksonWeight d j * Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j)) =
          Real.cos ((m : ℝ) * θ₀) * (jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j)) -
          Real.sin ((m : ℝ) * θ₀) * (jacksonWeight d j * Real.sin ((m : ℝ) * jacksonAngle d j)) :=
      fun j => by
        rw [mul_add, Real.cos_add]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsin0 := sum_jacksonWeight_sin_eq_zero (d := d) (by omega) (m : ℤ)
    simp only [Int.cast_natCast] at hsin0
    rw [hsin0, mul_zero, sub_zero]
  have hlow_vanish :
      ∑ j : Fin (6 * d), jacksonWeight d j *
        (c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
          cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re = 0 := by
    have hC :
        ∑ j : Fin (6 * d), (jacksonWeight d j : ℂ) *
          (c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
            cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))) = 0 := by
      have hpt : ∀ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) *
            (c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
              cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))) =
            c0 * ((jacksonWeight d j : ℂ) *
                Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (jacksonAngle d j : ℂ))) +
            (c1 * Complex.exp (Complex.I * (θ₀ : ℂ))) * ((jacksonWeight d j : ℂ) *
                Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (jacksonAngle d j : ℂ))) +
            (cm1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))) * ((jacksonWeight d j : ℂ) *
                Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (jacksonAngle d j : ℂ))) := fun j => by
        have he0 : Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) = 1 := by simp
        have he1 : Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ₀ : ℂ)) *
              Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hem1 : Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ))) =
            Complex.exp (-(Complex.I * (θ₀ : ℂ))) *
              Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he0, he1, hem1]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_jacksonWeight_exp_eq_zero (d := d) (by omega) (m := 0) (by omega),
        sum_jacksonWeight_exp_eq_zero (d := d) (by omega) (m := 1) (by omega),
        sum_jacksonWeight_exp_eq_zero (d := d) (by omega) (m := -1) (by omega)]
      ring
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum, Complex.zero_re] at hre
    simpa [Complex.mul_re] using hre
  -- Evaluate the finite cosine sum against `-jacksonWeight d`.
  have hfin_series :
      ∑ j : Fin (6 * d), (-jacksonWeight d j) *
          ((c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
            cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re +
          ∑ m ∈ Finset.Icc 2 L,
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
              Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) =
        (∑ m ∈ Finset.Icc (d + 2) L,
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m) -
        (∑ m ∈ Finset.Icc (d + 2) L,
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ)) * W m)
                := by
    have hlow_neg : ∑ j : Fin (6 * d), (-jacksonWeight d j) *
        (c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
          cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re = 0 := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, hlow_vanish, neg_zero]
    have hsplit_sum :
        ∑ j : Fin (6 * d), (-jacksonWeight d j) *
            ((c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
              cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re +
            ∑ m ∈ Finset.Icc 2 L,
              (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
                (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                  Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
                Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) =
          ∑ m ∈ Finset.Icc 2 L, ∑ j : Fin (6 * d), (-jacksonWeight d j) *
              ((4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
                (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                  Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
                Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) := by
      have hpt_add : ∀ j : Fin (6 * d),
          (-jacksonWeight d j) *
              ((c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
                cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re +
              ∑ m ∈ Finset.Icc 2 L,
                (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
                  (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                    Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
                  Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) =
            (-jacksonWeight d j) *
              (c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
                cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re +
            (-jacksonWeight d j) *
              ∑ m ∈ Finset.Icc 2 L,
                (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
                  (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                    Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
                  Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j)) := fun j => mul_add _ _ _
      simp_rw [hpt_add, Finset.sum_add_distrib, hlow_neg, zero_add, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsplit_sum]
    have hterm : ∀ m ∈ Finset.Icc 2 L,
        ∑ j : Fin (6 * d), (-jacksonWeight d j) *
            ((4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
              Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) =
          (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m -
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ)) *
              W m := fun m _ => by
      have hfactor : ∑ j : Fin (6 * d), (-jacksonWeight d j) *
            ((4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
              Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))) =
          (-(4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
              Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀)) *
            ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * (θ₀ +
              jacksonAngle d j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, hW_cos_shift m]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hcut : ∀ (f : ℕ → ℝ),
        ∑ m ∈ Finset.Icc 2 L, f m * W m = ∑ m ∈ Finset.Icc (d + 2) L, f m * W m := fun f => by
      symm
      refine Finset.sum_subset (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; omega) ?_
      intro m hm hnot
      rw [Finset.mem_Icc] at hm hnot
      have hW0 : W m = 0 := by
        simpa [W] using sum_jacksonWeight_cos_eq_zero (d := d) (by omega) (m := (m : ℤ)) (by omega)
      rw [hW0, mul_zero]
    rw [hcut, hcut]
  -- Lower bound Main sum ≥ `sin θ₀ / (512 * d)` and upper bound Cross sum ≤ `2 / d²`.
  have hMain_lb : Real.sin θ₀ / (512 * (d : ℝ)) ≤
      ∑ m ∈ Finset.Icc (d + 2) L,
        (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
          ((Real.cos ((m : ℝ) * θ₀)) ^ 2 * Real.sin θ₀) * W m :=
    regime2_main_lb hd (by dsimp only [L]; nlinarith) hsin_pos hsin_ge_d
  have hCross_le :
      |∑ m ∈ Finset.Icc (d + 2) L,
          (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
            (Real.sin ((m : ℝ) * θ₀) * Real.cos ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ)) * W m| ≤
        2 / (d : ℝ) ^ 2 :=
    regime2_cross_le hd (by dsimp only [L]; nlinarith) θ₀
  -- Combine approximation error `≤ 32 / (π * L) ≤ 1 / d²` + Cross `≤ 2 / d²` + shift `≤ 3 / d²`.
  have happrox_sum :
      |(∑ j : Fin (6 * d), (-jacksonWeight d j) * |Real.cos (θ₀ +
        jacksonAngle d j) - Real.cos θ₀|) -
        (∑ j : Fin (6 * d), (-jacksonWeight d j) *
          ((c0 + c1 * Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
            cm1 * Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))).re +
          ∑ m ∈ Finset.Icc 2 L,
            (4 / (Real.pi * ((m : ℝ) ^ 2 - 1))) *
              (Real.sin ((m : ℝ) * θ₀) * Real.cos θ₀ / (m : ℝ) -
                Real.cos ((m : ℝ) * θ₀) * Real.sin θ₀) *
              Real.cos ((m : ℝ) * (θ₀ + jacksonAngle d j))))| ≤
        1 / (d : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin (6 * d), _|
        ≤ ∑ j : Fin (6 * d), |jacksonWeight d j| * (16 / (Real.pi * (L : ℝ))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← mul_sub, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (happrox (θ₀ + jacksonAngle d j)) (abs_nonneg _)
      _ = 32 / (Real.pi * (L : ℝ)) := by rw [← Finset.sum_mul, habs_w]; ring
      _ ≤ 1 / (d : ℝ) ^ 2 := by
          have hL_real : (L : ℝ) = 10000 * (d : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
          rw [hL_real, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          nlinarith only [hpi3, sq_pos_of_pos hd_pos]
  have hnum_lb : Real.sin θ₀ / (1024 * (d : ℝ)) ≤
      ∑ j : Fin (6 * d), (-jacksonWeight d j) * |Real.cos (θ₀ + jacksonAngle d j) - Real.cos θ₀| -
        3 / (d : ℝ) ^ 2 := by
    have h1 := (abs_le.mp happrox_sum).1
    have h2 := (abs_le.mp hCross_le).2
    have hsin_dom : 6 / (d : ℝ) ^ 2 ≤ Real.sin θ₀ / (1024 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
      have h8192 : (8192 : ℝ) ≤ Real.sin θ₀ * (d : ℝ) := (div_le_iff₀ hd_pos).mp hsin_ge_d
      nlinarith only [hd_pos, h8192]
    have hhalf : Real.sin θ₀ / (512 * (d : ℝ)) - Real.sin θ₀ / (1024 * (d : ℝ)) =
        Real.sin θ₀ / (1024 * (d : ℝ)) := by ring
    have h6 : 1 / (d : ℝ) ^ 2 + 2 / (d : ℝ) ^ 2 + 3 / (d : ℝ) ^ 2 = 6 / (d : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hfin_series, hMain_lb, hsin_dom, hhalf, h6]
  have hfinal_lb : Real.sin θ₀ / (1024 * (d : ℝ) * denom) ≤
      (∑ j : Fin (6 * d), jacksonMuM d j * |v j - 1|) -
        (∑ j : Fin (6 * d), jacksonMuP d j * |v j - 1|) := by
    have h1 := (abs_le.mp hshift_diff).1
    have hdiv := div_le_div_of_nonneg_right hnum_lb hdenom_pos.le
    rw [sub_div, div_div, div_div] at hdiv
    linarith only [h1, hdiv]
  calc 4 * ε
      ≤ 1 / (2048 * (d : ℝ) * θ₀) := by
        dsimp only [θ₀]
        have hne : 16384 * ε * (d : ℝ) ≠ 0 := by positivity
        rw [show 1 / (2048 * (d : ℝ) * (1 / (16384 * ε * (d : ℝ)))) = 8 * ε by
          field_simp [hd_pos.ne', hne]; ring]
        linarith
    _ = (θ₀ / 2) / (1024 * (d : ℝ) * θ₀ ^ 2) := by
        field_simp [hd_pos.ne', hθ₀_pos.ne']; ring
    _ ≤ Real.sin θ₀ / (1024 * (d : ℝ) * θ₀ ^ 2) :=
        div_le_div_of_nonneg_right hsin_ge (by positivity)
    _ ≤ Real.sin θ₀ / (1024 * (d : ℝ) * denom) :=
        div_le_div_of_nonneg_left hsin_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hdenom_le (by positivity))
    _ ≤ _ := hfinal_lb

end

end Papers.arxiv_2403_09033
