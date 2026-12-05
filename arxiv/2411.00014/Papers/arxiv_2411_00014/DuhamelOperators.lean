module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.GeneralizedFELKernels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Duhamel Convolution Operators for Generalized Free Electron Laser Kernels

Analytic properties of Duhamel convolution operators with the power-weighted Prabhakar series
kernels `powCauchyPrabhakar` and `powCauchyPrabhakarSucc` used in Theorems 2.1 and 2.2 of
Dharmendra Kumar Singh, *On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`,
Section 2): continuity on $[0, T]$ (`continuousOn_duhamelPow_Icc`,
`continuousOn_duhamelPowSucc_Icc`), Riemann–Liouville fractional integration
(`riemannLiouvilleIntegral_duhamelPowSucc`), and $C^n((0, T))$ differentiability with
term-by-term iterated derivatives (`hasDerivAt_duhamelPowSucc`,
`contDiffOn_and_iteratedDeriv_duhamelPowSucc`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Power-Law Majorants and Integrability on `(0, T]` -/

lemma exists_norm_powCauchyPrabhakar_le (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc 0 T,
      ‖powCauchyPrabhakar γ σ c «ω» ρ x ζ s‖ ≤ M * s ^ γ.re := by
  let T₀ : ℝ := max 0 T
  let R : ℝ := |ζ| * T₀ ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base : ℝ := max 1 T₀
  have hbase : 1 ≤ base := le_max_left 1 T₀
  have hsum_raw : Summable fun k : ℕ ↦ (‖«ω»‖ * base ^ σ.re * B) ^ k /
      ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ) := by
    have hs := summable_pow_div_floor_factorial (α := (γ + 1).re) hσ
      (‖«ω»‖ * base ^ σ.re * B)
    refine hs.congr fun k ↦ ?_
    rw [abs_of_nonneg (by positivity)]
  let M : ℝ := C₀ * ∑' k : ℕ, (‖«ω»‖ * base ^ σ.re * B) ^ k /
    ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)
  refine ⟨M, mul_nonneg hC₀ (tsum_nonneg fun _ ↦ by positivity), fun s hs ↦ ?_⟩
  have hsT₀ : s ≤ T₀ := hs.2.trans (le_max_right 0 T)
  have hsum_term : Summable fun k : ℕ ↦ (s ^ γ.re * C₀) *
      ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) :=
    hsum_raw.mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ ≤
      (s ^ γ.re * C₀) * ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hs.1]
    have hre_k : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
    have hpow_σ : s ^ (σ.re * (k : ℝ)) ≤ (base ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase)]
      exact Real.rpow_le_rpow hs.1.le (hsT₀.trans (le_max_right 1 T₀)) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hsT₀ hρ.le) (abs_nonneg _)
    rw [hre_k, Real.rpow_add hs.1]
    calc ‖«ω»‖ ^ k * (s ^ γ.re * s ^ (σ.re * (k : ℝ))) *
            ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
              (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖
        ≤ ‖«ω»‖ ^ k * (s ^ γ.re * (base ^ σ.re) ^ k) *
            (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
            (Real.rpow_nonneg hs.1.le _)) (pow_nonneg (norm_nonneg _) _))
            (hbound k _ hz_norm) (norm_nonneg _)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hs.1.le _)
                (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _) _)))
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ :=
    hsum_term.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [powCauchyPrabhakar_def]
  calc ‖∑' k : ℕ, «ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖
      ≤ ∑' k : ℕ, ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (s ^ γ.re * C₀) *
          ((‖«ω»‖ * base ^ σ.re * B) ^ k /
            ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) :=
        Summable.tsum_le_tsum hterm_le hnorm_sum hsum_term
    _ = M * s ^ γ.re := by rw [hsum_raw.tsum_mul_left]; dsimp only [M]; ring

lemma exists_norm_powCauchyPrabhakarSucc_le (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc 0 T,
      ‖powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ s‖ ≤ M * s ^ γ.re := by
  let T₀ : ℝ := max 0 T
  let R : ℝ := |ζ| * T₀ ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1 - σ) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base : ℝ := max 1 T₀
  have hbase : 1 ≤ base := le_max_left 1 T₀
  have hsum_raw : Summable fun k : ℕ ↦ (‖«ω»‖ * base ^ σ.re * B) ^ k /
      ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ) := by
    have hs := summable_pow_div_floor_factorial (α := (γ + 1).re) hσ
      (‖«ω»‖ * base ^ σ.re * B)
    refine hs.congr fun k ↦ ?_
    rw [abs_of_nonneg (by positivity)]
  let M : ℝ := (C₀ * B) * ∑' k : ℕ, (‖«ω»‖ * base ^ σ.re * B) ^ k /
    ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)
  refine ⟨M, mul_nonneg (mul_nonneg hC₀ hB) (tsum_nonneg fun _ ↦ by positivity), fun s hs ↦ ?_⟩
  have hsT₀ : s ≤ T₀ := hs.2.trans (le_max_right 0 T)
  have hsum_term : Summable fun k : ℕ ↦ (s ^ γ.re * (C₀ * B)) *
      ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) :=
    hsum_raw.mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ ≤
      (s ^ γ.re * (C₀ * B)) * ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hs.1]
    have hre_k : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
    have hpow_σ : s ^ (σ.re * (k : ℝ)) ≤ (base ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase)]
      exact Real.rpow_le_rpow hs.1.le (hsT₀.trans (le_max_right 1 T₀)) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hsT₀ hρ.le) (abs_nonneg _)
    have h1 := hbound (k + 1) _ hz_norm
    have hc1 : γ + 1 - σ + σ * ((k + 1 : ℕ) : ℂ) = γ + 1 + σ * (k : ℂ) := by push_cast; ring
    have hr1 : (γ + 1 - σ).re + σ.re * ((k + 1 : ℕ) : ℝ) = (γ + 1).re + σ.re * (k : ℝ) := by
      simp only [Complex.sub_re]; push_cast; ring
    rw [hc1, hr1, pow_succ'] at h1
    rw [hre_k, Real.rpow_add hs.1]
    calc ‖«ω»‖ ^ k * (s ^ γ.re * s ^ (σ.re * (k : ℝ))) *
            ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖
        ≤ ‖«ω»‖ ^ k * (s ^ γ.re * (base ^ σ.re) ^ k) *
            (C₀ * (B * B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
            (Real.rpow_nonneg hs.1.le _)) (pow_nonneg (norm_nonneg _) _))
            h1 (norm_nonneg _)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hs.1.le _)
                (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _) _)))
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ :=
    hsum_term.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [powCauchyPrabhakarSucc_def]
  calc ‖∑' k : ℕ, «ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
            (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖
      ≤ ∑' k : ℕ, ‖«ω» ^ k * (s : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
            (((ζ : ℂ) * Complex.I) * (s : ℂ) ^ (ρ : ℂ))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (s ^ γ.re * (C₀ * B)) *
          ((‖«ω»‖ * base ^ σ.re * B) ^ k /
            ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) :=
        Summable.tsum_le_tsum hterm_le hnorm_sum hsum_term
    _ = M * s ^ γ.re := by rw [hsum_raw.tsum_mul_left]; dsimp only [M]; ring

lemma exists_norm_felKernel_le {b c : ℂ} (hc : 0 < c.re) {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : 0 ≤ x) (ζ T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 T, ‖felKernel b c ρ x ζ t‖ ≤ M * t ^ (b.re - 1) := by
  let T₀ : ℝ := max 0 T
  have hker_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
        (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) (Icc 0 T₀) := by
    have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_upperIncompleteMittagLeffler (by simp [hρ]) b hc hx z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    exact hent.continuous.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal_cpow_const (by simpa using hρ)).continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hker_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, le_max_left 0 T⟩)
  refine ⟨M, hM0, fun t ht ↦ ?_⟩
  rw [felKernel_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  have hreb : (b - 1).re = b.re - 1 := by simp
  rw [hreb]
  calc t ^ (b.re - 1) *
          ‖Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖
      ≤ t ^ (b.re - 1) * M :=
        mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2.trans (le_max_right 0 T)⟩)
          (Real.rpow_nonneg ht.1.le _)
    _ = M * t ^ (b.re - 1) := by ring

lemma integrableOn_rpow_Ioo {α T : ℝ} (hα : -1 < α) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioo 0 T) := by
  have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
    (p := 0) (q := T) (α := α) (β := 0) hα (by norm_num : (-1 : ℝ) < 0)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp (hb.congr fun t ht ↦ ?_)
  rw [uIoc_of_le hT.le] at ht
  rw [sub_zero, abs_of_pos ht.1, Real.rpow_zero, mul_one]

lemma integrableOn_powCauchyPrabhakar_Ioo {γ σ c : ℂ} (hγ : -1 < γ.re)
    (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x)
    (ζ : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioo 0 T) := by
  obtain ⟨M, _, hM⟩ := exists_norm_powCauchyPrabhakar_le γ hσ hc «ω» hρ hx ζ T
  refine ((integrableOn_rpow_Ioo hγ hT).const_mul M).mono'
    (((continuousOn_powCauchyPrabhakar_Ioi γ hσ hc «ω» hρ hx ζ).mono
      Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hM s (Ioo_subset_Ioc_self hs)

lemma continuousOn_powCauchyPrabhakarSucc_Ioi (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) :
    ContinuousOn (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ) (Ioi 0) := by
  by_cases hω : «ω» = 0
  · subst hω
    have heq : EqOn (powCauchyPrabhakarSucc γ σ c 0 ρ x ζ)
        (fun t : ℝ ↦ (t : ℂ) ^ γ *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1) c x 1
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) (Ioi 0) := by
      intro t _
      rw [powCauchyPrabhakarSucc_def, tsum_eq_single 0]
      · simp
      · intro b' hb'; simp [hb']
    have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1) c x 1) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx 1 z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    exact (((contDiffOn_ofReal_cpow_Ioi_local γ).continuousOn).mul
      (hent.continuous.comp_continuousOn (continuousOn_const.mul
        ((contDiffOn_ofReal_cpow_Ioi_local (ρ : ℂ)).continuousOn)))).congr heq
  · have heq : EqOn (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ)
        (fun t : ℝ ↦ «ω»⁻¹ * (powCauchyPrabhakar (γ - σ) σ c «ω» ρ x ζ t -
          (t : ℂ) ^ (γ - σ) / Complex.Gamma (γ - σ + 1))) (Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only
      have hs := summable_powCauchyPrabhakar_term (γ := γ - σ) hσ hc «ω» hρ hx ζ ht
      rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add, powCauchyPrabhakarSucc_def]
      have h0 : «ω» ^ 0 * (t : ℂ) ^ (γ - σ + σ * (0 : ℕ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ - σ + 1 + σ * (0 : ℕ)) c x 0
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) =
          (t : ℂ) ^ (γ - σ) / Complex.Gamma (γ - σ + 1) := by
        simp [Complex.cauchyConvPrabhakar_zero_order, div_eq_mul_inv]
      rw [h0, add_sub_cancel_left]
      have hs1 : Summable fun b : ℕ ↦
          «ω» ^ (b + 1) * (t : ℂ) ^ (γ - σ + σ * ((b + 1 : ℕ) : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (γ - σ + 1 + σ * ((b + 1 : ℕ) : ℂ)) c x (b + 1)
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) :=
        (summable_nat_add_iff 1).mpr hs
      rw [← hs1.tsum_mul_left «ω»⁻¹]
      refine tsum_congr fun k ↦ ?_
      have h1 : γ - σ + σ * ((k + 1 : ℕ) : ℂ) = γ + σ * (k : ℂ) := by push_cast; ring
      have h2 : γ - σ + 1 + σ * ((k + 1 : ℕ) : ℂ) = γ + 1 + σ * (k : ℂ) := by push_cast; ring
      rw [pow_succ', h1, h2]
      field_simp
    exact (continuousOn_const.mul
      ((continuousOn_powCauchyPrabhakar_Ioi (γ - σ) hσ hc «ω» hρ hx ζ).sub
        ((contDiffOn_ofReal_cpow_Ioi_local (γ - σ)).continuousOn.div_const _))).congr heq

lemma integrableOn_powCauchyPrabhakarSucc_Ioo {γ σ c : ℂ} (hγ : -1 < γ.re)
    (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x)
    (ζ : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ) (Ioo 0 T) := by
  obtain ⟨M, _, hM⟩ := exists_norm_powCauchyPrabhakarSucc_le γ hσ hc «ω» hρ hx ζ T
  refine ((integrableOn_rpow_Ioo hγ hT).const_mul M).mono'
    (((continuousOn_powCauchyPrabhakarSucc_Ioi γ hσ hc «ω» hρ hx ζ).mono
      Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hM s (Ioo_subset_Ioc_self hs)

lemma riemannLiouvilleIntegrable_of_continuousOn_Icc {α T : ℝ} {f : ℝ → ℂ}
    (hα : 0 < α) (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 f μ := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hpow : IntegrableOn (fun s : ℝ ↦ (μ - s) ^ (α - 1)) (Ioo 0 μ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := μ) (by linarith)).comp_sub_left μ |>.symm
  refine ((hpow.div_const (Real.Gamma α)).const_mul M).mono' ?_ ?_
  · have hker : ContinuousOn (fun s : ℝ ↦ (μ - s) ^ (α - 1) / Real.Gamma α) (Ioo 0 μ) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 μ) ↦
        Or.inl (sub_pos.mpr hs.2).ne').div_const _
    exact (hker.smul (hf.mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hμ.2⟩)).aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGα.le)]
    calc ((μ - s) ^ (α - 1) / Real.Gamma α) * ‖f s‖
        ≤ ((μ - s) ^ (α - 1) / Real.Gamma α) * M :=
          mul_le_mul_of_nonneg_left (hM s ⟨hs.1.le, hs.2.le.trans hμ.2⟩)
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGα.le)
      _ = M * ((μ - s) ^ (α - 1) / Real.Gamma α) := by ring

/-! ### Duhamel Convolution Operators `duhamelPow` and `duhamelPowSucc` -/

/-- Duhamel convolution $\int_0^\mu \mathrm{powCauchyPrabhakar}(\gamma)(\mu - t)\,g(t)\,dt$. -/
noncomputable def duhamelPow (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) (μ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..μ, powCauchyPrabhakar γ σ c «ω» ρ x ζ (μ - t) * g t

/-- Definitional unfolding of `duhamelPow`. -/
lemma duhamelPow_def (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) (μ : ℝ) :
    duhamelPow γ σ c «ω» ρ x ζ g μ =
      ∫ t in (0 : ℝ)..μ, powCauchyPrabhakar γ σ c «ω» ρ x ζ (μ - t) * g t := rfl

/-- Duhamel convolution $\int_0^\mu \mathrm{powCauchyPrabhakarSucc}(\gamma)(\mu - t)\,g(t)\,dt$. -/
noncomputable def duhamelPowSucc (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) (μ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..μ, powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ (μ - t) * g t

/-- Definitional unfolding of `duhamelPowSucc`. -/
lemma duhamelPowSucc_def (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) (μ : ℝ) :
    duhamelPowSucc γ σ c «ω» ρ x ζ g μ =
      ∫ t in (0 : ℝ)..μ, powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ (μ - t) * g t := rfl

@[simp]
lemma duhamelPow_zero (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) :
    duhamelPow γ σ c «ω» ρ x ζ g 0 = 0 := by
  simp [duhamelPow_def]

@[simp]
lemma duhamelPowSucc_zero (γ σ c «ω» : ℂ) (ρ x ζ : ℝ) (g : ℝ → ℂ) :
    duhamelPowSucc γ σ c «ω» ρ x ζ g 0 = 0 := by
  simp [duhamelPowSucc_def]

lemma continuousOn_duhamel_of_rpow_bound {K g : ℝ → ℂ} {α M_K T : ℝ}
    (hα : -1 < α) (hT : 0 < T) (hM_K0 : 0 ≤ M_K)
    (hK_cont : ContinuousOn K (Ioi 0))
    (hK_le : ∀ s ∈ Ioc 0 T, ‖K s‖ ≤ M_K * s ^ α)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun μ : ℝ ↦ ∫ t in (0 : ℝ)..μ, K (μ - t) * g t) (Icc 0 T) := by
  have hK_int : IntegrableOn K (Ioo 0 T) := by
    refine ((integrableOn_rpow_Ioo hα hT).const_mul M_K).mono'
      ((hK_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hK_le s (Ioo_subset_Ioc_self hs)
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_g0 : 0 ≤ M_g := (norm_nonneg (g 0)).trans (hM_g 0 ⟨le_rfl, hT.le⟩)
  have hα1 : 0 < α + 1 := by linarith
  let I_T : ℝ := M_K * (T ^ (α + 1) / (α + 1))
  have hI_T0 : 0 ≤ I_T := by positivity
  let phiMaj : ℝ → ℝ := fun r ↦ (M_K * M_g) * (r ^ (α + 1) / (α + 1))
  have hφ_cont : ContinuousOn phiMaj (Icc 0 T) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα1.le).div_const _).const_mul _
  have hφ_mono : MonotoneOn phiMaj (Icc 0 T) := fun x hx y hy hxy ↦
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.1 hxy hα1.le) hα1.le)
      (mul_nonneg hM_K0 hM_g0)
  have hstep_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      ‖(∫ t in (0 : ℝ)..b, K (b - t) * g t) - (∫ t in (0 : ℝ)..a, K (a - t) * g t)‖ ≤
        (∫ u in (0 : ℝ)..a, M_K * u ^ α * ‖g (b - u) - g (a - u)‖) + (phiMaj b - phiMaj a) := by
    intro a b ha0 hab hbT
    have hsub_b : ∫ t in (0 : ℝ)..b, K (b - t) * g t = ∫ u in (0 : ℝ)..b, K u * g (b - u) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := b)
        (fun u ↦ K u * g (b - u)) b
      simpa [sub_self, sub_sub_cancel] using h
    have hsub_a : ∫ t in (0 : ℝ)..a, K (a - t) * g t = ∫ u in (0 : ℝ)..a, K u * g (a - u) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := a)
        (fun u ↦ K u * g (a - u)) a
      simpa [sub_self, sub_sub_cancel] using h
    have hint_b1 : IntervalIntegrable (fun u ↦ K u * g (b - u)) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha0]
      refine ((hK_int.mono_set (Ioo_subset_Ioo_right (hab.trans hbT))).norm.const_mul M_g).mono'
        ?_ ?_
      · exact ((hK_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo).mul
          ((hg.comp (continuousOn_const.sub continuousOn_id)
            fun u hu ↦ by
              simp only [Pi.sub_apply, id_eq]
              exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).aestronglyMeasurable
            measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_g (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (norm_nonneg _)
    have hint_b2 : IntervalIntegrable (fun u ↦ K u * g (b - u)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      refine ((hK_int.mono_set (Ioo_subset_Ioo ha0 hbT)).norm.const_mul M_g).mono' ?_ ?_
      · exact ((hK_cont.mono (fun u (hu : u ∈ Ioo a b) ↦
            lt_of_le_of_lt ha0 hu.1)).aestronglyMeasurable measurableSet_Ioo).mul
          ((hg.comp (continuousOn_const.sub continuousOn_id)
            fun u hu ↦ by
              simp only [Pi.sub_apply, id_eq]
              exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).aestronglyMeasurable
            measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_g (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (norm_nonneg _)
    have hint_a : IntervalIntegrable (fun u ↦ K u * g (a - u)) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha0]
      refine ((hK_int.mono_set (Ioo_subset_Ioo_right (hab.trans hbT))).norm.const_mul M_g).mono'
        ?_ ?_
      · exact ((hK_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo).mul
          ((hg.comp (continuousOn_const.sub continuousOn_id)
            fun u hu ↦ by
              simp only [Pi.sub_apply, id_eq]
              exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).aestronglyMeasurable
            measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_g (a - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (norm_nonneg _)
    rw [hsub_b, hsub_a, ← intervalIntegral.integral_add_adjacent_intervals hint_b1 hint_b2,
      add_sub_right_comm, ← intervalIntegral.integral_sub hint_b1 hint_a]
    have hdiff : ∀ u, K u * g (b - u) - K u * g (a - u) = K u * (g (b - u) - g (a - u)) :=
      fun u ↦ by ring
    simp_rw [hdiff]
    have hbound1 : ‖∫ u in (0 : ℝ)..a, K u * (g (b - u) - g (a - u))‖ ≤
        ∫ u in (0 : ℝ)..a, M_K * u ^ α * ‖g (b - u) - g (a - u)‖ := by
      rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le ha0,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_
        measurableSet_Ioo fun u hu ↦ ?_)
      · exact IntegrableOn.congr_fun ((hint_b1.sub hint_a).1.mono_set Ioo_subset_Ioc_self).norm
          (fun u _ ↦ congrArg norm (hdiff u)) measurableSet_Ioo
      · refine (((integrableOn_rpow_Ioo hα hT).mono_set
          (Ioo_subset_Ioo_right (hab.trans hbT))).const_mul (M_K * (2 * M_g))).mono' ?_ ?_
        · exact (((continuousOn_id.rpow_const fun _ (hu : _ ∈ Ioo 0 a) ↦ Or.inl hu.1.ne').const_mul
            M_K).mul ((hg.comp (continuousOn_const.sub continuousOn_id)
              fun u hu ↦ by
                simp only [Pi.sub_apply, id_eq]
                exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).sub
              (hg.comp (continuousOn_const.sub continuousOn_id)
                fun u hu ↦ by
                  simp only [Pi.sub_apply, id_eq]
                  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).norm).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hn1 := hM_g (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have hn2 := hM_g (a - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            (norm_nonneg _))]
          have htri : ‖g (b - u) - g (a - u)‖ ≤ 2 * M_g := by
            calc ‖g (b - u) - g (a - u)‖ ≤ ‖g (b - u)‖ + ‖g (a - u)‖ := norm_sub_le _ _
              _ ≤ M_g + M_g := add_le_add hn1 hn2
              _ = 2 * M_g := by ring
          calc M_K * u ^ α * ‖g (b - u) - g (a - u)‖
              ≤ M_K * u ^ α * (2 * M_g) := mul_le_mul_of_nonneg_left htri
                (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            _ = M_K * (2 * M_g) * u ^ α := by ring
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK_le u ⟨hu.1, hu.2.le.trans (hab.trans hbT)⟩)
          (norm_nonneg _)
    have hbound2 : ‖∫ u in a..b, K u * g (b - u)‖ ≤ phiMaj b - phiMaj a := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      have hdom2 : IntegrableOn (fun u : ℝ ↦ (M_K * M_g) * u ^ α) (Ioo a b) :=
        ((integrableOn_rpow_Ioo hα hT).mono_set (Ioo_subset_Ioo ha0 hbT)).const_mul _
      have hint2_ioo : IntegrableOn (fun u : ℝ ↦ K u * g (b - u)) (Ioo a b) :=
        hint_b2.1.mono_set Ioo_subset_Ioc_self
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint2_ioo.norm hdom2
        measurableSet_Ioo fun u hu ↦ ?_).trans_eq ?_)
      · rw [norm_mul]
        have hu0 : 0 < u := lt_of_le_of_lt ha0 hu.1
        calc ‖K u‖ * ‖g (b - u)‖
            ≤ (M_K * u ^ α) * M_g := mul_le_mul
              (hK_le u ⟨hu0, hu.2.le.trans hbT⟩)
              (hM_g (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
              (norm_nonneg _) (mul_nonneg hM_K0 (Real.rpow_nonneg hu0.le _))
          _ = (M_K * M_g) * u ^ α := by ring
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα)]
        dsimp only [phiMaj]
        ring
    exact (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  obtain ⟨δ₁, hδ₁, huc_g⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * (I_T + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, huc_φ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hdist ↦ ?_⟩
  have hd₁ : dist μ μ₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd₂ : dist μ μ₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases le_total μ₀ μ with hle | hge
  · rw [dist_eq_norm]
    refine (hstep_le hμ₀.1 hle hμ.2).trans_lt ?_
    have h1 : (∫ u in (0 : ℝ)..μ₀, M_K * u ^ α * ‖g (μ - u) - g (μ₀ - u)‖) ≤
        I_T * (ε / (2 * (I_T + 1))) := by
      rw [intervalIntegral.integral_of_le hμ₀.1, integral_Ioc_eq_integral_Ioo]
      have hdom : IntegrableOn (fun u : ℝ ↦ (M_K * (ε / (2 * (I_T + 1)))) * u ^ α) (Ioo 0 μ₀) :=
        ((integrableOn_rpow_Ioo hα hT).mono_set (Ioo_subset_Ioo_right hμ₀.2)).const_mul _
      have hint_l : IntegrableOn (fun u : ℝ ↦ M_K * u ^ α * ‖g (μ - u) - g (μ₀ - u)‖)
          (Ioo 0 μ₀) := by
        refine hdom.mono' ?_ ?_
        · exact (((continuousOn_id.rpow_const fun _ (hu : _ ∈ Ioo 0 μ₀) ↦ Or.inl hu.1.ne').const_mul
            M_K).mul ((hg.comp (continuousOn_const.sub continuousOn_id)
              fun u hu ↦ by
                simp only [Pi.sub_apply, id_eq]
                exact ⟨by linarith [hu.2, hle], by linarith [hu.1, hμ.2]⟩).sub
              (hg.comp (continuousOn_const.sub continuousOn_id)
                fun u hu ↦ by
                  simp only [Pi.sub_apply, id_eq]
                  exact ⟨by linarith [hu.2], by linarith [hu.1, hμ₀.2]⟩)).norm).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            (norm_nonneg _))]
          have hdg : dist (g (μ - u)) (g (μ₀ - u)) < ε / (2 * (I_T + 1)) :=
            huc_g (μ - u) ⟨by linarith [hu.2, hle], by linarith [hu.1, hμ.2]⟩
              (μ₀ - u) ⟨by linarith [hu.2], by linarith [hu.1, hμ₀.2]⟩
              (by simpa [Real.dist_eq] using hd₁)
          rw [dist_eq_norm] at hdg
          calc M_K * u ^ α * ‖g (μ - u) - g (μ₀ - u)‖
              ≤ M_K * u ^ α * (ε / (2 * (I_T + 1))) :=
                mul_le_mul_of_nonneg_left hdg.le (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            _ = M_K * (ε / (2 * (I_T + 1))) * u ^ α := by ring
      refine (setIntegral_mono_on hint_l hdom measurableSet_Ioo fun u hu ↦ ?_).trans ?_
      · have hdg : dist (g (μ - u)) (g (μ₀ - u)) < ε / (2 * (I_T + 1)) :=
          huc_g (μ - u) ⟨by linarith [hu.2, hle], by linarith [hu.1, hμ.2]⟩
            (μ₀ - u) ⟨by linarith [hu.2], by linarith [hu.1, hμ₀.2]⟩
            (by simpa [Real.dist_eq] using hd₁)
        rw [dist_eq_norm] at hdg
        calc M_K * u ^ α * ‖g (μ - u) - g (μ₀ - u)‖
            ≤ M_K * u ^ α * (ε / (2 * (I_T + 1))) :=
              mul_le_mul_of_nonneg_left hdg.le (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
          _ = M_K * (ε / (2 * (I_T + 1))) * u ^ α := by ring
      · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hμ₀.1, integral_rpow (Or.inl hα),
          Real.zero_rpow hα1.ne', sub_zero]
        have hpow_le : μ₀ ^ (α + 1) ≤ T ^ (α + 1) :=
          Real.rpow_le_rpow hμ₀.1 hμ₀.2 hα1.le
        dsimp only [I_T]
        calc M_K * (ε / (2 * (I_T + 1))) * (μ₀ ^ (α + 1) / (α + 1))
            = (M_K * (μ₀ ^ (α + 1) / (α + 1))) * (ε / (2 * (I_T + 1))) := by ring
          _ ≤ (M_K * (T ^ (α + 1) / (α + 1))) * (ε / (2 * (I_T + 1))) := by gcongr
    have h1' : I_T * (ε / (2 * (I_T + 1))) < ε / 2 := by
      have : I_T * ε < ε * (I_T + 1) := by nlinarith
      calc I_T * (ε / (2 * (I_T + 1))) = (I_T * ε) / (2 * (I_T + 1)) := by ring
        _ < (ε * (I_T + 1)) / (2 * (I_T + 1)) := div_lt_div_of_pos_right this (by positivity)
        _ = ε / 2 := by field_simp [show (I_T + 1 : ℝ) ≠ 0 by linarith]
    have h2 : phiMaj μ - phiMaj μ₀ < ε / 2 := by
      have h2' := huc_φ μ hμ μ₀ hμ₀ hd₂
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hφ_mono hμ₀ hμ hle))] at h2'
      exact h2'
    linarith
  · have hd₁' : dist μ₀ μ < δ₁ := by rw [dist_comm]; exact hd₁
    have hd₂' : dist μ₀ μ < δ₂ := by rw [dist_comm]; exact hd₂
    rw [dist_eq_norm, norm_sub_rev]
    refine (hstep_le hμ.1 hge hμ₀.2).trans_lt ?_
    have h1 : (∫ u in (0 : ℝ)..μ, M_K * u ^ α * ‖g (μ₀ - u) - g (μ - u)‖) ≤
        I_T * (ε / (2 * (I_T + 1))) := by
      rw [intervalIntegral.integral_of_le hμ.1, integral_Ioc_eq_integral_Ioo]
      have hdom : IntegrableOn (fun u : ℝ ↦ (M_K * (ε / (2 * (I_T + 1)))) * u ^ α) (Ioo 0 μ) :=
        ((integrableOn_rpow_Ioo hα hT).mono_set (Ioo_subset_Ioo_right hμ.2)).const_mul _
      have hint_l : IntegrableOn (fun u : ℝ ↦ M_K * u ^ α * ‖g (μ₀ - u) - g (μ - u)‖)
          (Ioo 0 μ) := by
        refine hdom.mono' ?_ ?_
        · exact (((continuousOn_id.rpow_const fun _ (hu : _ ∈ Ioo 0 μ) ↦ Or.inl hu.1.ne').const_mul
            M_K).mul ((hg.comp (continuousOn_const.sub continuousOn_id)
              fun u hu ↦ by
                simp only [Pi.sub_apply, id_eq]
                exact ⟨by linarith [hu.2, hge], by linarith [hu.1, hμ₀.2]⟩).sub
              (hg.comp (continuousOn_const.sub continuousOn_id)
                fun u hu ↦ by
                  simp only [Pi.sub_apply, id_eq]
                  exact ⟨by linarith [hu.2], by linarith [hu.1, hμ.2]⟩)).norm).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            (norm_nonneg _))]
          have hdg : dist (g (μ₀ - u)) (g (μ - u)) < ε / (2 * (I_T + 1)) :=
            huc_g (μ₀ - u) ⟨by linarith [hu.2, hge], by linarith [hu.1, hμ₀.2]⟩
              (μ - u) ⟨by linarith [hu.2], by linarith [hu.1, hμ.2]⟩
              (by simpa [Real.dist_eq] using hd₁')
          rw [dist_eq_norm] at hdg
          calc M_K * u ^ α * ‖g (μ₀ - u) - g (μ - u)‖
              ≤ M_K * u ^ α * (ε / (2 * (I_T + 1))) :=
                mul_le_mul_of_nonneg_left hdg.le (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
            _ = M_K * (ε / (2 * (I_T + 1))) * u ^ α := by ring
      refine (setIntegral_mono_on hint_l hdom measurableSet_Ioo fun u hu ↦ ?_).trans ?_
      · have hdg : dist (g (μ₀ - u)) (g (μ - u)) < ε / (2 * (I_T + 1)) :=
          huc_g (μ₀ - u) ⟨by linarith [hu.2, hge], by linarith [hu.1, hμ₀.2]⟩
            (μ - u) ⟨by linarith [hu.2], by linarith [hu.1, hμ.2]⟩
            (by simpa [Real.dist_eq] using hd₁')
        rw [dist_eq_norm] at hdg
        calc M_K * u ^ α * ‖g (μ₀ - u) - g (μ - u)‖
            ≤ M_K * u ^ α * (ε / (2 * (I_T + 1))) :=
              mul_le_mul_of_nonneg_left hdg.le (mul_nonneg hM_K0 (Real.rpow_nonneg hu.1.le _))
          _ = M_K * (ε / (2 * (I_T + 1))) * u ^ α := by ring
      · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hμ.1, integral_rpow (Or.inl hα),
          Real.zero_rpow hα1.ne', sub_zero]
        have hpow_le : μ ^ (α + 1) ≤ T ^ (α + 1) :=
          Real.rpow_le_rpow hμ.1 hμ.2 hα1.le
        dsimp only [I_T]
        calc M_K * (ε / (2 * (I_T + 1))) * (μ ^ (α + 1) / (α + 1))
            = (M_K * (μ ^ (α + 1) / (α + 1))) * (ε / (2 * (I_T + 1))) := by ring
          _ ≤ (M_K * (T ^ (α + 1) / (α + 1))) * (ε / (2 * (I_T + 1))) := by gcongr
    have h1' : I_T * (ε / (2 * (I_T + 1))) < ε / 2 := by
      have : I_T * ε < ε * (I_T + 1) := by nlinarith
      calc I_T * (ε / (2 * (I_T + 1))) = (I_T * ε) / (2 * (I_T + 1)) := by ring
        _ < (ε * (I_T + 1)) / (2 * (I_T + 1)) := div_lt_div_of_pos_right this (by positivity)
        _ = ε / 2 := by field_simp [show (I_T + 1 : ℝ) ≠ 0 by linarith]
    have h2 : phiMaj μ₀ - phiMaj μ < ε / 2 := by
      have h2' := huc_φ μ₀ hμ₀ μ hμ hd₂'
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hφ_mono hμ hμ₀ hge))] at h2'
      exact h2'
    linarith

/-- Continuity of `duhamelPow` on $[0, T]$ when $\mathrm{Re}(\gamma) > -1$ and $g \in C([0, T])$. -/
theorem continuousOn_duhamelPow_Icc {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (duhamelPow γ σ c «ω» ρ x ζ g) (Icc 0 T) := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := exists_norm_powCauchyPrabhakar_le γ hσ hc «ω» hρ hx ζ T
  exact continuousOn_duhamel_of_rpow_bound hγ hT hM_K0
    (continuousOn_powCauchyPrabhakar_Ioi γ hσ hc «ω» hρ hx ζ) hM_K hg

/-- Continuity of `duhamelPowSucc` on $[0, T]$ when $\mathrm{Re}(\gamma) > -1$ and
$g \in C([0, T])$. -/
theorem continuousOn_duhamelPowSucc_Icc {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (duhamelPowSucc γ σ c «ω» ρ x ζ g) (Icc 0 T) := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := exists_norm_powCauchyPrabhakarSucc_le γ hσ hc «ω» hρ hx ζ T
  exact continuousOn_duhamel_of_rpow_bound hγ hT hM_K0
    (continuousOn_powCauchyPrabhakarSucc_Ioi γ hσ hc «ω» hρ hx ζ) hM_K hg

/-! ### Fubini Fractional Integration and Differentiation of `duhamelPowSucc` -/

lemma fubini_rpow_duhamel {K g : ℝ → ℂ} {α γ M_K T μ : ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (hM_K0 : 0 ≤ M_K) (hμ : μ ∈ Ioc 0 T)
    (hK_cont : ContinuousOn K (Ioi 0))
    (hK_le : ∀ s ∈ Ioc 0 T, ‖K s‖ ≤ M_K * s ^ γ)
    (hg : ContinuousOn g (Icc 0 T)) :
    ∫ τ in Ioo 0 μ, ((μ - τ) ^ (α - 1) / Real.Gamma α) •
        (∫ t in (0 : ℝ)..τ, K (τ - t) * g t) =
      ∫ t in Ioo 0 μ, (MeasureTheory.riemannLiouvilleIntegral α 0 K (μ - t)) * g t := by
  have hμ0 : 0 < μ := hμ.1
  let m : Measure ℝ := volume.restrict (Ioo 0 μ)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_g0 : 0 ≤ M_g := (norm_nonneg (g 0)).trans (hM_g 0 ⟨le_rfl, hμ.1.le.trans hμ.2⟩)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let F : ℝ × ℝ → ℂ := S.indicator fun p ↦
    (((μ - p.1) ^ (α - 1) / Real.Gamma α) • K (p.1 - p.2)) * g p.2
  have hF_meas : AEStronglyMeasurable F (m.prod m) := by
    have hK_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (((μ - p.1) ^ (α - 1) / Real.Gamma α) • K (p.1 - p.2)) * g p.2)
        ((m.prod m).restrict S) := by
      have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ (((μ - p.1) ^ (α - 1) / Real.Gamma α) • K (p.1 - p.2)) * g p.2)
          ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) := by
        refine (((((continuousOn_const.sub continuous_fst.continuousOn).rpow_const
            fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦
              Or.inl (sub_pos.mpr hp.1.1.2).ne').div_const _).smul
          (hK_cont.comp (continuous_fst.continuousOn.sub continuous_snd.continuousOn)
            fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦ sub_pos.mpr hp.2)).mul
          (hg.comp continuous_snd.continuousOn
            fun p (hp : p ∈ (Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) ↦
              ⟨hp.1.2.1.le, hp.1.2.2.le.trans hμ.2⟩))
      have hres : ((m.prod m).restrict S) = volume.restrict ((Ioo 0 μ ×ˢ Ioo 0 μ) ∩ S) := by
        dsimp only [m]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict hS,
          inter_comm]
      rw [hres]
      exact hcont.aestronglyMeasurable ((measurableSet_Ioo.prod measurableSet_Ioo).inter hS)
    exact (aestronglyMeasurable_indicator_iff hS).mpr hK_prod
  let C_maj : ℝ := (M_K * M_g) / Real.Gamma α
  have hC_maj : 0 ≤ C_maj := by positivity
  have hF_int : Integrable F (m.prod m) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτT : τ ≤ T := hτ.2.le.trans hμ.2
      have hdom : IntegrableOn (fun t : ℝ ↦
          (((μ - τ) ^ (α - 1) / Real.Gamma α) * (M_K * M_g)) * (τ - t) ^ γ) (Ioo 0 τ) := by
        have hp : IntegrableOn (fun t : ℝ ↦ (τ - t) ^ γ) (Ioo 0 τ) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le]
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := τ) hγ).comp_sub_left τ |>.symm
        exact hp.const_mul _
      have hint_ioo : Integrable ((Ioo 0 τ).indicator fun t : ℝ ↦
          (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - t)) * g t) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
        dsimp only [m]
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
        refine hdom.mono' ?_ ?_
        · exact (((continuousOn_const (c := ((μ - τ) ^ (α - 1) / Real.Gamma α))).smul
            (hK_cont.comp (continuousOn_const.sub continuousOn_id)
              fun t (ht : t ∈ Ioo 0 τ) ↦ sub_pos.mpr ht.2)).aestronglyMeasurable
            measurableSet_Ioo).mul
            ((hg.mono fun t (ht : t ∈ Ioo 0 τ) ↦
              ⟨ht.1.le, ht.2.le.trans hτT⟩).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, norm_smul, Real.norm_of_nonneg
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hGα.le)]
          have h1 := hK_le (τ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hτ.2, hμ.2]⟩
          have h2 := hM_g t ⟨ht.1.le, ht.2.le.trans hτT⟩
          have hpos_r1 : 0 ≤ (μ - τ) ^ (α - 1) / Real.Gamma α :=
            div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hGα.le
          have hpos_r2 : 0 ≤ M_K * (τ - t) ^ γ :=
            mul_nonneg hM_K0 (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
          calc ((μ - τ) ^ (α - 1) / Real.Gamma α) * ‖K (τ - t)‖ * ‖g t‖
              ≤ ((μ - τ) ^ (α - 1) / Real.Gamma α) * (M_K * (τ - t) ^ γ) * M_g :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hpos_r1) h2 (norm_nonneg _)
                  (mul_nonneg hpos_r1 hpos_r2)
            _ = (((μ - τ) ^ (α - 1) / Real.Gamma α) * (M_K * M_g)) * (τ - t) ^ γ := by ring
      refine hint_ioo.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases htτ : t < τ
      · dsimp only [F]
        rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
          indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
      · dsimp only [F]
        rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
          indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
    · have hγ1 : 0 < γ + 1 := by linarith
      have hdom_τ : IntegrableOn (fun τ : ℝ ↦
          (C_maj / (γ + 1)) * ((μ - τ) ^ (α - 1) * τ ^ (γ + 1))) (Ioo 0 μ) := by
        have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := 0) (q := μ) (α := γ + 1) (β := α - 1) (by linarith) (by linarith)
        have hbi : IntegrableOn (fun τ : ℝ ↦ (μ - τ) ^ (α - 1) * τ ^ (γ + 1)) (Ioo 0 μ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ0.le).mp (hb0.congr fun τ hτ ↦ ?_)
        · exact hbi.const_mul (C_maj / (γ + 1))
        · rw [uIoc_of_le hμ0.le] at hτ
          rw [sub_zero, abs_of_pos hτ.1, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub, mul_comm]
      have hm_τ : AEStronglyMeasurable (fun τ : ℝ ↦ ∫ t : ℝ, ‖F (τ, t)‖ ∂m) m :=
        hF_meas.norm.integral_prod_right'
      refine hdom_τ.mono' hm_τ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ t : ℝ, ‖F (τ, t)‖ ∂m ≤ ∫ t : ℝ, (Ioo 0 τ).indicator
          (fun t ↦ C_maj * ((μ - τ) ^ (α - 1) * (τ - t) ^ γ)) t ∂m := by
        have hrhs_int : Integrable (fun t : ℝ ↦ (Ioo 0 τ).indicator
            (fun t ↦ C_maj * ((μ - τ) ^ (α - 1) * (τ - t) ^ γ)) t) m := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
          dsimp only [m]
          rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le)]
          have hp : IntegrableOn (fun t : ℝ ↦ (τ - t) ^ γ) (Ioo 0 τ) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le]
            simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
              (a := 0) (b := τ) hγ).comp_sub_left τ |>.symm
          exact IntegrableOn.congr_fun (hp.const_mul (C_maj * (μ - τ) ^ (α - 1)))
            (fun _ _ ↦ by ring) measurableSet_Ioo
        have hpoint : ∀ᵐ t ∂m, ‖F (τ, t)‖ ≤ (Ioo 0 τ).indicator
            (fun t ↦ C_maj * ((μ - τ) ^ (α - 1) * (τ - t) ^ γ)) t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases htτ : t < τ
          · rw [indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
            dsimp only [F]
            rw [indicator_of_mem (show (τ, t) ∈ S from htτ), norm_mul, norm_smul,
              Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hGα.le)]
            have hk := hK_le (τ - t) ⟨sub_pos.mpr htτ, by linarith [ht.1, hτ.2, hμ.2]⟩
            have hg_t := hM_g t ⟨ht.1.le, ht.2.le.trans hμ.2⟩
            dsimp only [C_maj]
            have hpos_r1 : 0 ≤ (μ - τ) ^ (α - 1) / Real.Gamma α :=
              div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hGα.le
            have hpos_r2 : 0 ≤ M_K * (τ - t) ^ γ :=
              mul_nonneg hM_K0 (Real.rpow_nonneg (sub_pos.mpr htτ).le _)
            calc ((μ - τ) ^ (α - 1) / Real.Gamma α) * ‖K (τ - t)‖ * ‖g t‖
                ≤ ((μ - τ) ^ (α - 1) / Real.Gamma α) * (M_K * (τ - t) ^ γ) * M_g :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hk hpos_r1) hg_t (norm_nonneg _)
                    (mul_nonneg hpos_r1 hpos_r2)
              _ = (M_K * M_g / Real.Gamma α) * ((μ - τ) ^ (α - 1) * (τ - t) ^ γ) := by ring
          · have hnotS : (τ, t) ∉ S := fun h ↦ htτ h
            have hnotI : t ∉ Ioo 0 τ := fun h ↦ htτ h.2
            dsimp only [F]
            rw [indicator_of_notMem hnotS, indicator_of_notMem hnotI, norm_zero]
        have hF_aesm : AEStronglyMeasurable (fun t : ℝ ↦ ‖F (τ, t)‖) m := by
          have hind_m : AEStronglyMeasurable (fun t : ℝ ↦
              ‖(Ioo 0 τ).indicator
                (fun s ↦ (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - s)) * g s) t‖) m := by
            have hc : ContinuousOn
                (fun s : ℝ ↦ (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - s)) * g s) (Ioo 0 τ) :=
              ((continuousOn_const (c := ((μ - τ) ^ (α - 1) / Real.Gamma α))).smul
                (hK_cont.comp (continuousOn_const.sub continuousOn_id)
                  fun s (hs : s ∈ Ioo 0 τ) ↦ sub_pos.mpr hs.2)).mul
                (hg.mono fun s (hs : s ∈ Ioo 0 τ) ↦
                  ⟨hs.1.le, hs.2.le.trans (hτ.2.le.trans hμ.2)⟩)
            exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
              (hc.aestronglyMeasurable measurableSet_Ioo)).norm
          refine hind_m.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases htτ : t < τ
          · dsimp only [F]
            rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
              indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
          · dsimp only [F]
            rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
              indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
        refine integral_mono_ae (hrhs_int.mono' hF_aesm ?_) hrhs_int hpoint
        filter_upwards [hpoint] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ht
      refine h1.trans_eq ?_
      rw [integral_indicator measurableSet_Ioo]
      dsimp only [m]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le), integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.1.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ γ) τ, sub_self, sub_zero,
        integral_rpow (Or.inl hγ), Real.zero_rpow hγ1.ne', sub_zero]
      ring
  have hF_int' : Integrable (Function.uncurry fun τ t ↦ F (τ, t)) (m.prod m) := hF_int
  have hswap := integral_integral_swap hF_int'
  have hlhs : ∫ τ, ∫ t, F (τ, t) ∂m ∂m =
      ∫ τ in Ioo 0 μ, ((μ - τ) ^ (α - 1) / Real.Gamma α) •
        (∫ t in (0 : ℝ)..τ, K (τ - t) * g t) := by
    dsimp only [m]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h1 : ∫ t in Ioo 0 μ, F (τ, t) = ∫ t in Ioo 0 μ, (Ioo 0 τ).indicator
        (fun t ↦ (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - t)) * g t) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      by_cases htτ : t < τ
      · dsimp only [F]
        rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
          indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩)]
      · dsimp only [F]
        rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
          indicator_of_notMem (show t ∉ Ioo 0 τ from fun h ↦ htτ h.2)]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le),
      intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_mul_assoc]
  have hrhs : ∫ t, ∫ τ, F (τ, t) ∂m ∂m =
      ∫ t in Ioo 0 μ, (MeasureTheory.riemannLiouvilleIntegral α 0 K (μ - t)) * g t := by
    dsimp only [m]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1 : ∫ τ in Ioo 0 μ, F (τ, t) = ∫ τ in Ioo 0 μ, (Ioo t μ).indicator
        (fun τ ↦ (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - t)) * g t) τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      by_cases htτ : t < τ
      · dsimp only [F]
        rw [indicator_of_mem (show (τ, t) ∈ S from htτ),
          indicator_of_mem (show τ ∈ Ioo t μ from ⟨htτ, hτ.2⟩)]
      · dsimp only [F]
        rw [indicator_of_notMem (show (τ, t) ∉ S from fun h ↦ htτ h),
          indicator_of_notMem (show τ ∉ Ioo t μ from fun h ↦ htτ h.1)]
    rw [h1, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
    have hshift : ∫ τ in t..μ, (((μ - τ) ^ (α - 1) / Real.Gamma α) • K (τ - t)) * g t =
        ∫ τ in t..μ, (((μ - t - (τ - t)) ^ (α - 1) / Real.Gamma α) • K (τ - t)) * g t := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      congr 3; ring_nf
    rw [hshift, intervalIntegral.integral_comp_sub_right
        (fun u ↦ (((μ - t - u) ^ (α - 1) / Real.Gamma α) • K u) * g t) t,
      sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le),
      integral_Ioc_eq_integral_Ioo, integral_mul_const, MeasureTheory.riemannLiouvilleIntegral_def]
  rw [← hlhs, ← hrhs, hswap]

/-- Fractional integral identity `I_{0+}^α (duhamelPowSucc γ ... g) = duhamelPowSucc (γ + α) ... g`
on $(0, T]$. -/
theorem riemannLiouvilleIntegral_duhamelPowSucc {α : ℝ} (hα : 0 < α)
    {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (duhamelPowSucc γ σ c «ω» ρ x ζ g) μ =
      duhamelPowSucc (γ + (α : ℂ)) σ c «ω» ρ x ζ g μ := by
  obtain ⟨M_K, hM_K0, hM_K⟩ := exists_norm_powCauchyPrabhakarSucc_le γ hσ hc «ω» hρ hx ζ T
  have hrew : MeasureTheory.riemannLiouvilleIntegral α 0 (duhamelPowSucc γ σ c «ω» ρ x ζ g) μ =
      ∫ τ in Ioo 0 μ, ((μ - τ) ^ (α - 1) / Real.Gamma α) •
        (∫ t in (0 : ℝ)..τ, powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ (τ - t) * g t) := rfl
  rw [hrew,
    fubini_rpow_duhamel hα hγ hM_K0 hμ
      (continuousOn_powCauchyPrabhakarSucc_Ioi γ hσ hc «ω» hρ hx ζ) hM_K hg,
    duhamelPowSucc_def, intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [riemannLiouvilleIntegral_powCauchyPrabhakarSucc hα hγ hσ hc «ω» hρ hx ζ (sub_pos.mpr ht.2)]

lemma hasDerivAt_powCauchyPrabhakarSucc (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ)
      (powCauchyPrabhakarSucc (γ - 1) σ c «ω» ρ x ζ μ) μ := by
  by_cases hω : «ω» = 0
  · subst hω
    have hev : powCauchyPrabhakarSucc γ σ c 0 ρ x ζ =ᶠ[𝓝 μ] fun t : ℝ ↦
        (t : ℂ) ^ γ *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1) c x 1
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hμ] with t _
      rw [powCauchyPrabhakarSucc_def, tsum_eq_single 0]
      · simp
      · intro b' hb'; simp [hb']
    have hval : powCauchyPrabhakarSucc (γ - 1) σ c 0 ρ x ζ μ =
        (μ : ℂ) ^ (γ - 1) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) γ c x 1
            (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
      rw [powCauchyPrabhakarSucc_def, tsum_eq_single 0]
      · simp
      · intro b' hb'; simp [hb']
    rw [hval]
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    let coeff : ℕ → ℂ := fun m ↦
      Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
        ((ζ : ℂ) * Complex.I) ^ m
    let f_m : ℕ → ℝ → ℂ := fun m t ↦
      (coeff m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1))) *
        (t : ℂ) ^ (γ + (ρ : ℂ) * m)
    let g_m : ℕ → ℝ → ℂ := fun m t ↦
      (coeff m / Complex.Gamma ((ρ : ℂ) * m + γ)) *
        (t : ℂ) ^ (γ - 1 + (ρ : ℂ) * m)
    have hsum_f : ∀ t : ℝ, 0 < t →
        (t : ℂ) ^ γ * Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1) c x 1
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) = ∑' m : ℕ, f_m m t := fun t ht ↦ by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hs := (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
        (by simp [hρ]) (γ + 1) hc hx 1 (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))).of_norm
      rw [Complex.cauchyConvPrabhakar_def, ← hs.tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [f_m, coeff]
      have hp1 : ((t : ℂ) ^ (ρ : ℂ)) ^ m = (t : ℂ) ^ ((ρ : ℂ) * m) := by
        rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.exp_nat_mul,
          Complex.cpow_def_of_ne_zero ht_ne]; congr 1; ring
      have hp2 : (t : ℂ) ^ γ * (t : ℂ) ^ ((ρ : ℂ) * m) = (t : ℂ) ^ (γ + (ρ : ℂ) * m) :=
        (Complex.cpow_add _ _ ht_ne).symm
      rw [mul_pow, hp1]
      calc (t : ℂ) ^ γ *
              (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m /
                Complex.Gamma ((ρ : ℂ) * m + (γ + 1)) *
                (((ζ : ℂ) * Complex.I) ^ m * (t : ℂ) ^ ((ρ : ℂ) * m)))
          = (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
              ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1))) *
              ((t : ℂ) ^ γ * (t : ℂ) ^ ((ρ : ℂ) * m)) := by ring
        _ = _ := by rw [hp2]
    have hsum_g :
        (μ : ℂ) ^ (γ - 1) * Complex.cauchyConvPrabhakar (ρ : ℂ) γ c x 1
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) = ∑' m : ℕ, g_m m μ := by
      have hs := (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
        (by simp [hρ]) γ hc hx 1 (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).of_norm
      rw [Complex.cauchyConvPrabhakar_def, ← hs.tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [g_m, coeff]
      have hp1 : ((μ : ℂ) ^ (ρ : ℂ)) ^ m = (μ : ℂ) ^ ((ρ : ℂ) * m) := by
        rw [Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul,
          Complex.cpow_def_of_ne_zero hμ_ne]; congr 1; ring
      have hp2 : (μ : ℂ) ^ (γ - 1) * (μ : ℂ) ^ ((ρ : ℂ) * m) =
          (μ : ℂ) ^ (γ - 1 + (ρ : ℂ) * m) := (Complex.cpow_add _ _ hμ_ne).symm
      rw [mul_pow, hp1]
      calc (μ : ℂ) ^ (γ - 1) *
              (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m /
                Complex.Gamma ((ρ : ℂ) * m + γ) *
                (((ζ : ℂ) * Complex.I) ^ m * (μ : ℂ) ^ ((ρ : ℂ) * m)))
          = (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
              ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + γ)) *
              ((μ : ℂ) ^ (γ - 1) * (μ : ℂ) ^ ((ρ : ℂ) * m)) := by ring
        _ = _ := by rw [hp2]
    let base_w : ℝ := max (μ / 2)⁻¹ (μ + 1)
    have hbase_w : 1 ≤ base_w := by
      rcases le_total 1 (μ + 1) with h1 | h1
      · exact h1.trans (le_max_right _ _)
      · exact (one_le_inv₀ (half_pos hμ)).mpr (by linarith) |>.trans (le_max_left _ _)
    let M_m : ℕ → ℝ := fun m ↦ base_w ^ |(γ - 1).re| *
      ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m /
        Complex.Gamma ((ρ : ℂ) * m + γ) *
        (((ζ : ℂ) * Complex.I) * ((μ + 1 : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖
    have hMm_sum : Summable M_m :=
      (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ)) (by simp [hρ]) γ hc hx 1
        (((ζ : ℂ) * Complex.I) * ((μ + 1 : ℝ) : ℂ) ^ (ρ : ℂ))).mul_left _
    have hd_tsum : HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, f_m m t) (∑' m : ℕ, g_m m μ) μ := by
      refine hasDerivAt_tsum_of_isPreconnected (u := M_m)
        hMm_sum isOpen_Ioo isPreconnected_Ioo (fun m t ht ↦ ?_) (fun m t ht ↦ ?_)
        ⟨half_lt_self hμ, lt_add_one μ⟩ ?_ ⟨half_lt_self hμ, lt_add_one μ⟩
      · have ht_pos : 0 < t := lt_trans (half_pos hμ) ht.1
        have hcp : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (γ + (ρ : ℂ) * m))
            ((γ + (ρ : ℂ) * m) * (t : ℂ) ^ (γ + (ρ : ℂ) * m - 1)) t := by
          simpa only [mul_one] using
            ((hasDerivAt_id' (t : ℂ)).cpow_const
              (Complex.ofReal_mem_slitPlane.mpr ht_pos)).comp_ofReal
        refine (hcp.const_mul _).congr_deriv ?_
        dsimp only [f_m, g_m]
        have hG_rel : (ρ : ℂ) * m + (γ + 1) = (γ + (ρ : ℂ) * m) + 1 := by ring
        have hG_rel2 : (ρ : ℂ) * m + γ = γ + (ρ : ℂ) * m := by ring
        have hexp_rel : γ + (ρ : ℂ) * m - 1 = γ - 1 + (ρ : ℂ) * m := by ring
        rw [hG_rel, hG_rel2, hexp_rel, div_eq_mul_inv, div_eq_mul_inv,
          Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (γ + (ρ : ℂ) * m)]
        ring
      · have ht_pos : 0 < t := lt_trans (half_pos hμ) ht.1
        dsimp only [g_m, M_m, coeff]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre_m : (γ - 1 + (ρ : ℂ) * m).re = (γ - 1).re + ρ * (m : ℝ) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        have hw_le : t ^ (γ - 1).re ≤ base_w ^ |(γ - 1).re| := by
          rcases le_total 0 (γ - 1).re with hw | hw
          · rw [abs_of_nonneg hw]
            exact Real.rpow_le_rpow ht_pos.le (ht.2.le.trans (le_max_right _ _)) hw
          · rw [abs_of_nonpos hw]
            have hinv : t⁻¹ ≤ base_w :=
              (inv_anti₀ (half_pos hμ) ht.1.le).trans (le_max_left _ _)
            calc t ^ (γ - 1).re = (t⁻¹) ^ (-(γ - 1).re) := by
                  rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg]
              _ ≤ base_w ^ (-(γ - 1).re) :=
                  Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) hinv (neg_nonneg.mpr hw)
        have hpow_m : ‖(((ζ : ℂ) * Complex.I) * ((μ + 1 : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖ =
            ‖((ζ : ℂ) * Complex.I) ^ m‖ * (μ + 1) ^ (ρ * (m : ℝ)) := by
          simp only [mul_pow, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < μ + 1),
            Complex.ofReal_re, ← Real.rpow_natCast ((μ + 1) ^ ρ) m,
            ← Real.rpow_mul (by linarith : 0 ≤ μ + 1)]
        rw [hre_m, Real.rpow_add ht_pos, norm_mul, hpow_m]
        have hρm_le : t ^ (ρ * (m : ℝ)) ≤ (μ + 1) ^ (ρ * (m : ℝ)) :=
          Real.rpow_le_rpow ht_pos.le ht.2.le (by positivity)
        have hpos_c : 0 ≤ ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
            ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + γ)‖ := norm_nonneg _
        calc ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
                ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + γ)‖ *
              (t ^ (γ - 1).re * t ^ (ρ * (m : ℝ)))
            ≤ ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
                ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + γ)‖ *
              (base_w ^ |(γ - 1).re| * (μ + 1) ^ (ρ * (m : ℝ))) := by gcongr
          _ = base_w ^ |(γ - 1).re| *
              (‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m /
                Complex.Gamma ((ρ : ℂ) * m + γ)‖ *
                (‖((ζ : ℂ) * Complex.I) ^ m‖ * (μ + 1) ^ (ρ * (m : ℝ)))) := by
              rw [norm_div, norm_div, norm_mul]; ring
      · refine (((Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ)) (by simp [hρ])
          (γ + 1) hc hx 1 (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).of_norm.mul_left
            ((μ : ℂ) ^ γ)).congr fun m ↦ ?_)
        dsimp only [f_m, coeff]
        have hp1 : ((μ : ℂ) ^ (ρ : ℂ)) ^ m = (μ : ℂ) ^ ((ρ : ℂ) * m) := by
          rw [Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul,
            Complex.cpow_def_of_ne_zero hμ_ne]; congr 1; ring
        have hp2 : (μ : ℂ) ^ γ * (μ : ℂ) ^ ((ρ : ℂ) * m) = (μ : ℂ) ^ (γ + (ρ : ℂ) * m) :=
          (Complex.cpow_add _ _ hμ_ne).symm
        rw [mul_pow, hp1]
        calc (μ : ℂ) ^ γ *
                (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m /
                  Complex.Gamma ((ρ : ℂ) * m + (γ + 1)) *
                  (((ζ : ℂ) * Complex.I) ^ m * (μ : ℂ) ^ ((ρ : ℂ) * m)))
            = (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) 1 m *
                ((ζ : ℂ) * Complex.I) ^ m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1))) *
                ((μ : ℂ) ^ γ * (μ : ℂ) ^ ((ρ : ℂ) * m)) := by ring
          _ = _ := by rw [hp2]
    have hev_f : powCauchyPrabhakarSucc γ σ c 0 ρ x ζ =ᶠ[𝓝 μ]
        fun t : ℝ ↦ ∑' m : ℕ, f_m m t :=
      hev.trans (by filter_upwards [Ioi_mem_nhds hμ] with t ht using hsum_f t ht)
    rw [hsum_g]
    exact hd_tsum.congr_of_eventuallyEq hev_f
  · have hsplit : ∀ (δ : ℂ) {t : ℝ}, 0 < t →
        powCauchyPrabhakarSucc δ σ c «ω» ρ x ζ t =
          «ω»⁻¹ * (powCauchyPrabhakar (δ - σ) σ c «ω» ρ x ζ t -
            (t : ℂ) ^ (δ - σ) / Complex.Gamma (δ - σ + 1)) := fun δ t ht ↦ by
      have hs := summable_powCauchyPrabhakar_term (γ := δ - σ) hσ hc «ω» hρ hx ζ ht
      rw [powCauchyPrabhakar_def, hs.tsum_eq_zero_add, powCauchyPrabhakarSucc_def]
      have h0 : «ω» ^ 0 * (t : ℂ) ^ (δ - σ + σ * (0 : ℕ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (δ - σ + 1 + σ * (0 : ℕ)) c x 0
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) =
          (t : ℂ) ^ (δ - σ) / Complex.Gamma (δ - σ + 1) := by
        simp [Complex.cauchyConvPrabhakar_zero_order, div_eq_mul_inv]
      rw [h0, add_sub_cancel_left]
      have hshift :
          (∑' b : ℕ, «ω» ^ (b + 1) * (t : ℂ) ^ (δ - σ + σ * ((b + 1 : ℕ) : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (δ - σ + 1 + σ * ((b + 1 : ℕ) : ℂ)) c x (b + 1)
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) =
          «ω» * ∑' k : ℕ, «ω» ^ k * (t : ℂ) ^ (δ + σ * (k : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (δ + 1 + σ * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) := by
        rw [← (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ ht).tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have h1 : δ - σ + σ * ((k + 1 : ℕ) : ℂ) = δ + σ * (k : ℂ) := by push_cast; ring
        have h2 : δ - σ + 1 + σ * ((k + 1 : ℕ) : ℂ) = δ + 1 + σ * (k : ℂ) := by push_cast; ring
        rw [pow_succ', h1, h2]
        ring
      rw [hshift, inv_mul_cancel_left₀ hω]
    have hev : powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ =ᶠ[𝓝 μ] fun t : ℝ ↦
        «ω»⁻¹ * (powCauchyPrabhakar (γ - σ) σ c «ω» ρ x ζ t -
          (t : ℂ) ^ (γ - σ) / Complex.Gamma (γ - σ + 1)) := by
      filter_upwards [Ioi_mem_nhds hμ] with t ht using hsplit γ ht
    have hcp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (γ - σ) / Complex.Gamma (γ - σ + 1))
        ((μ : ℂ) ^ (γ - σ - 1) / Complex.Gamma (γ - σ - 1 + 1)) μ := by
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (γ - σ))
          ((γ - σ) * (μ : ℂ) ^ (γ - σ - 1)) μ := by
        simpa only [mul_one] using
          ((hasDerivAt_id' (μ : ℂ)).cpow_const
            (Complex.ofReal_mem_slitPlane.mpr hμ)).comp_ofReal
      refine (hd.div_const _).congr_deriv ?_
      rw [sub_add_cancel, div_eq_mul_inv, div_eq_mul_inv,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (γ - σ)]
      ring
    have hd :=
      ((hasDerivAt_powCauchyPrabhakar (γ - σ) hσ hc «ω» hρ hx ζ hμ).sub hcp).const_mul «ω»⁻¹
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hsplit (γ - 1) hμ]
    have h1 : γ - σ - 1 = γ - 1 - σ := by ring
    rw [h1]

/-- Derivative of `duhamelPowSucc` on $(0, T)$ when $\mathrm{Re}(\gamma) > 0$ and
$g \in C([0, T])$. -/
theorem hasDerivAt_duhamelPowSucc {γ σ c : ℂ} (hγ : 0 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T))
    {μ : ℝ} (hμ : μ ∈ Ioo 0 T) :
    HasDerivAt (duhamelPowSucc γ σ c «ω» ρ x ζ g)
      (duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g μ) μ := by
  let K : ℝ → ℂ := powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ
  let K' : ℝ → ℂ := powCauchyPrabhakarSucc (γ - 1) σ c «ω» ρ x ζ
  have hγ' : -1 < (γ - 1).re := by simp; linarith
  have hK_cont : ContinuousOn K (Icc 0 T) :=
    continuousOn_powCauchyPrabhakarSucc_Icc hγ hσ hc «ω» hρ hx ζ hT.le
  have hK_zero : K 0 = 0 := powCauchyPrabhakarSucc_zero_of_re_pos hγ hσ «ω» ρ x ζ
  have hK'_int : IntegrableOn K' (Ioo 0 T) :=
    integrableOn_powCauchyPrabhakarSucc_Ioo hγ' hσ hc «ω» hρ hx ζ hT
  have hK_ftc : ∀ s ∈ Ioc 0 T, K s = ∫ u in (0 : ℝ)..s, K' u := by
    intro s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := K) (f' := K') (a := 0) (b := s) (fa := 0) (fb := K s) hs.1
      (fun u hu ↦ hasDerivAt_powCauchyPrabhakarSucc γ hσ hc «ω» hρ hx ζ hu.1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr
        (hK'_int.mono_set (Ioo_subset_Ioo_right hs.2)))
      (by
        rw [← hK_zero]
        exact (hK_cont 0 ⟨le_rfl, hT.le⟩).mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
            ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩)))
      ((hK_cont s ⟨hs.1.le, hs.2⟩).mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
          ⟨Ioi 0, isOpen_Ioi, hs.1, fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hs.2⟩⟩)))
    rw [sub_zero] at hftc
    exact hftc.symm
  obtain ⟨M_K', hM_K'0, hM_K'⟩ := exists_norm_powCauchyPrabhakarSucc_le (γ - 1) hσ hc «ω» hρ hx ζ T
  have heq_int : ∀ y ∈ Ioo 0 T,
      duhamelPowSucc γ σ c «ω» ρ x ζ g y =
        ∫ τ in (0 : ℝ)..y, duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g τ := by
    intro y hy
    have h1 := fubini_rpow_duhamel (K := K') (g := g) (α := 1) (γ := (γ - 1).re)
      zero_lt_one hγ' hM_K'0 (Ioo_subset_Ioc_self hy)
      (continuousOn_powCauchyPrabhakarSucc_Ioi (γ - 1) hσ hc «ω» hρ hx ζ) hM_K' hg
    have hlhs : ∫ τ in Ioo 0 y, ((y - τ) ^ ((1 : ℝ) - 1) / Real.Gamma 1) •
          (∫ t in (0 : ℝ)..τ, K' (τ - t) * g t) =
        ∫ τ in (0 : ℝ)..y, duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g τ := by
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      simp [duhamelPowSucc_def, K']
    have hrhs : ∫ t in Ioo 0 y, (MeasureTheory.riemannLiouvilleIntegral 1 0 K' (y - t)) * g t =
        duhamelPowSucc γ σ c «ω» ρ x ζ g y := by
      rw [duhamelPowSucc_def, intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      congr 1
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      have hsimp : ∫ u in Ioo 0 (y - t), ((y - t - u) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • K' u =
          ∫ u in Ioo 0 (y - t), K' u :=
        setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp
      rw [hsimp, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le),
        ← hK_ftc (y - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hy.2]⟩]
    rw [← hlhs, ← hrhs, h1]
  have hcont_sub : ContinuousOn (duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g) (Icc 0 T) :=
    continuousOn_duhamelPowSucc_Icc hγ' hσ hc «ω» hρ hx ζ hT hg
  have hd_int := intervalIntegral.integral_hasDerivAt_right (b := μ)
    ((hcont_sub.mono (Icc_subset_Icc_right hμ.2.le)).intervalIntegrable_of_Icc hμ.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont_sub.mono Ioo_subset_Icc_self) μ hμ)
    (hcont_sub.continuousAt (Icc_mem_nhds hμ.1 hμ.2))
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using heq_int y hy

lemma contDiffOn_and_iteratedDeriv_duhamelPowSucc {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {g : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ∀ (m : ℕ) (γ : ℂ), (m : ℝ) - 1 < γ.re →
      ContDiffOn ℝ m (duhamelPowSucc γ σ c «ω» ρ x ζ g) (Ioo 0 T) ∧
        ∀ μ ∈ Ioo 0 T,
          iteratedDeriv m (duhamelPowSucc γ σ c «ω» ρ x ζ g) μ =
            duhamelPowSucc (γ - (m : ℂ)) σ c «ω» ρ x ζ g μ
  | 0, γ, hγ => by
    refine ⟨?_, fun μ _ ↦ by simp⟩
    exact contDiffOn_zero.mpr
      ((continuousOn_duhamelPowSucc_Icc (by simpa using hγ) hσ hc «ω» hρ hx ζ hT hg).mono
        Ioo_subset_Icc_self)
  | m + 1, γ, hγ => by
    have hm1 : (m : ℝ) - 1 < (γ - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]; push_cast at hγ; linarith
    have hγ0 : 0 < γ.re := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast at hγ; linarith
    obtain ⟨hcd_m, hid_m⟩ :=
      contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg m (γ - 1) hm1
    have hd_all : ∀ μ ∈ Ioo 0 T,
        HasDerivAt (duhamelPowSucc γ σ c «ω» ρ x ζ g)
          (duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g μ) μ :=
      fun μ hμ ↦ hasDerivAt_duhamelPowSucc hγ0 hσ hc «ω» hρ hx ζ hT hg hμ
    have hcd_succ : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (duhamelPowSucc γ σ c «ω» ρ x ζ g) (Ioo 0 T) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun μ hμ ↦ (hd_all μ hμ).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact hcd_m.congr fun μ hμ ↦ (hd_all μ hμ).deriv
    refine ⟨hcd_succ, fun μ hμ ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hev : deriv (duhamelPowSucc γ σ c «ω» ρ x ζ g) =ᶠ[𝓝 μ]
        duhamelPowSucc (γ - 1) σ c «ω» ρ x ζ g := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using (hd_all y hy).deriv
    rw [hev.iteratedDeriv_eq m, hid_m μ hμ]
    congr 1; push_cast; ring


end Papers.arxiv_2411_00014
