module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import PaperLib.Probability.Concentration.NegativeCorrelation
public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import TauCeti.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Mixed Sub-Gaussian / Sub-Exponential Tail Moments and Sparse Mask Intersections

Formalizes `lem:equivalent-condition` (`sections/jl.tex:163-169`, BLM Thm 2.3), explicit `C₀ = 16`
tail-to-moment lemmas (`eq:conditional-moment`), and repaired `lem:bernoulli-complex-moment`
(`sections/jl.tex:144-161`, including the diagonal `i = j` failure and mean shift `s² / m`).
-/

public section

namespace Papers.arxiv_2402_10232

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Nat ProbabilityTheory Finset

/-! ### 1. Tail-moment equivalence (`lem:equivalent-condition`) -/

section TailMomentEquivalence

private lemma rpow_one_div_le_exp_one {p : ℝ} (hp : 1 ≤ p) : p ^ (1 / p) ≤ Real.exp 1 :=
  (Real.rpow_le_rpow (zero_lt_one.trans_le hp).le
    (show p ≤ Real.exp p from by linarith [Real.add_one_le_exp p]) (by positivity)).trans_eq (by
    rw [← Real.exp_mul, mul_one_div_cancel (zero_lt_one.trans_le hp).ne'])

private lemma nat_factorial_le_pow : ∀ m : ℕ, (m ! : ℝ) ≤ (m : ℝ) ^ m
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; push_cast
    exact mul_le_mul_of_nonneg_left ((nat_factorial_le_pow k).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) k)) (by positivity)

private lemma gamma_add_one_le_of_ceil {x b : ℝ} (hx : 0 < x) (hb1 : 1 ≤ b)
    (hceil : (⌈x⌉₊ : ℝ) ≤ b) : Real.Gamma (x + 1) ≤ b ^ (x + 1) := by
  set m : ℕ := ⌈x⌉₊
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have hgam : Real.Gamma (x + 1) ≤ (m ! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    exact ProbabilityTheory.gamma_le_gamma_of_one_le (by linarith) (by linarith [Nat.le_ceil x])
      (by exact_mod_cast (by omega : 2 ≤ m + 1))
  exact hgam.trans ((nat_factorial_le_pow m).trans ((pow_le_pow_left₀ (Nat.cast_nonneg m) hceil
    m).trans ((Real.rpow_natCast b m).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hb1 (Nat.ceil_lt_add_one hx.le).le))))

private lemma lintegral_exp_neg_div_rpow_mul {K r p : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hp : 0 < p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(t / K) ^ r)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (K ^ p * Real.Gamma (p / r + 1)) := by
  set b := (K ^ r)⁻¹; have hb : 0 < b := inv_pos.mpr (Real.rpow_pos_of_pos hK r)
  have hlin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t / K) ^ r)) *
      ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ r)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith)
        hr hb) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.div_rpow (mem_Ioi.mp ht).le hK.le,
        show -(t ^ r / K ^ r) = -b * t ^ r by dsimp [b]; ring, mul_comm]
  rw [hlin, ← ENNReal.ofReal_mul hp.le, integral_rpow_mul_exp_neg_mul_rpow hr (by linarith) hb]
  congr 1; rw [show b ^ (-(p - 1 + 1) / r) = K ^ p by
      rw [Real.inv_rpow (Real.rpow_nonneg hK.le r), ← Real.rpow_neg (Real.rpow_nonneg hK.le r),
        ← Real.rpow_mul hK.le]; congr 1; field_simp; ring,
    show p - 1 + 1 = p by ring, Real.Gamma_add_one (div_pos hp hr).ne']; ring

private lemma lintegral_abs_rpow_le_of_mixed_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {C_b C_b' σ K : ℝ} (hCb : 0 < C_b) (hCb' : 0 < C_b') (hσ : 0 < σ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < |Z ω|} ≤
      C_b * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K)))
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂P ≤
      ENNReal.ofReal (C_b * (σ / Real.sqrt C_b') ^ p * Real.Gamma (p / 2 + 1) +
        C_b * (K / C_b') ^ p * Real.Gamma (p + 1)) := by
  set a : ℝ := σ / Real.sqrt C_b'; set b : ℝ := K / C_b'
  have ha : 0 < a := div_pos hσ (Real.sqrt_pos.mpr hCb'); have hb : 0 < b := div_pos hK hCb'
  have hle_meas : ∀ t ∈ Ioi (0 : ℝ), P {ω | t ≤ |Z ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal C_b * (ENNReal.ofReal (Real.exp (-(t / a) ^ (2 : ℝ))) *
          ENNReal.ofReal (t ^ (p - 1)) +
        ENNReal.ofReal (Real.exp (-(t / b) ^ (1 : ℝ))) * ENNReal.ofReal (t ^ (p - 1))) := by
    intro t ht
    have h1 : -(t / a) ^ (2 : ℝ) = -C_b' * t ^ 2 / σ ^ 2 := by
      dsimp [a]; rw [Real.rpow_two, div_pow, div_pow, Real.sq_sqrt hCb'.le]; field_simp
    have h2 : -(t / b) ^ (1 : ℝ) = -C_b' * t / K := by dsimp [b]; rw [Real.rpow_one]; field_simp
    have hP : P {ω | t ≤ |Z ω|} ≤ ENNReal.ofReal C_b *
        (ENNReal.ofReal (Real.exp (-(t / a) ^ (2 : ℝ))) +
          ENNReal.ofReal (Real.exp (-(t / b) ^ (1 : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCb.le]
      refine ENNReal.ofReal_le_ofReal ((ge_of_tendsto ((by fun_prop : ContinuousAt (fun u : ℝ ↦
          C_b * (Real.exp (-C_b' * u ^ 2 / σ ^ 2) + Real.exp (-C_b' * u / K)))
          t).tendsto.mono_left nhdsWithin_le_nhds) (Filter.eventually_of_mem
          (Ioo_mem_nhdsLT (mem_Ioi.mp ht)) fun u hu ↦ (measureReal_mono (ofPred_subset_ofPred.mpr
            fun _ hω ↦ hu.2.trans_le hω)).trans (htail u hu.1))).trans_eq (by rw [h1, h2]))
    simpa [add_mul, mul_assoc] using mul_le_mul_left hP _
  rw [lintegral_rpow_eq_lintegral_meas_le_mul P (ae_of_all _ fun _ ↦ abs_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hZ.norm) hp]
  refine (mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi
    (ae_of_all _ hle_meas)) _).trans_eq ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
    mul_left_comm (ENNReal.ofReal p), mul_add, lintegral_exp_neg_div_rpow_mul ha zero_lt_two hp,
    lintegral_exp_neg_div_rpow_mul hb zero_lt_one hp, div_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCb.le]
  congr 1; ring

private lemma rpow_prefactor_le_max {C_b p : ℝ} (hCb : 0 < C_b) (hp : 1 ≤ p) :
    C_b ^ (1 / p) ≤ max 1 C_b :=
  ((Real.rpow_le_rpow hCb.le (le_max_right 1 C_b) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C_b)
      (div_le_one_of_le₀ hp (zero_lt_one.trans_le hp).le))).trans_eq (Real.rpow_one _)

private lemma rpow_gaussian_gamma_bound {C_b C_b' σ p : ℝ} (hCb : 0 < C_b) (hCb' : 0 < C_b')
    (hσ : 0 < σ) (hp : 1 ≤ p) :
    (C_b * (σ / Real.sqrt C_b') ^ p * Real.Gamma (p / 2 + 1)) ^ (1 / p) ≤
      max 1 C_b * (Real.exp 1 / Real.sqrt C_b') * (σ * Real.sqrt p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgam : Real.Gamma (p / 2 + 1) ≤ p ^ (p / 2 + 1) := by
    refine gamma_add_one_le_of_ceil (by linarith) hp ?_
    rcases le_or_gt p 2 with hp2 | hp2
    · have h1 : ⌈p / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith))
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne')
      simp [h1, hp]
    · exact ((Nat.ceil_lt_add_one (by linarith : 0 ≤ p / 2)).trans (by linarith)).le
  have hM := rpow_prefactor_le_max hCb hp; have hpe := rpow_one_div_le_exp_one hp
  refine ((Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hgam (by positivity))
    (by positivity)).trans_eq ?_).trans ((by gcongr : C_b ^ (1 / p) * (σ / Real.sqrt C_b') *
      (Real.sqrt p * p ^ (1 / p)) ≤ max 1 C_b * (σ / Real.sqrt C_b') *
      (Real.sqrt p * Real.exp 1)).trans_eq (by ring))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCb.le (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hp0.le, mul_one_div_cancel hp0.ne',
    Real.rpow_one, show (p / 2 + 1) * (1 / p) = 1 / 2 + 1 / p by field_simp, Real.rpow_add hp0,
    Real.sqrt_eq_rpow p]

private lemma moment_le_of_mixed_tail_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {p U₁ U₂ M c₁ c₂ σ K : ℝ} (hp : 1 ≤ p)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hlin : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂P ≤ ENNReal.ofReal (U₁ + U₂))
    (hb₁ : U₁ ^ (1 / p) ≤ M * c₁ * (σ * Real.sqrt p)) (hb₂ : U₂ ^ (1 / p) ≤ M * c₂ * (K * p)) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ M * max c₁ c₂ * (σ * Real.sqrt p + K * p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmeas : AEStronglyMeasurable (fun ω ↦ |Z ω| ^ p) P :=
    ((continuous_abs.measurable.comp_aemeasurable hZ).pow_const p).aestronglyMeasurable
  refine ⟨⟨hmeas, by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg
      (abs_nonneg _) p)] using hlin.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have hint_le : ∫ ω, |Z ω| ^ p ∂P ≤ U₁ + U₂ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hU₁ hU₂) hlin
  have hrpow : (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ U₁ ^ (1 / p) + U₂ ^ (1 / p) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint_le
      (by positivity)).trans (Real.rpow_add_le_add_rpow hU₁ hU₂ (by positivity)
      (div_le_one_of_le₀ hp hp0.le))
  have hc₁ : M * c₁ ≤ M * max c₁ c₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) hM
  have hc₂ : M * c₂ ≤ M * max c₁ c₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) hM
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  exact (hrpow.trans (add_le_add hb₁ hb₂)).trans ((by gcongr : M * c₁ * (σ * Real.sqrt p) +
    M * c₂ * (K * p) ≤ M * max c₁ c₂ * (σ * Real.sqrt p) + M * max c₁ c₂ * (K * p)).trans_eq
    (mul_add _ _ _).symm)

/-- Quantitative `(b) → (a)` implication of `lem:equivalent-condition` (`sections/jl.tex:163-169`,
Boucheron–Lugosi–Massart): mixed sub-Gaussian / sub-exponential tail implies real `L^p` bounds. -/
theorem rpow_moment_le_of_mixed_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {C_b C_b' σ K : ℝ} (hCb : 0 < C_b) (hCb' : 0 < C_b') (hσ : 0 < σ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < |Z ω|} ≤
      C_b * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K)))
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤
        max 1 C_b * max (Real.exp 1 / Real.sqrt C_b') (4 * Real.exp 1 / C_b') *
          (σ * Real.sqrt p + K * p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine moment_le_of_mixed_tail_core hZ hp (by positivity) (by positivity) (by positivity)
    hσ.le hK.le (lintegral_abs_rpow_le_of_mixed_tail hZ hCb hCb' hσ hK htail hp0)
    (rpow_gaussian_gamma_bound hCb hCb' hσ hp) ?_
  have hgam : Real.Gamma (p + 1) ≤ (2 * p) ^ (p + 1) := gamma_add_one_le_of_ceil (by linarith)
    (by linarith) ((Nat.ceil_lt_add_one (by linarith)).trans_le (by linarith)).le
  have h2pe : (2 * p) ^ (1 / p) ≤ 2 * Real.exp 1 := by
    rw [Real.mul_rpow zero_le_two hp0.le]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_one_of_le₀ hp hp0.le)).trans_eq (Real.rpow_one 2))
      (rpow_one_div_le_exp_one hp) (by positivity) zero_le_two
  have hM := rpow_prefactor_le_max hCb hp
  refine ((Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hgam (by positivity))
    (by positivity)).trans_eq ?_).trans ((by gcongr : C_b ^ (1 / p) * (K / C_b') *
      (2 * p * (2 * p) ^ (1 / p)) ≤ max 1 C_b * (K / C_b') * (2 * p * (2 * Real.exp 1))).trans_eq
      (by ring))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCb.le (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * p),
    mul_one_div_cancel hp0.ne', Real.rpow_one, show (p + 1) * (1 / p) = 1 + 1 / p by field_simp,
    Real.rpow_add (by linarith : (0 : ℝ) < 2 * p), Real.rpow_one]

/-- Tighter integer-order `(b) → (a)` implication of `lem:equivalent-condition`. -/
theorem pow_moment_le_of_mixed_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {C_b C_b' σ K : ℝ} (hCb : 0 < C_b) (hCb' : 0 < C_b') (hσ : 0 < σ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < |Z ω|} ≤
      C_b * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K)))
    {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤
        max 1 C_b * max (Real.exp 1 / Real.sqrt C_b') (1 / C_b') *
          (σ * Real.sqrt p + K * p) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hpR
  have hlin_nat : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ (p : ℝ)) ∂P ≤
      ENNReal.ofReal (C_b * (σ / Real.sqrt C_b') ^ p * Real.Gamma ((p : ℝ) / 2 + 1) +
        C_b * (K / C_b') ^ p * (p ! : ℝ)) := by
    simpa only [Real.rpow_natCast, ← Real.Gamma_nat_eq_factorial] using
      lintegral_abs_rpow_le_of_mixed_tail hZ hCb hCb' hσ hK htail hp0
  have hb₂ : (C_b * (K / C_b') ^ p * (p ! : ℝ)) ^ (1 / (p : ℝ)) ≤
      max 1 C_b * (1 / C_b') * (K * p) :=
    ((Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (nat_factorial_le_pow p)
      (by positivity)) (by positivity)).trans_eq (by
      rw [mul_assoc, ← mul_pow, ← Real.rpow_natCast, Real.mul_rpow hCb.le (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one])).trans
      ((mul_le_mul_of_nonneg_right (rpow_prefactor_le_max hCb hpR) (by positivity)).trans_eq
        (by ring))
  simpa only [Real.rpow_natCast] using moment_le_of_mixed_tail_core hZ hpR (by positivity)
    (by positivity) (by positivity) hσ.le hK.le hlin_nat
    (by simpa only [Real.rpow_natCast] using rpow_gaussian_gamma_bound hCb hCb' hσ hpR) hb₂

/-- Explicit-constant `(b) → (a)` moment lemma (`eq:conditional-moment`, `sections/jl.tex:114`)
for `2 * exp (-t² / (2 σ²)) + 2 * exp (-t / (2 K))`, yielding `‖Z‖_p ≤ 16 (σ √p + K p)`. -/
theorem pow_moment_le_of_two_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |Z ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + 2 * Real.exp (-t / (2 * K)))
    {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤ 16 * (σ * Real.sqrt p + K * p) := by
  obtain ⟨hint, hbound⟩ := pow_moment_le_of_mixed_tail hZ two_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hσ hK (fun t ht ↦ (measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
      ((htail t ht.le).trans_eq (by ring_nf))) hp
  refine ⟨hint, hbound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have h1 : Real.exp 1 / Real.sqrt (1 / 2) ≤ 8 := by
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg 2]
  exact (mul_le_mul (by norm_num : max (1 : ℝ) 2 ≤ 2) (max_le h1 (by norm_num))
    (by positivity) zero_le_two).trans_eq (by norm_num)

/-- Explicit-constant `(b) → (a)` moment lemma (`eq:conditional-moment`) for a `min`-exponent tail
`2 * exp (-min (t² / (2 σ²)) (t / (2 K)))`, yielding `‖Z‖_p ≤ 16 (σ √p + K p)`. -/
theorem pow_moment_le_of_min_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |Z ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (2 * σ ^ 2)) (t / (2 * K))))
    {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤ 16 * (σ * Real.sqrt p + K * p) := by
  refine pow_moment_le_of_two_exp_tail hZ hσ hK (fun t ht ↦ (htail t ht).trans ?_) hp
  rcases min_choice (t ^ 2 / (2 * σ ^ 2)) (t / (2 * K)) with hmin | hmin
  · rw [hmin, ← neg_div]; linarith [Real.exp_pos (-t / (2 * K))]
  · rw [hmin, ← neg_div]; linarith [Real.exp_pos (-t ^ 2 / (2 * σ ^ 2))]

/-- Quantitative `(a) → (b)` implication of `lem:equivalent-condition` (`sections/jl.tex:163-169`,
Boucheron–Lugosi–Massart): integer-order `L^p` growth implies mixed sub-Gaussian / sub-exponential
tail decay with `C_b = exp 1`. -/
theorem mixed_tail_of_pow_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    {C_a σ K : ℝ} (hCa : 0 < C_a) (hσ : 0 < σ) (hK : 0 < K)
    (hmom : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤ C_a * (σ * Real.sqrt p + K * p)) :
    ∀ t : ℝ, 0 < t → P.real {ω | t < |Z ω|} ≤
      Real.exp 1 *
        (Real.exp (-(min (1 / (8 * Real.exp 1 ^ 2 * C_a ^ 2))
          (1 / (4 * Real.exp 1 * C_a))) * t ^ 2 / σ ^ 2) +
        Real.exp (-(min (1 / (8 * Real.exp 1 ^ 2 * C_a ^ 2))
          (1 / (4 * Real.exp 1 * C_a))) * t / K)) := by
  intro t ht
  set M : ℝ := 2 * Real.exp 1 * C_a; have hM : 0 < M := by positivity
  set C_b' : ℝ := min (1 / (8 * Real.exp 1 ^ 2 * C_a ^ 2)) (1 / (4 * Real.exp 1 * C_a))
  set A : ℝ := t ^ 2 / (M ^ 2 * σ ^ 2); set B : ℝ := t / (M * K); set q : ℝ := min A B
  have hA : C_b' * t ^ 2 / σ ^ 2 ≤ A / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C_b' ≤ 1 / (2 * M ^ 2) from
      (min_le_left _ _).trans_eq (by dsimp [M]; ring)) (sq_nonneg t)) (by positivity)).trans_eq
      (by dsimp [A]; ring)
  have hB : C_b' * t / K ≤ B / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C_b' ≤ 1 / (2 * M) from
      (min_le_right _ _).trans_eq (by dsimp [M]; ring)) ht.le) (by positivity)).trans_eq
      (by dsimp [B]; ring)
  have h_exp_q : Real.exp (-q / 2) ≤
      Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K) := by
    rcases min_choice A B with hq | hq
    · have := Real.exp_le_exp.mpr (show -q / 2 ≤ -C_b' * t ^ 2 / σ ^ 2 by
        dsimp [q]; rw [hq, neg_mul, neg_div, neg_div]; linarith)
      linarith [Real.exp_pos (-C_b' * t / K)]
    · have := Real.exp_le_exp.mpr (show -q / 2 ≤ -C_b' * t / K by
        dsimp [q]; rw [hq, neg_mul, neg_div, neg_div]; linarith)
      linarith [Real.exp_pos (-C_b' * t ^ 2 / σ ^ 2)]
  rcases lt_or_ge q 1 with hq1 | hq1
  · have := (Real.exp_le_exp.mpr (by linarith : (-1 : ℝ) ≤ -q / 2)).trans h_exp_q
    calc P.real {ω | t < |Z ω|} ≤ 1 := measureReal_le_one
      _ = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp 1 * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K)) := by gcongr
  · set p : ℕ := ⌊q⌋₊; have hp : 1 ≤ p := Nat.le_floor (by exact_mod_cast hq1)
    have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hp_le_q : (p : ℝ) ≤ q := Nat.floor_le (zero_le_one.trans hq1)
    have hq_lt : q < (p : ℝ) + 1 := Nat.lt_floor_add_one q
    have h_markov : P.real {ω | t < |Z ω|} ≤ (∫ ω, |Z ω| ^ p ∂P) / t ^ p :=
      (measureReal_mono fun ω hω ↦ pow_le_pow_left₀ ht.le (Set.mem_ofPred_eq.mp hω).le p).trans
        ((le_div_iff₀' (pow_pos ht p)).mpr (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) p) (hmom p hp).1 (t ^ p)))
    have hsq : Real.sqrt p ≤ t / (M * σ) :=
      (Real.sqrt_le_sqrt (hp_le_q.trans (min_le_left A B))).trans_eq (by
        dsimp [A]; rw [show t ^ 2 / (M ^ 2 * σ ^ 2) = (t / (M * σ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
    have h_rhs_le : C_a * (σ * Real.sqrt p + K * p) ≤ t / Real.exp 1 := by
      have h1 : σ * Real.sqrt p ≤ t / M :=
        (mul_le_mul_of_nonneg_left hsq hσ.le).trans_eq (by field_simp [hσ.ne'])
      have h2 : K * (p : ℝ) ≤ t / M :=
        (mul_le_mul_of_nonneg_left (hp_le_q.trans (min_le_right A B)) hK.le).trans_eq
          (by dsimp [B]; field_simp [hK.ne'])
      exact (by gcongr : C_a * (σ * Real.sqrt p + K * p) ≤ C_a * (t / M + t / M)).trans_eq
        (by dsimp [M]; field_simp; ring)
    have hinn : 0 ≤ ∫ ω, |Z ω| ^ p ∂P := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p
    have h_mom_p : (∫ ω, |Z ω| ^ p ∂P) / t ^ p ≤ Real.exp (-(p : ℝ)) := by
      rw [show ∫ ω, |Z ω| ^ p ∂P = ((∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ))) ^ p by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hinn, one_div_mul_cancel hp_pos.ne',
            Real.rpow_one], ← div_pow]
      calc ((∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) / t) ^ p
          ≤ (C_a * (σ * Real.sqrt p + K * p) / t) ^ p :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hmom p hp).2 ht.le) p
        _ ≤ (Real.exp (-1)) ^ p := pow_le_pow_left₀ (by positivity)
            ((div_le_iff₀ ht).mpr (h_rhs_le.trans_eq (by rw [Real.exp_neg]; ring))) p
        _ = Real.exp (-(p : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc P.real {ω | t < |Z ω|} ≤ Real.exp (-(p : ℝ)) := h_markov.trans h_mom_p
      _ ≤ Real.exp (-q / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp 1 * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K)) :=
        h_exp_q.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))

/-- Equivalence between real-order and integer-order polynomial moment growth in
`lem:equivalent-condition`. -/
theorem moment_growth_rpow_iff_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    (∃ C_a > 0, ∃ σ > 0, ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
      Integrable (fun ω ↦ |Z ω| ^ p) P ∧
        (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ C_a * (σ * Real.sqrt p + K * p)) ↔
      (∃ C_a > 0, ∃ σ > 0, ∃ K > 0, ∀ p : ℕ, 1 ≤ p →
        Integrable (fun ω ↦ |Z ω| ^ p) P ∧
          (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤ C_a * (σ * Real.sqrt p + K * p)) :=
  ⟨fun ⟨C_a, hCa, σ, hσ, K, hK, hmom⟩ ↦ ⟨C_a, hCa, σ, hσ, K, hK, fun p hp ↦ by
      simpa only [Real.rpow_natCast] using hmom (p : ℝ) (by exact_mod_cast hp)⟩,
    fun ⟨C_a, hCa, σ, hσ, K, hK, hmom⟩ ↦ ⟨_, by positivity, σ, hσ, K, hK, fun p hp ↦
      rpow_moment_le_of_mixed_tail hZ (Real.exp_pos 1) (lt_min (by positivity) (by positivity))
        hσ hK (mixed_tail_of_pow_moment hCa hσ hK hmom) hp⟩⟩

/-- **Equivalence of mixed tail and polynomial moment growth** (`lem:equivalent-condition`,
`sections/jl.tex:163-169`, Boucheron–Lugosi–Massart). -/
theorem equivalent_condition_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    (∃ C_a > 0, ∃ σ > 0, ∃ K > 0, ∀ p : ℝ, 1 ≤ p →
      Integrable (fun ω ↦ |Z ω| ^ p) P ∧
        (∫ ω, |Z ω| ^ p ∂P) ^ (1 / p) ≤ C_a * (σ * Real.sqrt p + K * p)) ↔
      (∃ C_b > 0, ∃ C_b' > 0, ∃ σ > 0, ∃ K > 0, ∀ t : ℝ, 0 < t →
        P.real {ω | t < |Z ω|} ≤
          C_b * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K))) :=
  ⟨fun h ↦ let ⟨C_a, hCa, σ, hσ, K, hK, hnat⟩ := (moment_growth_rpow_iff_nat hZ).mp h
      ⟨Real.exp 1, Real.exp_pos 1, _, lt_min (by positivity) (by positivity), σ, hσ, K, hK,
        mixed_tail_of_pow_moment hCa hσ hK hnat⟩,
    fun ⟨C_b, hCb, C_b', hCb', σ, hσ, K, hK, htail⟩ ↦ ⟨_, by positivity, σ, hσ, K, hK,
      fun p hp ↦ rpow_moment_le_of_mixed_tail hZ hCb hCb' hσ hK htail hp⟩⟩

/-- Integer-order variant of `equivalent_condition_iff` (`lem:equivalent-condition`). -/
theorem equivalent_condition_nat_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    (∃ C_a > 0, ∃ σ > 0, ∃ K > 0, ∀ p : ℕ, 1 ≤ p →
      Integrable (fun ω ↦ |Z ω| ^ p) P ∧
        (∫ ω, |Z ω| ^ p ∂P) ^ (1 / (p : ℝ)) ≤ C_a * (σ * Real.sqrt p + K * p)) ↔
      (∃ C_b > 0, ∃ C_b' > 0, ∃ σ > 0, ∃ K > 0, ∀ t : ℝ, 0 < t →
        P.real {ω | t < |Z ω|} ≤
          C_b * (Real.exp (-C_b' * t ^ 2 / σ ^ 2) + Real.exp (-C_b' * t / K))) :=
  (moment_growth_rpow_iff_nat hZ).symm.trans (equivalent_condition_iff hZ)

end TailMomentEquivalence

/-! ### 2. Repaired sparse JL intersection moment bound (`lem:bernoulli-complex-moment`) -/

section SparseIntersectionMoments

private lemma sum_sparseMaskVec_mul_eq_card_inter (m : ℕ) (S S' : Finset (Fin m)) :
    ∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k = (#(S' ∩ S) : ℝ) := by
  have hterm : ∀ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k =
      if k ∈ S' ∩ S then (1 : ℝ) else 0 := fun k ↦ by
    by_cases hk : k ∈ S <;> by_cases hk' : k ∈ S' <;> simp [sparseMaskVec_apply, hk, hk']
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma ae_card_sparseSubsetLaw {m s : ℕ} (hsm : s ≤ m) :
    ∀ᵐ S ∂(sparseSubsetLaw m s), #S = s := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  set U : Set (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard s : Set (Finset (Fin m)))
  have hU1 : sparseSubsetLaw m s U = 1 := sparseSubsetLaw_def m s ▸
    ProbabilityTheory.uniformOn_self (Finset.finite_toSet _)
      (Finset.powersetCard_nonempty.mpr (by simpa using hsm))
  exact (ae_iff.mpr (show sparseSubsetLaw m s Uᶜ = 0 by
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, hU1,
      tsub_self])).mono fun _ hS ↦ (Finset.mem_powersetCard.mp hS).2

/-- **Diagonal identity for sparse JL masks** (`lem:bernoulli-complex-moment` remark). -/
theorem sum_sparseMaskVec_mul_self {m s : ℕ} {S : Finset (Fin m)} (hS : #S = s) :
    ∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S k = (s : ℝ) := by
  rw [sum_sparseMaskVec_mul_eq_card_inter, Finset.inter_self, hS]

/-- **Diagonal `p`-th moment**: `(E[(∑ k, η_{ik}²) ^ p]) ^ (1 / p) = s` deterministically. -/
theorem sparseMaskVec_diag_moment_eq {m s n p : ℕ} (hsm : s ≤ m) (i : Fin n) (hp : 1 ≤ p) :
    (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω i) k) ^ p
      ∂(Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s)) ^ (1 / (p : ℝ)) = (s : ℝ) := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s),
      (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω i) k) ^ p = (s : ℝ) ^ p :=
    ((measurePreserving_eval (fun _ : Fin n ↦ sparseSubsetLaw m s) i).quasiMeasurePreserving.ae
      (ae_card_sparseSubsetLaw hsm)).mono fun _ hω ↦ by rw [sum_sparseMaskVec_mul_self hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg s), mul_one_div_cancel (Nat.cast_pos.mpr hp).ne',
    Real.rpow_one]

/-- **Sub-Poisson MGF bound for fixed-mask intersection** (`lem:bernoulli-complex-moment`):
conditioned on `#S = s`, `mgf ≤ exp ((s² / m) * (exp t - 1))` for all `t ≥ 0`. -/
theorem mgf_sum_sparseMaskVec_le {m s : ℕ} (hsm : s ≤ m) {S : Finset (Fin m)} (hS : #S = s)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.mgf
        (fun S' : Finset (Fin m) ↦ ∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k)
        (sparseSubsetLaw m s) t ≤
      Real.exp (((s : ℝ) ^ 2 / (m : ℝ)) * (Real.exp t - 1)) := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  let X : Fin m → Finset (Fin m) → ℝ := fun k S' ↦ if k ∈ S' then 1 else 0
  have hsum : ∀ S' : Finset (Fin m),
      (∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k) = ∑ k ∈ S, X k S' := fun S' ↦ by
    rw [sum_sparseMaskVec_mul_eq_card_inter, show S' ∩ S = S.filter (fun k ↦ k ∈ S') by
      ext k; simp [and_comm], ← Finset.sum_boole]
  have hnc : ProbabilityTheory.IsNegativelyCorrelatedBool (sparseSubsetLaw m s) X :=
    sparseSubsetLaw_def m s ▸
      ProbabilityTheory.isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator
        (U := (Finset.univ : Finset (Fin m))) (by simpa using hsm)
  have hmean : ∑ k ∈ S, (sparseSubsetLaw m s)[X k] = (s : ℝ) ^ 2 / (m : ℝ) := by
    have heach : ∀ k ∈ S, (sparseSubsetLaw m s)[X k] = (s : ℝ) / (m : ℝ) := fun k _ ↦ by
      rw [sparseSubsetLaw_def]; simpa [X, Finset.card_fin] using
        ProbabilityTheory.integral_uniformOn_powersetCard_indicator
          (U := (Finset.univ : Finset (Fin m))) (by simpa using hsm) (Finset.mem_univ k)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hS]; ring
  simp_rw [hsum]
  exact (hnc.mgf_sum_le_exp_mul_exp_sub_one (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun k _ S' ↦ by by_cases hk : k ∈ S' <;> simp [X, hk]) ht).trans_eq (by rw [hmean])

/-- **Mixed Bernstein tail for fixed-mask intersection** (`lem:bernoulli-complex-moment`). -/
theorem measureReal_abs_sum_sparseMaskVec_sub_ge_le {m s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {S : Finset (Fin m)} (hS : #S = s) {t : ℝ} (ht : 0 ≤ t) :
    (sparseSubsetLaw m s).real
        {S' | t ≤ |∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k -
          (s : ℝ) ^ 2 / (m : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (4 * ((s : ℝ) ^ 2 / (m : ℝ)))) + 2 * Real.exp (-t / 2) := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  have hm : 1 ≤ m := hs.trans hsm; set μ₀ : ℝ := (s : ℝ) ^ 2 / (m : ℝ)
  have hμ₀ : 0 < μ₀ := div_pos (pow_pos (Nat.cast_pos.mpr hs) 2) (Nat.cast_pos.mpr hm)
  set δ : ℝ := t / μ₀; have hδ : 0 ≤ δ := div_nonneg ht hμ₀.le
  have hμ₀_eq : (s : ℝ) * (#S : ℝ) / ((Finset.univ : Finset (Fin m)).card : ℝ) = μ₀ := by
    simp only [hS, Finset.card_fin, μ₀]; ring
  let Y : Finset (Fin m) → ℝ := fun S' ↦ ∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k
  have h_upper : (sparseSubsetLaw m s).real {S' | t ≤ Y S' - μ₀} ≤
      Real.exp (-t ^ 2 / (4 * μ₀)) + Real.exp (-t / 2) := by
    have hchern := ProbabilityTheory.uniformOn_powersetCard_card_inter_ge_one_add_mul_le_exp
      (U := (Finset.univ : Finset (Fin m))) (A := S) (q := s) (δ := δ)
      (Finset.subset_univ S) (by simpa using hsm) hδ
    rw [hμ₀_eq, ← sparseSubsetLaw_def, show {S' : Finset (Fin m) | (1 + δ) * μ₀ ≤ (#(S' ∩ S) : ℝ)} =
        {S' : Finset (Fin m) | t ≤ Y S' - μ₀} by
      ext S'; simp only [Y, Set.mem_ofPred_eq, sum_sparseMaskVec_mul_eq_card_inter,
        show (1 + δ) * μ₀ = μ₀ + t by dsimp [δ]; field_simp [hμ₀.ne']]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hchern
    have hmin : min (t ^ 2 / (4 * μ₀)) (t / 2) ≤ μ₀ * δ ^ 2 / (2 + δ) := by
      rw [show μ₀ * δ ^ 2 / (2 + δ) = t ^ 2 / (2 * μ₀ + t) by dsimp [δ]; field_simp [hμ₀.ne']]
      rcases le_or_gt t (2 * μ₀) with ht2 | ht2
      · exact (min_le_left _ _).trans (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
          (by linarith))
      · exact (min_le_right _ _).trans
          (by rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith)
    rcases min_choice (t ^ 2 / (4 * μ₀)) (t / 2) with h1 | h2
    · have := Real.exp_le_exp.mpr (show -μ₀ * δ ^ 2 / (2 + δ) ≤ -t ^ 2 / (4 * μ₀) by
        rw [neg_mul, neg_div, neg_div]; exact neg_le_neg (h1 ▸ hmin))
      linarith [hchern, Real.exp_pos (-t / 2)]
    · have := Real.exp_le_exp.mpr (show -μ₀ * δ ^ 2 / (2 + δ) ≤ -t / 2 by
        rw [neg_mul, neg_div, neg_div]; exact neg_le_neg (h2 ▸ hmin))
      linarith [hchern, Real.exp_pos (-t ^ 2 / (4 * μ₀))]
  have h_lower : (sparseSubsetLaw m s).real {S' | Y S' - μ₀ ≤ -t} ≤
      Real.exp (-t ^ 2 / (4 * μ₀)) := by
    have hchern := ProbabilityTheory.uniformOn_powersetCard_card_inter_le_one_sub_mul_le_exp
      (U := (Finset.univ : Finset (Fin m))) (A := S) (q := s) (δ := δ)
      (Finset.subset_univ S) (by simpa using hsm) hδ
    rw [hμ₀_eq, ← sparseSubsetLaw_def, show {S' : Finset (Fin m) | (#(S' ∩ S) : ℝ) ≤ (1 - δ) * μ₀} =
        {S' : Finset (Fin m) | Y S' - μ₀ ≤ -t} by
      ext S'; simp only [Y, Set.mem_ofPred_eq, sum_sparseMaskVec_mul_eq_card_inter,
        show (1 - δ) * μ₀ = μ₀ - t by dsimp [δ]; field_simp [hμ₀.ne']]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    rw [show -μ₀ * δ ^ 2 / 2 = -t ^ 2 / (2 * μ₀) by dsimp [δ]; field_simp [hμ₀.ne'],
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have hu := (measureReal_mono (show {S' | t ≤ |Y S' - μ₀|} ⊆ {S' | t ≤ Y S' - μ₀} ∪
      {S' | Y S' - μ₀ ≤ -t} from fun _ hS' ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hS' ⊢
    rcases le_abs.mp hS' with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)])).trans
    (measureReal_union_le (μ := sparseSubsetLaw m s) _ _)
  linarith [Real.exp_pos (-t / 2)]

private lemma lp_norm_nonneg_le_sub_const_add {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf_nn : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p) :
    (∫ x, f x ^ p ∂ν) ^ (1 / (p : ℝ)) ≤ (∫ x, |f x - c| ^ p ∂ν) ^ (1 / (p : ℝ)) + c := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have lp_eq (g : α → ℝ) :
      (eLpNorm g (p : ℝ≥0∞) ν).toReal = (∫ x, |g x| ^ p ∂ν) ^ (1 / (p : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 (ENNReal.natCast_ne_top p)
        Measurable.of_discrete.aestronglyMeasurable, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
      show ∫⁻ x, ‖g x‖ₑ ^ (p : ℝ) ∂ν = ENNReal.ofReal (∫ x, |g x| ^ p ∂ν) by
        rw [ofReal_integral_eq_lintegral_ofReal ((MemLp.of_discrete (p := 1) (μ := ν)).integrable
          le_rfl) (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) p)]
        exact lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
            Real.rpow_natCast],
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p)]
  have hfin (g : α → ℝ) : eLpNorm g (p : ℝ≥0∞) ν ≠ ⊤ :=
    (MemLp.of_discrete (p := (p : ℝ≥0∞)) (μ := ν)).eLpNorm_lt_top.ne
  have htri := eLpNorm_add_le (f := fun x ↦ f x - c) (g := fun _ ↦ c) (μ := ν)
    (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
  rw [show ((fun x ↦ f x - c) + fun _ ↦ c) = f by ext x; simp] at htri
  rw [show (∫ x, f x ^ p ∂ν) ^ (1 / (p : ℝ)) = (eLpNorm f (p : ℝ≥0∞) ν).toReal by
    rw [lp_eq f]; congr 2; ext x; rw [abs_of_nonneg (hf_nn x)]]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) htri).trans_eq ?_
  rw [ENNReal.toReal_add (hfin _) (hfin _), lp_eq, eLpNorm_const c hp0
    (IsProbabilityMeasure.ne_zero ν), measure_univ, ENNReal.one_rpow, mul_one,
    Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]

private lemma sparseMaskVec_cond_moment_le {m s p : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {S : Finset (Fin m)} (hS : #S = s) (hp : 1 ≤ p) :
    ∫ S', (∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k) ^ p ∂(sparseSubsetLaw m s) ≤
      ((s : ℝ) ^ 2 / (m : ℝ) +
        24 * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (p : ℝ)) + (p : ℝ))) ^ p := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  have hm : 1 ≤ m := hs.trans hsm; set μ₀ : ℝ := (s : ℝ) ^ 2 / (m : ℝ)
  have hμ₀ : 0 < μ₀ := div_pos (pow_pos (Nat.cast_pos.mpr hs) 2) (Nat.cast_pos.mpr hm)
  set σ : ℝ := Real.sqrt (2 * μ₀)
  set Y : Finset (Fin m) → ℝ := fun S' ↦ ∑ k : Fin m, sparseMaskVec m S k * sparseMaskVec m S' k
  have hY_nn : ∀ S', 0 ≤ Y S' := fun S' ↦
    Finset.sum_nonneg fun k _ ↦ by by_cases hk : k ∈ S <;> by_cases hk' : k ∈ S' <;> simp [hk, hk']
  have htail : ∀ t : ℝ, 0 ≤ t → (sparseSubsetLaw m s).real {S' | t ≤ |Y S' - μ₀|} ≤
      2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) + 2 * Real.exp (-t / (2 * 1)) := fun t ht ↦ by
    have h := measureReal_abs_sum_sparseMaskVec_sub_ge_le hs hsm hS ht
    rwa [show 2 * σ ^ 2 = 4 * μ₀ by dsimp [σ]; rw [Real.sq_sqrt (by positivity)]; ring,
      show (2 : ℝ) * 1 = 2 by norm_num]
  have hcent := (pow_moment_le_of_two_exp_tail (Z := fun S' ↦ Y S' - μ₀)
    Measurable.of_discrete.aemeasurable (Real.sqrt_pos.mpr (by positivity))
    zero_lt_one htail hp).2
  have hcent24 : (∫ S', |Y S' - μ₀| ^ p ∂(sparseSubsetLaw m s)) ^ (1 / (p : ℝ)) ≤
      24 * (Real.sqrt (μ₀ * (p : ℝ)) + (p : ℝ)) := by
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show σ * Real.sqrt p = Real.sqrt 2 * Real.sqrt (μ₀ * (p : ℝ)) by
      dsimp [σ]; rw [← Real.sqrt_mul (by positivity), mul_assoc, Real.sqrt_mul zero_le_two],
      one_mul] at hcent
    nlinarith [Real.sqrt_nonneg (μ₀ * p)]
  have hpow_le := (lp_norm_nonneg_le_sub_const_add (sparseSubsetLaw m s) Y hY_nn hμ₀.le hp).trans
    (add_le_add_left hcent24 μ₀)
  have hint_nn : 0 ≤ ∫ S', Y S' ^ p ∂(sparseSubsetLaw m s) :=
    integral_nonneg fun S' ↦ pow_nonneg (hY_nn S') p
  exact (pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _)
    (hpow_le.trans_eq (add_comm _ _)) p).trans_eq' (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn,
      one_div_mul_cancel (Nat.cast_pos.mpr hp).ne', Real.rpow_one])

/-- **Repaired `lem:bernoulli-complex-moment`** (`sections/jl.tex:144-161`): for `1 ≤ s ≤ m`,
`i ≠ j`, `1 ≤ p`, `(E[(∑ k, η_{ik} η_{jk}) ^ p]) ^ (1 / p) ≤ s² / m + 24 (√(s²/m·p) + p)`. -/
theorem sparseMaskVec_inner_moment_le {m s n p : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {i j : Fin n} (hij : i ≠ j) (hp : 1 ≤ p) :
    Integrable
        (fun ω : Fin n → Finset (Fin m) ↦
          (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω j) k) ^ p)
        (Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s) ∧
      (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω j) k) ^ p
        ∂(Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s)) ^ (1 / (p : ℝ)) ≤
        (s : ℝ) ^ 2 / (m : ℝ) +
          24 * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (p : ℝ)) + (p : ℝ)) := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  set ν := sparseSubsetLaw m s; set μ := Measure.pi fun _ : Fin n ↦ ν
  have : IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  set F : Finset (Fin m) → Finset (Fin m) → ℝ := fun S₁ S₂ ↦
    (∑ k : Fin m, sparseMaskVec m S₁ k * sparseMaskVec m S₂ k) ^ p
  refine ⟨(MemLp.of_discrete (p := 1) (μ := μ)).integrable le_rfl, ?_⟩
  set B : ℝ := (s : ℝ) ^ 2 / (m : ℝ) + 24 * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (p : ℝ)) + (p : ℝ))
  have h_int_le : ∫ ω, F (ω i) (ω j) ∂μ ≤ B ^ p := by
    rw [show ∫ ω, F (ω i) (ω j) ∂μ = ∫ S₁, (∫ S₂, F S₁ S₂ ∂ν) ∂ν by
      rw [← integral_prod (fun q : Finset (Fin m) × Finset (Fin m) ↦ F q.1 q.2)
          ((MemLp.of_discrete (p := 1) (μ := ν.prod ν)).integrable le_rfl),
        ← (TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hij).map_eq,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]]
    exact (integral_mono_ae ((MemLp.of_discrete (p := 1) (μ := ν)).integrable le_rfl)
      (integrable_const (B ^ p)) ((ae_card_sparseSubsetLaw hsm).mono fun _ hS₁ ↦
        sparseMaskVec_cond_moment_le hs hsm hS₁ hp)).trans_eq (by simp [probReal_univ])
  have h_nn : 0 ≤ ∫ ω, F (ω i) (ω j) ∂μ := integral_nonneg fun ω ↦ pow_nonneg
    (Finset.sum_nonneg fun k _ ↦ by
      by_cases h1 : k ∈ ω i <;> by_cases h2 : k ∈ ω j <;> simp [h1, h2]) p
  exact (Real.rpow_le_rpow h_nn h_int_le (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_pos.mpr hp).ne', Real.rpow_one])

/-- Simplified `lem:bernoulli-complex-moment` corollary when `s² / m ≤ p`. -/
theorem sparseMaskVec_inner_moment_le_of_le {m s n p : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {i j : Fin n} (hij : i ≠ j) (hp : 1 ≤ p) (hsp : (s : ℝ) ^ 2 / (m : ℝ) ≤ (p : ℝ)) :
    (∫ ω, (∑ k : Fin m, sparseMaskVec m (ω i) k * sparseMaskVec m (ω j) k) ^ p
      ∂(Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s)) ^ (1 / (p : ℝ)) ≤
      25 * (Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (p : ℝ)) + (p : ℝ)) := by
  have := (sparseMaskVec_inner_moment_le hs hsm hij hp).2
  have := Real.sqrt_nonneg ((s : ℝ) ^ 2 / (m : ℝ) * (p : ℝ))
  linarith

end SparseIntersectionMoments

end Papers.arxiv_2402_10232
