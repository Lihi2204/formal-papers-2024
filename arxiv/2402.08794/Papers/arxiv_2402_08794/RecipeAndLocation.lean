module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v1),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.KullbackLeibler.Cauchy
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2402_08794.TestingLowerBound

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Ternary Cantor Lower-Bound Recipe, Confidence Scaling, and Location Models

This module formalizes Section 4, Section 4 / Appendix
(`Proposition 3`), and Section 4.1 of `arXiv:2402.08794v1`.

## Main declarations

- `Papers.arxiv_2402_08794.ternaryCantorParam`: shifted ternary Cantor embedding
  `v ↦ θ₀ + r * 2 * ∑' i, v_i 3^{-(i+1)}`, with range, measurability, parameter separation, and
  KL-closeness lemmas.
- `Papers.arxiv_2402_08794.cantor_recipe_lower_bound`,
  `cantor_recipe_lower_bound_sharp`: Proposition 2 establishing the `Ω(√(log log n / n))` law of the
  iterated logarithm rate under local quadratic KL growth.
- `log_alpha_lower_bound`: Proposition 3 establishing the sharp `(1 / 2) √(log(1/(4α))/(Mn))`
  confidence dependence via Le Cam–Bretagnolle–Huber two-point testing.
- `Papers.arxiv_2402_08794.locationMeasure`,
  `Papers.arxiv_2402_08794.location_kl_quadratic_expansion`,
  `Papers.arxiv_2402_08794.regular_location_lower_bound`,
  `Papers.arxiv_2402_08794.smooth_location_lower_bound`,
  `Papers.arxiv_2402_08794.gaussian_location_lower_bound`,
  `Papers.arxiv_2402_08794.cauchy_location_lower_bound`: quadratic KL expansion around location
  Fisher information and lower bounds for general regular,
  smooth density, Gaussian, and Cauchy location
  families.

## Source correspondence

- `arXiv:2402.08794v1`:
  - `sections/examples.tex`: `ternaryCantorParam`,
    `hasParameterSeparation_ternaryCantorParam`, `hasDistributionCloseness_ternaryCantorParam`,
    `cantor_recipe_lower_bound`, `cantor_recipe_lower_bound_sharp`.
  - `sections/examples.tex` & `sections/proof-log-alpha.tex`: `log_alpha_lower_bound`.
  - `sections/location-models-example.tex`: `locationMeasure`,
    `location_kl_quadratic_expansion`, `regular_location_lower_bound`,
    `smooth_location_lower_bound`, `gaussian_location_lower_bound`,
    `cauchy_location_lower_bound`.

## Formalization Notes

- In `sections/examples.tex:73-132`, the paper pairs `Δ_k = M 9^{-k} r^2` with `δ_k = 3^{-k} r` as
  if `Δ_k = M δ_k^2` because of the 1-index offset in `sections/testing-lb.tex:5-6`. Under the
  sharp `HasDistributionCloseness` (`Fin k` prefix agreement) and `HasParameterSeparation`
  (`Fin (k + 1)` prefix disagreement), `δ k = r * 3^{-(k + 1)}` and `Δ k = M * 9^{-k} * r^2 =
  9 * M * (δ k)^2`, scaling the constant in `cantor_recipe_lower_bound` (and its Section 4.1
  location corollaries) from `√((1 - α) / (8 * M))` to `√((1 - α) / (72 * M))`.
- In `sections/proof-log-alpha.tex:7-8, 70`, `θ_δ = θ₀ + δ ∈ Θ` with `δ = √(log(1/(4α'))/(Mn))`
  implicitly requires `log(1 / (4 * α)) / (M * n) ≤ r ^ 2` so `θ₀ + δ ∈ [θ₀, θ₀ + r] ⊆ Θ`; this
  threshold is stated explicitly in `log_alpha_lower_bound`.
- `sections/location-models-example.tex:101` writes `P_θ = N(μ, σ^2)` (with `μ` instead of `θ`)
  and `sections/location-models-example.tex:116-118` writes `(μ - μ')^2 / (4 σ^2)` for
  `klDiv P_θ P_{θ'}`; both refer to `θ` and `θ'`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08794

section TernaryCantor

private noncomputable def cantorBitTerm (v : ℕ → Bool) (i : ℕ) : ℝ :=
  (if v i then (1 : ℝ) else 0) * (1 / 3 : ℝ) ^ (i + 1)

private lemma cantorBitTerm_nonneg (v : ℕ → Bool) (i : ℕ) : 0 ≤ cantorBitTerm v i := by
  dsimp [cantorBitTerm]; split_ifs <;> positivity

private lemma cantorBitTerm_le (v : ℕ → Bool) (i : ℕ) :
    cantorBitTerm v i ≤ (1 / 3 : ℝ) ^ (i + 1) := by
  dsimp [cantorBitTerm]; split_ifs <;> simp

private lemma summable_one_third_succ : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ (i + 1)) := by
  have hgeom : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using hgeom.mul_left (1 / 3 : ℝ)

private lemma tsum_one_third_succ : ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1) = 1 / 2 := by
  calc ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1)
      = (1 / 3 : ℝ) * ∑' i : ℕ, (1 / 3 : ℝ) ^ i := by
        rw [← tsum_mul_left]; refine tsum_congr fun i ↦ by ring
    _ = (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 2 := by norm_num

private lemma summable_cantorBitTerm (v : ℕ → Bool) : Summable (cantorBitTerm v) :=
  Summable.of_nonneg_of_le (cantorBitTerm_nonneg v) (cantorBitTerm_le v) summable_one_third_succ

private lemma abs_cantorBitTerm_sub_le (v v' : ℕ → Bool) (i : ℕ) :
    |cantorBitTerm v i - cantorBitTerm v' i| ≤ (1 / 3 : ℝ) ^ (i + 1) := by
  rw [abs_le]
  exact ⟨by linarith [cantorBitTerm_nonneg v i, cantorBitTerm_le v' i],
    by linarith [cantorBitTerm_le v i, cantorBitTerm_nonneg v' i]⟩

private lemma abs_tsum_cantorBitTerm_tail_le (v v' : ℕ → Bool) (m : ℕ) :
    |∑' i : ℕ, (cantorBitTerm v (i + m) - cantorBitTerm v' (i + m))| ≤
      (1 / 3 : ℝ) ^ m * (1 / 2) := by
  have hdom : Summable (fun i : ℕ ↦ (1 / 3 : ℝ) ^ (i + m + 1)) :=
    (summable_nat_add_iff m).mpr summable_one_third_succ
  have hsum_abs : Summable (fun i : ℕ ↦ |cantorBitTerm v (i + m) - cantorBitTerm v' (i + m)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ abs_cantorBitTerm_sub_le v v' (i + m)) hdom
  calc |∑' i : ℕ, (cantorBitTerm v (i + m) - cantorBitTerm v' (i + m))|
      = ‖∑' i : ℕ, (cantorBitTerm v (i + m) - cantorBitTerm v' (i + m))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℕ, ‖cantorBitTerm v (i + m) - cantorBitTerm v' (i + m)‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
    _ = ∑' i : ℕ, |cantorBitTerm v (i + m) - cantorBitTerm v' (i + m)| := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + m + 1) :=
        hsum_abs.tsum_le_tsum (fun i ↦ abs_cantorBitTerm_sub_le v v' (i + m)) hdom
    _ = (1 / 3 : ℝ) ^ m * ∑' i : ℕ, (1 / 3 : ℝ) ^ (i + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun i ↦ by rw [show i + m + 1 = m + (i + 1) by omega, pow_add]
    _ = (1 / 3 : ℝ) ^ m * (1 / 2) := by rw [tsum_one_third_succ]

/-- Shifted ternary Cantor embedding `v ↦ θ₀ + r * 2 * ∑' i, v_i 3^{-(i+1)}` mapping `ℕ → Bool`
into `[θ₀, θ₀ + r]` (`sections/examples.tex:50`). -/
noncomputable def ternaryCantorParam (θ₀ r : ℝ) (v : ℕ → Bool) : ℝ :=
  θ₀ + r * 2 * ∑' i : ℕ, cantorBitTerm v i

lemma ternaryCantorParam_def (θ₀ r : ℝ) (v : ℕ → Bool) :
    ternaryCantorParam θ₀ r v =
      θ₀ + r * 2 * ∑' i : ℕ, (if v i then (1 : ℝ) else 0) * (1 / 3 : ℝ) ^ (i + 1) := by
  rfl

/-- For `0 ≤ r`, `ternaryCantorParam θ₀ r v` lies in `Set.Icc θ₀ (θ₀ + r)`. -/
theorem ternaryCantorParam_mem_Icc {θ₀ r : ℝ} (hr : 0 ≤ r) (v : ℕ → Bool) :
    ternaryCantorParam θ₀ r v ∈ Set.Icc θ₀ (θ₀ + r) := by
  have hsum_nn : 0 ≤ ∑' i : ℕ, cantorBitTerm v i := tsum_nonneg (cantorBitTerm_nonneg v)
  have hsum_le : ∑' i : ℕ, cantorBitTerm v i ≤ 1 / 2 :=
    ((summable_cantorBitTerm v).tsum_le_tsum (cantorBitTerm_le v) summable_one_third_succ).trans_eq
      tsum_one_third_succ
  rw [ternaryCantorParam, Set.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Continuity (and hence Borel measurability) of `ternaryCantorParam θ₀ r` on `ℕ → Bool`. -/
theorem measurable_ternaryCantorParam (θ₀ r : ℝ) : Measurable (ternaryCantorParam θ₀ r) := by
  have hcont_term : ∀ i : ℕ, Continuous (fun v : ℕ → Bool ↦ cantorBitTerm v i) := fun i ↦
    (continuous_of_discreteTopology :
      Continuous fun b : Bool ↦ (if b then (1 : ℝ) else 0) * (1 / 3 : ℝ) ^ (i + 1)).comp
      (continuous_apply i)
  have hcont_sum : Continuous (fun v : ℕ → Bool ↦ ∑' i : ℕ, cantorBitTerm v i) :=
    continuous_tsum hcont_term summable_one_third_succ fun i v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cantorBitTerm_nonneg v i)]
      exact cantorBitTerm_le v i
  exact (continuous_const.add (continuous_const.mul hcont_sum)).measurable

/-- Upper bound on parameter distance when `v` and `v'` agree on the first `k` coordinates. -/
theorem ternaryCantorParam_sub_le {θ₀ r : ℝ} (hr : 0 ≤ r) {k : ℕ} {v v' : ℕ → Bool}
    (hagree : ∀ i : Fin k, v i = v' i) :
    |ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v'| ≤ r * (1 / 3 : ℝ) ^ k := by
  have hdiff : ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v' =
      r * 2 * ∑' i : ℕ, (cantorBitTerm v i - cantorBitTerm v' i) := by
    rw [ternaryCantorParam, ternaryCantorParam,
      (summable_cantorBitTerm v).tsum_sub (summable_cantorBitTerm v')]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * 2)]
  have hsplit := ((summable_cantorBitTerm v).sub (summable_cantorBitTerm v')).sum_add_tsum_nat_add k
  have hhead : ∑ i ∈ Finset.range k, (cantorBitTerm v i - cantorBitTerm v' i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [cantorBitTerm, hagree ⟨i, Finset.mem_range.mp hi⟩]
  rw [hhead, zero_add] at hsplit
  rw [← hsplit]
  nlinarith [abs_tsum_cantorBitTerm_tail_le v v' k]

/-- Lower bound on parameter distance when `v` and `v'` disagree within the first `k + 1`
coordinates (`sections/examples.tex:75-88`). -/
theorem le_ternaryCantorParam_sub {θ₀ r : ℝ} (hr : 0 ≤ r) {k : ℕ} {v v' : ℕ → Bool}
    (hdis : ∃ i : Fin (k + 1), v i ≠ v' i) :
    r * (1 / 3 : ℝ) ^ (k + 1) ≤ |ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v'| := by
  classical
  have hex : ∃ m : ℕ, m < k + 1 ∧ v m ≠ v' m := by
    obtain ⟨i, hi⟩ := hdis; exact ⟨i.1, i.2, hi⟩
  let m : ℕ := Nat.find hex
  have hm_lt : m < k + 1 := (Nat.find_spec hex).1
  have hm_ne : v m ≠ v' m := (Nat.find_spec hex).2
  have hm_min : ∀ j < m, v j = v' j := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hex hj ⟨lt_trans hj hm_lt, hne⟩
  have hdiff : ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v' =
      r * 2 * ∑' i : ℕ, (cantorBitTerm v i - cantorBitTerm v' i) := by
    rw [ternaryCantorParam, ternaryCantorParam,
      (summable_cantorBitTerm v).tsum_sub (summable_cantorBitTerm v')]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * 2)]
  have hsplit := ((summable_cantorBitTerm v).sub (summable_cantorBitTerm v')).sum_add_tsum_nat_add
    (m + 1)
  rw [Finset.sum_range_succ] at hsplit
  have hhead : ∑ i ∈ Finset.range m, (cantorBitTerm v i - cantorBitTerm v' i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [cantorBitTerm, hm_min i (Finset.mem_range.mp hi)]
  rw [hhead, zero_add] at hsplit
  rw [← hsplit]
  have hm_abs : |cantorBitTerm v m - cantorBitTerm v' m| = (1 / 3 : ℝ) ^ (m + 1) := by
    dsimp [cantorBitTerm]
    cases hvm : v m <;> cases hvm' : v' m
    · exact absurd (hvm.trans hvm'.symm) hm_ne
    · simp
    · simp
    · exact absurd (hvm.trans hvm'.symm) hm_ne
  have hrev : |cantorBitTerm v m - cantorBitTerm v' m| -
      |∑' i : ℕ, (cantorBitTerm v (i + (m + 1)) - cantorBitTerm v' (i + (m + 1)))| ≤
      |(cantorBitTerm v m - cantorBitTerm v' m) +
        ∑' i : ℕ, (cantorBitTerm v (i + (m + 1)) - cantorBitTerm v' (i + (m + 1)))| := by
    simpa [sub_eq_add_neg] using
      abs_sub_abs_le_abs_sub (cantorBitTerm v m - cantorBitTerm v' m)
        (-∑' i : ℕ, (cantorBitTerm v (i + (m + 1)) - cantorBitTerm v' (i + (m + 1))))
  have hpow_mono : (1 / 3 : ℝ) ^ (k + 1) ≤ (1 / 3 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith [abs_tsum_cantorBitTerm_tail_le v v' (m + 1)]

/-- Parameter separation `δ k = r * (1 / 3) ^ (k + 1)` for the shifted ternary Cantor subfamily. -/
theorem hasParameterSeparation_ternaryCantorParam {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℝ → Measure 𝒳} {θ : Measure 𝒳 → ℝ} {θ₀ r : ℝ} (hr : 0 ≤ r)
    (hθ : ∀ ϑ ∈ Set.Icc θ₀ (θ₀ + r), θ (P ϑ) = ϑ) :
    HasParameterSeparation (fun v ↦ P (ternaryCantorParam θ₀ r v)) θ
      (fun k ↦ r * (1 / 3 : ℝ) ^ (k + 1)) := by
  rw [hasParameterSeparation_iff]
  intro k v v' hdis
  rw [hθ _ (ternaryCantorParam_mem_Icc hr v), hθ _ (ternaryCantorParam_mem_Icc hr v')]
  exact le_ternaryCantorParam_sub hr hdis

/-- Distribution closeness `Δ k = M * (1 / 9) ^ k * r ^ 2` for the shifted ternary Cantor subfamily
under a local quadratic KL bound on `Set.Icc θ₀ (θ₀ + r)`. -/
theorem hasDistributionCloseness_ternaryCantorParam {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℝ → Measure 𝒳} {θ₀ r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (P θ₁) (P θ₂) ≤ ENNReal.ofReal (M * (θ₁ - θ₂) ^ 2)) :
    HasDistributionCloseness (fun v ↦ P (ternaryCantorParam θ₀ r v))
      (fun k ↦ M * (1 / 9 : ℝ) ^ k * r ^ 2) := by
  rw [hasDistributionCloseness_iff]
  intro k v v' hagree
  refine (hkl _ (ternaryCantorParam_mem_Icc hr v) _ (ternaryCantorParam_mem_Icc hr v')).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v') ^ 2 ≤
      (r * (1 / 3 : ℝ) ^ k) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ternaryCantorParam_sub_le hr hagree) 2
  have hpow9 : ((1 / 3 : ℝ) ^ k) ^ 2 = (1 / 9 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  calc M * (ternaryCantorParam θ₀ r v - ternaryCantorParam θ₀ r v') ^ 2
      ≤ M * (r * (1 / 3 : ℝ) ^ k) ^ 2 := mul_le_mul_of_nonneg_left hsq hM
    _ = M * (1 / 9 : ℝ) ^ k * r ^ 2 := by rw [mul_pow, hpow9]; ring

end TernaryCantor

section PropositionTwo

private lemma tendsto_log_log_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hlim_pos : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
  have hlim_neg : Tendsto (fun n : ℕ ↦ Real.log (Real.log 2) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg hlim_pos ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hn2))
      (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hn2)
    have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogn_pos).trans (by linarith)
    have hsqrt_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      rw [Real.log_sqrt hn_pos.le] at h1; linarith
    calc Real.log (Real.log (n : ℝ)) / (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hloglog.trans hsqrt_le) hn_pos.le
      _ = 2 / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          calc (2 * Real.sqrt (n : ℝ)) / (n : ℝ)
              = (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
            _ = 2 / Real.sqrt (n : ℝ) := by
                rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr hn_pos).ne']

private lemma eventually_nine_pow_mul_le_ten_pow (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) + 1) ≤ (10 / 9 : ℝ) ^ k := by
  have h10 : (2 : ℝ) ≤ (10 / 9 : ℝ) ^ 10 := by norm_num
  have hpow_top : Tendsto (fun m : ℕ ↦ (10 / 9 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp hpow_top (20 * max C 0)
  refine eventually_atTop.mpr ⟨20 * M₀, fun k hk ↦ ?_⟩
  let m : ℕ := k / 20
  have hm_ge : M₀ ≤ m := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hm_le : 20 * m ≤ k := Nat.mul_div_le k 20
  have hk_lt : k < 20 * (m + 1) := by omega
  have htwo_m : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hk1_le : (k : ℝ) + 1 ≤ 20 * (10 / 9 : ℝ) ^ (10 * m) := by
    have hk1_nat : (k : ℝ) + 1 ≤ 20 * ((m : ℝ) + 1) := by exact_mod_cast hk_lt
    calc (k : ℝ) + 1 ≤ 20 * ((m : ℝ) + 1) := hk1_nat
      _ ≤ 20 * (2 : ℝ) ^ m := by linarith
      _ ≤ 20 * ((10 / 9 : ℝ) ^ 10) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two h10 m) (by norm_num)
      _ = 20 * (10 / 9 : ℝ) ^ (10 * m) := by rw [← pow_mul]
  have hC_bound : max C 0 * 20 ≤ (10 / 9 : ℝ) ^ m := by simpa [mul_comm] using hM₀ m hm_ge
  calc C * ((k : ℝ) + 1)
      ≤ max C 0 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * (20 * (10 / 9 : ℝ) ^ (10 * m)) :=
        mul_le_mul_of_nonneg_left hk1_le (le_max_right C 0)
    _ = (max C 0 * 20) * (10 / 9 : ℝ) ^ (10 * m) := by ring
    _ ≤ (10 / 9 : ℝ) ^ m * (10 / 9 : ℝ) ^ (10 * m) :=
        mul_le_mul_of_nonneg_right hC_bound (by positivity)
    _ = (10 / 9 : ℝ) ^ (11 * m) := by rw [← pow_add]; ring_nf
    _ ≤ (10 / 9 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)

private lemma mul_sqrt_log_log_le_of_sq_le {a M α : ℝ} {n : ℕ} (hM : 0 < M)
    (hα1 : α < 1) (hsq : a ^ 2 ≤ (1 - α) / (72 * M)) :
    a * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤
      Real.sqrt ((1 - α) / (72 * M)) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) :=
  mul_le_mul_of_nonneg_right
    (le_of_sq_le_sq
      (hsq.trans_eq (Real.sq_sqrt (div_nonneg (sub_pos.mpr hα1).le (by positivity))).symm)
      (by positivity))
    (Real.sqrt_nonneg _)

/-- **Proposition 2**: if a model contains a smooth
one-parameter family `{P_ϑ}` with `θ(P_ϑ) = ϑ` on `[θ₀, θ₀ + r]` (`r > 0`) satisfying the local
quadratic KL bound `klDiv (P θ₁) (P θ₂) ≤ M (θ₁ - θ₂)^2`, then every `(α, t)` time-uniform
estimator satisfies `t n ≥ √((1 - α) / (72 * M)) * √(log log n / n)` infinitely often. -/
theorem cantor_recipe_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {P : ℝ → Measure 𝒳} {θ : Measure 𝒳 → ℝ} {Θ : Set ℝ} {θ₀ r M α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, P ϑ ∈ model)
    (hP_prob : ∀ ϑ ∈ Θ, IsProbabilityMeasure (P ϑ))
    (hθ_id : ∀ ϑ ∈ Θ, θ (P ϑ) = ϑ)
    (hP_meas : Measurable P)
    (hM : 0 < M)
    (hα1 : α < 1)
    (hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (P θ₁) (P θ₂) ≤ ENNReal.ofReal (M * (θ₁ - θ₂) ^ 2))
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      Real.sqrt ((1 - α) / (72 * M)) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  let δ : ℕ → ℝ := fun k ↦ r * (1 / 3 : ℝ) ^ (k + 1)
  let Δ : ℕ → ℝ := fun k ↦ M * (1 / 9 : ℝ) ^ k * r ^ 2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hδ_ex : ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ t m < δ k / 2
  · let Pv : (ℕ → Bool) → Measure 𝒳 := fun v ↦ P (ternaryCantorParam θ₀ r v)
    have hPv_mem : ∀ v : ℕ → Bool, Pv v ∈ model := fun v ↦
      hP_mem _ (hsub (ternaryCantorParam_mem_Icc hr.le v))
    have hPv_prob : ∀ v : ℕ → Bool, IsProbabilityMeasure (Pv v) := fun v ↦
      hP_prob _ (hsub (ternaryCantorParam_mem_Icc hr.le v))
    have hsep : HasParameterSeparation Pv θ δ :=
      hasParameterSeparation_ternaryCantorParam hr.le fun ϑ hϑ ↦ hθ_id ϑ (hsub hϑ)
    have hδ_anti : Antitone δ := fun j k hjk ↦
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hjk 1)) hr.le
    have hΔ_pos : ∀ k : ℕ, 0 < Δ k := fun k ↦ by dsimp [Δ]; positivity
    have hΔ_anti : Antitone Δ := fun j k hjk ↦ by
      dsimp [Δ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) hM.le) (sq_nonneg r)
    have hfloor := estimation_lower_bound_floor hα1 hPv_mem hPv_prob
      (hP_meas.comp (measurable_ternaryCantorParam θ₀ r)) hsep hδ_anti
      hΔ_pos hΔ_anti (hasDistributionCloseness_ternaryCantorParam hr.le hM.le hkl) hest hδ_ex
    let m : ℕ → ℕ := fun k ↦ ⌊(1 - α) * (Δ k)⁻¹ * Real.log ((k : ℝ) + 1)⌋₊
    let C : ℝ := (1 - α) / (M * r ^ 2)
    have hC : 0 < C := by dsimp [C]; positivity
    have hm_expr : ∀ k : ℕ, (1 - α) * (Δ k)⁻¹ * Real.log ((k : ℝ) + 1) =
        C * 9 ^ k * Real.log ((k : ℝ) + 1) := fun k ↦ by
      dsimp [Δ, C]
      have h9 : ((1 / 9 : ℝ) ^ k)⁻¹ = (9 : ℝ) ^ k := by rw [← inv_pow]; norm_num
      calc (1 - α) * (M * (1 / 9 : ℝ) ^ k * r ^ 2)⁻¹ * Real.log ((k : ℝ) + 1)
          = ((1 - α) / (M * r ^ 2)) * ((1 / 9 : ℝ) ^ k)⁻¹ * Real.log ((k : ℝ) + 1) := by ring
        _ = C * 9 ^ k * Real.log ((k : ℝ) + 1) := by rw [h9]
    have hm_tendsto : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9))
        (max ((B : ℝ) / (C * Real.log 2)) 1)
      refine ⟨max K 1, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K 1) hk
      have hlog_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h9k := (le_max_left _ _).trans (hK k (le_trans (le_max_left K 1) hk))
      refine Nat.le_floor ?_
      rw [hm_expr]
      calc (B : ℝ) = ((B : ℝ) / (C * Real.log 2)) * (C * Real.log 2) := by
            field_simp [hC.ne', hlog2_pos.ne']
        _ ≤ (9 : ℝ) ^ k * (C * Real.log 2) := mul_le_mul_of_nonneg_right h9k (by positivity)
        _ = C * (9 : ℝ) ^ k * Real.log 2 := by ring
        _ ≤ C * (9 : ℝ) ^ k * Real.log ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hev_k : ∀ᶠ k : ℕ in atTop,
        Real.sqrt ((1 - α) / (72 * M)) *
            Real.sqrt (Real.log (Real.log ((m k : ℝ))) / (m k : ℝ)) ≤
          δ k / 2 := by
      filter_upwards [eventually_nine_pow_mul_le_ten_pow C,
        hm_tendsto.eventually (eventually_ge_atTop 4),
        eventually_ge_atTop 100] with k hk_pow hm4 hk100
      have hk_ge : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
      have hlogk1_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlog_k1_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hmk_le_real : (m k : ℝ) ≤ (10 : ℝ) ^ k := by
        have hfl : (m k : ℝ) ≤ (1 - α) * (Δ k)⁻¹ * Real.log ((k : ℝ) + 1) :=
          Nat.floor_le (by positivity)
        rw [hm_expr] at hfl
        calc (m k : ℝ) ≤ C * (9 : ℝ) ^ k * Real.log ((k : ℝ) + 1) := hfl
          _ ≤ C * (9 : ℝ) ^ k * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hlog_k1_le (by positivity)
          _ = (9 : ℝ) ^ k * (C * ((k : ℝ) + 1)) := by ring
          _ ≤ (9 : ℝ) ^ k * (10 / 9 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hk_pow (by positivity)
          _ = (10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have hmk_ge4 : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm4
      have hlog_mk_pos : 0 < Real.log (m k : ℝ) :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hmk_ge4)
      have hlog_mk_le : Real.log (m k : ℝ) ≤ (k : ℝ) * 9 := by
        have hlog10 : Real.log 10 ≤ 9 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        calc Real.log (m k : ℝ) ≤ Real.log ((10 : ℝ) ^ k) :=
              Real.log_le_log (by positivity) hmk_le_real
          _ = (k : ℝ) * Real.log 10 := Real.log_pow 10 k
          _ ≤ (k : ℝ) * 9 := mul_le_mul_of_nonneg_left hlog10 (by linarith)
      have hloglog_le : Real.log (Real.log (m k : ℝ)) ≤ (3 / 2 : ℝ) * Real.log ((k : ℝ) + 1) := by
        have hsq_le : (Real.log (m k : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
          nlinarith [pow_le_pow_left₀ hlog_mk_pos.le hlog_mk_le 2]
        have h2log : 2 * Real.log (Real.log (m k : ℝ)) ≤ 3 * Real.log ((k : ℝ) + 1) := by
          calc 2 * Real.log (Real.log (m k : ℝ))
              = Real.log ((Real.log (m k : ℝ)) ^ 2) := by rw [Real.log_pow]; norm_num
            _ ≤ Real.log (((k : ℝ) + 1) ^ 3) :=
                Real.log_le_log (sq_pos_of_pos hlog_mk_pos) hsq_le
            _ = 3 * Real.log ((k : ℝ) + 1) := by rw [Real.log_pow]; norm_num
        linarith
      set X : ℝ := (1 - α) * (Δ k)⁻¹ * Real.log ((k : ℝ) + 1)
      have hmk_ge_X : (3 / 4 : ℝ) * X ≤ (m k : ℝ) := by linarith [Nat.lt_floor_add_one X]
      have hX_pos : 0 < X := by
        have : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
        dsimp [X]; positivity
      have hquot_le : Real.log (Real.log (m k : ℝ)) / (m k : ℝ) ≤ 2 * Δ k / (1 - α) := by
        calc Real.log (Real.log (m k : ℝ)) / (m k : ℝ)
            ≤ ((3 / 2 : ℝ) * Real.log ((k : ℝ) + 1)) / ((3 / 4 : ℝ) * X) :=
              div_le_div₀ (by positivity) hloglog_le (by positivity) hmk_ge_X
          _ = 2 * Δ k / (1 - α) := by
              dsimp [X]
              have hlogk : Real.log ((k : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
              field_simp [h1α.ne', (hΔ_pos k).ne', hlogk]; ring
      have hΔ_eq : Δ k = 9 * M * (δ k) ^ 2 := by
        dsimp [Δ, δ]
        have h9 : (1 / 9 : ℝ) ^ k = ((1 / 3 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [h9, pow_succ]; ring
      have hnonneg_quot : 0 ≤ Real.log (Real.log (m k : ℝ)) / (m k : ℝ) :=
        div_nonneg (Real.log_nonneg (le_trans
          ((Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9]))
          (Real.log_le_log (by norm_num) hmk_ge4))) (by positivity)
      have hsq_bound :
          (Real.sqrt ((1 - α) / (72 * M)) *
              Real.sqrt (Real.log (Real.log (m k : ℝ)) / (m k : ℝ))) ^ 2 ≤
            (δ k / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnonneg_quot]
        calc ((1 - α) / (72 * M)) * (Real.log (Real.log (m k : ℝ)) / (m k : ℝ))
            ≤ ((1 - α) / (72 * M)) * (2 * Δ k / (1 - α)) :=
              mul_le_mul_of_nonneg_left hquot_le (by positivity)
          _ = (δ k / 2) ^ 2 := by rw [hΔ_eq]; field_simp [h1α.ne', hM.ne']; ring
      exact le_of_sq_le_sq hsq_bound (by dsimp [δ]; positivity)
    exact hm_tendsto.frequently
      ((hfloor.and_eventually hev_k).mono fun k ⟨hk1, hk2⟩ ↦ hk2.trans hk1)
  · push Not at hδ_ex
    obtain ⟨k₀, hk₀⟩ := hδ_ex
    have hc_pos : 0 < δ k₀ / 2 := by dsimp [δ]; positivity
    have hprod : Tendsto
        (fun n : ℕ ↦ Real.sqrt ((1 - α) / (72 * M)) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp tendsto_log_log_div_atTop).const_mul
        (Real.sqrt ((1 - α) / (72 * M)))
    refine ((hprod.eventually (Iic_mem_nhds hc_pos)).and (eventually_ge_atTop 1)).frequently.mono ?_
    rintro n ⟨hlim, hn1⟩
    exact hlim.trans (hk₀ n hn1)

/-- Equivalent algebraic form of Proposition 2 (`(1 / 6) √((1 - α) log log n / (2 M n))`). -/
theorem cantor_recipe_lower_bound_sharp {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {P : ℝ → Measure 𝒳} {θ : Measure 𝒳 → ℝ} {Θ : Set ℝ} {θ₀ r M α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, P ϑ ∈ model)
    (hP_prob : ∀ ϑ ∈ Θ, IsProbabilityMeasure (P ϑ))
    (hθ_id : ∀ ϑ ∈ Θ, θ (P ϑ) = ϑ)
    (hP_meas : Measurable P)
    (hM : 0 < M)
    (hα1 : α < 1)
    (hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (P θ₁) (P θ₂) ≤ ENNReal.ofReal (M * (θ₁ - θ₂) ^ 2))
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / (2 * M * (n : ℝ))) ≤ t n := by
  refine (cantor_recipe_lower_bound hsub hr hP_mem hP_prob hθ_id hP_meas hM hα1 hkl hest).mono ?_
  intro n hn
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
  have hsq1 : Real.sqrt ((1 - α) / (2 * M)) ^ 2 = (1 - α) / (2 * M) :=
    Real.sq_sqrt (by positivity)
  refine le_trans ?_ hn
  rw [show (1 - α) * Real.log (Real.log (n : ℝ)) / (2 * M * (n : ℝ)) =
      ((1 - α) / (2 * M)) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) by ring,
    Real.sqrt_mul (by positivity), ← mul_assoc]
  exact mul_sqrt_log_log_le_of_sq_le hM hα1 (by
    rw [mul_pow, hsq1]; field_simp [hM.ne']; norm_num)

end PropositionTwo

section PropositionThree

private lemma klDiv_map_measurableEquiv_loc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : α ≃ᵐ β) :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q e.measurable) ?_
  have h1 := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h1
  simpa using h1

private lemma klDiv_pi_const_loc {𝒳 : Type*} [MeasurableSpace 𝒳] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ m : ℕ, klDiv (Measure.pi fun _ : Fin m ↦ P) (Measure.pi fun _ : Fin m ↦ Q) =
      (m : ℝ≥0∞) * klDiv P Q
  | 0 => by
    have h0 : (Measure.pi fun _ : Fin 0 ↦ P) = Measure.pi fun _ : Fin 0 ↦ Q := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [h0, klDiv_self, Nat.cast_zero, zero_mul]
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒳) 0
    have hP : (Measure.pi fun _ : Fin (m + 1) ↦ P).map e =
        P.prod (Measure.pi fun _ : Fin m ↦ P) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) 0).map_eq
    have hQ : (Measure.pi fun _ : Fin (m + 1) ↦ Q).map e =
        Q.prod (Measure.pi fun _ : Fin m ↦ Q) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Q) 0).map_eq
    rw [← klDiv_map_measurableEquiv_loc _ _ e, hP, hQ, TauCeti.klDiv_prod_prod,
      klDiv_pi_const_loc P Q m]
    push_cast; ring

private lemma iidLaw_map_prefixSample_loc {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] (m : ℕ) :
    (iidLaw P).map (prefixSample m) = Measure.pi (fun _ : Fin m ↦ P) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (prefixSample (𝒳 := 𝒳) m) :=
    Measurable.of_eval fun i ↦ by
      simp_rw [prefixSample_def]
      exact measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  let I : Finset ℕ := Finset.range m
  let t : ℕ → Set 𝒳 := fun i ↦ if hi : i < m then s ⟨i, hi⟩ else Set.univ
  have hpre : prefixSample m ⁻¹' (Set.univ.pi s) = Set.pi (I : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range, I, t, prefixSample_def]
    exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
      fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  rw [hpre, iidLaw_def, Measure.infinitePi_pi]
  · calc ∏ i ∈ I, P (t i)
        = ∏ i ∈ I, if hi : i < m then P (s ⟨i, hi⟩) else P Set.univ :=
          Finset.prod_congr rfl fun i _ ↦ by dsimp [t]; split_ifs <;> rfl
      _ = ∏ i : Fin m, P (s i) := by
          rw [← Fin.prod_univ_eq_prod_range
            (fun i ↦ if hi : i < m then P (s ⟨i, hi⟩) else P Set.univ) m]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  · intro i _; by_cases hi : i < m <;> simp [t, hi, hs]

/-- **Proposition 3 (`\label{proposition:log-alpha-dependence}`, `sections/proof-log-alpha.tex`)**:
for `0 < α < 1 / 4` and any sample size `n ≥ 1` with `log(1 / (4 α)) / (M n) ≤ r^2`, every `(α, t)`
time-uniform estimator satisfies `(1 / 2) √(log(1 / (4 α)) / (M n)) ≤ t n`. -/
theorem log_alpha_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {P : ℝ → Measure 𝒳} {θ : Measure 𝒳 → ℝ} {Θ : Set ℝ} {θ₀ r M α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, P ϑ ∈ model)
    (hP_prob : ∀ ϑ ∈ Θ, IsProbabilityMeasure (P ϑ))
    (hθ_id : ∀ ϑ ∈ Θ, θ (P ϑ) = ϑ)
    (hα0 : 0 < α)
    (hα1 : α < 1 / 4)
    (hM : 0 < M)
    (hkl : ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      klDiv (P θ₀) (P (θ₀ + δ)) ≤ ENNReal.ofReal (M * δ ^ 2))
    (hest : IsTimeUniformEstimator model θ α t θHat)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hn_thresh : Real.log (1 / (4 * α)) / (M * (n : ℝ)) ≤ r ^ 2) :
    (1 / 2 : ℝ) * Real.sqrt (Real.log (1 / (4 * α)) / (M * (n : ℝ))) ≤ t n := by
  obtain ⟨hθ_meas, hθ_cov⟩ := isTimeUniformEstimator_iff.mp hest
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hstep : ∀ α' : ℝ, α < α' → α' < 1 / 4 →
      (1 / 2 : ℝ) * Real.sqrt (Real.log (1 / (4 * α')) / (M * (n : ℝ))) ≤ t n := by
    intro α' hα'0 hα'1
    have hα'_pos : 0 < α' := lt_trans hα0 hα'0
    have h4α'_pos : 0 < 4 * α' := by linarith
    have hlog'_pos : 0 < Real.log (1 / (4 * α')) :=
      Real.log_pos ((one_lt_div h4α'_pos).mpr (by linarith))
    have hlog'_le : Real.log (1 / (4 * α')) ≤ Real.log (1 / (4 * α)) :=
      Real.log_le_log (one_div_pos.mpr h4α'_pos)
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    let δ : ℝ := Real.sqrt (Real.log (1 / (4 * α')) / (M * (n : ℝ)))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ_sq : δ ^ 2 = Real.log (1 / (4 * α')) / (M * (n : ℝ)) := Real.sq_sqrt (by positivity)
    have hδ_le_r : δ ≤ r := le_of_sq_le_sq
      (hδ_sq.trans_le ((div_le_div_of_nonneg_right hlog'_le (by positivity)).trans hn_thresh)) hr.le
    have h0_mem : θ₀ ∈ Θ := hsub ⟨le_rfl, by linarith⟩
    have hδ_mem : θ₀ + δ ∈ Θ := hsub ⟨by linarith, by linarith⟩
    have : IsProbabilityMeasure (P θ₀) := hP_prob θ₀ h0_mem
    have : IsProbabilityMeasure (P (θ₀ + δ)) := hP_prob (θ₀ + δ) hδ_mem
    let Pn : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n ↦ P θ₀
    let Qn : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n ↦ P (θ₀ + δ)
    have hkl_pi : klDiv Pn Qn ≤ ENNReal.ofReal ((n : ℝ) * (M * δ ^ 2)) := by
      rw [klDiv_pi_const_loc]
      refine (mul_le_mul_right (hkl δ hδ_pos.le hδ_le_r) _).trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    let S : Set (Fin n → 𝒳) := {x | |θHat n x - θ₀| ≤ |θHat n x - (θ₀ + δ)|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le ((hθ_meas n).sub measurable_const).norm
        ((hθ_meas n).sub measurable_const).norm
    have hlb := le_cam_bretagnolle_huber Pn Qn
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_pi) hS_meas.compl
    rw [compl_compl] at hlb
    have hexp_ge : 2 * α' ≤ (1 / 2 : ℝ) * Real.exp (-(klDiv Pn Qn).toReal) := by
      have htoReal : (klDiv Pn Qn).toReal ≤ (n : ℝ) * (M * δ ^ 2) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_pi
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have hval : (n : ℝ) * (M * δ ^ 2) = Real.log (1 / (4 * α')) := by
        rw [hδ_sq]; field_simp [hM.ne', hn_pos.ne']
      calc 2 * α' = (1 / 2 : ℝ) * Real.exp (-Real.log (1 / (4 * α'))) := by
            rw [one_div (4 * α'), Real.log_inv, neg_neg, Real.exp_log h4α'_pos]; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (-(klDiv Pn Qn).toReal) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have htri_all : ∀ x : Fin n → 𝒳, δ ≤ |θHat n x - θ₀| + |θHat n x - (θ₀ + δ)| := fun x ↦ by
      have h1 : δ = |(θHat n x - (θ₀ + δ)) - (θHat n x - θ₀)| := by
        rw [show (θHat n x - (θ₀ + δ)) - (θHat n x - θ₀) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      calc δ = |(θHat n x - (θ₀ + δ)) - (θHat n x - θ₀)| := h1
        _ ≤ |θHat n x - (θ₀ + δ)| + |θHat n x - θ₀| := abs_sub _ _
        _ = |θHat n x - θ₀| + |θHat n x - (θ₀ + δ)| := add_comm _ _
    have hsub0 : Sᶜ ⊆ {x : Fin n → 𝒳 | δ / 2 ≤ |θHat n x - θ₀|} := fun x hx ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢; linarith [htri_all x]
    have hsub1 : S ⊆ {x : Fin n → 𝒳 | δ / 2 ≤ |θHat n x - (θ₀ + δ)|} := fun x hx ↦ by
      simp only [S, Set.mem_ofPred_eq] at hx ⊢; linarith [htri_all x]
    have hsum_err : 2 * α' ≤
        Pn.real {x | δ / 2 ≤ |θHat n x - θ₀|} + Qn.real {x | δ / 2 ≤ |θHat n x - (θ₀ + δ)|} :=
      hexp_ge.trans (hlb.trans (add_le_add (measureReal_mono hsub0 (measure_ne_top _ _))
        (measureReal_mono hsub1 (measure_ne_top _ _))))
    have herr_ub : ∀ ϑ ∈ Θ,
        (Measure.pi fun _ : Fin n ↦ P ϑ).real {x | t n < |θHat n x - ϑ|} ≤ α := by
      intro ϑ hϑ
      have : IsProbabilityMeasure (P ϑ) := hP_prob ϑ hϑ
      have hcov := hθ_cov (P ϑ) (hP_mem ϑ hϑ)
      rw [hθ_id ϑ hϑ] at hcov
      let A : Set (Fin n → 𝒳) := {x | |θHat n x - ϑ| ≤ t n}
      have hA_meas : MeasurableSet A :=
        measurableSet_le ((hθ_meas n).sub measurable_const).norm measurable_const
      have hmeas_pref : Measurable (prefixSample (𝒳 := 𝒳) n) :=
        Measurable.of_eval fun i ↦ by
          simp_rw [prefixSample_def]
          exact measurable_pi_apply (i : ℕ)
      have hA_ge : 1 - α ≤ (Measure.pi fun _ : Fin n ↦ P ϑ).real A := by
        have h1 := hcov.trans (measureReal_mono (s₂ := prefixSample (𝒳 := 𝒳) n ⁻¹' A)
          (fun ω hω ↦ by
            simp only [Set.mem_preimage, prefixSample_def]
            exact hω n hn1)
          (measure_ne_top _ _))
        simp only [Measure.real] at h1 ⊢
        rwa [← iidLaw_map_prefixSample_loc (P ϑ) n, Measure.map_apply hmeas_pref hA_meas]
      have hadd := probReal_add_probReal_compl (μ := Measure.pi fun _ : Fin n ↦ P ϑ) hA_meas
      rw [show Aᶜ = {x : Fin n → 𝒳 | t n < |θHat n x - ϑ|} by ext x; simp [A]] at hadd
      linarith
    by_contra hlt
    push Not at hlt
    have hle0 : Pn.real {x | δ / 2 ≤ |θHat n x - θ₀|} ≤ α :=
      (measureReal_mono
        (fun x hx ↦ by
          dsimp [δ] at hx
          rw [← one_div_mul_eq_div] at hx
          exact lt_of_lt_of_le hlt hx)
        (measure_ne_top _ _)).trans (herr_ub θ₀ h0_mem)
    have hle1 : Qn.real {x | δ / 2 ≤ |θHat n x - (θ₀ + δ)|} ≤ α :=
      (measureReal_mono
        (fun x hx ↦ by
          dsimp [δ] at hx
          rw [← one_div_mul_eq_div] at hx
          exact lt_of_lt_of_le hlt hx)
        (measure_ne_top _ _)).trans (herr_ub (θ₀ + δ) hδ_mem)
    linarith
  let seq : ℕ → ℝ := fun k ↦ α + (1 / 4 - α) / ((k : ℝ) + 2)
  have hseq_lim : Tendsto seq atTop (𝓝 α) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 / 4 - α) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (1 / 4 - α)
    simpa [seq] using tendsto_const_nhds.add hinv
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt (Real.log (1 / (4 * seq k)) / (M * (n : ℝ))))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.sqrt (Real.log (1 / (4 * α)) / (M * (n : ℝ))))) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / (4 * seq k)) atTop (𝓝 (1 / (4 * α))) :=
      tendsto_const_nhds.div (hseq_lim.const_mul 4) (by linarith)
    have hlog := (Real.continuousAt_log (one_div_pos.mpr (by linarith)).ne').tendsto.comp hdiv
    exact ((Real.continuous_sqrt.tendsto _).comp (hlog.div_const (M * (n : ℝ)))).const_mul (1 / 2)
  refine le_of_tendsto hlim_rhs (Eventually.of_forall fun k ↦ ?_)
  refine hstep (seq k) ?_ ?_
  · dsimp [seq]; linarith [show 0 < (1 / 4 - α) / ((k : ℝ) + 2) by positivity]
  · dsimp [seq]
    have hlt : (1 / 4 - α) / ((k : ℝ) + 2) < 1 / 4 - α :=
      div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith

end PropositionThree

section LocationModels

/-- Shifted Lebesgue-density location measure `f(x - θ) dx` on `ℝ`. -/
noncomputable def locationMeasure (f : ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f (x - θ))

lemma locationMeasure_def (f : ℝ → ℝ) (θ : ℝ) :
    locationMeasure f θ = volume.withDensity fun x ↦ ENNReal.ofReal (f (x - θ)) := by rfl

private lemma tendsto_atTop_zero_of_integrable_deriv {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume) :
    Tendsto g atTop (𝓝 0) := by
  have hftc : ∀ x : ℝ, g x = g 0 + ∫ t in (0 : ℝ)..x, deriv g t := fun x ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ ↦ (hg_diff t).hasDerivAt) (hg'_int.intervalIntegrable (a := 0) (b := x))
    linarith
  set c_top : ℝ := g 0 + ∫ t in Set.Ioi (0 : ℝ), deriv g t
  have hc_top : Tendsto g atTop (𝓝 c_top) := by
    rw [show g = fun x : ℝ ↦ g 0 + ∫ t in (0 : ℝ)..x, deriv g t from funext hftc]
    exact tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi 0 hg'_int.integrableOn tendsto_id)
  suffices h0 : c_top = 0 by rwa [h0] at hc_top
  by_contra hne
  have hpos_c : 0 < |c_top| / 2 := half_pos (abs_pos.mpr hne)
  have hlim_sub : Tendsto (fun x : ℝ ↦ |g x - c_top|) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ ↦ g x - c_top) atTop (𝓝 0) := by
      simpa [sub_self] using hc_top.sub_const c_top
    simp_rw [← Real.norm_eq_abs]
    exact tendsto_zero_iff_norm_tendsto_zero.mp hc0
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (hlim_sub.eventually (Iio_mem_nhds hpos_c))
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, |g x|) / (|c_top| / 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt
    (div_nonneg (integral_nonneg (μ := volume) fun x : ℝ ↦ abs_nonneg (g x)) hpos_c.le) hN
  have hle_int : (N : ℝ) * (|c_top| / 2) ≤ ∫ x, |g x| := by
    have h1 : (N : ℝ) * (|c_top| / 2) = ∫ _ in A..(A + (N : ℝ)), (|c_top| / 2) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    have h2 : ∫ _ in A..(A + (N : ℝ)), (|c_top| / 2) ≤ ∫ x in A..(A + (N : ℝ)), |g x| := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hg_int.norm.intervalIntegrable fun x hx ↦ ?_
      have htri : |c_top| ≤ |g x - c_top| + |g x| := by
        calc |c_top| = |-(g x - c_top) + g x| := by ring_nf
          _ ≤ |-(g x - c_top)| + |g x| := abs_add_le _ _
          _ = |g x - c_top| + |g x| := by rw [abs_neg]
      linarith [hA x hx.1]
    have h3 : ∫ x in A..(A + (N : ℝ)), |g x| ≤ ∫ x, |g x| := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hg_int.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
    linarith
  have hlt_int : ∫ x, |g x| < (N : ℝ) * (|c_top| / 2) := (div_lt_iff₀ hpos_c).mp hN
  linarith

private lemma integral_deriv_eq_zero_of_integrable {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume) :
    ∫ x, deriv g x = 0 := by
  have htop := tendsto_atTop_zero_of_integrable_deriv hg_diff hg_int hg'_int
  let g_neg : ℝ → ℝ := fun x ↦ g (-x)
  have hg_neg_diff : Differentiable ℝ g_neg := hg_diff.comp differentiable_neg
  have hg_neg_der : deriv g_neg = fun x ↦ -deriv g (-x) := funext fun x ↦ by
    have hd : deriv (g ∘ Neg.neg) x = deriv g (-x) * -1 :=
      ((hg_diff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv
    change deriv (g ∘ Neg.neg) x = -deriv g (-x)
    linarith
  have hg_neg_int : Integrable g_neg volume := hg_int.comp_neg
  have hg_neg'_int : Integrable (deriv g_neg) volume := by
    rw [hg_neg_der]; exact hg'_int.comp_neg.neg
  have hbot0 := tendsto_atTop_zero_of_integrable_deriv hg_neg_diff hg_neg_int hg_neg'_int
  have hbot : Tendsto g atBot (𝓝 0) := by
    have hc := hbot0.comp tendsto_neg_atBot_atTop
    simpa [g_neg, Function.comp_def] using hc
  simpa using integral_of_hasDerivAt_of_tendsto (fun x ↦ (hg_diff x).hasDerivAt)
    hg'_int hbot htop

private lemma locationMeasure_eq_map_add {f : ℝ → ℝ} (hf_meas : Measurable f) (θ : ℝ) :
    locationMeasure f θ = (locationMeasure f 0).map (fun x ↦ x + θ) := by
  ext s hs
  have hmeas_add : Measurable (fun x : ℝ ↦ x + θ) := measurable_id.add_const θ
  have hm_sub : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - θ))) :=
    (hf_meas.comp (measurable_id.sub_const θ)).ennreal_ofReal
  rw [locationMeasure_def, withDensity_apply' _ s,
    Measure.map_apply hmeas_add hs,
    locationMeasure_def, withDensity_apply' _ ((fun x ↦ x + θ) ⁻¹' s)]
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + θ) volume volume :=
    measurePreserving_add_right volume θ
  rw [← hmp.setLIntegral_comp_preimage (f := fun x ↦ ENNReal.ofReal (f (x - θ))) hs hm_sub]
  simp

private lemma measurable_locationMeasure {f : ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (locationMeasure f) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hrew : (fun ϑ : ℝ ↦ locationMeasure f ϑ s) =
      fun ϑ : ℝ ↦ ∫⁻ x in s, ENNReal.ofReal (f (x - ϑ)) := by
    ext ϑ; rw [locationMeasure_def, withDensity_apply _ hs]
  rw [hrew]
  refine Measurable.lintegral_prod_right' (ν := volume.restrict s)
    (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (p.2 - p.1))) ?_
  exact (hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal

private lemma isProbabilityMeasure_locationMeasure {f : ℝ → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_mass : ∫ x, f x = 1) (θ : ℝ) :
    IsProbabilityMeasure (locationMeasure f θ) := by
  have hf_int : Integrable f volume := by
    by_contra hni; rw [integral_undef hni] at hf_mass; exact zero_ne_one hf_mass
  refine ⟨?_⟩
  rw [locationMeasure_def, withDensity_apply' _ Set.univ, setLIntegral_univ]
  have hmp := (measurePreserving_sub_right volume θ).lintegral_comp_emb
    (MeasurableEquiv.subRight θ).measurableEmbedding (fun x ↦ ENNReal.ofReal (f x))
  change ∫⁻ x, ENNReal.ofReal (f (x - θ)) = ∫⁻ x, ENNReal.ofReal (f x) at hmp
  rw [hmp, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x ↦ (hf_pos x).le)]
  simp [hf_mass]

private lemma klDiv_locationMeasure_add_const {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (hf_mass : ∫ x, f x = 1) (θ h : ℝ) :
    klDiv (locationMeasure f θ) (locationMeasure f (θ + h)) =
      klDiv (locationMeasure f 0) (locationMeasure f h) := by
  have he1 : locationMeasure f θ = (locationMeasure f 0).map (MeasurableEquiv.addRight θ) :=
    locationMeasure_eq_map_add hf_meas θ
  have he2 : locationMeasure f (θ + h) =
      (locationMeasure f h).map (MeasurableEquiv.addRight θ) := by
    have hmeas_h : Measurable (fun x : ℝ ↦ x + h) := measurable_id.add_const h
    rw [locationMeasure_eq_map_add hf_meas (θ + h), locationMeasure_eq_map_add hf_meas h,
      Measure.map_map (MeasurableEquiv.addRight θ).measurable hmeas_h]
    congr 1; ext x; simp [MeasurableEquiv.coe_addRight, add_comm, add_left_comm]
  have : IsProbabilityMeasure (locationMeasure f 0) :=
    isProbabilityMeasure_locationMeasure hf_pos hf_mass 0
  have : IsProbabilityMeasure (locationMeasure f h) :=
    isProbabilityMeasure_locationMeasure hf_pos hf_mass h
  rw [he1, he2, klDiv_map_measurableEquiv_loc]

private lemma volume_absolutelyContinuous_locationMeasure {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) (h : ℝ) :
    volume ≪ locationMeasure f h := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - h))) :=
    (hf_meas.comp (measurable_id.sub_const h)).ennreal_ofReal
  rw [locationMeasure_def, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' (μ := volume) hs hm.aemeasurable] at hs0
  have h1 : volume s = ∫⁻ x, s.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator hs]; simp
  rw [h1, lintegral_eq_zero_iff (measurable_const.indicator hs)]
  filter_upwards [hs0] with x hx
  by_cases hxs : x ∈ s
  · exact absurd (hx hxs) (by simp [hf_pos (x - h)])
  · simp [hxs]

private lemma klDiv_locationMeasure_zero_ne_top {f : ℝ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_mass : ∫ x, f x = 1)
    (hf'_int : Integrable (deriv f) volume)
    {r₀ : ℝ} {G : ℝ → ℝ}
    (hG_int : Integrable (fun y ↦ f y * G y) volume)
    (hG_bound : ∀ y u : ℝ, |u| ≤ r₀ →
      |deriv (deriv (fun x ↦ Real.log (f x))) (y - u)| ≤ G y)
    {h : ℝ} (hh_le : |h| ≤ r₀) :
    klDiv (locationMeasure f 0) (locationMeasure f h) ≠ ∞ := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  let ℓ : ℝ → ℝ := fun x ↦ Real.log (f x)
  have hℓ_c2 : ContDiff ℝ 2 ℓ := hf_c2.log fun x ↦ (hf_pos x).ne'
  have hℓ_diff : Differentiable ℝ ℓ := hℓ_c2.differentiable (by norm_num)
  have hℓ'_diff : Differentiable ℝ (deriv ℓ) := hℓ_c2.differentiable_deriv_two
  have hℓ''_cont : Continuous (deriv (deriv ℓ)) :=
    (hℓ_c2.deriv' (n := 1)).continuous_deriv_one
  have hℓ'_eq : ∀ x : ℝ, deriv ℓ x = deriv f x / f x := fun x ↦
    ((hf_diff x).hasDerivAt.log (hf_pos x).ne').deriv
  let rem : ℝ → ℝ → ℝ := fun s y ↦ ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv ℓ) (y - t * s)
  have htaylor : ∀ y : ℝ, ℓ y - ℓ (y - h) = h * deriv ℓ y - h ^ 2 * rem h y := by
    intro y
    let ψ : ℝ → ℝ := fun t ↦ ℓ (y - t * h) - (1 - t) * h * deriv ℓ (y - t * h)
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ψ (h ^ 2 * ((1 - t) * deriv (deriv ℓ) (y - t * h))) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ ↦ y - s * h) (-h) t := by
        simpa using ((hasDerivAt_id t).mul_const h).const_sub y
      have h1 : HasDerivAt (fun s : ℝ ↦ ℓ (y - s * h)) (deriv ℓ (y - t * h) * (-h)) t := by
        change HasDerivAt (ℓ ∘ fun s : ℝ ↦ y - s * h) (deriv ℓ (y - t * h) * (-h)) t
        exact (hℓ_diff (y - t * h)).hasDerivAt.comp t harg
      have h2a : HasDerivAt (fun s : ℝ ↦ (1 - s) * h) (-h) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).mul_const h
      have h2b : HasDerivAt (fun s : ℝ ↦ deriv ℓ (y - s * h))
          (deriv (deriv ℓ) (y - t * h) * (-h)) t := by
        change HasDerivAt ((deriv ℓ) ∘ fun s : ℝ ↦ y - s * h)
          (deriv (deriv ℓ) (y - t * h) * (-h)) t
        exact (hℓ'_diff (y - t * h)).hasDerivAt.comp t harg
      convert h1.sub (h2a.mul h2b) using 1; ring
    have hint_ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) hψ_deriv
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        (hℓ''_cont.comp (continuous_const.sub (continuous_id.mul
          continuous_const))))).intervalIntegrable (a := 0) (b := 1))
    rw [intervalIntegral.integral_const_mul] at hint_ψ
    dsimp [rem, ψ] at hint_ψ ⊢
    simp only [zero_mul, sub_zero, one_mul, sub_self] at hint_ψ
    linarith
  have hrem_bound : ∀ y : ℝ, |rem h y| ≤ (1 / 2 : ℝ) * G y := by
    intro y
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * deriv (deriv ℓ) (y - t * h)) :=
      (continuous_const.sub continuous_id).mul
        (hℓ''_cont.comp (continuous_const.sub (continuous_id.mul continuous_const)))
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
      (f := fun t : ℝ ↦ (1 - t) * deriv (deriv ℓ) (y - t * h))
    have h2 : ∫ t in (0 : ℝ)..1, |(1 - t) * deriv (deriv ℓ) (y - t * h)| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * G y := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.abs.intervalIntegrable (μ := volume) 0 1)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1) fun t ht ↦ ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hth : |t * h| ≤ r₀ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg h, ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (hG_bound y (t * h) hth) (sub_nonneg.mpr ht.2)
    have h3 : ∫ t in (0 : ℝ)..1, (1 - t) * G y = (1 / 2 : ℝ) * G y := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
          (intervalIntegrable_const (μ := volume) (a := 0) (b := 1))
          (continuous_id.intervalIntegrable (μ := volume) 0 1)]
      simp; norm_num
    exact h1.trans (h2.trans_eq h3)
  have : IsProbabilityMeasure (locationMeasure f 0) :=
    isProbabilityMeasure_locationMeasure hf_pos hf_mass 0
  have : IsProbabilityMeasure (locationMeasure f h) :=
    isProbabilityMeasure_locationMeasure hf_pos hf_mass h
  have hac0 : locationMeasure f 0 ≪ volume := withDensity_absolutelyContinuous volume _
  have hach : volume ≪ locationMeasure f h :=
    volume_absolutelyContinuous_locationMeasure hf_diff.continuous.measurable hf_pos h
  have hac : locationMeasure f 0 ≪ locationMeasure f h := hac0.trans hach
  have hllr_ae : llr (locationMeasure f 0) (locationMeasure f h) =ᵐ[volume]
      fun y ↦ ℓ y - ℓ (y - h) := by
    have hdiv := hach.ae_le (Measure.rnDeriv_eq_div hac0
      (withDensity_absolutelyContinuous volume _))
    have hmh : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - h))) :=
      (hf_diff.continuous.measurable.comp (measurable_id.sub_const h)).ennreal_ofReal
    have hrn0 := Measure.rnDeriv_withDensity volume (hf_diff.continuous.measurable.ennreal_ofReal)
    have hrnh := Measure.rnDeriv_withDensity volume hmh
    filter_upwards [hdiv, hrn0, hrnh] with y hdy h0y hhy
    simp only [llr, locationMeasure_def, sub_zero] at hdy ⊢
    rw [hdy, h0y, hhy, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hf_pos y).le, ENNReal.toReal_ofReal (hf_pos (y - h)).le,
      Real.log_div (hf_pos y).ne' (hf_pos (y - h)).ne']
  have hint_diff : Integrable (fun y ↦ f y * (ℓ y - ℓ (y - h))) volume := by
    have hrem_meas : Measurable (rem h) := by
      have hcont_rem : Continuous (rem h) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
      exact hcont_rem.measurable
    have hint_rem : Integrable (fun y ↦ f y * rem h y) volume :=
      (hG_int.const_mul (1 / 2 : ℝ)).mono'
        (hf_diff.continuous.measurable.mul hrem_meas).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos y)]
          calc f y * |rem h y| ≤ f y * ((1 / 2 : ℝ) * G y) :=
                mul_le_mul_of_nonneg_left (hrem_bound y) (hf_pos y).le
            _ = (1 / 2 : ℝ) * (f y * G y) := by ring)
    have hrew : (fun y ↦ f y * (ℓ y - ℓ (y - h))) =
        fun y ↦ h * deriv f y - h ^ 2 * (f y * rem h y) := funext fun y ↦ by
      rw [htaylor y, hℓ'_eq y]
      have hf0 : f y ≠ 0 := (hf_pos y).ne'
      field_simp [hf0]
    rw [hrew]
    exact (hf'_int.const_mul h).sub (hint_rem.const_mul (h ^ 2))
  have hm0 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - 0))) :=
    (hf_diff.continuous.measurable.comp (measurable_id.sub_const 0)).ennreal_ofReal
  have hint_llr : Integrable (llr (locationMeasure f 0) (locationMeasure f h))
      (locationMeasure f 0) := by
    rw [integrable_congr (hac0.ae_le hllr_ae), locationMeasure_def,
      integrable_withDensity_iff_integrable_smul' hm0 (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_diff.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [sub_zero, smul_eq_mul, ENNReal.toReal_ofReal (hf_pos y).le]
  exact klDiv_ne_top_iff.mpr ⟨hac, hint_llr⟩

/-- **Lemma 5**: for a smooth positive probability density `f`
on `ℝ` with integrable first and second derivatives, finite Fisher information, and locally
uniformly integrable `(log f)''` under `f(y) dy`, the KL divergence of the location family
`locationMeasure f θ` satisfies `h⁻² klDiv (P_θ) (P_{θ + h}) → (1 / 2) J(P_θ)` as `h → 0`. -/
theorem location_kl_quadratic_expansion {f : ℝ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_mass : ∫ x, f x = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hf''_int : Integrable (deriv (deriv f)) volume)
    (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hdom : ∃ r₀ > 0, ∃ G : ℝ → ℝ, Integrable (fun y ↦ f y * G y) volume ∧
      ∀ y u : ℝ, |u| ≤ r₀ →
        |deriv (deriv (fun x ↦ Real.log (f x))) (y - u)| ≤ G y)
    (θ : ℝ) :
    Tendsto
      (fun h : ℝ ↦ (h⁻¹ ^ 2) * (klDiv (locationMeasure f θ) (locationMeasure f (θ + h))).toReal)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) * (locationFisherInfo (locationMeasure f θ)).toReal)) := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := hf_c2.differentiable_deriv_two
  have hf_int : Integrable f volume := by
    by_contra hni; rw [integral_undef hni] at hf_mass; exact zero_ne_one hf_mass
  have hJ_eq : (locationFisherInfo (locationMeasure f θ)).toReal = ∫ y, (deriv f y) ^ 2 / f y := by
    rw [locationMeasure_eq_map_add hf_diff.continuous.measurable θ,
      locationFisherInfo_map_add_const,
      show locationMeasure f 0 = volume.withDensity fun x ↦ ENNReal.ofReal (f x) by
        ext s hs; simp [locationMeasure_def],
      locationFisherInfo_withDensity_of_differentiable hf_diff (fun x ↦ (hf_pos x).le)
        hf_mass hf'_int hJ_int,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hf_pos x).le)]
  rw [hJ_eq]
  simp_rw [klDiv_locationMeasure_add_const hf_diff.continuous.measurable hf_pos hf_mass θ]
  let ℓ : ℝ → ℝ := fun x ↦ Real.log (f x)
  have hℓ_c2 : ContDiff ℝ 2 ℓ := hf_c2.log fun x ↦ (hf_pos x).ne'
  have hℓ_diff : Differentiable ℝ ℓ := hℓ_c2.differentiable (by norm_num)
  have hℓ'_diff : Differentiable ℝ (deriv ℓ) := hℓ_c2.differentiable_deriv_two
  have hℓ''_cont : Continuous (deriv (deriv ℓ)) :=
    (hℓ_c2.deriv' (n := 1)).continuous_deriv_one
  have hℓ'_eq : ∀ x : ℝ, deriv ℓ x = deriv f x / f x := fun x ↦
    ((hf_diff x).hasDerivAt.log (hf_pos x).ne').deriv
  have hℓ''_eq : ∀ x : ℝ, deriv (deriv ℓ) x =
      (deriv (deriv f) x * f x - (deriv f x) ^ 2) / (f x) ^ 2 := fun x ↦ by
    have hd : HasDerivAt (fun z ↦ deriv f z / f z)
        ((deriv (deriv f) x * f x - deriv f x * deriv f x) / (f x) ^ 2) x :=
      (hf'_diff x).hasDerivAt.div (hf_diff x).hasDerivAt (hf_pos x).ne'
    have hfun : deriv ℓ = fun z ↦ deriv f z / f z := funext hℓ'_eq
    rw [hfun, hd.deriv]; ring
  let rem : ℝ → ℝ → ℝ := fun h y ↦ ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv ℓ) (y - t * h)
  have htaylor : ∀ y h : ℝ, ℓ y - ℓ (y - h) = h * deriv ℓ y - h ^ 2 * rem h y := by
    intro y h
    let ψ : ℝ → ℝ := fun t ↦ ℓ (y - t * h) - (1 - t) * h * deriv ℓ (y - t * h)
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ψ (h ^ 2 * ((1 - t) * deriv (deriv ℓ) (y - t * h))) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ ↦ y - s * h) (-h) t := by
        simpa using ((hasDerivAt_id t).mul_const h).const_sub y
      have h1 : HasDerivAt (fun s : ℝ ↦ ℓ (y - s * h)) (deriv ℓ (y - t * h) * (-h)) t := by
        change HasDerivAt (ℓ ∘ fun s : ℝ ↦ y - s * h) (deriv ℓ (y - t * h) * (-h)) t
        exact (hℓ_diff (y - t * h)).hasDerivAt.comp t harg
      have h2a : HasDerivAt (fun s : ℝ ↦ (1 - s) * h) (-h) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).mul_const h
      have h2b : HasDerivAt (fun s : ℝ ↦ deriv ℓ (y - s * h))
          (deriv (deriv ℓ) (y - t * h) * (-h)) t := by
        change HasDerivAt ((deriv ℓ) ∘ fun s : ℝ ↦ y - s * h)
          (deriv (deriv ℓ) (y - t * h) * (-h)) t
        exact (hℓ'_diff (y - t * h)).hasDerivAt.comp t harg
      convert h1.sub (h2a.mul h2b) using 1; ring
    have hint_ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) hψ_deriv
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        (hℓ''_cont.comp (continuous_const.sub (continuous_id.mul
          continuous_const))))).intervalIntegrable (a := 0) (b := 1))
    rw [intervalIntegral.integral_const_mul] at hint_ψ
    dsimp [rem, ψ] at hint_ψ ⊢
    simp only [zero_mul, sub_zero, one_mul, sub_self] at hint_ψ
    linarith
  obtain ⟨r₀, hr₀, G, hG_int, hG_bound⟩ := hdom
  have hrem_bound : ∀ (h y : ℝ), |h| ≤ r₀ → |rem h y| ≤ (1 / 2 : ℝ) * G y := by
    intro h y hh
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * deriv (deriv ℓ) (y - t * h)) :=
      (continuous_const.sub continuous_id).mul
        (hℓ''_cont.comp (continuous_const.sub (continuous_id.mul continuous_const)))
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
      (f := fun t : ℝ ↦ (1 - t) * deriv (deriv ℓ) (y - t * h))
    have h2 : ∫ t in (0 : ℝ)..1, |(1 - t) * deriv (deriv ℓ) (y - t * h)| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) * G y := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.abs.intervalIntegrable (μ := volume) 0 1)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1) fun t ht ↦ ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hth : |t * h| ≤ r₀ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg h, ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (hG_bound y (t * h) hth) (sub_nonneg.mpr ht.2)
    have h3 : ∫ t in (0 : ℝ)..1, (1 - t) * G y = (1 / 2 : ℝ) * G y := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
          (intervalIntegrable_const (μ := volume) (a := 0) (b := 1))
          (continuous_id.intervalIntegrable (μ := volume) 0 1)]
      simp; norm_num
    exact h1.trans (h2.trans_eq h3)
  have hkl_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      (h⁻¹ ^ 2) * (klDiv (locationMeasure f 0) (locationMeasure f h)).toReal =
        -(∫ y, f y * rem h y) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₀),
      self_mem_nhdsWithin] with h hh hh_ne
    have hh_le : |h| ≤ r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le
    have hh0 : h ≠ 0 := hh_ne
    have : IsProbabilityMeasure (locationMeasure f 0) :=
      isProbabilityMeasure_locationMeasure hf_pos hf_mass 0
    have : IsProbabilityMeasure (locationMeasure f h) :=
      isProbabilityMeasure_locationMeasure hf_pos hf_mass h
    have hac0 : locationMeasure f 0 ≪ volume := withDensity_absolutelyContinuous volume _
    have hach : volume ≪ locationMeasure f h :=
      volume_absolutelyContinuous_locationMeasure hf_diff.continuous.measurable hf_pos h
    have hac : locationMeasure f 0 ≪ locationMeasure f h := hac0.trans hach
    have hllr_ae : llr (locationMeasure f 0) (locationMeasure f h) =ᵐ[volume]
        fun y ↦ ℓ y - ℓ (y - h) := by
      have hdiv := hach.ae_le (Measure.rnDeriv_eq_div hac0
        (withDensity_absolutelyContinuous volume _))
      have hmh : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - h))) :=
        (hf_diff.continuous.measurable.comp (measurable_id.sub_const h)).ennreal_ofReal
      have hrn0 := Measure.rnDeriv_withDensity volume (hf_diff.continuous.measurable.ennreal_ofReal)
      have hrnh := Measure.rnDeriv_withDensity volume hmh
      filter_upwards [hdiv, hrn0, hrnh] with y hdy h0y hhy
      simp only [llr, locationMeasure_def, sub_zero] at hdy ⊢
      rw [hdy, h0y, hhy, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hf_pos y).le, ENNReal.toReal_ofReal (hf_pos (y - h)).le,
        Real.log_div (hf_pos y).ne' (hf_pos (y - h)).ne']
    have hint_diff : Integrable (fun y ↦ f y * (ℓ y - ℓ (y - h))) volume := by
      have hrem_meas : Measurable (rem h) := by
        have hcont_rem : Continuous (rem h) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop) 0 1
        exact hcont_rem.measurable
      have hint_rem : Integrable (fun y ↦ f y * rem h y) volume :=
        (hG_int.const_mul (1 / 2 : ℝ)).mono'
          (hf_diff.continuous.measurable.mul hrem_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos y)]
            calc f y * |rem h y| ≤ f y * ((1 / 2 : ℝ) * G y) :=
                  mul_le_mul_of_nonneg_left (hrem_bound h y hh_le) (hf_pos y).le
              _ = (1 / 2 : ℝ) * (f y * G y) := by ring)
      have hrew : (fun y ↦ f y * (ℓ y - ℓ (y - h))) =
          fun y ↦ h * deriv f y - h ^ 2 * (f y * rem h y) := funext fun y ↦ by
        rw [htaylor y h, hℓ'_eq y]
        have hf0 : f y ≠ 0 := (hf_pos y).ne'
        field_simp [hf0]
      rw [hrew]
      exact (hf'_int.const_mul h).sub (hint_rem.const_mul (h ^ 2))
    have hm0 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - 0))) :=
      (hf_diff.continuous.measurable.comp (measurable_id.sub_const 0)).ennreal_ofReal
    have hint_llr : Integrable (llr (locationMeasure f 0) (locationMeasure f h))
        (locationMeasure f 0) := by
      rw [integrable_congr (hac0.ae_le hllr_ae), locationMeasure_def,
        integrable_withDensity_iff_integrable_smul' hm0
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hint_diff.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [sub_zero, smul_eq_mul, ENNReal.toReal_ofReal (hf_pos y).le]
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae (hac0.ae_le hllr_ae),
      locationMeasure_def, integral_withDensity_eq_integral_toReal_smul hm0
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr_int : ∫ y, (ENNReal.ofReal (f (y - 0))).toReal • (ℓ y - ℓ (y - h)) =
        ∫ y, (h * deriv f y - h ^ 2 * (f y * rem h y)) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [sub_zero, smul_eq_mul, ENNReal.toReal_ofReal (hf_pos y).le, htaylor y h, hℓ'_eq y]
      have hf0 : f y ≠ 0 := (hf_pos y).ne'
      field_simp [hf0]
    have hrem_int : Integrable (fun y ↦ f y * rem h y) volume := by
      have hcont_rem : Continuous (rem h) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
      exact (hG_int.const_mul (1 / 2 : ℝ)).mono'
        (hf_diff.continuous.measurable.mul hcont_rem.measurable).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos y)]
          calc f y * |rem h y| ≤ f y * ((1 / 2 : ℝ) * G y) :=
                mul_le_mul_of_nonneg_left (hrem_bound h y hh_le) (hf_pos y).le
            _ = (1 / 2 : ℝ) * (f y * G y) := by ring)
    rw [hcongr_int, integral_sub (hf'_int.const_mul h) (hrem_int.const_mul (h ^ 2)),
      integral_const_mul, integral_const_mul,
      integral_deriv_eq_zero_of_integrable hf_diff hf_int hf'_int, mul_zero, zero_sub]
    field_simp [hh0]
  have hlim_rem : Tendsto (fun h : ℝ ↦ -(∫ y, f y * rem h y)) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ y, (deriv f y) ^ 2 / f y)) := by
    have hlim_int : Tendsto (fun h : ℝ ↦ ∫ y, f y * rem h y) (𝓝[≠] 0)
        (𝓝 (∫ y, f y * ((1 / 2 : ℝ) * deriv (deriv ℓ) y))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (1 / 2 : ℝ) * (f y * G y))
        (Eventually.of_forall fun h ↦ by
          have hcont_rem : Continuous (rem h) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (by fun_prop) 0 1
          exact (hf_diff.continuous.measurable.mul hcont_rem.measurable).aestronglyMeasurable)
        ?_ (hG_int.const_mul (1 / 2 : ℝ)) (ae_of_all _ fun y ↦ ?_)
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₀)] with h hh
        have hh_le : |h| ≤ r₀ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le
        refine ae_of_all _ fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos y)]
        calc f y * |rem h y| ≤ f y * ((1 / 2 : ℝ) * G y) :=
              mul_le_mul_of_nonneg_left (hrem_bound h y hh_le) (hf_pos y).le
          _ = (1 / 2 : ℝ) * (f y * G y) := by ring
      · have hcont0 : Continuous (fun h : ℝ ↦ f y * rem h y) := by
          refine continuous_const.mul ?_
          have h2 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) * deriv (deriv ℓ) (y - p.2 * p.1)) :=
            by fun_prop
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
        have h0_val : f y * rem 0 y = f y * ((1 / 2 : ℝ) * deriv (deriv ℓ) y) := by
          dsimp [rem]
          simp only [mul_zero, sub_zero, intervalIntegral.integral_mul_const]
          rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
            (intervalIntegrable_const (μ := volume) (a := 0) (b := 1))
            (continuous_id.intervalIntegrable (μ := volume) 0 1)]
          simp; norm_num
        rw [← h0_val]
        exact hcont0.continuousWithinAt
    have h_ident : ∫ y, f y * ((1 / 2 : ℝ) * deriv (deriv ℓ) y) =
        -((1 / 2 : ℝ) * ∫ y, (deriv f y) ^ 2 / f y) := by
      have hpt : (fun y ↦ f y * ((1 / 2 : ℝ) * deriv (deriv ℓ) y)) =
          fun y ↦ (1 / 2 : ℝ) * deriv (deriv f) y - (1 / 2 : ℝ) * ((deriv f y) ^ 2 / f y) :=
        funext fun y ↦ by
          rw [hℓ''_eq y]
          have hf0 : f y ≠ 0 := (hf_pos y).ne'
          field_simp [hf0]
      rw [hpt, integral_sub (hf''_int.const_mul (1 / 2 : ℝ)) (hJ_int.const_mul (1 / 2 : ℝ)),
        integral_const_mul, integral_const_mul,
        integral_deriv_eq_zero_of_integrable hf'_diff hf'_int hf''_int, mul_zero, zero_sub]
    convert hlim_int.neg using 2
    rw [h_ident]
    ring
  exact hlim_rem.congr' (hkl_eq.mono fun _ h ↦ h.symm)

/-- **Section 4.1 Regular Location Example (`sections/location-models-example.tex:27-34`)**:
for a location family `{P_ϑ}` with local quadratic KL bound `(1 / 2) I_f (θ₁ - θ₂)^2` on
`[θ₀, θ₀ + r]`, every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 / 6) √((1 - α) log log n / (I_f * n))` infinitely often. -/
theorem regular_location_lower_bound {P : ℝ → Measure ℝ} {θ_fn : Measure ℝ → ℝ}
    {model : Set (Measure ℝ)} {Θ : Set ℝ} {θ₀ r I_f α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, P ϑ ∈ model)
    (hP_prob : ∀ ϑ ∈ Θ, IsProbabilityMeasure (P ϑ))
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (P ϑ) = ϑ)
    (hP_meas : Measurable P)
    (hI : 0 < I_f)
    (hα1 : α < 1)
    (hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (P θ₁) (P θ₂) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * I_f * (θ₁ - θ₂) ^ 2))
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) * Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / (I_f * (n : ℝ))) ≤ t n := by
  have hM : 0 < (1 / 2 : ℝ) * I_f := by positivity
  refine (cantor_recipe_lower_bound hsub hr hP_mem hP_prob hθ_id hP_meas hM hα1 hkl hest).mono ?_
  intro n hn
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
  have hsq1 : Real.sqrt ((1 - α) / I_f) ^ 2 = (1 - α) / I_f :=
    Real.sq_sqrt (by positivity)
  refine le_trans ?_ hn
  rw [show (1 - α) * Real.log (Real.log (n : ℝ)) / (I_f * (n : ℝ)) =
      ((1 - α) / I_f) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) by ring,
    Real.sqrt_mul (by positivity), ← mul_assoc]
  exact mul_sqrt_log_log_le_of_sq_le hM hα1 (by
    rw [mul_pow, hsq1]; field_simp [hI.ne']; norm_num)

/-- **Section 4.1 Smooth Location Density Lower Bound**: combining Lemma 5 with Proposition 2,
any smooth positive probability density `f` satisfying the regularity hypotheses of
`location_kl_quadratic_expansion` with positive Fisher information
`I_f = (locationFisherInfo (locationMeasure f θ₀)).toReal > 0` yields a local quadratic KL bound
on `[θ₀, θ₀ + r]` (`r > 0`) and hence forces every `(α, t)` time-uniform estimator to satisfy
`t n ≥ (1 / 6) √((1 - α) log log n / (2 * I_f * n))` infinitely often. -/
theorem smooth_location_lower_bound {f : ℝ → ℝ}
    {θ_fn : Measure ℝ → ℝ} {model : Set (Measure ℝ)} {Θ : Set ℝ} {θ₀ α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_mass : ∫ x, f x = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hf''_int : Integrable (deriv (deriv f)) volume)
    (hJ_int : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume)
    (hdom : ∃ r₀ > 0, ∃ G : ℝ → ℝ, Integrable (fun y ↦ f y * G y) volume ∧
      ∀ y u : ℝ, |u| ≤ r₀ →
        |deriv (deriv (fun x ↦ Real.log (f x))) (y - u)| ≤ G y)
    (hI : 0 < (locationFisherInfo (locationMeasure f θ₀)).toReal)
    (hθ₀ : Θ ∈ 𝓝 θ₀)
    (hP_mem : ∀ ϑ ∈ Θ, locationMeasure f ϑ ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (locationMeasure f ϑ) = ϑ)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 6 : ℝ) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) /
          (2 * (locationFisherInfo (locationMeasure f θ₀)).toReal * (n : ℝ))) ≤ t n := by
  set I_f : ℝ := (locationFisherInfo (locationMeasure f θ₀)).toReal
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  have hlim := location_kl_quadratic_expansion hf_c2 hf_pos hf_mass hf'_int hf''_int hJ_int hdom θ₀
  have hev := hlim.eventually (Iio_mem_nhds (by linarith : (1 / 2 : ℝ) * I_f < I_f))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := hev
  rw [Metric.mem_nhds_iff] at hθ₀
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := hθ₀
  obtain ⟨r₀, hr₀, G, hG_int, hG_bound⟩ := hdom
  let r : ℝ := min (min r₁ r₂) r₀ / 2
  have hr : 0 < r := by positivity
  have hr_lt_r₁ : r < r₁ := by
    have : min (min r₁ r₂) r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hr_lt_r₂ : r < r₂ := by
    have : min (min r₁ r₂) r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [r]; linarith
  have hr_le_r₀ : r ≤ r₀ := by
    have : min (min r₁ r₂) r₀ ≤ r₀ := min_le_right _ _
    dsimp [r]; linarith
  have hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ := fun ϑ hϑ ↦ hr₂_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hϑ.1)]
    linarith [hϑ.2])
  have hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (locationMeasure f θ₁) (locationMeasure f θ₂) ≤
        ENNReal.ofReal (I_f * (θ₁ - θ₂) ^ 2) := by
    intro θ₁ hθ₁ θ₂ hθ₂
    let h : ℝ := θ₂ - θ₁
    have hh_abs : |h| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hshift : klDiv (locationMeasure f θ₁) (locationMeasure f θ₂) =
        klDiv (locationMeasure f 0) (locationMeasure f h) := by
      rw [show θ₂ = θ₁ + h by dsimp [h]; ring]
      exact klDiv_locationMeasure_add_const hf_c2.continuous.measurable hf_pos hf_mass θ₁ h
    by_cases hh0 : h = 0
    · have hθ_eq : θ₁ = θ₂ := by dsimp [h] at hh0; linarith
      have : IsProbabilityMeasure (locationMeasure f θ₂) :=
        isProbabilityMeasure_locationMeasure hf_pos hf_mass θ₂
      rw [hθ_eq, klDiv_self]; simp
    · have hball : h ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact lt_of_le_of_lt hh_abs hr_lt_r₁
      have hratio := hr₁_bound hball hh0
      rw [klDiv_locationMeasure_add_const hf_c2.continuous.measurable hf_pos hf_mass θ₀ h] at hratio
      have htoReal_le : (klDiv (locationMeasure f 0) (locationMeasure f h)).toReal ≤
          I_f * (θ₁ - θ₂) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hratio.le (sq_nonneg h)
        have hcancel : h ^ 2 * (h⁻¹ ^ 2 *
            (klDiv (locationMeasure f 0) (locationMeasure f h)).toReal) =
            (klDiv (locationMeasure f 0) (locationMeasure f h)).toReal := by
          field_simp [hh0]
        rw [hcancel] at hmul
        calc (klDiv (locationMeasure f 0) (locationMeasure f h)).toReal
            ≤ h ^ 2 * I_f := hmul
          _ = I_f * (θ₁ - θ₂) ^ 2 := by dsimp [h]; ring
      have hne_top : klDiv (locationMeasure f 0) (locationMeasure f h) ≠ ∞ :=
        klDiv_locationMeasure_zero_ne_top hf_c2 hf_pos hf_mass hf'_int hG_int hG_bound
          (hh_abs.trans hr_le_r₀)
      rw [hshift, ← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal htoReal_le
  exact cantor_recipe_lower_bound_sharp hsub hr hP_mem
    (fun ϑ _ ↦ isProbabilityMeasure_locationMeasure hf_pos hf_mass ϑ)
    hθ_id (measurable_locationMeasure hf_meas) hI hα1 hkl hest

private lemma measurable_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (fun ϑ : ℝ ↦ gaussianReal ϑ v) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hrew : (fun ϑ : ℝ ↦ gaussianReal ϑ v s) = fun ϑ : ℝ ↦ ∫⁻ x in s, gaussianPDF ϑ v x := by
    ext ϑ; rw [gaussianReal_of_var_ne_zero ϑ hv, withDensity_apply _ hs]
  rw [hrew]
  refine Measurable.lintegral_prod_right' (ν := volume.restrict s)
    (f := fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2) ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 v p.2) := by
    unfold gaussianPDFReal; fun_prop
  exact hcont.measurable.ennreal_ofReal

/-- **Example 1 (`\label{ex:normal-loc}`, `sections/location-models-example.tex:98-107`)**:
for the Gaussian location family `P ϑ = gaussianReal ϑ v` (`v ≠ 0`, `σ = √v`), every `(α, t)`
time-uniform estimator satisfies `t n ≥ (√v / 6) √((1 - α) log log n / n)` infinitely often. -/
theorem gaussian_location_lower_bound {v : ℝ≥0} (hv : v ≠ 0)
    {θ_fn : Measure ℝ → ℝ} {model : Set (Measure ℝ)} {Θ : Set ℝ} {θ₀ r α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, gaussianReal ϑ v ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (gaussianReal ϑ v) = ϑ)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt (v : ℝ) / 6) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hM : 0 < 1 / (2 * (v : ℝ)) := by positivity
  have hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (gaussianReal θ₁ v) (gaussianReal θ₂ v) ≤
        ENNReal.ofReal ((1 / (2 * (v : ℝ))) * (θ₁ - θ₂) ^ 2) := fun θ₁ _ θ₂ _ ↦ by
    rw [klDiv_gaussianReal_same_var θ₁ θ₂ hv]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  refine (cantor_recipe_lower_bound hsub hr hP_mem (fun _ _ ↦ inferInstance) hθ_id
    (measurable_gaussianReal_loc hv) hM hα1 hkl hest).mono ?_
  intro n hn
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
  refine le_trans ?_ hn
  rw [show (1 - α) * Real.log (Real.log (n : ℝ)) / (n : ℝ) =
      (1 - α) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) by ring,
    Real.sqrt_mul h1α, ← mul_assoc]
  exact mul_sqrt_log_log_le_of_sq_le hM hα1 (by
    rw [mul_pow, div_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt h1α]
    field_simp [hv_pos.ne']; norm_num)

private lemma measurable_cauchyMeasure_loc {γ : ℝ≥0} (hγ : γ ≠ 0) :
    Measurable (fun ϑ : ℝ ↦ cauchyMeasure ϑ γ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hrew : (fun ϑ : ℝ ↦ cauchyMeasure ϑ γ s) = fun ϑ : ℝ ↦ ∫⁻ x in s, cauchyPDF ϑ γ x := by
    ext ϑ; rw [cauchyMeasure_of_scale_ne_zero ϑ hγ, withDensity_apply _ hs]
  rw [hrew]
  refine Measurable.lintegral_prod_right' (ν := volume.restrict s)
    (f := fun p : ℝ × ℝ ↦ cauchyPDF p.1 γ p.2) ?_
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ cauchyPDFReal p.1 γ p.2) := by
    unfold cauchyPDFReal
    exact Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
  exact hcont.measurable.ennreal_ofReal

/-- **Example 2 (`\label{ex:cauchy-loc}`, `sections/location-models-example.tex:109-124`)**:
for the Cauchy location family `P ϑ = cauchyMeasure ϑ γ` (`γ ≠ 0`), every `(α, t)` time-uniform
estimator satisfies `t n ≥ (γ / 3) √((1 - α) log log n / (2 n))` infinitely often. -/
theorem cauchy_location_lower_bound {γ : ℝ≥0} (hγ : γ ≠ 0)
    {θ_fn : Measure ℝ → ℝ} {model : Set (Measure ℝ)} {Θ : Set ℝ} {θ₀ r α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hsub : Set.Icc θ₀ (θ₀ + r) ⊆ Θ)
    (hr : 0 < r)
    (hP_mem : ∀ ϑ ∈ Θ, cauchyMeasure ϑ γ ∈ model)
    (hθ_id : ∀ ϑ ∈ Θ, θ_fn (cauchyMeasure ϑ γ) = ϑ)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ_fn α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      ((γ : ℝ) / 3) *
        Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) ≤ t n := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hM : 0 < 1 / (4 * (γ : ℝ) ^ 2) := by positivity
  have hkl : ∀ θ₁ ∈ Set.Icc θ₀ (θ₀ + r), ∀ θ₂ ∈ Set.Icc θ₀ (θ₀ + r),
      klDiv (cauchyMeasure θ₁ γ) (cauchyMeasure θ₂ γ) ≤
        ENNReal.ofReal ((1 / (4 * (γ : ℝ) ^ 2)) * (θ₁ - θ₂) ^ 2) := fun θ₁ _ θ₂ _ ↦
    (klDiv_cauchyMeasure_le θ₁ θ₂ hγ).trans (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl))
  refine (cantor_recipe_lower_bound hsub hr hP_mem (fun _ _ ↦ inferInstance) hθ_id
    (measurable_cauchyMeasure_loc hγ) hM hα1 hkl hest).mono ?_
  intro n hn
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα1).le
  refine le_trans ?_ hn
  rw [show (1 - α) * Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)) =
      ((1 - α) / 2) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) by ring,
    Real.sqrt_mul (by positivity), ← mul_assoc]
  exact mul_sqrt_log_log_le_of_sq_le hM hα1 (by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hγ_pos.ne']; norm_num)

end LocationModels

end Papers.arxiv_2402_08794
