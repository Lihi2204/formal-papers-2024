module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_14316.Concentration
import Papers.arxiv_2405_14316.ReverseChernoff

/-!
# Approximating the Expected Social Welfare of Random Serial Dictatorship

Formalization of Section 4 and Appendix A of Caragiannis and Homrighausen,
*"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"*
(`arXiv:2405.14316`, `main.tex:267-350, 569-594`).

## Main results

* `Papers.arxiv_2405_14316.optSW_le_mul_rsdSW`: `OPT(I) ≤ n · RSD(I)`
  (`lem:bound_approx_sw_of_rsd_with_max_sw`, `main.tex:285-295`).
* `Papers.arxiv_2405_14316.sw_rsd_upper_bound` and `sw_rsd_upper_bound_weak`:
  `O((n / ε²) ln(2/δ))` sample upper bound for Algorithm 1 via Bhatia–Davis and Bernstein
  (`thm:sw_rsd_upper_bound`, `main.tex:299-331`), plus `sw_rsd_upper_bound_counterexample_zero`
  for the zero-valuation edge case under strict `<`.
* `Papers.arxiv_2405_14316.sw_rsd_lower_bound`: matching `Ω((n / ε²) ln(1/δ))` sample lower
  bound via the reverse Chernoff bound (`thm:sw_rsd_lower_bound`, `main.tex:335-349`).
* `Papers.arxiv_2405_14316.sw_rsd_weaker_bound` and `sw_rsd_weaker_bound_weak`:
  weaker `O((n² / ε²) ln(2/δ))` sample upper bound via Hoeffding
  (`thm:weaker-bound`, `main.tex:578-591`).
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.GameTheory.RandomAssignment Cslib.Probability.PMF Finset MeasureTheory
open ProbabilityTheory

/-! ### Lemma 6 (`lem:bound_approx_sw_of_rsd_with_max_sw`): `OPT(I) ≤ n · RSD(I)` -/

private lemma rsd_top_ge_inv {n : ℕ} (p : Profile (n + 1)) (i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ rsd p i (p i 0) := by
  rw [rsd_apply, sum_perm_eq_sum_first]
  have hsingle :
      (∑ τ : Equiv.Perm (Fin n),
        if serialDictatorship p ((permSplitFirst n).symm (i, τ)) i = p i 0 then (1 : ℝ) else 0) ≤
      ∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        if serialDictatorship p ((permSplitFirst n).symm (j, τ)) i = p i 0 then (1 : ℝ) else 0 :=
    Finset.single_le_sum
      (f := fun j : Fin (n + 1) ↦ ∑ τ : Equiv.Perm (Fin n),
        if serialDictatorship p ((permSplitFirst n).symm (j, τ)) i = p i 0 then (1 : ℝ) else 0)
      (fun j _ ↦ Finset.sum_nonneg fun τ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i)
  have heval :
      (∑ τ : Equiv.Perm (Fin n),
        if serialDictatorship p ((permSplitFirst n).symm (i, τ)) i = p i 0 then (1 : ℝ) else 0) =
      (Nat.factorial n : ℝ) := by
    have hall : ∀ τ : Equiv.Perm (Fin n),
        serialDictatorship p ((permSplitFirst n).symm (i, τ)) i = p i 0 := by
      intro τ
      set σ := (permSplitFirst n).symm (i, τ)
      have h0 : σ 0 = i := permSplitFirst_symm_zero i τ
      rw [← h0]
      exact serialDictatorship_first p σ
    simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc ((n + 1 : ℕ) : ℝ)⁻¹
      = (Nat.factorial (n + 1) : ℝ)⁻¹ * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]
    _ = (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin n),
            if serialDictatorship p ((permSplitFirst n).symm (i, τ)) i = p i 0 then (1 : ℝ)
            else 0 := by rw [heval]
    _ ≤ (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
            if serialDictatorship p ((permSplitFirst n).symm (j, τ)) i = p i 0 then (1 : ℝ)
            else 0 :=
        mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Lemma (`lem:bound_approx_sw_of_rsd_with_max_sw`, `main.tex:285-295`)**:
for every assignment instance `I` with `n` agents/items in the value setting,
`OPT(I) ≤ n · RSD(I)`. -/
theorem optSW_le_mul_rsdSW {n : ℕ} (I : ValueInstance n) :
    optSW I ≤ (n : ℝ) * rsdSW I := by
  cases n with
  | zero =>
    obtain ⟨M, hM⟩ := exists_optSW_matching I
    rw [← hM, socialWelfare_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | succ n =>
    obtain ⟨M, hM⟩ := exists_optSW_matching I
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [← hM, socialWelfare_eq_sum, rsdSW_eq_sum_rsd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hds := (mem_doublyStochastic_iff_sum.mp (rsd_mem_doublyStochastic I.pref)).1
    have hsingle : rsd I.pref i (I.pref i 0) * I.val i (I.pref i 0) ≤
        ∑ g : Fin (n + 1), rsd I.pref i g * I.val i g :=
      Finset.single_le_sum (fun g _ ↦ mul_nonneg (hds i g) (I.val_nonneg i g))
        (Finset.mem_univ (I.pref i 0))
    calc I.val i (M i)
        ≤ I.val i (I.pref i 0) := I.val_le_top i (M i)
      _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * I.val i (I.pref i 0)) := by
          rw [mul_inv_cancel_left₀ hn_pos.ne']
      _ ≤ ((n + 1 : ℕ) : ℝ) * (rsd I.pref i (I.pref i 0) * I.val i (I.pref i 0)) := by
          gcongr
          · exact I.val_nonneg i (I.pref i 0)
          · exact rsd_top_ge_inv I.pref i
      _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ g : Fin (n + 1), rsd I.pref i g * I.val i g :=
          mul_le_mul_of_nonneg_left hsingle hn_pos.le

/-! ### Theorem (`thm:sw_rsd_upper_bound`): Bernstein Sample-Complexity Upper Bound -/

private lemma sw_bernstein_bad_prob_le {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (8 * (n : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) (hpos : 0 < rsdSW I) :
    alg1Prob n k {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} ≤ δ := by
  have hk_pos : (0 : ℝ) < k := by
    have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : 0 < (8 * (n : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) := by positivity
    linarith
  refine alg1Prob_with_pi (P := (· ≤ δ)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ socialWelfare I (serialDictatorship I.pref σ) - rsdSW I
  let Z : Fin k → (Fin k → Equiv.Perm (Fin n)) → ℝ := fun j ω ↦ f (ω j)
  have hf_meas : Measurable f := measurable_of_countable f
  have hZ_meas : ∀ j : Fin k, Measurable (Z j) := fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have hZ_indep : iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ μ₀) (X := fun _ ↦ f)
      (fun _ ↦ hf_meas.aemeasurable)
  have hopt_nn : 0 ≤ optSW I := optSW_nonneg I
  have hopt_pos : 0 < optSW I := hpos.trans_le (rsdSW_le_optSW I)
  have hf_bound : ∀ σ : Equiv.Perm (Fin n), |f σ| ≤ optSW I := fun σ ↦ by
    have h0 : 0 ≤ socialWelfare I (serialDictatorship I.pref σ) := socialWelfare_nonneg I _
    have h1 : socialWelfare I (serialDictatorship I.pref σ) ≤ optSW I := socialWelfare_le_optSW I _
    have hr0 : 0 ≤ rsdSW I := rsdSW_nonneg I
    have hr1 : rsdSW I ≤ optSW I := rsdSW_le_optSW I
    rw [abs_le]
    constructor <;> dsimp only [f] <;> linarith
  have hZ_bound : ∀ j : Fin k, ∀ᵐ ω ∂μ, |Z j ω| ≤ optSW I :=
    fun j ↦ ae_of_all μ fun ω ↦ hf_bound (ω j)
  have hf_mean : ∫ σ, f σ ∂μ₀ = 0 := by
    have hint : Integrable (fun σ ↦ socialWelfare I (serialDictatorship I.pref σ)) μ₀ :=
      Integrable.of_finite
    dsimp only [f]
    rw [integral_sub hint (integrable_const _), integral_socialWelfare_uniformPerm, integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ_mean : ∀ j : Fin k, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    change ∫ ω, f ((Function.eval j) ω) ∂μ = 0
    rw [← integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable,
      hmp.map_eq, hf_mean]
  have hf_var : variance f μ₀ ≤ optSW I * rsdSW I := by
    have hbd_raw : variance (fun σ ↦ socialWelfare I (serialDictatorship I.pref σ)) μ₀ ≤
        (optSW I - rsdSW I) * (rsdSW I - 0) := by
      have hbd := bhatia_davis_inequality (μ := μ₀)
        (X := fun σ ↦ socialWelfare I (serialDictatorship I.pref σ))
        (a := 0) (b := optSW I)
        (ae_of_all μ₀ fun σ ↦ ⟨socialWelfare_nonneg I _, socialWelfare_le_optSW I _⟩)
        (measurable_of_countable _).aemeasurable
      rwa [integral_socialWelfare_uniformPerm] at hbd
    have hsub_eq : variance f μ₀ =
        variance (fun σ ↦ socialWelfare I (serialDictatorship I.pref σ)) μ₀ := by
      dsimp only [f]
      exact variance_sub_const (measurable_of_countable _).aestronglyMeasurable (rsdSW I)
    rw [hsub_eq]
    nlinarith [rsdSW_nonneg I]
  have hZ_var : ∀ j : Fin k, variance (Z j) μ = variance f μ₀ := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    exact hmp.variance_fun_comp hf_meas.aemeasurable
  have hset : {ω : Fin k → Equiv.Perm (Fin n) | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} =
      {ω | ε * (k : ℝ) * rsdSW I ≤ |∑ j : Fin k, Z j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, alg1SW_eq_avg, Z, f]
    have hsum : ∑ j : Fin k, (socialWelfare I (serialDictatorship I.pref (ω j)) - rsdSW I) =
        (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - (k : ℝ) * rsdSW I := by
      simp [Finset.sum_sub_distrib]
    rw [hsum]
    have hmul_eq : (k : ℝ) * ((k : ℝ)⁻¹ *
          (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - rsdSW I) =
        (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - (k : ℝ) * rsdSW I := by
      field_simp
    have habs : |(∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) -
          (k : ℝ) * rsdSW I| =
        (k : ℝ) * |(k : ℝ)⁻¹ *
          (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - rsdSW I| := by
      rw [← hmul_eq, abs_mul, abs_of_pos hk_pos]
    rw [habs]
    constructor <;> intro h
    · nlinarith
    · nlinarith
  rw [hset]
  have hbern := bernstein_inequality hZ_indep hZ_meas hZ_bound hZ_mean hopt_nn (by positivity)
    (t := ε * (k : ℝ) * rsdSW I)
  have hV_le : ∑ j : Fin k, variance (Z j) μ ≤ (k : ℝ) * optSW I * rsdSW I := by
    simp only [hZ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hden_le : 6 * (∑ j : Fin k, variance (Z j) μ) + 2 * optSW I * (ε * (k : ℝ) * rsdSW I) ≤
      8 * (k : ℝ) * optSW I * rsdSW I := by
    nlinarith [mul_nonneg hopt_nn (mul_nonneg hk_pos.le hpos.le)]
  have hden_pos : 0 < 6 * (∑ j : Fin k, variance (Z j) μ) +
      2 * optSW I * (ε * (k : ℝ) * rsdSW I) := by
    have hV_nn : 0 ≤ ∑ j : Fin k, variance (Z j) μ :=
      Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
    positivity
  have hopt_bound := optSW_le_mul_rsdSW I
  have hexp_le : Real.log (2 / δ) ≤
      3 * (ε * (k : ℝ) * rsdSW I) ^ 2 /
        (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * optSW I * (ε * (k : ℝ) * rsdSW I)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc Real.log (2 / δ)
        ≤ 3 * ε ^ 2 * (k : ℝ) / (8 * (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hk' : (8 * (n : ℝ)) * Real.log (2 / δ) ≤ (k : ℝ) * (3 * ε ^ 2) := by
            have heq : (8 * (n : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) =
                (8 * (n : ℝ)) * Real.log (2 / δ) / (3 * ε ^ 2) := by ring
            rw [heq, div_le_iff₀ (by positivity)] at hk
            linarith
          linarith
      _ ≤ 3 * ε ^ 2 * (k : ℝ) * rsdSW I / (8 * optSW I) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hopt_bound
            (by positivity : 0 ≤ 3 * ε ^ 2 * (k : ℝ) * 8)
          linarith
      _ = 3 * (ε * (k : ℝ) * rsdSW I) ^ 2 / (8 * (k : ℝ) * optSW I * rsdSW I) := by
          have : (k : ℝ) ≠ 0 := hk_pos.ne'
          have : rsdSW I ≠ 0 := hpos.ne'
          have : optSW I ≠ 0 := hopt_pos.ne'
          field_simp
      _ ≤ 3 * (ε * (k : ℝ) * rsdSW I) ^ 2 /
            (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * optSW I * (ε * (k : ℝ) * rsdSW I)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  calc μ.real {ω | ε * (k : ℝ) * rsdSW I ≤ |∑ j : Fin k, Z j ω|}
      ≤ 2 * Real.exp (-(3 * (ε * (k : ℝ) * rsdSW I) ^ 2 /
          (6 * (∑ j : Fin k, variance (Z j) μ) + 2 * optSW I * (ε * (k : ℝ) * rsdSW I)))) := hbern
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
        field_simp

/-- **Theorem (`thm:sw_rsd_upper_bound`, `main.tex:299-331`)**:
for `n ≥ 1`, `δ, ε ∈ (0, 1]`, `k ≥ (8 n / (3 ε²)) ln(2 / δ)`, and any non-zero value instance
(`0 < rsdSW I`), Algorithm 1 outputs a strict `ε`-approximation to `RSD(I)` with probability at
least `1 - δ`. -/
theorem sw_rsd_upper_bound {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (8 * (n : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) (hpos : 0 < rsdSW I) :
    1 - δ ≤ alg1Prob n k {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} := by
  have hcompl : {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} =
      {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|}ᶜ := by
    ext ω
    simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl]
  linarith [sw_bernstein_bad_prob_le hn hδ0 hδ1 hε0 hε1 hk I hpos]

/-- Non-strict counterpart of `thm:sw_rsd_upper_bound` (`|Q - RSD(I)| ≤ ε · RSD(I)`), holding
for every `ValueInstance n` including identically-zero valuations. -/
theorem sw_rsd_upper_bound_weak {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk : (8 * (n : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) :
    1 - δ ≤ alg1Prob n k {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} := by
  rcases (rsdSW_nonneg I).eq_or_lt with hzero | hpos
  · have hopt0 : optSW I = 0 := by
      have h1 := optSW_le_mul_rsdSW I
      rw [← hzero, mul_zero] at h1
      exact le_antisymm h1 (optSW_nonneg I)
    have hsw0 : ∀ M, socialWelfare I M = 0 := fun M ↦
      le_antisymm ((socialWelfare_le_optSW I M).trans_eq hopt0) (socialWelfare_nonneg I M)
    have halg0 : ∀ ω, alg1SW I k ω = 0 := fun ω ↦ by
      simp [alg1SW_eq_avg, hsw0]
    have huniv : {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} = Set.univ := by
      ext ω
      simp [isWeakEpsApprox_iff, halg0, ← hzero]
    rw [huniv, alg1Prob_univ]
    linarith
  · have hsub : {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} ⊆
        {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} :=
      fun _ h ↦ le_of_lt (show |alg1SW I k _ - rsdSW I| < ε * rsdSW I from h)
    exact (sw_rsd_upper_bound hn hδ0 hδ1 hε0 hε1 hk I hpos).trans (alg1Prob_mono hsub)

/-- Counterexample showing that for the all-zero valuation instance (`rsdSW I = 0`), the strict
inequality `|Q - RSD(I)| < ε · RSD(I)` of `main.tex:171` fails with probability `1` even under
all hypotheses of `thm:sw_rsd_upper_bound` (`main.tex:299-301`). -/
theorem sw_rsd_upper_bound_counterexample_zero :
    ∃ (I : ValueInstance 1) (k : ℕ) (δ ε : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      (8 * (1 : ℝ)) / (3 * ε ^ 2) * Real.log (2 / δ) ≤ k ∧
      alg1Prob 1 k {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} < 1 - δ := by
  let I₀ : ValueInstance 1 := {
    val := fun _ _ ↦ 0
    val_nonneg := fun _ _ ↦ le_rfl
    pref := fun _ ↦ Equiv.refl (Fin 1)
    consistent := fun _ _ _ _ ↦ le_rfl
  }
  refine ⟨I₀, 16, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog4 : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      rw [show (2 / (1 / 2 : ℝ)) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [hlog4]
    linarith [Real.log_two_lt_d9]
  · have hrsd0 : rsdSW I₀ = 0 := by simp [rsdSW_eq_avg, socialWelfare_eq_sum, I₀]
    have hempty : {ω | IsEpsApprox (1 / 2) (rsdSW I₀) (alg1SW I₀ 16 ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, isEpsApprox_iff, hrsd0, mul_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact abs_nonneg _
    rw [hempty, alg1Prob_empty]
    norm_num

/-! ### Theorem (`thm:sw_rsd_lower_bound`): Matching Lower Bound via Reverse Chernoff -/

/-- Worst-case value instance for `thm:sw_rsd_lower_bound` (`main.tex:340`): agent `0` values
item `0` at `1` and all other items at `0`; all other agents value every item at `0`; ties are
broken in favor of the minimum-index item (`Equiv.refl (Fin n)`). -/
def swLowerBoundInstance (n : ℕ) : ValueInstance n where
  val i g := if i.val = 0 ∧ g.val = 0 then 1 else 0
  val_nonneg i g := by split_ifs <;> norm_num
  pref _ := Equiv.refl (Fin n)
  consistent i k₁ k₂ hk := by
    dsimp only [Equiv.refl_apply]
    by_cases h1 : i.val = 0 ∧ k₁.val = 0 <;> by_cases h2 : i.val = 0 ∧ k₂.val = 0
    · simp [h1, h2]
    · simp [h1]
      split_ifs <;> norm_num
    · exfalso
      have : k₁.val ≤ k₂.val := hk
      exact h1 ⟨h2.1, by omega⟩
    · simp [h1, h2]

private lemma swLowerBoundInstance_sw {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    socialWelfare (swLowerBoundInstance n)
        (serialDictatorship (swLowerBoundInstance n).pref σ) =
      if σ 0 = 0 then 1 else 0 := by
  have hfirst : serialDictatorship (swLowerBoundInstance n).pref σ (σ 0) = 0 := by
    simpa [swLowerBoundInstance] using
      serialDictatorship_first (swLowerBoundInstance n).pref σ
  rw [socialWelfare_eq_sum]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp only [swLowerBoundInstance, Fin.val_zero, true_and]
    have hiff : (serialDictatorship (fun _ ↦ Equiv.refl (Fin n)) σ 0).val = 0 ↔ σ 0 = 0 := by
      constructor
      · intro hv
        have h0 : serialDictatorship (fun _ ↦ Equiv.refl (Fin n)) σ 0 = 0 := Fin.ext hv
        exact ((serialDictatorship (fun _ ↦ Equiv.refl (Fin n)) σ).injective
          (hfirst.trans h0.symm))
      · intro h0
        rw [← h0]
        exact congrArg Fin.val hfirst
    by_cases h : σ 0 = 0
    · simp [h, hiff.mpr h]
    · simp [h, show ¬ (serialDictatorship (fun _ ↦ Equiv.refl (Fin n)) σ 0).val = 0 from
        fun hv ↦ h (hiff.mp hv)]
  · intro i _ hi
    simp only [swLowerBoundInstance]
    have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hv]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma swLowerBoundInstance_rsd {n : ℕ} (hn : 1 ≤ n) :
    rsdSW (swLowerBoundInstance n) = (n : ℝ)⁻¹ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [rsdSW_eq_avg]
    simp_rw [swLowerBoundInstance_sw, sum_perm_eq_sum_first, permSplitFirst_symm_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_assoc]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero m)), mul_one]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Theorem (`thm:sw_rsd_lower_bound`, `main.tex:335-349`)**:
for `n ≥ 2`, `ε ∈ (0, 1]`, `δ > 0`, and `3 n / ε² ≤ k < (n / (9 ε²)) ln(1 / δ)` (which
automatically implies `δ < exp(-27)`), there exists a value instance `I` on which Algorithm 1 fails
to return an `ε`-approximation with probability strictly greater than `δ` (i.e., succeeds with
probability `< 1 - δ`). -/
theorem sw_rsd_lower_bound {n k : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (hk_lo : (3 * (n : ℝ)) / ε ^ 2 ≤ k)
    (hk_hi : (k : ℝ) < (n : ℝ) / (9 * ε ^ 2) * Real.log (1 / δ)) :
    ∃ I : ValueInstance n,
      alg1Prob n k {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} < 1 - δ := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨swLowerBoundInstance n, ?_⟩
  set I := swLowerBoundInstance n
  have hrsd : rsdSW I = (n : ℝ)⁻¹ := swLowerBoundInstance_rsd (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hp1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by exact_mod_cast hn)
  have hk3 : 3 ≤ ε ^ 2 * (n : ℝ)⁻¹ * k := by
    have hk_mul : 3 * (n : ℝ) ≤ ε ^ 2 * (k : ℝ) :=
      ((div_le_iff₀ (sq_pos_of_pos hε0)).mp hk_lo).trans_eq (mul_comm _ _)
    have heq : ε ^ 2 * (n : ℝ)⁻¹ * (k : ℝ) = (ε ^ 2 * (k : ℝ)) / (n : ℝ) := by ring
    rw [heq, le_div_iff₀ hn_pos]
    linarith
  have hcompl : {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} =
      {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|}ᶜ := by
    ext ω
    simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl]
  suffices hgt : δ < alg1Prob n k {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} by linarith
  refine alg1Prob_with_pi (P := (δ < ·)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ socialWelfare I (serialDictatorship I.pref σ)
  let X : Fin k → (Fin k → Equiv.Perm (Fin n)) → ℝ := fun j ω ↦ f (ω j)
  have hf_meas : Measurable f := measurable_of_countable f
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have hX_indep : iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ μ₀) (X := fun _ ↦ f)
      (fun _ ↦ hf_meas.aemeasurable)
  have hX_bool : ∀ j, ∀ᵐ ω ∂μ, X j ω = 0 ∨ X j ω = 1 := fun j ↦ ae_of_all μ fun ω ↦ by
    dsimp only [X, f, I]
    rw [swLowerBoundInstance_sw]
    split_ifs <;> simp
  have hf_prob : μ₀.real {σ : Equiv.Perm (Fin n) | f σ = 1} = (n : ℝ)⁻¹ := by
    have hset_eq : {σ : Equiv.Perm (Fin n) | f σ = 1} = {σ : Equiv.Perm (Fin n) | σ 0 = 0} := by
      ext σ
      simp only [Set.mem_ofPred_eq, f, I, swLowerBoundInstance_sw]
      split_ifs with h <;> simp [h]
    rw [hset_eq, measureReal_uniformOfFintype]
    cases n with
    | zero => omega
    | succ m =>
      have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0).card =
          Nat.factorial m := by
        have hsum : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0 = 0).card : ℕ) =
            ∑ σ : Equiv.Perm (Fin (m + 1)), if σ 0 = 0 then 1 else 0 := by
          simp
        rw [hsum, sum_perm_eq_sum_first]
        simp_rw [permSplitFirst_symm_zero]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [Fintype.card_perm]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      simp only [Set.mem_ofPred_eq]
      rw [hcard, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul,
        div_eq_mul_inv, mul_inv, mul_comm ((m + 1 : ℕ) : ℝ)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  have hX_prob : ∀ j, μ.real {ω | X j ω = 1} = (n : ℝ)⁻¹ := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    have hpre : {ω | X j ω = 1} = (Function.eval j) ⁻¹' {σ | f σ = 1} := rfl
    rw [hpre, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply j) (hf_meas (measurableSet_singleton 1)),
      hmp.map_eq, ← measureReal_def, hf_prob]
  have hrev := reverse_chernoff_bound_extended hX_indep hX_meas hX_bool hX_prob hp0 hp1 hε0 hε1 hk3
  have hsub : {ω | (1 + ε) * (n : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, X j ω} ⊆
      {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, alg1SW_eq_avg, X, f, hrsd] at hω ⊢
    exact (le_abs_self _).trans' (by linarith)
  have hexp_gt : δ < Real.exp (-9 * ε ^ 2 * (n : ℝ)⁻¹ * k) := by
    have hlt_log : 9 * ε ^ 2 * (n : ℝ)⁻¹ * k < Real.log (1 / δ) := by
      have hk' : (k : ℝ) * (9 * ε ^ 2) < (n : ℝ) * Real.log (1 / δ) := by
        have heq : (n : ℝ) / (9 * ε ^ 2) * Real.log (1 / δ) =
            (n : ℝ) * Real.log (1 / δ) / (9 * ε ^ 2) := by ring
        rw [heq, lt_div_iff₀ (by positivity)] at hk_hi
        linarith
      have heq : 9 * ε ^ 2 * (n : ℝ)⁻¹ * (k : ℝ) = ((k : ℝ) * (9 * ε ^ 2)) / (n : ℝ) := by ring
      rw [heq, div_lt_iff₀ hn_pos]
      linarith
    have h1 : Real.log δ < -9 * ε ^ 2 * (n : ℝ)⁻¹ * k := by
      rw [one_div, Real.log_inv] at hlt_log
      linarith
    calc δ = Real.exp (Real.log δ) := (Real.exp_log hδ0).symm
      _ < Real.exp (-9 * ε ^ 2 * (n : ℝ)⁻¹ * k) := Real.exp_lt_exp.mpr h1
  exact hexp_gt.trans_le (hrev.trans (measureReal_mono hsub))

/-! ### Appendix A (`thm:weaker-bound`): Hoeffding Sample-Complexity Upper Bound -/

private lemma sw_hoeffding_bad_prob_le {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : (n : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) (hpos : 0 < rsdSW I) :
    alg1Prob n k {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} ≤ δ := by
  have hk_pos : (0 : ℝ) < k := by
    have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : 0 < (n : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) := by positivity
    linarith
  refine alg1Prob_with_pi (P := (· ≤ δ)) ?_
  intro _ _
  set μ₀ := (uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  set μ := Measure.pi (fun _ : Fin k ↦ μ₀)
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ socialWelfare I (serialDictatorship I.pref σ)
  let Y : Fin k → (Fin k → Equiv.Perm (Fin n)) → ℝ := fun j ω ↦ f (ω j)
  have hf_meas : Measurable f := measurable_of_countable f
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have hY_indep : iIndepFun Y μ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ μ₀) (X := fun _ ↦ f)
      (fun _ ↦ hf_meas.aemeasurable)
  have hY_bound : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc (0 : ℝ) (optSW I) :=
    fun j ↦ ae_of_all μ fun ω ↦ ⟨socialWelfare_nonneg I _, socialWelfare_le_optSW I _⟩
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂μ = rsdSW I := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μ₀) j
    change ∫ ω, f ((Function.eval j) ω) ∂μ = rsdSW I
    rw [← integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable,
      hmp.map_eq, integral_socialWelfare_uniformPerm]
  have hset : {ω : Fin k → Equiv.Perm (Fin n) | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|} =
      {ω | ε * (k : ℝ) * rsdSW I ≤ |∑ j : Fin k, Y j ω - ∑ j : Fin k, ∫ ω', Y j ω' ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, alg1SW_eq_avg, Y, f, hY_mean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul_eq : (k : ℝ) * ((k : ℝ)⁻¹ *
          (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - rsdSW I) =
        (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - (k : ℝ) * rsdSW I := by
      field_simp
    have habs : |(∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) -
          (k : ℝ) * rsdSW I| =
        (k : ℝ) * |(k : ℝ)⁻¹ *
          (∑ j : Fin k, socialWelfare I (serialDictatorship I.pref (ω j))) - rsdSW I| := by
      rw [← hmul_eq, abs_mul, abs_of_pos hk_pos]
    rw [habs]
    constructor <;> intro h <;> nlinarith
  rw [hset]
  have hhoeff := hoeffding_inequality hY_indep hY_meas hY_bound (fun _ ↦ optSW_nonneg I)
    (t := ε * (k : ℝ) * rsdSW I) (by positivity)
  have hopt_pos : 0 < optSW I := hpos.trans_le (rsdSW_le_optSW I)
  have hopt_bound := optSW_le_mul_rsdSW I
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.log (2 / δ) ≤
      2 * (ε * (k : ℝ) * rsdSW I) ^ 2 / ∑ _j : Fin k, (optSW I - 0) ^ 2 := by
    simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.log (2 / δ)
        ≤ 2 * (k : ℝ) * ε ^ 2 / (n : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
          have hk' : (n : ℝ) ^ 2 * Real.log (2 / δ) ≤ (k : ℝ) * (2 * ε ^ 2) := by
            have heq : (n : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) =
                (n : ℝ) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) := by ring
            rw [heq, div_le_iff₀ (by positivity)] at hk
            linarith
          linarith
      _ ≤ 2 * (k : ℝ) * ε ^ 2 * (rsdSW I) ^ 2 / (optSW I) ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (sq_pos_of_pos hopt_pos)]
          have hsq : (optSW I) ^ 2 ≤ ((n : ℝ) * rsdSW I) ^ 2 :=
            pow_le_pow_left₀ (optSW_nonneg I) hopt_bound 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (k : ℝ) * ε ^ 2)
          linarith [show 2 * (k : ℝ) * ε ^ 2 * ((n : ℝ) * rsdSW I) ^ 2 =
            2 * (k : ℝ) * ε ^ 2 * (rsdSW I) ^ 2 * (n : ℝ) ^ 2 by ring]
      _ = 2 * (ε * (k : ℝ) * rsdSW I) ^ 2 / ((k : ℝ) * (optSW I) ^ 2) := by
          have : (k : ℝ) ≠ 0 := hk_pos.ne'
          have : optSW I ≠ 0 := hopt_pos.ne'
          field_simp
  calc μ.real {ω | ε * (k : ℝ) * rsdSW I ≤ |∑ j : Fin k, Y j ω - ∑ j : Fin k, ∫ ω', Y j ω' ∂μ|}
      ≤ 2 * Real.exp (-(2 * (ε * (k : ℝ) * rsdSW I) ^ 2 / ∑ _j : Fin k, (optSW I - 0) ^ 2)) :=
        hhoeff
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
        field_simp

/-- **Theorem (`thm:weaker-bound`, `main.tex:578-591`)**:
for `n ≥ 1`, `δ, ε ∈ (0, 1]`, `k ≥ (n² / (2 ε²)) ln(2 / δ)`, and any non-zero value instance
(`0 < rsdSW I`), Algorithm 1 outputs a strict `ε`-approximation to `RSD(I)` with probability at
least `1 - δ` (proved via Hoeffding's inequality). -/
theorem sw_rsd_weaker_bound {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : (n : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) (hpos : 0 < rsdSW I) :
    1 - δ ≤ alg1Prob n k {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} := by
  have hcompl : {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} =
      {ω | ε * rsdSW I ≤ |alg1SW I k ω - rsdSW I|}ᶜ := by
    ext ω
    simp [isEpsApprox_iff, not_le]
  rw [hcompl, alg1Prob_compl]
  linarith [sw_hoeffding_bad_prob_le hn hδ0 hδ1 hε0 hk I hpos]

/-- Non-strict counterpart of `thm:weaker-bound`, holding for all `ValueInstance n`. -/
theorem sw_rsd_weaker_bound_weak {n k : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hk : (n : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) ≤ k)
    (I : ValueInstance n) :
    1 - δ ≤ alg1Prob n k {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} := by
  rcases (rsdSW_nonneg I).eq_or_lt with hzero | hpos
  · have hopt0 : optSW I = 0 := by
      have h1 := optSW_le_mul_rsdSW I
      rw [← hzero, mul_zero] at h1
      exact le_antisymm h1 (optSW_nonneg I)
    have hsw0 : ∀ M, socialWelfare I M = 0 := fun M ↦
      le_antisymm ((socialWelfare_le_optSW I M).trans_eq hopt0) (socialWelfare_nonneg I M)
    have halg0 : ∀ ω, alg1SW I k ω = 0 := fun ω ↦ by simp [alg1SW_eq_avg, hsw0]
    have huniv : {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} = Set.univ := by
      ext ω
      simp [isWeakEpsApprox_iff, halg0, ← hzero]
    rw [huniv, alg1Prob_univ]
    linarith
  · have hsub : {ω | IsEpsApprox ε (rsdSW I) (alg1SW I k ω)} ⊆
        {ω | IsWeakEpsApprox ε (rsdSW I) (alg1SW I k ω)} :=
      fun _ h ↦ le_of_lt (show |alg1SW I k _ - rsdSW I| < ε * rsdSW I from h)
    exact (sw_rsd_weaker_bound hn hδ0 hδ1 hε0 hk I hpos).trans (alg1Prob_mono hsub)

/-- Non-vacuity witness for the value-setting theorems on a concrete 2-agent instance with
distinct positive valuations and non-constant SD social welfare. -/
theorem sw_rsd_nonvacuity_witness :
    ∃ I : ValueInstance 2, 0 < rsdSW I ∧ rsdSW I < optSW I := by
  let I : ValueInstance 2 := {
    val := ![![2, 1], ![3, 0]]
    val_nonneg := fun i g ↦ by fin_cases i <;> fin_cases g <;> norm_num
    pref := fun _ ↦ Equiv.refl (Fin 2)
    consistent := fun i k₁ k₂ hk ↦ by
      fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;> simp at hk ⊢
  }
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hopt_ge : (4 : ℝ) ≤ optSW I := by
    have hM := socialWelfare_le_optSW I (Equiv.swap (0 : Fin 2) 1)
    have hval : socialWelfare I (Equiv.swap (0 : Fin 2) 1) = 4 := by
      simp [socialWelfare_eq_sum, I, Fin.sum_univ_two]
      norm_num
    linarith
  refine ⟨I, ?_, ?_⟩
  · have hbound := optSW_le_mul_rsdSW I
    norm_num at hbound
    linarith
  · have hrsd_eq : rsdSW I = 3 := by
      have h1 : socialWelfare I (serialDictatorship I.pref 1) = 2 := by
        have h0 : serialDictatorship I.pref 1 0 = 0 := by
          simpa [I] using serialDictatorship_first I.pref 1
        have h1' : serialDictatorship I.pref 1 1 = 1 := by
          rcases hfin2 (serialDictatorship I.pref 1 1) with h | h
          · exact absurd ((serialDictatorship I.pref 1).injective (h.trans h0.symm)) (by decide)
          · exact h
        simp [socialWelfare_eq_sum, I, Fin.sum_univ_two, h0, h1']
      have h2 : socialWelfare I (serialDictatorship I.pref (Equiv.swap 0 1)) = 4 := by
        have h0 : serialDictatorship I.pref (Equiv.swap 0 1) 1 = 0 := by
          simpa [I] using serialDictatorship_first I.pref (Equiv.swap 0 1)
        have h1' : serialDictatorship I.pref (Equiv.swap 0 1) 0 = 1 := by
          rcases hfin2 (serialDictatorship I.pref (Equiv.swap 0 1) 0) with h | h
          · exact absurd ((serialDictatorship I.pref (Equiv.swap 0 1)).injective (h.trans h0.symm))
              (by decide)
          · exact h
        simp [socialWelfare_eq_sum, I, Fin.sum_univ_two, h0, h1']
        norm_num
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases hfin2 (σ 0) with h0 | h0
        · left
          apply Equiv.ext
          intro x
          fin_cases x
          · exact h0
          · rcases hfin2 (σ 1) with h1 | h1
            · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
            · exact h1
        · right
          apply Equiv.ext
          intro x
          fin_cases x
          · exact h0
          · rcases hfin2 (σ 1) with h1 | h1
            · exact h1
            · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      rw [rsdSW_eq_avg, huniv, Finset.sum_pair (by decide), h1, h2]
      norm_num
    linarith

end Papers.arxiv_2405_14316
