module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2405_05793.Concentration
import Papers.arxiv_2405_05793.OnionBounds
import Papers.arxiv_2405_05793.TailConcentration
import Papers.arxiv_2405_05793.Tightness

/-!
# First-Order Strong Law of Large Numbers for the Renewal Covering

This module completes the formalization of `arXiv:2405.05793v1` (Sections 1 and 6) under
standard Lean axioms:

1. **First-order high-probability bounds** (`\label{Prop:concentrationfirt}`, `main.tex`,
   lines 588–598): combining `annealed_concentration_P_sub_sum_inv_lamReal` (with $\alpha = 3/2$)
   and `Tightness` (`tightness_karamata_inv_lamReal_nat` and
   `tightness_rpow_neg_inv_lamReal_nat`), we prove for every $\varepsilon > 0$ and $\delta > 0$
   that eventually simultaneously
   $(1 - \delta) n / \lambda_n \le P_n \le (1 + \delta) n / \lambda_n$ and
   $P_n \le n^{1+\delta}$ with probability at least $1 - \varepsilon$.
2. **Non-persistence outside $(1 \pm \varepsilon) n \log n$** (`\label{Lem:Pnmaiorquenlnne}`,
   `main.tex`, lines 612–642): combining `annealed_concentration_P_sub_sum_inv_lamReal`
   ($\alpha = 3/2$) with `not_forall_gt_one_add_mul_log_of_concentration` and
   `not_forall_lt_one_sub_mul_log_of_concentration` from `OnionBounds`, we prove that
   $\mathbb{P}(\forall n > N,\, P_n > (1 + \varepsilon) n \ln n) = 0$ and
   $\mathbb{P}(\forall n > N,\, P_n < (1 - \varepsilon) n \ln n) = 0$.
3. **Strong law of large numbers** (`\label{thm:1}`, `main.tex`, lines 121–126 and 655–700):
   combining `\label{Lem:Pnmaiorquenlnne}`, `annealed_concentration_P_sub_sum_inv_lamReal`,
   `tightness_karamata_inv_lamReal_nat`, and the deterministic onion-layer blocking theorems
   `exists_params_upcrossing_blocked` and `exists_params_downcrossing_blocked`, we prove
   $P_n / (n \ln n) \to 1$ almost surely (`tendsto_P_div_mul_log_ae`), instantiate it on the
   canonical Ionescu–Tulcea measure `renewalCoveringMeasure`
   (`tendsto_P_div_mul_log_renewalCoveringMeasure_ae`), and deduce the asymptotic generator-counting
   inversion (`main.tex`, line 138) around $n / \ln n$ (`tendsto_card_P_le_div_div_log_ae`).

## Main declarations

* `probReal_forall_P_mem_Icc_mul_div_lamReal`, `probReal_forall_P_le_rpow_one_add`,
  `concentration_P_first_order`: high-probability envelope bounds.
* `prob_forall_gt_one_add_mul_log_eq_zero`, `probReal_forall_gt_one_add_mul_log_eq_zero`,
  `prob_forall_lt_one_sub_mul_log_eq_zero`, `probReal_forall_lt_one_sub_mul_log_eq_zero`:
  impossibility of remaining forever strictly above $(1+\varepsilon) n \ln n$ or below
  $(1-\varepsilon) n \ln n$.
* `tendsto_P_div_mul_log_ae`, `tendsto_P_div_mul_log_renewalCoveringMeasure_ae`:
  Theorem 1, $P_n / (n \ln n) \to 1$ almost surely.
* `tendsto_card_P_le_div_div_log_ae`,
  `tendsto_card_P_le_div_div_log_renewalCoveringMeasure_ae`:
  asymptotic generator-counting law $|\{k \le n : P_k \le n\}| / (n / \ln n) \to 1$ a.s.

## Source correspondence

* `arXiv:2405.05793v1`, `\label{Prop:concentrationfirt}` (`main.tex`, lines 588–598):
  `probReal_forall_P_mem_Icc_mul_div_lamReal`, `probReal_forall_P_le_rpow_one_add`,
  `concentration_P_first_order`.
* `arXiv:2405.05793v1`, `\label{Lem:Pnmaiorquenlnne}` (`main.tex`, lines 612–642):
  `prob_forall_gt_one_add_mul_log_eq_zero`, `probReal_forall_gt_one_add_mul_log_eq_zero`,
  `prob_forall_lt_one_sub_mul_log_eq_zero`, `probReal_forall_lt_one_sub_mul_log_eq_zero`.
* `arXiv:2405.05793v1`, `\label{thm:1}` (`main.tex`, lines 121–126 and 655–700):
  `tendsto_P_div_mul_log_ae`, `tendsto_P_div_mul_log_renewalCoveringMeasure_ae`.
* `arXiv:2405.05793v1`, `\label{sec:Intro}` (`main.tex`, line 138):
  `tendsto_card_P_le_div_div_log_ae`, `tendsto_card_P_le_div_div_log_renewalCoveringMeasure_ae`.

## Formalization Notes

* All compiled results in Section 1 and Section 6 (`\label{Prop:concentrationfirt}`, and the
  generator-counting remark on line 138)
  hold verbatim as formalized under standard Lean axioms. Minor typos in the Section 6 proof
  calculations (`main.tex`, lines 629 and 687) are handled via
  `OnionBounds.sum_inv_lamPrefix_split`, `OnionBounds.exists_params_upcrossing_blocked`, and
  `OnionBounds.exists_params_downcrossing_blocked`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Set Ω} (hD : MeasurableSet D) :
    μ.real Dᶜ = 1 - μ.real D := by
  have hsum : μ.real D + μ.real Dᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hD.compl, union_compl_self, probReal_univ]
  linarith

private lemma measurableSet_karamata_inv_lamReal {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (n₀ : ℕ) (δ : ℝ) :
    MeasurableSet {ω | ∀ n > n₀,
      1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
        (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ≤ 1 + δ} := by
  have heq : {ω | ∀ n > n₀,
      1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
        (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ≤ 1 + δ} =
      ⋂ n : ℕ, ⋂ (_ : n₀ < n), {ω |
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
          (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) /
            ((n : ℝ) / lamReal P n ω) ≤ 1 + δ} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hnum : Measurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.div (hP.measurable_lamReal k)
  have hden : Measurable (fun ω ↦ (n : ℝ) / lamReal P n ω) :=
    measurable_const.div (hP.measurable_lamReal n)
  exact (measurableSet_le measurable_const (hnum.div hden)).inter
    (measurableSet_le (hnum.div hden) measurable_const)

private lemma rpow_three_quarters_eq_sqrt {n : ℕ} :
    Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-! ### 1. First-Order High-Probability Envelope Bounds (`Prop:concentrationfirt`) -/

section FirstOrderBounds

/-- Second inequality of `\label{Prop:concentrationfirt}` (`main.tex`, line 592): for every
`ε > 0` and `δ > 0`, there exists `n₀ : ℕ` such that
`1 - ε ≤ μ.real {ω | ∀ n > n₀, (1 - δ) * (n / λ_n) ≤ P_n ≤ (1 + δ) * (n / λ_n)}`. -/
theorem probReal_forall_P_mem_Icc_mul_div_lamReal {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 1 - ε ≤ μ.real {ω | ∀ n > n₀,
      (1 - δ) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
        (P n ω : ℝ) ≤ (1 + δ) * ((n : ℝ) / lamReal P n ω)} := by
  have := hP.isProbabilityMeasure
  obtain ⟨n₁, hn₁⟩ :=
    annealed_concentration_P_sub_sum_inv_lamReal hP (by norm_num : (1 : ℝ) < 3 / 2) (half_pos hε)
  obtain ⟨n₂, hn₂⟩ := tightness_karamata_inv_lamReal_nat hP (half_pos hε) (half_pos hδ)
  let A₁ : Set Ω := {ω | ∀ n > n₁,
    |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤ Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ))}
  let A₂ : Set Ω := {ω | ∀ n > n₂,
    1 - δ / 2 ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
      (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ≤ 1 + δ / 2}
  let W : Set Ω := {ω | (∀ k : ℕ, 0 < lamReal P k ω) ∧ ∀ k ≥ 1, lamReal P k ω ≤ 1 / 2}
  have hA₁_meas : MeasurableSet A₁ :=
    measurableSet_forall_abs_P_sub_sum_inv_lamReal_le hP (3 / 2 : ℝ) n₁
  have hA₂_meas : MeasurableSet A₂ := measurableSet_karamata_inv_lamReal hP n₂ (δ / 2)
  have hA₁c : μ.real A₁ᶜ ≤ ε / 2 := by
    change 1 - ε / 2 ≤ μ.real A₁ at hn₁
    rw [measureReal_compl_eq_one_sub hA₁_meas]
    linarith [hn₁]
  have hA₂c : μ.real A₂ᶜ ≤ ε / 2 := by
    change 1 - ε / 2 < μ.real A₂ at hn₂
    rw [measureReal_compl_eq_one_sub hA₂_meas]
    linarith [hn₂]
  have hWc_null : μ Wᶜ = 0 := ae_iff.mp (hP.lamReal_pos_ae.and hP.lamReal_le_half_ae)
  have hWc_real : μ.real Wᶜ = 0 := by simp [measureReal_def, hWc_null]
  let n₀ : ℕ := max (max n₁ n₂) ⌈(1 / δ) ^ 4⌉₊
  let E : Set Ω := {ω | ∀ n > n₀,
    (1 - δ) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
      (P n ω : ℝ) ≤ (1 + δ) * ((n : ℝ) / lamReal P n ω)}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ n : ℕ, ⋂ (_ : n₀ < n), {ω |
        (1 - δ) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
          (P n ω : ℝ) ≤ (1 + δ) * ((n : ℝ) / lamReal P n ω)} := by
      ext ω; simp [E]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    have hPn : Measurable (fun ω ↦ (P n ω : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hP.measurable n (by omega))
    have hlam_div : Measurable (fun ω ↦ (n : ℝ) / lamReal P n ω) :=
      measurable_const.div (hP.measurable_lamReal n)
    exact (measurableSet_le (measurable_const.mul hlam_div) hPn).inter
      (measurableSet_le hPn (measurable_const.mul hlam_div))
  have hEc_sub : Eᶜ ⊆ Wᶜ ∪ A₁ᶜ ∪ A₂ᶜ := by
    intro ω hωE
    by_cases hW : ω ∈ W
    · by_cases h1 : ω ∈ A₁
      · by_cases h2 : ω ∈ A₂
        · exfalso
          apply hωE
          intro n hn
          have hn1 : n₁ < n := lt_of_le_of_lt ((le_max_left n₁ n₂).trans (le_max_left _ _)) hn
          have hn2 : n₂ < n := lt_of_le_of_lt ((le_max_right n₁ n₂).trans (le_max_left _ _)) hn
          have hn_ge1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < n := by positivity
          have h4_le : (1 / δ) ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans
            (by exact_mod_cast ((le_max_right _ _).trans hn.le))
          have h_rpow_le : (n : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (n : ℝ) := by
            have h4th : δ⁻¹ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
              have hpow := Real.rpow_le_rpow (by positivity) h4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rw [← Real.rpow_natCast (1 / δ) 4, ← Real.rpow_mul (by positivity)] at hpow
              norm_num at hpow
              exact hpow
            have h1_le : 1 ≤ δ * (n : ℝ) ^ (1 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left h4th hδ.le
              rwa [mul_inv_cancel₀ hδ.ne'] at this
            calc (n : ℝ) ^ (3 / 4 : ℝ)
                ≤ (δ * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
                  le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) h1_le
              _ = δ * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
              _ = δ * (n : ℝ) := by
                  rw [← Real.rpow_add hn_pos]
                  norm_num
          have hlam_pos : 0 < lamReal P n ω := hW.1 n
          have hlam_half : lamReal P n ω ≤ 1 / 2 := hW.2 n hn_ge1
          have hden_pos : 0 < (n : ℝ) / lamReal P n ω := div_pos hn_pos hlam_pos
          have h2n_le : 2 * (n : ℝ) ≤ (n : ℝ) / lamReal P n ω := by
            rw [le_div_iff₀ hlam_pos]
            nlinarith
          have herr_le : Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) ≤
              (δ / 2) * ((n : ℝ) / lamReal P n ω) := by
            calc Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ))
                = (n : ℝ) ^ (3 / 4 : ℝ) := rpow_three_quarters_eq_sqrt
              _ ≤ (δ / 2) * (2 * (n : ℝ)) := by linarith
              _ ≤ (δ / 2) * ((n : ℝ) / lamReal P n ω) :=
                  mul_le_mul_of_nonneg_left h2n_le (half_pos hδ).le
          have hconc := abs_le.mp (h1 n hn1)
          obtain ⟨hk1, hk2⟩ := h2 n hn2
          have hsum_lo : (1 - δ / 2) * ((n : ℝ) / lamReal P n ω) ≤
              ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω := (le_div_iff₀ hden_pos).mp hk1
          have hsum_hi : ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω ≤
              (1 + δ / 2) * ((n : ℝ) / lamReal P n ω) := (div_le_iff₀ hden_pos).mp hk2
          exact ⟨by linarith, by linarith⟩
        · exact Or.inr h2
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl hW)
  have hEc_le : μ.real Eᶜ ≤ ε := by
    calc μ.real Eᶜ
        ≤ μ.real (Wᶜ ∪ A₁ᶜ ∪ A₂ᶜ) := measureReal_mono hEc_sub
      _ ≤ μ.real (Wᶜ ∪ A₁ᶜ) + μ.real A₂ᶜ := measureReal_union_le _ _
      _ ≤ (μ.real Wᶜ + μ.real A₁ᶜ) + μ.real A₂ᶜ := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (0 + ε / 2) + ε / 2 := by linarith
      _ = ε := by ring
  refine ⟨n₀, ?_⟩
  rw [measureReal_compl_eq_one_sub hE_meas] at hEc_le
  linarith

/-- First inequality of `\label{Prop:concentrationfirt}` (`main.tex`, line 591): for every
`ε > 0` and `δ > 0`, there exists `n₀ : ℕ` such that
`1 - ε ≤ μ.real {ω | ∀ n > n₀, P_n(ω) ≤ n ^ (1 + δ)}`. -/
theorem probReal_forall_P_le_rpow_one_add {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 1 - ε ≤ μ.real {ω | ∀ n > n₀, (P n ω : ℝ) ≤ (n : ℝ) ^ (1 + δ)} := by
  have := hP.isProbabilityMeasure
  obtain ⟨n₁, hn₁⟩ := probReal_forall_P_mem_Icc_mul_div_lamReal hP (half_pos hε) one_pos
  obtain ⟨n₂, hn₂⟩ :=
    tightness_rpow_neg_inv_lamReal_nat hP (half_pos hε) hδ (by norm_num : (0 : ℝ) < 1 / 2)
  let A₁ : Set Ω := {ω | ∀ n > n₁,
    (1 - (1 : ℝ)) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
      (P n ω : ℝ) ≤ (1 + 1) * ((n : ℝ) / lamReal P n ω)}
  let A₂ : Set Ω := {ω | ∀ n > n₂, (n : ℝ) ^ (-δ) * (1 / lamReal P n ω) ≤ 1 / 2}
  have hA₁_meas : MeasurableSet A₁ := by
    have heq : A₁ = ⋂ n : ℕ, ⋂ (_ : n₁ < n), {ω |
        (1 - (1 : ℝ)) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
          (P n ω : ℝ) ≤ (1 + 1) * ((n : ℝ) / lamReal P n ω)} := by
      ext ω; simp [A₁]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    have hPn : Measurable (fun ω ↦ (P n ω : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hP.measurable n (by omega))
    have hlam_div : Measurable (fun ω ↦ (n : ℝ) / lamReal P n ω) :=
      measurable_const.div (hP.measurable_lamReal n)
    exact (measurableSet_le (measurable_const.mul hlam_div) hPn).inter
      (measurableSet_le hPn (measurable_const.mul hlam_div))
  have hA₂_meas : MeasurableSet A₂ := by
    have heq : A₂ = ⋂ n : ℕ, ⋂ (_ : n₂ < n),
        {ω | (n : ℝ) ^ (-δ) * (1 / lamReal P n ω) ≤ 1 / 2} := by ext ω; simp [A₂]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_const.mul (measurable_const.div (hP.measurable_lamReal n)))
        measurable_const
  have hA₁c : μ.real A₁ᶜ ≤ ε / 2 := by
    change 1 - ε / 2 ≤ μ.real A₁ at hn₁
    rw [measureReal_compl_eq_one_sub hA₁_meas]
    linarith [hn₁]
  have hA₂c : μ.real A₂ᶜ ≤ ε / 2 := by
    change 1 - ε / 2 < μ.real A₂ at hn₂
    rw [measureReal_compl_eq_one_sub hA₂_meas]
    linarith [hn₂]
  let n₀ : ℕ := max n₁ n₂
  let E : Set Ω := {ω | ∀ n > n₀, (P n ω : ℝ) ≤ (n : ℝ) ^ (1 + δ)}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ n : ℕ, ⋂ (_ : n₀ < n), {ω | (P n ω : ℝ) ≤ (n : ℝ) ^ (1 + δ)} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
      measurableSet_le ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (hP.measurable n (by omega))) measurable_const
  have hEc_sub : Eᶜ ⊆ A₁ᶜ ∪ A₂ᶜ := by
    intro ω hωE
    by_cases h1 : ω ∈ A₁
    · by_cases h2 : ω ∈ A₂
      · exfalso
        apply hωE
        intro n hn
        have hn1 : n₁ < n := lt_of_le_of_lt (le_max_left n₁ n₂) hn
        have hn2 : n₂ < n := lt_of_le_of_lt (le_max_right n₁ n₂) hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hPn_le := (h1 n hn1).2
        have hlam_bd := h2 n hn2
        have hinv_le : 1 / lamReal P n ω ≤ (1 / 2 : ℝ) * (n : ℝ) ^ δ := by
          have hmul := mul_le_mul_of_nonneg_left hlam_bd (Real.rpow_nonneg hn_pos.le δ)
          have hcancel : (n : ℝ) ^ δ * ((n : ℝ) ^ (-δ) * (1 / lamReal P n ω)) =
              1 / lamReal P n ω := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          linarith
        calc (P n ω : ℝ)
            ≤ 2 * (n : ℝ) * (1 / lamReal P n ω) := by
              nlinarith [show (1 + 1 : ℝ) * ((n : ℝ) / lamReal P n ω) =
                2 * (n : ℝ) * (1 / lamReal P n ω) by ring]
          _ ≤ 2 * (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (n : ℝ) * (n : ℝ) ^ δ := by ring
          _ = (n : ℝ) ^ (1 + δ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]
      · exact Or.inr h2
    · exact Or.inl h1
  have hEc_le : μ.real Eᶜ ≤ ε := by
    calc μ.real Eᶜ
        ≤ μ.real (A₁ᶜ ∪ A₂ᶜ) := measureReal_mono hEc_sub
      _ ≤ μ.real A₁ᶜ + μ.real A₂ᶜ := measureReal_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hA₁c hA₂c
      _ = ε := by ring
  refine ⟨n₀, ?_⟩
  rw [measureReal_compl_eq_one_sub hE_meas] at hEc_le
  linarith

/-- Combined statement of `\label{Prop:concentrationfirt}` (`main.tex`, lines 588–594): for every
`ε > 0` and `δ > 0`, there exists `n₀ : ℕ` satisfying both bounds simultaneously. -/
theorem concentration_P_first_order {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ,
      1 - ε ≤ μ.real {ω | ∀ n > n₀, (P n ω : ℝ) ≤ (n : ℝ) ^ (1 + δ)} ∧
      1 - ε ≤ μ.real {ω | ∀ n > n₀,
        (1 - δ) * ((n : ℝ) / lamReal P n ω) ≤ (P n ω : ℝ) ∧
          (P n ω : ℝ) ≤ (1 + δ) * ((n : ℝ) / lamReal P n ω)} := by
  have := hP.isProbabilityMeasure
  obtain ⟨n₁, hn₁⟩ := probReal_forall_P_le_rpow_one_add hP hε hδ
  obtain ⟨n₂, hn₂⟩ := probReal_forall_P_mem_Icc_mul_div_lamReal hP hε hδ
  refine ⟨max n₁ n₂, hn₁.trans (measureReal_mono fun ω hω n hn ↦ ?_),
    hn₂.trans (measureReal_mono fun ω hω n hn ↦ ?_)⟩
  · exact hω n ((le_max_left n₁ n₂).trans_lt hn)
  · exact hω n ((le_max_right n₁ n₂).trans_lt hn)

end FirstOrderBounds

/-! ### 2. Non-Persistence Outside `(1 ± ε) n log n` (`Lem:Pnmaiorquenlnne`) -/

section NonPersistence

private lemma lamReal_eq_lamPrefix_of_all {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) (k : ℕ) :
    1 / lamReal P k ω = ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹ := by
  rw [lamReal_def, lam_def, one_div]

/-- First equality of `\label{Lem:Pnmaiorquenlnne}` (`main.tex`, lines 612–617): for every
`ε > 0` and `N : ℕ`, `μ {ω | ∀ n > N, (1 + ε) * n * log n < P n ω} = 0`. -/
theorem prob_forall_gt_one_add_mul_log_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    μ {ω | ∀ n > N, (1 + ε) * (n : ℝ) * Real.log (n : ℝ) < (P n ω : ℝ)} = 0 := by
  have := hP.isProbabilityMeasure
  let E : Set Ω := {ω | ∀ n > N, (1 + ε) * (n : ℝ) * Real.log (n : ℝ) < (P n ω : ℝ)}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ n : ℕ, ⋂ (_ : N < n),
        {ω | (1 + ε) * (n : ℝ) * Real.log (n : ℝ) < (P n ω : ℝ)} := by ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦
      measurableSet_lt measurable_const
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hP.measurable n (by omega)))
  have hreal_zero : μ.real E = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    obtain ⟨n₀, hn₀⟩ :=
      annealed_concentration_P_sub_sum_inv_lamReal hP (by norm_num : (1 : ℝ) < 3 / 2) hη
    let A : Set Ω := {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
        Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ))}
    have hA_meas : MeasurableSet A :=
      measurableSet_forall_abs_P_sub_sum_inv_lamReal_le hP (3 / 2 : ℝ) n₀
    have hAc : μ.real Aᶜ ≤ η := by
      rw [measureReal_compl_eq_one_sub hA_meas]
      linarith [hn₀]
    let W : Set Ω := {ω | ∀ j ≥ 1, 2 ≤ P j ω}
    have hWc_null : μ Wᶜ = 0 := ae_iff.mp hP.two_le_ae
    have hWc_real : μ.real Wᶜ = 0 := by simp [measureReal_def, hWc_null]
    have hsub : E ⊆ Wᶜ ∪ Aᶜ := by
      intro ω hωE
      by_cases hW : ω ∈ W
      · by_cases hA : ω ∈ A
        · exfalso
          refine not_forall_gt_one_add_mul_log_of_concentration hW hε (n₀ := n₀) (fun n hn ↦ ?_)
            hωE
          have hcn := hA n hn
          simp only [rpow_three_quarters_eq_sqrt, lamReal_eq_lamPrefix_of_all] at hcn ⊢
          exact hcn
        · exact Or.inr hA
      · exact Or.inl hW
    calc μ.real E
        ≤ μ.real (Wᶜ ∪ Aᶜ) := measureReal_mono hsub
      _ ≤ μ.real Wᶜ + μ.real Aᶜ := measureReal_union_le _ _
      _ ≤ 0 + η := by linarith
      _ = η := zero_add η
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← measureReal_def, hreal_zero,
    ENNReal.ofReal_zero]

/-- Real-valued probability form of `prob_forall_gt_one_add_mul_log_eq_zero`. -/
theorem probReal_forall_gt_one_add_mul_log_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    μ.real {ω | ∀ n > N, (1 + ε) * (n : ℝ) * Real.log (n : ℝ) < (P n ω : ℝ)} = 0 := by
  rw [measureReal_def, prob_forall_gt_one_add_mul_log_eq_zero hP hε N, ENNReal.toReal_zero]

/-- Second equality of `\label{Lem:Pnmaiorquenlnne}` (`main.tex`, lines 612–617): for every
`ε > 0` and `N : ℕ`, `μ {ω | ∀ n > N, P n ω < (1 - ε) * n * log n} = 0`. -/
theorem prob_forall_lt_one_sub_mul_log_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    μ {ω | ∀ n > N, (P n ω : ℝ) < (1 - ε) * (n : ℝ) * Real.log (n : ℝ)} = 0 := by
  have := hP.isProbabilityMeasure
  let E : Set Ω := {ω | ∀ n > N, (P n ω : ℝ) < (1 - ε) * (n : ℝ) * Real.log (n : ℝ)}
  have hreal_zero : μ.real E = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    obtain ⟨n₀, hn₀⟩ :=
      annealed_concentration_P_sub_sum_inv_lamReal hP (by norm_num : (1 : ℝ) < 3 / 2) hη
    let A : Set Ω := {ω | ∀ n > n₀,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
        Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ))}
    have hA_meas : MeasurableSet A :=
      measurableSet_forall_abs_P_sub_sum_inv_lamReal_le hP (3 / 2 : ℝ) n₀
    have hAc : μ.real Aᶜ ≤ η := by
      rw [measureReal_compl_eq_one_sub hA_meas]
      linarith [hn₀]
    let W : Set Ω := {ω | ∀ j ≥ 1, 2 ≤ P j ω}
    have hWc_null : μ Wᶜ = 0 := ae_iff.mp hP.two_le_ae
    have hWc_real : μ.real Wᶜ = 0 := by simp [measureReal_def, hWc_null]
    have hsub : E ⊆ Wᶜ ∪ Aᶜ := by
      intro ω hωE
      by_cases hW : ω ∈ W
      · by_cases hA : ω ∈ A
        · exfalso
          refine not_forall_lt_one_sub_mul_log_of_concentration hW hε (n₀ := n₀) (fun n hn ↦ ?_)
            hωE
          have hcn := hA n hn
          simp only [rpow_three_quarters_eq_sqrt, lamReal_eq_lamPrefix_of_all] at hcn ⊢
          exact hcn
        · exact Or.inr hA
      · exact Or.inl hW
    calc μ.real E
        ≤ μ.real (Wᶜ ∪ Aᶜ) := measureReal_mono hsub
      _ ≤ μ.real Wᶜ + μ.real Aᶜ := measureReal_union_le _ _
      _ ≤ 0 + η := by linarith
      _ = η := zero_add η
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← measureReal_def, hreal_zero,
    ENNReal.ofReal_zero]

/-- Real-valued probability form of `prob_forall_lt_one_sub_mul_log_eq_zero`. -/
theorem probReal_forall_lt_one_sub_mul_log_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    μ.real {ω | ∀ n > N, (P n ω : ℝ) < (1 - ε) * (n : ℝ) * Real.log (n : ℝ)} = 0 := by
  rw [measureReal_def, prob_forall_lt_one_sub_mul_log_eq_zero hP hε N, ENNReal.toReal_zero]

end NonPersistence

/-! ### 3. Main Strong Law of Large Numbers (`thm:1`) and Counting Inversion -/

section StrongLaw

private lemma ae_eventually_mem_band {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) :
    ∀ᵐ ω ∂μ, ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ m ≥ n₁,
      (1 - 2 * u) * (m : ℝ) * Real.log (m : ℝ) ≤ (P m ω : ℝ) ∧
        (P m ω : ℝ) ≤ (1 + 2 * u) * (m : ℝ) * Real.log (m : ℝ) := by
  have := hP.isProbabilityMeasure
  let G : Set Ω := {ω | ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ m ≥ n₁,
    (1 - 2 * u) * (m : ℝ) * Real.log (m : ℝ) ≤ (P m ω : ℝ) ∧
      (P m ω : ℝ) ≤ (1 + 2 * u) * (m : ℝ) * Real.log (m : ℝ)}
  have hG_meas : MeasurableSet G := by
    have heq : G = ⋃ n₁ : ℕ, ⋃ (_ : 1 ≤ n₁), ⋂ m : ℕ, ⋂ (_ : n₁ ≤ m), {ω |
        (1 - 2 * u) * (m : ℝ) * Real.log (m : ℝ) ≤ (P m ω : ℝ) ∧
          (P m ω : ℝ) ≤ (1 + 2 * u) * (m : ℝ) * Real.log (m : ℝ)} := by
      ext ω; simp [G]
    rw [heq]
    refine MeasurableSet.iUnion fun n₁ ↦ MeasurableSet.iUnion fun hn₁ ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hm ↦ ?_
    have hPm : Measurable (fun ω ↦ (P m ω : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hP.measurable m (hn₁.trans hm))
    exact (measurableSet_le measurable_const hPm).inter (measurableSet_le hPm measurable_const)
  have hprob_ge : ∀ ε > 0, 1 - ε ≤ μ.real G := by
    intro ε hε
    obtain ⟨δ_up, th_up, hδ_up0, _, hth_up3, hblock_up⟩ := exists_params_upcrossing_blocked hu0
    obtain ⟨δ_dn, th_dn, hδ_dn0, _, hth_dn3, hblock_dn⟩ :=
      exists_params_downcrossing_blocked hu0 hu1
    let δ : ℝ := min δ_up δ_dn
    have hδ0 : 0 < δ := lt_min hδ_up0 hδ_dn0
    have hδ_le_up : δ ≤ δ_up := min_le_left _ _
    have hδ_le_dn : δ ≤ δ_dn := min_le_right _ _
    let th : ℕ := max th_up th_dn
    obtain ⟨n_c, hn_c⟩ :=
      annealed_concentration_P_sub_sum_inv_lamReal hP (by norm_num : (1 : ℝ) < 3 / 2) (half_pos hε)
    obtain ⟨n_k, hn_k⟩ := tightness_karamata_inv_lamReal_nat hP (half_pos hε) hδ0
    let n₀ : ℕ := max th (max n_c n_k)
    have hth_up_le : th_up ≤ n₀ := (le_max_left th_up th_dn).trans (le_max_left _ _)
    have hth_dn_le : th_dn ≤ n₀ := (le_max_right th_up th_dn).trans (le_max_left _ _)
    have hn_c_le : n_c ≤ n₀ := (le_max_left n_c n_k).trans (le_max_right _ _)
    have hn_k_le : n_k ≤ n₀ := (le_max_right n_c n_k).trans (le_max_right _ _)
    have hn₀3 : 3 ≤ n₀ := hth_up3.trans hth_up_le
    let A_c : Set Ω := {ω | ∀ n > n_c,
      |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω| ≤
        Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ))}
    let A_k : Set Ω := {ω | ∀ n > n_k,
      1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
        (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ≤ 1 + δ}
    let W : Set Ω := {ω | (∀ j ≥ 1, 2 ≤ P j ω) ∧ ∀ j : ℕ, 0 < lamReal P j ω}
    let B_up : Set Ω := {ω | ∀ n > n₀, (1 + u) * (n : ℝ) * Real.log (n : ℝ) < (P n ω : ℝ)}
    let B_dn : Set Ω := {ω | ∀ n > n₀, (P n ω : ℝ) < (1 - u) * (n : ℝ) * Real.log (n : ℝ)}
    have hA_c_meas : MeasurableSet A_c :=
      measurableSet_forall_abs_P_sub_sum_inv_lamReal_le hP (3 / 2 : ℝ) n_c
    have hA_k_meas : MeasurableSet A_k := measurableSet_karamata_inv_lamReal hP n_k δ
    have hA_cc : μ.real A_cᶜ ≤ ε / 2 := by
      change 1 - ε / 2 ≤ μ.real A_c at hn_c
      rw [measureReal_compl_eq_one_sub hA_c_meas]
      linarith [hn_c]
    have hA_kc : μ.real A_kᶜ ≤ ε / 2 := by
      change 1 - ε / 2 < μ.real A_k at hn_k
      rw [measureReal_compl_eq_one_sub hA_k_meas]
      linarith [hn_k]
    have hWc_null : μ Wᶜ = 0 := ae_iff.mp (hP.two_le_ae.and hP.lamReal_pos_ae)
    have hWc_real : μ.real Wᶜ = 0 := by simp [measureReal_def, hWc_null]
    have hB_up_real : μ.real B_up = 0 := probReal_forall_gt_one_add_mul_log_eq_zero hP hu0 n₀
    have hB_dn_real : μ.real B_dn = 0 := probReal_forall_lt_one_sub_mul_log_eq_zero hP hu0 n₀
    have hGc_sub : Gᶜ ⊆ Wᶜ ∪ B_up ∪ B_dn ∪ A_cᶜ ∪ A_kᶜ := by
      intro ω hωG
      by_cases hW : ω ∈ W
      · by_cases hBup : ω ∈ B_up
        · exact Or.inl (Or.inl (Or.inl (Or.inr hBup)))
        · by_cases hBdn : ω ∈ B_dn
          · exact Or.inl (Or.inl (Or.inr hBdn))
          · by_cases hAc : ω ∈ A_c
            · by_cases hAk : ω ∈ A_k
              · exfalso
                simp only [B_up, mem_ofPred_eq, not_forall, not_lt] at hBup
                simp only [B_dn, mem_ofPred_eq, not_forall, not_lt] at hBdn
                obtain ⟨n_up, hn_up, hP_up⟩ := hBup
                obtain ⟨n_dn, hn_dn, hP_dn⟩ := hBdn
                have hconc : ∀ n > n₀,
                    |(P n ω : ℝ) - ∑ k ∈ Finset.Icc 1 n,
                      ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹| ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
                  intro n hn
                  have hn_c_lt : n_c < n := hn_c_le.trans_lt hn
                  have hcn := hAc n hn_c_lt
                  simp only [rpow_three_quarters_eq_sqrt, lamReal_eq_lamPrefix_of_all] at hcn ⊢
                  exact hcn
                have hkar_up : ∀ n > n₀,
                    (1 - δ_up) * (n : ℝ) * ((lamPrefix n (fun j ↦ P j ω) : ℝ))⁻¹ ≤
                      ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹ := by
                  intro n hn
                  have hn_k_lt : n_k < n := hn_k_le.trans_lt hn
                  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                  have hden_pos : 0 < (n : ℝ) / lamReal P n ω := div_pos hn_pos (hW.2 n)
                  have hlo := (le_div_iff₀ hden_pos).mp (hAk n hn_k_lt).1
                  have hle_mul : (1 - δ_up) * ((n : ℝ) / lamReal P n ω) ≤
                      (1 - δ) * ((n : ℝ) / lamReal P n ω) :=
                    mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
                  have heq_l : (1 - δ_up) * (n : ℝ) *
                      ((lamPrefix n (fun j ↦ P j ω) : ℝ))⁻¹ =
                      (1 - δ_up) * ((n : ℝ) / lamReal P n ω) := by
                    rw [← lamReal_eq_lamPrefix_of_all]
                    ring
                  have heq_r : (∑ k ∈ Finset.Icc 1 n,
                      ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹) =
                      ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [lamReal_eq_lamPrefix_of_all]
                  rw [heq_l, heq_r]
                  exact hle_mul.trans hlo
                have hkar_dn : ∀ n > n₀,
                    ∑ k ∈ Finset.Icc 1 n, ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹ ≤
                      (1 + δ_dn) * (n : ℝ) * ((lamPrefix n (fun j ↦ P j ω) : ℝ))⁻¹ := by
                  intro n hn
                  have hn_k_lt : n_k < n := hn_k_le.trans_lt hn
                  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                  have hden_pos : 0 < (n : ℝ) / lamReal P n ω := div_pos hn_pos (hW.2 n)
                  have hhi := (div_le_iff₀ hden_pos).mp (hAk n hn_k_lt).2
                  have hle_mul : (1 + δ) * ((n : ℝ) / lamReal P n ω) ≤
                      (1 + δ_dn) * ((n : ℝ) / lamReal P n ω) :=
                    mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
                  have heq_r : (1 + δ_dn) * (n : ℝ) *
                      ((lamPrefix n (fun j ↦ P j ω) : ℝ))⁻¹ =
                      (1 + δ_dn) * ((n : ℝ) / lamReal P n ω) := by
                    rw [← lamReal_eq_lamPrefix_of_all]
                    ring
                  have heq_l : (∑ k ∈ Finset.Icc 1 n,
                      ((lamPrefix k (fun j ↦ P j ω) : ℝ))⁻¹) =
                      ∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω := by
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [lamReal_eq_lamPrefix_of_all]
                  rw [heq_l, heq_r]
                  exact hhi.trans hle_mul
                have hup := hblock_up hW.1 hth_up_le hconc hkar_up hn_up hP_up
                have hdn := hblock_dn hW.1 hth_dn_le hconc hkar_dn hn_dn hP_dn
                apply hωG
                refine ⟨max n_up n_dn, by omega, fun m hm ↦ ?_⟩
                exact ⟨hdn m ((le_max_right n_up n_dn).trans hm),
                  hup m ((le_max_left n_up n_dn).trans hm)⟩
              · exact Or.inr hAk
            · exact Or.inl (Or.inr hAc)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
    have hGc_le : μ.real Gᶜ ≤ ε := by
      calc μ.real Gᶜ
          ≤ μ.real (Wᶜ ∪ B_up ∪ B_dn ∪ A_cᶜ ∪ A_kᶜ) := measureReal_mono hGc_sub
        _ ≤ μ.real (Wᶜ ∪ B_up ∪ B_dn ∪ A_cᶜ) + μ.real A_kᶜ := measureReal_union_le _ _
        _ ≤ (μ.real (Wᶜ ∪ B_up ∪ B_dn) + μ.real A_cᶜ) + μ.real A_kᶜ :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ ((μ.real (Wᶜ ∪ B_up) + μ.real B_dn) + μ.real A_cᶜ) + μ.real A_kᶜ :=
            add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
        _ ≤ (((μ.real Wᶜ + μ.real B_up) + μ.real B_dn) + μ.real A_cᶜ) + μ.real A_kᶜ :=
            add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ (((0 + 0) + 0) + ε / 2) + ε / 2 := by linarith
        _ = ε := by ring
    rw [measureReal_compl_eq_one_sub hG_meas] at hGc_le
    linarith
  have hG_real_one : μ.real G = 1 := by
    have hle_one : μ.real G ≤ 1 :=
      (measureReal_mono (subset_univ G)).trans_eq probReal_univ
    refine le_antisymm hle_one ?_
    by_contra! hlt
    have hge := hprob_ge ((1 - μ.real G) / 2) (by linarith)
    linarith
  have hG_one : μ G = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ G), ← measureReal_def, hG_real_one,
      ENNReal.ofReal_one]
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hG_meas).mpr hG_one)

/-- **Theorem 1 (`\label{thm:1}`, `main.tex`, lines 121–126)**: for every renewal covering
process `(P_n)_{n ≥ 1}` of the natural numbers on `(Ω, μ)`,
`P_n / (n * log n) → 1` almost surely as `n → ∞`. -/
theorem tendsto_P_div_mul_log_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (P n ω : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 3))
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ m ≥ n₁,
      (1 - 2 * u k) * (m : ℝ) * Real.log (m : ℝ) ≤ (P m ω : ℝ) ∧
        (P m ω : ℝ) ≤ (1 + 2 * u k) * (m : ℝ) * Real.log (m : ℝ) := by
    rw [ae_all_iff]
    intro k
    have hu0 : 0 < u k := by dsimp [u]; positivity
    have hu1 : u k < 1 / 4 := by
      dsimp [u]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ae_eventually_mem_band hP hu0 hu1
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have h2u_lt : 2 * u k < ε := by
    have h1 : 2 * u k ≤ 1 / ((k : ℝ) + 1) := by
      have hrw : 2 * u k = 1 / ((k : ℝ) + 3) := by
        dsimp [u]; field_simp [(by positivity : ((k : ℝ) + 3) ≠ 0)]
      rw [hrw]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h1.trans_lt hk
  obtain ⟨n₁, _, hn₁⟩ := hω k
  refine ⟨max n₁ 3, fun m hm ↦ ?_⟩
  have hm_n₁ : n₁ ≤ m := (le_max_left n₁ 3).trans hm
  have hm3 : 3 ≤ m := (le_max_right n₁ 3).trans hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hden_pos : 0 < (m : ℝ) * Real.log (m : ℝ) := mul_pos hm_pos hlog_pos
  obtain ⟨hlo, hhi⟩ := hn₁ m hm_n₁
  have hdiv_lo : 1 - 2 * u k ≤ (P m ω : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hdiv_hi : (P m ω : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 + 2 * u k := by
    rw [div_le_iff₀ hden_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Specialization of Theorem 1 to the canonical coordinate process on
`(ℕ → ℕ, renewalCoveringMeasure)` constructed via Ionescu–Tulcea trajectory kernels. -/
theorem tendsto_P_div_mul_log_renewalCoveringMeasure_ae :
    ∀ᵐ ω ∂renewalCoveringMeasure,
      Tendsto (fun n : ℕ ↦ (ω n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) :=
  tendsto_P_div_mul_log_ae isRenewalCoveringProcess_renewalCoveringMeasure

/-- **Asymptotic generator-counting law (`main.tex`, line 138)**: for every renewal covering
process `(P_n)_{n ≥ 1}` on `(Ω, μ)`,
`|{k ∈ [1, n] : P_k ≤ n}| / (n / log n) → 1` almost surely as `n → ∞`. -/
theorem tendsto_card_P_le_div_div_log_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 1 n).filter (fun k ↦ P k ω ≤ n)).card : ℝ) /
        ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  filter_upwards [hP.first_ae, hP.strictMono_all_ae, tendsto_P_div_mul_log_ae hP]
    with ω h1 hmono hlim
  exact tendsto_card_le_div_div_log_one h1 hmono hlim

/-- Specialization of `tendsto_card_P_le_div_div_log_ae` to the canonical coordinate process on
`(ℕ → ℕ, renewalCoveringMeasure)`. -/
theorem tendsto_card_P_le_div_div_log_renewalCoveringMeasure_ae :
    ∀ᵐ ω ∂renewalCoveringMeasure, Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 1 n).filter (fun k ↦ ω k ≤ n)).card : ℝ) /
        ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 1) :=
  tendsto_card_P_le_div_div_log_ae isRenewalCoveringProcess_renewalCoveringMeasure

end StrongLaw

end Papers.arxiv_2405_05793
