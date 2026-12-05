module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Griffin Johnston, Vojtěch Rödl,
   Marcelo Sales, "Note on set representation of bounded degree hypergaphs", arXiv:2402.16984,
   https://arxiv.org/abs/2402.16984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Chernoff Sampling Lemma for Intersections of Random Subsets

This module proves the probabilistic intersection sampling lemma: for integers `2 ≤ m ≤ r`,
`ε ∈ (0, 1)`, and `p ∈ [0, 1]`, there exists `n₀` (depending only on `r`) such that for all
integers `n ≥ n₀` and `t ≥ 3 * (m + 1) * log n / (ε^2 * p^m)`, there exists a family
`(R_i)_{i ∈ [n]}` of subsets of `[t]` whose `l`-wise intersections have cardinality in
`[(1 - ε) * p^l * t, (1 + ε) * p^l * t]` for every `1 ≤ l ≤ m`.

## Main declarations

- `Papers.arxiv_2402_16984.chernoff_sampling_lemma`: existence of a family `(R_i)_{i ∈ Fin n}`
  of subsets of `Fin t` satisfying multiplicative `(1 ± ε)` concentration on all `l`-wise
  intersections (`1 ≤ l ≤ m`) whenever `n ≥ 2 * r + 1` and
  `t ≥ 3 * (m + 1) * log n / (ε^2 * p^m)`.

## Source correspondence

- `NoteonSetRepresentationofBoundedDegreeHypergraphs.tex`:
  - Section 2 (`Proof of Upper Bound`), Lemma 2.2 (Chernoff Sampling Lemma):
    `Papers.arxiv_2402_16984.chernoff_sampling_lemma`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Finset

namespace Papers.arxiv_2402_16984

private lemma ind_expectation_eq_pow {n : ℕ} (p₀ : unitInterval) (I : Finset (Fin n)) :
    ∫ v : Fin n → ℕ, (∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) = (p₀ : ℝ) ^ #I := by
  let ν : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)
  let f : Fin n → (Fin n → ℕ) → ℝ :=
    fun j v ↦ if j ∈ I then (if v j = 1 then (1 : ℝ) else 0) else 1
  have hf_eq : (fun v : Fin n → ℕ ↦ ∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0) =
      fun v ↦ ∏ j : Fin n, f j v := by
    ext v
    dsimp only [f]
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  have hf_indep : iIndepFun f ν := by
    have hbase : iIndepFun (fun (j : Fin n) (v : Fin n → ℕ) ↦ v j) ν :=
      iIndepFun_eval_pi_bernoulliMeasure (Fin n) p₀
    let g : Fin n → ℕ → ℝ := fun j k ↦ if j ∈ I then (if k = 1 then (1 : ℝ) else 0) else 1
    simpa [f, g, Function.comp_def] using hbase.comp g fun _ ↦ Measurable.of_discrete
  have hf_meas : ∀ j : Fin n, AEStronglyMeasurable (f j) ν := fun j ↦ by
    have hgj : Measurable (fun k : ℕ ↦ if j ∈ I then (if k = 1 then (1 : ℝ) else 0) else 1) :=
      Measurable.of_discrete
    exact (hgj.comp (measurable_pi_apply j)).aestronglyMeasurable
  rw [hf_eq, hf_indep.integral_fun_prod_eq_prod_integral hf_meas]
  have hsingle : ∀ j : Fin n, ∫ v, f j v ∂ν = if j ∈ I then (p₀ : ℝ) else 1 := by
    intro j
    by_cases hj : j ∈ I
    · simp only [f, hj, ↓reduceIte]
      have heval : ∫ v, (if v j = 1 then (1 : ℝ) else 0) ∂ν =
          ∫ k : ℕ, (if k = 1 then (1 : ℝ) else 0) ∂Ber((1 : ℕ), 0, p₀) := by
        dsimp only [ν]
        exact MeasureTheory.integral_comp_eval
          (μ := fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) (i := j)
          (f := fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0)
          Measurable.of_discrete.aestronglyMeasurable
      rw [heval, integral_bernoulliMeasure]
      simp
    · simp [f, hj]
  simp_rw [hsingle, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma measurable_ind {n : ℕ} (I : Finset (Fin n)) :
    Measurable (fun v : Fin n → ℕ ↦ ∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0) :=
  Finset.measurable_prod I fun j _ ↦
    (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun k ↦ if k = 1 then (1 : ℝ) else 0)).comp
      (measurable_pi_apply j)

private lemma ind_product_iIndepFun {t n : ℕ} (p₀ : unitInterval) (I : Finset (Fin n)) :
    iIndepFun (fun (x : Fin t) (ω : Fin t → Fin n → ℕ) ↦
        ∏ j ∈ I, if ω x j = 1 then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) :=
  iIndepFun_pi fun _ ↦ (measurable_ind I).aemeasurable

private lemma ind_product_aemeasurable {t n : ℕ} (p₀ : unitInterval) (I : Finset (Fin n))
    (x : Fin t) :
    AEMeasurable (fun ω : Fin t → Fin n → ℕ ↦ ∏ j ∈ I, if ω x j = 1 then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) :=
  ((measurable_ind I).comp (measurable_pi_apply x)).aemeasurable

private lemma ind_product_mem_Icc {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℕ) :
    (∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun j _ ↦ by split_ifs <;> norm_num, ?_⟩
  exact Finset.prod_le_one₀ (fun j _ ↦ by split_ifs <;> norm_num)
    fun j _ ↦ by split_ifs <;> norm_num

private lemma ind_product_eq_one_iff {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℕ) :
    (∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0) = if (∀ j ∈ I, v j = 1) then (1 : ℝ) else 0 := by
  classical
  split_ifs with h
  · refine Finset.prod_eq_one fun j hj ↦ ?_
    split_ifs with hj1
    · rfl
    · exact False.elim (hj1 (h j hj))
  · push Not at h
    rcases h with ⟨j, hj, hne⟩
    refine Finset.prod_eq_zero hj ?_
    split_ifs with hj1
    · exact False.elim (hne hj1)
    · rfl

private lemma card_filter_eq_sum_ind {t n : ℕ} (I : Finset (Fin n)) (ω : Fin t → Fin n → ℕ) :
    (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) =
      ∑ x : Fin t, ∏ j ∈ I, if ω x j = 1 then (1 : ℝ) else 0 := by
  classical
  simp_rw [ind_product_eq_one_iff, Finset.sum_boole]

private lemma failure_event_prob_le {n t m l : ℕ} {ε p : ℝ}
    (hlm : l ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : 1 ≤ n)
    (ht : 3 * ((m : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ m) ≤ t)
    (I : Finset (Fin n)) (hI : I.card = l) :
    let p₀ : unitInterval := ⟨p, hp0.le, hp1⟩
    let μ : Measure (Fin t → Fin n → ℕ) :=
      Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)
    μ.real {ω | ¬((1 - ε) * p ^ l * t ≤
        (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ∧
        (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ≤
          (1 + ε) * p ^ l * t)} ≤
      2 / (n : ℝ) ^ (m + 1) := by
  intro p₀ μ
  let X : Fin t → (Fin t → Fin n → ℕ) → ℝ :=
    fun x ω ↦ ∏ j ∈ I, if ω x j = 1 then (1 : ℝ) else 0
  have hX_indep : iIndepFun X μ := ind_product_iIndepFun p₀ I
  have hX_meas : ∀ x ∈ (Finset.univ : Finset (Fin t)), AEMeasurable (X x) μ :=
    fun x _ ↦ ind_product_aemeasurable p₀ I x
  have hX_mem : ∀ x ∈ (Finset.univ : Finset (Fin t)),
      ∀ᵐ ω ∂μ, X x ω ∈ Set.Icc (0 : ℝ) 1 := fun x _ ↦
    Filter.Eventually.of_forall fun ω ↦ ind_product_mem_Icc I (ω x)
  have hX_mean : ∀ x : Fin t, ∫ ω, X x ω ∂μ = p ^ l := fun x ↦ by
    have heval : ∫ ω, X x ω ∂μ =
        ∫ v : Fin n → ℕ, (∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) := by
      dsimp only [X, μ]
      exact MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin t ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)) (i := x)
        (f := fun v : Fin n → ℕ ↦ ∏ j ∈ I, if v j = 1 then (1 : ℝ) else 0)
        (measurable_ind I).aestronglyMeasurable
    rw [heval, ind_expectation_eq_pow p₀ I, hI]
  have hsum_mean : ∑ x ∈ (Finset.univ : Finset (Fin t)), μ[X x] = p ^ l * t := by
    simp_rw [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm]
  have hup_tail := hX_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three
    hX_meas hX_mem hε0.le hε1.le
  rw [hsum_mean] at hup_tail
  have hlow_tail := hX_indep.measureReal_sum_le_one_sub_mul_le_exp
    hX_meas hX_mem hε0.le
  rw [hsum_mean] at hlow_tail
  have hexp_bound : Real.exp (-(p ^ l * t) * ε ^ 2 / 3) ≤ 1 / (n : ℝ) ^ (m + 1) := by
    have hpow_le : p ^ m ≤ p ^ l := pow_le_pow_of_le_one hp0.le hp1 hlm
    have hmul_pos : 0 < ε ^ 2 * p ^ m := mul_pos (sq_pos_of_pos hε0) (pow_pos hp0 m)
    have hlog_le : 3 * ((m : ℝ) + 1) * Real.log n ≤ t * (ε ^ 2 * p ^ m) := by
      rwa [div_le_iff₀ hmul_pos] at ht
    have hlog_le' : 3 * ((m : ℝ) + 1) * Real.log n ≤ p ^ l * t * ε ^ 2 := by
      have h0 : 0 ≤ ε ^ 2 := sq_nonneg ε
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hmul_le : ε ^ 2 * p ^ m ≤ ε ^ 2 * p ^ l := mul_le_mul_of_nonneg_left hpow_le h0
      calc
        3 * ((m : ℝ) + 1) * Real.log n ≤ t * (ε ^ 2 * p ^ m) := hlog_le
        _ ≤ t * (ε ^ 2 * p ^ l) := mul_le_mul_of_nonneg_left hmul_le ht0
        _ = p ^ l * t * ε ^ 2 := by ring
    have hexp_arg : -(p ^ l * t) * ε ^ 2 / 3 ≤ -(((m + 1 : ℕ) : ℝ)) * Real.log n := by
      push_cast
      linarith
    calc
      Real.exp (-(p ^ l * t) * ε ^ 2 / 3)
        ≤ Real.exp (-(((m + 1 : ℕ) : ℝ)) * Real.log n) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 / (n : ℝ) ^ (m + 1) := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos (m + 1)),
            one_div]
  have hlow_exp_le : Real.exp (-(p ^ l * t) * ε ^ 2 / 2) ≤ Real.exp (-(p ^ l * t) * ε ^ 2 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have h0 : 0 ≤ p ^ l * t * ε ^ 2 := by positivity
    linarith
  have hsub :
      {ω : Fin t → Fin n → ℕ | ¬((1 - ε) * p ^ l * t ≤
          (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ∧
          (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ≤
            (1 + ε) * p ^ l * t)} ⊆
        {ω | ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω ≤ (1 - ε) * (p ^ l * t)} ∪
          {ω | (1 + ε) * (p ^ l * t) ≤ ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rw [not_and_or] at hω
    have hsum_eq : ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω =
        (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) := by
      simpa [X] using (card_filter_eq_sum_ind I ω).symm
    rw [hsum_eq]
    rcases hω with hlt | hgt
    · left
      linarith
    · right
      linarith
  calc
    μ.real {ω | ¬((1 - ε) * p ^ l * t ≤
        (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ∧
        (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ≤
          (1 + ε) * p ^ l * t)}
      ≤ μ.real ({ω | ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω ≤ (1 - ε) * (p ^ l * t)} ∪
          {ω | (1 + ε) * (p ^ l * t) ≤ ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω ≤ (1 - ε) * (p ^ l * t)} +
          μ.real {ω | (1 + ε) * (p ^ l * t) ≤ ∑ x ∈ (Finset.univ : Finset (Fin t)), X x ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(p ^ l * t) * ε ^ 2 / 2) + Real.exp (-(p ^ l * t) * ε ^ 2 / 3) :=
        add_le_add hlow_tail hup_tail
    _ ≤ 1 / (n : ℝ) ^ (m + 1) + 1 / (n : ℝ) ^ (m + 1) :=
        add_le_add (hlow_exp_le.trans hexp_bound) hexp_bound
    _ = 2 / (n : ℝ) ^ (m + 1) := by ring

/-- **Chernoff Sampling Lemma**: for any integer `r`, there exists `n₀ : ℕ` (depending only on
`r`) such that for all integers `2 ≤ m ≤ r`, parameters `ε ∈ (0, 1)` and `p ∈ [0, 1]`, and
integers `n ≥ n₀` and `t ≥ 3 * (m + 1) * log n / (ε^2 * p^m)`, there exists a family
`(R_i)_{i ∈ Fin n}` of subsets of `Fin t` whose `l`-wise intersections satisfy
`(1 - ε) * p^l * t ≤ |⋂_{j ∈ I} R_j| ≤ (1 + ε) * p^l * t` for every `1 ≤ l ≤ m` and every
`l`-element subset `I ⊆ Fin n`. -/
theorem chernoff_sampling_lemma (r : ℕ) :
    ∃ n₀ : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ r →
      ∀ {ε p : ℝ}, 0 < ε → ε < 1 → 0 ≤ p → p ≤ 1 →
      ∀ (n t : ℕ), n₀ ≤ n →
        3 * ((m : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ m) ≤ t →
        ∃ R : Fin n → Finset (Fin t),
          ∀ l : ℕ, 1 ≤ l → l ≤ m → ∀ I : Finset (Fin n), I.card = l →
            (1 - ε) * p ^ l * t ≤ (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ∧
            (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ≤ (1 + ε) * p ^ l * t := by
  refine ⟨2 * r + 1, fun m hm2 hmr {ε p} hε0 hε1 hp0 hp1 n t hn ht ↦ ?_⟩
  rcases hp0.eq_or_lt with rfl | hp_pos
  · refine ⟨fun _ ↦ ∅, fun l hl1 _ I hI ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hI ▸ hl1)
    have hemp : (Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, x ∈ (∅ : Finset (Fin t))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact Finset.notMem_empty x ((Finset.mem_filter.mp hx).2 j₀ hj₀)
    have hpow : (0 : ℝ) ^ l = 0 := zero_pow (Nat.ne_zero_of_lt hl1)
    rw [hemp, hpow]
    simp
  · let p₀ : unitInterval := ⟨p, hp0, hp1⟩
    let μ : Measure (Fin t → Fin n → ℕ) :=
      Measure.pi fun _ : Fin t ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p₀)
    have hn1 : 1 ≤ n := by omega
    let bad : Finset (Fin n) → Set (Fin t → Fin n → ℕ) := fun I ↦
      {ω | ¬((1 - ε) * p ^ I.card * t ≤
          (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ∧
          (#(Finset.univ.filter fun x : Fin t ↦ ∀ j ∈ I, ω x j = 1) : ℝ) ≤
            (1 + ε) * p ^ I.card * t)}
    let badSet : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Finset (Fin n))).filter fun I ↦ 1 ≤ I.card ∧ I.card ≤ m
    have hbad_prob : ∀ I ∈ badSet, μ.real (bad I) ≤ 2 / (n : ℝ) ^ (m + 1) := by
      intro I hI
      have hcard := (Finset.mem_filter.mp hI).2
      exact failure_event_prob_le hcard.2 hε0 hε1 hp_pos hp1 hn1 ht I rfl
    have hsum_card : ∑ l ∈ Finset.Icc 1 m, (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1)) < 1 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hterm : ∀ l ∈ Finset.Icc 1 m,
          (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1)) ≤ 2 / (n : ℝ) := by
        intro l hl
        have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
        have hch : (n.choose l : ℝ) ≤ (n : ℝ) ^ l := by
          exact_mod_cast Nat.choose_le_pow n l
        have hpow_l : (n : ℝ) ^ l ≤ (n : ℝ) ^ m := by
          exact pow_le_pow_right₀ (by exact_mod_cast hn1) hlm
        have hpow_m : (n : ℝ) ^ m * (2 / (n : ℝ) ^ (m + 1)) = 2 / (n : ℝ) := by
          rw [pow_succ]
          have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
        calc
          (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1))
            ≤ (n : ℝ) ^ m * (2 / (n : ℝ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right (hch.trans hpow_l) (by positivity)
          _ = 2 / (n : ℝ) := hpow_m
      have hsum_le : ∑ l ∈ Finset.Icc 1 m, (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1)) ≤
          (m : ℝ) * (2 / (n : ℝ)) := by
        calc
          ∑ l ∈ Finset.Icc 1 m, (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1))
            ≤ ∑ _l ∈ Finset.Icc 1 m, (2 / (n : ℝ)) := Finset.sum_le_sum hterm
          _ = (m : ℝ) * (2 / (n : ℝ)) := by
              simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hbound : (m : ℝ) * (2 / (n : ℝ)) < 1 := by
        rw [← mul_div_assoc, div_lt_one hn_pos]
        have hmr_cast : (m : ℝ) ≤ r := by exact_mod_cast hmr
        have hn_cast : (2 * r + 1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact hsum_le.trans_lt hbound
    have hbadSet_eq : badSet =
        (Finset.Icc 1 m).biUnion fun l ↦ (Finset.univ : Finset (Fin n)).powersetCard l := by
      ext I
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨I.card, ⟨h1, hm⟩, rfl⟩,
        fun ⟨l, ⟨h1, hm⟩, hl⟩ ↦ ⟨hl ▸ h1, hl ▸ hm⟩⟩
    have hunion_lt : μ.real (⋃ I ∈ badSet, bad I) < 1 := by
      calc
        μ.real (⋃ I ∈ badSet, bad I)
          ≤ ∑ I ∈ badSet, μ.real (bad I) := measureReal_biUnion_finset_le badSet bad
        _ ≤ ∑ _I ∈ badSet, (2 / (n : ℝ) ^ (m + 1)) := Finset.sum_le_sum hbad_prob
        _ = (badSet.card : ℝ) * (2 / (n : ℝ) ^ (m + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ l ∈ Finset.Icc 1 m, (n.choose l : ℝ) * (2 / (n : ℝ) ^ (m + 1)) := by
            rw [hbadSet_eq, Finset.card_biUnion]
            · push_cast
              simp_rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                Finset.sum_mul]
            · intro l₁ _ l₂ _ hne
              refine Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ hne ?_
              rw [← (Finset.mem_powersetCard.mp hI₁).2, (Finset.mem_powersetCard.mp hI₂).2]
        _ < 1 := hsum_card
    have hcompl_ne : (⋃ I ∈ badSet, bad I)ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      rw [hemp, probReal_univ] at hunion_lt
      exact lt_irrefl (1 : ℝ) hunion_lt
    obtain ⟨ω, hω⟩ := hcompl_ne
    refine ⟨fun i ↦ Finset.univ.filter fun x : Fin t ↦ ω x i = 1, fun l hl1 hlm I hI ↦ ?_⟩
    have hnot_bad : ω ∉ bad I := fun hmem ↦
      hω (Set.mem_iUnion₂.mpr
        ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI ▸ hl1, hI ▸ hlm⟩, hmem⟩)
    dsimp only [bad, Set.mem_ofPred_eq] at hnot_bad
    push Not at hnot_bad
    simpa [hI] using hnot_bad

end Papers.arxiv_2402_16984
