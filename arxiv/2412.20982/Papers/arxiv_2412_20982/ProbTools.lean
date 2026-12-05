module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import PaperLib.Probability.Distributions.CountConvergence
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Tools and Asymptotic Helpers for `arXiv:2412.20982v4`

This module formalizes the probabilistic inequalities and Poisson-limit criteria of Section 2
(`\label{sec:pre}`, `main.tex` L329–396) of `arXiv:2412.20982v4`,
instantiating canonical `PaperLib` theorems (`CorrelationInequality`, `SetBernoulli.Janson`,
`SetBernoulli.SecondMoment`, `Moments.Central`, and `Distributions.CountConvergence`), together
with shared asymptotic helpers used in the critical probability bounds.

## Main declarations

* `Papers.arxiv_2412_20982.lemma_fkg_upper`, `lemma_fkg_lower`, `lemma_fkg_biInter_lower`:
  FKG inequalities on Bernoulli product configurations.
* `Papers.arxiv_2412_20982.lemma_janson`, `lemma_janson_bernoulliHomMeasure`:
  Janson--Łuczak--Ruciński lower-tail inequalities.
* `Papers.arxiv_2412_20982.factorialMoment_sum_indicator_eq_inj`,
  `tendsto_probReal_eq_poissonMeasure_of_factorialMoment`,
  `rmk_random_graphs_factorial`, `thm_random_graphs_poisson`:
  factorial-moment expansion for sums of indicators and Frieze--Karoński binomial/factorial
  moment criteria for convergence to a Poisson distribution (`\label{thm:random graphs}` and
  `\label{rmk:random graphs}`).
* `Papers.arxiv_2412_20982.tendsto_choose_sub_div_pow`, `tendsto_one_sub_pow_exp`,
  `tendsto_two_pow_neg_mul_pow_zero`: shared asymptotic limit helpers.
-/

public section

namespace Papers.arxiv_2412_20982

open Filter Finset MeasureTheory ProbabilityTheory Real unitInterval
open scoped BigOperators ENNReal NNReal Nat Topology

/-! ### FKG inequality -/

/-- FKG inequality for two increasing (upper-set) events on Bernoulli site configurations over
`Fin n → Bool`. -/
theorem lemma_fkg_upper {n : ℕ} (p : unitInterval)
    {A B : Set ((Fin n → Bool) → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (bernoulliHomMeasure (Fin n → Bool) p).real A *
        (bernoulliHomMeasure (Fin n → Bool) p).real B ≤
      (bernoulliHomMeasure (Fin n → Bool) p).real (A ∩ B) := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ ↦ p) hA hB
    (measurableSet_configEvent A) (measurableSet_configEvent B)

/-- FKG inequality for two decreasing (lower-set) events on Bernoulli site configurations over
`Fin n → Bool`. -/
theorem lemma_fkg_lower {n : ℕ} (p : unitInterval)
    {A B : Set ((Fin n → Bool) → Bool)} (hA : IsLowerSet A) (hB : IsLowerSet B) :
    (bernoulliHomMeasure (Fin n → Bool) p).real A *
        (bernoulliHomMeasure (Fin n → Bool) p).real B ≤
      (bernoulliHomMeasure (Fin n → Bool) p).real (A ∩ B) := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet (fun _ ↦ p) hA hB
    (measurableSet_configEvent A) (measurableSet_configEvent B)

/-- Finite-family FKG inequality for decreasing (lower-set) events on Bernoulli site
configurations over `Fin n → Bool`: `∏ i ∈ s, P(B i) ≤ P(⋂ i ∈ s, B i)`. -/
theorem lemma_fkg_biInter_lower {n : ℕ} {α : Type*} (p : unitInterval)
    (s : Finset α) {B : α → Set ((Fin n → Bool) → Bool)}
    (hB : ∀ i ∈ s, IsLowerSet (B i)) :
    ∏ i ∈ s, (bernoulliHomMeasure (Fin n → Bool) p).real (B i) ≤
      (bernoulliHomMeasure (Fin n → Bool) p).real (⋂ i ∈ s, B i) := by
  rw [bernoulliHomMeasure_def]
  have hprod := prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet
    (fun _ ↦ p) s (A := fun i ↦ (B i)ᶜ)
    (fun i hi ↦ (hB i hi).compl) (fun i _ ↦ measurableSet_configEvent (B i)ᶜ)
  have hterm : ∀ i ∈ s,
      1 - (bernoulliProdMeasure (fun _ : Fin n → Bool ↦ p)).real (B i)ᶜ =
        (bernoulliProdMeasure (fun _ : Fin n → Bool ↦ p)).real (B i) := fun i _ ↦ by
    rw [probReal_compl_eq_one_sub (measurableSet_configEvent (B i))]
    ring
  have hrhs :
      1 - (bernoulliProdMeasure (fun _ : Fin n → Bool ↦ p)).real (⋃ i ∈ s, (B i)ᶜ) =
        (bernoulliProdMeasure (fun _ : Fin n → Bool ↦ p)).real (⋂ i ∈ s, B i) := by
    rw [← Set.compl_iInter₂, probReal_compl_eq_one_sub (measurableSet_configEvent _)]
    ring
  rw [Finset.prod_congr rfl hterm, hrhs] at hprod
  exact hprod

/-! ### Janson inequality -/

/-- Janson--Łuczak--Ruciński lower-tail inequality for subset inclusion events under
`setBer(u, p)`. -/
theorem lemma_janson {ι α : Type*} (u : Set ι) (p : unitInterval) (s : Finset α)
    (A : α → Finset ι) :
    let μ := jansonMean u p s A
    let Δ := jansonDelta u p s A
    (Δ ≤ μ → (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (A i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-μ + Δ)) ∧
    (μ ≤ Δ → (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (A i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-μ ^ 2 / (μ + 2 * Δ))) := by
  intro μ Δ
  refine ⟨fun _ ↦ ?_, fun hμΔ ↦ ?_⟩
  · have h1 := janson_exp_sub_half_delta_le u p s A
    have hΔ0 : 0 ≤ Δ := jansonDelta_nonneg u p s A
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  · have hΔ0 : 0 ≤ Δ := jansonDelta_nonneg u p s A
    have hμ0 : 0 ≤ μ := jansonMean_nonneg u p s A
    by_cases hΔ : Δ = 0
    · have hμ_zero : μ = 0 := by linarith
      rw [hΔ, hμ_zero]
      simp [measureReal_le_one]
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm hΔ)
      refine (janson_exp_sq_div_two_delta_le u p s A hΔ_pos hμΔ).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) (by linarith)

/-- Janson's first exponential lower-tail inequality specialized to `bernoulliHomMeasure` and
`subsetInfectedEvent`. -/
theorem lemma_janson_bernoulliHomMeasure {n : ℕ} (p : unitInterval)
    (s : Finset (Finset (Fin n → Bool))) :
    (bernoulliHomMeasure (Fin n → Bool) p).real (⋂ T ∈ s, (subsetInfectedEvent T)ᶜ) ≤
      Real.exp (-jansonMean Set.univ p s id + jansonDelta Set.univ p s id / 2) := by
  let f : ((Fin n → Bool) → Bool) → Set (Fin n → Bool) := fun ω ↦ {v | ω v = true}
  have hf : (bernoulliHomMeasure (Fin n → Bool) p).map f = setBer(Set.univ, p) :=
    map_trueSet_bernoulliHomMeasure_eq_setBernoulli (Fin n → Bool) p
  have hm_f : Measurable f := (trueSetMeasurableEquiv (Fin n → Bool)).measurable
  have hm_ev : MeasurableSet (⋂ T ∈ s, {S : Set (Fin n → Bool) | (T : Set _) ⊆ S}ᶜ) :=
    s.measurableSet_biInter fun T _ ↦ (measurableSet_subset_finset T).compl
  have hpre : (⋂ T ∈ s, (subsetInfectedEvent T)ᶜ) =
      f ⁻¹' (⋂ T ∈ s, {S : Set (Fin n → Bool) | (T : Set _) ⊆ S}ᶜ) := by
    ext ω
    simp [f, Set.subset_def]
  rw [hpre, MeasureTheory.measureReal_def, ← Measure.map_apply hm_f hm_ev, hf,
    ← MeasureTheory.measureReal_def]
  exact janson_exp_sub_half_delta_le Set.univ p s id

/-! ### Factorial moments and Poisson convergence -/

private lemma card_inj_piFinset_eq_descFactorial {κ : Type*} [DecidableEq κ]
    (U : Finset κ) (r : ℕ) :
    ((Fintype.piFinset fun _ : Fin r ↦ U).filter Function.Injective).card =
      U.card.descFactorial r := by
  classical
  let injSet : Finset (Fin r → κ) :=
    (Fintype.piFinset fun _ : Fin r ↦ U).filter Function.Injective
  let embed : ∀ t : Finset κ, Finset (Fin r → κ) :=
    fun t ↦ Finset.univ.image fun e : Fin r ≃ t ↦ fun j ↦ (e j).1
  have hembed_inj : ∀ t : Finset κ,
      Function.Injective (fun e : Fin r ≃ t ↦ (fun j ↦ (e j).1)) := by
    intro t e₁ e₂ heq
    ext j
    exact congrFun heq j
  have hbi : (U.powersetCard r).biUnion embed = injSet := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, embed, Finset.mem_image,
      Finset.mem_univ, true_and, injSet, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨t, ⟨htU, _⟩, e, rfl⟩
      exact ⟨fun j ↦ htU (e j).2, Subtype.val_injective.comp e.injective⟩
    · rintro ⟨hfU, hfinj⟩
      refine ⟨Finset.univ.image f, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hfU j
      · rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      · let g : Fin r → Finset.univ.image f :=
          fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
        have hg_bij : Function.Bijective g := by
          refine ⟨fun j₁ j₂ h ↦ hfinj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact ⟨j, rfl⟩
        exact ⟨Equiv.ofBijective g hg_bij, rfl⟩
  have hdisj : Set.PairwiseDisjoint (U.powersetCard r : Set (Finset κ)) embed := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro f hf₁ hf₂
    simp only [embed, Finset.mem_image, Finset.mem_univ, true_and] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, rfl⟩
    rcases hf₂ with ⟨e₂, heq⟩
    apply hne
    ext x
    constructor <;> intro hx
    · obtain ⟨j, hj⟩ := e₁.surjective ⟨x, hx⟩
      have hval : (e₂ j).1 = x := by
        have := congrFun heq j
        rw [hj] at this
        dsimp only at this
        exact this
      exact hval ▸ (e₂ j).2
    · obtain ⟨j, hj⟩ := e₂.surjective ⟨x, hx⟩
      have hval : (e₁ j).1 = x := by
        have := congrFun heq j
        rw [hj] at this
        dsimp only at this
        exact this.symm
      exact hval ▸ (e₁ j).2
  have hcard_fiber : ∀ t ∈ U.powersetCard r, (embed t).card = r ! := by
    intro t ht
    have ht_card : Fintype.card t = r := by
      simpa using (Finset.mem_powersetCard.mp ht).2
    let e0 : Fin r ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
    have hequiv : (Fin r ≃ t) ≃ Equiv.Perm (Fin r) :=
      Equiv.equivCongr (Equiv.refl (Fin r)) e0.symm
    dsimp only [embed]
    rw [Finset.card_image_of_injective _ (hembed_inj t), Finset.card_univ,
      Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]
  change injSet.card = _
  rw [← hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber, Finset.sum_const,
    smul_eq_mul, Finset.card_powersetCard, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- The `r`-th falling-factorial moment of a sum of measurable indicator random variables equals
the sum of intersection probabilities over injective `r`-tuples of indices. -/
theorem factorialMoment_sum_indicator_eq_inj {Ω κ : Type*} [MeasurableSpace Ω]
    [DecidableEq κ] (P : Measure Ω) [IsFiniteMeasure P] (s : Finset κ) (A : κ → Set Ω)
    (hA : ∀ a ∈ s, MeasurableSet (A a)) (r : ℕ) :
    factorialMoment (fun ω ↦ ((∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ)) r P =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ s).filter Function.Injective,
        P.real (⋂ j : Fin r, A (f j)) := by
  classical
  rw [factorialMoment_def]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  let injAll : Finset (Fin r → κ) :=
    (Fintype.piFinset fun _ : Fin r ↦ s).filter Function.Injective
  have hpt : ∀ ω : Ω,
      (((∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω : ℕ).descFactorial r : ℕ) : ℝ) =
        ∑ f ∈ injAll, (⋂ j : Fin r, A (f j)).indicator (1 : Ω → ℝ) ω := by
    intro ω
    let U : Finset κ := s.filter fun a ↦ ω ∈ A a
    have hsum_eq : ∑ a ∈ s, (A a).indicator (1 : Ω → ℕ) ω = U.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : ω ∈ A a <;> simp [h]
    have hfilter :
        (Fintype.piFinset fun _ : Fin r ↦ U).filter Function.Injective =
          injAll.filter (fun f ↦ ω ∈ ⋂ j : Fin r, A (f j)) := by
      ext f
      simp only [injAll, Finset.mem_filter, Fintype.mem_piFinset, U, Set.mem_iInter, forall_and]
      tauto
    rw [hsum_eq, ← card_inj_piFinset_eq_descFactorial U r, hfilter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h : ω ∈ ⋂ j : Fin r, A (f j) <;> simp [h]
  simp_rw [hpt]
  have hint : ∀ f ∈ injAll,
      Integrable (fun ω ↦ (⋂ j : Fin r, A (f j)).indicator (1 : Ω → ℝ) ω) P := by
    intro f hf
    have hfs : ∀ j : Fin r, f j ∈ s :=
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1)
    have hm : MeasurableSet (⋂ j : Fin r, A (f j)) :=
      MeasurableSet.iInter fun j ↦ hA (f j) (hfs j)
    exact (integrable_const (1 : ℝ)).indicator hm
  rw [integral_finsetSum injAll hint]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfs : ∀ j : Fin r, f j ∈ s :=
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1)
  have hm : MeasurableSet (⋂ j : Fin r, A (f j)) :=
    MeasurableSet.iInter fun j ↦ hA (f j) (hfs j)
  exact integral_indicator_one hm

private lemma bonferroni_alt_sum (Z q M : ℕ) :
    ∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * ((Z.choose (q + k) * (q + k).choose q : ℕ) : ℝ) =
      if Z = q then 1 else if Z < q then 0
        else (-1 : ℝ) ^ M * (Z.choose q : ℝ) * ((Z - q - 1).choose M : ℝ) := by
  have hmul : ∀ k : ℕ,
      Z.choose (q + k) * (q + k).choose q = Z.choose q * (Z - q).choose k := by
    intro k
    have h := Nat.choose_mul (n := Z) (k := q + k) (s := q) (Nat.le_add_right q k)
    simpa [Nat.add_sub_cancel_left] using h
  simp_rw [hmul, Nat.cast_mul, mul_left_comm ((-1 : ℝ) ^ _), ← Finset.mul_sum]
  rcases lt_trichotomy Z q with hlt | rfl | hgt
  · have hzq : Z.choose q = 0 := Nat.choose_eq_zero_of_lt hlt
    split_ifs <;> try omega
    rw [hzq, Nat.cast_zero, zero_mul]
  · have hsum : ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * (((Z - Z).choose k : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_range_succ']
      simp
    split_ifs <;> try omega
    rw [Nat.choose_self, Nat.cast_one, one_mul, hsum]
  · split_ifs <;> try omega
    let m : ℕ := Z - q
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hgt
    have hind : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((m.choose k : ℕ) : ℝ) =
          (-1 : ℝ) ^ N * (((m - 1).choose N : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hpascal : m.choose (N + 1) = (m - 1).choose N + (m - 1).choose (N + 1) := by
          have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
          nth_rw 1 [hm1]
          exact Nat.choose_succ_succ (m - 1) N
        rw [hpascal, Nat.cast_add, pow_succ]
        ring
    rw [hind M]
    dsimp only [m]
    ring

private lemma descFactorial_div_factorial_eq_choose_mul (Z q k : ℕ) :
    ((Z.descFactorial (q + k) : ℕ) : ℝ) / ((q ! : ℝ) * (k ! : ℝ)) =
      ((Z.choose (q + k) * (q + k).choose q : ℕ) : ℝ) := by
  have h1 : Z.descFactorial (q + k) = (q + k)! * Z.choose (q + k) :=
    Nat.descFactorial_eq_factorial_mul_choose Z (q + k)
  have h2 : (q + k).choose q * q ! * k ! = (q + k)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q k)
  have hden : (q ! : ℝ) * (k ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  exact_mod_cast (by
    calc Z.descFactorial (q + k)
        = (q + k)! * Z.choose (q + k) := h1
      _ = ((q + k).choose q * q ! * k !) * Z.choose (q + k) := by rw [h2]
      _ = (Z.choose (q + k) * (q + k).choose q) * (q ! * k !) := by ring)

private lemma hasSum_neg_pow_div_factorial_exp (lam : ℝ) :
    HasSum (fun k : ℕ ↦ (-lam) ^ k / (k ! : ℝ)) (Real.exp (-lam)) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-lam)

/-- Alternating Bonferroni truncation criterion: convergence of all factorial moments of `S n`
to `lam ^ k` implies convergence of each point probability `P(S n = j)` to the Poisson mass
`exp (-lam) * lam ^ j / j!`. -/
theorem tendsto_probReal_eq_poissonMeasure_of_factorialMoment {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (S : ∀ n, Ω n → ℕ)
    (hS : ∀ n, AEMeasurable (S n) (μ n))
    (hint : ∀ k ≥ 1, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ((S n ω).descFactorial k : ℝ)) (μ n))
    (lam : ℝ≥0)
    (hfac : ∀ k ≥ 1, Tendsto (fun n ↦ factorialMoment (fun ω ↦ (S n ω : ℝ)) k (μ n)) atTop
      (𝓝 ((lam : ℝ) ^ k))) (j : ℕ) :
    Tendsto (fun n ↦ (μ n).real {ω | S n ω = j}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ))) := by
  let bonf : ℕ → ℕ → ℝ := fun M n ↦
    ∑ k ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ)) *
        factorialMoment (fun ω ↦ (S n ω : ℝ)) (j + k) (μ n)
  let bonfLim : ℕ → ℝ := fun M ↦
    ((lam : ℝ) ^ j / (j ! : ℝ)) * ∑ k ∈ Finset.range (M + 1), (-(lam : ℝ)) ^ k / (k ! : ℝ)
  have hint_ev : ∀ M : ℕ, ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (M + 1),
        Integrable (fun ω ↦ ((S n ω).descFactorial (j + k) : ℝ)) (μ n) := by
    intro M
    refine (Filter.eventually_all_finset (Finset.range (M + 1))).mpr fun k _ ↦ ?_
    by_cases hjk : j + k = 0
    · rw [hjk]
      exact Eventually.of_forall fun _ ↦ by simp
    · exact hint (j + k) (Nat.pos_of_ne_zero hjk)
  have hbonf_tend : ∀ M : ℕ, Tendsto (bonf M) atTop (𝓝 (bonfLim M)) := by
    intro M
    have hterm : ∀ k ∈ Finset.range (M + 1),
        Tendsto (fun n ↦ (-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ)) *
          factorialMoment (fun ω ↦ (S n ω : ℝ)) (j + k) (μ n)) atTop
          (𝓝 ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ)) * (lam : ℝ) ^ (j + k))) := by
      intro k _
      refine tendsto_const_nhds.mul ?_
      by_cases hjk : j + k = 0
      · rw [hjk, pow_zero]
        exact tendsto_const_nhds.congr fun n ↦ (factorialMoment_zero_right_prob _ (μ n)).symm
      · exact hfac (j + k) (Nat.pos_of_ne_zero hjk)
    have hsum := tendsto_finsetSum (Finset.range (M + 1)) hterm
    have hlim_eq : (∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ)) * (lam : ℝ) ^ (j + k)) = bonfLim M := by
      dsimp only [bonfLim]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add, neg_eq_neg_one_mul, mul_pow]
      ring
    exact hlim_eq ▸ hsum
  have hbonf_eq : ∀ M : ℕ, ∀ᶠ n in atTop,
      bonf M n = ∫ ω, (∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) ∂μ n := by
    intro M
    filter_upwards [hint_ev M] with n hn
    have hterm_int : ∀ k ∈ Finset.range (M + 1),
        Integrable (fun ω ↦ (-1 : ℝ) ^ k *
          (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) (μ n) := by
      intro k hk
      have hdesc : Integrable (fun ω ↦ ((S n ω).descFactorial (j + k) : ℝ)) (μ n) := hn k hk
      have hrew : (fun ω ↦ (-1 : ℝ) ^ k *
          (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) =
          fun ω ↦ ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
            ((S n ω).descFactorial (j + k) : ℝ) := by
        funext ω
        rw [← descFactorial_div_factorial_eq_choose_mul (S n ω) j k]
        ring
      rw [hrew]
      exact hdesc.const_mul _
    rw [integral_finsetSum (Finset.range (M + 1)) hterm_int]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrew : (fun ω ↦ (-1 : ℝ) ^ k *
        (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) =
        fun ω ↦ ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
          ((S n ω).descFactorial (j + k) : ℝ) := by
      funext ω
      rw [← descFactorial_div_factorial_eq_choose_mul (S n ω) j k]
      ring
    rw [hrew, integral_const_mul, ← factorialMoment_natCast (S n) (j + k) (μ n)]
  have hind_eq : ∀ n : ℕ,
      (μ n).real {ω | S n ω = j} =
        ∫ ω, (if S n ω = j then (1 : ℝ) else 0) ∂μ n := by
    intro n
    let g : Ω n → ℕ := (hS n).mk (S n)
    have hsg : S n =ᵐ[μ n] g := (hS n).ae_eq_mk
    have hm : MeasurableSet {ω | g ω = j} :=
      (measurableSet_singleton j).preimage (hS n).measurable_mk
    have hset : {ω | S n ω = j} =ᵐ[μ n] {ω | g ω = j} := by
      filter_upwards [hsg] with ω hω
      simp [hω]
    rw [measureReal_congr hset, ← integral_indicator_one hm]
    refine integral_congr_ae ?_
    filter_upwards [hsg] with ω hω
    by_cases h : g ω = j <;> simp [hω, h]
  have hind_int : ∀ n : ℕ,
      Integrable (fun ω ↦ if S n ω = j then (1 : ℝ) else 0) (μ n) := by
    intro n
    have hae : AEStronglyMeasurable (fun ω ↦ if S n ω = j then (1 : ℝ) else 0) (μ n) :=
      ((measurable_of_countable fun m : ℕ ↦ if m = j then (1 : ℝ) else 0).comp_aemeasurable
        (hS n)).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hae (ae_of_all _ fun ω ↦ ?_)
    split_ifs <;> norm_num
  have hle_even : ∀ K : ℕ, ∀ᶠ n in atTop,
      ((μ n).real {ω | S n ω = j} : EReal) ≤ (bonf (2 * K) n : EReal) := by
    intro K
    filter_upwards [hbonf_eq (2 * K), hint_ev (2 * K)] with n hbeq hintn
    rw [EReal.coe_le_coe_iff, hind_eq n, hbeq]
    refine integral_mono (hind_int n) (integrable_finsetSum _ fun k hk ↦ ?_) fun ω ↦ ?_
    · have hrew : (fun ω ↦ (-1 : ℝ) ^ k *
          (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) =
          fun ω ↦ ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
            ((S n ω).descFactorial (j + k) : ℝ) := by
        funext ω
        rw [← descFactorial_div_factorial_eq_choose_mul (S n ω) j k]
        ring
      rw [hrew]
      exact (hintn k hk).const_mul _
    · dsimp only
      rw [bonferroni_alt_sum]
      split_ifs with h1 h2
      · exact le_rfl
      · exact le_rfl
      · simp only [pow_mul, neg_one_sq, one_pow, one_mul]
        positivity
  have hge_odd : ∀ K : ℕ, ∀ᶠ n in atTop,
      (bonf (2 * K + 1) n : EReal) ≤ ((μ n).real {ω | S n ω = j} : EReal) := by
    intro K
    filter_upwards [hbonf_eq (2 * K + 1), hint_ev (2 * K + 1)] with n hbeq hintn
    rw [EReal.coe_le_coe_iff, hind_eq n, hbeq]
    refine integral_mono (integrable_finsetSum _ fun k hk ↦ ?_) (hind_int n) fun ω ↦ ?_
    · have hrew : (fun ω ↦ (-1 : ℝ) ^ k *
          (((S n ω).choose (j + k) * (j + k).choose j : ℕ) : ℝ)) =
          fun ω ↦ ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
            ((S n ω).descFactorial (j + k) : ℝ) := by
        funext ω
        rw [← descFactorial_div_factorial_eq_choose_mul (S n ω) j k]
        ring
      rw [hrew]
      exact (hintn k hk).const_mul _
    · dsimp only
      rw [bonferroni_alt_sum]
      split_ifs with h1 h2
      · exact le_rfl
      · exact le_rfl
      · have hneg : (-1 : ℝ) ^ (2 * K + 1) = -1 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        rw [hneg]
        have hnn : 0 ≤
          (1 : ℝ) * ((S n ω).choose j : ℝ) * (((S n ω) - j - 1).choose (2 * K + 1) : ℝ) := by
          positivity
        linarith
  have hlim_bonf : Tendsto bonfLim atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ))) := by
    have hsum := ((hasSum_neg_pow_div_factorial_exp (lam : ℝ)).tendsto_sum_nat).const_mul
      ((lam : ℝ) ^ j / (j ! : ℝ))
    have hshift : Tendsto (fun M : ℕ ↦ bonfLim M) atTop
        (𝓝 (((lam : ℝ) ^ j / (j ! : ℝ)) * Real.exp (-(lam : ℝ)))) :=
      (hsum.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
    have heq : ((lam : ℝ) ^ j / (j ! : ℝ)) * Real.exp (-(lam : ℝ)) =
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ) := by ring
    exact heq ▸ hshift
  have hL : Tendsto (fun K : ℕ ↦ (bonfLim (2 * K + 1) : EReal)) atTop
      (𝓝 ((Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hlim_bonf.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩))
  have hU : Tendsto (fun K : ℕ ↦ (bonfLim (2 * K) : EReal)) atTop
      (𝓝 ((Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hlim_bonf.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩))
  exact EReal.tendsto_coe.mp (tendsto_of_eventually_truncation_sandwich hge_odd hle_even
    (fun K ↦ EReal.tendsto_coe.mpr (hbonf_tend (2 * K + 1)))
    (fun K ↦ EReal.tendsto_coe.mpr (hbonf_tend (2 * K)))
    hL hU)

/-- Method of factorial moments: if all factorial moments
$\mathbb{E}[(S_n)_k]$ converge to $\lambda^k$ ($k \ge 1$), then $\mathbb{P}(S_n = j) \to
e^{-\lambda}\lambda^j/j!$ for every $j \ge 0$ and $S_n \Rightarrow \mathrm{Poisson}(\lambda)$. -/
theorem rmk_random_graphs_factorial {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (S : ∀ n, Ω n → ℕ)
    (hS : ∀ n, AEMeasurable (S n) (μ n))
    (hint : ∀ k ≥ 1, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ((S n ω).descFactorial k : ℝ)) (μ n))
    (lam : ℝ≥0)
    (hfac : ∀ k ≥ 1, Tendsto (fun n ↦ factorialMoment (fun ω ↦ (S n ω : ℝ)) k (μ n)) atTop
      (𝓝 ((lam : ℝ) ^ k))) :
    (∀ j : ℕ, Tendsto (fun n ↦ (μ n).real {ω | S n ω = j}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
    TendstoInDistribution S atTop id μ (poissonMeasure lam) := by
  have hsing := tendsto_probReal_eq_poissonMeasure_of_factorialMoment μ S hS hint lam hfac
  refine ⟨hsing, ?_⟩
  rw [tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton hS aemeasurable_id]
  intro j
  rw [Set.preimage_id, poissonMeasure_real_singleton]
  exact hsing j

/-- Method of binomial moments (`\label{thm:random graphs}`, Frieze--Karoński): if all binomial
moments $\mathbb{E}\binom{S_n}{k}$ converge to $\lambda^k/k!$ ($k \ge 1$), then
$\mathbb{P}(S_n = j) \to e^{-\lambda}\lambda^j/j!$ for every $j \ge 0$ and
$S_n \Rightarrow \mathrm{Poisson}(\lambda)$. -/
theorem thm_random_graphs_poisson {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (S : ∀ n, Ω n → ℕ)
    (hS : ∀ n, AEMeasurable (S n) (μ n))
    (hint : ∀ k ≥ 1, ∀ᶠ n in atTop, Integrable (fun ω ↦ ((S n ω).choose k : ℝ)) (μ n))
    (lam : ℝ≥0)
    (hbin : ∀ k ≥ 1, Tendsto (fun n ↦ ∫ ω, ((S n ω).choose k : ℝ) ∂μ n) atTop
      (𝓝 ((lam : ℝ) ^ k / (k.factorial : ℝ)))) :
    (∀ j : ℕ, Tendsto (fun n ↦ (μ n).real {ω | S n ω = j}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
    TendstoInDistribution S atTop id μ (poissonMeasure lam) := by
  have hint' : ∀ k ≥ 1, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ((S n ω).descFactorial k : ℝ)) (μ n) := by
    intro k hk
    filter_upwards [hint k hk] with n hn
    have hrew : (fun ω ↦ ((S n ω).descFactorial k : ℝ)) =
        fun ω ↦ (k ! : ℝ) * ((S n ω).choose k : ℝ) := by
      funext ω
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (S n ω) k
    rw [hrew]
    exact hn.const_mul _
  have hfac : ∀ k ≥ 1, Tendsto (fun n ↦ factorialMoment (fun ω ↦ (S n ω : ℝ)) k (μ n)) atTop
      (𝓝 ((lam : ℝ) ^ k)) := by
    intro k hk
    have hrew : (fun n ↦ factorialMoment (fun ω ↦ (S n ω : ℝ)) k (μ n)) =
        fun n ↦ (k ! : ℝ) * ∫ ω, ((S n ω).choose k : ℝ) ∂μ n := by
      funext n
      rw [factorialMoment_natCast]
      have hfun : (fun ω ↦ ((S n ω).descFactorial k : ℝ)) =
          fun ω ↦ (k ! : ℝ) * ((S n ω).choose k : ℝ) := by
        funext ω
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (S n ω) k
      rw [hfun, integral_const_mul]
    rw [hrew]
    have hlim := (hbin k hk).const_mul (k ! : ℝ)
    have hne : (k ! : ℝ) ≠ 0 := by positivity
    simpa only [mul_div_cancel₀ _ hne] using hlim
  exact rmk_random_graphs_factorial μ S hS hint' lam hfac

/-! ### Shared asymptotic helpers -/

/-- For fixed `a, m : ℕ`, `((n - a).choose m : ℝ) / (n : ℝ) ^ m → (m ! : ℝ)⁻¹` as `n → ∞`. -/
theorem tendsto_choose_sub_div_pow (a m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - a).choose m : ℝ) / (n : ℝ) ^ m) atTop
      (𝓝 ((m.factorial : ℝ)⁻¹)) := by
  have hprod : Tendsto (fun n : ℕ ↦
      ∏ i ∈ Finset.range m, (1 - ((a : ℝ) + (i : ℝ)) / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : ∀ i ∈ Finset.range m,
        Tendsto (fun n : ℕ ↦ 1 - ((a : ℝ) + (i : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      intro i _
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range m) h1
  have hdiv := hprod.div_const (m ! : ℝ)
  rw [one_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max (a + m) 1)] with n hn
  have hnam : a + m ≤ n := (le_max_left _ _).trans hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m ! : ℝ) ≠ 0 := by positivity
  have hchoose : ((n - a).choose m : ℝ) = ((n - a).descFactorial m : ℝ) / (m ! : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n - a) m
    rw [eq_div_iff hm0]
    exact_mod_cast (by rw [mul_comm]; exact h.symm)
  have hdesc : ((n - a).descFactorial m : ℝ) =
      ∏ i ∈ Finset.range m, ((n : ℝ) - ((a : ℝ) + (i : ℝ))) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  rw [hchoose, hdesc, div_div, mul_comm (m ! : ℝ), ← div_div]
  congr 1
  have hpow : (n : ℝ) ^ m = ∏ _i ∈ Finset.range m, (n : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hn0]

/-- Exponential limit `(1 - x n) ^ (N n) → exp (-lam)` when `x n ≥ 0`, `x n → 0`, and
`(N n : ℝ) * x n → lam`. -/
theorem tendsto_one_sub_pow_exp {x : ℕ → ℝ} {N : ℕ → ℕ} {lam : ℝ}
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n) (hx : Tendsto x atTop (𝓝 0))
    (hprod : Tendsto (fun n ↦ (N n : ℝ) * x n) atTop (𝓝 lam)) :
    Tendsto (fun n ↦ (1 - x n) ^ (N n)) atTop (𝓝 (Real.exp (-lam))) := by
  have hx_le : ∀ᶠ n in atTop, x n ≤ 1 / 2 := by
    have hI : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact (hx.eventually hI).mono fun n hn ↦ le_of_lt hn
  have hlog : Tendsto (fun n ↦ (N n : ℝ) * Real.log (1 - x n)) atTop (𝓝 (-lam)) := by
    have hlow : Tendsto (fun n ↦ -((N n : ℝ) * x n) / (1 - x n)) atTop (𝓝 (-lam)) := by
      have h := hprod.neg.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hx) (by norm_num)
      rw [sub_zero, div_one] at h
      exact h
    have hup : Tendsto (fun n ↦ -((N n : ℝ) * x n)) atTop (𝓝 (-lam)) := hprod.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hx0, hx_le] with n hxn0 hxnh
      have h1x : 0 < 1 - x n := by linarith
      have hinv : Real.log (1 - x n) ≥ -x n / (1 - x n) := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at hle
        have hsimp : (1 - x n)⁻¹ - 1 = x n / (1 - x n) := by field_simp [h1x.ne']; ring
        rw [neg_div]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (N n))
      linarith [show (N n : ℝ) * (-x n / (1 - x n)) = -((N n : ℝ) * x n) / (1 - x n) by ring]
    · filter_upwards [hx0, hx_le] with n _ hxnh
      have h1x : 0 < 1 - x n := by linarith
      have hle : Real.log (1 - x n) ≤ -x n := by
        linarith [Real.log_le_sub_one_of_pos h1x]
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (N n))
      linarith [show (N n : ℝ) * (-x n) = -((N n : ℝ) * x n) by ring]
  refine ((Real.continuous_exp.tendsto (-lam)).comp hlog).congr' ?_
  filter_upwards [hx_le] with n hxnh
  have h1x : 0 < 1 - x n := by linarith
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log h1x]

/-- Exponential decay `(2 : ℝ) ^ (-(c * n)) * n ^ d → 0` for any `c > 0` and `d : ℕ`. -/
theorem tendsto_two_pow_neg_mul_pow_zero {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Tendsto (fun n ↦ (2 : ℝ) ^ (-(c * (n : ℝ))) * (n : ℝ) ^ d) atTop (𝓝 0) := by
  let α : ℝ := c * Real.log 2
  have hα : 0 < α := mul_pos hc (Real.log_pos one_lt_two)
  have hlim : Tendsto (fun x : ℝ ↦
      ((α * x) ^ d * Real.exp (-(α * x))) / α ^ d) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      (tendsto_id.const_mul_atTop hα)
    simpa only [zero_div, Function.comp_apply, id_eq] using hcomp.div_const (α ^ d)
  have hcongr : ∀ x : ℝ,
      ((α * x) ^ d * Real.exp (-(α * x))) / α ^ d =
        (2 : ℝ) ^ (-(c * x)) * x ^ d := by
    intro x
    have hpow : (2 : ℝ) ^ (-(c * x)) = Real.exp (-(α * x)) := by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      dsimp only [α]
      ring
    rw [hpow, mul_pow]
    field_simp [hα.ne']
  exact hlim.congr hcongr

end Papers.arxiv_2412_20982
