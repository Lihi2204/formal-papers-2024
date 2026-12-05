module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galit Ashkenazi-Golan, János Flesch, Arkadi
   Predtetchinski, Eilon Solan, "Approximations of expectations under infinite product
   measures", arXiv:2404.07028, https://arxiv.org/abs/2404.07028. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07028.Defs
public import TauCeti.Probability.Process.Tail.Basic

import Papers.arxiv_2404_07028.ZeroOneLaw
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.Convergence

/-!
# Strong $\varepsilon$-Approximations of Infinite-Product Expectations

This module formalizes the reverse-martingale proof that strong $\varepsilon$-approximations have
full product measure for every $\varepsilon > 0$ (Theorem 6, `\label{thm.approx}`) together with
the counterexample showing that strong $0$-approximations need not exist (Example 7,
`\label{exno0}`) from Section 3 (`\label{section:results}`) of Galit Ashkenazi-Golan, János Flesch,
Arkadi Predtetchinski, and Eilon Solan, *Approximations of expectations under infinite product
measures* (`arXiv:2404.07028`, `main.tex`).

- **Reverse-martingale identification and convergence**:
  `ProbabilityTheory.condExp_tailFamily_ae_eq_integral_strongPrefixMeasure` identifies the
  conditional expectation $g_n = \mathbb{E}_\sigma[f \mid \mathscr{G}_n]$ onto the future coordinate
  $\sigma$-algebra $\mathscr{G}_n$ almost surely with the spliced expectation
  $x \mapsto \int y, f(y)\,d(\mathrm{strongPrefixMeasure}\,n\,\sigma\,x)$;
  `ProbabilityTheory.condExp_condExp_tailFamily_succ` records the reverse-martingale tower identity
  $\mathbb{E}_\sigma[g_n \mid \mathscr{G}_{n+1}] = g_{n+1}$; and
  `ProbabilityTheory.ae_tendsto_integral_strongPrefixMeasure` combines Lévy's downward convergence
  theorem with Kolmogorov's zero-one law on the tail $\sigma$-algebra to obtain almost-sure
  convergence to $\mathbb{E}_\sigma[f]$.
- **Full measure of strong $\varepsilon$-approximations (`\label{thm.approx}`)**:
  `ProbabilityTheory.ae_mem_strongApproxSet`,
  `ProbabilityTheory.infinitePi_strongApproxSet_eq_one`, and
  `ProbabilityTheory.toUniversallyMeasurable_infinitePi_strongApproxSet_eq_one` establish that
  $S_\varepsilon(\sigma, f)$ has product measure $1$ for every $\varepsilon > 0$ over arbitrary
  measurable coordinate spaces.
- **Obstruction at $\varepsilon = 0$ (`\label{exno0}`)**:
  `ProbabilityTheory.allTrueIndicator`,
  `ProbabilityTheory.strongApproxSet_zero_allTrueIndicator_eq_empty`,
  `ProbabilityTheory.dyadicBernoulliMeasure`, and
  `ProbabilityTheory.strongApproxSet_zero_dyadicBernoulliMeasure_eq_empty` prove that
  $S_0(\sigma, f) = \emptyset$ for the indicator of the all-`true` sequence on
  $\mathbb{N} \to \mathrm{Bool}$ whenever $\mathbb{E}_\sigma[f] > 0$ and infinitely many
  coordinates satisfy $\sigma_i(\{\mathrm{true}\}) < 1$, instantiated explicitly by
  $\sigma_i(\{\mathrm{true}\}) = 1 - 2^{-(i+1)}$.
- **Intended-domain non-vacuity witness on $\mathbb{N} \to \mathbb{R}$**:
  `Papers.«arxiv_2404_07028».unitIntervalSeqMeasure`, `Papers.«arxiv_2404_07028».realSeqPayoff`, and
  `Papers.«arxiv_2404_07028».infinitePi_strongApproxSet_unitIntervalSeqMeasure_realSeqPayoff_eq_one`
  instantiate Theorem 6 on the uncountable Polish Borel product $\mathbb{N} \to \mathbb{R}$ with a
  continuous, non-tail-measurable, non-a.e.-constant bounded observable.

## Main declarations

- `ProbabilityTheory.condExp_tailFamily_ae_eq_integral_strongPrefixMeasure`,
  `ProbabilityTheory.condExp_condExp_tailFamily_succ`,
  `ProbabilityTheory.ae_tendsto_integral_strongPrefixMeasure`: reverse-martingale identification,
  tower property, and almost-sure convergence of strong prefix expectations.
- `ProbabilityTheory.ae_mem_strongApproxSet`,
  `ProbabilityTheory.infinitePi_strongApproxSet_eq_one`,
  `ProbabilityTheory.toUniversallyMeasurable_infinitePi_strongApproxSet_eq_one`: full product
  measure of $S_\varepsilon(\sigma, f)$ for $\varepsilon > 0$.
- `ProbabilityTheory.allTrueIndicator`, `ProbabilityTheory.allTrueIndicator_def`,
  `ProbabilityTheory.allTrueIndicator_apply_of_forall`,
  `ProbabilityTheory.allTrueIndicator_apply_of_not_forall`,
  `ProbabilityTheory.measurable_allTrueIndicator`,
  `ProbabilityTheory.isBounded_range_allTrueIndicator`,
  `ProbabilityTheory.strongApproxSet_zero_allTrueIndicator_eq_empty`,
  `ProbabilityTheory.dyadicBernoulliMeasure`, `ProbabilityTheory.dyadicBernoulliMeasure_def`,
  `ProbabilityTheory.dyadicBernoulliMeasure_singleton_true`,
  `ProbabilityTheory.dyadicBernoulliMeasure_singleton_false`,
  `ProbabilityTheory.instIsProbabilityMeasureDyadicBernoulliMeasure`,
  `ProbabilityTheory.dyadicBernoulliMeasure_singleton_true_lt_one`,
  `ProbabilityTheory.infinite_dyadicBernoulliMeasure_lt_one`,
  `ProbabilityTheory.integral_allTrueIndicator_dyadicBernoulliMeasure_pos`,
  `Papers.«arxiv_2404_07028».strongApproxSet_zero_dyadicBernoulliMeasure_eq_empty`: emptiness of
  $S_0(\sigma, f)$ in Example 7 and its dyadic Bernoulli witness.
- `ProbabilityTheory.unitIntervalSeqMeasure`, `ProbabilityTheory.unitIntervalSeqMeasure_def`,
  `ProbabilityTheory.unitIntervalSeqMeasure_apply_coord`,
  `ProbabilityTheory.instIsProbabilityMeasureUnitIntervalSeqMeasure`,
  `ProbabilityTheory.realSeqPayoff`, `ProbabilityTheory.realSeqPayoff_def`,
  `ProbabilityTheory.realSeqPayoff_apply`, `ProbabilityTheory.continuous_realSeqPayoff`,
  `ProbabilityTheory.measurable_realSeqPayoff`,
  `ProbabilityTheory.isBounded_range_realSeqPayoff`,
  `ProbabilityTheory.not_measurable_tailProcess_realSeqPayoff`,
  `ProbabilityTheory.not_ae_eq_const_realSeqPayoff`,
  `ProbabilityTheory.infinitePi_strongApproxSet_unitIntervalSeqMeasure_realSeqPayoff_eq_one`,
  `ProbabilityTheory.exists_uncountable_polish_strongApproxSet_eq_one`:
  intended-domain non-vacuity witness on $\mathbb{N} \to \mathbb{R}$.

## Source correspondence

Corresponds to Section 3 (`\label{section:results}`) of `main.tex`:
- Theorem 6 (`\label{thm.approx}`, lines 221–230):
  - Conditional expectation $g_n = \mathbb{E}_\sigma[f \mid \mathscr{G}_n]$ (line 225):
    `Papers.«arxiv_2404_07028».condExp_tailFamily_ae_eq_integral_strongPrefixMeasure`.
  - Reverse-martingale tower identity $\mathbb{E}_\sigma[g_n \mid \mathscr{G}_{n+1}] = g_{n+1}$
    (lines 227–228): `Papers.«arxiv_2404_07028».condExp_condExp_tailFamily_succ`.
  - Almost-sure convergence $g_n \to \mathbb{E}_\sigma[f]$ via Lévy's downward theorem and
    Kolmogorov's zero-one law (lines 229–230):
    `Papers.«arxiv_2404_07028».ae_tendsto_integral_strongPrefixMeasure`.
  - Full measure $\sigma(S_\varepsilon(\sigma, f)) = 1$ for $\varepsilon > 0$ (lines 221–223):
    `Papers.«arxiv_2404_07028».ae_mem_strongApproxSet`,
    `Papers.«arxiv_2404_07028».infinitePi_strongApproxSet_eq_one`,
    `Papers.«arxiv_2404_07028».toUniversallyMeasurable_infinitePi_strongApproxSet_eq_one`.
- Example 7 (`\label{exno0}`, lines 234–237):
  - General criterion for $S_0(\sigma, f) = \emptyset$:
    `Papers.«arxiv_2404_07028».allTrueIndicator`,
    `Papers.«arxiv_2404_07028».strongApproxSet_zero_allTrueIndicator_eq_empty`.
  - Explicit dyadic Bernoulli family $\sigma_i(\{\mathrm{true}\}) = 1 - 2^{-(i+1)}$:
    `Papers.«arxiv_2404_07028».dyadicBernoulliMeasure`,
    `Papers.«arxiv_2404_07028».integral_allTrueIndicator_dyadicBernoulliMeasure_pos`,
    `Papers.«arxiv_2404_07028».strongApproxSet_zero_dyadicBernoulliMeasure_eq_empty`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2404_07028»

/-! ### Reverse-martingale identification and convergence -/

section ReverseMartingale

variable {X : ℕ → Type*}

private def mergeTailPrefix (n : ℕ)
    (p : (∀ i : Set.Ici n, X i) × (∀ i : Set.Iio n, X i)) : ∀ i, X i :=
  fun i ↦ if hi : n ≤ i then p.1 ⟨i, hi⟩ else p.2 ⟨i, lt_of_not_ge hi⟩

private lemma mergeTailPrefix_domRestrict (n : ℕ) (x : ∀ i, X i) :
    mergeTailPrefix n ((Set.Ici n).domRestrict x, (Set.Iio n).domRestrict x) = x := by
  funext i
  by_cases hi : n ≤ i <;> simp [mergeTailPrefix, hi]

variable [∀ i, MeasurableSpace (X i)]

private lemma measurable_mergeTailPrefix (n : ℕ) :
    Measurable (mergeTailPrefix (X := X) n) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : n ≤ i
  · have hfn : (fun p : (∀ j : Set.Ici n, X j) × (∀ j : Set.Iio n, X j) ↦
        mergeTailPrefix n p i) = fun p ↦ p.1 ⟨i, hi⟩ :=
      funext fun _ ↦ dite_eq_left hi
    rw [hfn]
    exact (measurable_pi_apply (⟨i, hi⟩ : Set.Ici n)).comp measurable_fst
  · have hfn : (fun p : (∀ j : Set.Ici n, X j) × (∀ j : Set.Iio n, X j) ↦
        mergeTailPrefix n p i) = fun p ↦ p.2 ⟨i, lt_of_not_ge hi⟩ :=
      funext fun _ ↦ dite_eq_right hi
    rw [hfn]
    exact (measurable_pi_apply (⟨i, lt_of_not_ge hi⟩ : Set.Iio n)).comp measurable_snd

private lemma tailFamily_coord_eq_comap_domRestrict (n : ℕ) :
    TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n =
      MeasurableSpace.comap (Set.Ici n).domRestrict inferInstance := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.Probability.tailFamily_le_iff.mpr fun k hk ↦ ?_
    exact (measurable_pi_apply (⟨k, hk⟩ : Set.Ici n)).comp
      (comap_measurable ((Set.Ici n).domRestrict : (∀ i, X i) → ∀ i : Set.Ici n, X i))
  · have hmeas :
        Measurable[TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n]
          ((Set.Ici n).domRestrict : (∀ i, X i) → ∀ i : Set.Ici n, X i) := by
      let : MeasurableSpace (∀ i, X i) :=
        TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n
      exact Measurable.of_eval fun k ↦ TauCeti.Probability.measurable_tailFamily_of_le k.2
    exact hmeas.comap_le

private lemma map_mergeTailPrefix_domRestrict_eq_strongPrefixMeasure (n : ℕ)
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)] (x : ∀ i, X i) :
    ((Measure.infinitePi σ).map (Set.Iio n).domRestrict).map
        (fun y ↦ mergeTailPrefix n ((Set.Ici n).domRestrict x, y)) =
      strongPrefixMeasure n σ x := by
  classical
  have hprob : ∀ i, IsProbabilityMeasure (if i < n then σ i else Measure.dirac (x i)) :=
    fun i ↦ by split_ifs <;> infer_instance
  let splice : (∀ i, X i) → (∀ i, X i) := fun z i ↦ if i < n then z i else x i
  have hsplice_meas : Measurable splice := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i < n
    · have hfn : (fun z : ∀ j, X j ↦ splice z i) = fun z ↦ z i :=
        funext fun _ ↦ ite_eq_left hi
      rw [hfn]
      exact measurable_pi_apply i
    · have hfn : (fun z : ∀ j, X j ↦ splice z i) = fun _ ↦ x i :=
        funext fun _ ↦ ite_eq_right hi
      rw [hfn]
      exact measurable_const
  have hmerge_snd : Measurable fun y : ∀ i : Set.Iio n, X i ↦
      mergeTailPrefix n ((Set.Ici n).domRestrict x, y) :=
    (measurable_mergeTailPrefix n).comp (measurable_const.prodMk measurable_id)
  have hcomp : ((fun y : ∀ i : Set.Iio n, X i ↦
      mergeTailPrefix n ((Set.Ici n).domRestrict x, y)) ∘ (Set.Iio n).domRestrict) = splice := by
    funext z i
    by_cases hi : n ≤ i
    · have hnot : ¬ i < n := not_lt_of_ge hi
      simp [Function.comp_apply, mergeTailPrefix, splice, hi, hnot]
    · have hlt : i < n := lt_of_not_ge hi
      simp [Function.comp_apply, mergeTailPrefix, splice, hi, hlt]
  rw [Measure.map_map hmerge_snd (Set.measurable_restrict (Set.Iio n)), hcomp,
    strongPrefixMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hsplice_meas (.pi s.countable_toSet fun _ _ ↦ ht _)]
  by_cases htail : ∀ i ∈ s, ¬ i < n → x i ∈ t i
  · have hpre : splice ⁻¹' Set.pi s t = Set.pi (s.filter (· < n)) t := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_filter]
      refine ⟨fun hz i ⟨his, hlt⟩ ↦ ?_, fun hz i his ↦ ?_⟩
      · have h := hz i his
        simpa only [splice, ite_eq_left hlt] using h
      · by_cases hlt : i < n
        · simpa only [splice, ite_eq_left hlt] using hz i ⟨his, hlt⟩
        · simpa only [splice, ite_eq_right hlt] using htail i his hlt
    rw [hpre, Measure.infinitePi_pi σ fun i _ ↦ ht i]
    rw [← Finset.prod_filter_mul_prod_filter_not s (· < n)]
    have h1 : ∏ i ∈ s with i < n, (if i < n then σ i else Measure.dirac (x i)) (t i) =
        ∏ i ∈ s with i < n, σ i (t i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ s with ¬ i < n, (if i < n then σ i else Measure.dirac (x i)) (t i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      obtain ⟨his, hnot⟩ := Finset.mem_filter.mp hi
      rw [ite_eq_right hnot, Measure.dirac_apply' _ (ht i),
        Set.indicator_of_mem (htail i his hnot), Pi.one_apply]
    rw [h1, h2, mul_one]
  · push Not at htail
    obtain ⟨i₀, hi₀s, hi₀ge, hi₀t⟩ := htail
    have hi₀not : ¬ i₀ < n := not_lt_of_ge hi₀ge
    have hpre : splice ⁻¹' Set.pi s t = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      intro hz
      have h := hz i₀ hi₀s
      rw [show splice z i₀ = x i₀ from ite_eq_right hi₀not] at h
      exact hi₀t h
    rw [hpre, measure_empty]
    refine (Finset.prod_eq_zero hi₀s ?_).symm
    rw [ite_eq_right hi₀not, Measure.dirac_apply' _ (ht i₀), Set.indicator_of_notMem hi₀t]

/-- Under a product probability measure `Measure.infinitePi σ`, the conditional expectation of any
bounded measurable real observable `f` given the future coordinate $\sigma$-algebra
`TauCeti.Probability.tailFamily (fun k x ↦ x k) n` agrees almost everywhere with the spliced
expectation `x ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x)`. -/
theorem condExp_tailFamily_ae_eq_integral_strongPrefixMeasure
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) (n : ℕ) :
    (Measure.infinitePi σ)[f | TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n]
      =ᵐ[Measure.infinitePi σ]
        fun x ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x) := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  have hm_le : TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n ≤
      (inferInstance : MeasurableSpace (∀ i, X i)) :=
    TauCeti.Probability.tailFamily_le_ambient n fun k _ ↦ measurable_pi_apply k
  have hT_meas :
      Measurable[TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n]
        ((Set.Ici n).domRestrict : (∀ i, X i) → ∀ i : Set.Ici n, X i) := by
    rw [tailFamily_coord_eq_comap_domRestrict n]
    exact comap_measurable _
  have hS_meas : Measurable ((Set.Iio n).domRestrict : (∀ i, X i) → ∀ i : Set.Iio n, X i) :=
    Set.measurable_restrict (Set.Iio n)
  have hdisj : Disjoint (Set.Iio n) (Set.Ici n) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
  have hindep : Indep
      (MeasurableSpace.comap ((Set.Iio n).domRestrict : (∀ i, X i) → ∀ i : Set.Iio n, X i)
        inferInstance)
      (TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n) μ := by
    rw [tailFamily_coord_eq_comap_domRestrict n]
    exact (IndepFun_iff_Indep _ _ _).mp
      (TauCeti.Probability.indepFun_domRestrict_infinitePi σ hdisj)
  have hg_strong : StronglyMeasurable
      (fun p : (∀ i : Set.Ici n, X i) × (∀ i : Set.Iio n, X i) ↦ f (mergeTailPrefix n p)) :=
    (hf_meas.comp (measurable_mergeTailPrefix n)).stronglyMeasurable
  have hcomp_eq : (fun ω : ∀ i, X i ↦
      f (mergeTailPrefix n ((Set.Ici n).domRestrict ω, (Set.Iio n).domRestrict ω))) = f :=
    funext fun ω ↦ congrArg f (mergeTailPrefix_domRestrict n ω)
  have hf_int : Integrable (fun ω : ∀ i, X i ↦
      f (mergeTailPrefix n ((Set.Ici n).domRestrict ω, (Set.Iio n).domRestrict ω))) μ := by
    rw [hcomp_eq]
    exact integrable_of_measurable_of_isBounded_range hf_meas hf_bdd
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm_le hT_meas hS_meas hindep hg_strong hf_int
  rw [hcomp_eq] at hce
  refine hce.trans (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hmerge_x : Measurable fun y : ∀ i : Set.Iio n, X i ↦
      mergeTailPrefix n ((Set.Ici n).domRestrict x, y) :=
    (measurable_mergeTailPrefix n).comp (measurable_const.prodMk measurable_id)
  rw [← map_mergeTailPrefix_domRestrict_eq_strongPrefixMeasure n σ x,
    integral_map hmerge_x.aemeasurable hf_meas.aestronglyMeasurable]

/-- Reverse-martingale tower property for conditional expectations onto the decreasing family of
future coordinate $\sigma$-algebras `TauCeti.Probability.tailFamily (fun k x ↦ x k)`. -/
theorem condExp_condExp_tailFamily_succ
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    (f : (∀ i, X i) → ℝ) (n : ℕ) :
    (Measure.infinitePi σ)[(Measure.infinitePi σ)[f |
        TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) n] |
      TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) (n + 1)]
      =ᵐ[Measure.infinitePi σ]
        (Measure.infinitePi σ)[f |
          TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k) (n + 1)] :=
  condExp_condExp_of_le
    (TauCeti.Probability.tailFamily_antitone _ (Nat.le_succ n))
    (TauCeti.Probability.tailFamily_le_ambient n fun k _ ↦ measurable_pi_apply k)

/-- For any bounded measurable real observable `f` under `Measure.infinitePi σ`, the strong-prefix
expectations `n ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x)` converge almost surely to
`∫ y, f y ∂(Measure.infinitePi σ)` as `n → ∞`. -/
theorem ae_tendsto_integral_strongPrefixMeasure
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    ∀ᵐ x ∂(Measure.infinitePi σ),
      Tendsto (fun n ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x))
        atTop (𝓝 (∫ y, f y ∂(Measure.infinitePi σ))) := by
  let μ : Measure (∀ i, X i) := Measure.infinitePi σ
  let 𝔽 : ℕ → MeasurableSpace (∀ i, X i) :=
    TauCeti.Probability.tailFamily (fun k (x : ∀ i, X i) ↦ x k)
  have h_id : ∀ᵐ x ∂μ, ∀ n : ℕ, μ[f | 𝔽 n] x = ∫ y, f y ∂(strongPrefixMeasure n σ x) :=
    ae_all_iff.mpr fun n ↦ condExp_tailFamily_ae_eq_integral_strongPrefixMeasure σ hf_meas hf_bdd n
  have h_levy : ∀ᵐ x ∂μ, Tendsto (fun n ↦ μ[f | 𝔽 n] x) atTop (𝓝 (μ[f | ⨅ n, 𝔽 n] x)) :=
    MeasureTheory.tendsto_ae_condExp_iInf (TauCeti.Probability.tailFamily_antitone _)
      (TauCeti.Probability.tailFamily_le_ambient 0 fun k _ ↦ measurable_pi_apply k) f
  have h_tail_le : TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k) ≤
      (inferInstance : MeasurableSpace (∀ i, X i)) :=
    TauCeti.Probability.tailProcess_le_ambient 0 fun k _ ↦ measurable_pi_apply k
  have h_const : μ[f | TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] =ᵐ[μ]
      fun _ ↦ ∫ y, f y ∂μ :=
    TauCeti.MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one h_tail_le
      (fun _ hs ↦ infinitePi_eq_zero_or_one_of_measurableSet_tailProcess σ hs) f
  rw [TauCeti.Probability.tailProcess_eq_iInf_tailFamily] at h_const
  filter_upwards [h_id, h_levy, h_const] with x hx_id hx_levy hx_const
  have hfn : (fun n ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x)) = fun n ↦ μ[f | 𝔽 n] x :=
    funext fun n ↦ (hx_id n).symm
  rw [hfn, ← hx_const]
  exact hx_levy

end ReverseMartingale

/-! ### Full measure of strong $\varepsilon$-approximations for $\varepsilon > 0$ -/

section StrongApproxFullMeasure

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

/-- Almost every point under `Measure.infinitePi σ` belongs to `strongApproxSet ε σ f` for every
bounded measurable real observable `f` and every `ε > 0`. -/
theorem ae_mem_strongApproxSet
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(Measure.infinitePi σ), x ∈ strongApproxSet ε σ f := by
  filter_upwards [ae_tendsto_integral_strongPrefixMeasure σ hf_meas hf_bdd] with x hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  rw [mem_strongApproxSet_iff, isStrongEpsApprox_def]
  exact ⟨N, (Real.dist_eq _ _ ▸ (hN N le_rfl).le)⟩

/-- For every product probability measure `Measure.infinitePi σ`, bounded measurable real
observable `f`, and tolerance `ε > 0`, the strong $\varepsilon$-approximation set
`strongApproxSet ε σ f` has measure `1`. -/
theorem infinitePi_strongApproxSet_eq_one
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi σ) (strongApproxSet ε σ f) = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_strongApproxSet ε σ hf_meas)).mp
    (ae_iff.mp (ae_mem_strongApproxSet σ hf_meas hf_bdd hε))

/-- Under the canonical extension `Measure.toUniversallyMeasurable` of `Measure.infinitePi σ` to
the universal $\sigma$-algebra, `strongApproxSet ε σ f` has measure `1` for every bounded
measurable real observable `f` and every `ε > 0`. -/
theorem toUniversallyMeasurable_infinitePi_strongApproxSet_eq_one
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi σ).toUniversallyMeasurable (strongApproxSet ε σ f) = 1 := by
  rw [MeasureTheory.toUniversallyMeasurable_apply_of_universallyMeasurableSet _
    (universallyMeasurableSet_strongApproxSet ε σ hf_meas)]
  exact infinitePi_strongApproxSet_eq_one σ hf_meas hf_bdd hε

end StrongApproxFullMeasure

/-! ### Counterexample to strong $0$-approximations -/

section ZeroToleranceCounterexample

/-- Indicator function on `ℕ → Bool` taking value `1` on the constant-`true` sequence and `0` on
all other sequences. -/
noncomputable def allTrueIndicator : (ℕ → Bool) → ℝ :=
  {x : ℕ → Bool | ∀ i, x i = true}.indicator 1

/-- Definitional unfolding of `ProbabilityTheory.allTrueIndicator`. -/
theorem allTrueIndicator_def :
    allTrueIndicator = {x : ℕ → Bool | ∀ i, x i = true}.indicator 1 :=
  rfl

@[simp, grind =]
theorem allTrueIndicator_apply_of_forall {x : ℕ → Bool} (hx : ∀ i, x i = true) :
    allTrueIndicator x = 1 := by
  rw [allTrueIndicator_def, Set.indicator_of_mem hx, Pi.one_apply]

@[simp]
theorem allTrueIndicator_apply_of_not_forall {x : ℕ → Bool} (hx : ¬ ∀ i, x i = true) :
    allTrueIndicator x = 0 := by
  rw [allTrueIndicator_def, Set.indicator_of_notMem hx]

private lemma measurableSet_allTrue : MeasurableSet {x : ℕ → Bool | ∀ i, x i = true} := by
  have heq : {x : ℕ → Bool | ∀ i, x i = true} = ⋂ i : ℕ, {x : ℕ → Bool | x i = true} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton true).preimage (measurable_pi_apply i)

/-- `ProbabilityTheory.allTrueIndicator` is measurable on `ℕ → Bool`. -/
theorem measurable_allTrueIndicator : Measurable allTrueIndicator :=
  measurable_one.indicator measurableSet_allTrue

/-- `ProbabilityTheory.allTrueIndicator` has bounded range in `ℝ`. -/
theorem isBounded_range_allTrueIndicator :
    Bornology.IsBounded (Set.range allTrueIndicator) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun x ↦ ?_)
  by_cases hx : ∀ i, x i = true
  · simp [hx]
  · simp [hx]

/-- For any product probability family `σ` on `ℕ → Bool` such that `allTrueIndicator` has strictly
positive expectation under `Measure.infinitePi σ` and `σ i {true} < 1` for infinitely many
coordinates `i`, there is no strong $0$-approximation: `strongApproxSet 0 σ allTrueIndicator = ∅`.
-/
theorem strongApproxSet_zero_allTrueIndicator_eq_empty
    (σ : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (σ i)]
    (hpos : 0 < ∫ x, allTrueIndicator x ∂(Measure.infinitePi σ))
    (hinf : {i : ℕ | σ i {true} < 1}.Infinite) :
    strongApproxSet 0 σ allTrueIndicator = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_strongApproxSet_iff, isStrongEpsApprox_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  let A : Set (ℕ → Bool) := {y : ℕ → Bool | ∀ j, y j = true}
  have hA_meas : MeasurableSet A := measurableSet_allTrue
  have hint_pi : ∫ y, allTrueIndicator y ∂(Measure.infinitePi σ) =
      ((Measure.infinitePi σ) A).toReal := by
    rw [allTrueIndicator_def, integral_indicator_one hA_meas, Measure.real_def]
  have hint_pre : ∫ y, allTrueIndicator y ∂(strongPrefixMeasure n σ x) =
      ((strongPrefixMeasure n σ x) A).toReal := by
    rw [allTrueIndicator_def, integral_indicator_one hA_meas, Measure.real_def]
  have hprob : ∀ j, IsProbabilityMeasure (if j < n then σ j else Measure.dirac (x j)) :=
    fun j ↦ by split_ifs <;> infer_instance
  by_cases hxtail : ∀ i ≥ n, x i = true
  · have hB_eq : (strongPrefixMeasure n σ x) A =
        ∏ j ∈ Finset.range n, σ j {true} := by
      let B : Set (ℕ → Bool) := (Finset.range n : Set ℕ).pi fun _ ↦ ({true} : Set Bool)
      have hAB : A ⊆ B := fun y hy j _ ↦ hy j
      have hdiff_null : (strongPrefixMeasure n σ x) (B \ A) = 0 := by
        have hsub : B \ A ⊆ ⋃ i : {i : ℕ // n ≤ i}, {y : ℕ → Bool | y i.1 ≠ true} := by
          rintro y ⟨hyB, hyA⟩
          simp only [A, Set.mem_ofPred_eq, not_forall] at hyA
          obtain ⟨i, hi⟩ := hyA
          by_cases hin : i < n
          · exact absurd (hyB i (Finset.mem_coe.mpr (Finset.mem_range.mpr hin))) hi
          · exact Set.mem_iUnion.mpr ⟨⟨i, not_lt.mp hin⟩, hi⟩
        refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun ⟨i, hin⟩ ↦ ?_)
        have hpre : {y : ℕ → Bool | y i ≠ true} =
            Function.eval (β := fun _ : ℕ ↦ Bool) i ⁻¹' ({true} : Set Bool)ᶜ := rfl
        rw [hpre, strongPrefixMeasure_def,
          ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i)
            (measurableSet_singleton true).compl,
          Measure.infinitePi_map_eval, ite_eq_right (not_lt_of_ge hin), hxtail i hin]
        simp
      have hA_eq_B : (strongPrefixMeasure n σ x) A = (strongPrefixMeasure n σ x) B := by
        refine le_antisymm (measure_mono hAB) ?_
        calc (strongPrefixMeasure n σ x) B
            ≤ (strongPrefixMeasure n σ x) (A ∪ (B \ A)) :=
              measure_mono fun y hy ↦ by
                by_cases hyA : y ∈ A
                · exact Or.inl hyA
                · exact Or.inr ⟨hy, hyA⟩
          _ ≤ (strongPrefixMeasure n σ x) A + (strongPrefixMeasure n σ x) (B \ A) :=
              measure_union_le _ _
          _ = (strongPrefixMeasure n σ x) A := by rw [hdiff_null, add_zero]
      rw [hA_eq_B, strongPrefixMeasure_def,
        Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Finset.mem_range.mp hj)]
    obtain ⟨m, hm_lt, hnm⟩ := hinf.exists_gt n
    have hm_notMem : m ∉ Finset.range n := by
      rw [Finset.mem_range]
      exact not_lt_of_gt hnm
    let C : Set (ℕ → Bool) :=
      ((insert m (Finset.range n) : Finset ℕ) : Set ℕ).pi fun _ ↦ ({true} : Set Bool)
    have hAC : A ⊆ C := fun y hy j _ ↦ hy j
    have hC_meas : (Measure.infinitePi σ) C =
        σ m {true} * ∏ j ∈ Finset.range n, σ j {true} := by
      rw [Measure.infinitePi_pi σ fun _ _ ↦ measurableSet_singleton true,
        Finset.prod_insert hm_notMem]
    let P : ℝ≥0∞ := ∏ j ∈ Finset.range n, σ j {true}
    have hA_pos : 0 < (Measure.infinitePi σ) A := by
      rw [hint_pi] at hpos
      exact (ENNReal.toReal_pos_iff.mp hpos).1
    have hle_C : (Measure.infinitePi σ) A ≤ σ m {true} * P :=
      (measure_mono hAC).trans_eq hC_meas
    have hP_ne_zero : P ≠ 0 := by
      intro hP0
      have h0 : (Measure.infinitePi σ) A ≤ 0 := by simpa [P, hP0] using hle_C
      exact hA_pos.ne' (nonpos_iff_eq_zero.mp h0)
    have hP_ne_top : P ≠ ⊤ := by
      dsimp only [P]
      rw [← hB_eq]
      exact measure_ne_top _ _
    have hstrict : (Measure.infinitePi σ) A < (strongPrefixMeasure n σ x) A := by
      rw [hB_eq]
      calc (Measure.infinitePi σ) A
          ≤ σ m {true} * P := hle_C
        _ = P * σ m {true} := mul_comm _ _
        _ < P * 1 := ENNReal.mul_lt_mul_right hP_ne_zero hP_ne_top hm_lt
        _ = P := mul_one P
    have hreal_lt : ((Measure.infinitePi σ) A).toReal <
        ((strongPrefixMeasure n σ x) A).toReal :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hstrict
    rw [← hint_pi, ← hint_pre] at hreal_lt
    exact hreal_lt.ne' hn
  · push Not at hxtail
    obtain ⟨i, hin, hxi⟩ := hxtail
    have hA_zero : (strongPrefixMeasure n σ x) A = 0 := by
      have hsub : A ⊆ Function.eval (β := fun _ : ℕ ↦ Bool) i ⁻¹' ({true} : Set Bool) :=
        fun y hy ↦ hy i
      refine measure_mono_null hsub ?_
      rw [strongPrefixMeasure_def,
        ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i)
          (measurableSet_singleton true),
        Measure.infinitePi_map_eval, ite_eq_right (not_lt_of_ge hin)]
      simp [hxi]
    rw [hint_pre, hA_zero, ENNReal.toReal_zero] at hn
    exact (hn ▸ hpos).false

/-- Dyadic Bernoulli coordinate measure on `Bool` placing mass `1 - (1 / 2) ^ (i + 1)` on `true`
and `(1 / 2) ^ (i + 1)` on `false`. -/
noncomputable def dyadicBernoulliMeasure (i : ℕ) : Measure Bool :=
  ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (i + 1)) • Measure.dirac true +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) • Measure.dirac false

/-- Definitional unfolding of `ProbabilityTheory.dyadicBernoulliMeasure`. -/
theorem dyadicBernoulliMeasure_def (i : ℕ) :
    dyadicBernoulliMeasure i =
      ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (i + 1)) • Measure.dirac true +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) • Measure.dirac false :=
  rfl

@[simp, grind =]
theorem dyadicBernoulliMeasure_singleton_true (i : ℕ) :
    dyadicBernoulliMeasure i {true} = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (i + 1)) := by
  simp [dyadicBernoulliMeasure_def]

@[simp, grind =]
theorem dyadicBernoulliMeasure_singleton_false (i : ℕ) :
    dyadicBernoulliMeasure i {false} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) := by
  simp [dyadicBernoulliMeasure_def]

/-- For each coordinate `i : ℕ`, `ProbabilityTheory.dyadicBernoulliMeasure i` is a probability
measure on `Bool`. -/
instance instIsProbabilityMeasureDyadicBernoulliMeasure (i : ℕ) :
    IsProbabilityMeasure (dyadicBernoulliMeasure i) := by
  refine ⟨?_⟩
  rw [dyadicBernoulliMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (i + 1) :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  rw [← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]

/-- Every coordinate `i : ℕ` assigns mass strictly less than `1` to `{true}` under
`ProbabilityTheory.dyadicBernoulliMeasure`. -/
theorem dyadicBernoulliMeasure_singleton_true_lt_one (i : ℕ) :
    dyadicBernoulliMeasure i {true} < 1 := by
  rw [dyadicBernoulliMeasure_singleton_true]
  have hpos : 0 < (1 / 2 : ℝ) ^ (i + 1) := by positivity
  exact ENNReal.ofReal_lt_one.mpr (by linarith)

/-- Infinitely many coordinates `i : ℕ` satisfy `dyadicBernoulliMeasure i {true} < 1`. -/
theorem infinite_dyadicBernoulliMeasure_lt_one :
    {i : ℕ | dyadicBernoulliMeasure i {true} < 1}.Infinite := by
  rw [Set.eq_univ_of_forall (s := {i : ℕ | dyadicBernoulliMeasure i {true} < 1})
    dyadicBernoulliMeasure_singleton_true_lt_one]
  exact Set.infinite_univ

/-- Under the infinite product of `ProbabilityTheory.dyadicBernoulliMeasure`, the observable
`ProbabilityTheory.allTrueIndicator` has strictly positive expectation. -/
theorem integral_allTrueIndicator_dyadicBernoulliMeasure_pos :
    0 < ∫ x, allTrueIndicator x ∂(Measure.infinitePi dyadicBernoulliMeasure) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi dyadicBernoulliMeasure
  rw [allTrueIndicator_def, integral_indicator_one measurableSet_allTrue, Measure.real_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
  let E₀ : Set (ℕ → Bool) := {x | x 0 = true}
  let E₁ : Set (ℕ → Bool) := {x | ∀ k : ℕ, x (k + 1) = true}
  have hsplit : {x : ℕ → Bool | ∀ i, x i = true} = E₀ ∩ E₁ := by
    ext x
    simp only [E₀, E₁, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h 0, fun k ↦ h (k + 1)⟩, fun ⟨h0, hk⟩ i ↦ ?_⟩
    cases i with
    | zero => exact h0
    | succ k => exact hk k
  have hdisj : Disjoint (Set.Iio 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
  have hind_dom :=
    (IndepFun_iff_Indep _ _ _).mp
      (TauCeti.Probability.indepFun_domRestrict_infinitePi dyadicBernoulliMeasure hdisj)
  have hE₀_comap : MeasurableSet[MeasurableSpace.comap (Set.Iio 1).domRestrict inferInstance] E₀ :=
    ⟨{z : ∀ i : Set.Iio 1, Bool | z ⟨0, Nat.zero_lt_one⟩ = true},
      (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩
  have hE₁_comap : MeasurableSet[MeasurableSpace.comap (Set.Ici 1).domRestrict inferInstance] E₁ :=
    ⟨⋂ k : ℕ, {z : ∀ i : Set.Ici 1, Bool | z ⟨k + 1, Nat.le_add_left 1 k⟩ = true},
      MeasurableSet.iInter fun _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply _),
      by ext x; simp [E₁]⟩
  have hmul : μ (E₀ ∩ E₁) = μ E₀ * μ E₁ :=
    (Indep_iff _ _ μ).mp hind_dom E₀ E₁ hE₀_comap hE₁_comap
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hE₀_val : μ E₀ = 2⁻¹ := by
    have hpre : E₀ = Function.eval (β := fun _ : ℕ ↦ Bool) 0 ⁻¹' ({true} : Set Bool) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0)
      (measurableSet_singleton true), Measure.infinitePi_map_eval,
      dyadicBernoulliMeasure_singleton_true]
    norm_num [hhalf]
  have hE₁_compl_le : μ E₁ᶜ ≤ 2⁻¹ := by
    have hcompl_eq : E₁ᶜ = ⋃ k : ℕ, {x : ℕ → Bool | x (k + 1) = false} := by
      ext x
      simp [E₁]
    have hcoord : ∀ k : ℕ,
        μ {x : ℕ → Bool | x (k + 1) = false} =
          ((2⁻¹ : ℝ≥0∞) * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hpre : {x : ℕ → Bool | x (k + 1) = false} =
          Function.eval (β := fun _ : ℕ ↦ Bool) (k + 1) ⁻¹' ({false} : Set Bool) := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) (k + 1))
        (measurableSet_singleton false), Measure.infinitePi_map_eval,
        dyadicBernoulliMeasure_singleton_false, ENNReal.ofReal_pow (by norm_num), hhalf]
      ring
    have hsub_half : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      rw [← h2, ENNReal.add_sub_cancel_right (by norm_num)]
    calc μ E₁ᶜ
        ≤ ∑' k : ℕ, μ {x : ℕ → Bool | x (k + 1) = false} := by
          rw [hcompl_eq]
          exact measure_iUnion_le _
      _ = ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ k := tsum_congr hcoord
      _ = ((2⁻¹ : ℝ≥0∞) * 2⁻¹) * (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = 2⁻¹ := by
          rw [hsub_half, inv_inv, mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have hE₁_ne_zero : μ E₁ ≠ 0 := by
    intro h0
    have hcov : (1 : ℝ≥0∞) ≤ 2⁻¹ := by
      calc (1 : ℝ≥0∞)
          = μ Set.univ := measure_univ.symm
        _ = μ (E₁ ∪ E₁ᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ E₁ + μ E₁ᶜ := measure_union_le E₁ E₁ᶜ
        _ ≤ 0 + 2⁻¹ := by rw [h0]; gcongr
        _ = 2⁻¹ := zero_add _
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 2⁻¹) hcov
  rw [hsplit, hmul, hE₀_val]
  exact mul_ne_zero (by norm_num) hE₁_ne_zero

/-- Explicit counterexample at tolerance `ε = 0`: under `dyadicBernoulliMeasure`, the strong
$0$-approximation set of `allTrueIndicator` is empty. -/
theorem strongApproxSet_zero_dyadicBernoulliMeasure_eq_empty :
    strongApproxSet 0 dyadicBernoulliMeasure allTrueIndicator = ∅ :=
  strongApproxSet_zero_allTrueIndicator_eq_empty dyadicBernoulliMeasure
    integral_allTrueIndicator_dyadicBernoulliMeasure_pos
    infinite_dyadicBernoulliMeasure_lt_one

end ZeroToleranceCounterexample

/-! ### Intended-domain non-vacuity witness on uncountable Polish product `ℕ → ℝ` -/

section RealProductWitness

/-- Uniform Lebesgue probability measure on `[0, 1]` at every coordinate of `ℕ → ℝ`. -/
noncomputable def unitIntervalSeqMeasure : ℕ → Measure ℝ :=
  fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `ProbabilityTheory.unitIntervalSeqMeasure`. -/
theorem unitIntervalSeqMeasure_def :
    unitIntervalSeqMeasure = fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

@[simp, grind =]
theorem unitIntervalSeqMeasure_apply_coord (i : ℕ) :
    unitIntervalSeqMeasure i = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Each coordinate of `ProbabilityTheory.unitIntervalSeqMeasure` is a Borel probability measure on
the uncountable Polish space `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalSeqMeasure (i : ℕ) :
    IsProbabilityMeasure (unitIntervalSeqMeasure i) := by
  refine ⟨?_⟩
  rw [unitIntervalSeqMeasure_apply_coord, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Clamped initial-coordinate observable `x ↦ max 0 (min 1 (x 0))` on `ℕ → ℝ`. -/
def realSeqPayoff (x : ℕ → ℝ) : ℝ :=
  max 0 (min 1 (x 0))

/-- Definitional unfolding of `ProbabilityTheory.realSeqPayoff`. -/
theorem realSeqPayoff_def :
    realSeqPayoff = fun x : ℕ → ℝ ↦ max 0 (min 1 (x 0)) :=
  rfl

@[simp, grind =]
theorem realSeqPayoff_apply (x : ℕ → ℝ) :
    realSeqPayoff x = max 0 (min 1 (x 0)) :=
  rfl

/-- `ProbabilityTheory.realSeqPayoff` is continuous for the product topology on `ℕ → ℝ`. -/
theorem continuous_realSeqPayoff : Continuous realSeqPayoff :=
  continuous_const.max (continuous_const.min (continuous_apply 0))

/-- `ProbabilityTheory.realSeqPayoff` is Borel measurable on `ℕ → ℝ`. -/
theorem measurable_realSeqPayoff : Measurable realSeqPayoff :=
  continuous_realSeqPayoff.measurable

/-- `ProbabilityTheory.realSeqPayoff` has bounded range contained in `[0, 1]`. -/
theorem isBounded_range_realSeqPayoff :
    Bornology.IsBounded (Set.range realSeqPayoff) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun x ↦ ?_)
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `ProbabilityTheory.realSeqPayoff` is not measurable with respect to the coordinate tail
$\sigma$-algebra `TauCeti.Probability.tailProcess (fun k (x : ℕ → ℝ) ↦ x k)`. -/
theorem not_measurable_tailProcess_realSeqPayoff :
    ¬ Measurable[TauCeti.Probability.tailProcess (fun k (x : ℕ → ℝ) ↦ x k)] realSeqPayoff := by
  intro hm
  have htail : IsTailSet (realSeqPayoff ⁻¹' ({1} : Set ℝ)) :=
    isTailSet_of_measurableSet_tailProcess (hm (measurableSet_singleton 1))
  let x₀ : ℕ → ℝ := fun _ ↦ 0
  have hiff := htail.mem_iff (TailEquiv.update x₀ 0 1)
  have hx₀ : x₀ ∉ realSeqPayoff ⁻¹' ({1} : Set ℝ) := by simp [x₀]
  have hx₁ : Function.update x₀ 0 1 ∈ realSeqPayoff ⁻¹' ({1} : Set ℝ) := by simp [x₀]
  exact hx₀ (hiff.mpr hx₁)

/-- `ProbabilityTheory.realSeqPayoff` is not almost-everywhere constant under
`Measure.infinitePi unitIntervalSeqMeasure`. -/
theorem not_ae_eq_const_realSeqPayoff :
    ¬ ∃ c : ℝ, realSeqPayoff =ᵐ[Measure.infinitePi unitIntervalSeqMeasure] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi unitIntervalSeqMeasure
  let A : Set (ℕ → ℝ) := (fun x : ℕ → ℝ ↦ x 0) ⁻¹' Set.Icc 0 (1 / 3)
  let B : Set (ℕ → ℝ) := (fun x : ℕ → ℝ ↦ x 0) ⁻¹' Set.Icc (2 / 3) 1
  have hA_pos : μ A ≠ 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc,
      Measure.infinitePi_map_eval, unitIntervalSeqMeasure_apply_coord,
      Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num
  have hB_pos : μ B ≠ 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc,
      Measure.infinitePi_map_eval, unitIntervalSeqMeasure_apply_coord,
      Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]
    norm_num
  have hA_inter : (A ∩ {x : ℕ → ℝ | realSeqPayoff x = c}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦ hA_pos ?_
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 (ae_iff.mp hc))
    by_cases hxc : realSeqPayoff x = c
    · exact Or.inl ⟨hx, hxc⟩
    · exact Or.inr hxc
  have hB_inter : (B ∩ {x : ℕ → ℝ | realSeqPayoff x = c}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦ hB_pos ?_
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 (ae_iff.mp hc))
    by_cases hxc : realSeqPayoff x = c
    · exact Or.inl ⟨hx, hxc⟩
    · exact Or.inr hxc
  obtain ⟨x, hxA, rfl⟩ := hA_inter
  obtain ⟨y, hyB, hyc⟩ := hB_inter
  rw [Set.mem_ofPred_eq] at hyc
  have hx_le : realSeqPayoff x ≤ 1 / 3 := by
    rw [realSeqPayoff_apply]
    exact max_le (by norm_num) ((min_le_right _ _).trans hxA.2)
  have hy_ge : 2 / 3 ≤ realSeqPayoff y := by
    rw [realSeqPayoff_apply]
    exact (le_min (by norm_num) hyB.1).trans (le_max_right _ _)
  linarith

/-- Intended-domain instantiation on the uncountable Polish Borel product `ℕ → ℝ`: under
`Measure.infinitePi unitIntervalSeqMeasure`, the strong $\varepsilon$-approximation set of
`realSeqPayoff` has measure `1` for every `ε > 0`. -/
theorem infinitePi_strongApproxSet_unitIntervalSeqMeasure_realSeqPayoff_eq_one
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi unitIntervalSeqMeasure)
      (strongApproxSet ε unitIntervalSeqMeasure realSeqPayoff) = 1 :=
  infinitePi_strongApproxSet_eq_one unitIntervalSeqMeasure
    measurable_realSeqPayoff isBounded_range_realSeqPayoff hε

/-- Uncountable Polish Borel product witness simultaneously certifying every hypothesis of the
strong $\varepsilon$-approximation full-measure theorem on a continuous, non-tail-measurable,
non-a.e.-constant bounded observable. -/
theorem exists_uncountable_polish_strongApproxSet_eq_one :
    ∃ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (σ : ∀ i, Measure (X i)) (_ : ∀ i, IsProbabilityMeasure (σ i))
      (f : (∀ i, X i) → ℝ),
      (∀ i, ¬ Countable (X i)) ∧
      Continuous f ∧ Measurable f ∧ Bornology.IsBounded (Set.range f) ∧
      ¬ Measurable[TauCeti.Probability.tailProcess (fun k (x : ∀ i, X i) ↦ x k)] f ∧
      (¬ ∃ c : ℝ, f =ᵐ[Measure.infinitePi σ] fun _ ↦ c) ∧
      ∀ ε : ℝ, 0 < ε → (Measure.infinitePi σ) (strongApproxSet ε σ f) = 1 :=
  ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, unitIntervalSeqMeasure, inferInstance, realSeqPayoff,
    fun _ h ↦ by
      have : Countable ℝ := h
      have h0 : volume (Set.Icc (0 : ℝ) 1) = 0 := (Set.to_countable _).measure_zero volume
      rw [Real.volume_Icc] at h0
      norm_num at h0,
    continuous_realSeqPayoff, measurable_realSeqPayoff, isBounded_range_realSeqPayoff,
    not_measurable_tailProcess_realSeqPayoff, not_ae_eq_const_realSeqPayoff,
    fun _ hε ↦ infinitePi_strongApproxSet_unitIntervalSeqMeasure_realSeqPayoff_eq_one hε⟩

end RealProductWitness

end Papers.«arxiv_2404_07028»
