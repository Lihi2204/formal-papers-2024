module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.MajorityDefs
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Counterexamples for Untruncated Logarithms and Uncountable Version-Space Suprema

Genuine canonical-carrier counterexamples under standard Lean axioms justifying the domain and
measurability refinements in the high-probability Majority-of-Three bound and the realizable
Vapnik–Chervonenkis uniform convergence lemma:

1. **Failure of untruncated double logarithm in Majority-of-Three**: for every VC dimension
   $d \ge 1$, on $\mathrm{Fin}(28 d)$ under the uniform probability distribution, the
   bounded-support class $\{f : \mathrm{Fin}(28 d) \to \mathrm{Bool} \mid |\{x : f(x) =
   \mathrm{true}\}| \le d\}$ has exact VC dimension $d$, contains $f^\star \equiv \mathrm{false}$,
   and admits a jointly measurable ERM $\widehat{f}$ whose Majority-of-Three error at $n = 2 d$
   satisfies $\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2},
   \widehat{f}_{S_3})) \ge 1 / 56$ with probability at least $4 / 7 > 1 - \delta$ at
   $\delta = 1 / 2$, whereas the untruncated formula equals $C / (2 d) \to 0$.
2. **Failure of untruncated realizable uniform convergence without $d \le 2 n$**: on
   $\mathrm{Fin}\,12$ under the uniform probability distribution at $d = 10, n = 1, \delta = 1/2$,
   the bounded-support class has exact VC dimension $10$ and error $5 / 6 > 0$, while
   $2 (d \log_2(2 e n / d) + \log_2(2 / \delta)) / n < 0$, making the good event empty.
3. **Failure of uncountable Borel version-space suprema under the Continuum Hypothesis**: assuming
   `Cardinal.ContinuumHypothesis`, the unit interval $[0, 1]$ with Lebesgue probability measure
   admits a Borel-measurable hypothesis class $\mathcal{F}$ of exact VC dimension $1$ containing
   $f^\star \equiv \mathrm{false}$ with $\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) = 1$ for
   every finite sample $S$, refuting both the `Real.logb 2` and `truncLog` version-space supremum
   bounds at $d = 1, n = 64, \delta = 1 / 2$ when countability/separability is omitted.

## Main declarations

- `Papers.arxiv_2403_08831.exists_erm_majOfThree_pacError_ge_at_two_mul_vcDim`,
  `Papers.arxiv_2403_08831.exists_counterexample_majOfThree_untruncated_logb`,
  `Papers.arxiv_2403_08831.not_exists_const_majOfThree_untruncated_logb`.
- `Papers.arxiv_2403_08831.exists_fin_counterexample_blumer_without_vcDim_le_two_mul`,
  `Papers.arxiv_2403_08831.not_uniform_convergence_blumer_without_vcDim_le_two_mul`.
- `Papers.arxiv_2403_08831.exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis`,
  `Papers.arxiv_2403_08831.not_uniform_convergence_uncountable_of_continuumHypothesis`.

## Source correspondence & errata

- `\label{highprobboundsection:theorem}` (`intro.tex:69`, `highprobbound5.tex:3`,
  `arXiv:2403.08831v1`): replacing $\mathrm{Log}(\mathrm{Log}(\min\{n/d, 1/\delta\}))$
  (`highprobbound5.tex:24`) with untruncated $\log_2(\log_2(\min\{n/d, 1/\delta\}))$ vanishes at
  $n = 2 d, \delta = 1 / 2$ and fails for every universal constant $C > 0$.
- `\label{lem:uniform}` (`appendixA3.tex:7-15`, `arXiv:2403.08831v1`): omitting $d \le 2 n$ makes
  the untruncated Blumer bound negative at $d = 10, n = 1, \delta = 1 / 2$, and omitting
  countability/separability of $\mathcal{F}$ allows $\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f)
  = 1$ identically on $[0, 1]$ under `Cardinal.ContinuumHypothesis`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Finite Uniform Measure, Bounded-Support Classes, and Greedy ERM -/

private def uniformFinMeasure (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformFinMeasure m) := by
  refine ⟨?_⟩
  simp only [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)

private lemma uniformFinMeasure_real_apply (m : ℕ) (A : Set (Fin m)) :
    (uniformFinMeasure m).real A =
      ((Finset.univ.filter fun x : Fin m ↦
        @decide (x ∈ A) (Classical.propDecidable _)).card : ℝ) / (m : ℝ) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (· ∈ A)
  have hcnt : Measure.count A = (F.card : ℝ≥0∞) := by
    rw [show A = (F : Set (Fin m)) by ext x; simp [F], Measure.count_apply_finset]
  simp only [Measure.real, uniformFinMeasure, smul_apply, smul_eq_mul, hcnt,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 2

private def boundedTrueClass (m d : ℕ) : Set (Fin m → Bool) :=
  {f | (Finset.univ.filter fun x : Fin m ↦ f x = true).card ≤ d}

private lemma const_false_mem_boundedTrueClass (m d : ℕ) :
    (fun _ : Fin m ↦ false) ∈ boundedTrueClass m d := by simp [boundedTrueClass]

private lemma countable_boundedTrueClass (m d : ℕ) : (boundedTrueClass m d).Countable :=
  (Set.toFinite _).countable

private lemma hasVCDimFun_boundedTrueClass {m d : ℕ} (hdm : d ≤ m) :
    HasVCDimFun (boundedTrueClass m d) d := by
  rw [hasVCDimFun_iff]
  constructor
  · let U : Finset (Fin m) := Finset.map ⟨Fin.castLE hdm, Fin.castLE_injective hdm⟩ Finset.univ
    refine ⟨U, by simp [U], shattersFun_iff.mpr fun g ↦
      ⟨fun x ↦ if x ∈ U then g x else false, ?_, fun x hx ↦ ?_⟩⟩
    · simp only [boundedTrueClass, Set.mem_ofPred_eq]
      have hsub : (Finset.univ.filter fun x : Fin m ↦ (if x ∈ U then g x else false) = true) ⊆
          U := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_contra hxU; simp [hxU] at hx
      exact (Finset.card_le_card hsub).trans (by simp [U])
    · simp only [Finset.mem_coe] at hx; simp [hx]
  · rw [hasVCDimFunLe_iff]
    intro S hS hshat
    obtain ⟨f, hf, hfg⟩ := shattersFun_iff.mp hshat (fun _ ↦ true)
    have hsub : S ⊆ Finset.univ.filter fun x : Fin m ↦ f x = true := fun x hx ↦ by
      simp [hfg x hx]
    have hle : S.card ≤ d := (Finset.card_le_card hsub).trans hf
    omega

private def takeSmallest {α : Type*} [LinearOrder α] (k : ℕ) (U : Finset α) : Finset α :=
  U.filter fun x ↦ (U.filter (· < x)).card < k

private lemma takeSmallest_subset {α : Type*} [LinearOrder α] (k : ℕ) (U : Finset α) :
    takeSmallest k U ⊆ U := Finset.filter_subset _ _

private lemma strictMonoOn_card_filter_lt {α : Type*} [LinearOrder α] (U : Finset α) :
    StrictMonoOn (fun x ↦ (U.filter (· < x)).card) (U : Set α) := fun x hx _ _ hxy ↦
  Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun _ hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2.trans hxy⟩) |>.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩)

private lemma card_takeSmallest_le {α : Type*} [LinearOrder α] (k : ℕ) (U : Finset α) :
    (takeSmallest k U).card ≤ k := by
  let rk : α → ℕ := fun x ↦ (U.filter (· < x)).card
  have hinj : Set.InjOn rk (takeSmallest k U : Set α) :=
    (strictMonoOn_card_filter_lt U).injOn.mono (takeSmallest_subset k U)
  have hsub : (takeSmallest k U).image rk ⊆ Finset.range k := fun _ hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc (takeSmallest k U).card
      = ((takeSmallest k U).image rk).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

private lemma card_takeSmallest_eq_of_le {α : Type*} [LinearOrder α] {k : ℕ} {U : Finset α}
    (hk : k ≤ U.card) : (takeSmallest k U).card = k := by
  let rk : α → ℕ := fun x ↦ (U.filter (· < x)).card
  have hinjU : Set.InjOn rk (U : Set α) := (strictMonoOn_card_filter_lt U).injOn
  have himgU : U.image rk = Finset.range U.card := by
    refine Finset.eq_of_subset_of_card_le (fun _ hj ↦ ?_) ?_
    · rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Finset.card_lt_card
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨x, hx, by simp⟩))
    · rw [Finset.card_range, Finset.card_image_of_injOn hinjU]
  have hinj : Set.InjOn rk (takeSmallest k U : Set α) := hinjU.mono (takeSmallest_subset k U)
  have himg : (takeSmallest k U).image rk = Finset.range k := by
    ext j
    simp only [Finset.mem_image, takeSmallest, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, ⟨_, hlt⟩, h⟩ ↦ h ▸ hlt, fun hj ↦ ?_⟩
    have hjU : j ∈ U.image rk := by rw [himgU, Finset.mem_range]; omega
    rcases Finset.mem_image.mp hjU with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, hj⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

private lemma takeSmallest_subset_of_card_inter_ge {m r k : ℕ} {U : Finset (Fin m)}
    (hk : k ≤ (U ∩ Finset.univ.filter (fun x : Fin m ↦ x.val < r)).card) :
    takeSmallest k U ⊆ Finset.univ.filter (fun x : Fin m ↦ x.val < r) := by
  intro x hx
  simp only [takeSmallest, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_contra hge
  have hsub : U ∩ Finset.univ.filter (fun z : Fin m ↦ z.val < r) ⊆ U.filter (· < x) := by
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, Fin.lt_def.mpr (by omega)⟩
  have hle := Finset.card_le_card hsub
  omega

private def greedyBoundedERM (m d : ℕ) (L : List (Fin m × Bool)) : Fin m → Bool :=
  let pos : Finset (Fin m) := Finset.univ.filter fun x ↦ (x, true) ∈ L
  let unseen : Finset (Fin m) :=
    Finset.univ.filter fun x ↦ (x, true) ∉ L ∧ (x, false) ∉ L
  if pos.card ≤ d then
    let chosen := pos ∪ takeSmallest (d - pos.card) unseen
    fun x ↦ decide (x ∈ chosen)
  else
    fun _ ↦ false

private lemma isERM_greedyBoundedERM (m d : ℕ) :
    IsERM (boundedTrueClass m d) (greedyBoundedERM m d) := by
  rw [isERM_iff]
  refine ⟨fun f_star hf n S ↦ ?_, fun _ _ _ ↦ Measurable.of_discrete⟩
  rw [mem_consistentSubclass_iff]
  set L := labelledSample f_star S
  let pos : Finset (Fin m) := Finset.univ.filter fun x ↦ (x, true) ∈ L
  let unseen : Finset (Fin m) :=
    Finset.univ.filter fun x ↦ (x, true) ∉ L ∧ (x, false) ∉ L
  have hpos_sub : pos ⊆ Finset.univ.filter fun x : Fin m ↦ f_star x = true := by
    intro x hx
    simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, L, mem_labelledSample_iff] at hx
    rcases hx with ⟨i, hi⟩
    injection hi with hSi hval
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hSi] at hval
  have hpos_le : pos.card ≤ d := (Finset.card_le_card hpos_sub).trans hf
  let chosen : Finset (Fin m) := pos ∪ takeSmallest (d - pos.card) unseen
  have hfn : learnedFun (greedyBoundedERM m d) f_star S = fun x ↦ decide (x ∈ chosen) := by
    rw [learnedFun_def]; simp only [greedyBoundedERM, hpos_le, ↓reduceIte, pos, unseen, chosen, L]
  rw [hfn]
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [boundedTrueClass, Set.mem_ofPred_eq, decide_eq_true_eq, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    calc chosen.card
        ≤ pos.card + (takeSmallest (d - pos.card) unseen).card := Finset.card_union_le _ _
      _ ≤ pos.card + (d - pos.card) := Nat.add_le_add_left (card_takeSmallest_le _ _) _
      _ = d := by omega
  · have hmemL : (S i, f_star (S i)) ∈ L := mem_labelledSample_iff.mpr ⟨i, rfl⟩
    cases hval : f_star (S i)
    · rw [hval] at hmemL
      have hnot_pos : S i ∉ pos := by
        simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, L, mem_labelledSample_iff]
        rintro ⟨j, hj⟩; injection hj with hSj hfj
        rw [hSj, hval] at hfj; exact Bool.noConfusion hfj
      have hnot_unseen : S i ∉ unseen := by
        simp only [unseen, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ h ↦ h hmemL
      have hnot_chosen : S i ∉ chosen := by
        simp only [chosen, Finset.mem_union, not_or]
        exact ⟨hnot_pos, fun h ↦ hnot_unseen (takeSmallest_subset _ _ h)⟩
      simp [hnot_chosen]
    · rw [hval] at hmemL
      have hin_chosen : S i ∈ chosen :=
        Finset.mem_union_left _ (by simp [pos, hmemL])
      simp [hin_chosen]

private lemma learnedFun_greedyBoundedERM_false {m d n : ℕ} (S : Fin n → Fin m) :
    learnedFun (greedyBoundedERM m d) (fun _ ↦ false) S =
      fun x ↦ decide (x ∈ takeSmallest d
        (Finset.univ.filter fun y : Fin m ↦ ∀ i : Fin n, S i ≠ y)) := by
  rw [learnedFun_def]
  dsimp only [greedyBoundedERM]
  have hpos : (Finset.univ.filter fun x : Fin m ↦
      (x, true) ∈ labelledSample (fun _ : Fin m ↦ false) S) = ∅ := by
    ext x; simp [mem_labelledSample_iff]
  have hunseen : (Finset.univ.filter fun x : Fin m ↦
      (x, true) ∉ labelledSample (fun _ : Fin m ↦ false) S ∧
        (x, false) ∉ labelledSample (fun _ : Fin m ↦ false) S) =
      Finset.univ.filter fun y : Fin m ↦ ∀ i : Fin n, S i ≠ y := by
    ext x; simp [mem_labelledSample_iff]
  rw [hpos, hunseen]
  simp

/-! ### 2. Universe-Polymorphic Equiv Transport -/

section EquivTransport

private lemma isProbabilityMeasure_map_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : Y ≃ᵐ X) (P : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map e.symm) :=
  ⟨by rw [e.symm.map_apply, Set.preimage_univ, measure_univ]⟩

private lemma hasVCDimFun_comp_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (e : Y ≃ᵐ X) {ℱ : Set (X → Bool)} {d : ℕ} (hvc : HasVCDimFun ℱ d) :
    HasVCDimFun ((fun f : X → Bool ↦ f ∘ e) '' ℱ) d := by
  have hshat : ∀ U : Finset Y, ShattersFun ((fun f : X → Bool ↦ f ∘ e) '' ℱ) (U : Set Y) ↔
      ShattersFun ℱ ((U.map e.toEquiv.toEmbedding : Finset X) : Set X) := fun U ↦ by
    simp only [shattersFun_iff, Set.mem_image, Finset.coe_map, Equiv.coe_toEmbedding,
      MeasurableEquiv.coe_toEquiv]
    refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
    · obtain ⟨_, ⟨f, hf, rfl⟩, hfg⟩ := h (g ∘ e)
      exact ⟨f, hf, by rintro _ ⟨y, hy, rfl⟩; exact hfg y hy⟩
    · obtain ⟨f, hf, hfg⟩ := h (g ∘ e.symm)
      exact ⟨f ∘ e, ⟨f, hf, rfl⟩, fun y hy ↦ by simpa using hfg (e y) ⟨y, hy, rfl⟩⟩
  rw [hasVCDimFun_iff] at hvc ⊢
  refine ⟨?_, hasVCDimFunLe_iff.mpr fun U hU hSU ↦
    hasVCDimFunLe_iff.mp hvc.2 (U.map e.toEquiv.toEmbedding) (by simp [hU]) ((hshat U).mp hSU)⟩
  obtain ⟨S, hcard, hS⟩ := hvc.1
  let U : Finset Y := S.map e.symm.toEquiv.toEmbedding
  refine ⟨U, by simp [U, hcard], (hshat U).mpr ?_⟩
  rwa [show U.map e.toEquiv.toEmbedding = S by ext x; simp [U]]

private def liftLearner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : Y ≃ᵐ X) (f_hat : Learner X) : Learner Y :=
  fun L y ↦ f_hat (L.map (Prod.map e id)) (e y)

private lemma learnedFun_liftLearner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : Y ≃ᵐ X) (f_hat : Learner X) (f_star : X → Bool) {n : ℕ} (S : Fin n → Y) :
    learnedFun (liftLearner e f_hat) (f_star ∘ e) S =
      learnedFun f_hat f_star (e ∘ S) ∘ e := by
  ext y
  rw [learnedFun_def, learnedFun_def, liftLearner]
  have hL : (labelledSample (f_star ∘ e) S).map (Prod.map e id) =
      labelledSample f_star (e ∘ S) := by
    simp [labelledSample_def, List.map_ofFn, Function.comp_def]
  rw [hL]; rfl

private lemma isERM_liftLearner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : Y ≃ᵐ X) {ℱ : Set (X → Bool)} {f_hat : Learner X} (h : IsERM ℱ f_hat) :
    IsERM ((fun f : X → Bool ↦ f ∘ e) '' ℱ) (liftLearner e f_hat) := by
  rw [isERM_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f_star, hf, rfl⟩ n S
    rw [mem_consistentSubclass_iff, learnedFun_liftLearner]
    exact ⟨⟨learnedFun f_hat f_star (e ∘ S), h.learned_mem hf (e ∘ S), rfl⟩,
      fun i ↦ h.learned_consistent hf (e ∘ S) i⟩
  · rintro _ ⟨f_star, hf, rfl⟩ n
    have heq : (fun p : (Fin n → Y) × Y ↦
        learnedFun (liftLearner e f_hat) (f_star ∘ e) p.1 p.2) =
        (fun q : (Fin n → X) × X ↦ learnedFun f_hat f_star q.1 q.2) ∘
          fun p : (Fin n → Y) × Y ↦ (e ∘ p.1, e p.2) := by
      ext p; exact congrFun (learnedFun_liftLearner e f_hat f_star p.1) p.2
    rw [heq]
    exact (h.measurable_learned hf n).comp ((measurable_pi_iff.mpr fun i ↦
      e.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      (e.measurable.comp measurable_snd))

private lemma pacError_map_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : Y ≃ᵐ X) (P : Measure X) (f_star f : X → Bool) :
    pacError (P.map e.symm) (f_star ∘ e) (f ∘ e) = pacError P f_star f := by
  rw [pacError_def, pacError_def, Measure.real, Measure.real, e.symm.map_apply]
  congr 2; ext x; simp

private lemma sSup_pacError_consistentSubclass_map_symm {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (e : Y ≃ᵐ X) (P : Measure X) (ℱ : Set (X → Bool))
    (f_star : X → Bool) {n : ℕ} (S : Fin n → Y) :
    sSup (pacError (P.map e.symm) (f_star ∘ e) ''
      consistentSubclass ((fun f : X → Bool ↦ f ∘ e) '' ℱ) (f_star ∘ e) S) =
      sSup (pacError P f_star '' consistentSubclass ℱ f_star (e ∘ S)) := by
  congr 1; ext r
  simp only [Set.mem_image, mem_consistentSubclass_iff]
  exact ⟨fun ⟨_, ⟨⟨g, hg, rfl⟩, hc⟩, hr⟩ ↦ ⟨g, ⟨hg, fun i ↦ hc i⟩,
      (pacError_map_symm e P f_star g).symm.trans hr⟩,
    fun ⟨g, ⟨hg, hc⟩, hr⟩ ↦ ⟨g ∘ e, ⟨⟨g, hg, rfl⟩, fun i ↦ hc i⟩,
      (pacError_map_symm e P f_star g).trans hr⟩⟩

private lemma measurePreserving_pi_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (e : Y ≃ᵐ X) (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    let P' : Measure Y := P.map e.symm
    have : IsProbabilityMeasure P' := isProbabilityMeasure_map_symm e P
    MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ e)
      (iidSampleMeasure P' n) (iidSampleMeasure P n) := by
  intro P' _
  rw [iidSampleMeasure_def, iidSampleMeasure_def]
  have he : MeasurePreserving e P' P :=
    ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  exact measurePreserving_pi (fun _ : Fin n ↦ P') (fun _ : Fin n ↦ P) (fun _ ↦ he)

end EquivTransport

/-! ### 3. Counterexample to Untruncated Double Logarithm in Majority-of-Three -/

private lemma bool_toNat_add_three_le_maj3 (b₁ b₂ b₃ : Bool) :
    b₁.toNat + b₂.toNat + b₃.toNat ≤
      1 + 2 * ((b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)).toNat := by
  revert b₁ b₂ b₃; decide

private lemma card_filter_lt_fin {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun x : Fin m ↦ x.val < r).card = r := by
  have heq : (Finset.univ.filter fun x : Fin m ↦ x.val < r) =
      Finset.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma markov_sample_hits_prefix_le_one_div_seven {d : ℕ} (hd : 1 ≤ d) :
    (iidSampleMeasure (uniformFinMeasure (28 * d)) (2 * d)).real
      {S : Fin (2 * d) → Fin (28 * d) |
        d ≤ (Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d).card} ≤ 1 / 7 := by
  let P := uniformFinMeasure (28 * d)
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure (by omega)
  let μ := iidSampleMeasure P (2 * d)
  let B : Set (Fin (28 * d)) := {x | x.val < 2 * d}
  let g : Fin (28 * d) → ℝ≥0∞ := B.indicator 1
  have hPB : P B = (2 * d : ℝ≥0∞) / (28 * d : ℝ≥0∞) := by
    have hcnt : Measure.count B = (2 * d : ℝ≥0∞) := by
      rw [show B = ((Finset.univ.filter fun x : Fin (28 * d) ↦ x.val < 2 * d :
        Finset (Fin (28 * d))) : Set (Fin (28 * d))) by ext x; simp [B],
        Measure.count_apply_finset, card_filter_lt_fin (by omega), Nat.cast_mul, Nat.cast_ofNat]
    simp [P, uniformFinMeasure, smul_apply, hcnt, div_eq_mul_inv, mul_comm]
  have hsum_lint : ∀ s : Finset (Fin (2 * d)),
      ∫⁻ S, (∑ k ∈ s, g (S k)) ∂μ = ∑ _ ∈ s, P B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left Measurable.of_discrete, ih]
      have hmp : MeasurePreserving (Function.eval a) μ P := by
        change MeasurePreserving (Function.eval a) (iidSampleMeasure P (2 * d)) P
        rw [iidSampleMeasure_def]
        exact measurePreserving_eval (fun _ : Fin (2 * d) ↦ P) a
      rw [hmp.lintegral_comp Measurable.of_discrete,
        lintegral_indicator_one MeasurableSet.of_discrete]
  let Bad : Set (Fin (2 * d) → Fin (28 * d)) :=
    {S | d ≤ (Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d).card}
  have hBad_sub : Bad ⊆ {S | (d : ℝ≥0∞) ≤ ∑ k : Fin (2 * d), g (S k)} := fun S hS ↦ by
    have hcard : (∑ k : Fin (2 * d), g (S k)) =
        ((Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d).card : ℝ≥0∞) := by
      simp [g, B, Set.indicator_apply, Finset.sum_boole]
    rw [Set.mem_ofPred_eq, hcard]
    exact Nat.cast_le.mpr hS
  have hle_enn : (d : ℝ≥0∞) * μ Bad ≤ (2 * d : ℝ≥0∞) * P B := by
    calc (d : ℝ≥0∞) * μ Bad
        ≤ (d : ℝ≥0∞) * μ {S | (d : ℝ≥0∞) ≤ ∑ k : Fin (2 * d), g (S k)} :=
          mul_le_mul_right (measure_mono hBad_sub) _
      _ ≤ ∫⁻ S, (∑ k : Fin (2 * d), g (S k)) ∂μ :=
          mul_meas_ge_le_lintegral₀ Measurable.of_discrete.aemeasurable (d : ℝ≥0∞)
      _ = ∑ _ : Fin (2 * d), P B := hsum_lint Finset.univ
      _ = (2 * d : ℝ≥0∞) * P B := by simp [Nat.cast_mul]
  have hfin : (2 * d : ℝ≥0∞) * P B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
      (measure_ne_top P B)
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
    (measure_ne_top μ Bad)) hfin).mpr hle_enn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, hPB,
    ENNReal.toReal_div] at hreal
  change (d : ℝ) * μ.real Bad ≤ _ at hreal
  change μ.real Bad ≤ 1 / 7
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hrhs : (2 * (d : ℝ)) * ((2 * (d : ℝ)) / (28 * (d : ℝ))) = (d : ℝ) / 7 := by
    field_simp [hd_ne]; ring
  nlinarith

private lemma majOfThree_pacError_ge_one_div_fiftysix {d : ℕ} (hd : 1 ≤ d)
    {S₁ S₂ S₃ : Fin (2 * d) → Fin (28 * d)}
    (hS₁ : (Finset.univ.filter fun k : Fin (2 * d) ↦ (S₁ k).val < 2 * d).card < d)
    (hS₂ : (Finset.univ.filter fun k : Fin (2 * d) ↦ (S₂ k).val < 2 * d).card < d)
    (hS₃ : (Finset.univ.filter fun k : Fin (2 * d) ↦ (S₃ k).val < 2 * d).card < d) :
    1 / 56 ≤ pacError (uniformFinMeasure (28 * d)) (fun _ ↦ false)
      (majOfThree (greedyBoundedERM (28 * d) d) (fun _ ↦ false) S₁ S₂ S₃) := by
  let B : Finset (Fin (28 * d)) := Finset.univ.filter fun x : Fin (28 * d) ↦ x.val < 2 * d
  have hB_card : B.card = 2 * d := card_filter_lt_fin (by omega)
  let f_star : Fin (28 * d) → Bool := fun _ ↦ false
  let f_hat := greedyBoundedERM (28 * d) d
  have hsingle : ∀ S : Fin (2 * d) → Fin (28 * d),
      (Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d).card < d →
      ∑ x ∈ B, (learnedFun f_hat f_star S x).toNat = d := fun S hS ↦ by
    let unseen : Finset (Fin (28 * d)) :=
      Finset.univ.filter fun y : Fin (28 * d) ↦ ∀ i : Fin (2 * d), S i ≠ y
    let hitsFin : Finset (Fin (2 * d)) :=
      Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d
    have hB_sub : B ⊆ (unseen ∩ B) ∪ hitsFin.image S := fun x hxB ↦ by
      by_cases hxU : x ∈ unseen
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxU, hxB⟩)
      · simp only [unseen, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Classical.not_not] at hxU
        rcases hxU with ⟨k, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, by simp [hitsFin, hxB], rfl⟩)
    have hcard_inter : d ≤ (unseen ∩ B).card := by
      have h1 := Finset.card_le_card hB_sub
      have h2 := Finset.card_union_le (unseen ∩ B) (hitsFin.image S)
      have h3 : (hitsFin.image S).card ≤ hitsFin.card := Finset.card_image_le
      have h4 : hitsFin.card < d := hS
      omega
    have hsubB : takeSmallest d unseen ⊆ B := takeSmallest_subset_of_card_inter_ge hcard_inter
    have hcard_ts : (takeSmallest d unseen).card = d := card_takeSmallest_eq_of_le
      (hcard_inter.trans (Finset.card_le_card Finset.inter_subset_left))
    rw [show f_hat = greedyBoundedERM (28 * d) d from rfl,
      show f_star = fun _ ↦ false from rfl, learnedFun_greedyBoundedERM_false]
    change ∑ x ∈ B, (decide (x ∈ takeSmallest d unseen)).toNat = d
    have hterm : ∀ x : Fin (28 * d), (decide (x ∈ takeSmallest d unseen)).toNat =
        if x ∈ takeSmallest d unseen then 1 else 0 := fun x ↦ by
      by_cases hx : x ∈ takeSmallest d unseen <;> simp [hx]
    simp_rw [hterm]
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsubB, hcard_ts]
  let f₁ := learnedFun f_hat f_star S₁
  let f₂ := learnedFun f_hat f_star S₂
  let f₃ := learnedFun f_hat f_star S₃
  have hsum3 : ∑ x ∈ B, ((f₁ x).toNat + (f₂ x).toNat + (f₃ x).toNat) = 3 * d := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsingle S₁ hS₁, hsingle S₂ hS₂,
      hsingle S₃ hS₃]; omega
  have hpwise : ∑ x ∈ B, ((f₁ x).toNat + (f₂ x).toNat + (f₃ x).toNat) ≤
      ∑ x ∈ B, (1 + 2 * (maj3 f₁ f₂ f₃ x).toNat) :=
    Finset.sum_le_sum fun x _ ↦ by rw [maj3_def]; exact bool_toNat_add_three_le_maj3 _ _ _
  let M : Finset (Fin (28 * d)) := B.filter fun x ↦ maj3 f₁ f₂ f₃ x = true
  have hmaj_sum : ∑ x ∈ B, (1 + 2 * (maj3 f₁ f₂ f₃ x).toNat) = 2 * d + 2 * M.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hB_card, ← Finset.mul_sum]
    have hterm : ∀ x : Fin (28 * d),
        (maj3 f₁ f₂ f₃ x).toNat = if maj3 f₁ f₂ f₃ x = true then 1 else 0 := fun x ↦ by
      cases maj3 f₁ f₂ f₃ x <;> rfl
    simp [M, hterm]
  have hM_sub : M ⊆ Finset.univ.filter fun x : Fin (28 * d) ↦
      @decide (x ∈ {y : Fin (28 * d) |
        majOfThree f_hat f_star S₁ S₂ S₃ y ≠ f_star y}) (Classical.propDecidable _) := by
    intro x hx
    simp only [M, Finset.mem_filter] at hx
    simp [f_star, majOfThree_apply, f₁, f₂, f₃, hx.2]
  have hcard_err : d ≤ 2 * (Finset.univ.filter fun x : Fin (28 * d) ↦
      @decide (x ∈ {y : Fin (28 * d) |
        majOfThree f_hat f_star S₁ S₂ S₃ y ≠ f_star y}) (Classical.propDecidable _)).card := by
    have := Finset.card_le_card hM_sub; omega
  have hcast : (d : ℝ) ≤ 2 * ((Finset.univ.filter fun x : Fin (28 * d) ↦
      @decide (x ∈ {y : Fin (28 * d) |
        majOfThree f_hat f_star S₁ S₂ S₃ y ≠ f_star y}) (Classical.propDecidable _)).card : ℝ) :=
    by exact_mod_cast hcard_err
  rw [pacError_def, uniformFinMeasure_real_apply, Nat.cast_mul, Nat.cast_ofNat,
    le_div_iff₀ (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); linarith)]
  linarith

/-- For every VC dimension $d \ge 1$, on the finite discrete instance space $\mathrm{Fin}(28 d)$
there exist a probability measure $P$, a hypothesis class
$\mathcal{F} \subseteq (\mathrm{Fin}(28 d) \to \mathrm{Bool})$ of exact VC dimension $d$, a target
$f^\star \in \mathcal{F}$, and a jointly measurable ERM $\widehat{f}$ for $\mathcal{F}$ such that
at sample size $n = 2 d$, for every threshold $B < 1 / 56$, the Majority-of-Three generalization
error satisfies $\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2},
\widehat{f}_{S_3})) \le B$ with probability at most $3 / 7 < 1 / 2$ over
$(S_1, S_2, S_3) \sim P^{2 d} \times (P^{2 d} \times P^{2 d})$. -/
theorem exists_erm_majOfThree_pacError_ge_at_two_mul_vcDim {d : ℕ} (hd : 1 ≤ d) :
    ∃ (P : Measure (Fin (28 * d))) (_ : IsProbabilityMeasure P)
      (ℱ : Set (Fin (28 * d) → Bool)) (f_star : Fin (28 * d) → Bool)
      (f_hat : Learner (Fin (28 * d))),
      HasVCDimFun ℱ d ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
      ∀ ⦃B : ℝ⦄, B < 1 / 56 →
        ((iidSampleMeasure P (2 * d)).prod
          ((iidSampleMeasure P (2 * d)).prod (iidSampleMeasure P (2 * d)))).real
          {S : (Fin (2 * d) → Fin (28 * d)) ×
              (Fin (2 * d) → Fin (28 * d)) × (Fin (2 * d) → Fin (28 * d)) |
            pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤ B} ≤ 3 / 7 := by
  let P := uniformFinMeasure (28 * d)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure (by omega)
  let f_star : Fin (28 * d) → Bool := fun _ ↦ false
  let f_hat := greedyBoundedERM (28 * d) d
  refine ⟨P, hP, boundedTrueClass (28 * d) d, f_star, f_hat,
    hasVCDimFun_boundedTrueClass (by omega), const_false_mem_boundedTrueClass _ _,
    isERM_greedyBoundedERM _ _, fun B hB ↦ ?_⟩
  let μ := iidSampleMeasure P (2 * d)
  let ν := μ.prod (μ.prod μ)
  let Bad₁ : Set (Fin (2 * d) → Fin (28 * d)) :=
    {S | d ≤ (Finset.univ.filter fun k : Fin (2 * d) ↦ (S k).val < 2 * d).card}
  have hBad₁ : μ.real Bad₁ ≤ 1 / 7 := markov_sample_hits_prefix_le_one_div_seven hd
  let E₁ : Set ((Fin (2 * d) → Fin (28 * d)) ×
      (Fin (2 * d) → Fin (28 * d)) × (Fin (2 * d) → Fin (28 * d))) := Bad₁ ×ˢ Set.univ
  let E₂ : Set ((Fin (2 * d) → Fin (28 * d)) ×
      (Fin (2 * d) → Fin (28 * d)) × (Fin (2 * d) → Fin (28 * d))) :=
    Set.univ ×ˢ (Bad₁ ×ˢ Set.univ)
  let E₃ : Set ((Fin (2 * d) → Fin (28 * d)) ×
      (Fin (2 * d) → Fin (28 * d)) × (Fin (2 * d) → Fin (28 * d))) :=
    Set.univ ×ˢ (Set.univ ×ˢ Bad₁)
  have hsub : {S : (Fin (2 * d) → Fin (28 * d)) ×
      (Fin (2 * d) → Fin (28 * d)) × (Fin (2 * d) → Fin (28 * d)) |
        pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤ B} ⊆
      (E₁ ∪ E₂) ∪ E₃ := fun S hS ↦ by
    by_contra hnot
    simp only [Set.mem_union, E₁, E₂, E₃, Set.mem_prod, Set.mem_univ, and_true, true_and,
      not_or, Bad₁, Set.mem_ofPred_eq, not_le] at hnot
    linarith [majOfThree_pacError_ge_one_div_fiftysix hd hnot.1.1 hnot.1.2 hnot.2,
      Set.mem_ofPred_eq.mp hS]
  have hE₁ : ν.real E₁ = μ.real Bad₁ := by simp [ν, E₁, Measure.real, Measure.prod_prod]
  have hE₂ : ν.real E₂ = μ.real Bad₁ := by simp [ν, E₂, Measure.real, Measure.prod_prod]
  have hE₃ : ν.real E₃ = μ.real Bad₁ := by simp [ν, E₃, Measure.real, Measure.prod_prod]
  linarith [measureReal_mono (μ := ν) hsub, measureReal_union_le (E₁ ∪ E₂) E₃ (μ := ν),
    measureReal_union_le E₁ E₂ (μ := ν)]

/-- For every constant $C \in \mathbb{R}$ and every universe $u$, there exists a finite measurable
instance space $\mathcal{X} : \mathrm{Type}\,u$, probability measure $P$, hypothesis class
$\mathcal{F}$ of exact VC dimension $d \ge 1$, target $f^\star \in \mathcal{F}$, ERM algorithm
$\widehat{f}$, sample size $n \ge 1$, and confidence parameter $\delta \in (0, 1 / 2]$ such that
the untruncated double-logarithm Majority-of-Three bound fails with probability strictly greater
than $\delta$. -/
theorem exists_counterexample_majOfThree_untruncated_logb.{u} (C : ℝ) :
    ∃ (d n : ℕ) (X : Type u) (_ : MeasurableSpace X) (P : Measure X)
      (_ : IsProbabilityMeasure P) (ℱ : Set (X → Bool)) (f_star : X → Bool)
      (f_hat : Learner X) (δ : ℝ),
      1 ≤ d ∧ 1 ≤ n ∧ δ ∈ Set.Ioc 0 (1 / 2) ∧
      HasVCDimFun ℱ d ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
      ((iidSampleMeasure P n).prod
        ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
        {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
          pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
            C * ((d : ℝ) / (n : ℝ) *
              Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
              Real.logb 2 (1 / δ) / (n : ℝ))} < 1 - δ := by
  let d : ℕ := max 1 (⌈28 * C⌉₊ + 1)
  have hd : 1 ≤ d := le_max_left _ _
  let n : ℕ := 2 * d
  let δ : ℝ := 1 / 2
  obtain ⟨P₀, hP₀, ℱ₀, f_star₀, f_hat₀, hvc₀, hf₀, herm₀, hprob₀⟩ :=
    exists_erm_majOfThree_pacError_ge_at_two_mul_vcDim hd
  let Y : Type u := ULift.{u} (Fin (28 * d))
  let e : Y ≃ᵐ Fin (28 * d) := MeasurableEquiv.ulift
  let P : Measure Y := P₀.map e.symm
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_map_symm e P₀
  let ℱ : Set (Y → Bool) := (fun f : Fin (28 * d) → Bool ↦ f ∘ e) '' ℱ₀
  let f_star : Y → Bool := f_star₀ ∘ e
  let f_hat : Learner Y := liftLearner e f_hat₀
  let B : ℝ := C * ((d : ℝ) / (n : ℝ) *
    Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
    Real.logb 2 (1 / δ) / (n : ℝ))
  have hB_eq : B = C / (2 * (d : ℝ)) := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnd : (n : ℝ) / (d : ℝ) = 2 := by
      simp only [n, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hd_ne]
    have hinvδ : (1 : ℝ) / δ = 2 := by norm_num [δ]
    dsimp only [B]
    rw [hnd, hinvδ, min_self, Real.logb_self_eq_one one_lt_two, Real.logb_one]
    simp only [mul_zero, zero_add, n, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hB_lt : B < 1 / 56 := by
    rw [hB_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
    have hceil : 28 * C ≤ (⌈28 * C⌉₊ : ℝ) := Nat.le_ceil (28 * C)
    have hle : (⌈28 * C⌉₊ + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right 1 (⌈28 * C⌉₊ + 1)
    linarith
  refine ⟨d, n, Y, inferInstance, P, hP, ℱ, f_star, f_hat, δ, hd, by omega,
    ⟨by norm_num [δ], le_rfl⟩, hasVCDimFun_comp_measurableEquiv e hvc₀, ⟨f_star₀, hf₀, rfl⟩,
    isERM_liftLearner e herm₀, ?_⟩
  let e_pi : (Fin n → Y) ≃ᵐ (Fin n → Fin (28 * d)) := MeasurableEquiv.piCongrRight fun _ ↦ e
  have hmp_pi : MeasurePreserving e_pi (iidSampleMeasure P n) (iidSampleMeasure P₀ n) :=
    measurePreserving_pi_measurableEquiv e P₀ n
  let e_prod := e_pi.prodCongr (e_pi.prodCongr e_pi)
  have hmp_prod : MeasurePreserving e_prod
      ((iidSampleMeasure P n).prod ((iidSampleMeasure P n).prod (iidSampleMeasure P n)))
      ((iidSampleMeasure P₀ n).prod ((iidSampleMeasure P₀ n).prod (iidSampleMeasure P₀ n))) :=
    hmp_pi.prod (hmp_pi.prod hmp_pi)
  have hset : {S : (Fin n → Y) × (Fin n → Y) × (Fin n → Y) |
      pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤ B} =
      e_prod ⁻¹' {T : (Fin n → Fin (28 * d)) ×
          (Fin n → Fin (28 * d)) × (Fin n → Fin (28 * d)) |
        pacError P₀ f_star₀ (majOfThree f_hat₀ f_star₀ T.1 T.2.1 T.2.2) ≤ B} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hmaj : majOfThree f_hat f_star S.1 S.2.1 S.2.2 =
        majOfThree f_hat₀ f_star₀ (e ∘ S.1) (e ∘ S.2.1) (e ∘ S.2.2) ∘ e := by
      ext y
      simp only [Function.comp_apply, majOfThree_apply, f_hat, f_star, learnedFun_liftLearner,
        maj3_def]
    rw [hmaj, show f_star = f_star₀ ∘ e from rfl, pacError_map_symm]
    rfl
  rw [hset, Measure.real, ← e_prod.map_apply, hmp_prod.map_eq]
  change ((iidSampleMeasure P₀ n).prod
    ((iidSampleMeasure P₀ n).prod (iidSampleMeasure P₀ n))).real _ < _
  have hle := hprob₀ hB_lt
  norm_num [δ]
  linarith

/-- No positive universal constant $C > 0$ satisfies the Majority-of-Three high-probability bound
when the truncated logarithm $\mathrm{truncLog}$ in the double-logarithm term is replaced by the
untruncated base-$2$ logarithm $\log_2$. -/
theorem not_exists_const_majOfThree_untruncated_logb.{u} :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ),
        1 ≤ d → HasVCDimFun ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool),
          f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
                1 - δ ≤ ((iidSampleMeasure P n).prod
                  ((iidSampleMeasure P n).prod (iidSampleMeasure P n))).real
                  {S : (Fin n → X) × (Fin n → X) × (Fin n → X) |
                    pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ≤
                      C * ((d : ℝ) / (n : ℝ) *
                        Real.logb 2 (Real.logb 2 (min ((n : ℝ) / (d : ℝ)) (1 / δ))) +
                        Real.logb 2 (1 / δ) / (n : ℝ))} := by
  rintro ⟨C, _, hall⟩
  obtain ⟨d, n, X, hmeas, P, hP, ℱ, f_star, f_hat, δ, hd, hn, hδ, hvc, hf, herm, hlt⟩ :=
    exists_counterexample_majOfThree_untruncated_logb.{u} C
  linarith [@hall X hmeas ℱ d hd hvc P hP f_star hf f_hat herm n hn δ hδ]

/-! ### 4. Counterexample to Missing $d \le 2 n$ in Untruncated Uniform Convergence -/

private lemma measureReal_sSup_consistentSubclass_le_eq_zero {X : Type*} [MeasurableSpace X]
    (P : Measure X) {ℱ : Set (X → Bool)} {f_star : X → Bool} {n : ℕ} {B : ℝ}
    (hgt : ∀ S : Fin n → X, B < sSup (pacError P f_star '' consistentSubclass ℱ f_star S)) :
    (iidSampleMeasure P n).real
      {S : Fin n → X | sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B} = 0 := by
  have hemp : {S : Fin n → X |
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤ B} = ∅ := by
    ext S; simp [not_le.mpr (hgt S)]
  rw [hemp, measureReal_empty]

private lemma blumer_rhs_neg_at_ten_one_half :
    2 * ((10 : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℝ) / 10) +
      Real.logb 2 (2 / (1 / 2 : ℝ))) / 1 < 0 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hpow_lt : (Real.exp 1 / 5) ^ 10 < (3 / 5 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have hprod_lt : (2 : ℝ) ^ 2 * (Real.exp 1 / 5) ^ 10 < 1 := by
    have : (2 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ 10 < 1 := by norm_num
    linarith
  have hlog_lt : Real.logb 2 ((2 : ℝ) ^ 2 * (Real.exp 1 / 5) ^ 10) < 0 :=
    (Real.logb_lt_logb one_lt_two (by positivity) hprod_lt).trans_eq Real.logb_one
  have hlog_expand : Real.logb 2 ((2 : ℝ) ^ 2 * (Real.exp 1 / 5) ^ 10) =
      2 + 10 * Real.logb 2 (Real.exp 1 / 5) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; ring
  have hlog_four : Real.logb 2 (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; ring
  rw [show 2 * Real.exp 1 * (1 : ℝ) / 10 = Real.exp 1 / 5 by ring, hlog_four]
  linarith

/-- On $\mathrm{Fin}\,12$ equipped with the uniform probability measure, at VC dimension $d = 10$,
sample size $n = 1$, and confidence $\delta = 1 / 2$ (where $d > 2 n$), there exist a finite
hypothesis class $\mathcal{F}$ of exact VC dimension $10$, a target $f^\star \in \mathcal{F}$, and
a jointly measurable ERM $\widehat{f}$ such that for every $S : \mathrm{Fin}\,1 \to
\mathrm{Fin}\,12$, both $\mathrm{err}_P(\widehat{f}_S) = 5 / 6$ and
$\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) = 5 / 6$, while the untruncated uniform convergence
bound $2 (d \log_2(2 e n / d) + \log_2(2 / \delta)) / n$ is strictly negative, giving probability
$0 < 1 - \delta$. -/
theorem exists_fin_counterexample_blumer_without_vcDim_le_two_mul :
    ∃ (P : Measure (Fin 12)) (_ : IsProbabilityMeasure P)
      (ℱ : Set (Fin 12 → Bool)) (f_star : Fin 12 → Bool) (f_hat : Learner (Fin 12)),
      ℱ.Countable ∧ (∀ f ∈ ℱ, Measurable f) ∧
      HasVCDimFun ℱ 10 ∧ f_star ∈ ℱ ∧ IsERM ℱ f_hat ∧
      (∀ S : Fin 1 → Fin 12,
        pacError P f_star (learnedFun f_hat f_star S) = 5 / 6 ∧
        sSup (pacError P f_star '' consistentSubclass ℱ f_star S) = 5 / 6) ∧
      (iidSampleMeasure P 1).real {S : Fin 1 → Fin 12 |
        pacError P f_star (learnedFun f_hat f_star S) ≤
          2 * ((10 : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℕ) / (10 : ℕ)) +
            Real.logb 2 (2 / (1 / 2 : ℝ))) / (1 : ℕ)} = 0 ∧
      (iidSampleMeasure P 1).real {S : Fin 1 → Fin 12 |
        sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
          2 * ((10 : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℕ) / (10 : ℕ)) +
            Real.logb 2 (2 / (1 / 2 : ℝ))) / (1 : ℕ)} = 0 := by
  let P := uniformFinMeasure 12
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure (by omega)
  let ℱ := boundedTrueClass 12 10
  let f_star : Fin 12 → Bool := fun _ ↦ false
  let f_hat := greedyBoundedERM 12 10
  have hf : f_star ∈ ℱ := const_false_mem_boundedTrueClass 12 10
  have herm : IsERM ℱ f_hat := isERM_greedyBoundedERM 12 10
  have herr_eq : ∀ S : Fin 1 → Fin 12,
      pacError P f_star (learnedFun f_hat f_star S) = 5 / 6 ∧
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) = 5 / 6 := fun S ↦ by
    let unseen : Finset (Fin 12) := Finset.univ.filter fun y : Fin 12 ↦ ∀ i : Fin 1, S i ≠ y
    have hunseen : unseen = Finset.univ.erase (S 0) := by
      ext y; simp [unseen, Fin.forall_fin_one, ne_comm]
    have hcard_ts : (takeSmallest 10 unseen).card = 10 :=
      card_takeSmallest_eq_of_le (by simp [hunseen])
    have hpac : pacError P f_star (learnedFun f_hat f_star S) = 5 / 6 := by
      rw [pacError_def, uniformFinMeasure_real_apply,
        show f_hat = greedyBoundedERM 12 10 from rfl,
        show f_star = fun _ ↦ false from rfl, learnedFun_greedyBoundedERM_false]
      have hfilt : (Finset.univ.filter fun x : Fin 12 ↦
          @decide (x ∈ {y : Fin 12 |
            decide (y ∈ takeSmallest 10 unseen) ≠ false}) (Classical.propDecidable _)) =
          takeSmallest 10 unseen := by ext x; simp
      rw [hfilt, hcard_ts]; norm_num
    have hub : ∀ g ∈ ℱ, pacError P f_star g ≤ 5 / 6 := fun g hg ↦ by
      rw [pacError_def, uniformFinMeasure_real_apply]
      have hfilt : (Finset.univ.filter fun x : Fin 12 ↦
          @decide (x ∈ {y : Fin 12 | g y ≠ f_star y}) (Classical.propDecidable _)) =
          Finset.univ.filter fun x : Fin 12 ↦ g x = true := by ext x; simp [f_star]
      rw [hfilt]
      have hle : ((Finset.univ.filter fun x : Fin 12 ↦ g x = true).card : ℝ) ≤ 10 := by
        exact_mod_cast hg
      linarith
    have hmem : (5 / 6 : ℝ) ∈ pacError P f_star '' consistentSubclass ℱ f_star S :=
      ⟨learnedFun f_hat f_star S, herm.learned_mem_consistentSubclass hf S, hpac⟩
    refine ⟨hpac, le_antisymm (csSup_le ⟨5 / 6, hmem⟩ ?_) (le_csSup ⟨5 / 6, ?_⟩ hmem)⟩
    · rintro _ ⟨g, hg, rfl⟩; exact hub g (mem_consistentSubclass_iff.mp hg).1
    · rintro _ ⟨g, hg, rfl⟩; exact hub g (mem_consistentSubclass_iff.mp hg).1
  have hneg : 2 * ((10 : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℕ) / (10 : ℕ)) +
      Real.logb 2 (2 / (1 / 2 : ℝ))) / (1 : ℕ) < 0 := by
    simpa using blumer_rhs_neg_at_ten_one_half
  refine ⟨P, hP, ℱ, f_star, f_hat, countable_boundedTrueClass 12 10,
    fun _ _ ↦ Measurable.of_discrete, hasVCDimFun_boundedTrueClass (by omega), hf, herm,
    herr_eq, ?_, measureReal_sSup_consistentSubclass_le_eq_zero P fun S ↦ by
      rw [(herr_eq S).2]; linarith⟩
  have hemp : {S : Fin 1 → Fin 12 | pacError P f_star (learnedFun f_hat f_star S) ≤
      2 * ((10 : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℕ) / (10 : ℕ)) +
        Real.logb 2 (2 / (1 / 2 : ℝ))) / (1 : ℕ)} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, (herr_eq S).1, Set.mem_empty_iff_false, iff_false, not_le]
    linarith
  rw [hemp, measureReal_empty]

/-- The untruncated Blumer uniform convergence inequality fails when the domain hypothesis
$d \le 2 n$ is omitted, even for finite measurable classes with $1 \le d$, $1 \le n$, and
$\delta \in (0, 1 / 2]$. -/
theorem not_uniform_convergence_blumer_without_vcDim_le_two_mul.{u} :
    ¬ (∀ (X : Type u) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
        (ℱ : Set (X → Bool)), ℱ.Countable → (∀ f ∈ ℱ, Measurable f) →
        ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → HasVCDimFun ℱ d →
        ∀ (f_star : X → Bool), f_star ∈ ℱ →
        ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
          1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
            sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
              2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) +
                Real.logb 2 (2 / δ)) / n}) := by
  intro hall
  obtain ⟨P₀, hP₀, ℱ₀, f_star₀, _, hcnt₀, hmeas₀, hvc₀, hf₀, _, herr₀, _, _⟩ :=
    exists_fin_counterexample_blumer_without_vcDim_le_two_mul
  let Y : Type u := ULift.{u} (Fin 12)
  let e : Y ≃ᵐ Fin 12 := MeasurableEquiv.ulift
  let P : Measure Y := P₀.map e.symm
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_map_symm e P₀
  let ℱ : Set (Y → Bool) := (fun f : Fin 12 → Bool ↦ f ∘ e) '' ℱ₀
  let f_star : Y → Bool := f_star₀ ∘ e
  have hmeas : ∀ g ∈ ℱ, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas₀ f hf).comp e.measurable
  have hge := @hall Y inferInstance P hP ℱ (hcnt₀.image _) hmeas 10 1 (by omega) (by omega)
    (hasVCDimFun_comp_measurableEquiv e hvc₀) f_star ⟨f_star₀, hf₀, rfl⟩
    (1 / 2) ⟨by norm_num, le_rfl⟩
  have hneg : 2 * (((10 : ℕ) : ℝ) * Real.logb 2 (2 * Real.exp 1 * (1 : ℕ) / (10 : ℕ)) +
      Real.logb 2 (2 / (1 / 2 : ℝ))) / (1 : ℕ) < 0 := by
    simpa using blumer_rhs_neg_at_ten_one_half
  rw [measureReal_sSup_consistentSubclass_le_eq_zero P fun S ↦ by
    rw [sSup_pacError_consistentSubclass_map_symm, (herr₀ (e ∘ S)).2]; linarith] at hge
  linarith

/-! ### 5. Counterexample to Uncountable Borel VC-$1$ Version-Space Suprema under CH -/

private lemma measurable_bool_of_measurableSet_false {α : Type*} [MeasurableSpace α]
    {g : α → Bool} (hfalse : MeasurableSet {x : α | g x = false}) : Measurable g := by
  intro s _
  have htrue : MeasurableSet {x : α | g x = true} := by
    rw [show {x : α | g x = true} = {x : α | g x = false}ᶜ by ext x; cases g x <;> simp]
    exact hfalse.compl
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · rw [show g ⁻¹' s = Set.univ by ext x; cases hgx : g x <;> simp [hgx, hf, ht]]
    exact MeasurableSet.univ
  · rw [show g ⁻¹' s = {x : α | g x = false} by ext x; cases hgx : g x <;> simp [hgx, hf, ht]]
    exact hfalse
  · rw [show g ⁻¹' s = {x : α | g x = true} by ext x; cases hgx : g x <;> simp [hgx, hf, ht]]
    exact htrue
  · rw [show g ⁻¹' s = ∅ by ext x; cases hgx : g x <;> simp [hgx, hf, ht]]
    exact MeasurableSet.empty

/-- Assuming `Cardinal.ContinuumHypothesis`, on the unit interval $[0, 1]$ equipped with Lebesgue
probability measure `MeasureTheory.volume`, there exists a Borel-measurable binary function class
$\mathcal{F} \subseteq ([0, 1] \to \mathrm{Bool})$ of exact VC dimension $1$ containing
$f^\star \equiv \mathrm{false}$ such that for every $n \in \mathbb{N}$ and every finite sample
$S : \mathrm{Fin}\,n \to [0, 1]$, the consistent version-space error supremum satisfies
$\sup_{f \in \mathcal{F}_S} \mathrm{err}_P(f) = 1$. -/
theorem exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (ℱ : Set (Set.Icc (0 : ℝ) 1 → Bool)) (f_star : Set.Icc (0 : ℝ) 1 → Bool),
      (∀ f ∈ ℱ, Measurable f) ∧
      HasVCDimFun ℱ 1 ∧ f_star ∈ ℱ ∧
      ∀ (n : ℕ) (S : Fin n → Set.Icc (0 : ℝ) 1),
        sSup (pacError (MeasureTheory.volume : Measure (Set.Icc (0 : ℝ) 1))
          f_star '' consistentSubclass ℱ f_star S) = 1 := by
  classical
  let I01 := Set.Icc (0 : ℝ) 1
  let P : Measure I01 := MeasureTheory.volume
  have hmk : Cardinal.mk I01 = Cardinal.aleph 1 :=
    (Cardinal.mk_Icc_real zero_lt_one).trans (Cardinal.continuumHypothesis_iff.mp hCH)
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq I01
  have hcnt_init : ∀ y : I01, {x : I01 | r x y}.Countable := fun y ↦ by
    have hlt : Cardinal.mk {x : I01 // r x y} < Cardinal.aleph 1 := by
      rw [← Ordinal.card_typein (r := r) y, ← hmk]; exact Cardinal.card_typein_lt y hord
    rw [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
    exact Cardinal.le_aleph0_iff_set_countable.mp hlt
  let tailFun : I01 → I01 → Bool := fun y x ↦ decide (r y x)
  let f_star : I01 → Bool := fun _ ↦ false
  let ℱ : Set (I01 → Bool) := insert f_star (Set.range tailFun)
  have hfalse_set : ∀ y : I01, {x : I01 | tailFun y x = false} = insert y {x : I01 | r x y} := by
    intro y; ext x
    simp only [tailFun, Set.mem_ofPred_eq, decide_eq_false_iff_not, Set.mem_insert_iff]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · rcases trichotomous_of r x y with hxy | rfl | hyx
      · exact Or.inr hxy
      · exact Or.inl rfl
      · exact absurd hyx hnot
    · rintro (rfl | hxy)
      · exact irrefl_of r x
      · exact asymm_of r hxy
  have hmeas : ∀ f ∈ ℱ, Measurable f := by
    rintro f (rfl | ⟨y, rfl⟩)
    · exact measurable_const
    · refine measurable_bool_of_measurableSet_false ?_
      rw [hfalse_set y]; exact ((hcnt_init y).insert y).measurableSet
  have hvc : HasVCDimFun ℱ 1 := by
    rw [hasVCDimFun_iff]
    constructor
    · let a : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      let b : I01 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Subtype.val h; norm_num [a, b] at this
      obtain ⟨y₀, x₀, hyx₀⟩ : ∃ y₀ x₀ : I01, r y₀ x₀ := by
        rcases trichotomous_of r a b with h1 | h2 | h3
        · exact ⟨a, b, h1⟩
        · exact absurd h2 hab
        · exact ⟨b, a, h3⟩
      refine ⟨{x₀}, Finset.card_singleton x₀, shattersFun_iff.mpr fun g ↦ ?_⟩
      cases hgx : g x₀
      · refine ⟨f_star, Set.mem_insert _ _, fun x hx ↦ ?_⟩
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        rw [hx, hgx]
      · refine ⟨tailFun y₀, Set.mem_insert_of_mem _ ⟨y₀, rfl⟩, fun x hx ↦ ?_⟩
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        rw [hx, hgx]; simp [tailFun, hyx₀]
    · rw [hasVCDimFunLe_iff]
      intro S hS hshat
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
      have hmono : ∀ f ∈ ℱ, ∀ x z : I01, r x z → f x = true → f z = true := by
        rintro f (rfl | ⟨y, rfl⟩) x z hxz hfx
        · simp [f_star] at hfx
        · simp only [tailFun, decide_eq_true_eq] at hfx ⊢; exact trans_of r hfx hxz
      rcases trichotomous_of r u v with hlt | heq | hgt
      · obtain ⟨f, hf, hfg⟩ := shattersFun_iff.mp hshat (fun x ↦ decide (x = u))
        have hfv : f v = false := by simpa [huv.symm] using hfg v (by simp)
        have hfv' : f v = true := hmono f hf u v hlt (by simpa using hfg u (by simp))
        rw [hfv] at hfv'; exact Bool.noConfusion hfv'
      · exact huv heq
      · obtain ⟨f, hf, hfg⟩ := shattersFun_iff.mp hshat (fun x ↦ decide (x = v))
        have hfu : f u = false := by simpa [huv] using hfg u (by simp)
        have hfu' : f u = true := hmono f hf v u hgt (by simpa using hfg v (by simp))
        rw [hfu] at hfu'; exact Bool.noConfusion hfu'
  refine ⟨ℱ, f_star, hmeas, hvc, Set.mem_insert _ _, fun n S ↦ ?_⟩
  let A : Set I01 := ⋃ i : Fin n, {z : I01 | r z (S i)}
  have hA_cnt : A.Countable := Set.countable_iUnion fun i ↦ hcnt_init (S i)
  obtain ⟨y, hy⟩ : Aᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro hA_univ
    have hcnt_univ : (Set.univ : Set I01).Countable := by rwa [← hA_univ]
    have hle : Cardinal.mk I01 ≤ Cardinal.aleph0 := by
      simpa using Cardinal.le_aleph0_iff_set_countable.mpr hcnt_univ
    rw [hmk] at hle
    exact not_lt_of_ge hle
      (by rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]; exact zero_lt_one)
  have hy_cons : tailFun y ∈ consistentSubclass ℱ f_star S :=
    mem_consistentSubclass_iff.mpr ⟨Set.mem_insert_of_mem _ ⟨y, rfl⟩, fun i ↦ by
      have hnot : ¬ r y (S i) := fun h ↦ hy (Set.mem_iUnion.mpr ⟨i, h⟩)
      simp [tailFun, f_star, hnot]⟩
  have hy_err : pacError P f_star (tailFun y) = 1 := by
    rw [pacError_def, show {x : I01 | tailFun y x ≠ f_star x} = (insert y {x : I01 | r x y})ᶜ by
      ext x; rw [← hfalse_set y]; simp [f_star]]
    rw [probReal_compl_eq_one_sub (((hcnt_init y).insert y).measurableSet)]
    simp [Measure.real, ((hcnt_init y).insert y).measure_zero P]
  have hbdd : BddAbove (pacError P f_star '' consistentSubclass ℱ f_star S) :=
    ⟨1, by rintro _ ⟨g, _, rfl⟩; exact pacError_le_one P f_star g⟩
  have hmem1 : (1 : ℝ) ∈ pacError P f_star '' consistentSubclass ℱ f_star S :=
    ⟨tailFun y, hy_cons, hy_err⟩
  exact le_antisymm
    (csSup_le ⟨1, hmem1⟩ (by rintro _ ⟨g, _, rfl⟩; exact pacError_le_one P f_star g))
    (le_csSup hbdd hmem1)

private lemma blumer_and_truncLog_rhs_lt_one_at_one_sixtyfour_half :
    2 * ((1 : ℝ) * Real.logb 2 (2 * Real.exp 1 * 64 / 1) +
        Real.logb 2 (2 / (1 / 2 : ℝ))) / 64 < 1 ∧
      4 * max ((1 : ℝ) * truncLog (2 * Real.exp 1 * 64 / 1) / 64)
        (truncLog (2 / (1 / 2 : ℝ)) / 64) < 1 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have harg_lt : 2 * Real.exp 1 * 64 / (1 : ℝ) < (2 : ℝ) ^ 9 := by
    have : (2 : ℝ) ^ 9 = 512 := by norm_num
    linarith
  have hlog_lt : Real.logb 2 (2 * Real.exp 1 * 64 / 1) < 9 := by
    calc Real.logb 2 (2 * Real.exp 1 * 64 / 1)
        < Real.logb 2 ((2 : ℝ) ^ 9) := Real.logb_lt_logb one_lt_two (by positivity) harg_lt
      _ = 9 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
  have htrunc_lt : truncLog (2 * Real.exp 1 * 64 / 1) < 9 := by
    rw [truncLog_def]; exact max_lt (by norm_num) hlog_lt
  have hlog_four : Real.logb 2 (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; ring
  have htrunc_four : truncLog (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 / (1 / 2 : ℝ)) = 4 by norm_num]; exact truncLog_four
  refine ⟨by linarith, ?_⟩
  rw [htrunc_four]
  have hmax : max ((1 : ℝ) * truncLog (2 * Real.exp 1 * 64 / 1) / 64) (2 / 64) < 9 / 64 :=
    max_lt (by linarith) (by norm_num)
  linarith

/-- Assuming `Cardinal.ContinuumHypothesis`, both the `Real.logb 2` and `truncLog` version-space
uniform convergence bounds fail in every universe $u$ when countability of $\mathcal{F}$ is
omitted, even when every hypothesis in $\mathcal{F}$ is Borel measurable, $1 \le d \le 2 n$,
$1 \le n$, and $\delta \in (0, 1 / 2]$. -/
theorem not_uniform_convergence_uncountable_of_continuumHypothesis.{u}
    (hCH : Cardinal.ContinuumHypothesis) :
    (¬ ∀ (X : Type u) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
        (ℱ : Set (X → Bool)), (∀ f ∈ ℱ, Measurable f) →
        ∀ (d n : ℕ), 1 ≤ d → d ≤ 2 * n → 1 ≤ n → HasVCDimFun ℱ d →
        ∀ (f_star : X → Bool), f_star ∈ ℱ →
        ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
          1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
            sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
              2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) +
                Real.logb 2 (2 / δ)) / n}) ∧
    (¬ ∀ (X : Type u) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
        (ℱ : Set (X → Bool)), (∀ f ∈ ℱ, Measurable f) →
        ∀ (d n : ℕ), 1 ≤ d → d ≤ 2 * n → 1 ≤ n → HasVCDimFun ℱ d →
        ∀ (f_star : X → Bool), f_star ∈ ℱ →
        ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
          1 - δ ≤ (iidSampleMeasure P n).real {S : Fin n → X |
            sSup (pacError P f_star '' consistentSubclass ℱ f_star S) ≤
              4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
                (truncLog (2 / δ) / n)}) := by
  obtain ⟨ℱ₀, f_star₀, hmeas₀, hvc₀, hf₀, hsSup₀⟩ :=
    exists_borel_vcOne_sSup_pacError_eq_one_of_continuumHypothesis hCH
  let I01 := Set.Icc (0 : ℝ) 1
  let P₀ : Measure I01 := MeasureTheory.volume
  let Y : Type u := ULift.{u} I01
  let e : Y ≃ᵐ I01 := MeasurableEquiv.ulift
  let P : Measure Y := P₀.map e.symm
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_map_symm e P₀
  let ℱ : Set (Y → Bool) := (fun f : I01 → Bool ↦ f ∘ e) '' ℱ₀
  let f_star : Y → Bool := f_star₀ ∘ e
  have hmeas : ∀ g ∈ ℱ, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas₀ f hf).comp e.measurable
  have hsSup_eq_one : ∀ S : Fin 64 → Y,
      sSup (pacError P f_star '' consistentSubclass ℱ f_star S) = 1 := fun S ↦
    (sSup_pacError_consistentSubclass_map_symm e P₀ ℱ₀ f_star₀ S).trans (hsSup₀ 64 (e ∘ S))
  obtain ⟨hlt_blumer, hlt_trunc⟩ := blumer_and_truncLog_rhs_lt_one_at_one_sixtyfour_half
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have hge := @hall Y inferInstance P hP ℱ hmeas 1 64 (by omega) (by omega) (by omega)
      (hasVCDimFun_comp_measurableEquiv e hvc₀) f_star ⟨f_star₀, hf₀, rfl⟩
      (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [measureReal_sSup_consistentSubclass_le_eq_zero P fun S ↦ by
      rw [hsSup_eq_one S]; simpa using hlt_blumer] at hge
    linarith
  · have hge := @hall Y inferInstance P hP ℱ hmeas 1 64 (by omega) (by omega) (by omega)
      (hasVCDimFun_comp_measurableEquiv e hvc₀) f_star ⟨f_star₀, hf₀, rfl⟩
      (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [measureReal_sSup_consistentSubclass_le_eq_zero P fun S ↦ by
      rw [hsSup_eq_one S]; simpa using hlt_trunc] at hge
    linarith

end Papers.arxiv_2403_08831
