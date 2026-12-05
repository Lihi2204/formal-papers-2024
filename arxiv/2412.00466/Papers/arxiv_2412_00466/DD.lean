module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameera Bharadwaja H., Chandra R. Murthy,
   "A Probably Approximately Correct Analysis of Group Testing Algorithms", arXiv:2412.00466
   (v1), https://arxiv.org/abs/2412.00466. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2412_00466.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# PAC Analysis of the Definite Defectives (DD) Group Testing Algorithm

Formalization of Section IV (`\label{sec:PAC Analysis for False Negatives}`), Section V proofs,
and Section IV-A1 order-wise analysis of `arXiv:2412.00466v1` under standard Lean axioms.

## Main declarations

* PAC error & `d_ε`: `pacError_bernoulliHomMeasure_of_subset_right`, `dEpsDD`,
  `pacError_le_iff_card_sdiff_le_dEpsDD`
* Multinomial bins & Lemma 4(a)–(b): `ddBin`, `ddBinProbs`, `ddBinCounts`,
  `hasLaw_ddBinCounts`, `negTestCount`, `hasLaw_negTestCount`, `prob_negTestCount_eq`, `gBar`,
  `hasLaw_hiddenNonDefectives_given_negTestCount`, `prob_hiddenNonDefectives_given_negTestCount`,
  `prob_hiddenNonDefectives_eq`, `integral_hiddenNonDefectives`
* Repaired Lemma 4(c): `unidentifiedSet`, `prob_unidentified_given_negTestCount_hidden`
* Counterexamples: `counterexample_dd_lemma4c`, `counterexample_dd_bound_gtilde_ceil`,
  `counterexample_dd_bound_gtilde_one`
* Repaired Theorem 3: `dd_pac_bound_exact`, `dd_pac_bound_worst_case`, `exists_valid_gtilde_dd`,
  `dd_pac_bound_of_valid_gtilde`
* Order-wise analysis: `dd_transcendental_implies_quadratic`, `dd_quadratic_ge_zero_iff`,
  `dd_quadratic_root_le`

## Source correspondence

* Section IV (`\label{sec:The DD Algorithm}`, `\eqref{eq:Prob_Error_FN_Relationship}`):
  `pacError_bernoulliHomMeasure_of_subset_right`, `dEpsDD`,
  `pacError_le_iff_card_sdiff_le_dEpsDD`.
* Lemma 4 (`\label{lem:DD_Interim_Results}`): `hasLaw_negTestCount`, `prob_negTestCount_eq`,
  `integral_hiddenNonDefectives`, `prob_unidentified_given_negTestCount_hidden`.
* Theorem 3 (`\label{thm:DD_Bound}`, `\eqref{eq:DD_Prob_G}`): `prob_hiddenNonDefectives_eq`,
  `dd_pac_bound_exact`, `dd_pac_bound_worst_case`, `exists_valid_gtilde_dd`,
  `dd_pac_bound_of_valid_gtilde`.
* Section IV-A1 (`\label{sec:DD_Order-wise_analysis}`, `\eqref{eq:DD_transcendental}`–
  `\eqref{eq:DD_quadratic_solution_sqrtApprox}`): `dd_transcendental_implies_quadratic`,
  `dd_quadratic_ge_zero_iff`, `dd_quadratic_root_le`.

## Formalization notes

* `lem:DD_Interim_Results` part (c) omits `B_-`: at `m = 1, n = 3, k = 1, d = 1, p = 1/2`,
  `{G = 0} ⊆ {B_- = 1}` gives conditional `1 ≠ 1/2` and unconditional `7/8 ≠ 51/64`
  (`counterexample_dd_lemma4c`). Repaired by conditioning on `(B_- = b, G = g)`.
* `thm:DD_Bound` drops the `g > gBar + gTilde` tail: `gTilde = ceil(gBar) - gBar` fails at
  `m = 1, n = 5, k = 1, p = 1/2, ε = 0, δ = 15/16` (`31/32 > 15/16`,
  `counterexample_dd_bound_gtilde_ceil`) and `gTilde = 1` fails at `m = 1, n = 10, k = 1`,
  `p = 1/2, ε = 0, δ = 511/512` (`1023/1024 > 511/512`, `counterexample_dd_bound_gtilde_one`).
* `\eqref{eq:DD_Prob_G}` omits `b = 0`, missing `(1 - (1 - p)^k)^m` when `g = n - k`
  (`prob_hiddenNonDefectives_eq` vs. `prob_hiddenNonDefectives_eq_Icc`).
-/

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2412_00466

/-! ### Private Measure Helpers on Bernoulli Rows and Matrices -/

private lemma measurableSet_fin {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := s.to_countable.measurableSet

private lemma measurable_of_testMatrix {m : ℕ} {V β : Type*} [Finite V] [MeasurableSpace β]
    (f : (Fin m → V → Bool) → β) : Measurable f := fun _ _ ↦ measurableSet_fin _

private lemma measureReal_cond_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

private lemma measureReal_inter_eq_mul_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (hs0 : P.real s ≠ 0) (t : Set Ω) :
    P.real (s ∩ t) = P.real s * (P[|s]).real t := by
  rw [measureReal_cond_apply P hs, mul_inv_cancel_left₀ hs0]

private lemma measurableSet_forall_false {V : Type*} (S : Finset V) :
    MeasurableSet {a : V → Bool | ∀ j ∈ S, a j = false} :=
  (show {a : V → Bool | ∀ j ∈ S, a j = false} = ⋂ j ∈ S, (· j) ⁻¹' {false} by ext; simp) ▸
    MeasurableSet.biInter S.countable_toSet fun j _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply j)

private lemma measurableSet_single_true_rest_false {V : Type*} (j₀ : V) (S : Finset V) :
    MeasurableSet {a : V → Bool | a j₀ = true ∧ ∀ j ∈ S, a j = false} :=
  (show {a : V → Bool | a j₀ = true ∧ ∀ j ∈ S, a j = false} =
      (· j₀) ⁻¹' {true} ∩ {a | ∀ j ∈ S, a j = false} by ext; simp) ▸
    ((measurableSet_singleton true).preimage (measurable_pi_apply j₀)).inter
      (measurableSet_forall_false S)

private lemma bernoulliHomMeasure_real_eqOn {V : Type*} (p : unitInterval)
    (S : Finset V) (f : V → Bool) :
    (bernoulliHomMeasure V p).real {a : V → Bool | ∀ j ∈ S, a j = f j} =
      ∏ j ∈ S, if f j then (p : ℝ) else 1 - (p : ℝ) := by
  rw [bernoulliHomMeasure_def]
  have hmeas : bernoulliProdMeasure (fun _ : V ↦ p) {a : V → Bool | ∀ j ∈ S, a j = f j} =
      ∏ j ∈ S, bernoulliProdMeasure (fun _ : V ↦ p) {a : V → Bool | a j = f j} :=
    (show {a : V → Bool | ∀ j ∈ S, a j = f j} =
        ⋂ j ∈ S, (fun a : V → Bool ↦ a j) ⁻¹' {f j} from by ext a; simp) ▸
      (iIndepFun_eval_bernoulliProdMeasure (fun _ : V ↦ p)).meas_biInter
        fun j _ ↦ ⟨{f j}, measurableSet_singleton (f j), rfl⟩
  rw [measureReal_def, hmeas, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by cases hfj : f j <;> simp

private lemma bernoulliHomMeasure_real_forall_false {V : Type*} (p : unitInterval)
    (S : Finset V) :
    (bernoulliHomMeasure V p).real {a : V → Bool | ∀ j ∈ S, a j = false} =
      (1 - (p : ℝ)) ^ S.card := by
  simpa using bernoulliHomMeasure_real_eqOn p S (fun _ ↦ false)

private lemma bernoulliHomMeasure_real_single_true_rest_false {V : Type*}
    (p : unitInterval) {j₀ : V} {S : Finset V} (hj₀ : j₀ ∉ S) :
    (bernoulliHomMeasure V p).real {a : V → Bool | a j₀ = true ∧ ∀ j ∈ S, a j = false} =
      (p : ℝ) * (1 - (p : ℝ)) ^ S.card := by
  classical
  have heq : {a : V → Bool | a j₀ = true ∧ ∀ j ∈ S, a j = false} =
      {a : V → Bool | ∀ j ∈ insert j₀ S, a j = decide (j = j₀)} := by
    ext a; simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, decide_true]
    exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hj₀]
  rw [heq, bernoulliHomMeasure_real_eqOn, Finset.prod_insert hj₀]
  simp only [decide_true, ↓reduceIte]
  rw [Finset.prod_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun hd ↦
    absurd (of_decide_eq_true hd) (ne_of_mem_of_not_mem hj hj₀), Finset.prod_const]

private lemma bernoulliTestMatrix_real_forall_rows {m : ℕ} {V : Type*}
    (p : unitInterval) (I : Finset (Fin m)) (Q : (V → Bool) → Prop)
    (hQ : MeasurableSet {a : V → Bool | Q a}) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool | ∀ i ∈ I, Q (A i)} =
      ((bernoulliHomMeasure V p).real {a : V → Bool | Q a}) ^ I.card := by
  rw [bernoulliTestMatrix_eq_pi]
  let μ : Fin m → Measure (V → Bool) := fun _ ↦ bernoulliHomMeasure V p
  rw [show {A : Fin m → V → Bool | ∀ i ∈ I, Q (A i)} =
      ⋂ i ∈ I, (fun A : Fin m → V → Bool ↦ id (A i)) ⁻¹' {a | Q a} from by ext; simp,
    measureReal_def, (iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id).meas_biInter
      fun _ _ ↦ ⟨{a | Q a}, hQ, rfl⟩, ENNReal.toReal_prod, Finset.prod_congr rfl fun i _ ↦ ?_,
    Finset.prod_const]
  change (Measure.pi μ ((fun A : Fin m → V → Bool ↦ A i) ⁻¹' {a : V → Bool | Q a})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) hQ, (measurePreserving_eval μ i).map_eq]; rfl

private lemma indepFun_domRestrict_testMatrix {m : ℕ} {V : Type*} [Finite V]
    (p : unitInterval) (S : Set (Fin m × V)) :
    IndepFun (fun A : Fin m → V → Bool ↦ S.domRestrict ((testMatrixCurryEquiv m V).symm A))
      (fun A : Fin m → V → Bool ↦ (Sᶜ : Set (Fin m × V)).domRestrict
        ((testMatrixCurryEquiv m V).symm A)) (bernoulliTestMatrix m V p) := by
  rw [bernoulliTestMatrix_def, indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have hm_eq := (testMatrixCurryEquiv m V).measurable
  have hpre (T : Set (Fin m × V)) (u : Set (T → Bool)) : (testMatrixCurryEquiv m V) ⁻¹'
      ((fun A ↦ T.domRestrict ((testMatrixCurryEquiv m V).symm A)) ⁻¹' u) =
      (fun ω ↦ T.domRestrict ω) ⁻¹' u := by
    ext ω; simp [(testMatrixCurryEquiv m V).symm_apply_apply ω]
  rw [Measure.map_apply hm_eq ((measurableSet_fin _).inter (measurableSet_fin _)),
    Measure.map_apply hm_eq (measurableSet_fin _), Measure.map_apply hm_eq (measurableSet_fin _),
    Set.preimage_inter, hpre S s, hpre Sᶜ t]
  exact (indepFun_domRestrict_bernoulliProdMeasure (ι := Fin m × V) (fun _ ↦ p)
    (S := S) (T := Sᶜ) disjoint_compl_right).measure_inter_preimage_eq_mul s t hs ht

private lemma measureReal_inter_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable α] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} {f : Ω → α} {g : Ω → β} (h : IndepFun f g P) (s : Set α) (t : Set β) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  rw [measureReal_def, h.measure_inter_preimage_eq_mul s t s.to_countable.measurableSet
    t.to_countable.measurableSet, ENNReal.toReal_mul]; rfl

private lemma measureReal_biUnion_fiber {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : Finset ι) (f : Ω → ι) (T : Set Ω) (hf : ∀ x ∈ T, f x ∈ S) :
    P.real T = ∑ i ∈ S, P.real ({x | f x = i} ∩ T) := by
  classical
  have hpart : T = ⋃ i ∈ S, {x | f x = i} ∩ T := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, rfl, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ι) (fun i ↦ {x | f x = i} ∩ T) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  conv_lhs => rw [hpart]
  exact measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.to_countable _).measurableSet)
    (fun _ _ ↦ measure_ne_top _ _)

/-! ### 1. DD PAC Error Formula (`eq:Prob_Error_FN_Relationship`) -/

section PacErrorDD

/-- **DD false-negative PAC error formula**: when `Khat ⊆ K` with `D = (K \ Khat).card`
unidentified defectives and `k = K.card`, the error probability under `bernoulliHomMeasure V p`
is `(1 - (1 - p)^D) * (1 - p)^(k - D)`. -/
theorem pacError_bernoulliHomMeasure_of_subset_right {V : Type*} [DecidableEq V]
    (p : unitInterval) {Khat K : Finset V} (hsub : Khat ⊆ K) :
    pacError (bernoulliHomMeasure V p) Khat K =
      (1 - (1 - (p : ℝ)) ^ (K \ Khat).card) * (1 - (p : ℝ)) ^ (K.card - (K \ Khat).card) := by
  rw [pacError_def]
  have hset : {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} =
      {a : V → Bool | ∀ j ∈ Khat, a j = false} \ {a : V → Bool | ∀ j ∈ K, a j = false} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, ← orIndicator_eq_false_iff]
    refine ⟨fun h ↦ ⟨Bool.eq_false_iff.mpr fun ht ↦
        h (ht.trans (orIndicator_mono hsub a ht).symm), fun hk ↦ h (hk ▸ Bool.eq_false_iff.mpr
        fun ht ↦ by have := orIndicator_mono hsub a ht; rw [hk] at this; cases this)⟩,
      fun ⟨h1, h2⟩ heq ↦ h2 (heq ▸ h1)⟩
  have hsub_set : {a : V → Bool | ∀ j ∈ K, a j = false} ⊆
      {a : V → Bool | ∀ j ∈ Khat, a j = false} := fun _ h j hj ↦ h j (hsub hj)
  have hcard : Khat.card + (K \ Khat).card = K.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hsub
  rw [hset, measureReal_sdiff hsub_set (measurableSet_forall_false K) (measure_ne_top _ _),
    bernoulliHomMeasure_real_forall_false, bernoulliHomMeasure_real_forall_false,
    ← hcard, pow_add, Nat.add_sub_cancel]; ring

/-- The maximum number of unidentified defectives `d_ε` tolerated by DD for PAC error `ε` under
`Bernoulli(p)` testing with `k` defectives (`\eqref{eq:Prob_Error_FN_Relationship}`). -/
noncomputable def dEpsDD (p : unitInterval) (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (Real.log (1 + ε / (1 - (p : ℝ)) ^ k) / Real.log (1 / (1 - (p : ℝ))))

theorem dEpsDD_def (p : unitInterval) (k : ℕ) (ε : ℝ) :
    dEpsDD p k ε =
      Nat.floor (Real.log (1 + ε / (1 - (p : ℝ)) ^ k) / Real.log (1 / (1 - (p : ℝ)))) := by rfl

@[simp]
theorem dEpsDD_zero (p : unitInterval) (k : ℕ) : dEpsDD p k 0 = 0 := by simp [dEpsDD_def]

/-- Exact equivalence between PAC error `≤ ε` and unidentified-defective count `≤ dEpsDD p k ε`
when `Khat ⊆ K` and `0 < p < 1`, `0 ≤ ε`. -/
theorem pacError_le_iff_card_sdiff_le_dEpsDD {V : Type*} [DecidableEq V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) {Khat K : Finset V} (hsub : Khat ⊆ K) :
    pacError (bernoulliHomMeasure V p) Khat K ≤ ε ↔ (K \ Khat).card ≤ dEpsDD p K.card ε := by
  rw [pacError_bernoulliHomMeasure_of_subset_right p hsub, dEpsDD_def]
  set q : ℝ := 1 - (p : ℝ); set D : ℕ := (K \ Khat).card; set k : ℕ := K.card
  have hq0 : 0 < q := sub_pos.mpr hp1; have hqk0 : 0 < q ^ k := pow_pos hq0 k
  have hpow_split : q ^ (k - D) * q ^ D = q ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_card Finset.sdiff_subset)]
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos (one_lt_one_div hq0 (sub_lt_self 1 hp0))
  have harg_ge : 1 ≤ 1 + ε / q ^ k := le_add_of_nonneg_right (div_nonneg hε hqk0.le)
  rw [show (1 - q ^ D) * q ^ (k - D) = q ^ (k - D) - q ^ k by linarith [hpow_split],
    sub_le_iff_le_add', ← div_le_div_iff_of_pos_right hqk0,
    show q ^ (k - D) / q ^ k = (1 / q) ^ D from by
      rw [← hpow_split, div_mul_eq_div_div, div_self (pow_pos hq0 (k - D)).ne', ← one_div_pow],
    show (q ^ k + ε) / q ^ k = 1 + ε / q ^ k from by rw [add_div, div_self hqk0.ne'],
    ← Real.log_le_log_iff (pow_pos (one_div_pos.mpr hq0) D) (lt_of_lt_of_le zero_lt_one harg_ge),
    Real.log_pow, ← le_div_iff₀ hlog_pos,
    Nat.le_floor_iff (div_nonneg (Real.log_nonneg harg_ge) hlog_pos.le)]

end PacErrorDD

/-! ### 2. Multinomial Bin Model and Lemma 4 (`lem:DD_Interim_Results`) -/

section Lemma4

/-- Number of negative test outcomes `B_-` for defective set `K` and test matrix `A`. -/
def negTestCount {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ orIndicator K (A i) = false).card

theorem negTestCount_def {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool) :
    negTestCount K A = (Finset.univ.filter fun i : Fin m ↦ orIndicator K (A i) = false).card := by
  rfl

theorem negTestCount_le {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool) :
    negTestCount K A ≤ m := by
  rw [negTestCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- Negative test probability `q_- = (1 - p)^k` in `unitInterval`. -/
def negTestProb (p : unitInterval) (k : ℕ) : unitInterval :=
  ⟨(1 - (p : ℝ)) ^ k, pow_nonneg (sub_nonneg.mpr p.2.2) k,
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)⟩

@[simp]
theorem coe_negTestProb (p : unitInterval) (k : ℕ) :
    (negTestProb p k : ℝ) = (1 - (p : ℝ)) ^ k := by rfl

private def soleDef {V : Type*} (K : Finset V) (r : Fin K.card) (a : V → Bool) : Prop :=
  a (K.equivFin.symm r).1 = true ∧ ∀ r' : Fin K.card, a (K.equivFin.symm r').1 = true → r' = r

/-- Bin assignment of a single test row `a` into `Fin (K.card + 2)`:
`0` if no defective participates (`B_-`), `1` if two or more defectives participate (`B_+`),
and `⟨r.1 + 2, _⟩` if only the `r`-th defective in `K` participates (`B_1, ..., B_k`). -/
noncomputable def ddBin {V : Type*} (K : Finset V) (a : V → Bool) : Fin (K.card + 2) := by
  classical
  exact if h : ∃ r : Fin K.card, soleDef K r a then ⟨h.choose.1 + 2, by omega⟩
    else if orIndicator K a = false then 0 else 1

private lemma ddBin_eq_zero_iff {V : Type*} (K : Finset V) (a : V → Bool) :
    ddBin K a = 0 ↔ orIndicator K a = false := by
  classical
  rw [ddBin]; split_ifs with h hor
  · refine ⟨fun hc ↦ by simp [Fin.ext_iff] at hc, fun hf ↦ ?_⟩
    rcases h with ⟨r, hr, _⟩
    have hfl := (orIndicator_eq_false_iff K a).mp hf _ (K.equivFin.symm r).2; rw [hr] at hfl
    cases hfl
  · simp [hor]
  · exact ⟨fun hc ↦ absurd (congrArg Fin.val hc) (by simp), fun hf ↦ absurd hf hor⟩

private lemma ddBin_eq_succ_succ_iff {V : Type*} (K : Finset V) (a : V → Bool) (r : Fin K.card) :
    ddBin K a = ⟨r.1 + 2, by omega⟩ ↔ soleDef K r a := by
  classical
  rw [ddBin]; split_ifs with h hor
  · refine ⟨fun heq ↦ ?_, fun hr ↦ by congr 1; simp [h.choose_spec.2 r hr.1]⟩
    have hr : h.choose = r := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
    simpa [hr] using h.choose_spec
  · exact ⟨fun hc ↦ absurd (congrArg Fin.val hc) (by simp), fun hr ↦ absurd ⟨r, hr⟩ h⟩
  · exact ⟨fun hc ↦ absurd (congrArg Fin.val hc) (by simp), fun hr ↦ absurd ⟨r, hr⟩ h⟩

private lemma ddBin_eq_one_iff {V : Type*} (K : Finset V) (a : V → Bool) :
    ddBin K a = 1 ↔ orIndicator K a ≠ false ∧ ¬ ∃ r : Fin K.card, soleDef K r a := by
  classical
  have h1v : (1 : Fin (K.card + 2)).val = 1 := Nat.mod_eq_of_lt (Nat.one_lt_succ_succ _)
  rw [ddBin]; split_ifs with h hor
  · exact ⟨fun hc ↦ absurd ((congrArg Fin.val hc).trans h1v) (by simp), (absurd h ·.2)⟩
  · exact ⟨fun hc ↦ absurd ((congrArg Fin.val hc).trans h1v) (by simp), (absurd hor ·.1)⟩
  · exact ⟨fun _ ↦ ⟨hor, h⟩, fun _ ↦ rfl⟩

private lemma measurableSet_soleDef {V : Type*} (K : Finset V) (r : Fin K.card) :
    MeasurableSet {a : V → Bool | soleDef K r a} := by
  have heq : {a : V → Bool | soleDef K r a} =
      ((fun a : V → Bool ↦ a (K.equivFin.symm r).1) ⁻¹' {true}) ∩ ⋂ r' ∈ Finset.univ.erase r,
        (fun a : V → Bool ↦ a (K.equivFin.symm r').1) ⁻¹' {false} := by
    ext a; simp only [Set.mem_ofPred_eq, soleDef, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    exact and_congr_right fun _ ↦ ⟨fun h r' hr' ↦ by_contra fun hf ↦
      hr' (h r' (Bool.eq_true_of_not_eq_false hf)), fun h r' hne ↦ by_contra fun hne' ↦
      by have := h r' hne'; rw [hne] at this; cases this⟩
  exact heq ▸ ((measurableSet_singleton true).preimage (measurable_pi_apply _)).inter
    (MeasurableSet.biInter (Finset.univ.erase r).countable_toSet fun _ _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply _))

private lemma measurable_ddBin {V : Type*} (K : Finset V) : Measurable (ddBin K) := by
  refine measurable_to_countable' fun ⟨n, hn⟩ ↦ ?_
  by_cases h0 : n = 0
  · subst h0; rw [show (⟨0, hn⟩ : Fin (K.card + 2)) = 0 from rfl, show ddBin K ⁻¹' {0} =
        {a | ∀ j ∈ K, a j = false} from
      by ext a; simp [ddBin_eq_zero_iff, orIndicator_eq_false_iff]]
    exact measurableSet_forall_false K
  · by_cases h1 : n = 1
    · subst h1; rw [show (⟨1, hn⟩ : Fin (K.card + 2)) = 1 from rfl, show ddBin K ⁻¹' {1} =
          {a | ∀ j ∈ K, a j = false}ᶜ ∩ (⋃ r : Fin K.card, {a | soleDef K r a})ᶜ from
        by ext a; simp [ddBin_eq_one_iff, orIndicator_eq_false_iff]]
      exact (measurableSet_forall_false K).compl.inter
        (MeasurableSet.iUnion (measurableSet_soleDef K)).compl
    · let r : Fin K.card := ⟨n - 2, by omega⟩
      rw [show (⟨n, hn⟩ : Fin (K.card + 2)) = ⟨r.1 + 2, by omega⟩ from by ext; dsimp [r]; omega,
        show ddBin K ⁻¹' {⟨r.1 + 2, by omega⟩} = {a | soleDef K r a} from
          by ext a; simp [ddBin_eq_succ_succ_iff]]
      exact measurableSet_soleDef K r

private lemma singleton_plus_neg_le_one (p : unitInterval) (k : ℕ) :
    (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (k - 1) + (1 - (p : ℝ)) ^ k ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have h01 : ∑ i ∈ Finset.range 2,
        (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left 2 k))
        fun _ _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg p.2.1 _)
          (pow_nonneg (sub_nonneg.mpr p.2.2) _)) (Nat.cast_nonneg _)).trans_eq
        (by rw [← add_pow]; simp)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h01
    simpa [Nat.choose_one_right, mul_comm, mul_left_comm, mul_assoc, add_comm] using h01

/-- Probability vector `q = (q_-, q_+, q_1, ..., q_1)` for the `(k + 2)`-bin DD ball-and-bin
model as an element of `StdSimplex NNReal (Fin (K.card + 2))`. -/
noncomputable def ddBinProbs {V : Type*} (K : Finset V) (p : unitInterval) :
    StdSimplex NNReal (Fin (K.card + 2)) where
  weights := Finsupp.equivFunOnFinite.symm fun b : Fin (K.card + 2) ↦
    if b = 0 then Real.toNNReal ((1 - (p : ℝ)) ^ K.card)
    else if b = 1 then Real.toNNReal
      (1 - (K.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1) - (1 - (p : ℝ)) ^ K.card)
    else Real.toNNReal ((p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; apply NNReal.coe_injective
    simp only [Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_sum, NNReal.coe_add,
      NNReal.coe_one, Fin.sum_univ_succ, ↓reduceIte, show (Fin.succ 0 : Fin (K.card + 2)) = 1
      from rfl, Fin.succ_ne_zero,
      show ∀ r : Fin K.card, Fin.succ (Fin.succ r) ≠ 1 by simp [Fin.ext_iff]]
    rw [Real.coe_toNNReal _ (pow_nonneg (sub_nonneg.mpr p.2.2) _),
      Real.coe_toNNReal _ (sub_nonneg.mpr (by linarith [singleton_plus_neg_le_one p K.card])),
      Finset.sum_congr rfl fun r _ ↦ Real.coe_toNNReal _
        (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) _))]
    simp [mul_assoc]; ring

/-- The `(k + 2)`-bin count vector `(B_-, B_+, B_1, ..., B_k)` of a test matrix `A`. -/
noncomputable def ddBinCounts {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool)
    (b : Fin (K.card + 2)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ ddBin K (A i) = b).card

theorem ddBinCounts_def {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool)
    (b : Fin (K.card + 2)) :
    ddBinCounts K A b = (Finset.univ.filter fun i : Fin m ↦ ddBin K (A i) = b).card := by rfl

@[simp]
theorem ddBinCounts_zero {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool) :
    ddBinCounts K A 0 = negTestCount K A := by
  simp only [ddBinCounts_def, negTestCount_def, ddBin_eq_zero_iff]

private lemma ddBinProbs_weights_zero {V : Type*} (K : Finset V) (p : unitInterval) :
    ((ddBinProbs K p).weights 0 : ℝ) = (1 - (p : ℝ)) ^ K.card := by
  dsimp [ddBinProbs]; exact Real.coe_toNNReal _ (pow_nonneg (sub_nonneg.mpr p.2.2) _)

private lemma ddBinProbs_weights_succ_succ {V : Type*} (K : Finset V) (p : unitInterval)
    (r : Fin K.card) :
    ((ddBinProbs K p).weights ⟨r.1 + 2, by omega⟩ : ℝ) =
      (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1) := by
  have hne0 : (⟨r.1 + 2, by omega⟩ : Fin (K.card + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have hne1 : (⟨r.1 + 2, by omega⟩ : Fin (K.card + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h
    rw [show (1 : Fin (K.card + 2)).val = 1 from Nat.mod_eq_of_lt (Nat.one_lt_succ_succ _)]
      at this; simp at this
  have hwf : (ddBinProbs K p).weights ⟨r.1 + 2, by omega⟩ =
      Real.toNNReal ((p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1)) := by
    change (if (⟨r.1 + 2, by omega⟩ : Fin (K.card + 2)) = 0 then
        Real.toNNReal ((1 - (p : ℝ)) ^ K.card)
      else if (⟨r.1 + 2, by omega⟩ : Fin (K.card + 2)) = 1 then
        Real.toNNReal (1 - (K.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1) -
          (1 - (p : ℝ)) ^ K.card)
      else Real.toNNReal ((p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1))) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
  rw [hwf, Real.coe_toNNReal _ (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) _))]

private lemma map_ddBin_bernoulliHomMeasure {V : Type*} (K : Finset V) (p : unitInterval) :
    (bernoulliHomMeasure V p).map (ddBin K) = categoricalMeasure (ddBinProbs K p) := by
  classical
  have hm := measurable_ddBin K
  have hsucc (r : Fin K.card) :
      (bernoulliHomMeasure V p).real {a | ddBin K a = ⟨r.1 + 2, by omega⟩} =
        ((ddBinProbs K p).weights ⟨r.1 + 2, by omega⟩ : ℝ) := by
    let j₀ : V := (K.equivFin.symm r).1
    have heq : {a : V → Bool | ddBin K a = ⟨r.1 + 2, by omega⟩} =
        {a : V → Bool | a j₀ = true ∧ ∀ j ∈ K.erase j₀, a j = false} := by
      ext a; simp only [Set.mem_ofPred_eq, ddBin_eq_succ_succ_iff, soleDef, Finset.mem_erase]
      refine and_congr_right fun _ ↦ ⟨fun hu j ⟨hne, hjK⟩ ↦ by_contra fun hf ↦ hne ?_,
        fun he r' hr' ↦ by_contra fun hrne ↦ ?_⟩
      · simpa using congrArg (fun x ↦ (K.equivFin.symm x).1)
          (hu (K.equivFin ⟨j, hjK⟩) (by simpa using Bool.eq_true_of_not_eq_false hf))
      · have hf := he _ ⟨fun heq ↦ hrne (K.equivFin.symm.injective (Subtype.ext heq)),
          (K.equivFin.symm r').2⟩; rw [hr'] at hf; cases hf
    rw [heq, bernoulliHomMeasure_real_single_true_rest_false p (Finset.notMem_erase j₀ K),
      Finset.card_erase_of_mem (K.equivFin.symm r).2, ddBinProbs_weights_succ_succ]
  have hzero : (bernoulliHomMeasure V p).real {a | ddBin K a = 0} =
      ((ddBinProbs K p).weights 0 : ℝ) := by
    rw [show {a : V → Bool | ddBin K a = 0} = {a | ∀ j ∈ K, a j = false} from
        by ext a; simp [ddBin_eq_zero_iff, orIndicator_eq_false_iff],
      bernoulliHomMeasure_real_forall_false, ddBinProbs_weights_zero]
  have huniv : ∀ b : Fin (K.card + 2), (bernoulliHomMeasure V p).real {a | ddBin K a = b} =
      ((ddBinProbs K p).weights b : ℝ) := fun ⟨n, hn⟩ ↦ by
    by_cases hn0 : n = 0
    · subst hn0; rw [show (⟨0, hn⟩ : Fin (K.card + 2)) = 0 from rfl, hzero]
    by_cases hn1 : n = 1
    · subst hn1
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (K.card + 2))))
          (fun x ↦ {a : V → Bool | ddBin K a = x}) :=
        fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.symm.trans hy)
      have hsum_p : ∑ x : Fin (K.card + 2),
          (bernoulliHomMeasure V p).real {a : V → Bool | ddBin K a = x} = 1 := by
        rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ hm (measurableSet_singleton x))
            (fun _ _ ↦ measure_ne_top _ _),
          show (⋃ x ∈ Finset.univ, {a : V → Bool | ddBin K a = x}) = Set.univ from by ext; simp,
          probReal_univ]
      have hsum_w : ∑ x : Fin (K.card + 2), ((ddBinProbs K p).weights x : ℝ) = 1 := by
        exact_mod_cast (ddBinProbs K p).total_of_fintype
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum_p hsum_w
      have hrest : ∑ r : Fin K.card,
          (bernoulliHomMeasure V p).real {a | ddBin K a = Fin.succ (Fin.succ r)} =
            ∑ r : Fin K.card, ((ddBinProbs K p).weights (Fin.succ (Fin.succ r)) : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ by
          simpa [show Fin.succ (Fin.succ r) = ⟨r.1 + 2, by omega⟩ from by ext; simp] using hsucc r
      rw [show (⟨1, hn⟩ : Fin (K.card + 2)) = 1 from rfl]
      rw [show (Fin.succ 0 : Fin (K.card + 2)) = 1 from rfl, hzero] at hsum_p
      rw [show (Fin.succ 0 : Fin (K.card + 2)) = 1 from rfl] at hsum_w; linarith
    · exact (show (⟨n, hn⟩ : Fin (K.card + 2)) = ⟨(⟨n - 2, by omega⟩ : Fin K.card).1 + 2,
        by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hsucc ⟨n - 2, by omega⟩
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton b), categoricalMeasure_singleton,
    show ddBin K ⁻¹' {b} = {a : V → Bool | ddBin K a = b} from rfl,
    ← ofReal_measureReal (measure_ne_top _ _), huniv b, ENNReal.ofReal_coe_nnreal]

/-- **Multinomial law of DD bin counts**: under `bernoulliTestMatrix m V p`, the bin count
vector `(B_-, B_+, B_1, ..., B_k)` follows `multinomialMeasure m (ddBinProbs K p)`. -/
theorem hasLaw_ddBinCounts {m : ℕ} {V : Type*} (K : Finset V) (p : unitInterval) :
    HasLaw (ddBinCounts K) (multinomialMeasure m (ddBinProbs K p))
      (bernoulliTestMatrix m V p) := by
  rw [bernoulliTestMatrix_eq_pi]; have hm := measurable_ddBin K
  have hind := iIndepFun_pi (μ := fun _ : Fin m ↦ bernoulliHomMeasure V p) fun _ ↦ hm.aemeasurable
  have hlaw : ∀ i : Fin m, HasLaw (fun A : Fin m → V → Bool ↦ ddBin K (A i))
      (categoricalMeasure (ddBinProbs K p)) (Measure.pi fun _ ↦ bernoulliHomMeasure V p) :=
    fun i ↦ ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, by
      change (Measure.pi fun _ ↦ bernoulliHomMeasure V p).map (ddBin K ∘ fun A ↦ A i) = _
      rw [← Measure.map_map hm (measurable_pi_apply i),
        (measurePreserving_eval (fun _ ↦ bernoulliHomMeasure V p) i).map_eq,
        map_ddBin_bernoulliHomMeasure]⟩
  have hcard := hind.hasLaw_card_filter_multinomialMeasure hlaw Finset.univ
  have hfn : (fun A : Fin m → V → Bool ↦ fun b : Fin (K.card + 2) ↦
      (Finset.univ.filter fun i : Fin m ↦ ddBin K (A i) = b).card) = ddBinCounts K := rfl
  rw [hfn, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard

/-- **Lemma 4(a)** (`\label{lem:DD_Interim_Results_a}`): the negative test count `B_-` follows
`Bin(m, (1 - p)^k)`. -/
theorem hasLaw_negTestCount {m : ℕ} {V : Type*} (K : Finset V) (p : unitInterval) :
    HasLaw (negTestCount K) Bin(m, negTestProb p K.card) (bernoulliTestMatrix m V p) := by
  have heval : HasLaw (fun v : (Fin (K.card + 2) → ℕ) ↦ v 0)
      Bin(m, (ddBinProbs K p).multinomialCellProbability 0)
      (multinomialMeasure m (ddBinProbs K p)) :=
    ⟨(measurable_pi_apply 0).aemeasurable, map_eval_multinomialMeasure m (ddBinProbs K p) 0⟩
  rw [show (ddBinProbs K p).multinomialCellProbability 0 = negTestProb p K.card from Subtype.ext
    (by rw [StdSimplex.coe_multinomialCellProbability, ddBinProbs_weights_zero, coe_negTestProb])]
    at heval
  simpa only [Function.comp_def, ddBinCounts_zero] using
    heval.comp (hasLaw_ddBinCounts (m := m) K p)

/-- **Lemma 4(a)** (singleton probability formula):
`P(B_- = r) = C(m, r) * (1 - p)^(k * r) * (1 - (1 - p)^k)^(m - r)`. -/
theorem prob_negTestCount_eq {m : ℕ} {V : Type*} (K : Finset V) (p : unitInterval) (r : ℕ) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool | negTestCount K A = r} =
      (m.choose r : ℝ) * (1 - (p : ℝ)) ^ (K.card * r) *
        (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - r) := by
  rw [(hasLaw_negTestCount K p).measureReal_eq (measurableSet_singleton r),
    Set.ofPred_eq_eq_singleton, binomial_real_singleton, coe_negTestProb, ← pow_mul]

/-- Expected number of hidden non-defectives `gBar = (n - k) * (1 - p * (1 - p)^k)^m`
in Lemma 4(b). -/
noncomputable def gBar (n k m : ℕ) (p : unitInterval) : ℝ :=
  ((n - k : ℕ) : ℝ) * (1 - (p : ℝ) * (1 - (p : ℝ)) ^ k) ^ m

theorem gBar_def (n k m : ℕ) (p : unitInterval) :
    gBar n k m p = ((n - k : ℕ) : ℝ) * (1 - (p : ℝ) * (1 - (p : ℝ)) ^ k) ^ m := by rfl

/-- Conditional probability `(1 - p)^b` of a non-defective item surviving `b` negative tests. -/
def condNegProb (p : unitInterval) (b : ℕ) : unitInterval :=
  ⟨(1 - (p : ℝ)) ^ b, pow_nonneg (sub_nonneg.mpr p.2.2) b,
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)⟩

@[simp]
theorem coe_condNegProb (p : unitInterval) (b : ℕ) :
    (condNegProb p b : ℝ) = (1 - (p : ℝ)) ^ b := by rfl

private def negIndices {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool) :
    Finset (Fin m) := Finset.univ.filter fun i ↦ orIndicator K (A i) = false

private lemma negIndices_eq_iff {m : ℕ} {V : Type*} (K : Finset V) (A : Fin m → V → Bool)
    (I : Finset (Fin m)) :
    negIndices K A = I ↔
      (∀ i ∈ I, orIndicator K (A i) = false) ∧ (∀ i ∉ I, orIndicator K (A i) = true) := by
  simp only [negIndices, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦
    Bool.eq_true_of_not_eq_false fun hf ↦ hi ((h i).mp hf)⟩, fun ⟨h1, h2⟩ i ↦ ⟨fun hf ↦ ?_, h1 i⟩⟩
  by_contra hi; have := h2 i hi; rw [hf] at this; cases this

private lemma comaEstimate_sdiff_eq_of_negIndices {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : Finset V} {A : Fin m → V → Bool} {I : Finset (Fin m)} (hneg : negIndices K A = I) :
    comaEstimate A (testOutcomes m K A) \ K =
      (Finset.univ \ K).filter fun j ↦ ∀ i ∈ I, A i j = false := by
  ext j; rw [mem_comaEstimate_sdiff_iff, Finset.mem_filter, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rcases h i with ⟨u, huK, hau⟩ | hA
    · have hf := (orIndicator_eq_false_iff K (A i)).mp
        (((negIndices_eq_iff K A I).mp hneg).1 i hi) u huK
      rw [hau] at hf; cases hf
    · exact hA
  · exact if hi : i ∈ I then Or.inr (h i hi) else Or.inl
      ((orIndicator_eq_true_iff K (A i)).mp (((negIndices_eq_iff K A I).mp hneg).2 i hi))

private lemma map_transposeCols_bernoulliTestMatrix {m : ℕ} {V : Type*} [Fintype V]
    (p : unitInterval) :
    (bernoulliTestMatrix m V p).map (fun A j i ↦ A i j) =
      Measure.pi (fun _ : V ↦ bernoulliHomMeasure (Fin m) p) := by
  rw [bernoulliTestMatrix_def]
  have hm_tr : Measurable (fun A : Fin m → V → Bool ↦ fun j i ↦ A i j) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : Fin m × V ↦ Bool) (Equiv.prodComm V (Fin m))
  have hpi : (bernoulliHomMeasure (V × Fin m) p).map eqv = bernoulliHomMeasure (Fin m × V) p := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) (Equiv.prodComm V (Fin m))
  rw [Measure.map_map hm_tr (testMatrixCurryEquiv m V).measurable, ← hpi,
    Measure.map_map (hm_tr.comp (testMatrixCurryEquiv m V).measurable) eqv.measurable,
    show ((fun A : Fin m → V → Bool ↦ fun j i ↦ A i j) ∘ ⇑(testMatrixCurryEquiv m V)) ∘ ⇑eqv =
      ⇑(MeasurableEquiv.curry V (Fin m) Bool) from by
      ext ω j i; change ((testMatrixCurryEquiv m V) (eqv ω)) i j = ω (j, i)
      rw [testMatrixCurryEquiv_apply, MeasurableEquiv.coe_piCongrLeft]
      exact Equiv.piCongrLeft_apply_apply (P := fun _ ↦ Bool) _ ω (j, i),
    bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  change (Measure.infinitePi fun (_ : V × Fin m) ↦ bernoulliMeasure true false p).map
      (MeasurableEquiv.curry V (Fin m) Bool) =
    Measure.pi fun _ : V ↦ bernoulliProdMeasure (fun _ : Fin m ↦ p)
  rw [Measure.infinitePi_map_curry (μ := fun (_ : V) (_ : Fin m) ↦ bernoulliMeasure true false p),
    Measure.infinitePi_eq_pi]; rfl

private lemma hasLaw_hiddenNonDefectives_of_fixed_negIndices {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (K : Finset V) (p : unitInterval) (I : Finset (Fin m)) :
    HasLaw
      (fun A : Fin m → V → Bool ↦
        (Finset.univ.filter fun j : {j : V // j ∉ K} ↦ ∀ i ∈ I, A i j.1 = false).card)
      Bin(Fintype.card V - K.card, condNegProb p I.card) (bernoulliTestMatrix m V p) := by
  let μV : V → Measure (Fin m → Bool) := fun _ ↦ bernoulliHomMeasure (Fin m) p
  have htr := map_transposeCols_bernoulliTestMatrix (m := m) (V := V) p
  let hm_tr : Measurable (fun A : Fin m → V → Bool ↦ fun j i ↦ A i j) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  let colEvent : Set (Fin m → Bool) := {c | ∀ i ∈ I, c i = false}
  let g : {j : V // j ∉ K} → (Fin m → Bool) → ℕ :=
    fun _ c ↦ colEvent.indicator (fun _ ↦ (1 : ℕ)) c
  have hindV : iIndepFun (fun j : V ↦ fun A : Fin m → V → Bool ↦ fun i ↦ A i j)
      (bernoulliTestMatrix m V p) := by
    have hcomp := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (htr ▸ iIndepFun_pi (μ := μV) fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun A : Fin m → V → Bool ↦ fun r ↦ A r i) ⁻¹' sets i) =
        (fun A j i ↦ A i j) ⁻¹'
          (⋂ i ∈ S, (fun B : V → Fin m → Bool ↦ id (B i)) ⁻¹' sets i) := by ext; simp
    have hms (i : V) (hi : i ∈ S) :
        MeasurableSet ((fun B : V → Fin m → Bool ↦ id (B i)) ⁻¹' sets i) :=
      (hsets i hi).preimage (measurable_pi_apply i)
    rw [show (bernoulliTestMatrix m V p)
        (⋂ i ∈ S, (fun A : Fin m → V → Bool ↦ fun r ↦ A r i) ⁻¹' sets i) =
        ((bernoulliTestMatrix m V p).map fun A j i ↦ A i j)
          (⋂ i ∈ S, (fun B : V → Fin m → Bool ↦ id (B i)) ⁻¹' sets i) from
        hpre ▸ (Measure.map_apply hm_tr (MeasurableSet.biInter S.countable_toSet hms)).symm,
      hcomp S hsets]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Measure.map_apply hm_tr (hms i hi)]; rfl
  have hindSub := (hindV.precomp Subtype.val_injective).comp g fun _ ↦ measurable_of_countable _
  have hYlaw : ∀ j : {j : V // j ∉ K}, HasLaw (fun A ↦ g j (fun i ↦ A i j.1))
      Ber((1 : ℕ), 0, condNegProb p I.card) (bernoulliTestMatrix m V p) := fun j ↦ by
    have hcol : (bernoulliTestMatrix m V p).map (fun A i ↦ A i j.1) =
        bernoulliHomMeasure (Fin m) p := by
      change (bernoulliTestMatrix m V p).map
          ((fun B : V → Fin m → Bool ↦ B j.1) ∘ fun A j i ↦ A i j) = _
      rw [← Measure.map_map (measurable_pi_apply j.1) hm_tr, htr,
        (measurePreserving_eval μV j.1).map_eq]
    have hber := hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (P := bernoulliHomMeasure (Fin m) p) (s := colEvent)
      (Set.to_countable colEvent).measurableSet.nullMeasurableSet
    rw [show (⟨(bernoulliHomMeasure (Fin m) p).real colEvent, by simp⟩ : unitInterval) =
        condNegProb p I.card from Subtype.ext (by
      simpa [colEvent] using bernoulliHomMeasure_real_forall_false p I)] at hber
    exact hber.comp ⟨(measurable_of_testMatrix _).aemeasurable, hcol⟩
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindSub hYlaw
  rw [Fintype.card_subtype_compl (fun j : V ↦ j ∈ K), Fintype.card_coe] at hsum
  have hfn : (fun ω : Fin m → V → Bool ↦ ∑ i : {j : V // j ∉ K}, (g i ∘ fun A r ↦ A r i.1) ω) =
      fun A ↦ (Finset.univ.filter fun j : {j : V // j ∉ K} ↦ ∀ i ∈ I, A i j.1 = false).card := by
    ext A; rw [Finset.card_filter]; simp [g, Set.indicator, colEvent]
  rwa [hfn] at hsum

/-- **Lemma 4(b)** (conditional law): given `B_- = b` (with nonzero probability), the hidden
non-defective count `G` follows `Bin(n - k, (1 - p)^b)`. -/
theorem hasLaw_hiddenNonDefectives_given_negTestCount {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (K : Finset V) (p : unitInterval) (b : ℕ)
    (hc : bernoulliTestMatrix m V p {A | negTestCount K A = b} ≠ 0) :
    HasLaw (hiddenNonDefectives K) Bin(Fintype.card V - K.card, condNegProb p b)
      ((bernoulliTestMatrix m V p)[| negTestCount K ← b]) := by
  let P := bernoulliTestMatrix m V p
  have hcReal := (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hc
  refine ⟨(measurable_of_testMatrix _).aemeasurable, Measure.ext_of_singleton fun g ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_testMatrix _) (measurableSet_singleton g),
    ← ofReal_measureReal (measure_ne_top _ _),
    show (P[| negTestCount K ← b]).real (hiddenNonDefectives K ⁻¹' {g}) =
      (P.real {A | negTestCount K A = b})⁻¹ *
        P.real ({A | negTestCount K A = b} ∩ {A | hiddenNonDefectives K A = g}) from
      measureReal_cond_apply P (measurableSet_fin _) _]
  let negCols : Set (Fin m × V) := {q | q.2 ∈ (K : Set V)}
  have hind := indepFun_domRestrict_testMatrix (m := m) p negCols
  let setsI := (Finset.univ : Finset (Fin m)).powersetCard b
  have hmemI : ∀ A ∈ {A : Fin m → V → Bool | negTestCount K A = b}, negIndices K A ∈ setsI :=
    fun _ hb ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩
  have hterm : ∀ I ∈ setsI,
      P.real ({A | negIndices K A = I} ∩
          ({A | negTestCount K A = b} ∩ {A | hiddenNonDefectives K A = g})) =
        P.real ({A | negIndices K A = I} ∩ {A | negTestCount K A = b}) *
          (Bin(Fintype.card V - K.card, condNegProb p b)).real {g} := fun I hI ↦ by
    have hIb := (Finset.mem_powersetCard.mp hI).2
    have hI_sub : {A | negIndices K A = I} ⊆ {A | negTestCount K A = b} := fun A hneg ↦ by
      rw [Set.mem_ofPred_eq, negTestCount_def]; exact (congrArg Finset.card hneg).trans hIb
    rw [← Set.inter_assoc, Set.inter_eq_left.mpr hI_sub]
    let hiddenInI : (Fin m → V → Bool) → ℕ := fun A ↦
      (Finset.univ.filter fun j : {j : V // j ∉ K} ↦ ∀ i ∈ I, A i j.1 = false).card
    have heq_set : {A | negIndices K A = I} ∩ {A | hiddenNonDefectives K A = g} =
        {A | negIndices K A = I} ∩ {A | hiddenInI A = g} := by
      ext A; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun hneg ↦ ?_
      rw [show hiddenNonDefectives K A = hiddenInI A from by
        rw [hiddenNonDefectives_def, comaEstimate_sdiff_eq_of_negIndices hneg]
        exact Finset.card_bij
          (fun j hj ↦ ⟨j, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2⟩)
          (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun ⟨j, hjK⟩ hj ↦ ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjK⟩, (Finset.mem_filter.mp hj).2⟩, rfl⟩)]
    let f1 := fun A : Fin m → V → Bool ↦ negCols.domRestrict ((testMatrixCurryEquiv m V).symm A)
    let f2 := fun A : Fin m → V → Bool ↦
      (negColsᶜ : Set (Fin m × V)).domRestrict ((testMatrixCurryEquiv m V).symm A)
    let s1 : Set (negCols → Bool) := {z | Finset.univ.filter
      (fun i : Fin m ↦ decide (∃ j : K, z ⟨(i, j.1), j.2⟩ = true) = false) = I}
    let s2 : Set ((negColsᶜ : Set (Fin m × V)) → Bool) := {z | (Finset.univ.filter
      fun j : {j : V // j ∉ K} ↦ ∀ i ∈ I, z ⟨(i, j.1), j.2⟩ = false).card = g}
    have hs1 : {A | negIndices K A = I} = f1 ⁻¹' s1 := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_preimage, s1, f1, Set.domRestrict_apply,
        testMatrixCurryEquiv_symm_apply, negIndices]
      exact Finset.ext_iff.trans (forall_congr' fun _ ↦ by simp [orIndicator_def]) |>.trans
        Finset.ext_iff.symm
    have hs2 : {A | hiddenInI A = g} = f2 ⁻¹' s2 := by ext A; simp [s2, f2, hiddenInI]
    have hlaw := (hasLaw_hiddenNonDefectives_of_fixed_negIndices K p I).measureReal_eq
      (measurableSet_singleton g)
    rw [hIb, Set.ofPred_eq_eq_singleton] at hlaw
    rw [heq_set, hs1, hs2, measureReal_inter_of_indepFun hind s1 s2, ← hs1, ← hs2, hlaw]
  rw [measureReal_biUnion_fiber P setsI (negIndices K)
      ({A | negTestCount K A = b} ∩ {A | hiddenNonDefectives K A = g}) (fun A hA ↦ hmemI A hA.1),
    Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ← measureReal_biUnion_fiber P setsI (negIndices K) {A | negTestCount K A = b} hmemI,
    inv_mul_cancel_left₀ hcReal, ofReal_measureReal (measure_ne_top _ _)]

/-- **Lemma 4(b)** (conditional singleton probability):
`P(G = g | B_- = b) = C(n - k, g) * (1 - p)^(b * g) * (1 - (1 - p)^b)^(n - k - g)`. -/
theorem prob_hiddenNonDefectives_given_negTestCount {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (K : Finset V) (p : unitInterval) (b g : ℕ)
    (hc : 0 < (bernoulliTestMatrix m V p).real {A | negTestCount K A = b}) :
    ((bernoulliTestMatrix m V p)[| negTestCount K ← b]).real
        {A | hiddenNonDefectives K A = g} =
      ((Fintype.card V - K.card).choose g : ℝ) * (1 - (p : ℝ)) ^ (b * g) *
        (1 - (1 - (p : ℝ)) ^ b) ^ (Fintype.card V - K.card - g) := by
  have hc' : bernoulliTestMatrix m V p {A | negTestCount K A = b} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hc.ne'
  rw [(hasLaw_hiddenNonDefectives_given_negTestCount K p b hc').measureReal_eq
    (measurableSet_singleton g), Set.ofPred_eq_eq_singleton, binomial_real_singleton,
    coe_condNegProb, ← pow_mul]

/-- **Theorem 3 / eq. (42)** (`\label{eq:DD_Prob_G}`): exact marginal probability `P(G = g)`
summed over `b ∈ Finset.range (m + 1)`. Note that `b = 0` contributes `(1 - (1 - p)^k)^m`
when `g = n - k` and `0` when `g < n - k`. -/
theorem prob_hiddenNonDefectives_eq {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (p : unitInterval) (g : ℕ) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool | hiddenNonDefectives K A = g} =
      ((Fintype.card V - K.card).choose g : ℝ) *
        ∑ b ∈ Finset.range (m + 1),
          (m.choose b : ℝ) * (1 - (p : ℝ)) ^ (b * (g + K.card)) *
            (1 - (1 - (p : ℝ)) ^ b) ^ (Fintype.card V - K.card - g) *
            (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - b) := by
  let P := bernoulliTestMatrix m V p
  rw [measureReal_biUnion_fiber P (Finset.range (m + 1)) (negTestCount K) _
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (negTestCount_le K A))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hexp : (1 - (p : ℝ)) ^ (b * (g + K.card)) =
      (1 - (p : ℝ)) ^ (K.card * b) * (1 - (p : ℝ)) ^ (b * g) := by
    rw [← pow_add, show b * (g + K.card) = K.card * b + b * g by ring]
  by_cases hpos : 0 < P.real {A | negTestCount K A = b}
  · rw [measureReal_inter_eq_mul_cond P (measurableSet_fin _) hpos.ne', prob_negTestCount_eq,
      show (P[| {A | negTestCount K A = b}]).real {A | hiddenNonDefectives K A = g} =
        ((P[| negTestCount K ← b]).real {A | hiddenNonDefectives K A = g}) from rfl,
      prob_hiddenNonDefectives_given_negTestCount K p b g hpos, hexp]; ring
  · have hzero : P.real {A | negTestCount K A = b} = 0 :=
      le_antisymm (not_lt.mp hpos) measureReal_nonneg
    have hformula : (m.choose b : ℝ) * (1 - (p : ℝ)) ^ (K.card * b) *
        (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - b) = 0 := by rw [← prob_negTestCount_eq, hzero]
    rw [measureReal_mono_null Set.inter_subset_left hzero (measure_ne_top _ _), hexp]
    linear_combination -(((Fintype.card V - K.card).choose g : ℝ) * (1 - (p : ℝ)) ^ (b * g) *
      (1 - (1 - (p : ℝ)) ^ b) ^ (Fintype.card V - K.card - g)) * hformula

/-- For `g < n - k`, the `b = 0` term in `prob_hiddenNonDefectives_eq` vanishes, matching the
paper's `∑_{b=1}^m` form in `\eqref{eq:DD_Prob_G}`. -/
theorem prob_hiddenNonDefectives_eq_Icc {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (p : unitInterval) {g : ℕ} (hg : g < Fintype.card V - K.card) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool | hiddenNonDefectives K A = g} =
      ((Fintype.card V - K.card).choose g : ℝ) *
        ∑ b ∈ Finset.Icc 1 m,
          (m.choose b : ℝ) * (1 - (p : ℝ)) ^ (b * (g + K.card)) *
            (1 - (1 - (p : ℝ)) ^ b) ^ (Fintype.card V - K.card - g) *
            (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - b) := by
  rw [prob_hiddenNonDefectives_eq, Finset.sum_range_succ',
    show (m.choose 0 : ℝ) * (1 - (p : ℝ)) ^ (0 * (g + K.card)) *
      (1 - (1 - (p : ℝ)) ^ 0) ^ (Fintype.card V - K.card - g) *
      (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - 0) = 0 from by
      simp [zero_pow (by omega : Fintype.card V - K.card - g ≠ 0)], add_zero]
  congr 1; rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]

/-- **Lemma 4(b)** (`\label{lem:DD_Interim_Results_b}`): expected number of hidden
non-defectives `E[G] = gBar = (n - k) * (1 - p * (1 - p)^k)^m`. -/
theorem integral_hiddenNonDefectives {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (p : unitInterval) :
    ∫ A : Fin m → V → Bool, (hiddenNonDefectives K A : ℝ) ∂(bernoulliTestMatrix m V p) =
      gBar (Fintype.card V) K.card m p := by
  let S : V → Set (Fin m → V → Bool) := fun j ↦
    {A | ∀ i ∈ (Finset.univ : Finset (Fin m)), orIndicator K (A i) = false → A i j = false}
  have hsum_fn : (fun A : Fin m → V → Bool ↦ (hiddenNonDefectives K A : ℝ)) =
      fun A ↦ ∑ j ∈ Finset.univ \ K, (S j).indicator (fun _ ↦ (1 : ℝ)) A := by
    ext A; rw [hiddenNonDefectives_def, show comaEstimate A (testOutcomes m K A) \ K =
      (Finset.univ \ K).filter (fun j ↦ A ∈ S j) from by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          mem_comaEstimate_iff, testOutcomes_apply, S, Set.mem_ofPred_eq]; tauto,
      Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator]
  rw [hsum_fn, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ j ∈ Finset.univ \ K,
      ∫ A, (S j).indicator (fun _ ↦ (1 : ℝ)) A ∂(bernoulliTestMatrix m V p) =
        (1 - (p : ℝ) * (1 - (p : ℝ)) ^ K.card) ^ m := fun j hj ↦ by
    have hcompl : {a : V → Bool | orIndicator K a = false → a j = false} =
        {a : V → Bool | a j = true ∧ ∀ u ∈ K, a u = false}ᶜ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, orIndicator_eq_false_iff, not_and]
      cases a j <;> simp
    have hm_pos := measurableSet_single_true_rest_false j K
    rw [integral_indicator (measurableSet_fin _), setIntegral_const, smul_eq_mul, mul_one,
      show (bernoulliTestMatrix m V p).real (S j) = (bernoulliTestMatrix m V p).real
        {A | ∀ i ∈ (Finset.univ : Finset (Fin m)),
          orIndicator K (A i) = false → A i j = false} from rfl,
      bernoulliTestMatrix_real_forall_rows p Finset.univ
        (fun a ↦ orIndicator K a = false → a j = false) (hcompl ▸ hm_pos.compl),
      Finset.card_univ, Fintype.card_fin, hcompl, probReal_compl_eq_one_sub hm_pos,
      bernoulliHomMeasure_real_single_true_rest_false p (Finset.mem_sdiff.mp hj).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, nsmul_eq_mul, gBar_def]

/-! ### 3. Repaired Lemma 4(c) (`lem:DD_Interim_Results_c`) -/

/-- Event that every defective item in `S` remains unidentified by DD. -/
noncomputable def unidentifiedSet {m : ℕ} {V : Type*} [Fintype V] (K S : Finset V) :
    Set (Fin m → V → Bool) := {A | ∀ j ∈ S, j ∉ ddEstimate A (testOutcomes m K A)}

theorem mem_unidentifiedSet_iff {m : ℕ} {V : Type*} [Fintype V] (K S : Finset V)
    (A : Fin m → V → Bool) :
    A ∈ unidentifiedSet K S ↔ ∀ j ∈ S, j ∉ ddEstimate A (testOutcomes m K A) := by rfl

private lemma mem_ddEstimate_false_absurd {m : ℕ} {V : Type*} [Fintype V]
    {K : Finset V} {A : Fin m → V → Bool} (hB : negTestCount K A = m)
    {j : V} (hj : j ∈ ddEstimate A (testOutcomes m K A)) : False := by
  rw [mem_ddEstimate_iff] at hj; rcases hj with ⟨_, i, hy, _, _⟩
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ orIndicator K (A i) = false) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← negTestCount_def, hB, Fintype.card_fin])
  have hor := (Finset.mem_filter.mp (hfilt ▸ Finset.mem_univ i)).2
  rw [testOutcomes_apply, hor] at hy; cases hy

/-- Repaired **Lemma 4(c)** (`b = m` case): when all `m` tests are negative, DD outputs `∅`, so
every defective subset `S` has conditional unidentified probability `1`. -/
theorem prob_unidentified_given_negTestCount_hidden_eq_m {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (K S : Finset V) (p : unitInterval) (g : ℕ)
    (hc : 0 < (bernoulliTestMatrix m V p).real
      {A | negTestCount K A = m ∧ hiddenNonDefectives K A = g}) :
    ((bernoulliTestMatrix m V p)[|
        {A | negTestCount K A = m ∧ hiddenNonDefectives K A = g}]).real
        (unidentifiedSet K S) = 1 := by
  have hsub : {A : Fin m → V → Bool | negTestCount K A = m ∧ hiddenNonDefectives K A = g} ⊆
      unidentifiedSet K S := fun A ⟨hm, _⟩ _ _ hj ↦ mem_ddEstimate_false_absurd hm hj
  rw [measureReal_cond_apply _ (measurableSet_fin _), Set.inter_eq_left.mpr hsub,
    inv_mul_cancel₀ hc.ne']

private lemma bernoulliHomMeasure_real_soleInPDS {V : Type*} [DecidableEq V]
    {K H S : Finset V} (hSK : S ⊆ K) (hHK : Disjoint H K) (hK : 1 ≤ K.card) (p : unitInterval) :
    (bernoulliHomMeasure V p).real
        {a : V → Bool | ∃ j ∈ S, a j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → a j' = false} =
      (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + H.card) := by
  have heq : {a : V → Bool | ∃ j ∈ S, a j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → a j' = false} =
      ⋃ j ∈ S, {a : V → Bool | a j = true ∧ ∀ j' ∈ (K ∪ H).erase j, a j' = false} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨j, hj, h1, h2⟩ ↦ ⟨j, hj, h1, fun j' h ↦ h2 j' h.2 h.1⟩,
      fun ⟨j, hj, h1, h2⟩ ↦ ⟨j, hj, h1, fun j' hj' hne ↦ h2 j' ⟨hne, hj'⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set V)
      (fun j ↦ {a : V → Bool | a j = true ∧ ∀ j' ∈ (K ∪ H).erase j, a j' = false}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦ by
      have hf := ha₁.2 _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_union_left H (hSK ‹_›)⟩)
      rw [ha₂.1] at hf; cases hf
  rw [heq, measureReal_biUnion_finset hdisj fun j _ ↦ measurableSet_single_true_rest_false j _]
  rw [Finset.sum_congr rfl fun j hj ↦ by
    have hcard : ((K ∪ H).erase j).card = K.card - 1 + H.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left H (hSK hj)),
        Finset.card_union_of_disjoint hHK.symm]; omega
    rw [bernoulliHomMeasure_real_single_true_rest_false p (Finset.notMem_erase j _), hcard],
    Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma negIndices_hidden_eq_inter {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : Finset V} {I : Finset (Fin m)} {H : Finset V} (hHsub : H ⊆ Finset.univ \ K) :
    {A : Fin m → V → Bool | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} =
      {A | (∀ i ∈ I, orIndicator K (A i) = false) ∧ (∀ j ∈ H, ∀ i ∈ I, A i j = false) ∧
        (∀ j ∈ (Finset.univ \ K) \ H, ∃ i ∈ I, A i j = true)} ∩
      {A | ∀ i ∈ Finset.univ \ I, orIndicator K (A i) = true} := by
  ext A; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
  · rintro ⟨hneg, hhid⟩; rcases (negIndices_eq_iff K A I).mp hneg with ⟨h1, h2⟩
    have hsdiff : (Finset.univ \ K).filter (fun j ↦ ∀ i ∈ I, A i j = false) = H :=
      (comaEstimate_sdiff_eq_of_negIndices hneg).symm.trans hhid
    refine ⟨⟨h1, fun j hj i hi ↦ (Finset.mem_filter.mp ((Finset.ext_iff.mp hsdiff j).mpr hj)).2
        i hi, fun j hj ↦ ?_⟩, fun i hi ↦ h2 i (Finset.mem_sdiff.mp hi).2⟩
    have hj1 := Finset.mem_sdiff.mp hj
    have hnf : ¬ ∀ i ∈ I, A i j = false := fun ha ↦
      hj1.2 (hsdiff ▸ Finset.mem_filter.mpr ⟨hj1.1, ha⟩)
    push Not at hnf
    rcases hnf with ⟨i, hiI, hne⟩; exact ⟨i, hiI, Bool.eq_true_of_not_eq_false hne⟩
  · rintro ⟨⟨h1, hH1, hH2⟩, h2⟩
    have hneg : negIndices K A = I := (negIndices_eq_iff K A I).mpr
      ⟨h1, fun i hi ↦ h2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)⟩
    refine ⟨hneg, ?_⟩; rw [comaEstimate_sdiff_eq_of_negIndices hneg]
    ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hjK, hjI⟩ ↦ by_contra fun hjH ↦ ?_, fun hjH ↦
      ⟨(Finset.mem_sdiff.mp (hHsub hjH)).2, fun i hi ↦ hH1 j hjH i hi⟩⟩
    rcases hH2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjK⟩, hjH⟩)
      with ⟨i, hiI, hai⟩; have hf := hjI i hiI; rw [hai] at hf; cases hf

private lemma negIndices_hidden_unid_eq_inter {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K S : Finset V} (hSK : S ⊆ K) {I : Finset (Fin m)} {H : Finset V}
    (hHsub : H ⊆ Finset.univ \ K) :
    {A : Fin m → V → Bool | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} ∩
      unidentifiedSet K S =
      {A | (∀ i ∈ I, orIndicator K (A i) = false) ∧ (∀ j ∈ H, ∀ i ∈ I, A i j = false) ∧
        (∀ j ∈ (Finset.univ \ K) \ H, ∃ i ∈ I, A i j = true)} ∩
      {A | ∀ i ∈ Finset.univ \ I, orIndicator K (A i) = true ∧
        ¬ (∃ j ∈ S, A i j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → A i j' = false)} := by
  have hE := negIndices_hidden_eq_inter (m := m) (K := K) (I := I) hHsub
  ext A; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hEH, hU⟩; have hBP := hE.subset hEH
    refine ⟨hBP.1, fun i hi ↦ ⟨hBP.2 i hi, fun ⟨j, hjS, haj, huniq⟩ ↦ hU j hjS ?_⟩⟩
    rw [mem_ddEstimate_iff]; refine ⟨subset_comaEstimate K A (hSK hjS), i,
      by rw [testOutcomes_apply]; exact hBP.2 i hi, haj, fun j' hj' hne ↦ huniq j' ?_ hne⟩
    exact if hj'K : j' ∈ K then Finset.mem_union_left H hj'K
      else Finset.mem_union_right K (hEH.2 ▸ Finset.mem_sdiff.mpr ⟨hj', hj'K⟩)
  · rintro ⟨hbI, hPU⟩
    have hEH : A ∈ {A | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} :=
      hE.symm ▸ ⟨hbI, fun i hi ↦ (hPU i hi).1⟩
    refine ⟨hEH, fun j hjS hjdd ↦ ?_⟩; rw [mem_ddEstimate_iff] at hjdd
    rcases hjdd with ⟨_, i, hy, haj, huniq⟩
    have hiI : i ∉ I := fun hi ↦ by
      have hf := hbI.1 i hi; rw [testOutcomes_apply, hf] at hy; cases hy
    refine (hPU i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI⟩)).2
      ⟨j, hjS, haj, fun j' hj'KH hne ↦ huniq j' ?_ hne⟩
    exact (Finset.mem_union.mp hj'KH).elim (fun h ↦ subset_comaEstimate K A h)
      fun hj'H ↦ Finset.sdiff_subset (hEH.2.symm ▸ hj'H)

private lemma prob_unidentified_pair_mul {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K S : Finset V} (hSK : S ⊆ K) (hK : 1 ≤ K.card) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {I : Finset (Fin m)} {H : Finset V} (hHsub : H ⊆ Finset.univ \ K) :
    (bernoulliTestMatrix m V p).real
        ({A | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} ∩
          unidentifiedSet K S) =
      (bernoulliTestMatrix m V p).real
          {A | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} *
        (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + H.card) /
          (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - I.card) := by
  let P := bernoulliTestMatrix m V p
  have hHK : Disjoint H K :=
    Finset.disjoint_left.mpr fun j hj hjK ↦ (Finset.mem_sdiff.mp (hHsub hj)).2 hjK
  let rowCols : Set (Fin m × V) := {r | r.1 ∈ I}
  have hind := indepFun_domRestrict_testMatrix (m := m) p rowCols
  let f1 := fun A : Fin m → V → Bool ↦ rowCols.domRestrict ((testMatrixCurryEquiv m V).symm A)
  let f2 := fun A : Fin m → V → Bool ↦
    (rowColsᶜ : Set (Fin m × V)).domRestrict ((testMatrixCurryEquiv m V).symm A)
  let s1 : Set (rowCols → Bool) :=
    {z | (∀ i : I, ∀ j ∈ K, z ⟨(i.1, j), i.2⟩ = false) ∧
      (∀ j ∈ H, ∀ i : I, z ⟨(i.1, j), i.2⟩ = false) ∧
      (∀ j ∈ (Finset.univ \ K) \ H, ∃ i : I, z ⟨(i.1, j), i.2⟩ = true)}
  let s2 : Set ((rowColsᶜ : Set (Fin m × V)) → Bool) :=
    {z | ∀ i : Fin m, ∀ hi : i ∉ I, ∃ j ∈ K, z ⟨(i, j), hi⟩ = true}
  let s2U : Set ((rowColsᶜ : Set (Fin m × V)) → Bool) :=
    {z | ∀ i : Fin m, ∀ hi : i ∉ I, (∃ j ∈ K, z ⟨(i, j), hi⟩ = true) ∧
      ¬ (∃ j ∈ S, z ⟨(i, j), hi⟩ = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → z ⟨(i, j'), hi⟩ = false)}
  have hbI : {A : Fin m → V → Bool | (∀ i ∈ I, orIndicator K (A i) = false) ∧
      (∀ j ∈ H, ∀ i ∈ I, A i j = false) ∧
      (∀ j ∈ (Finset.univ \ K) \ H, ∃ i ∈ I, A i j = true)} = f1 ⁻¹' s1 := by
    ext A; simp [s1, f1, orIndicator_eq_false_iff, rowCols]
  have hpR : {A : Fin m → V → Bool | ∀ i ∈ Finset.univ \ I, orIndicator K (A i) = true} =
      f2 ⁻¹' s2 := by ext A; simp [s2, f2, orIndicator_eq_true_iff, rowCols]
  have hpRU : {A : Fin m → V → Bool | ∀ i ∈ Finset.univ \ I, orIndicator K (A i) = true ∧
      ¬ (∃ j ∈ S, A i j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → A i j' = false)} = f2 ⁻¹' s2U := by
    ext A; simp [s2U, f2, orIndicator_eq_true_iff, rowCols]
  have hcard_diff : (Finset.univ \ I).card = m - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hcompl_or : {a : V → Bool | orIndicator K a = true} =
      {a : V → Bool | ∀ j ∈ K, a j = false}ᶜ := by ext a; simp [orIndicator_eq_true_iff]
  have hposRows : P.real {A | ∀ i ∈ Finset.univ \ I, orIndicator K (A i) = true} =
      (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - I.card) := by
    rw [bernoulliTestMatrix_real_forall_rows p (Finset.univ \ I)
        (fun a ↦ orIndicator K a = true) (hcompl_or ▸ (measurableSet_forall_false K).compl),
      hcard_diff, hcompl_or, probReal_compl_eq_one_sub (measurableSet_forall_false K),
      bernoulliHomMeasure_real_forall_false]
  let Q : (V → Bool) → Prop := fun a ↦ orIndicator K a = true ∧
    ¬ (∃ j ∈ S, a j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → a j' = false)
  have hsub_row : {a : V → Bool | ∃ j ∈ S, a j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → a j' = false} ⊆
      {a : V → Bool | orIndicator K a = true} := fun a ⟨j, hjS, haj, _⟩ ↦
    (orIndicator_eq_true_iff K a).mpr ⟨j, hSK hjS, haj⟩
  have hposUnid : P.real {A | ∀ i ∈ Finset.univ \ I, Q (A i)} =
      ((1 - (1 - (p : ℝ)) ^ K.card) -
        (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + H.card)) ^ (m - I.card) := by
    rw [bernoulliTestMatrix_real_forall_rows p (Finset.univ \ I) Q (measurableSet_fin _),
      hcard_diff, show {a : V → Bool | Q a} = {a : V → Bool | orIndicator K a = true} \
        {a : V → Bool | ∃ j ∈ S, a j = true ∧ ∀ j' ∈ K ∪ H, j' ≠ j → a j' = false} from rfl,
      measureReal_sdiff hsub_row (measurableSet_fin _) (measure_ne_top _ _), hcompl_or,
      probReal_compl_eq_one_sub (measurableSet_forall_false K),
      bernoulliHomMeasure_real_forall_false, bernoulliHomMeasure_real_soleInPDS hSK hHK hK p]
  have hqneg_pos : 0 < 1 - (1 - (p : ℝ)) ^ K.card := by
    linarith [pow_lt_one₀ (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hp0) (by omega : K.card ≠ 0)]
  rw [negIndices_hidden_unid_eq_inter (m := m) hSK hHsub,
    negIndices_hidden_eq_inter (m := m) hHsub, hbI, hpR, hpRU,
    measureReal_inter_of_indepFun hind s1 s2U, measureReal_inter_of_indepFun hind s1 s2,
    ← hpR, ← hpRU, hposRows, hposUnid,
    show ((1 - (1 - (p : ℝ)) ^ K.card) -
          (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + H.card)) ^ (m - I.card) =
        (1 - (1 - (p : ℝ)) ^ K.card) ^ (m - I.card) *
          (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + H.card) /
            (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - I.card) from by
      rw [← mul_pow]; congr 1; have hne := hqneg_pos.ne'; field_simp,
    ← mul_assoc]

/-- Repaired **Lemma 4(c)** (`b < m` form): conditioned jointly on `B_- = b` and `G = g`,
the probability that all `d = #S` defectives in `S ⊆ K` remain unidentified is
`(1 - d * p * (1 - p)^(k - 1 + g) / (1 - (1 - p)^k))^(m - b)`. -/
theorem prob_unidentified_given_negTestCount_hidden_pow {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {K S : Finset V} (hSK : S ⊆ K) (hK : 1 ≤ K.card)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {b g : ℕ}
    (hc : 0 < (bernoulliTestMatrix m V p).real
      {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}) :
    ((bernoulliTestMatrix m V p)[|
        {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}]).real
        (unidentifiedSet K S) =
      (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + g) /
        (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - b) := by
  let P := bernoulliTestMatrix m V p
  let pairs := (Finset.univ : Finset (Fin m)).powersetCard b ×ˢ (Finset.univ \ K).powersetCard g
  let pairFn : (Fin m → V → Bool) → Finset (Fin m) × Finset V :=
    fun A ↦ (negIndices K A, comaEstimate A (testOutcomes m K A) \ K)
  have hmemP : ∀ A ∈ {A : Fin m → V → Bool | negTestCount K A = b ∧ hiddenNonDefectives K A = g},
      pairFn A ∈ pairs := fun A ⟨hb, hg⟩ ↦ Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl,
        by rw [← hiddenNonDefectives_def]; exact hg⟩⟩
  have hterm : ∀ q ∈ pairs,
      P.real ({A | pairFn A = q} ∩
          ({A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} ∩ unidentifiedSet K S)) =
        P.real ({A | pairFn A = q} ∩
            {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}) *
          (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + g) /
            (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - b) := by
    rintro ⟨I, H⟩ hq; rcases Finset.mem_product.mp hq with ⟨hI, hH⟩
    have hq_sub : {A | pairFn A = (I, H)} ⊆
        {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} := fun A hqA ↦ by
      obtain ⟨hneg, hhid⟩ := Prod.ext_iff.mp hqA; dsimp only [pairFn] at hneg hhid
      refine ⟨?_, ?_⟩
      · rw [negTestCount_def]; exact (congrArg Finset.card hneg).trans
          (Finset.mem_powersetCard.mp hI).2
      · rw [hiddenNonDefectives_def, hhid]; exact (Finset.mem_powersetCard.mp hH).2
    rw [← Set.inter_assoc, Set.inter_eq_left.mpr hq_sub, show {A | pairFn A = (I, H)} =
        {A | negIndices K A = I ∧ comaEstimate A (testOutcomes m K A) \ K = H} from
        Set.ext fun _ ↦ by simp [pairFn, Prod.ext_iff],
      prob_unidentified_pair_mul (m := m) hSK hK hp0 (Finset.mem_powersetCard.mp hH).1,
      (Finset.mem_powersetCard.mp hI).2, (Finset.mem_powersetCard.mp hH).2]
  rw [measureReal_cond_apply P (measurableSet_fin _), measureReal_biUnion_fiber P pairs pairFn
      ({A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} ∩ unidentifiedSet K S)
      (fun _ hA ↦ hmemP _ hA.1), Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ← measureReal_biUnion_fiber P pairs pairFn
      {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} hmemP, inv_mul_cancel_left₀ hc.ne']

/-- Repaired **Lemma 4(c)** (unified form): conditioned jointly on `B_- = b` and `G = g`,
the probability that all `d = #S` defectives in `S ⊆ K` remain unidentified is `1` if `b = m`
and `(1 - d * p * (1 - p)^(k - 1 + g) / (1 - (1 - p)^k))^(m - b)` otherwise. -/
theorem prob_unidentified_given_negTestCount_hidden {m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {K S : Finset V} (hSK : S ⊆ K) (hK : 1 ≤ K.card)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) {b g : ℕ}
    (hc : 0 < (bernoulliTestMatrix m V p).real
      {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}) :
    ((bernoulliTestMatrix m V p)[|
        {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}]).real
        (unidentifiedSet K S) =
      if b = m then 1
      else (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + g) /
        (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - b) := by
  split_ifs with hbm
  · subst hbm; exact prob_unidentified_given_negTestCount_hidden_eq_m K S p g hc
  · exact prob_unidentified_given_negTestCount_hidden_pow hSK hK hp0 hc

end Lemma4

/-! ### 4. Counterexamples to Original Lemma 4(c) and Theorem 3 -/

section Counterexamples

private lemma ddEstimate_one_singleton_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (j₀ : V) (A : Fin 1 → V → Bool) :
    ddEstimate A (testOutcomes 1 {j₀} A) = {j₀} ↔ A = fun _ j ↦ decide (j = j₀) := by
  constructor
  · intro heq; have hj₀ := heq.symm ▸ Finset.mem_singleton_self j₀
    rw [mem_ddEstimate_iff] at hj₀; rcases hj₀ with ⟨_, i, hy, hai, huniq⟩
    rw [Subsingleton.elim i 0] at hy hai huniq
    have hcoma : comaEstimate A (testOutcomes 1 {j₀} A) = Finset.univ := by
      ext j; simp only [mem_comaEstimate_iff, Finset.mem_univ, iff_true]
      intro i' hy'; rw [Subsingleton.elim i' 0, hy] at hy'; cases hy'
    rw [hcoma] at huniq; ext i j; rw [Subsingleton.elim i 0]
    by_cases hj : j = j₀ <;> simp [hj, hai, huniq j (Finset.mem_univ j)]
  · rintro rfl; refine Finset.Subset.antisymm (ddEstimate_subset {j₀} _) fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj; subst hj; rw [mem_ddEstimate_iff]
    exact ⟨subset_comaEstimate ({j} : Finset V) _ (Finset.mem_singleton_self j), 0,
      by simp [testOutcomes_apply], by simp, fun _ _ hne ↦ by simp [hne]⟩

private lemma prob_one_singleton_config {V : Type*} [Fintype V] [DecidableEq V]
    (j₀ : V) (p : unitInterval) :
    (bernoulliTestMatrix 1 V p).real {fun (_ : Fin 1) j ↦ decide (j = j₀)} =
      (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  let A₀ : Fin 1 → V → Bool := fun _ j ↦ decide (j = j₀)
  have heq0 : ({A₀} : Set (Fin 1 → V → Bool)) =
      {A | ∀ i ∈ ({0} : Finset (Fin 1)), A i = A₀ 0} := by
    ext A; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
      funext_iff]; exact ⟨fun h j ↦ h 0 j, fun h i j ↦ Subsingleton.elim i 0 ▸ h j⟩
  have heq_row : {a : V → Bool | a = A₀ 0} =
      {a : V → Bool | a j₀ = true ∧ ∀ j ∈ Finset.univ.erase j₀, a j = false} := by
    ext a; simp only [Set.mem_ofPred_eq, funext_iff, Finset.mem_erase, ne_eq, Finset.mem_univ,
      and_true, A₀]
    exact ⟨fun h ↦ ⟨by simpa using h j₀, fun j hj ↦ by simpa [hj] using h j⟩,
      fun ⟨h0, hne⟩ j ↦ by by_cases hj : j = j₀ <;> simp [hj, h0, hne]⟩
  rw [show {fun (_ : Fin 1) j ↦ decide (j = j₀)} = ({A₀} : Set (Fin 1 → V → Bool)) from rfl, heq0,
    bernoulliTestMatrix_real_forall_rows p {0} (fun a ↦ a = A₀ 0) (measurableSet_fin _),
    Finset.card_singleton, pow_one, heq_row, bernoulliHomMeasure_real_single_true_rest_false p
      (Finset.notMem_erase j₀ Finset.univ), Finset.card_erase_of_mem (Finset.mem_univ j₀),
    Finset.card_univ]

/-- Analytical probability that `pacError > 0` for `m = 1, K = {j₀}` under `Bernoulli(p)`
(`0 < p < 1`). -/
theorem prob_pacError_pos_one_singleton {V : Type*} [Fintype V]
    (j₀ : V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (bernoulliTestMatrix 1 V p).real
        {A : Fin 1 → V → Bool |
          0 < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes 1 {j₀} A)) {j₀}} =
      1 - (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  let A₀ : Fin 1 → V → Bool := fun _ j ↦ decide (j = j₀)
  have heq : {A : Fin 1 → V → Bool |
        0 < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes 1 {j₀} A)) {j₀}} =
      ({A₀} : Set (Fin 1 → V → Bool))ᶜ := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [lt_iff_le_and_ne, and_iff_right (pacError_nonneg _ _ _), ne_comm]
    exact not_congr ((pacError_eq_zero_iff_of_bernoulliHomMeasure hp0 hp1 _ _).trans
      (ddEstimate_one_singleton_eq_iff j₀ A))
  rw [heq, probReal_compl_eq_one_sub (measurableSet_singleton A₀), prob_one_singleton_config j₀ p]

/-- Analytical probability of `unidentifiedSet {j₀} {j₀}` for `m = 1, K = {j₀}`. -/
theorem prob_unidentifiedSet_one_singleton {V : Type*} [Fintype V]
    (j₀ : V) (p : unitInterval) :
    (bernoulliTestMatrix 1 V p).real (unidentifiedSet ({j₀} : Finset V) {j₀}) =
      1 - (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
  classical
  let A₀ : Fin 1 → V → Bool := fun _ j ↦ decide (j = j₀)
  have heq : unidentifiedSet ({j₀} : Finset V) {j₀} = ({A₀} : Set (Fin 1 → V → Bool))ᶜ := by
    ext A; simp only [unidentifiedSet, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [← ddEstimate_one_singleton_eq_iff j₀ A]
    exact ⟨fun h heq ↦ h (by rw [heq]; exact Finset.mem_singleton_self j₀), fun hne hj ↦ hne
      (Finset.Subset.antisymm (ddEstimate_subset {j₀} A) (Finset.singleton_subset_iff.mpr hj))⟩
  rw [heq, probReal_compl_eq_one_sub (measurableSet_singleton A₀), prob_one_singleton_config j₀ p]

/-- **Counterexample to original Lemma 4(c)** (`m = 1, V = Fin 3, K = {0}, S = {0}, p = 1/2`):
conditioned on `G = 0`, `B_- = 1` holds deterministically so the true conditional probability
is `1 ≠ 1/2`; unconditionally, `P(0 ∉ ddEstimate) = 7/8 ≠ 51/64`. -/
theorem counterexample_dd_lemma4c :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let K : Finset (Fin 3) := {0}
    (((bernoulliTestMatrix 1 (Fin 3) pHalf)[|
        {A | hiddenNonDefectives K A = 0}]).real (unidentifiedSet K K) = 1 ∧
      (1 - (1 : ℝ) * (pHalf : ℝ) * (1 - (pHalf : ℝ)) ^ (K.card - 1 + 0)) ^ 1 ≠ 1) ∧
    ((bernoulliTestMatrix 1 (Fin 3) pHalf).real (unidentifiedSet K K) = 7 / 8 ∧
      ∑ g ∈ Finset.range 3,
        (bernoulliTestMatrix 1 (Fin 3) pHalf).real {A | hiddenNonDefectives K A = g} *
          (1 - (1 : ℝ) * (pHalf : ℝ) * (1 - (pHalf : ℝ)) ^ (K.card - 1 + g)) ^ 1 = 51 / 64 ∧
      (7 / 8 : ℝ) ≠ 51 / 64) := by
  intro pHalf K; let P := bernoulliTestMatrix 1 (Fin 3) pHalf
  have hG0_sub_B1 : {A : Fin 1 → Fin 3 → Bool | hiddenNonDefectives K A = 0} ⊆
      {A | negTestCount K A = 1} := fun A hG0 ↦ by
    change hiddenNonDefectives K A = 0 at hG0; by_contra hB
    have hfalse0 : orIndicator K (A 0) ≠ false := fun hf ↦ hB <| by
      change negTestCount K A = 1; rw [negTestCount_def, Finset.card_eq_one]
      exact ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hf⟩, fun i _ ↦ Subsingleton.elim i 0⟩⟩
    have hcoma : comaEstimate A (testOutcomes 1 K A) = Finset.univ := by
      ext j; simp only [mem_comaEstimate_iff, Finset.mem_univ, iff_true]
      intro i hy; rw [Subsingleton.elim i 0, testOutcomes_apply] at hy; exact absurd hy hfalse0
    have hG2 : hiddenNonDefectives K A = 2 := by rw [hiddenNonDefectives_def, hcoma]; decide
    omega
  have hG0 : P.real {A | hiddenNonDefectives K A = 0} = 1 / 8 := by
    rw [prob_hiddenNonDefectives_eq]; norm_num [pHalf, K, Finset.sum_range_succ]
  have hG1 : P.real {A | hiddenNonDefectives K A = 1} = 1 / 4 := by
    rw [prob_hiddenNonDefectives_eq]; norm_num [pHalf, K, Finset.sum_range_succ]
  have hG2 : P.real {A | hiddenNonDefectives K A = 2} = 5 / 8 := by
    rw [prob_hiddenNonDefectives_eq]; norm_num [pHalf, K, Finset.sum_range_succ]
  have hcond : (P[| {A | hiddenNonDefectives K A = 0}]).real (unidentifiedSet K K) = 1 := by
    have hsub : {A | hiddenNonDefectives K A = 0} ⊆ unidentifiedSet K K :=
      fun A hG0 _ _ hj ↦ mem_ddEstimate_false_absurd (hG0_sub_B1 hG0) hj
    rw [measureReal_cond_apply P (measurableSet_fin _), Set.inter_eq_left.mpr hsub,
      inv_mul_cancel₀ (by rw [hG0]; norm_num)]
  have hunid : P.real (unidentifiedSet K K) = 7 / 8 := by
    rw [show unidentifiedSet K K = unidentifiedSet ({(0 : Fin 3)} : Finset (Fin 3)) {0} from rfl,
      prob_unidentifiedSet_one_singleton]; norm_num [pHalf]
  refine ⟨⟨hcond, by norm_num [pHalf, K]⟩, hunid, ?_, by norm_num⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hG0, hG1, hG2];
    norm_num [pHalf, K]

/-- **Counterexample to Theorem 3 with `gTilde = ceil(gBar) - gBar`**: at `m = 1, V = Fin 5,
K = {0}, p = 1/2, ε = 0, δ = 15/16`, we have `gBar = 3`, `gTilde = 0`, RHS `= 15/16 ≤ δ`,
yet `P(pacError > 0) = 31/32 > δ`. -/
theorem counterexample_dd_bound_gtilde_ceil :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let K : Finset (Fin 5) := {0}
    let gTilde : ℝ := (Nat.ceil (gBar 5 1 1 pHalf) : ℝ) - gBar 5 1 1 pHalf
    gBar 5 1 1 pHalf = 3 ∧ gTilde = 0 ∧ (K.card.choose (dEpsDD pHalf 1 0 + 1) : ℝ) *
      (1 - ((dEpsDD pHalf 1 0 + 1 : ℕ) : ℝ) * (pHalf : ℝ) *
        (1 - (pHalf : ℝ)) ^ (((K.card - 1 : ℕ) : ℝ) + gBar 5 1 1 pHalf + gTilde)) ^ 1 ≤
      15 / 16 ∧ (15 / 16 : ℝ) < (bernoulliTestMatrix 1 (Fin 5) pHalf).real
      {A | 0 < pacError (bernoulliHomMeasure (Fin 5) pHalf)
        (ddEstimate A (testOutcomes 1 K A)) K} := by
  intro pHalf K gTilde
  have hgBar : gBar 5 1 1 pHalf = 3 := by rw [gBar_def]; norm_num [pHalf]
  have hgTilde : gTilde = 0 := by simp only [gTilde, hgBar]; norm_num
  have hpac := prob_pacError_pos_one_singleton (0 : Fin 5) (p := pHalf)
    (by norm_num [pHalf]) (by norm_num [pHalf])
  exact ⟨hgBar, hgTilde, by rw [dEpsDD_zero, hgBar, hgTilde]; norm_num [pHalf, K],
    by rw [show K = ({(0 : Fin 5)} : Finset (Fin 5)) from rfl, hpac]; norm_num [pHalf]⟩

/-- **Counterexample to Theorem 3 with `gTilde = 1`**: at `m = 1, V = Fin 10, K = {0},
p = 1/2, ε = 0, δ = 511/512`, we have `gBar = 27/4`, RHS `≤ 511/512 = δ`, yet
`P(pacError > 0) = 1023/1024 > δ`. -/
theorem counterexample_dd_bound_gtilde_one :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let K : Finset (Fin 10) := {0}
    gBar 10 1 1 pHalf = 27 / 4 ∧ (K.card.choose (dEpsDD pHalf 1 0 + 1) : ℝ) *
      (1 - ((dEpsDD pHalf 1 0 + 1 : ℕ) : ℝ) * (pHalf : ℝ) *
        (1 - (pHalf : ℝ)) ^ (((K.card - 1 : ℕ) : ℝ) + gBar 10 1 1 pHalf + 1)) ^ 1 ≤
      511 / 512 ∧ (511 / 512 : ℝ) < (bernoulliTestMatrix 1 (Fin 10) pHalf).real
      {A | 0 < pacError (bernoulliHomMeasure (Fin 10) pHalf)
        (ddEstimate A (testOutcomes 1 K A)) K} := by
  intro pHalf K
  have hgBar : gBar 10 1 1 pHalf = 27 / 4 := by rw [gBar_def]; norm_num [pHalf]
  have hrpow : (1 / 2 : ℝ) ^ (9 : ℝ) ≤ (1 / 2 : ℝ) ^ ((35 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((31 : ℝ) / 4) = (1 / 2 : ℝ) ^ ((35 : ℝ) / 4) := by
    have hadd := Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2) 1 ((31 : ℝ) / 4)
    rw [Real.rpow_one] at hadd; rw [← hadd]; norm_num
  have h9 : (1 / 2 : ℝ) ^ (9 : ℝ) = (1 / 512 : ℝ) := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hpac := prob_pacError_pos_one_singleton (0 : Fin 10) (p := pHalf)
    (by norm_num [pHalf]) (by norm_num [pHalf])
  refine ⟨hgBar, ?_,
    by rw [show K = ({(0 : Fin 10)} : Finset (Fin 10)) from rfl, hpac]; norm_num [pHalf]⟩
  rw [dEpsDD_zero, hgBar, show (K.card.choose (0 + 1) : ℝ) *
      (1 - ((0 + 1 : ℕ) : ℝ) * (pHalf : ℝ) *
        (1 - (pHalf : ℝ)) ^ (((K.card - 1 : ℕ) : ℝ) + (27 / 4 : ℝ) + 1)) ^ 1 =
      1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((31 : ℝ) / 4) from by norm_num [pHalf, K], hmul]; linarith

end Counterexamples

/-! ### 5. Repaired Theorem 3 (`thm:DD_Bound`) -/

section RepairedTheorem3

private lemma prob_pacError_gt_le_sum_unidentified {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
        ε < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes m K A)) K} ≤
      ∑ S ∈ K.powersetCard (dEpsDD p K.card ε + 1),
        (bernoulliTestMatrix m V p).real (unidentifiedSet K S) := by
  classical
  refine (measureReal_mono (fun A hA ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hnot : ¬ (K \ ddEstimate A (testOutcomes m K A)).card ≤ dEpsDD p K.card ε := by
    rw [← pacError_le_iff_card_sdiff_le_dEpsDD hp0 hp1 hε (ddEstimate_subset K A)]
    exact not_le.mpr hA
  rcases Finset.exists_subset_card_eq (Nat.lt_of_not_ge hnot) with ⟨S, hSsub, hScard⟩
  exact Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans Finset.sdiff_subset,
    hScard⟩, fun _ hj ↦ (Finset.mem_sdiff.mp (hSsub hj)).2⟩

/-- Repaired **Theorem 3 (exact `(B_-, G)` union bound)**: exact non-asymptotic PAC upper bound
by summing the repaired Lemma 4(c) conditional probabilities over all `(b, g)` pairs. -/
theorem dd_pac_bound_exact {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (hK : 1 ≤ K.card) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
        ε < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes m K A)) K} ≤
      (K.card.choose (dEpsDD p K.card ε + 1) : ℝ) *
        ∑ b ∈ Finset.range (m + 1), ∑ g ∈ Finset.range (Fintype.card V - K.card + 1),
          (bernoulliTestMatrix m V p).real
            {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} * (if b = m then 1
              else (1 - ((dEpsDD p K.card ε + 1 : ℕ) : ℝ) * (p : ℝ) *
                (1 - (p : ℝ)) ^ (K.card - 1 + g) / (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - b)) := by
  let P := bernoulliTestMatrix m V p; let d : ℕ := dEpsDD p K.card ε
  refine (prob_pacError_gt_le_sum_unidentified (m := m) K hp0 hp1 hε).trans_eq ?_
  have hS : ∀ S ∈ K.powersetCard (d + 1), P.real (unidentifiedSet K S) =
      ∑ b ∈ Finset.range (m + 1), ∑ g ∈ Finset.range (Fintype.card V - K.card + 1),
        P.real {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} *
          (if b = m then 1
           else (1 - ((d + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (K.card - 1 + g) /
             (1 - (1 - (p : ℝ)) ^ K.card)) ^ (m - b)) := fun S hSmem ↦ by
    let idx := Finset.range (m + 1) ×ˢ Finset.range (Fintype.card V - K.card + 1)
    let bgFn : (Fin m → V → Bool) → ℕ × ℕ := fun A ↦ (negTestCount K A, hiddenNonDefectives K A)
    rw [measureReal_biUnion_fiber P idx bgFn _ (fun A _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (negTestCount_le K A)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hiddenNonDefectives_le K A))⟩),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    rw [show {A : Fin m → V → Bool | bgFn A = (b, g)} =
      {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g} from
      Set.ext fun _ ↦ by simp [bgFn, Prod.ext_iff]]
    by_cases hpos : 0 < P.real {A | negTestCount K A = b ∧ hiddenNonDefectives K A = g}
    · rw [measureReal_inter_eq_mul_cond P (measurableSet_fin _) hpos.ne',
        prob_unidentified_given_negTestCount_hidden (Finset.mem_powersetCard.mp hSmem).1 hK hp0
          hpos, (Finset.mem_powersetCard.mp hSmem).2]
    · have hz := le_antisymm (not_lt.mp hpos) measureReal_nonneg
      rw [measureReal_mono_null Set.inter_subset_left hz (measure_ne_top _ _), hz, zero_mul]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma prob_unidentifiedSet_le_worst_case {m : ℕ} {V : Type*} [Fintype V]
    {K S : Finset V} (hSK : S ⊆ K) (p : unitInterval) :
    (bernoulliTestMatrix m V p).real (unidentifiedSet K S) ≤
      (1 - (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1)) ^ m := by
  classical
  let soleAll : V → (V → Bool) → Prop := fun j a ↦
    a j = true ∧ ∀ j' ∈ Finset.univ.erase j, a j' = false
  let anySole : (V → Bool) → Prop := fun a ↦ ∃ j ∈ S, soleAll j a
  have hsub : unidentifiedSet K S ⊆
      {A : Fin m → V → Bool | ∀ i ∈ (Finset.univ : Finset (Fin m)), ¬ anySole (A i)} := by
    intro A hA i _ ⟨j, hjS, haj, hrest⟩; apply hA j hjS; rw [mem_ddEstimate_iff]
    refine ⟨subset_comaEstimate K A (hSK hjS), i,
      by rw [testOutcomes_apply, orIndicator_eq_true_iff]; exact ⟨j, hSK hjS, haj⟩, haj,
      fun j' _ hj'ne ↦ hrest j' (Finset.mem_erase.mpr ⟨hj'ne, Finset.mem_univ j'⟩)⟩
  have hdisj : Set.PairwiseDisjoint (S : Set V) (fun j ↦ {a : V → Bool | soleAll j a}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦ by
      have hf := ha₁.2 _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
      rw [ha₂.1] at hf; cases hf
  have hrow_prob : (bernoulliHomMeasure V p).real {a : V → Bool | anySole a} =
      (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (Fintype.card V - 1) := by
    rw [show {a : V → Bool | anySole a} = ⋃ j ∈ S, {a : V → Bool | soleAll j a} from
        by ext a; simp [anySole],
      measureReal_biUnion_finset hdisj (fun j _ ↦ measurableSet_single_true_rest_false j _),
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show {a : V → Bool | soleAll j a} =
            {a : V → Bool | a j = true ∧ ∀ j' ∈ Finset.univ.erase j, a j' = false} from rfl,
          bernoulliHomMeasure_real_single_true_rest_false p (Finset.notMem_erase j Finset.univ),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ],
      Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
  rw [bernoulliTestMatrix_real_forall_rows p Finset.univ (fun a ↦ ¬ anySole a)
      (measurableSet_fin _), Finset.card_univ, Fintype.card_fin,
    show {a : V → Bool | ¬ anySole a} = {a : V → Bool | anySole a}ᶜ from rfl,
    probReal_compl_eq_one_sub (measurableSet_fin _), hrow_prob]

/-- Repaired **Theorem 3 (worst-case bound)**: unconditional PAC failure bound replacing
`g` with its worst-case maximum `n - k`. -/
theorem dd_pac_bound_worst_case {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
        ε < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes m K A)) K} ≤
      (K.card.choose (dEpsDD p K.card ε + 1) : ℝ) *
        (1 - ((dEpsDD p K.card ε + 1 : ℕ) : ℝ) * (p : ℝ) *
          (1 - (p : ℝ)) ^ (Fintype.card V - 1)) ^ m :=
  (prob_pacError_gt_le_sum_unidentified (m := m) K hp0 hp1 hε).trans <|
    (Finset.sum_le_sum fun S hSmem ↦ by
      simpa only [(Finset.mem_powersetCard.mp hSmem).2] using prob_unidentifiedSet_le_worst_case
        (m := m) (Finset.mem_powersetCard.mp hSmem).1 p).trans_eq
      (by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul])

/-- Existence of a valid `gTilde ≥ 0` (explicitly `Fintype.card V - K.card - gBar`) validating
the tail domination inequality in Theorem 3. -/
theorem exists_valid_gtilde_dd {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) (hK1 : 1 ≤ K.card) (hKn : K.card ≤ Fintype.card V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (d : ℕ) :
    ∃ gTilde : ℝ, 0 ≤ gTilde ∧ ∀ S ⊆ K, S.card = d + 1 →
      (bernoulliTestMatrix m V p).real (unidentifiedSet K S) ≤ (1 - ((d + 1 : ℕ) : ℝ) * (p : ℝ) *
        (1 - (p : ℝ)) ^ (((K.card - 1 : ℕ) : ℝ) + gBar (Fintype.card V) K.card m p +
          gTilde)) ^ m := by
  let gTilde : ℝ := ((Fintype.card V - K.card : ℕ) : ℝ) - gBar (Fintype.card V) K.card m p
  have hgBar_le : gBar (Fintype.card V) K.card m p ≤ ((Fintype.card V - K.card : ℕ) : ℝ) := by
    rw [gBar_def]
    have h1 : (p : ℝ) * (1 - (p : ℝ)) ^ K.card ≤ 1 :=
      (mul_le_mul p.2.2 (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1))
        (pow_nonneg (sub_nonneg.mpr p.2.2) _) zero_le_one).trans_eq (one_mul 1)
    have h0 := mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr p.2.2) K.card)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  refine ⟨gTilde, sub_nonneg.mpr hgBar_le, fun S hSK hScard ↦ ?_⟩
  have hcast : ((K.card - 1 : ℕ) : ℝ) + ((Fintype.card V - K.card : ℕ) : ℝ) =
      ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K.card - 1 + _ = _)
  rw [show ((K.card - 1 : ℕ) : ℝ) + gBar (Fintype.card V) K.card m p + gTilde =
      ((Fintype.card V - 1 : ℕ) : ℝ) from by dsimp [gTilde]; linarith, Real.rpow_natCast]
  simpa only [hScard] using prob_unidentifiedSet_le_worst_case (m := m) hSK p

/-- Conditional **Theorem 3**: whenever `gTilde` satisfies the true tail domination bound for
every `(d_ε + 1)`-subset of `K`, the paper's bound `eq:DD_Bound` gives `P(pacError > ε) ≤ δ`. -/
theorem dd_pac_bound_of_valid_gtilde {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (gTilde : ℝ)
    (hdom : ∀ S ⊆ K, S.card = dEpsDD p K.card ε + 1 →
      (bernoulliTestMatrix m V p).real (unidentifiedSet K S) ≤
        (1 - ((dEpsDD p K.card ε + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^
          (((K.card - 1 : ℕ) : ℝ) + gBar (Fintype.card V) K.card m p + gTilde)) ^ m)
    (hδ : (K.card.choose (dEpsDD p K.card ε + 1) : ℝ) * (1 - ((dEpsDD p K.card ε + 1 : ℕ) : ℝ) *
      (p : ℝ) * (1 - (p : ℝ)) ^ (((K.card - 1 : ℕ) : ℝ) +
        gBar (Fintype.card V) K.card m p + gTilde)) ^ m ≤ δ) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
        ε < pacError (bernoulliHomMeasure V p) (ddEstimate A (testOutcomes m K A)) K} ≤ δ :=
  (prob_pacError_gt_le_sum_unidentified (m := m) K hp0 hp1 hε).trans <|
    (Finset.sum_le_sum fun S hS ↦ hdom S (Finset.mem_powersetCard.mp hS).1
      (Finset.mem_powersetCard.mp hS).2).trans <| by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; exact hδ

end RepairedTheorem3

/-! ### 6. Order-Wise Analysis (`sec:DD_Order-wise_analysis`) -/

section OrderWise

/-- Section IV-A1 (`\eqref{eq:DD_transcendental}`–`\eqref{eq:DD_quadratic_transcendental}`):
the transcendental inequality `m * (1 - n * exp(-m / (k * e)) / k) ≥ D` implies
`-m / (k * e) + log(n / k) ≤ log(1 - D / m) ≤ -D / m` and hence the quadratic inequality
`m^2 / (k * e) - m * log(n / k) - D ≥ 0`. -/
theorem dd_transcendental_implies_quadratic {m k n D : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hD0 : 0 < D) (hDm : D < m)
    (htrans : D ≤ m * (1 - n * Real.exp (-m / (k * Real.exp 1)) / k)) :
    (-m / (k * Real.exp 1) + Real.log (n / k) ≤ Real.log (1 - D / m)) ∧
      (Real.log (1 - D / m) ≤ -D / m) ∧
      (0 ≤ m ^ 2 / (k * Real.exp 1) - m * Real.log (n / k) - D) := by
  have hm : 0 < m := hD0.trans hDm
  have hexp : (n / k) * Real.exp (-m / (k * Real.exp 1)) ≤ 1 - D / m := by
    have hdiv : D / m ≤ 1 - n * Real.exp (-m / (k * Real.exp 1)) / k :=
      (div_le_iff₀ hm).mpr (by linarith [htrans])
    linarith [show (n / k) * Real.exp (-m / (k * Real.exp 1)) =
      n * Real.exp (-m / (k * Real.exp 1)) / k by ring]
  have hlog1 : -m / (k * Real.exp 1) + Real.log (n / k) ≤ Real.log (1 - D / m) := by
    have hlog := Real.log_le_log (mul_pos (div_pos hn hk) (Real.exp_pos _)) hexp
    rw [Real.log_mul (div_pos hn hk).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog; linarith
  have hlog2 : Real.log (1 - D / m) ≤ -D / m :=
    (Real.log_le_sub_one_of_pos (sub_pos.mpr ((div_lt_one hm).mpr hDm))).trans_eq (by ring)
  have hmul := mul_le_mul_of_nonneg_left (hlog1.trans hlog2) hm.le
  rw [show m * (-D / m) = -D by field_simp, show m * (-m / (k * Real.exp 1) + Real.log (n / k)) =
    -(m ^ 2 / (k * Real.exp 1) - m * Real.log (n / k)) by ring] at hmul
  exact ⟨hlog1, hlog2, by linarith⟩

/-- Exact root characterization for the quadratic inequality in
`\eqref{eq:DD_quadratic_solution}`: for `m > 0`, `D ≥ 0`, `0 < k ≤ n`,
`m^2 / (k * e) - m * log(n / k) - D ≥ 0` holds iff `m` is at least the positive quadratic root. -/
theorem dd_quadratic_ge_zero_iff {m k n D : ℝ} (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n)
    (hD : 0 ≤ D) :
    0 ≤ m ^ 2 / (k * Real.exp 1) - m * Real.log (n / k) - D ↔
      (k * Real.exp 1 / 2) * (Real.log (n / k) +
        Real.sqrt (Real.log (n / k) ^ 2 + 4 * D / (k * Real.exp 1))) ≤ m := by
  set A : ℝ := k * Real.exp 1; set L : ℝ := Real.log (n / k)
  set S : ℝ := Real.sqrt (L ^ 2 + 4 * D / A)
  have hA : 0 < A := mul_pos hk (Real.exp_pos 1)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hk).mpr hkn)
  have hLS : L ≤ S := by
    rw [← Real.sqrt_sq hL]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  let r₁ : ℝ := (A / 2) * (L - S); let r₂ : ℝ := (A / 2) * (L + S)
  have hm_r1 : 0 < m - r₁ := sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hLS)) hm)
  have hfac : m ^ 2 / A - m * L - D = (1 / A) * (m - r₁) * (m - r₂) := by
    have hprod : r₁ * r₂ = -A * D := by
      rw [show r₁ * r₂ = (A ^ 2 / 4) * (L ^ 2 - S ^ 2) by simp only [r₁, r₂]; ring,
        Real.sq_sqrt (by positivity)]; field_simp [hA.ne']; ring
    rw [show (1 / A) * (m - r₁) * (m - r₂) = (m ^ 2 - (r₁ + r₂) * m + r₁ * r₂) / A by ring,
      show r₁ + r₂ = A * L by simp only [r₁, r₂]; ring, hprod]; field_simp [hA.ne']; ring
  rw [hfac, mul_nonneg_iff_of_pos_left (mul_pos (one_div_pos.mpr hA) hm_r1), sub_nonneg]

/-- Upper bound `\eqref{eq:DD_quadratic_solution_sqrtApprox}` on the quadratic root via
`sqrt(1 + x) ≤ 1 + x / 2` for `x = 4 D / (k * e * log(n / k)^2)`. -/
theorem dd_quadratic_root_le {k n D : ℝ} (hk : 0 < k) (hkn : k < n) (hD : 0 ≤ D) :
    (k * Real.exp 1 / 2) * (Real.log (n / k) +
        Real.sqrt (Real.log (n / k) ^ 2 + 4 * D / (k * Real.exp 1))) ≤
      k * Real.exp 1 * Real.log (n / k) + D / Real.log (n / k) := by
  set A : ℝ := k * Real.exp 1; set L : ℝ := Real.log (n / k)
  have hA : 0 < A := mul_pos hk (Real.exp_pos 1)
  have hL : 0 < L := Real.log_pos ((one_lt_div hk).mpr hkn)
  have hsqrt1 : Real.sqrt (1 + 4 * D / (A * L ^ 2)) ≤ 1 + (4 * D / (A * L ^ 2)) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; linarith [sq_nonneg ((4 * D / (A * L ^ 2)) / 2)]
  rw [show Real.sqrt (L ^ 2 + 4 * D / A) = L * Real.sqrt (1 + 4 * D / (A * L ^ 2)) by
    rw [show L ^ 2 + 4 * D / A = L ^ 2 * (1 + 4 * D / (A * L ^ 2)) by field_simp,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]]
  calc (A / 2) * (L + L * Real.sqrt (1 + 4 * D / (A * L ^ 2)))
      ≤ (A / 2) * (L + L * (1 + (4 * D / (A * L ^ 2)) / 2)) := by gcongr
    _ = A * L + D / L := by field_simp; ring

end OrderWise
end Papers.arxiv_2412_00466
end
