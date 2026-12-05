module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Popovski, "Time, Simultaneity, and
   Causality in Wireless Networks with Sensing and Communications", arXiv:2401.08258 (v1),
   https://arxiv.org/abs/2401.08258. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08258.CausalOrderingBounds
public import Papers.arxiv_2401_08258.UniformWindowProbability
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5–6.1 and Appendix D: Discrete Two-Rate Chain, Latency, and Exponential Tails

This module formalizes the discrete two-rate exact analysis and i.i.d. TWI pairwise shift
invariance of Section 5, the communication latency requirements and repaired eq. (34) of
Section 6.1, and the pairwise exponential-tail lower bound of Appendix D of Petar Popovski,
*"Time, Simultaneity, and Causality in Wireless Networks with Sensing and Communications"*
(`arXiv:2401.08258v1`), under standard Lean axioms.

## Main declarations

- **Section 5 (Discrete Two-Rate Exact Analysis)**:
  - `twoRateMeasure`, `twoRateMeasure_def`
  - `twoRateTxTime`, `twoRateTxTime_def`, `twoRateTxTime_apply`
  - `twoRateArrival`, `twoRateArrival_def`, `twoRateArrival_apply`
  - `twoRate_pairwise_prob`, `twoRate_noViolation_iff`, `twoRate_exact_prob`,
    `twoRate_theorem1_upperBound`, `twoRate_exact_le_upperBound`
  - `twoRateLoosenessRatio`, `twoRateLoosenessRatio_def`, `twoRateLoosenessRatio_apply`,
    `twoRateLoosenessRatio_eq`, `twoRateLoosenessRatio_strictMono`
- **Section 5 (Exponential / i.i.d. TWI Shift-Invariance)**:
  - `iidChainPairwiseTwi_prob_eq`, `iidChainTwi_le_pairwise`
- **Section 6.1 (Communication Latency Requirements & Repaired Eq. (34))**:
  - `unsyncTwiCrossing_prob_eq_integral`, `unsyncTwiCrossing_prob_le_div`,
    `unsyncTwiCrossing_prob_eq_div`, `section61_latency_budget`
- **Appendix D (Pairwise Exponential-Tail Lower Bound)**:
  - `pairwiseCausalityViolation_piecewise`, `pairwiseCausalityViolation_expTail_lowerBound`,
    `pairwiseCausalityViolation_expMeasure_lowerBound`,
    `pairwiseCorrectOrdering_expTail_upperBound`,
    `pairwiseCorrectOrdering_expMeasure_upperBound`

## Source correspondence

- **Section 5 (Numerical Illustration)**:
  - Equiprobable two-rate chain over `Fin N → Bool` (`true` for high rate $R_0$ with
    transmission time $T_0$, `false` for low rate $R_0 / 2$ with transmission time $2 T_0$) and
    cumulative arrival times $t_i = T(s_i) + (i - 1)\tau$ (0-indexed): `twoRateMeasure`,
    `twoRateTxTime`, `twoRateArrival`.
  - Pairwise adjacent correct-ordering probability $\Pr[I_{k,k+1} = 1] = 3/4$ for
    $0 \le \tau < T_0$: `twoRate_pairwise_prob`.
  - Combinatorial characterization of zero-window non-violation (no low-rate transmission
    followed later by a high-rate transmission) and exact probability
    $1 - \Pr[\mathcal{V}_c] = (N + 1) / 2^N$: `twoRate_noViolation_iff` and `twoRate_exact_prob`.
  - Product upper bound $(3 / 4)^{N - 1}$, comparison $(N + 1) / 2^N \le (3 / 4)^{N - 1}$ via
    Theorem 1, and looseness ratio
    $(3 / 4)^{N - 1} / ((N + 1) / 2^N) = (3 / 2)^{N - 1} \cdot \frac{2}{N + 1}$, strictly
    increasing for $N \ge 2$: `twoRate_theorem1_upperBound`, `twoRate_exact_le_upperBound`,
    `twoRateLoosenessRatio`, `twoRateLoosenessRatio_eq`, and `twoRateLoosenessRatio_strictMono`.
  - Shift-invariance of adjacent TWI ordering probabilities $\Pr[I_{k,k+1} = 1]$ across all pairs
    $k_1, k_2$ for i.i.d. transmission times $T_i$ and uniform TWI offset $\omega$, and the
    resulting $N = 2$ pairwise upper bound on the joint TWI correct-ordering probability
    (Fig. 8): `iidChainPairwiseTwi_prob_eq` and `iidChainTwi_le_pairwise`.
- **Section 6.1 (Setting the Communication Latency Requirements)**:
  - Unsynchronized TWI window-crossing probability
    $\Pr[\omega + T > W] = \mathbb{E}[\min\{1, T / W\}] \le \mathbb{E}[T] / W$ for $T \ge 0$, with
    equality when $T \le W$ almost surely: `unsyncTwiCrossing_prob_eq_integral`,
    `unsyncTwiCrossing_prob_le_div`, and `unsyncTwiCrossing_prob_eq_div`.
  - Digital transmission time budget $T_{AB} = T_A + \tau_d + T_B < T_s + \tau_a + \tau_s$:
    `section61_latency_budget`.
- **Appendix D (Upper Bound on the Pairwise Probability of Correct Causal Ordering)**:
  - Conditional pairwise causality-violation probability
    $\Pr[\mathcal{V}_c \mid t_1, t_2] = \min\{1, \max\{0, t_1 - \tau - t_2\} / W\}$:
    `pairwiseCausalityViolation_piecewise`.
  - Exponential-tail lower bound on causality violation and complementary upper bound on correct
    causal ordering:
    $\Pr[\mathcal{V}_c] \ge e^{-r(\tau + W)} \mathbb{E}[e^{-r T_2}] =
    e^{-r\tau(1 + L)} \mathbb{E}[e^{-r T_2}]$ and
    $1 - \Pr[\mathcal{V}_c] \le 1 - e^{-r\tau(1 + L)} \mathbb{E}[e^{-r T_2}]$ with event
    throughput loss $L = W / \tau$:
    `pairwiseCausalityViolation_expTail_lowerBound`,
    `pairwiseCausalityViolation_expMeasure_lowerBound`,
    `pairwiseCorrectOrdering_expTail_upperBound`, and
    `pairwiseCorrectOrdering_expMeasure_upperBound`.

## Formalization notes

Eq. (34) and the numerical example in Section VI-A are repaired cleanly (see
`Papers/arxiv-2401.08258/README.md`, `## Formalization Notes`):
- In Section VI-A, the numerical example states $\tau_s - \tau_a = 20\text{ ms}$ and
  $T_s = 10\text{ ms}$ while concluding that the maximum allowable transmission time is
  $T_s + \tau_a + \tau_s = 30\text{ ms}$ (which requires $\tau_s + \tau_a = 20\text{ ms}$, or
  $\tau_a = 0$), and gives a radio-link budget of $15\text{ ms}$ for $T_A < 15\text{ ms}$ and
  $\tau_d = 0$ (which requires $T_B \le 15\text{ ms}$ for $T_A + \tau_d + T_B < 30\text{ ms}$);
  `section61_latency_budget` formalizes these exact repaired hypotheses.
- In Section VI-A, eq. (34) writes $\Pr[T > W] = \int_0^{\infty} \frac{t}{W} p(t)\,\mathrm{d}t =
  \frac{\mathbb{E}[T]}{W}$ for an unsynchronized uniform TWI offset $\omega \in [0, W)$; the
  window-crossing event is $\omega + T > W$ rather than $T > W$, and for $T = t \ge 0$ the
  conditional crossing probability is $\min\{1, t / W\}$ rather than $t / W$, giving
  $\Pr[\omega + T > W] = \mathbb{E}[\min\{1, T / W\}] \le \mathbb{E}[T] / W$ in general
  (`unsyncTwiCrossing_prob_eq_integral`, `unsyncTwiCrossing_prob_le_div`) and equality
  $\mathbb{E}[T] / W$ under the additional condition $T \le W$ almost surely
  (`unsyncTwiCrossing_prob_eq_div`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2401_08258

/-! ### Private Measurability and Fubini Helpers -/

private lemma measurable_intCeil : Measurable (Int.ceil : ℝ → ℤ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have hset : (Int.ceil : ℝ → ℤ) ⁻¹' {n} = Set.Ioc ((n : ℝ) - 1) (n : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro rfl
      exact ⟨by linarith [Int.ceil_lt_add_one x], Int.le_ceil x⟩
    · rintro ⟨h1, h2⟩
      exact Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  rw [hset]
  exact measurableSet_Ioc

private lemma measurable_shiftedTwiTimestamp_uncurry (W : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ shiftedTwiTimestamp W p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ shiftedTwiTimestamp W p.1 p.2) =
      fun p : ℝ × ℝ ↦ ⌈(p.2 - p.1) / W⌉ :=
    funext fun p ↦ shiftedTwiTimestamp_apply W p.1 p.2
  rw [heq]
  exact measurable_intCeil.comp (((continuous_snd.sub continuous_fst).div_const W).measurable)

private lemma measureReal_uniform_prod_eq_integral {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a < b) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a b) P)
    {Z : Ω → α} (hZ : Measurable Z) (hωZ : IndepFun ω Z P)
    {S : Set (α × ℝ)} (hS : MeasurableSet S)
    (f : α → ℝ) (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_eq : ∀ z, (TauCeti.Probability.uniformMeasure a b).real (Prod.mk z ⁻¹' S) = f z) :
    P.real {η | (Z η, ω η) ∈ S} = ∫ η, f (Z η) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hZω : IndepFun Z ω P := hωZ.symm
  have hmap : P.map (fun η ↦ (Z η, ω η)) =
      (P.map Z).prod (TauCeti.Probability.uniformMeasure a b) := by
    rw [hZω.map_prod_eq_prod_map_map hZ.aemeasurable hω.aemeasurable, hω.map_eq]
  have hpre : {η | (Z η, ω η) ∈ S} = (fun η ↦ (Z η, ω η)) ⁻¹' S := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hZ.aemeasurable.prodMk hω.aemeasurable) hS,
    hmap, Measure.prod_apply hS]
  have hslice : ∀ z : α,
      TauCeti.Probability.uniformMeasure a b (Prod.mk z ⁻¹' S) = ENNReal.ofReal (f z) := by
    intro z
    rw [← hf_eq z, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hslice]
  have hint : ∫ z, f z ∂(P.map Z) = (∫⁻ z, ENNReal.ofReal (f z) ∂(P.map Z)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable
  rw [← hint, integral_map hZ.aemeasurable hf_meas.aestronglyMeasurable]

/-! ### Section 5: Discrete Two-Rate Exact Analysis -/

/-- Equiprobable product probability measure on `Fin N → Bool` modeling `N` independent two-rate
transmitters (`true` for high rate, `false` for low rate). -/
@[expose] noncomputable def twoRateMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))

/-- Definitional unfolding of `twoRateMeasure`. -/
theorem twoRateMeasure_def (N : ℕ) :
    twoRateMeasure N =
      Measure.pi (fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  rfl

/-- Transmission time in the two-rate model: high rate (`true`) takes `T₀` and low rate (`false`)
takes `2 * T₀`. -/
@[expose] def twoRateTxTime (T₀ : ℝ) (b : Bool) : ℝ :=
  if b then T₀ else 2 * T₀

/-- Definitional unfolding of `twoRateTxTime`. -/
theorem twoRateTxTime_def (T₀ : ℝ) (b : Bool) :
    twoRateTxTime T₀ b = if b then T₀ else 2 * T₀ :=
  rfl

/-- Evaluation lemma for `twoRateTxTime`. -/
@[simp, grind =]
theorem twoRateTxTime_apply (T₀ : ℝ) (b : Bool) :
    twoRateTxTime T₀ b = if b then T₀ else 2 * T₀ :=
  rfl

/-- Cumulative reception time `twoRateTxTime T₀ (s i) + (i : ℝ) * τ` of event `i` in the
`N`-event discrete two-rate chain with high-rate transmission time `T₀`, constant inter-event
action time `τ`, and state sequence `s : Fin N → Bool`. -/
@[expose] def twoRateArrival (T₀ τ : ℝ) (N : ℕ) (s : Fin N → Bool) (i : Fin N) : ℝ :=
  twoRateTxTime T₀ (s i) + (i : ℝ) * τ

/-- Definitional unfolding of `twoRateArrival`. -/
theorem twoRateArrival_def (T₀ τ : ℝ) (N : ℕ) (s : Fin N → Bool) (i : Fin N) :
    twoRateArrival T₀ τ N s i = twoRateTxTime T₀ (s i) + (i : ℝ) * τ :=
  rfl

/-- Evaluation lemma for `twoRateArrival`. -/
@[simp, grind =]
theorem twoRateArrival_apply (T₀ τ : ℝ) (N : ℕ) (s : Fin N → Bool) (i : Fin N) :
    twoRateArrival T₀ τ N s i = twoRateTxTime T₀ (s i) + (i : ℝ) * τ :=
  rfl

private lemma twoRateArrival_adj_le_iff {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀)
    {N : ℕ} (s : Fin N → Bool) (k : Fin (N - 1)) :
    twoRateArrival T₀ τ N s ⟨k, by omega⟩ ≤ twoRateArrival T₀ τ N s ⟨k + 1, by omega⟩ ↔
      ¬ (s ⟨k, by omega⟩ = false ∧ s ⟨k + 1, by omega⟩ = true) := by
  simp only [twoRateArrival_apply, twoRateTxTime_apply]
  cases s ⟨k, by omega⟩ <;> cases s ⟨k + 1, by omega⟩ <;> constructor <;> intro h
  · rintro ⟨-, h2⟩
    cases h2
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] at h
    linarith
  · exact False.elim (h ⟨rfl, rfl⟩)
  · rintro ⟨h1, -⟩
    cases h1
  · simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
    linarith
  · rintro ⟨h1, -⟩
    cases h1
  · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
    linarith

private lemma uniformBool_isProbabilityMeasure :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma twoRateMeasure_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (twoRateMeasure N) := by
  have hμProb := uniformBool_isProbabilityMeasure
  rw [twoRateMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma twoRateMeasure_singleton {N : ℕ} (s₀ : Fin N → Bool) :
    twoRateMeasure N {s₀} = ((2 : ℝ≥0∞)⁻¹) ^ N := by
  have hμProb := uniformBool_isProbabilityMeasure
  have hpi : ({s₀} : Set (Fin N → Bool)) = Set.pi Set.univ (fun i ↦ ({s₀ i} : Set Bool)) := by
    ext s
    simp [Set.mem_pi, funext_iff]
  rw [twoRateMeasure_def, hpi, Measure.pi_pi]
  have hfac : ∀ i : Fin N,
      Measure.uniformOfFinset (Finset.univ : Finset Bool) ({s₀ i} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
    intro i
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    rfl
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma twoRateMeasure_real_setOf {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    (twoRateMeasure N).real {s | P s} = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N := by
  have hunion : {s : Fin N → Bool | P s} =
      ⋃ s₀ ∈ Finset.univ.filter P, ({s₀} : Set (Fin N → Bool)) := by
    ext s
    simp
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ.filter P : Set (Fin N → Bool))
        (fun s₀ ↦ ({s₀} : Set (Fin N → Bool))) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  rw [Measure.real, hunion,
    measure_biUnion_finset hdisj (fun s₀ _ ↦ measurableSet_singleton s₀)]
  simp_rw [twoRateMeasure_singleton]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_eq_mul_inv, inv_pow]

/-- For `0 ≤ τ < T₀` and any adjacent index `k : Fin (N - 1)`, the pairwise probability of no
zero-window causality violation between events `k` and `k + 1` in the equiprobable two-rate
chain equals `3 / 4`. -/
theorem twoRate_pairwise_prob (N : ℕ) {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀)
    (k : Fin (N - 1)) :
    (twoRateMeasure N).real
        {s | twoRateArrival T₀ τ N s ⟨k, by omega⟩ ≤
          twoRateArrival T₀ τ N s ⟨k + 1, by omega⟩} =
      3 / 4 := by
  have hProb : IsProbabilityMeasure (twoRateMeasure N) := twoRateMeasure_isProbabilityMeasure N
  let i₀ : Fin N := ⟨k, by omega⟩
  let i₁ : Fin N := ⟨k + 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hset :
      {s | twoRateArrival T₀ τ N s i₀ ≤ twoRateArrival T₀ τ N s i₁} =
        ({s : Fin N → Bool | s i₀ = false ∧ s i₁ = true})ᶜ := by
    ext s
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact twoRateArrival_adj_le_iff hτ hT₀ s k
  let t : Fin N → Set Bool :=
    fun i ↦ if i = i₀ then {false} else if i = i₁ then {true} else Set.univ
  have hpi : {s : Fin N → Bool | s i₀ = false ∧ s i₁ = true} = Set.pi Set.univ t := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    constructor
    · rintro ⟨h0, h1⟩ i
      split_ifs with ha hb
      · subst ha
        exact h0
      · subst hb
        exact h1
      · trivial
    · intro h
      have h0 := h i₀
      have h1 := h i₁
      simp only [↓reduceIte, Set.mem_singleton_iff] at h0
      simp only [hi₀₁.symm, ↓reduceIte, Set.mem_singleton_iff] at h1
      exact ⟨h0, h1⟩
  have hmeas_bad : MeasurableSet {s : Fin N → Bool | s i₀ = false ∧ s i₁ = true} := by
    rw [hpi]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    dsimp [t]
    split_ifs <;> simp
  let μ : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  have hμProb := uniformBool_isProbabilityMeasure
  rw [hset, measureReal_compl hmeas_bad, probReal_univ, Measure.real, hpi,
    twoRateMeasure_def, Measure.pi_pi]
  have hprod1 : (∏ i : Fin N, μ (t i)) = μ (t i₀) * ∏ i ∈ Finset.univ.erase i₀, μ (t i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ μ (t i)) (Finset.mem_univ i₀)).symm
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
  have hprod2 : (∏ i ∈ Finset.univ.erase i₀, μ (t i)) =
      μ (t i₁) * ∏ i ∈ (Finset.univ.erase i₀).erase i₁, μ (t i) :=
    (Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ μ (t i)) hi₁_mem).symm
  have hprod_rest : (∏ i ∈ (Finset.univ.erase i₀).erase i₁, μ (t i)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hj_eq : t j = Set.univ := by
      simp only [t, hj.2, ↓reduceIte, hj.1]
    rw [hj_eq, measure_univ]
  have hti₀ : μ (t i₀) = (2 : ℝ≥0∞)⁻¹ := by
    have hEq : t i₀ = ({false} : Set Bool) := by simp [t]
    rw [hEq, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    rfl
  have hti₁ : μ (t i₁) = (2 : ℝ≥0∞)⁻¹ := by
    have hEq : t i₁ = ({true} : Set Bool) := by simp [t, hi₀₁.symm]
    rw [hEq, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
    rfl
  change 1 - (∏ i : Fin N, μ (t i)).toReal = 3 / 4
  rw [hprod1, hprod2, hprod_rest, mul_one, hti₀, hti₁]
  norm_num

/-- In the discrete two-rate model with `0 ≤ τ < T₀`, a rate sequence `s : Fin N → Bool` avoids
zero-window causality violations if and only if no low-rate event (`false`) precedes a high-rate
event (`true`). -/
theorem twoRate_noViolation_iff (N : ℕ) {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀)
    (s : Fin N → Bool) :
    noCausalityViolationZeroWindow N (twoRateArrival T₀ τ N s) ↔
      ∀ i j : Fin N, i < j → ¬ (s i = false ∧ s j = true) := by
  rw [noCausalityViolationZeroWindow_iff_succ]
  simp_rw [twoRateArrival_adj_le_iff hτ hT₀ s]
  constructor
  · intro hadj i j hij ⟨hi, hj⟩
    have hpropag : ∀ m : ℕ, (hm : m < N) → i.1 ≤ m → s ⟨m, hm⟩ = false := by
      intro m
      induction m with
      | zero =>
        intro hm him
        have hi0 : i.1 = 0 := Nat.le_zero.mp him
        have hi_eq : (⟨0, hm⟩ : Fin N) = i := Fin.ext hi0.symm
        rw [hi_eq]
        exact hi
      | succ m ih =>
        intro hm him
        rcases eq_or_lt_of_le him with h_eq | h_lt
        · have hi_eq : (⟨m + 1, hm⟩ : Fin N) = i := Fin.ext h_eq.symm
          rw [hi_eq]
          exact hi
        · have hm_prev : s ⟨m, by omega⟩ = false := ih (by omega) (Nat.lt_succ_iff.mp h_lt)
          have hnot := hadj ⟨m, by omega⟩
          cases hm_next : s ⟨m + 1, hm⟩
          · rfl
          · exact False.elim (hnot ⟨hm_prev, hm_next⟩)
    have hj_false := hpropag j.1 j.2 (le_of_lt hij)
    rw [Fin.eta] at hj_false
    exact Bool.false_ne_true (hj_false.symm.trans hj)
  · intro hall k
    exact hall ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))

private lemma card_fin_lt_eq {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ i.1 < m)).card = m := by
  rw [← Fintype.card_coe (Finset.univ.filter fun i : Fin N ↦ i.1 < m)]
  have e : Fin m ≃ ↥(Finset.univ.filter fun i : Fin N ↦ i.1 < m) :=
    { toFun := fun k ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun k ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  rw [Fintype.card_congr e.symm, Fintype.card_fin]

private def twoRateMonotoneEquiv (N : ℕ) :
    Fin (N + 1) ≃ {s : Fin N → Bool // ∀ i j : Fin N, i < j → ¬ (s i = false ∧ s j = true)} where
  toFun m :=
    ⟨fun i ↦ decide (i.1 < m.1), by
      intro i j hij ⟨hi, hj⟩
      simp only [decide_eq_false_iff_not, not_lt] at hi
      exact absurd ((Fin.lt_def.mp hij).trans (of_decide_eq_true hj)) (not_lt.mpr hi)⟩
  invFun x :=
    ⟨(Finset.univ.filter (fun i : Fin N ↦ x.1 i = true)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N))⟩
  left_inv m := by
    ext
    simp [card_fin_lt_eq (Nat.lt_succ_iff.mp m.2)]
  right_inv x := by
    rcases x with ⟨s, hs⟩
    ext i
    let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ s j = true)
    cases hsi : s i
    · have hsub : S ⊆ Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with hij | hij
        · have heq : i = j := Fin.ext hij
          rw [heq, hj] at hsi
          exact Bool.false_ne_true hsi.symm
        · exact hs i j (Fin.mk_lt_mk.mpr hij) ⟨hsi, hj⟩
      have hcard : S.card ≤ i.1 :=
        (Finset.card_le_card hsub).trans_eq (card_fin_lt_eq (le_of_lt i.2))
      simp [S, not_lt.mpr hcard, hsi]
    · have hsub : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1 + 1) ⊆ S := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hjle : j.1 ≤ i.1 := Nat.lt_succ_iff.mp hj
        rcases eq_or_lt_of_le hjle with hji | hji
        · have heq : j = i := Fin.ext hji
          rw [heq]
          exact hsi
        · cases hsj : s j
          · exact False.elim (hs j i (Fin.mk_lt_mk.mpr hji) ⟨hsj, hsi⟩)
          · rfl
      have hcard : i.1 + 1 ≤ S.card :=
        (card_fin_lt_eq i.2).symm.trans_le (Finset.card_le_card hsub)
      simp [S, Nat.lt_of_succ_le hcard, hsi]

/-- Exact probability `(N + 1) / 2^N` of avoiding zero-window causality violations across `N`
equiprobable two-rate transmissions when `0 ≤ τ < T₀`. -/
theorem twoRate_exact_prob (N : ℕ) {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀) :
    (twoRateMeasure N).real {s | noCausalityViolationZeroWindow N (twoRateArrival T₀ τ N s)} =
      (N + 1 : ℝ) / (2 : ℝ) ^ N := by
  let P : (Fin N → Bool) → Prop := fun s ↦ ∀ i j : Fin N, i < j → ¬ (s i = false ∧ s j = true)
  have hset : {s | noCausalityViolationZeroWindow N (twoRateArrival T₀ τ N s)} = {s | P s} := by
    ext s
    exact twoRate_noViolation_iff N hτ hT₀ s
  rw [hset, twoRateMeasure_real_setOf P]
  have e : ↥(Finset.univ.filter P) ≃ {s : Fin N → Bool // P s} :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter P).card = N + 1 := by
    rw [← Fintype.card_coe, Fintype.card_congr (e.trans (twoRateMonotoneEquiv N).symm),
      Fintype.card_fin]
  rw [hcard]
  push_cast
  rfl

/-- Product upper bound `(3 / 4) ^ (N - 1)` on the probability of correct causal ordering in the
`N`-event discrete two-rate model for `0 ≤ τ < T₀`. -/
theorem twoRate_theorem1_upperBound (N : ℕ) {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀) :
    (∏ k : Fin (N - 1),
        (twoRateMeasure N).real
          {s | twoRateArrival T₀ τ N s ⟨k, by omega⟩ ≤
            twoRateArrival T₀ τ N s ⟨k + 1, by omega⟩}) =
      (3 / 4 : ℝ) ^ (N - 1) := by
  simp_rw [twoRate_pairwise_prob N hτ hT₀]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Discrete two-rate verification of the zero-window product upper bound: for `0 ≤ τ < T₀`,
the exact non-violation probability `(N + 1) / 2 ^ N` is bounded above by `(3 / 4) ^ (N - 1)`. -/
theorem twoRate_exact_le_upperBound (N : ℕ) {T₀ τ : ℝ} (hτ : 0 ≤ τ) (hT₀ : τ < T₀) :
    (N + 1 : ℝ) / (2 : ℝ) ^ N ≤ (3 / 4 : ℝ) ^ (N - 1) := by
  have hProb := twoRateMeasure_isProbabilityMeasure N
  have hμProb := uniformBool_isProbabilityMeasure
  have hind : iIndepFun (fun i (s : Fin N → Bool) ↦ twoRateArrival T₀ τ N s i)
      (twoRateMeasure N) := by
    have hpi : iIndepFun (fun (i : Fin N) (s : Fin N → Bool) ↦ s i)
        (Measure.pi fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    rw [← twoRateMeasure_def] at hpi
    have heq : (fun (i : Fin N) (s : Fin N → Bool) ↦ twoRateArrival T₀ τ N s i) =
        fun (i : Fin N) ↦ (fun b : Bool ↦ twoRateTxTime T₀ b + (i : ℝ) * τ) ∘
          fun s : Fin N → Bool ↦ s i := by
      ext i s
      simp [twoRateArrival_apply]
    rw [heq]
    exact hpi.comp (fun (i : Fin N) (b : Bool) ↦ twoRateTxTime T₀ b + (i : ℝ) * τ)
      (fun _ ↦ Measurable.of_discrete)
  have htm : ∀ i : Fin N,
      AEMeasurable (fun s : Fin N → Bool ↦ twoRateArrival T₀ τ N s i) (twoRateMeasure N) :=
    fun _ ↦ AEMeasurable.of_discrete
  have hbound := theorem1_zeroWindow_prod_bound htm hind
  rw [twoRate_exact_prob N hτ hT₀, twoRate_theorem1_upperBound N hτ hT₀] at hbound
  exact hbound

/-- Ratio `(3 / 4) ^ (N - 1) / ((N + 1) / 2 ^ N)` between the product upper bound and the exact
zero-window correct-ordering probability in the discrete two-rate model. -/
@[expose] noncomputable def twoRateLoosenessRatio (N : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (N - 1) / ((N + 1 : ℝ) / (2 : ℝ) ^ N)

/-- Definitional unfolding of `twoRateLoosenessRatio`. -/
theorem twoRateLoosenessRatio_def (N : ℕ) :
    twoRateLoosenessRatio N = (3 / 4 : ℝ) ^ (N - 1) / ((N + 1 : ℝ) / (2 : ℝ) ^ N) :=
  rfl

/-- Evaluation lemma for `twoRateLoosenessRatio`. -/
@[simp, grind =]
theorem twoRateLoosenessRatio_apply (N : ℕ) :
    twoRateLoosenessRatio N = (3 / 4 : ℝ) ^ (N - 1) / ((N + 1 : ℝ) / (2 : ℝ) ^ N) :=
  rfl

/-- Simplified algebraic form `(3 / 2) ^ (N - 1) * (2 / (N + 1))` of `twoRateLoosenessRatio N` for
`N ≥ 1`. -/
theorem twoRateLoosenessRatio_eq {N : ℕ} (hN : 1 ≤ N) :
    twoRateLoosenessRatio N = (3 / 2 : ℝ) ^ (N - 1) * (2 / (N + 1 : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [twoRateLoosenessRatio_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h4 : (3 / 4 : ℝ) ^ m = (3 / 2 : ℝ) ^ m / (2 : ℝ) ^ m := by
    rw [div_pow, div_pow, div_div, ← mul_pow]
    norm_num
  rw [h4, pow_succ]
  field_simp

/-- The looseness ratio `twoRateLoosenessRatio N` is strictly increasing for `N ≥ 2`. -/
theorem twoRateLoosenessRatio_strictMono {N : ℕ} (hN : 2 ≤ N) :
    twoRateLoosenessRatio N < twoRateLoosenessRatio (N + 1) := by
  rw [twoRateLoosenessRatio_eq (by omega : 1 ≤ N),
    twoRateLoosenessRatio_eq (by omega : 1 ≤ N + 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hpow : (0 : ℝ) < (3 / 2 : ℝ) ^ (m + 1) := pow_pos (by norm_num) _
  have hpow_succ : (3 / 2 : ℝ) ^ (m + 2) = (3 / 2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) := by
    rw [pow_succ]
  rw [hpow_succ, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hpow
  have hring : (3 / 2 : ℝ) * (2 / ((m : ℝ) + 2 + 1 + 1)) = 3 / ((m : ℝ) + 2 + 1 + 1) := by
    ring
  rw [hring, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ### Section 5: Exponential / i.i.d. TWI Shift-Invariance -/

private lemma measureReal_shiftedTwiTimestamp_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) t₁ ≤ shiftedTwiTimestamp W (ω η) t₂} =
      1 - min 1 (max 0 (t₁ - t₂) / W) := by
  have hProb : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hs : MeasurableSet {x : ℝ | shiftedTwiTimestamp W x t₂ < shiftedTwiTimestamp W x t₁} :=
    measurableSet_shiftedTwiTimestamp_lt hW t₂ t₁
  have hcompl : {x : ℝ | shiftedTwiTimestamp W x t₁ ≤ shiftedTwiTimestamp W x t₂} =
      {x : ℝ | shiftedTwiTimestamp W x t₂ < shiftedTwiTimestamp W x t₁}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have hcompl_meas :
      MeasurableSet {x : ℝ | shiftedTwiTimestamp W x t₁ ≤ shiftedTwiTimestamp W x t₂} := by
    rw [hcompl]
    exact hs.compl
  rw [hω.measureReal_eq hcompl_meas, hcompl, measureReal_compl hs, Measure.real, measure_univ,
    ENNReal.toReal_one, ← hω.measureReal_eq hs, measureReal_shiftedTwiTimestamp_gt_eq hW a hω t₁ t₂]

private lemma iidChainPairwiseTwi_prob_eq_integral {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {T : Fin N → Ω → ℝ} {μ : Measure ℝ}
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) μ P)
    (hTind : iIndepFun T P) (hωT : IndepFun ω (fun η i ↦ T i η) P)
    (τ : ℝ) (k : Fin (N - 1)) :
    P.real
        {η | shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} =
      ∫ p : ℝ × ℝ, (1 - min 1 (max 0 (p.1 - (p.2 + τ)) / W)) ∂(μ.prod μ) := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let i₀ : Fin N := ⟨k, by omega⟩
  let i₁ : Fin N := ⟨k + 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hμProb : IsProbabilityMeasure μ := (hTlaw i₀).isProbabilityMeasure_iff.mp inferInstance
  let Z : Ω → ℝ × ℝ := fun η ↦ (T i₀ η, T i₁ η)
  have hZm : Measurable Z := (hTm i₀).prodMk (hTm i₁)
  have hZlaw : HasLaw Z (μ.prod μ) P :=
    (hTind.indepFun hi₀₁).hasLaw_prod (hTlaw i₀) (hTlaw i₁)
  have hωZ : IndepFun ω Z P := by
    have hproj : Measurable fun f : Fin N → ℝ ↦ (f i₀, f i₁) :=
      (measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)
    exact hωT.comp measurable_id hproj
  let c : ℝ := (k : ℝ) * τ
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {q | shiftedTwiTimestamp W q.2 (q.1.1 + c) ≤ shiftedTwiTimestamp W q.2 (q.1.2 + τ + c)}
  have hS : MeasurableSet S := by
    have hm₁ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ shiftedTwiTimestamp W q.2 (q.1.1 + c) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).add measurable_const))
    have hm₂ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ shiftedTwiTimestamp W q.2 (q.1.2 + τ + c) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk
          (((measurable_snd.comp measurable_fst).add measurable_const).add measurable_const))
    exact measurableSet_le hm₁ hm₂
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 - min 1 (max 0 (p.1 - (p.2 + τ)) / W)
  have hf_meas : Measurable f :=
    measurable_const.sub
      (measurable_const.min
        ((measurable_const.max (measurable_fst.sub (measurable_snd.add measurable_const))).div_const
          W))
  have hf_nonneg : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p ↦ sub_nonneg.mpr (min_le_left 1 _)
  have hId : HasLaw id (TauCeti.Probability.uniformMeasure a (a + W))
      (TauCeti.Probability.uniformMeasure a (a + W)) :=
    HasLaw.id
  have hf_eq : ∀ p : ℝ × ℝ,
      (TauCeti.Probability.uniformMeasure a (a + W)).real (Prod.mk p ⁻¹' S) = f p := by
    intro p
    have hpre : Prod.mk p ⁻¹' S =
        {w : ℝ | shiftedTwiTimestamp W w (p.1 + c) ≤ shiftedTwiTimestamp W w (p.2 + τ + c)} :=
      rfl
    have hshift := measureReal_shiftedTwiTimestamp_le_add_const hW a hId p.1 (p.2 + τ) c
    have hle := measureReal_shiftedTwiTimestamp_le_eq hW a hId p.1 (p.2 + τ)
    simp only [id_eq] at hshift hle
    rw [hpre, hshift, hle]
  have hset_eq :
      {η | shiftedTwiTimestamp W (ω η) (T i₀ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T i₁ η + ((k : ℝ) + 1) * τ)} =
        {η | (Z η, ω η) ∈ S} := by
    ext η
    simp only [Set.mem_ofPred_eq, S, Z, c]
    have hring : T i₁ η + ((k : ℝ) + 1) * τ = T i₁ η + τ + (k : ℝ) * τ := by ring
    rw [hring]
  rw [hset_eq,
    measureReal_uniform_prod_eq_integral (by linarith : a < a + W) hω hZm hωZ hS f hf_meas
      hf_nonneg hf_eq,
    ← integral_map hZm.aemeasurable hf_meas.aestronglyMeasurable, hZlaw.map_eq]

/-- For i.i.d. transmission times `T : Fin N → Ω → ℝ` independent of a uniform TWI offset `ω` of
duration `W > 0`, the adjacent TWI causal-ordering probability is shift-invariant across all
indices `k₁, k₂ : Fin (N - 1)`. -/
theorem iidChainPairwiseTwi_prob_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {T : Fin N → Ω → ℝ} {μ : Measure ℝ}
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) μ P)
    (hTind : iIndepFun T P) (hωT : IndepFun ω (fun η i ↦ T i η) P)
    (τ : ℝ) (k₁ k₂ : Fin (N - 1)) :
    P.real
        {η | shiftedTwiTimestamp W (ω η) (T ⟨k₁, by omega⟩ η + (k₁ : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k₁ + 1, by omega⟩ η + ((k₁ : ℝ) + 1) * τ)} =
      P.real
        {η | shiftedTwiTimestamp W (ω η) (T ⟨k₂, by omega⟩ η + (k₂ : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k₂ + 1, by omega⟩ η + ((k₂ : ℝ) + 1) * τ)} := by
  rw [iidChainPairwiseTwi_prob_eq_integral hW a hω hTm hTlaw hTind hωT τ k₁,
    iidChainPairwiseTwi_prob_eq_integral hW a hω hTm hTlaw hTind hωT τ k₂]

/-- For `N ≥ 2` and i.i.d. transmission times `T : Fin N → Ω → ℝ` independent of a uniform TWI
offset `ω` of duration `W > 0`, the joint probability of correct TWI causal ordering across all
`N - 1` adjacent pairs is bounded above by the pairwise (`N = 2`) probability at index `0`. -/
theorem iidChainTwi_le_pairwise {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {T : Fin N → Ω → ℝ} {μ : Measure ℝ}
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) μ P)
    (hTind : iIndepFun T P) (hωT : IndepFun ω (fun η i ↦ T i η) P)
    (τ : ℝ) :
    P.real
        {η | ∀ k : Fin (N - 1),
          shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
            shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} ≤
      P.real
        {η | shiftedTwiTimestamp W (ω η) (T ⟨0, by omega⟩ η + (0 : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨1, by omega⟩ η + ((0 : ℝ) + 1) * τ)} := by
  let t : Fin N → Ω → ℝ := fun i η ↦ T i η + (i : ℝ) * τ
  have htm : ∀ i, AEMeasurable (t i) P := fun i ↦ (hTm i).aemeasurable.add_const _
  have ht_eq : ∀ (k : Fin (N - 1)) (η : Ω),
      (shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)) =
      (shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
        shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)) := by
    intro k η
    simp only [t, Nat.cast_add, Nat.cast_one]
  let P_max : ℝ :=
    P.real
      {η | shiftedTwiTimestamp W (ω η) (T ⟨0, by omega⟩ η + (0 : ℝ) * τ) ≤
        shiftedTwiTimestamp W (ω η) (T ⟨1, by omega⟩ η + ((0 : ℝ) + 1) * τ)}
  have hmax : ∀ k : Fin (N - 1),
      P.real
          {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} ≤
        P_max := by
    intro k
    have hset :
        {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} =
        {η | shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} := by
      ext η
      simp only [Set.mem_ofPred_eq, ht_eq k η]
    have hp := iidChainPairwiseTwi_prob_eq hW a hω hTm hTlaw hTind hωT τ k ⟨0, by omega⟩
    dsimp only at hp
    simp only [Nat.cast_zero] at hp
    rw [hset]
    exact hp.le
  have hbound := theorem2_twi_max_bound hN W P_max htm hω.aemeasurable hmax
  have hset_all :
      {η | ∀ k : Fin (N - 1),
        shiftedTwiTimestamp W (ω η) (T ⟨k, by omega⟩ η + (k : ℝ) * τ) ≤
          shiftedTwiTimestamp W (ω η) (T ⟨k + 1, by omega⟩ η + ((k : ℝ) + 1) * τ)} =
      {η | ∀ k : Fin (N - 1),
        shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} := by
    ext η
    simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun k ↦ eq_iff_iff.mp (ht_eq k η).symm
  rw [hset_all]
  exact hbound

/-! ### Section 6.1: Communication Latency Requirements and Repaired Eq. (34) -/

/-- For an unsynchronized uniform TWI offset `ω` on `(0, W]` (`W > 0`) and an independent
almost everywhere nonnegative transmission time `T`, the probability that the arrival `ω + T`
crosses the window boundary `W` equals `∫ η, min 1 (T η / W) ∂P`. -/
theorem unsyncTwiCrossing_prob_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) {ω T : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure 0 W) P)
    (hTm : AEMeasurable T P) (hTnn : 0 ≤ᵐ[P] T) (hTω : IndepFun T ω P) :
    P.real {η | W < ω η + T η} = ∫ η, min 1 (T η / W) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 W) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hW
  let T' : Ω → ℝ := fun η ↦ max 0 (hTm.mk T η)
  have hT'm : Measurable T' := measurable_const.max hTm.measurable_mk
  have hT'_ae : T' =ᵐ[P] T := by
    filter_upwards [hTm.ae_eq_mk, hTnn] with η hmk hnn
    have hnn' : (0 : ℝ) ≤ T η := hnn
    simp only [T', ← hmk, max_eq_right hnn']
  have hωT' : IndepFun ω T' P := (hTω.congr hT'_ae.symm Filter.EventuallyEq.rfl).symm
  let S : Set (ℝ × ℝ) := {q | W < q.2 + q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
  let f : ℝ → ℝ := fun t ↦ min 1 (max 0 (t / W))
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.max (measurable_id.div_const W))
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t ↦ le_min zero_le_one (le_max_left 0 _)
  have hf_eq : ∀ t : ℝ,
      (TauCeti.Probability.uniformMeasure 0 W).real (Prod.mk t ⁻¹' S) = f t := by
    intro t
    have hpre : Prod.mk t ⁻¹' S = (Set.Iic (W - t))ᶜ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le, S]
      constructor <;> intro h <;> linarith
    rw [hpre, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure hW (W - t)]
    dsimp [f]
    rcases le_or_gt t 0 with ht0 | ht0
    · have h1 : ¬ (W - t ≤ 0) := by linarith
      have h2 : W ≤ W - t := by linarith
      rw [ite_eq_right h1, ite_eq_left h2, sub_self,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg ht0 hW.le), min_eq_right zero_le_one]
    · rcases le_or_gt W t with hWt | htW
      · have h1 : W - t ≤ 0 := by linarith
        rw [ite_eq_left h1, sub_zero, max_eq_right (div_nonneg ht0.le hW.le),
          min_eq_left ((one_le_div hW).mpr hWt)]
      · have h1 : ¬ (W - t ≤ 0) := by linarith
        have h2 : ¬ (W ≤ W - t) := by linarith
        rw [ite_eq_right h1, ite_eq_right h2, max_eq_right (div_nonneg ht0.le hW.le),
          min_eq_right ((div_le_one hW).mpr htW.le)]
        field_simp
        ring
  have hset_ae : {η | W < ω η + T η} =ᵐ[P] {η | (T' η, ω η) ∈ S} := by
    filter_upwards [hT'_ae] with η hη
    change W < ω η + T η ↔ W < ω η + T' η
    rw [hη]
  have hint_ae : (fun η ↦ f (T' η)) =ᵐ[P] fun η ↦ min 1 (T η / W) := by
    filter_upwards [hT'_ae, hTnn] with η hη hnn
    have hnn' : (0 : ℝ) ≤ T η := hnn
    simp only [f, hη, max_eq_right (div_nonneg hnn' hW.le)]
  rw [measureReal_congr hset_ae,
    measureReal_uniform_prod_eq_integral hW hω hT'm hωT' hS f hf_meas hf_nonneg hf_eq,
    integral_congr_ae hint_ae]

/-- Expected-value upper bound `P.real {η | W < ω η + T η} ≤ (∫ η, T η ∂P) / W` for an
unsynchronized uniform TWI offset `ω` on `(0, W]` (`W > 0`) and an integrable almost everywhere
nonnegative transmission time `T`. -/
theorem unsyncTwiCrossing_prob_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) {ω T : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure 0 W) P)
    (hTint : Integrable T P) (hTnn : 0 ≤ᵐ[P] T) (hTω : IndepFun T ω P) :
    P.real {η | W < ω η + T η} ≤ (∫ η, T η ∂P) / W := by
  rw [unsyncTwiCrossing_prob_eq_integral hW hω hTint.aemeasurable hTnn hTω, ← integral_div]
  have hdiv_int : Integrable (fun η ↦ T η / W) P := hTint.div_const W
  have hmin_aem : AEMeasurable (fun η ↦ min 1 (T η / W)) P :=
    (measurable_const.min (measurable_id.div_const W)).comp_aemeasurable hTint.aemeasurable
  have hmin_int : Integrable (fun η ↦ min 1 (T η / W)) P := by
    refine hdiv_int.mono hmin_aem.aestronglyMeasurable ?_
    filter_upwards [hTnn] with η hnn
    have hnn' : (0 : ℝ) ≤ T η := hnn
    have hnonneg : 0 ≤ min 1 (T η / W) := le_min zero_le_one (div_nonneg hnn' hW.le)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (div_nonneg hnn' hW.le)]
    exact min_le_right 1 (T η / W)
  exact integral_mono_ae hmin_int hdiv_int (Filter.Eventually.of_forall fun η ↦ min_le_right 1 _)

/-- Exact expectation formula `P.real {η | W < ω η + T η} = (∫ η, T η ∂P) / W` when `0 ≤ T ≤ W`
almost surely and `T` is independent of the uniform TWI offset `ω` on `(0, W]`. -/
theorem unsyncTwiCrossing_prob_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) {ω T : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure 0 W) P)
    (hTint : Integrable T P) (hTnn : 0 ≤ᵐ[P] T) (hTle : T ≤ᵐ[P] fun _ ↦ W)
    (hTω : IndepFun T ω P) :
    P.real {η | W < ω η + T η} = (∫ η, T η ∂P) / W := by
  rw [unsyncTwiCrossing_prob_eq_integral hW hω hTint.aemeasurable hTnn hTω, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hTle] with η hle
  exact min_eq_right ((div_le_one hW).mpr hle)

/-- Digital transmission time latency budget: when `τ_s + τ_a = 20 ms`, `T_s = 10 ms`,
`T_A < 15 ms`, `τ_d = 0`, and `T_B ≤ 15 ms`, the total digital transmission time
`T_AB = T_A + τ_d + T_B` is strictly below the zero-violation threshold `T_s + τ_a + τ_s`. -/
theorem section61_latency_budget {τ_a τ_s T_s T_A τ_d T_B : ℝ}
    (hsum : τ_s + τ_a = 20 / 1000) (hTs : T_s = 10 / 1000) (hTA : T_A < 15 / 1000)
    (hτd : τ_d = 0) (hTB : T_B ≤ 15 / 1000) :
    digitalTransmissionTime T_A τ_d T_B < T_s + τ_a + τ_s := by
  simp only [digitalTransmissionTime_apply]
  linarith

/-! ### Appendix D: Pairwise Exponential-Tail Lower Bound -/

/-- Piecewise linear formula for the pairwise causality-violation probability under a uniform TWI
offset `ω` on `(a, a + W]` (`W > 0`): `0` when `t₁ ≤ τ + t₂`, `(t₁ - τ - t₂) / W` when
`τ + t₂ < t₁ ≤ τ + t₂ + W`, and `1` when `t₁ > τ + t₂ + W`. -/
theorem pairwiseCausalityViolation_piecewise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ τ : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) (τ + t₂) < shiftedTwiTimestamp W (ω η) t₁} =
      if t₁ ≤ τ + t₂ then 0 else if t₁ ≤ τ + t₂ + W then (t₁ - τ - t₂) / W else 1 := by
  rw [measureReal_shiftedTwiTimestamp_gt_eq hW a hω t₁ (τ + t₂)]
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), zero_div, min_eq_right zero_le_one]
  · have hpos : 0 ≤ t₁ - (τ + t₂) := by linarith
    have hle : (t₁ - (τ + t₂)) / W ≤ 1 := (div_le_one hW).mpr (by linarith)
    rw [max_eq_right hpos, min_eq_right hle]
    ring
  · have hge : 1 ≤ (t₁ - (τ + t₂)) / W := (one_le_div hW).mpr (by linarith)
    have hpos : 0 ≤ t₁ - (τ + t₂) := by linarith
    rw [max_eq_right hpos, min_eq_left hge]

private lemma tail_exp_product_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) {T₁ T₂ : Ω → ℝ}
    (hT₁m : Measurable T₁) (hT₂m : Measurable T₂) (hT₂nn : ∀ η, 0 ≤ T₂ η)
    (hT₁₂ : IndepFun T₁ T₂ P) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r)
    (htail : ∀ t₂ : ℝ, 0 ≤ t₂ → P.real {η | τ + t₂ + W < T₁ η} = Real.exp (-r * (τ + t₂ + W))) :
    P.real {η | τ + T₂ η + W < T₁ η} =
      Real.exp (-r * (τ + W)) * ∫ η, Real.exp (-r * T₂ η) ∂P := by
  have hT₂₁ : IndepFun T₂ T₁ P := hT₁₂.symm
  let U : Set (ℝ × ℝ) := {q | τ + q.1 + W < q.2}
  have hU : MeasurableSet U :=
    measurableSet_lt ((measurable_const.add measurable_fst).add measurable_const) measurable_snd
  have hmap : P.map (fun η ↦ (T₂ η, T₁ η)) = (P.map T₂).prod (P.map T₁) :=
    hT₂₁.map_prod_eq_prod_map_map hT₂m.aemeasurable hT₁m.aemeasurable
  have hpre : {η | τ + T₂ η + W < T₁ η} = (fun η ↦ (T₂ η, T₁ η)) ⁻¹' U := rfl
  have hmeas_prod :
      P {η | τ + T₂ η + W < T₁ η} =
        ∫⁻ η, (P.map T₁) (Prod.mk (T₂ η) ⁻¹' U) ∂P := by
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hT₂m.aemeasurable.prodMk hT₁m.aemeasurable) hU,
      hmap, Measure.prod_apply hU, lintegral_map (measurable_measure_prodMk_left hU) hT₂m]
  have hslice : ∀ η : Ω,
      (P.map T₁) (Prod.mk (T₂ η) ⁻¹' U) =
        ENNReal.ofReal (Real.exp (-r * (τ + T₂ η + W))) := by
    intro η
    have hIoi : Prod.mk (T₂ η) ⁻¹' U = Set.Ioi (τ + T₂ η + W) := rfl
    have hpre₁ : T₁ ⁻¹' Set.Ioi (τ + T₂ η + W) = {ω' | τ + T₂ η + W < T₁ ω'} := rfl
    rw [hIoi, Measure.map_apply hT₁m measurableSet_Ioi, hpre₁,
      ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      htail (T₂ η) (hT₂nn η)]
  have hf_meas : Measurable fun η ↦ Real.exp (-r * (τ + T₂ η + W)) :=
    Real.measurable_exp.comp
      (measurable_const.mul ((measurable_const.add hT₂m).add measurable_const))
  have hf_int : Integrable (fun η ↦ Real.exp (-r * (τ + T₂ η + W))) P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [hτ, hT₂nn η, hW, hr]
  have hint :
      ENNReal.ofReal (∫ η, Real.exp (-r * (τ + T₂ η + W)) ∂P) =
        ∫⁻ η, ENNReal.ofReal (Real.exp (-r * (τ + T₂ η + W))) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun η ↦ (Real.exp_pos _).le)
  rw [Measure.real, hmeas_prod]
  simp_rw [hslice]
  rw [← hint, ENNReal.toReal_ofReal (integral_nonneg fun η ↦ (Real.exp_pos _).le)]
  have hexp_split : ∀ η : Ω,
      Real.exp (-r * (τ + T₂ η + W)) = Real.exp (-r * (τ + W)) * Real.exp (-r * T₂ η) := by
    intro η
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp_split, integral_const_mul]

/-- Pairwise exponential-tail lower bound: for a uniform TWI offset `ω` on `(a, a + W]`
(`W > 0`), transmission times `T₁, T₂` with `T₂ ≥ 0` a.e., `(T₁, T₂)` independent of `ω`, `T₁`
independent of `T₂`, and exponential tail `P.real {η | τ + t₂ + W < T₁ η} =
exp (-r * (τ + t₂ + W))` for `t₂ ≥ 0`, the pairwise causality-violation probability is at least
`exp (-r * (τ + W)) * ∫ η, exp (-r * T₂ η) ∂P`. -/
theorem pairwiseCausalityViolation_expTail_lowerBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω T₁ T₂ : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    (hT₁m : AEMeasurable T₁ P) (hT₂m : AEMeasurable T₂ P) (hT₂nn : 0 ≤ᵐ[P] T₂)
    (hωT : IndepFun ω (fun η ↦ (T₁ η, T₂ η)) P) (hT₁₂ : IndepFun T₁ T₂ P)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r)
    (htail : ∀ t₂ : ℝ, 0 ≤ t₂ → P.real {η | τ + t₂ + W < T₁ η} = Real.exp (-r * (τ + t₂ + W))) :
    Real.exp (-r * (τ + W)) * ∫ η, Real.exp (-r * T₂ η) ∂P ≤
      P.real {η | shiftedTwiTimestamp W (ω η) (τ + T₂ η) < shiftedTwiTimestamp W (ω η) (T₁ η)} := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let T₁' : Ω → ℝ := hT₁m.mk T₁
  let T₂' : Ω → ℝ := fun η ↦ max 0 (hT₂m.mk T₂ η)
  have hT₁'m : Measurable T₁' := hT₁m.measurable_mk
  have hT₂'m : Measurable T₂' := measurable_const.max hT₂m.measurable_mk
  have hT₂'nn : ∀ η, 0 ≤ T₂' η := fun η ↦ le_max_left 0 _
  have hT₁'_ae : T₁' =ᵐ[P] T₁ := hT₁m.ae_eq_mk.symm
  have hT₂'_ae : T₂' =ᵐ[P] T₂ := by
    filter_upwards [hT₂m.ae_eq_mk, hT₂nn] with η hmk hnn
    have hnn' : (0 : ℝ) ≤ T₂ η := hnn
    simp only [T₂', ← hmk, max_eq_right hnn']
  have hT₁₂' : IndepFun T₁' T₂' P := hT₁₂.congr hT₁'_ae.symm hT₂'_ae.symm
  have hpair_ae : (fun η ↦ (T₁' η, T₂' η)) =ᵐ[P] fun η ↦ (T₁ η, T₂ η) := by
    filter_upwards [hT₁'_ae, hT₂'_ae] with η h1 h2
    exact Prod.ext h1 h2
  have hωT' : IndepFun ω (fun η ↦ (T₁' η, T₂' η)) P :=
    hωT.congr Filter.EventuallyEq.rfl hpair_ae.symm
  have htail' : ∀ t₂ : ℝ, 0 ≤ t₂ →
      P.real {η | τ + t₂ + W < T₁' η} = Real.exp (-r * (τ + t₂ + W)) := by
    intro t₂ ht₂
    have hset : {η | τ + t₂ + W < T₁' η} =ᵐ[P] {η | τ + t₂ + W < T₁ η} := by
      filter_upwards [hT₁'_ae] with η hη
      rw [hη]
    rw [measureReal_congr hset, htail t₂ ht₂]
  have htail_prod := tail_exp_product_eq hW hT₁'m hT₂'m hT₂'nn hT₁₂' hτ hr htail'
  have hint_eq : ∫ η, Real.exp (-r * T₂' η) ∂P = ∫ η, Real.exp (-r * T₂ η) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hT₂'_ae] with η hη
    rw [hη]
  rw [hint_eq] at htail_prod
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {q | shiftedTwiTimestamp W q.2 (τ + q.1.2) < shiftedTwiTimestamp W q.2 q.1.1}
  have hS : MeasurableSet S := by
    have hm₁ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ shiftedTwiTimestamp W q.2 (τ + q.1.2) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk (measurable_const.add (measurable_snd.comp measurable_fst)))
    have hm₂ : Measurable fun q : (ℝ × ℝ) × ℝ ↦ shiftedTwiTimestamp W q.2 q.1.1 :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact measurableSet_lt hm₁ hm₂
  let g : ℝ × ℝ → ℝ :=
    fun p ↦ if p.1 ≤ τ + p.2 then 0 else if p.1 ≤ τ + p.2 + W then (p.1 - τ - p.2) / W else 1
  have hg_meas : Measurable g := by
    have hs1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ τ + p.2} :=
      measurableSet_le measurable_fst (measurable_const.add measurable_snd)
    have hs2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ τ + p.2 + W} :=
      measurableSet_le measurable_fst ((measurable_const.add measurable_snd).add measurable_const)
    have hmid : Measurable fun p : ℝ × ℝ ↦ (p.1 - τ - p.2) / W :=
      ((measurable_fst.sub measurable_const).sub measurable_snd).div_const W
    exact measurable_const.ite hs1 (hmid.ite hs2 measurable_const)
  have hg_bounds : ∀ p : ℝ × ℝ, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p
    dsimp [g]
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hW.le, (div_le_one hW).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hg_nonneg : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦ (hg_bounds p).1
  have hId : HasLaw id (TauCeti.Probability.uniformMeasure a (a + W))
      (TauCeti.Probability.uniformMeasure a (a + W)) :=
    HasLaw.id
  have hg_eq : ∀ p : ℝ × ℝ,
      (TauCeti.Probability.uniformMeasure a (a + W)).real (Prod.mk p ⁻¹' S) = g p := by
    intro p
    have hpre : Prod.mk p ⁻¹' S =
        {w : ℝ | shiftedTwiTimestamp W w (τ + p.2) < shiftedTwiTimestamp W w p.1} :=
      rfl
    have hpw := pairwiseCausalityViolation_piecewise hW a hId p.1 p.2 τ
    simp only [id_eq] at hpw
    rw [hpre, hpw]
  have hZ'm : Measurable fun η ↦ (T₁' η, T₂' η) := hT₁'m.prodMk hT₂'m
  have hfubini :=
    measureReal_uniform_prod_eq_integral (by linarith : a < a + W) hω hZ'm hωT' hS g hg_meas
      hg_nonneg hg_eq
  have hset_prob_ae :
      {η | shiftedTwiTimestamp W (ω η) (τ + T₂' η) < shiftedTwiTimestamp W (ω η) (T₁' η)} =ᵐ[P]
        {η | shiftedTwiTimestamp W (ω η) (τ + T₂ η) < shiftedTwiTimestamp W (ω η) (T₁ η)} := by
    filter_upwards [hT₁'_ae, hT₂'_ae] with η h1 h2
    rw [h1, h2]
  have hg_int : Integrable (fun η ↦ g (T₁' η, T₂' η)) P := by
    refine Integrable.of_bound (hg_meas.comp hZ'm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (hg_bounds _).1]
    exact (hg_bounds _).2
  let A : Set Ω := {η | τ + T₂' η + W < T₁' η}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt ((measurable_const.add hT₂'m).add measurable_const) hT₁'m
  have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_indicator_iff hA_meas).mpr integrableOn_const
  have hpt_le : ∀ η : Ω, A.indicator (fun _ ↦ (1 : ℝ)) η ≤ g (T₁' η, T₂' η) := by
    intro η
    by_cases hη : η ∈ A
    · rw [Set.indicator_of_mem hη]
      simp only [A, Set.mem_ofPred_eq] at hη
      have h1 : ¬ (T₁' η ≤ τ + T₂' η) := by linarith
      have h2 : ¬ (T₁' η ≤ τ + T₂' η + W) := by linarith
      simp only [g, ite_eq_right h1, ite_eq_right h2, le_rfl]
    · rw [Set.indicator_of_notMem hη]
      exact (hg_bounds _).1
  have hint_le : P.real A ≤ ∫ η, g (T₁' η, T₂' η) ∂P := by
    rw [← integral_indicator_one hA_meas]
    exact integral_mono hA_int hg_int hpt_le
  rw [← measureReal_congr hset_prob_ae]
  change P.real {η | ((T₁' η, T₂' η), ω η) ∈ S} ≥ _
  rw [hfubini]
  exact htail_prod ▸ hint_le

/-- Pairwise exponential-tail lower bound specialized to an exponentially distributed transmission
time `T₁ ~ expMeasure r` (`r > 0`) and positive inter-event action time `τ > 0`, expressed in
terms of the event throughput loss `eventThroughputLoss W τ = W / τ`. -/
theorem pairwiseCausalityViolation_expMeasure_lowerBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω T₁ T₂ : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {r : ℝ} (hr : 0 < r) (hT₁ : HasLaw T₁ (expMeasure r) P)
    (hT₂m : AEMeasurable T₂ P) (hT₂nn : 0 ≤ᵐ[P] T₂)
    (hωT : IndepFun ω (fun η ↦ (T₁ η, T₂ η)) P) (hT₁₂ : IndepFun T₁ T₂ P)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.exp (-r * τ * (1 + eventThroughputLoss W τ)) * ∫ η, Real.exp (-r * T₂ η) ∂P ≤
      P.real {η | shiftedTwiTimestamp W (ω η) (τ + T₂ η) < shiftedTwiTimestamp W (ω η) (T₁ η)} := by
  have htail : ∀ t₂ : ℝ, 0 ≤ t₂ →
      P.real {η | τ + t₂ + W < T₁ η} = Real.exp (-r * (τ + t₂ + W)) := by
    intro t₂ ht₂
    rw [hT₁.measureReal_eq (p := fun x : ℝ ↦ τ + t₂ + W < x) measurableSet_Ioi]
    change (expMeasure r).real (Set.Ioi (τ + t₂ + W)) = Real.exp (-r * (τ + t₂ + W))
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr (τ + t₂ + W),
      ite_eq_left (by linarith)]
    ring_nf
  have hbound :=
    pairwiseCausalityViolation_expTail_lowerBound hW a hω hT₁.aemeasurable hT₂m hT₂nn hωT hT₁₂
      hτ.le hr htail
  have hexp_eq : -r * τ * (1 + eventThroughputLoss W τ) = -r * (τ + W) := by
    rw [eventThroughputLoss_apply]
    field_simp
  rw [hexp_eq]
  exact hbound

/-- Upper bound on the pairwise probability of correct causal ordering (complement of
`pairwiseCausalityViolation_expTail_lowerBound`): under the hypotheses of Appendix D,
`P.real {η | shiftedTwiTimestamp W (ω η) (T₁ η) ≤ shiftedTwiTimestamp W (ω η) (τ + T₂ η)} ≤
1 - Real.exp (-r * (τ + W)) * ∫ η, Real.exp (-r * T₂ η) ∂P`. -/
theorem pairwiseCorrectOrdering_expTail_upperBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω T₁ T₂ : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    (hT₁m : AEMeasurable T₁ P) (hT₂m : AEMeasurable T₂ P) (hT₂nn : 0 ≤ᵐ[P] T₂)
    (hωT : IndepFun ω (fun η ↦ (T₁ η, T₂ η)) P) (hT₁₂ : IndepFun T₁ T₂ P)
    {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 < r)
    (htail : ∀ t₂ : ℝ, 0 ≤ t₂ → P.real {η | τ + t₂ + W < T₁ η} = Real.exp (-r * (τ + t₂ + W))) :
    P.real {η | shiftedTwiTimestamp W (ω η) (T₁ η) ≤ shiftedTwiTimestamp W (ω η) (τ + T₂ η)} ≤
      1 - Real.exp (-r * (τ + W)) * ∫ η, Real.exp (-r * T₂ η) ∂P := by
  let ω' : Ω → ℝ := hω.aemeasurable.mk ω
  let T₁' : Ω → ℝ := hT₁m.mk T₁
  let T₂' : Ω → ℝ := hT₂m.mk T₂
  have hω'_ae : ω' =ᵐ[P] ω := hω.aemeasurable.ae_eq_mk.symm
  have hT₁'_ae : T₁' =ᵐ[P] T₁ := hT₁m.ae_eq_mk.symm
  have hT₂'_ae : T₂' =ᵐ[P] T₂ := hT₂m.ae_eq_mk.symm
  let A : Set Ω :=
    {η | shiftedTwiTimestamp W (ω η) (τ + T₂ η) < shiftedTwiTimestamp W (ω η) (T₁ η)}
  let A' : Set Ω :=
    {η | shiftedTwiTimestamp W (ω' η) (τ + T₂' η) < shiftedTwiTimestamp W (ω' η) (T₁' η)}
  let B : Set Ω :=
    {η | shiftedTwiTimestamp W (ω η) (T₁ η) ≤ shiftedTwiTimestamp W (ω η) (τ + T₂ η)}
  have hA'_meas : MeasurableSet A' := by
    have hm₁ : Measurable fun η ↦ shiftedTwiTimestamp W (ω' η) (τ + T₂' η) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (hω.aemeasurable.measurable_mk.prodMk (measurable_const.add hT₂m.measurable_mk))
    have hm₂ : Measurable fun η ↦ shiftedTwiTimestamp W (ω' η) (T₁' η) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (hω.aemeasurable.measurable_mk.prodMk hT₁m.measurable_mk)
    exact measurableSet_lt hm₁ hm₂
  have hAA' : A =ᵐ[P] A' := by
    filter_upwards [hω'_ae, hT₁'_ae, hT₂'_ae] with η h0 h1 h2
    simp only [A, A', Set.mem_ofPred_eq, h0, h1, h2]
  have hBA' : B =ᵐ[P] A'ᶜ := by
    filter_upwards [hω'_ae, hT₁'_ae, hT₂'_ae] with η h0 h1 h2
    simp only [B, A', Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, h0, h1, h2]
  have hB_eq : P.real B = 1 - P.real A := by
    rw [measureReal_congr hBA', measureReal_compl hA'_meas, probReal_univ,
      measureReal_congr hAA']
  have hlb := pairwiseCausalityViolation_expTail_lowerBound hW a hω hT₁m hT₂m hT₂nn hωT hT₁₂
    hτ hr htail
  change Real.exp (-r * (τ + W)) * ∫ η, Real.exp (-r * T₂ η) ∂P ≤ P.real A at hlb
  linarith

/-- Upper bound on the pairwise probability of correct causal ordering specialized to
`T₁ ~ expMeasure r` (`r > 0`) and `τ > 0`, expressed via `eventThroughputLoss W τ = W / τ`. -/
theorem pairwiseCorrectOrdering_expMeasure_upperBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (a : ℝ) {ω T₁ T₂ : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {r : ℝ} (hr : 0 < r) (hT₁ : HasLaw T₁ (expMeasure r) P)
    (hT₂m : AEMeasurable T₂ P) (hT₂nn : 0 ≤ᵐ[P] T₂)
    (hωT : IndepFun ω (fun η ↦ (T₁ η, T₂ η)) P) (hT₁₂ : IndepFun T₁ T₂ P)
    {τ : ℝ} (hτ : 0 < τ) :
    P.real {η | shiftedTwiTimestamp W (ω η) (T₁ η) ≤ shiftedTwiTimestamp W (ω η) (τ + T₂ η)} ≤
      1 - Real.exp (-r * τ * (1 + eventThroughputLoss W τ)) *
        ∫ η, Real.exp (-r * T₂ η) ∂P := by
  have htail : ∀ t₂ : ℝ, 0 ≤ t₂ →
      P.real {η | τ + t₂ + W < T₁ η} = Real.exp (-r * (τ + t₂ + W)) := by
    intro t₂ ht₂
    rw [hT₁.measureReal_eq (p := fun x : ℝ ↦ τ + t₂ + W < x) measurableSet_Ioi]
    change (expMeasure r).real (Set.Ioi (τ + t₂ + W)) = Real.exp (-r * (τ + t₂ + W))
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr (τ + t₂ + W),
      ite_eq_left (by linarith)]
    ring_nf
  have hbound :=
    pairwiseCorrectOrdering_expTail_upperBound hW a hω hT₁.aemeasurable hT₂m hT₂nn hωT hT₁₂
      hτ.le hr htail
  have hexp_eq : -r * τ * (1 + eventThroughputLoss W τ) = -r * (τ + W) := by
    rw [eventThroughputLoss_apply]
    field_simp
  rw [hexp_eq]
  exact hbound

end Papers.arxiv_2401_08258
