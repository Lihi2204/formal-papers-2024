module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "The (n,k) game with
   heterogeneous agents", arXiv:2409.09364, https://arxiv.org/abs/2409.09364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2409_09364.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Synchronous $(n, k)$ Game: Almost-Sure Decision and Waiting Time

This module formalizes the synchronous $(n, k)$ game with $n_r$ rejectors and $n - n_r$
independent Bernoulli($p_i$) agents from Section 3 of Hsin-Lun Li, *"The $(n,k)$ game with
heterogeneous agents"* (`arXiv:2409.09364`, lines 120–137): the almost-sure finite-time decision
criterion (`lemma: nonrejector`) and the exact geometric waiting-time formula
$\mathbb{E}[T] + 1 = 1 / q$.

## Main declarations

- `Papers.arxiv_2409_09364.syncInitPMF`, `syncKernel`, `syncLaw`: synchronous independent
  Bernoulli product round distribution, i.i.d. Markov transition kernel, and trajectory law.
- `Papers.arxiv_2409_09364.syncDecisionTime`, `syncDecisionTimeNat`: earliest round $T$ at
  which at least $k$ agents hold opinion `true`.
- `Papers.arxiv_2409_09364.ae_decidedInFiniteTime_iff`: Lemma `lemma: nonrejector` — a decision
  is almost surely made in finite time if and only if $k \leq n - n_r$.
- `Papers.arxiv_2409_09364.syncLaw_syncDecisionTime_eq`,
  `Papers.arxiv_2409_09364.integral_syncDecisionTimeNat_add_one`: exact geometric law
  $\mathbb{P}(T = t) = (1 - q)^t q$ and expected number of rounds $\mathbb{E}[T] + 1 = 1 / q$.

## Source correspondence

- `main.tex`, Lemma `lemma: nonrejector` (lines 120–126).
- `main.tex`, geometric waiting time formula
  $\mathbb{E}[T] + 1 = 1 / p$ (line 128).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_09364

open MeasureTheory ProbabilityTheory ENNReal

public section

/-- Number of rejectors specified by indicator `isRejector : Fin n → Bool`. -/
@[expose] def rejectorCount {n : ℕ} (isRejector : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ isRejector i = true).card

theorem rejectorCount_def {n : ℕ} (isRejector : Fin n → Bool) :
    rejectorCount isRejector = (Finset.univ.filter fun i : Fin n ↦ isRejector i = true).card :=
  rfl

theorem rejectorCount_le {n : ℕ} (isRejector : Fin n → Bool) :
    rejectorCount isRejector ≤ n := by
  simpa [rejectorCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ isRejector i = true)

/-- Finset of non-rejector agents (`isRejector i = false`). -/
@[expose] def nonRejectorSet {n : ℕ} (isRejector : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ isRejector i = false

theorem nonRejectorSet_def {n : ℕ} (isRejector : Fin n → Bool) :
    nonRejectorSet isRejector = Finset.univ.filter fun i : Fin n ↦ isRejector i = false :=
  rfl

theorem card_nonRejectorSet {n : ℕ} (isRejector : Fin n → Bool) :
    (nonRejectorSet isRejector).card = n - rejectorCount isRejector := by
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ isRejector i = true)
      (nonRejectorSet isRejector) := by
    rw [nonRejectorSet_def]
    exact Finset.disjoint_filter.mpr fun i _ h1 h0 ↦ by simp [h1] at h0
  have hunion : (Finset.univ.filter fun i : Fin n ↦ isRejector i = true) ∪
      nonRejectorSet isRejector = Finset.univ := by
    ext i
    simp only [nonRejectorSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases isRejector i <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, ← rejectorCount_def] at hcard
  omega

/-- Single-agent synchronous opinion PMF: rejectors hold `false` deterministically while each
non-rejector holds `true` with probability `p`. -/
@[expose] noncomputable def syncAgentPMF (isRej : Bool) (p : ℝ) : PMF Bool :=
  if isRej then PMF.pure false else InformationTheory.bernoulliPMF p

@[simp]
theorem syncAgentPMF_true (p : ℝ) : syncAgentPMF true p = PMF.pure false :=
  rfl

@[simp]
theorem syncAgentPMF_false (p : ℝ) :
    syncAgentPMF false p = InformationTheory.bernoulliPMF p :=
  rfl

theorem syncAgentPMF_apply_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (isRej : Bool) :
    (syncAgentPMF isRej p true).toReal = if isRej then 0 else p := by
  cases isRej <;>
    simp [InformationTheory.bernoulliPMF_apply_true hp0 hp1, ENNReal.toReal_ofReal hp0]

theorem syncAgentPMF_apply_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (isRej : Bool) :
    (syncAgentPMF isRej p false).toReal = if isRej then 1 else 1 - p := by
  cases isRej <;>
    simp [InformationTheory.bernoulliPMF_apply_false hp0 hp1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Independent product PMF for a single round of the synchronous $(n, k)$ game. -/
noncomputable def syncInitPMF {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype
    (fun x : Fin n → Bool ↦ ∏ i : Fin n, syncAgentPMF (isRejector i) (p i) (x i)) <| by
    classical
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa [tsum_fintype] using (syncAgentPMF (isRejector i) (p i)).tsum_coe

theorem syncInitPMF_apply {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ)
    (x : Fin n → Bool) :
    syncInitPMF isRejector p x = ∏ i : Fin n, syncAgentPMF (isRejector i) (p i) (x i) :=
  PMF.ofFintype_apply _ _

/-- Independent synchronous transition kernel on `Fin n → Bool`. -/
@[expose] noncomputable def syncKernel {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofPMF fun _ ↦ syncInitPMF isRejector p

theorem syncKernel_def {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    syncKernel isRejector p = Kernel.ofPMF fun _ ↦ syncInitPMF isRejector p :=
  rfl

instance instIsMarkovKernelSyncKernel {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    IsMarkovKernel (syncKernel isRejector p) := by
  rw [syncKernel_def]
  infer_instance

/-- Trajectory probability measure of the synchronous $(n, k)$ game on `ℕ → Fin n → Bool`. -/
@[expose] noncomputable def syncLaw {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    Measure (ℕ → Fin n → Bool) :=
  TauCeti.Probability.markovChainLaw (syncInitPMF isRejector p).toMeasure (syncKernel isRejector p)

theorem syncLaw_def {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    syncLaw isRejector p =
      TauCeti.Probability.markovChainLaw (syncInitPMF isRejector p).toMeasure
        (syncKernel isRejector p) :=
  rfl

instance instIsProbabilityMeasureSyncLaw {n : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    IsProbabilityMeasure (syncLaw isRejector p) := by
  rw [syncLaw_def]
  infer_instance

/-- Earliest round $T = \inf\{t \geq 0 : \text{decided}\ k\ (\omega\ t)\}$ at which a decision
is made (taking value `⊤` if no decision is ever made). -/
@[expose] noncomputable def syncDecisionTime (n k : ℕ) : (ℕ → Fin n → Bool) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t (ω : ℕ → Fin n → Bool) ↦ ω t) {x | decided k x} 0

theorem syncDecisionTime_def (n k : ℕ) :
    syncDecisionTime n k =
      MeasureTheory.hittingAfter (fun t (ω : ℕ → Fin n → Bool) ↦ ω t) {x | decided k x} 0 :=
  rfl

theorem syncDecisionTime_le_iff (n k : ℕ) (ω : ℕ → Fin n → Bool) (t : ℕ) :
    syncDecisionTime n k ω ≤ (t : WithTop ℕ) ↔ ∃ j ≤ t, decided k (ω j) :=
  (MeasureTheory.hittingAfter_le_iff (u := fun s (ω : ℕ → Fin n → Bool) ↦ ω s)
    (s := {x | decided k x}) (n := 0) (ω := ω) (i := t)).trans (by simp)

/-- Natural-number version of the first decision round (`0` if never reached). -/
@[expose] noncomputable def syncDecisionTimeNat (n k : ℕ) (ω : ℕ → Fin n → Bool) : ℕ :=
  (syncDecisionTime n k ω).untopD 0

theorem syncDecisionTimeNat_def (n k : ℕ) (ω : ℕ → Fin n → Bool) :
    syncDecisionTimeNat n k ω = (syncDecisionTime n k ω).untopD 0 :=
  rfl

/-! ### Single-Round Decision Probability and Multi-Round Geometric Waiting Time -/

theorem measure_real_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  have hle : μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
  have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have h1 : (μ Set.univ).toReal = 1 := by simp
  exact (ENNReal.toReal_mono hfin hle).trans_eq h1

theorem measure_finset_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  have hunion : (s : Set α) = ⋃ x ∈ s, ({x} : Set α) := by
    ext x; simp
  rw [hunion, measure_biUnion_finset]
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · intro x _
    exact MeasurableSet.singleton x

private lemma syncInitPMF_measureReal_le_one {n : ℕ} (isRejector : Fin n → Bool)
    (p : Fin n → ℝ) (k : ℕ) :
    (syncInitPMF isRejector p).toMeasure.real {x | decided k x} ≤ 1 :=
  measure_real_le_one _ _

/-- When $k \leq n - n_r$ and $0 < p_i \leq 1$ for all non-rejectors, the single-round decision
probability $q = \mathbb{P}(\text{decided}\ k\ x)$ is strictly positive. -/
theorem syncInitPMF_decided_pos {n k : ℕ} {isRejector : Fin n → Bool} {p : Fin n → ℝ}
    (hk : k ≤ n - rejectorCount isRejector)
    (hp : ∀ i : Fin n, isRejector i = false → 0 < p i ∧ p i ≤ 1) :
    0 < (syncInitPMF isRejector p).toMeasure.real {x | decided k x} := by
  let x₀ : Fin n → Bool := fun i ↦ !isRejector i
  have hx₀_dec : x₀ ∈ {x | decided k x} := by
    rw [Set.mem_ofPred_eq, decided_iff, opinionCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x₀ i = true) =
        nonRejectorSet isRejector := by
      ext i; simp [x₀, nonRejectorSet_def]
    rw [hfilt, card_nonRejectorSet]
    exact hk
  have hx₀_real_pos : 0 < (syncInitPMF isRejector p x₀).toReal := by
    rw [syncInitPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    cases hrej : isRejector i
    · obtain ⟨hp0, hp1⟩ := hp i hrej
      simp [x₀, hrej, InformationTheory.bernoulliPMF_apply_true hp0.le hp1,
        ENNReal.toReal_ofReal hp0.le, hp0]
    · simp [x₀, hrej]
  have hx₀_pos : 0 < syncInitPMF isRejector p x₀ := by
    by_contra h0
    have heq : syncInitPMF isRejector p x₀ = 0 := le_antisymm (not_lt.mp h0) bot_le
    simp [heq] at hx₀_real_pos
  have hsingle : (syncInitPMF isRejector p).toMeasure {x₀} ≤
      (syncInitPMF isRejector p).toMeasure {x | decided k x} :=
    measure_mono (Set.singleton_subset_iff.mpr hx₀_dec)
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x₀)] at hsingle
  have hlt : 0 < (syncInitPMF isRejector p).toMeasure {x | decided k x} :=
    lt_of_lt_of_le hx₀_pos hsingle
  exact ENNReal.toReal_pos hlt.ne' (measure_ne_top _ _)

/-- When $n - n_r < k$, no configuration in the support of `syncInitPMF` reaches threshold `k`, so
the single-round decision probability is zero. -/
theorem syncInitPMF_decided_eq_zero_of_gt {n k : ℕ} {isRejector : Fin n → Bool} {p : Fin n → ℝ}
    (hk : n - rejectorCount isRejector < k) :
    (syncInitPMF isRejector p).toMeasure.real {x | decided k x} = 0 := by
  classical
  have hzero : (syncInitPMF isRejector p).toMeasure {x | decided k x} = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with hx
    · rw [Set.mem_ofPred_eq, decided_iff] at hx
      have hnot : ∃ i : Fin n, isRejector i = true ∧ x i = true := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ.filter fun i : Fin n ↦ x i = true) ⊆
            nonRejectorSet isRejector := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [nonRejectorSet_def, Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          cases hrej : isRejector i
          · rfl
          · exfalso; exact hall i hrej hi.2
        have hle := Finset.card_le_card hsub
        rw [card_nonRejectorSet, ← opinionCount_def] at hle
        omega
      obtain ⟨i, hrej, hxi⟩ := hnot
      rw [syncInitPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hrej, hxi])
    · rfl
  rw [measureReal_def, hzero, ENNReal.toReal_zero]

/-- Probability of no decision during rounds `0, ..., m`:
$\mathbb{P}(\forall t \leq m,\, \neg\mathrm{decided}\ k\ (\omega\ t)) = (1 - q)^{m+1}$. -/
theorem syncLaw_forall_le_not_decided {n k : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ)
    (m : ℕ) :
    (syncLaw isRejector p).real {ω | ∀ t ≤ m, ¬decided k (ω t)} =
      (1 - (syncInitPMF isRejector p).toMeasure.real {x | decided k x}) ^ (m + 1) := by
  classical
  let ν : Measure (Fin n → Bool) := (syncInitPMF isRejector p).toMeasure
  let π : (ℕ → Fin n → Bool) → (Fin (m + 1) → Fin n → Bool) := fun ω i ↦ ω i.1
  have hπ_meas : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let S : Set (Fin (m + 1) → Fin n → Bool) := {w | ∀ i : Fin (m + 1), ¬decided k (w i)}
  let Sfin : Finset (Fin (m + 1) → Fin n → Bool) :=
    Finset.univ.filter fun w : Fin (m + 1) → Fin n → Bool ↦ w ∈ S
  have hpre : {ω | ∀ t ≤ m, ¬decided k (ω t)} = π ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, π]
    constructor
    · intro h i; exact h i.1 (Nat.lt_succ_iff.mp i.2)
    · intro h t ht; exact h ⟨t, Nat.lt_succ_of_le ht⟩
  have hmap_apply : (syncLaw isRejector p) (π ⁻¹' S) = ((syncLaw isRejector p).map π) S :=
    (Measure.map_apply hπ_meas MeasurableSet.of_discrete).symm
  have hsum_S : ((syncLaw isRejector p).map π) S =
      ∑ w ∈ Sfin, ((syncLaw isRejector p).map π) {w} := by
    have hfin : (Sfin : Set (Fin (m + 1) → Fin n → Bool)) = S := by
      ext w; simp [Sfin]
    rw [← hfin, measure_finset_eq_sum_singleton]
  have hsingle (w : Fin (m + 1) → Fin n → Bool) :
      ((syncLaw isRejector p).map π) {w} =
        ∏ i : Fin (m + 1), syncInitPMF isRejector p (w i) := by
    rw [syncLaw_def]
    have hm := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      (ν := ν) (κ := syncKernel isRejector p) m w
    change ((TauCeti.Probability.markovChainLaw ν (syncKernel isRejector p)).map π) {w} = _
    rw [hm, Fin.prod_univ_succ]
    congr 1
    · exact PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [syncKernel_def, Kernel.ofPMF_apply_singleton]
  have hprod_sum :
      (∑ w ∈ Sfin, ∏ i : Fin (m + 1), syncInitPMF isRejector p (w i)) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬decided k x),
        syncInitPMF isRejector p x) ^ (m + 1) := by
    let g : Fin (m + 1) → (Fin n → Bool) → ℝ≥0∞ := fun _ x ↦
      if ¬decided k x then syncInitPMF isRejector p x else 0
    have h1 : (∑ w ∈ Sfin, ∏ i : Fin (m + 1), syncInitPMF isRejector p (w i)) =
        ∑ w : Fin (m + 1) → Fin n → Bool, ∏ i : Fin (m + 1), g i (w i) := by
      dsimp only [Sfin]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ S
      · simp only [hw, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hwi : ¬decided k (w i) := hw i
        dsimp only [g]
        split_ifs
        rfl
      · simp only [hw, ↓reduceIte]
        have hex : ∃ i : Fin (m + 1), decided k (w i) := by
          simpa [S] using hw
        obtain ⟨i, hi⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [g]
        split_ifs
        rfl
    rw [h1, ← Fintype.prod_sum]
    have hfactor : ∀ _i : Fin (m + 1), (∑ x : Fin n → Bool, g _i x) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬decided k x),
          syncInitPMF isRejector p x := fun _ ↦ by
      rw [Finset.sum_filter]
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcomp_enn :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬decided k x),
        syncInitPMF isRejector p x) =
      ENNReal.ofReal (1 - ν.real {x | decided k x}) := by
    have hmeas_comp :
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬decided k x),
          syncInitPMF isRejector p x) = ν ({x | decided k x}ᶜ) := by
      rw [PMF.toMeasure_apply_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Set.indicator_apply]
      by_cases hx : decided k x
      · have hnot : x ∉ ({x | decided k x}ᶜ) := by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
          exact hx
        split_ifs
        rfl
      · have hmem : x ∈ ({x | decided k x}ᶜ) := by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
          exact hx
        split_ifs
        rfl
    rw [hmeas_comp, prob_compl_eq_one_sub MeasurableSet.of_discrete,
      ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, hpre, hmap_apply, hsum_S]
  simp_rw [hsingle]
  rw [hprod_sum, hcomp_enn, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (measure_real_le_one ν _))]

private lemma measurable_syncDecisionTime (n k : ℕ) :
    Measurable (syncDecisionTime n k) := by
  have hle_meas (t : ℕ) :
      MeasurableSet {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ (t : WithTop ℕ)} := by
    have heq : {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ (t : WithTop ℕ)} =
        ⋃ j ∈ Finset.Iic t, {ω : ℕ → Fin n → Bool | decided k (ω j)} := by
      ext ω
      simp [syncDecisionTime_le_iff]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    exact (measurable_pi_apply (X := fun _ : ℕ ↦ Fin n → Bool) j)
      (MeasurableSet.of_discrete (s := {x | decided k x}))
  have hsingle_meas (a : WithTop ℕ) :
      MeasurableSet ((syncDecisionTime n k) ⁻¹' {a}) := by
    cases a with
    | top =>
      have heq : (syncDecisionTime n k) ⁻¹' {⊤} =
          (⋃ t : ℕ, {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ (t : WithTop ℕ)})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_exists]
        rcases eq_or_ne (syncDecisionTime n k ω) ⊤ with hT | hT
        · rw [hT]; simp
        · lift syncDecisionTime n k ω to ℕ using hT with u
          simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
          exact ⟨u, le_rfl⟩
      rw [heq]
      exact (MeasurableSet.iUnion hle_meas).compl
    | coe u =>
      cases u with
      | zero =>
        have heq : (syncDecisionTime n k) ⁻¹' {((0 : ℕ) : WithTop ℕ)} =
            {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (MeasureTheory.le_hittingAfter ω)⟩
        exact heq ▸ hle_meas 0
      | succ m =>
        have heq : (syncDecisionTime n k) ⁻¹' {((m + 1 : ℕ) : WithTop ℕ)} =
            {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} \
              {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω ≤ (m : WithTop ℕ)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
            not_le]
          rcases eq_or_ne (syncDecisionTime n k ω) ⊤ with hT | hT
          · rw [hT]
            constructor
            · intro h; cases h
            · rintro ⟨h, _⟩; cases h
          · lift syncDecisionTime n k ω to ℕ using hT with v
            constructor
            · intro h
              cases h
              exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)⟩
            · rintro ⟨h1, h2⟩
              have h1' : v ≤ m + 1 := WithTop.coe_le_coe.mp h1
              have h2' : m < v := WithTop.coe_lt_coe.mp h2
              have hv : v = m + 1 := by omega
              subst hv
              rfl
        exact heq ▸ (hle_meas (m + 1)).diff (hle_meas m)
  intro s _
  have hpre : (syncDecisionTime n k) ⁻¹' s =
      ⋃ a : {a : WithTop ℕ // a ∈ s}, (syncDecisionTime n k) ⁻¹' {a.1} := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ hsingle_meas a.1

/-- **Exact geometric waiting-time distribution**: when $q > 0$,
$\mathbb{P}(T = t) = (1 - q)^t q$ for every $t \geq 0$. -/
theorem syncLaw_syncDecisionTime_eq {n k : ℕ} (isRejector : Fin n → Bool) (p : Fin n → ℝ)
    (t : ℕ) :
    (syncLaw isRejector p).real {ω | syncDecisionTime n k ω = (t : WithTop ℕ)} =
      (1 - (syncInitPMF isRejector p).toMeasure.real {x | decided k x}) ^ t *
        (syncInitPMF isRejector p).toMeasure.real {x | decided k x} := by
  let q := (syncInitPMF isRejector p).toMeasure.real {x | decided k x}
  have hgt (m : ℕ) :
      (syncLaw isRejector p).real {ω | (m : WithTop ℕ) < syncDecisionTime n k ω} =
        (1 - q) ^ (m + 1) := by
    have hset : {ω : ℕ → Fin n → Bool | (m : WithTop ℕ) < syncDecisionTime n k ω} =
        {ω : ℕ → Fin n → Bool | ∀ j ≤ m, ¬decided k (ω j)} := by
      ext ω
      rw [Set.mem_ofPred_eq, ← not_le, syncDecisionTime_le_iff]
      push Not
      rfl
    rw [hset]
    exact syncLaw_forall_le_not_decided isRejector p m
  cases t with
  | zero =>
    have hset0 : {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω = ((0 : ℕ) : WithTop ℕ)} =
        ({ω : ℕ → Fin n → Bool | ((0 : ℕ) : WithTop ℕ) < syncDecisionTime n k ω})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      constructor
      · intro h; rw [h]
      · intro h; exact le_antisymm h (MeasureTheory.le_hittingAfter ω)
    have hmeas0 :
        MeasurableSet {ω : ℕ → Fin n → Bool | ((0 : ℕ) : WithTop ℕ) < syncDecisionTime n k ω} :=
      measurableSet_lt measurable_const (measurable_syncDecisionTime n k)
    rw [hset0, measureReal_def, prob_compl_eq_one_sub hmeas0,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, hgt 0, pow_one, pow_zero, one_mul]
    ring
  | succ m =>
    have hset_succ :
        {ω : ℕ → Fin n → Bool | syncDecisionTime n k ω = ((m + 1 : ℕ) : WithTop ℕ)} =
        {ω : ℕ → Fin n → Bool | (m : WithTop ℕ) < syncDecisionTime n k ω} \
          {ω : ℕ → Fin n → Bool | ((m + 1 : ℕ) : WithTop ℕ) < syncDecisionTime n k ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      constructor
      · intro h
        rw [h]
        exact ⟨WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m), le_rfl⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_ne (syncDecisionTime n k ω) ⊤ with hT | hT
        · rw [hT] at h2
          cases h2
        · lift syncDecisionTime n k ω to ℕ using hT with u
          have h1' : m < u := WithTop.coe_lt_coe.mp h1
          have h2' : u ≤ m + 1 := WithTop.coe_le_coe.mp h2
          have hu : u = m + 1 := by omega
          subst hu
          rfl
    have hsub :
        {ω : ℕ → Fin n → Bool | ((m + 1 : ℕ) : WithTop ℕ) < syncDecisionTime n k ω} ⊆
        {ω : ℕ → Fin n → Bool | (m : WithTop ℕ) < syncDecisionTime n k ω} := by
      intro ω hω
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)) (le_of_lt hω)
    rw [hset_succ,
      MeasureTheory.measureReal_sdiff hsub
        (measurableSet_lt measurable_const (measurable_syncDecisionTime n k)),
      hgt m, hgt (m + 1)]
    ring

/-! ### Lemma `lemma: nonrejector` (lines 120–126) -/

/-- **Lemma `lemma: nonrejector` (`arXiv:2409.09364`, lines 120–126)**:
In the synchronous $(n, k)$ game with $n_r$ rejectors and remaining agents independently holding
opinion `true` with probability $p_i \in (0, 1]$ at every round $t \geq 0$, a decision can almost
surely be made in finite time if and only if $k \leq n - n_r$. -/
theorem ae_decidedInFiniteTime_iff {n k : ℕ} {isRejector : Fin n → Bool} {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, isRejector i = false → 0 < p i ∧ p i ≤ 1) :
    (∀ᵐ ω ∂(syncLaw isRejector p), decidedInFiniteTime k ω) ↔
      k ≤ n - rejectorCount isRejector := by
  constructor
  · intro hae
    by_contra hlt
    push Not at hlt
    have hq0 : (syncInitPMF isRejector p).toMeasure.real {x | decided k x} = 0 :=
      syncInitPMF_decided_eq_zero_of_gt hlt
    have hnull_round (t : ℕ) : (syncLaw isRejector p) {ω | decided k (ω t)} = 0 := by
      have heval : (syncLaw isRejector p).map (fun ω ↦ ω t) =
          (syncInitPMF isRejector p).toMeasure := by
        rw [syncLaw_def]
        cases t with
        | zero =>
          exact TauCeti.Probability.markovChainLaw_map_eval_zero
            (ν := (syncInitPMF isRejector p).toMeasure) (κ := syncKernel isRejector p)
        | succ m =>
          rw [TauCeti.Probability.markovChainLaw_map_eval_succ]
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
          have hker : ∀ a : Fin n → Bool, syncKernel isRejector p a s =
              (syncInitPMF isRejector p).toMeasure s := fun a ↦ by
            rw [syncKernel_def, Kernel.ofPMF_apply]
          simp_rw [hker]
          rw [lintegral_const, measure_univ, mul_one]
      have hpre : {ω : ℕ → Fin n → Bool | decided k (ω t)} =
          (fun ω : ℕ → Fin n → Bool ↦ ω t) ⁻¹' {x | decided k x} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete, heval]
      have hreal0 : ((syncInitPMF isRejector p).toMeasure {x | decided k x}).toReal = 0 := hq0
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top _ _)
    have hnull_union :
        (syncLaw isRejector p) {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} = 0 := by
      have hunion : {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω} =
          ⋃ t : ℕ, {ω : ℕ → Fin n → Bool | decided k (ω t)} := by
        ext ω; simp [decidedInFiniteTime_iff]
      rw [hunion]
      exact measure_iUnion_null hnull_round
    have hnull_compl :
        (syncLaw isRejector p) {ω : ℕ → Fin n → Bool | ¬decidedInFiniteTime k ω} = 0 :=
      ae_iff.mp hae
    have huniv : (syncLaw isRejector p) Set.univ = 0 := by
      rw [← Set.union_compl_self {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω}]
      have hle := measure_union_le (μ := syncLaw isRejector p)
        {ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω}
        ({ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω}ᶜ)
      have hcompl_eq : ({ω : ℕ → Fin n → Bool | decidedInFiniteTime k ω}ᶜ) =
          {ω : ℕ → Fin n → Bool | ¬decidedInFiniteTime k ω} := rfl
      rw [hcompl_eq, hnull_union, hnull_compl, add_zero] at hle
      exact le_antisymm hle bot_le
    simp at huniv
  · intro hk
    have hq_pos : 0 < (syncInitPMF isRejector p).toMeasure.real {x | decided k x} :=
      syncInitPMF_decided_pos hk hp
    have hq_le : (syncInitPMF isRejector p).toMeasure.real {x | decided k x} ≤ 1 :=
      syncInitPMF_measureReal_le_one isRejector p k
    let r := 1 - (syncInitPMF isRejector p).toMeasure.real {x | decided k x}
    have hr0 : 0 ≤ r := sub_nonneg.mpr hq_le
    have hr1 : r < 1 := by linarith
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have htend :
        Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (r ^ (m + 1))) Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1))
    obtain ⟨m, hm⟩ :=
      (tendsto_order.mp htend).2 (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε) |>.exists
    have hsub : {ω : ℕ → Fin n → Bool | ¬decidedInFiniteTime k ω} ⊆
        {ω : ℕ → Fin n → Bool | ∀ t ≤ m, ¬decided k (ω t)} := by
      intro ω hω t _
      simp only [Set.mem_ofPred_eq, decidedInFiniteTime_iff, not_exists] at hω
      exact hω t
    have hm_meas : (syncLaw isRejector p) {ω | ∀ t ≤ m, ¬decided k (ω t)} =
        ENNReal.ofReal (r ^ (m + 1)) := by
      have hreal := syncLaw_forall_le_not_decided (k := k) isRejector p m
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal]
    calc (syncLaw isRejector p) {ω | ¬decidedInFiniteTime k ω}
        ≤ (syncLaw isRejector p) {ω | ∀ t ≤ m, ¬decided k (ω t)} := measure_mono hsub
      _ = ENNReal.ofReal (r ^ (m + 1)) := hm_meas
      _ ≤ 0 + (ε : ℝ≥0∞) := by rw [zero_add]; exact hm.le

/-! ### Expected Decision Time and Average Rounds $\mathbb{E}[T] + 1 = 1 / q$ -/

/-- **Expected waiting time $\mathbb{E}[T] = (1 - q) / q$**: when $q > 0$,
$\mathbb{E}_{\mathrm{syncLaw}}[T] = (1 - q) / q$. -/
theorem integral_syncDecisionTimeNat {n k : ℕ} {isRejector : Fin n → Bool} {p : Fin n → ℝ}
    (hq : 0 < (syncInitPMF isRejector p).toMeasure.real {x | decided k x}) :
    (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) =
      (1 - (syncInitPMF isRejector p).toMeasure.real {x | decided k x}) /
        (syncInitPMF isRejector p).toMeasure.real {x | decided k x} := by
  let q := (syncInitPMF isRejector p).toMeasure.real {x | decided k x}
  let r := 1 - q
  have hq_le : q ≤ 1 := syncInitPMF_measureReal_le_one isRejector p k
  have hr0 : 0 ≤ r := sub_nonneg.mpr hq_le
  have hr1 : r < 1 := by linarith
  have hmeas_T : Measurable (syncDecisionTime n k) := measurable_syncDecisionTime n k
  let E : ℕ → Set (ℕ → Fin n → Bool) := fun t ↦ {ω | syncDecisionTime n k ω = (t : WithTop ℕ)}
  have hE_meas (t : ℕ) : MeasurableSet (E t) :=
    measurableSet_eq_fun hmeas_T measurable_const
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro s t hst
    change Disjoint (E s) (E t)
    rw [Set.disjoint_left]
    intro ω hs ht
    simp only [E, Set.mem_ofPred_eq] at hs ht
    rw [hs] at ht
    exact hst (WithTop.coe_injective ht)
  have hE_prob (t : ℕ) : (syncLaw isRejector p).real (E t) = r ^ t * q :=
    syncLaw_syncDecisionTime_eq isRejector p t
  have hE_enn (t : ℕ) : (syncLaw isRejector p) (E t) = ENNReal.ofReal (r ^ t * q) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hE_prob t]
  have hsum_geom : HasSum (fun t : ℕ ↦ (t : ℝ) * (r ^ t * q)) ((1 - q) / q) := by
    have hnorm : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg hr0]
      exact hr1
    have hbase := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have hmul := hbase.mul_right q
    have h1r : 1 - r = q := by dsimp [r]; ring
    rw [h1r] at hmul
    convert hmul using 1
    · ext t; ring
    · have hq_ne : q ≠ 0 := hq.ne'
      dsimp [r]
      field_simp [hq_ne]
  have hlint :
      (∫⁻ ω, ENNReal.ofReal (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) =
      ENNReal.ofReal ((1 - q) / q) := by
    have hae_union :
        (⋃ t : ℕ, E t) =ᵐ[syncLaw isRejector p] (Set.univ : Set (ℕ → Fin n → Bool)) := by
      rw [ae_eq_univ]
      have hcompl : (⋃ t : ℕ, E t)ᶜ = {ω | syncDecisionTime n k ω = ⊤} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_iUnion, E, Set.mem_ofPred_eq, not_exists]
        rcases eq_or_ne (syncDecisionTime n k ω) ⊤ with hT | hT
        · rw [hT]; simp
        · lift syncDecisionTime n k ω to ℕ using hT with u
          constructor
          · intro h; exact absurd (rfl : (u : WithTop ℕ) = (u : WithTop ℕ)) (h u)
          · intro h; cases h
      rw [hcompl]
      have htop_le (m : ℕ) : (syncLaw isRejector p) {ω | syncDecisionTime n k ω = ⊤} ≤
          ENNReal.ofReal (r ^ (m + 1)) := by
        have hsub_m : {ω | syncDecisionTime n k ω = ⊤} ⊆ {ω | ∀ t ≤ m, ¬decided k (ω t)} := by
          intro ω hω t _
          rw [Set.mem_ofPred_eq, syncDecisionTime_def,
            MeasureTheory.hittingAfter_eq_top_iff] at hω
          exact hω t (Nat.zero_le t)
        have hm_real := syncLaw_forall_le_not_decided (k := k) isRejector p m
        rw [measureReal_def] at hm_real
        calc (syncLaw isRejector p) {ω | syncDecisionTime n k ω = ⊤}
            ≤ (syncLaw isRejector p) {ω | ∀ t ≤ m, ¬decided k (ω t)} := measure_mono hsub_m
          _ = ENNReal.ofReal (r ^ (m + 1)) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hm_real]
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have htend :
          Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (r ^ (m + 1))) Filter.atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1))
      obtain ⟨m, hm⟩ :=
        (tendsto_order.mp htend).2 (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε) |>.exists
      calc (syncLaw isRejector p) {ω | syncDecisionTime n k ω = ⊤}
          ≤ ENNReal.ofReal (r ^ (m + 1)) := htop_le m
        _ ≤ 0 + (ε : ℝ≥0∞) := by rw [zero_add]; exact hm.le
    have hrest : (syncLaw isRejector p).restrict (⋃ t : ℕ, E t) = syncLaw isRejector p :=
      (Measure.restrict_congr_set hae_union).trans Measure.restrict_univ
    rw [← hrest, lintegral_iUnion hE_meas hE_disj]
    have hterm (t : ℕ) :
        (∫⁻ ω in E t, ENNReal.ofReal (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) =
          ENNReal.ofReal ((t : ℝ) * (r ^ t * q)) := by
      have hcongr : ∀ ω ∈ E t, ENNReal.ofReal (syncDecisionTimeNat n k ω : ℝ) =
          ENNReal.ofReal (t : ℝ) := by
        intro ω hω
        simp only [E, Set.mem_ofPred_eq] at hω
        rw [syncDecisionTimeNat_def, hω]
        rfl
      rw [setLIntegral_congr_fun (hE_meas t) hcongr, lintegral_const,
        Measure.restrict_apply_univ, hE_enn t,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg t)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ by positivity) hsum_geom.summable,
      hsum_geom.tsum_eq]
  have hint : Integrable (fun ω ↦ (syncDecisionTimeNat n k ω : ℝ)) (syncLaw isRejector p) := by
    have hmeas_nat : Measurable (fun ω : ℕ → Fin n → Bool ↦ (syncDecisionTimeNat n k ω : ℝ)) :=
      (Measurable.of_discrete (f := fun x : WithTop ℕ ↦ ((x.untopD (0 : ℕ) : ℕ) : ℝ))).comp
        hmeas_T
    refine ⟨hmeas_nat.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖(syncDecisionTimeNat n k ω : ℝ)‖ₑ ∂(syncLaw isRejector p) < ⊤
    have hnorm : (fun ω ↦ ‖(syncDecisionTimeNat n k ω : ℝ)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (syncDecisionTimeNat n k ω : ℝ) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm, hlint]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hint.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hq_le) hq.le)]

/-- **Average number of rounds to decide $\mathbb{E}[T] + 1 = 1 / q$**: when $q > 0$,
$\mathbb{E}_{\mathrm{syncLaw}}[T] + 1 = 1 / q$. -/
theorem integral_syncDecisionTimeNat_add_one {n k : ℕ} {isRejector : Fin n → Bool}
    {p : Fin n → ℝ}
    (hq : 0 < (syncInitPMF isRejector p).toMeasure.real {x | decided k x}) :
    (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 =
      1 / (syncInitPMF isRejector p).toMeasure.real {x | decided k x} := by
  rw [integral_syncDecisionTimeNat hq]
  have hq_ne : (syncInitPMF isRejector p).toMeasure.real {x | decided k x} ≠ 0 := hq.ne'
  field_simp [hq_ne]
  ring

end

end Papers.arxiv_2409_09364
