module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_08714.Ergodicity

/-!
# Concrete σ-MultiQueue Model and Exact Coupling to the Gap Markov Chain

This module constructs the concrete `σ`-MultiQueue of Section 2 of Walzer and Williams
(`arXiv:2410.08714`, `main.tex`, lines 169–195 and 275–331): an infinite set `ℕ` of elements
is partitioned uniformly and independently at random into `n` priority queues
(`initAssignMeasure`), and at each step `s` an independent choice `i*_s ~ σ` (`choiceSeqMeasure`)
deletes the top-element of the `i*_s`-th queue ordered by current minima.

Using the partial-revelation cylinder invariant (Figure 3(b)–(d), `main.tex`, lines 296–331) and
the explicit jump decomposition from `JumpDecomposition.lean`, we prove:

* `map_gapState_eq_pow_comp`: the step-`s` gap vector `gapState` has exact law
  `((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n`.
* `map_gapState_choice_eq_prod`: at every step `s`, the pair `(gapState s, choice s)` has product
  law `((multiQueueMeasure σ).map (gapState s)).prod σ.toMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2410_08714

/-! ### Concrete σ-MultiQueue probability space and deterministic dynamics -/

/-- Uniform probability mass function on `Fin n` (for `[NeZero n]`). -/
def uniformQueuePMF (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ => (n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)])

/-- Evaluation of `uniformQueuePMF`. -/
theorem uniformQueuePMF_apply (n : ℕ) [NeZero n] (q : Fin n) :
    uniformQueuePMF n q = (n : ℝ≥0∞)⁻¹ := by
  unfold uniformQueuePMF
  exact PMF.ofFintype_apply _ q

/-- Measure of a finite subset under `(uniformQueuePMF n).toMeasure`. -/
theorem uniformQueuePMF_toMeasure_finset (n : ℕ) [NeZero n] (s : Finset (Fin n)) :
    (uniformQueuePMF n).toMeasure (s : Set (Fin n)) = (s.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_finset]
  simp only [uniformQueuePMF_apply, Finset.sum_const, nsmul_eq_mul]

/-- Initial random partition of `ℕ` into `n` queues: every element `x ∈ ℕ` is assigned
independently and uniformly at random to a queue in `Fin n` (`main.tex`, line 172). -/
def initAssignMeasure (n : ℕ) [NeZero n] : Measure (ℕ → Fin n) :=
  Measure.infinitePi fun _ => (uniformQueuePMF n).toMeasure

/-- `initAssignMeasure n` is a probability measure. -/
instance isProbabilityMeasure_initAssignMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (initAssignMeasure n) := by
  unfold initAssignMeasure
  infer_instance

/-- Measure of a finite-support product cylinder under `initAssignMeasure n`. -/
theorem initAssignMeasure_pi (n : ℕ) [NeZero n] (s : Finset ℕ) (t : ℕ → Finset (Fin n)) :
    initAssignMeasure n (Set.pi (s : Set ℕ) fun x => (t x : Set (Fin n))) =
      ∏ x ∈ s, ((t x).card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  unfold initAssignMeasure
  rw [Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
  refine Finset.prod_congr rfl fun x _ => uniformQueuePMF_toMeasure_finset n (t x)

/-- I.i.d. sequence of deletion index choices `i*_s ~ σ` (`main.tex`, line 178). -/
def choiceSeqMeasure {n : ℕ} (σ : PMF (Fin n)) : Measure (ℕ → Fin n) :=
  Measure.infinitePi fun _ => σ.toMeasure

/-- `choiceSeqMeasure σ` is a probability measure. -/
instance isProbabilityMeasure_choiceSeqMeasure {n : ℕ} (σ : PMF (Fin n)) :
    IsProbabilityMeasure (choiceSeqMeasure σ) := by
  unfold choiceSeqMeasure
  infer_instance

/-- `choiceSeqMeasure σ` equals `Measure.infinitePi (fun _ => σ.toMeasure)`. -/
theorem choiceSeqMeasure_eq_infinitePi {n : ℕ} (σ : PMF (Fin n)) :
    choiceSeqMeasure σ = Measure.infinitePi fun _ => σ.toMeasure := by rfl

/-- Joint probability space `(assignment, choices)` for the `σ`-MultiQueue. -/
def multiQueueMeasure {n : ℕ} [NeZero n] (σ : PMF (Fin n)) :
    Measure ((ℕ → Fin n) × (ℕ → Fin n)) :=
  (initAssignMeasure n).prod (choiceSeqMeasure σ)

/-- `multiQueueMeasure σ` equals `(initAssignMeasure n).prod (choiceSeqMeasure σ)`. -/
theorem multiQueueMeasure_eq_prod {n : ℕ} [NeZero n] (σ : PMF (Fin n)) :
    multiQueueMeasure σ = (initAssignMeasure n).prod (choiceSeqMeasure σ) := by rfl

/-- `multiQueueMeasure σ` is a probability measure. -/
instance isProbabilityMeasure_multiQueueMeasure {n : ℕ} [NeZero n] (σ : PMF (Fin n)) :
    IsProbabilityMeasure (multiQueueMeasure σ) := by
  unfold multiQueueMeasure
  infer_instance

/-- Event that every queue receives infinitely many elements from `ℕ` (`main.tex`, footnote 2,
line 173). -/
def HasInfiniteQueues {n : ℕ} (c : ℕ → Fin n) : Prop :=
  ∀ q : Fin n, ∀ M : ℕ, ∃ x ≥ M, c x = q

/-- Characterization of `HasInfiniteQueues`. -/
theorem hasInfiniteQueues_iff {n : ℕ} (c : ℕ → Fin n) :
    HasInfiniteQueues c ↔ ∀ q : Fin n, ∀ M : ℕ, ∃ x ≥ M, c x = q := Iff.rfl

/-- Almost surely under `initAssignMeasure n`, every queue receives infinitely many elements
(`main.tex`, footnote 2). -/
theorem ae_hasInfiniteQueues (n : ℕ) [NeZero n] :
    ∀ᵐ c ∂(initAssignMeasure n), HasInfiniteQueues c := by
  unfold HasInfiniteQueues
  rw [ae_all_iff]
  intro q
  rw [ae_all_iff]
  intro M
  have hnull : initAssignMeasure n {c : ℕ → Fin n | ∀ x ≥ M, c x ≠ q} = 0 := by
    have hle : ∀ K : ℕ, initAssignMeasure n {c : ℕ → Fin n | ∀ x ≥ M, c x ≠ q} ≤
        (((n - 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ K := by
      intro K
      let I : Finset ℕ := Finset.Ico M (M + K)
      let S : Finset (Fin n) := Finset.univ.erase q
      have hsub : {c : ℕ → Fin n | ∀ x ≥ M, c x ≠ q} ⊆
          Set.pi (I : Set ℕ) (fun _ => (S : Set (Fin n))) := by
        intro c hc x hx
        simp only [I, Finset.coe_Ico, Set.mem_Ico] at hx
        simp only [S, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        exact hc x hx.1
      calc
        initAssignMeasure n {c : ℕ → Fin n | ∀ x ≥ M, c x ≠ q}
            ≤ initAssignMeasure n (Set.pi (I : Set ℕ) (fun _ => (S : Set (Fin n)))) :=
              measure_mono hsub
        _ = ∏ _x ∈ I, (uniformQueuePMF n).toMeasure (S : Set (Fin n)) := by
              unfold initAssignMeasure
              exact Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete
        _ = (((n - 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ K := by
              rw [uniformQueuePMF_toMeasure_finset]
              have hcard : S.card = n - 1 := by
                simp [S, Finset.card_erase_of_mem]
              have hIcard : I.card = K := by simp [I]
              rw [hcard, Finset.prod_const, hIcard]
    have hlt1 : (((n - 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) < 1 := by
      have hn : 0 < n := NeZero.pos n
      rw [← div_eq_mul_inv, ENNReal.div_lt_iff
        (Or.inl (Nat.cast_ne_zero.mpr hn.ne')) (Or.inl (ENNReal.natCast_ne_top n)), one_mul]
      exact (Nat.cast_lt (α := ℝ≥0∞)).mpr (Nat.sub_lt hn Nat.one_pos)
    have htend :
        Tendsto (fun K : ℕ => (((n - 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ K) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le
  rw [ae_iff]
  convert hnull using 2
  ext c
  simp

/-- Top-element (minimum remaining element) of queue `q` given assignment `c` and deleted
finset `deleted`. -/
def queueTop {n : ℕ} (c : ℕ → Fin n) (deleted : Finset ℕ) (q : Fin n) : ℕ :=
  sInf {x : ℕ | c x = q ∧ x ∉ deleted}

/-- Under `HasInfiniteQueues c`, every queue `q` has a remaining element outside any finset. -/
theorem HasInfiniteQueues.nonempty_remaining {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) (q : Fin n) :
    {x : ℕ | c x = q ∧ x ∉ deleted}.Nonempty := by
  let M := (deleted.sup id) + 1
  obtain ⟨x, hxM, hcx⟩ := hc q M
  refine ⟨x, hcx, fun hmem => ?_⟩
  have hle : x ≤ deleted.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Under `HasInfiniteQueues c`, `queueTop c deleted q` belongs to queue `q` and is not deleted. -/
theorem HasInfiniteQueues.queueTop_mem {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) (q : Fin n) :
    c (queueTop c deleted q) = q ∧ queueTop c deleted q ∉ deleted :=
  Nat.sInf_mem (hc.nonempty_remaining deleted q)

/-- No remaining element smaller than `queueTop c deleted q` belongs to queue `q`. -/
theorem HasInfiniteQueues.queueTop_le {n : ℕ} {c : ℕ → Fin n} (_hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) {q : Fin n} {x : ℕ} (hcx : c x = q) (hx : x ∉ deleted) :
    queueTop c deleted q ≤ x :=
  Nat.sInf_le ⟨hcx, hx⟩

/-- Under `HasInfiniteQueues c`, distinct queues have distinct top-elements. -/
theorem HasInfiniteQueues.queueTop_injective {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) :
    Function.Injective (queueTop c deleted) := by
  intro q₁ q₂ h
  have h1 := (hc.queueTop_mem deleted q₁).1
  have h2 := (hc.queueTop_mem deleted q₂).1
  rw [h] at h1
  exact h1.symm.trans h2

/-- Sorted top-elements `min Q₁ < min Q₂ < … < min Qₙ` given assignment `c` and deleted set
`deleted` (defaults to `Fin.val` on the null set `¬ HasInfiniteQueues c`). -/
def topElem {n : ℕ} (c : ℕ → Fin n) (deleted : Finset ℕ) : Fin n → ℕ :=
  by
    classical
    exact if h : (Finset.univ.image (queueTop c deleted)).card = n then
      (Finset.univ.image (queueTop c deleted)).orderEmbOfFin h
    else
      Fin.val

/-- Under `HasInfiniteQueues c`, `topElem c deleted` is the canonical `orderEmbOfFin` of the
`n`-element finset of queue tops. -/
private theorem HasInfiniteQueues.topElem_eq_orderEmbOfFin {n : ℕ} {c : ℕ → Fin n}
    (hc : HasInfiniteQueues c) (deleted : Finset ℕ) :
    ∃ hcard : (Finset.univ.image (queueTop c deleted)).card = n,
      topElem c deleted = (Finset.univ.image (queueTop c deleted)).orderEmbOfFin hcard := by
  classical
  have hcard : (Finset.univ.image (queueTop c deleted)).card = n := by
    rw [Finset.card_image_of_injective _ (hc.queueTop_injective deleted), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  unfold topElem
  simp only [hcard, ↓reduceDIte]

/-- Under `HasInfiniteQueues c`, `topElem c deleted` is strictly increasing. -/
theorem HasInfiniteQueues.strictMono_topElem {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) :
    StrictMono (topElem c deleted) := by
  obtain ⟨hcard, htop⟩ := hc.topElem_eq_orderEmbOfFin deleted
  rw [htop]
  exact ((Finset.univ.image (queueTop c deleted)).orderEmbOfFin hcard).strictMono

/-- Under `HasInfiniteQueues c`, the range of `topElem c deleted` is the set of queue tops. -/
theorem HasInfiniteQueues.topElem_mem_image {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) (i : Fin n) :
    topElem c deleted i ∈ Finset.univ.image (queueTop c deleted) := by
  obtain ⟨hcard, htop⟩ := hc.topElem_eq_orderEmbOfFin deleted
  rw [htop]
  exact Finset.orderEmbOfFin_mem _ hcard i

/-- Under `HasInfiniteQueues c`, every `topElem c deleted i` is not deleted and equals
`queueTop c deleted (c (topElem c deleted i))`. -/
theorem HasInfiniteQueues.topElem_spec {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) (i : Fin n) :
    topElem c deleted i ∉ deleted ∧
      queueTop c deleted (c (topElem c deleted i)) = topElem c deleted i := by
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hc.topElem_mem_image deleted i)
  have hmem := hc.queueTop_mem deleted q
  rw [hq] at hmem
  exact ⟨hmem.2, by rw [hmem.1, hq]⟩

/-- Under `HasInfiniteQueues c`, every element of `Finset.univ.image (queueTop c deleted)` is in
the range of `topElem c deleted`. -/
theorem HasInfiniteQueues.exists_topElem_eq {n : ℕ} {c : ℕ → Fin n} (hc : HasInfiniteQueues c)
    (deleted : Finset ℕ) {x : ℕ} (hx : x ∈ Finset.univ.image (queueTop c deleted)) :
    ∃ j : Fin n, topElem c deleted j = x := by
  obtain ⟨hcard, htop⟩ := hc.topElem_eq_orderEmbOfFin deleted
  rw [htop]
  have hmem_set : x ∈ Set.range ((Finset.univ.image (queueTop c deleted)).orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact hmem_set

/-- Sequence of deleted elements after `s` steps of the concrete `σ`-MultiQueue (`main.tex`,
lines 177–181). -/
def deletedSet {n : ℕ} (c ch : ℕ → Fin n) : ℕ → Finset ℕ
  | 0 => ∅
  | s + 1 => insert (topElem c (deletedSet c ch s) (ch s)) (deletedSet c ch s)

/-- Base equation `deletedSet c ch 0 = ∅`. -/
@[simp]
theorem deletedSet_zero {n : ℕ} (c ch : ℕ → Fin n) : deletedSet c ch 0 = ∅ := by rfl

/-- Step equation for `deletedSet`: inserting `topElem c (deletedSet c ch s) (ch s)`. -/
theorem deletedSet_succ {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) :
    deletedSet c ch (s + 1) =
      insert (topElem c (deletedSet c ch s) (ch s)) (deletedSet c ch s) := by rfl

/-- Sorted top-elements `(min Q₁^{(s)}, …, min Qₙ^{(s)})` after `s` deletions. -/
def topElemSeq {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) : Fin n → ℕ :=
  topElem c (deletedSet c ch s)

/-- Equation `topElemSeq c ch s = topElem c (deletedSet c ch s)`. -/
theorem topElemSeq_eq {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) :
    topElemSeq c ch s = topElem c (deletedSet c ch s) := by rfl

/-- Rank `r_i^{(s)}` of the `i`-th top-element among all remaining elements `ℕ \ deletedSet`
after `s` deletions (`main.tex`, line 181). -/
def topRank {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) (i : Fin n) : ℕ :=
  1 + ((Finset.range (topElemSeq c ch s i)).filter (· ∉ deletedSet c ch s)).card

/-- Equation for `topRank`. -/
theorem topRank_eq {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) (i : Fin n) :
    topRank c ch s i =
      1 + ((Finset.range (topElemSeq c ch s i)).filter (· ∉ deletedSet c ch s)).card := by rfl

/-- Rank error `E^{(s)} = r_{i*_s}^{(s)} - 1` exhibited by the deletion in step `s`
(`main.tex`, Corollary `cor:expected-rank-error`, line 208). -/
def rankError {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) : ℕ :=
  topRank c ch s (ch s) - 1

/-- Equation for `rankError`. -/
theorem rankError_eq {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) :
    rankError c ch s = topRank c ch s (ch s) - 1 := by rfl

/-- Gap vector `d^{(s)} ∈ State n` with `d_i^{(s)} = r_{i+1}^{(s)} - r_i^{(s)} - 1`
(`main.tex`, line 417). -/
def gapState {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) : State n :=
  fun i => topRank c ch s ⟨i.1 + 1, by omega⟩ - topRank c ch s ⟨i.1, by omega⟩ - 1

/-- Coordinate equation for `gapState`. -/
theorem gapState_apply {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) (i : Fin (n - 1)) :
    gapState c ch s i =
      topRank c ch s ⟨i.1 + 1, by omega⟩ - topRank c ch s ⟨i.1, by omega⟩ - 1 := by rfl

/-- Initial gap-state distribution at step `0` (before any deletions). -/
def initGapMeasure (n : ℕ) [NeZero n] : Measure (State n) :=
  (initAssignMeasure n).map (fun c => gapState c (fun _ => ⟨0, NeZero.pos n⟩) 0)

/-- `initGapMeasure n` unfolds to the pushforward of `initAssignMeasure n` by step-0 `gapState`. -/
theorem initGapMeasure_eq_map (n : ℕ) [NeZero n] :
    initGapMeasure n =
      (initAssignMeasure n).map (fun c => gapState c (fun _ => ⟨0, NeZero.pos n⟩) 0) := by rfl

/-- `deletedSet c ch s` depends only on the first `s` deletion choices `ch 0, …, ch (s - 1)`. -/
theorem deletedSet_congr_ch {n : ℕ} (c ch₁ ch₂ : ℕ → Fin n) :
    ∀ s : ℕ, (∀ t < s, ch₁ t = ch₂ t) → deletedSet c ch₁ s = deletedSet c ch₂ s
  | 0, _ => rfl
  | s + 1, h => by
    have hs := deletedSet_congr_ch c ch₁ ch₂ s (fun t ht => h t (Nat.lt_succ_of_lt ht))
    simp only [deletedSet, hs, h s (Nat.lt_succ_self s)]

/-- `gapState c ch s` depends only on the first `s` deletion choices `ch 0, …, ch (s - 1)`. -/
theorem gapState_congr_ch {n : ℕ} (c ch₁ ch₂ : ℕ → Fin n) (s : ℕ)
    (h : ∀ t < s, ch₁ t = ch₂ t) :
    gapState c ch₁ s = gapState c ch₂ s := by
  have hs := deletedSet_congr_ch c ch₁ ch₂ s h
  unfold gapState topRank topElemSeq
  simp only [hs]

/-- Under `HasInfiniteQueues c`, `ranksOfState (gapState c ch s) = topRank c ch s`. -/
theorem HasInfiniteQueues.ranksOfState_gapState {n : ℕ} {c ch : ℕ → Fin n}
    (hc : HasInfiniteQueues c) (s : ℕ) :
    ranksOfState (gapState c ch s) = topRank c ch s := by
  funext i
  have haux : ∀ (k : ℕ) (hk : k < n),
      ranksOfState (gapState c ch s) ⟨k, hk⟩ = topRank c ch s ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [ranksOfState_zero]
      unfold topRank
      have hempty : (Finset.range (topElemSeq c ch s ⟨0, hk⟩)).filter
          (· ∉ deletedSet c ch s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Finset.mem_range] at hx
        by_contra hnot
        have hle1 : queueTop c (deletedSet c ch s) (c x) ≤ x :=
          hc.queueTop_le (deletedSet c ch s) rfl hnot
        have hmem_img : queueTop c (deletedSet c ch s) (c x) ∈
            Finset.univ.image (queueTop c (deletedSet c ch s)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        classical
        have hcard : (Finset.univ.image (queueTop c (deletedSet c ch s))).card = n := by
          rw [Finset.card_image_of_injective _ (hc.queueTop_injective _), Finset.card_univ,
            Fintype.card_fin]
        obtain ⟨j, hj⟩ :
            ∃ j : Fin n, topElemSeq c ch s j = queueTop c (deletedSet c ch s) (c x) := by
          unfold topElemSeq topElem
          simp only [hcard, ↓reduceDIte]
          have hmem_set : queueTop c (deletedSet c ch s) (c x) ∈ Set.range
              ((Finset.univ.image (queueTop c (deletedSet c ch s))).orderEmbOfFin hcard) := by
            rw [Finset.range_orderEmbOfFin]
            exact hmem_img
          exact hmem_set
        have hle0 : topElemSeq c ch s ⟨0, hk⟩ ≤ topElemSeq c ch s j :=
          (hc.strictMono_topElem (deletedSet c ch s)).monotone
            (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
        omega
      rw [hempty, Finset.card_empty]
    | succ k ih =>
      intro hk
      rw [ranksOfState_succ (gapState c ch s) ⟨k, by omega⟩, ih (by omega)]
      have hlt_top : topElemSeq c ch s ⟨k, by omega⟩ < topElemSeq c ch s ⟨k + 1, hk⟩ :=
        hc.strictMono_topElem (deletedSet c ch s) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hnot_del : topElemSeq c ch s ⟨k, by omega⟩ ∉ deletedSet c ch s :=
        (hc.topElem_spec (deletedSet c ch s) ⟨k, by omega⟩).1
      have hcard_lt :
          ((Finset.range (topElemSeq c ch s ⟨k, by omega⟩)).filter
              (· ∉ deletedSet c ch s)).card <
            ((Finset.range (topElemSeq c ch s ⟨k + 1, hk⟩)).filter
              (· ∉ deletedSet c ch s)).card := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨hx.1.trans hlt_top, hx.2⟩
        · intro hsub
          have hmem : topElemSeq c ch s ⟨k, by omega⟩ ∈
              (Finset.range (topElemSeq c ch s ⟨k + 1, hk⟩)).filter (· ∉ deletedSet c ch s) := by
            simp [Finset.mem_filter, Finset.mem_range, hlt_top, hnot_del]
          have := hsub hmem
          simp [Finset.mem_filter, Finset.mem_range] at this
      have hlt_rank : topRank c ch s ⟨k, by omega⟩ < topRank c ch s ⟨k + 1, hk⟩ := by
        unfold topRank; omega
      change topRank c ch s ⟨k, by omega⟩ +
          (topRank c ch s ⟨k + 1, hk⟩ - topRank c ch s ⟨k, by omega⟩ - 1) + 1 =
        topRank c ch s ⟨k + 1, hk⟩
      omega
  exact haux i.1 i.2

/-! ### Measurability of concrete MultiQueue observables -/

/-- For fixed `deleted` and `q`, `c ↦ queueTop c deleted q` is measurable. -/
private theorem measurable_queueTop {n : ℕ} (deleted : Finset ℕ) (q : Fin n) :
    Measurable (fun c : ℕ → Fin n => queueTop c deleted q) := by
  refine measurable_to_countable' fun m => ?_
  by_cases hm : m = 0
  · subst hm
    have hset : (fun c : ℕ → Fin n => queueTop c deleted q) ⁻¹' {0} =
        ({c : ℕ → Fin n | c 0 = q ∧ 0 ∉ deleted} ∪
          ⋂ x : ℕ, {c : ℕ → Fin n | x ∉ deleted → c x ≠ q}) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iInter]
      unfold queueTop
      constructor
      · intro h
        by_cases hne : {x : ℕ | c x = q ∧ x ∉ deleted}.Nonempty
        · left
          have hmem := Nat.sInf_mem hne
          rwa [h] at hmem
        · right
          intro x hx hcx
          exact hne ⟨x, hcx, hx⟩
      · rintro (⟨h0, hnd⟩ | hall)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨h0, hnd⟩)
        · have hemp : {x : ℕ | c x = q ∧ x ∉ deleted} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            exact fun hcx hx => hall x hx hcx
          rw [hemp, Nat.sInf_empty]
    have hcoord : ∀ y : ℕ, MeasurableSet {c : ℕ → Fin n | c y = q} := fun y =>
      (measurable_pi_apply y : Measurable fun c : ℕ → Fin n => c y) (MeasurableSet.singleton q)
    rw [hset]
    refine MeasurableSet.union ?_ (MeasurableSet.iInter fun x => ?_)
    · by_cases h0 : (0 : ℕ) ∉ deleted
      · convert hcoord 0 using 1
        ext c; simp [h0]
      · convert MeasurableSet.empty using 1
        ext c; simp [h0]
    · by_cases hx : x ∉ deleted
      · convert (hcoord x).compl using 1
        ext c; simp [hx]
      · convert MeasurableSet.univ using 1
        ext c; simp [hx]
  · have hcoord : ∀ y : ℕ, MeasurableSet {c : ℕ → Fin n | c y = q} := fun y =>
      (measurable_pi_apply y : Measurable fun c : ℕ → Fin n => c y) (MeasurableSet.singleton q)
    have hset : (fun c : ℕ → Fin n => queueTop c deleted q) ⁻¹' {m} =
        ({c : ℕ → Fin n | c m = q ∧ m ∉ deleted} ∩
          ⋂ x ∈ (Finset.range m : Set ℕ), {c : ℕ → Fin n | x ∉ deleted → c x ≠ q}) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Finset.mem_coe, Finset.mem_range]
      unfold queueTop
      constructor
      · intro h
        have hne : {x : ℕ | c x = q ∧ x ∉ deleted}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Nat.sInf_empty] at h
          exact hm h.symm
        have hmem := Nat.sInf_mem hne
        rw [h] at hmem
        refine ⟨hmem, fun x hxm hx hcx => ?_⟩
        have hle : sInf {x : ℕ | c x = q ∧ x ∉ deleted} ≤ x := Nat.sInf_le ⟨hcx, hx⟩
        omega
      · rintro ⟨⟨hcm, hmd⟩, hall⟩
        apply le_antisymm (Nat.sInf_le (s := {x : ℕ | c x = q ∧ x ∉ deleted}) ⟨hcm, hmd⟩)
        refine le_csInf (s := {x : ℕ | c x = q ∧ x ∉ deleted}) ⟨m, hcm, hmd⟩ ?_
        rintro x ⟨hcx, hx⟩
        by_contra hlt
        exact hall x (by omega) hx hcx
    rw [hset]
    refine MeasurableSet.inter ?_
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun x _ => ?_)
    · by_cases hmd : m ∉ deleted
      · convert hcoord m using 1
        ext c; simp [hmd]
      · convert MeasurableSet.empty using 1
        ext c; simp [hmd]
    · by_cases hx : x ∉ deleted
      · convert (hcoord x).compl using 1
        ext c; simp [hx]
      · convert MeasurableSet.univ using 1
        ext c; simp [hx]

/-- For fixed `deleted`, `c ↦ topElem c deleted` is measurable. -/
private theorem measurable_topElem {n : ℕ} (deleted : Finset ℕ) :
    Measurable (fun c : ℕ → Fin n => topElem c deleted) := by
  have hq : Measurable (fun c : ℕ → Fin n => fun q : Fin n => queueTop c deleted q) :=
    measurable_pi_iff.mpr (measurable_queueTop deleted)
  let F : (Fin n → ℕ) → (Fin n → ℕ) := fun f =>
    by
      classical
      exact if h : (Finset.univ.image f).card = n then
        (Finset.univ.image f).orderEmbOfFin h
      else
        Fin.val
  have hF : Measurable F := measurable_of_countable F
  exact hF.comp hq

/-- Joint measurability of `deletedSet` at step `s`. -/
theorem measurable_deletedSet {n : ℕ} (s : ℕ) :
    Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => deletedSet ω.1 ω.2 s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    refine measurable_to_countable' fun D => ?_
    have hset :
        (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => deletedSet ω.1 ω.2 (s + 1)) ⁻¹' {D} =
          ⋃ (D₀ : Finset ℕ), ⋃ (i : Fin n),
            ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => deletedSet ω.1 ω.2 s) ⁻¹' {D₀} ∩
              (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => ω.2 s) ⁻¹' {i} ∩
              (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => insert (topElem ω.1 D₀ i) D₀) ⁻¹' {D}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨deletedSet ω.1 ω.2 s, ω.2 s, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨D₀, i, ⟨rfl, rfl⟩, h⟩
        exact h
    rw [hset]
    refine MeasurableSet.iUnion fun D₀ => MeasurableSet.iUnion fun i => ?_
    refine MeasurableSet.inter (MeasurableSet.inter (ih (MeasurableSet.singleton D₀))
      (((measurable_pi_apply s).comp measurable_snd) (MeasurableSet.singleton i))) ?_
    have hm : Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => insert (topElem ω.1 D₀ i) D₀) :=
      (measurable_of_countable (fun x : ℕ => insert x D₀)).comp
        (((measurable_pi_apply i).comp (measurable_topElem D₀)).comp measurable_fst)
    exact hm (MeasurableSet.singleton D)

/-- Joint measurability of `topElemSeq` at step `s`. -/
theorem measurable_topElemSeq {n : ℕ} (s : ℕ) :
    Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => topElemSeq ω.1 ω.2 s) := by
  refine measurable_to_countable' fun f => ?_
  have hset :
      (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => topElemSeq ω.1 ω.2 s) ⁻¹' {f} =
        ⋃ (D : Finset ℕ),
          ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => deletedSet ω.1 ω.2 s) ⁻¹' {D} ∩
            (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => topElem ω.1 D) ⁻¹' {f}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨deletedSet ω.1 ω.2 s, rfl, h⟩
    · rintro ⟨D, rfl, h⟩; exact h
  rw [hset]
  exact MeasurableSet.iUnion fun D =>
    MeasurableSet.inter ((measurable_deletedSet s) (MeasurableSet.singleton D))
      (((measurable_topElem D).comp measurable_fst) (MeasurableSet.singleton f))

/-- Joint measurability of `topRank` at step `s`. -/
theorem measurable_topRank {n : ℕ} (s : ℕ) :
    Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => topRank ω.1 ω.2 s) := by
  have hpair : Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) =>
      (topElemSeq ω.1 ω.2 s, deletedSet ω.1 ω.2 s)) :=
    (measurable_topElemSeq s).prodMk (measurable_deletedSet s)
  let F : (Fin n → ℕ) × Finset ℕ → (Fin n → ℕ) :=
    fun p i => 1 + ((Finset.range (p.1 i)).filter (· ∉ p.2)).card
  exact (measurable_of_countable F).comp hpair

/-- Joint measurability of `gapState` at step `s`. -/
theorem measurable_gapState {n : ℕ} (s : ℕ) :
    Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => gapState ω.1 ω.2 s) := by
  let G : (Fin n → ℕ) → State n :=
    fun r i => r ⟨i.1 + 1, by omega⟩ - r ⟨i.1, by omega⟩ - 1
  exact (measurable_of_countable G).comp (measurable_topRank s)

/-- Joint measurability of `rankError` at step `s`. -/
theorem measurable_rankError {n : ℕ} (s : ℕ) :
    Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => rankError ω.1 ω.2 s) := by
  have hpair : Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) =>
      (topRank ω.1 ω.2 s, ω.2 s)) :=
    (measurable_topRank s).prodMk ((measurable_pi_apply s).comp measurable_snd)
  exact (measurable_of_countable (fun p : (Fin n → ℕ) × Fin n => p.1 p.2 - 1)).comp hpair

/-- Measurability of `c ↦ gapState c ch s` for fixed `ch`. -/
theorem measurable_gapState_assign {n : ℕ} (ch : ℕ → Fin n) (s : ℕ) :
    Measurable (fun c : ℕ → Fin n => gapState c ch s) := by
  change Measurable ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => gapState ω.1 ω.2 s) ∘
    fun c : ℕ → Fin n => (c, ch))
  exact (measurable_gapState s).comp (measurable_id.prodMk measurable_const)

/-- `initGapMeasure n` is a probability measure. -/
instance isProbabilityMeasure_initGapMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (initGapMeasure n) := by
  unfold initGapMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_gapState_assign _ 0).aemeasurable).mpr inferInstance


end Papers.arxiv_2410_08714
