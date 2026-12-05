module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.HoldemTurnCounts
public import Papers.arxiv_2409_03607.HoldemTurnData
public import Papers.arxiv_2409_03607.HoldemTurnHandClass
public import Papers.arxiv_2409_03607.PokerHands
public import TauCeti.Probability.Exchangeability.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Example 3 Sample Space, Exchangeability, Marginals, and Single-Run Variance

This module formalizes the concrete `n`-run sample space `turnValidRuns n` (`1 ≤ n`,
`2 * n ≤ 45`) and its uniform probability measure `turnRunsMeasure n`, the actual `bestHand7`
return variables `ex2Return`, exchangeability across the `n` runs, single-run return distribution
(`139 / 990`, `0`, `851 / 990`), expectation (`139 / 990`), and variance (`118289 / 980100`)
from Section 2.2 of `arXiv:2409.03607`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `turnValidRunsIn`, `turnValidRuns`, `turnRunCount`, `turnRunsMeasure`: concrete `n`-run sample
  space of ordered `n`-tuples of pairwise disjoint 2-card turn-river boards from `ex2Rem45` and its
  uniform probability measure (`1 ≤ n`, `2 * n ≤ 45`).
- `ex2BoardReturn`, `ex2Return`, `isExchangeable_ex2Return`, `exchangeableAt_ex2Return`: actual
  `bestHand7` return random variables and exchangeability across the `n` runs.
- `ex2Return_dist`, `integral_ex2Return`, `variance_ex2Return`: marginal distribution
  (`139 / 990`, `0`, `851 / 990`) and single-run mean and variance (`118289 / 980100`).
- Helper APIs `map_turnRunsMeasure_pair`, `ex2BoardReturn_eq_one_iff`,
  `ex2BoardReturn_zero_or_one`, `memLp_ex2Return`, `integral_const_mul_indicator_eq`,
  `inv_card_mul_sum_const_indicator`: reusable measure and marginal lemmas.

## Axioms and verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Concrete `n`-Run Sample Space, Marginalization, and Exchangeability -/

/-- All sequences of `n` pairwise disjoint 2-card turn-river boards dealt without replacement from
`S`. -/
def turnValidRunsIn (S : Finset Card) (n : ℕ) : Finset (Fin n → Finset Card) :=
  (Fintype.piFinset fun _ : Fin n ↦ S.powersetCard 2).filter
    (fun b ↦ ∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j))

theorem turnValidRunsIn_def (S : Finset Card) (n : ℕ) :
    turnValidRunsIn S n =
      (Fintype.piFinset fun _ : Fin n ↦ S.powersetCard 2).filter
        (fun b ↦ ∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  rfl

@[simp]
theorem mem_turnValidRunsIn_iff {S : Finset Card} {n : ℕ} {b : Fin n → Finset Card} :
    b ∈ turnValidRunsIn S n ↔
      (∀ i, b i ∈ S.powersetCard 2) ∧ (∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  simp [turnValidRunsIn_def]

/-- All valid `n`-run turn-river deals from the `45` unseen cards `ex2Rem45`. -/
def turnValidRuns (n : ℕ) : Finset (Fin n → Finset Card) :=
  turnValidRunsIn ex2Rem45 n

theorem turnValidRuns_def (n : ℕ) : turnValidRuns n = turnValidRunsIn ex2Rem45 n := by rfl

@[simp]
theorem mem_turnValidRuns_iff {n : ℕ} {b : Fin n → Finset Card} :
    b ∈ turnValidRuns n ↔
      (∀ i, b i ∈ ex2Rem45.powersetCard 2) ∧ (∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  rw [turnValidRuns_def, mem_turnValidRunsIn_iff]

/-- Number of `n`-tuples of pairwise disjoint 2-card subsets from an `N`-card set. -/
@[expose]
def turnRunCount (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => N.choose 2 * turnRunCount (N - 2) n

private lemma turnRunCount_pos {N n : ℕ} (h : 2 * n ≤ N) : 0 < turnRunCount N n := by
  induction n generalizing N with
  | zero => simp [turnRunCount]
  | succ n ih =>
    rw [turnRunCount]
    exact mul_pos (Nat.choose_pos (by omega)) (ih (by omega))

theorem turnValidRunsIn_card (S : Finset Card) (n : ℕ) :
    (turnValidRunsIn S n).card = turnRunCount S.card n := by
  induction n generalizing S with
  | zero =>
    have hu : turnValidRunsIn S 0 = Finset.univ := by
      ext b
      simp only [mem_turnValidRunsIn_iff, mem_univ, iff_true]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [hu, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_zero, turnRunCount]
  | succ n ih =>
    rw [turnRunCount, ← Finset.card_powersetCard 2 S]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b ↦ b 0) (t := S.powersetCard 2)
      fun b hb ↦ (mem_turnValidRunsIn_iff.mp hb).1 0]
    have hfib : ∀ b₀ ∈ S.powersetCard 2,
        ((turnValidRunsIn S (n + 1)).filter (fun b ↦ b 0 = b₀)).card =
          turnRunCount (S.card - 2) n := by
      intro b₀ hb₀
      have hsub0 := (mem_powersetCard.mp hb₀).1
      have hcard0 := (mem_powersetCard.mp hb₀).2
      rw [← hcard0, ← card_sdiff_of_subset hsub0, ← ih (S \ b₀)]
      refine Finset.card_bij (fun b _ i ↦ b i.succ) ?_ ?_ ?_
      · intro b hb
        simp only [mem_filter, mem_turnValidRunsIn_iff] at hb
        refine mem_turnValidRunsIn_iff.mpr
          ⟨fun i ↦ ?_, fun i j hij ↦ hb.1.2 i.succ j.succ (by simpa)⟩
        have hbi := mem_powersetCard.mp (hb.1.1 i.succ)
        have hdisj : Disjoint (b 0) (b i.succ) := hb.1.2 0 i.succ (Fin.succ_ne_zero i).symm
        rw [hb.2] at hdisj
        exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hbi.1, hdisj.symm⟩, hbi.2⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [mem_filter] at hb₁ hb₂
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [hb₁.2, hb₂.2]
        · exact congr_fun heq j
      · intro b' hb'
        have hb'' := mem_turnValidRunsIn_iff.mp hb'
        refine ⟨Fin.cons b₀ b', mem_filter.mpr ⟨mem_turnValidRunsIn_iff.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · intro i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simpa using hb₀
          · have hj := mem_powersetCard.mp (hb''.1 j)
            exact mem_powersetCard.mpr ⟨hj.1.trans sdiff_subset, hj.2⟩
        · intro i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · exact (subset_sdiff.mp (mem_powersetCard.mp (hb''.1 j')).1).2.symm
          · exact (subset_sdiff.mp (mem_powersetCard.mp (hb''.1 i')).1).2
          · exact hb''.2 i' j' (by intro h; exact hij (congrArg Fin.succ h))
        · funext j; simp
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

theorem turnValidRuns_card (n : ℕ) : (turnValidRuns n).card = turnRunCount 45 n := by
  rw [turnValidRuns_def, turnValidRunsIn_card, ex2Rem45_card]

theorem turnValidRuns_card_one : (turnValidRuns 1).card = 990 := by
  rw [turnValidRuns_card]
  decide

theorem turnValidRuns_card_two : (turnValidRuns 2).card = 893970 := by
  rw [turnValidRuns_card]
  decide

theorem turnValidRuns_nonempty {n : ℕ} (hn : 2 * n ≤ 45) : (turnValidRuns n).Nonempty := by
  rw [← card_pos, turnValidRuns_card]
  exact turnRunCount_pos hn

/-- Uniform probability measure on all valid `n`-run turn-river deals from `ex2Rem45`. -/
noncomputable def turnRunsMeasure (n : ℕ) : Measure (Fin n → Finset Card) :=
  uniformOn (turnValidRuns n : Set (Fin n → Finset Card))

theorem turnRunsMeasure_def (n : ℕ) :
    turnRunsMeasure n = uniformOn (turnValidRuns n : Set (Fin n → Finset Card)) := by
  rfl

theorem isProbabilityMeasure_turnRunsMeasure {n : ℕ} (hn : 2 * n ≤ 45) :
    IsProbabilityMeasure (turnRunsMeasure n) :=
  isProbabilityMeasure_uniformOn (turnValidRuns n).finite_toSet (turnValidRuns_nonempty hn)

private lemma map_uniformOn_of_eq_fiber_card {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β) (k : ℕ)
    (hk : 0 < k) (hf_mem : ∀ a ∈ A, f a ∈ B)
    (hf_card : ∀ b ∈ B, (A.filter (fun a ↦ f a = b)).card = k) :
    (uniformOn (A : Set α)).map f = uniformOn (B : Set β) := by
  classical
  have hAcard : A.card = B.card * k := by
    rw [Finset.card_eq_sum_card_fiberwise hf_mem, sum_congr rfl hf_card, sum_const, smul_eq_mul]
  have hae : AEMeasurable f (uniformOn (A : Set α)) := Finset.aemeasurable_uniformOn_finset A f
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton b),
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply_singleton]
  have hfeq : A.filter (fun a ↦ a ∈ f ⁻¹' {b}) = A.filter (fun a ↦ f a = b) := by
    ext a
    simp only [mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hfeq]
  split_ifs with hb
  · rw [hf_card b hb, hAcard]
    have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hk_ne),
      mul_assoc, ENNReal.inv_mul_cancel hk_ne (ENNReal.natCast_ne_top k), mul_one]
  · have hempty : A.filter (fun a ↦ f a = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hab
      exact hb (hab ▸ hf_mem a ha)
    rw [hempty, card_empty]
    simp

private lemma perm_map_turnRunsMeasure {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (turnRunsMeasure n).map (fun b i ↦ b (σ i)) = turnRunsMeasure n := by
  let f : (Fin n → Finset Card) → (Fin n → Finset Card) := fun b i ↦ b (σ i)
  have hbij : Set.BijOn f (turnValidRuns n : Set (Fin n → Finset Card))
      (turnValidRuns n : Set (Fin n → Finset Card)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      simp only [mem_coe, mem_turnValidRuns_iff] at hb ⊢
      exact ⟨fun i ↦ hb.1 (σ i), fun i j hij ↦ hb.2 (σ i) (σ j) (fun h ↦ hij (σ.injective h))⟩
    · intro b₁ _ b₂ _ heq
      funext i
      simpa [f] using congr_fun heq (σ.symm i)
    · intro b hb
      refine ⟨fun i ↦ b (σ.symm i), ?_, ?_⟩
      · simp only [mem_coe, mem_turnValidRuns_iff] at hb ⊢
        exact ⟨fun i ↦ hb.1 (σ.symm i),
          fun i j hij ↦ hb.2 (σ.symm i) (σ.symm j) (fun h ↦ hij (σ.symm.injective h))⟩
      · funext i; simp [f]
  exact hbij.map_uniformOn

private lemma map_turnRunsMeasure_prefix {m n : ℕ} (hmn : m ≤ n) (hn : 2 * n ≤ 45) :
    (turnRunsMeasure n).map (fun b (i : Fin m) ↦ b (Fin.castLE hmn i)) = turnRunsMeasure m := by
  let proj : (Fin n → Finset Card) → (Fin m → Finset Card) := fun b i ↦ b (Fin.castLE hmn i)
  refine map_uniformOn_of_eq_fiber_card (turnValidRuns n) (turnValidRuns m) proj
    (turnRunCount (45 - 2 * m) (n - m)) (turnRunCount_pos (by omega)) ?_ ?_
  · intro b hb
    simp only [mem_turnValidRuns_iff] at hb ⊢
    exact ⟨fun i ↦ hb.1 _,
      fun i j hij ↦ hb.2 _ _ (fun h ↦ hij (Fin.castLE_injective hmn h))⟩
  · intro bp hbp
    have hbp' := mem_turnValidRuns_iff.mp hbp
    let U : Finset Card := Finset.univ.biUnion bp
    have hU_sub : U ⊆ ex2Rem45 := by
      intro c hc
      rcases mem_biUnion.mp hc with ⟨i, _, hci⟩
      exact (mem_powersetCard.mp (hbp'.1 i)).1 hci
    have hU_card : U.card = 2 * m := by
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin m)) bp :=
        fun i _ j _ hij ↦ hbp'.2 i j hij
      rw [card_biUnion hdisj]
      simp_rw [fun i ↦ (mem_powersetCard.mp (hbp'.1 i)).2]
      simp [mul_comm]
    have hS_card : (ex2Rem45 \ U).card = 45 - 2 * m := by
      rw [card_sdiff_of_subset hU_sub, ex2Rem45_card, hU_card]
    rw [← hS_card, ← turnValidRunsIn_card (ex2Rem45 \ U) (n - m)]
    refine Finset.card_bij (fun b _ (j : Fin (n - m)) ↦ b ⟨m + j.val, by omega⟩) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_turnValidRuns_iff] at hb
      refine mem_turnValidRunsIn_iff.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · have hbj := mem_powersetCard.mp (hb.1.1 ⟨m + j.val, by omega⟩)
        refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hbj.1, ?_⟩, hbj.2⟩
        rw [disjoint_left]
        intro c hcb hcU
        rcases mem_biUnion.mp hcU with ⟨i, _, hci⟩
        have hbp_eq : bp i = b (Fin.castLE hmn i) := (congr_fun hb.2 i).symm
        rw [hbp_eq] at hci
        have hne : Fin.castLE hmn i ≠ ⟨m + j.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        exact (disjoint_left.mp (hb.1.2 _ _ hne)) hci hcb
      · refine hb.1.2 _ _ (fun h ↦ hij (Fin.ext ?_))
        have hv := congrArg Fin.val h; simp at hv; omega
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [mem_filter] at hb₁ hb₂
      funext i
      by_cases hi : i.val < m
      · have he1 : b₁ i = bp ⟨i.val, hi⟩ := congr_fun hb₁.2 ⟨i.val, hi⟩
        have he2 : b₂ i = bp ⟨i.val, hi⟩ := congr_fun hb₂.2 ⟨i.val, hi⟩
        rw [he1, he2]
      · have hi_eq : (⟨m + (i.val - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simpa [hi_eq] using congr_fun heq ⟨i.val - m, by omega⟩
    · intro b' hb'
      have hb'' := mem_turnValidRunsIn_iff.mp hb'
      let b : Fin n → Finset Card := fun i ↦
        if hi : i.val < m then bp ⟨i.val, hi⟩ else b' ⟨i.val - m, by omega⟩
      refine ⟨b, mem_filter.mpr ⟨mem_turnValidRuns_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        dsimp only [b]
        split_ifs with hi
        · exact hbp'.1 ⟨i.val, hi⟩
        · have hbj := mem_powersetCard.mp (hb''.1 ⟨i.val - m, by omega⟩)
          exact mem_powersetCard.mpr ⟨hbj.1.trans sdiff_subset, hbj.2⟩
      · intro i j hij
        dsimp only [b]
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · simp only [hi, hj, ↓reduceDIte]
          exact hbp'.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
            (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
        · simp only [hi, hj, ↓reduceDIte]
          have hbj := (subset_sdiff.mp (mem_powersetCard.mp (hb''.1 ⟨j.val - m, by omega⟩)).1).2
          rw [disjoint_left]
          intro c hci hcj
          exact (disjoint_left.mp hbj) hcj (mem_biUnion.mpr ⟨⟨i.val, hi⟩, mem_univ _, hci⟩)
        · simp only [hi, hj, ↓reduceDIte]
          have hbi := (subset_sdiff.mp (mem_powersetCard.mp (hb''.1 ⟨i.val - m, by omega⟩)).1).2
          rw [disjoint_left]
          intro c hci hcj
          exact (disjoint_left.mp hbi) hci (mem_biUnion.mpr ⟨⟨j.val, hj⟩, mem_univ _, hcj⟩)
        · simp only [hi, hj, ↓reduceDIte]
          exact hb''.2 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩
            (fun h ↦ hij (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)))
      · funext i
        simp [proj, b, i.isLt]
      · funext j
        have hnj : ¬ (m + j.val < m) := by omega
        simp [b, hnj]

private lemma map_turnRunsMeasureIn_one_coord (S : Finset Card) :
    (uniformOn (turnValidRunsIn S 1 : Set (Fin 1 → Finset Card))).map (fun b ↦ b 0) =
      uniformOn (S.powersetCard 2 : Set (Finset Card)) := by
  refine ⟨?_, ?_, ?_⟩ |> Set.BijOn.map_uniformOn
  · intro b hb
    exact Finset.mem_coe.mpr ((mem_turnValidRunsIn_iff.mp (Finset.mem_coe.mp hb)).1 0)
  · intro b₁ _ b₂ _ heq
    funext j
    rw [Fin.eq_zero j]
    exact heq
  · intro s hs
    exact ⟨fun _ ↦ s, Finset.mem_coe.mpr (mem_turnValidRunsIn_iff.mpr
      ⟨fun _ ↦ Finset.mem_coe.mp hs, fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩), rfl⟩

private lemma map_turnRunsMeasure_one_coord :
    (turnRunsMeasure 1).map (fun b ↦ b 0) =
      uniformOn (ex2Rem45.powersetCard 2 : Set (Finset Card)) := by
  rw [turnRunsMeasure_def, turnValidRuns_def]
  exact map_turnRunsMeasureIn_one_coord ex2Rem45

/-- Single-coordinate marginal of `turnRunsMeasure n` (`1 ≤ n`, `2 * n ≤ 45`) is uniform over
`ex2Rem45.powersetCard 2`. -/
theorem map_turnRunsMeasure_coord {n : ℕ} (hn : 2 * n ≤ 45) (i : Fin n) :
    (turnRunsMeasure n).map (fun b ↦ b i) =
      uniformOn (ex2Rem45.powersetCard 2 : Set (Finset Card)) := by
  have hi_pos : 1 ≤ n := i.pos
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hi_pos⟩ i
  have hperm := perm_map_turnRunsMeasure σ
  have hm0 : Measurable (fun b : Fin n → Finset Card ↦ b ⟨0, hi_pos⟩) :=
    measurable_pi_apply _
  have hm_pre :
      Measurable (fun (b : Fin n → Finset Card) (j : Fin 1) ↦ b (Fin.castLE hi_pos j)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (j : Fin 1) ↦ b (Fin.castLE hi_pos j))
      fun j ↦ measurable_pi_apply _
  have hm_σ : Measurable (fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k))
      fun k ↦ measurable_pi_apply (σ k)
  have hcomp :
      (fun b : Fin n → Finset Card ↦ b ⟨0, hi_pos⟩) ∘
        (fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k)) = fun b ↦ b i := by
    funext b; simp [σ]
  have hfact : (fun b : Fin n → Finset Card ↦ b ⟨0, hi_pos⟩) =
      (fun b' : Fin 1 → Finset Card ↦ b' 0) ∘
        (fun (b : Fin n → Finset Card) (j : Fin 1) ↦ b (Fin.castLE hi_pos j)) := rfl
  calc (turnRunsMeasure n).map (fun b ↦ b i)
      = ((turnRunsMeasure n).map (fun b k ↦ b (σ k))).map (fun b ↦ b ⟨0, hi_pos⟩) := by
        rw [Measure.map_map hm0 hm_σ, hcomp]
    _ = (turnRunsMeasure n).map (fun b ↦ b ⟨0, hi_pos⟩) := by rw [hperm]
    _ = ((turnRunsMeasure n).map (fun b (j : Fin 1) ↦ b (Fin.castLE hi_pos j))).map
          (fun b' : Fin 1 → Finset Card ↦ b' 0) := by
        rw [hfact, ← Measure.map_map (measurable_pi_apply 0) hm_pre]
    _ = (turnRunsMeasure 1).map (fun b' ↦ b' 0) := by rw [map_turnRunsMeasure_prefix hi_pos hn]
    _ = uniformOn (ex2Rem45.powersetCard 2 : Set (Finset Card)) := map_turnRunsMeasure_one_coord

/-- Pair marginal `(b i, b j)` of any two distinct coordinates (`i ≠ j`) under `turnRunsMeasure n`
(`2 ≤ n`, `2 * n ≤ 45`) equals `(b 0, b 1)` under `turnRunsMeasure 2`. -/
theorem map_turnRunsMeasure_pair {n : ℕ} (hn : 2 * n ≤ 45) {i j : Fin n} (hij : i ≠ j) :
    (turnRunsMeasure n).map (fun b ↦ (b i, b j)) =
      (turnRunsMeasure 2).map (fun b ↦ (b 0, b 1)) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ by omega⟩
    exact hij (Subsingleton.elim i j)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  have hτ₁ : τ₁ i₁ ≠ i := by
    intro heq
    have : τ₁ i₁ = τ₁ i₀ := heq.trans (Equiv.swap_apply_left i₀ i).symm
    exact h01 (τ₁.injective this).symm
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₁) j
  let σ : Equiv.Perm (Fin n) := τ₁.trans τ₂
  have hσ0 : σ i₀ = i := by
    have hsw : τ₂ i = i := Equiv.swap_apply_of_ne_of_ne hτ₁.symm hij
    simp [σ, τ₁, hsw]
  have hσ1 : σ i₁ = j := by simp [σ, τ₂]
  have hm_pair : Measurable (fun b : Fin n → Finset Card ↦ (b i₀, b i₁)) :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)
  have hm_pre :
      Measurable (fun (b : Fin n → Finset Card) (k : Fin 2) ↦ b (Fin.castLE hn2 k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin 2) ↦ b (Fin.castLE hn2 k))
      fun k ↦ measurable_pi_apply _
  have hm_σ : Measurable (fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k))
      fun k ↦ measurable_pi_apply (σ k)
  have hm_2 : Measurable (fun b : Fin 2 → Finset Card ↦ (b 0, b 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hcomp :
      (fun b : Fin n → Finset Card ↦ (b i₀, b i₁)) ∘
        (fun (b : Fin n → Finset Card) (k : Fin n) ↦ b (σ k)) = fun b ↦ (b i, b j) := by
    funext b; simp [hσ0, hσ1]
  calc (turnRunsMeasure n).map (fun b ↦ (b i, b j))
      = ((turnRunsMeasure n).map (fun b k ↦ b (σ k))).map (fun b ↦ (b i₀, b i₁)) := by
        rw [Measure.map_map hm_pair hm_σ, hcomp]
    _ = (turnRunsMeasure n).map (fun b ↦ (b i₀, b i₁)) := by rw [perm_map_turnRunsMeasure σ]
    _ = ((turnRunsMeasure n).map (fun b (k : Fin 2) ↦ b (Fin.castLE hn2 k))).map
          (fun b' : Fin 2 → Finset Card ↦ (b' 0, b' 1)) := by
        rw [Measure.map_map hm_2 hm_pre]
        rfl
    _ = (turnRunsMeasure 2).map (fun b' ↦ (b' 0, b' 1)) := by rw [map_turnRunsMeasure_prefix hn2 hn]

/-! ### Return Random Variables, Exchangeability, Marginals, and Single-Run Moments -/

/-- Player 1's actual `bestHand7` return (`1`, `1/2`, or `0`) on a single 2-card turn-river pair `d`
in Example 3. -/
noncomputable def ex2BoardReturn (d : Finset Card) : ℝ :=
  if bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) then 1
  else if bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) = bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) then 1 / 2 else 0

theorem ex2BoardReturn_def (d : Finset Card) :
    ex2BoardReturn d =
      if bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) then 1
      else if bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) = bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) then 1 / 2
      else 0 := by
  rfl

/-- Player 1's return on run `i` in an `n`-run Example 3 deal (`bestHand7` payoff). -/
noncomputable def ex2Return (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) : ℝ :=
  ex2BoardReturn (b i)

theorem ex2Return_def (n : ℕ) :
    ex2Return n = fun i b ↦ ex2BoardReturn (b i) := by
  rfl

@[simp]
theorem ex2Return_apply (n : ℕ) (i : Fin n) (b : Fin n → Finset Card) :
    ex2Return n i b = ex2BoardReturn (b i) := by
  rfl

theorem ex2BoardReturn_eq_one_iff {d : Finset Card} (_hd : d ∈ ex2Rem45.powersetCard 2) :
    ex2BoardReturn d = 1 ↔
      bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) := by
  rw [ex2BoardReturn_def]
  split_ifs with h1 h2 <;> simp [h1]

private lemma ex2BoardReturn_eq_half_iff {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ex2BoardReturn d = 1 / 2 ↔ False := by
  have hnt := ex2_no_ties d hd
  rw [ex2BoardReturn_def]
  split_ifs with h1
  · norm_num
  · simp

private lemma ex2BoardReturn_eq_zero_iff {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ex2BoardReturn d = 0 ↔
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) := by
  have hnt := ex2_no_ties d hd
  rw [ex2BoardReturn_def]
  simp only [hnt, ↓reduceIte]
  split_ifs with h1
  · constructor <;> intro h
    · norm_num at h
    · exact absurd h1 (not_lt.mpr (le_of_lt h))
  · constructor <;> intro _
    · exact lt_of_le_of_ne (not_lt.mp h1) hnt
    · rfl

theorem ex2BoardReturn_zero_or_one {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ex2BoardReturn d = 1 ∨ ex2BoardReturn d = 0 := by
  have hnt := ex2_no_ties d hd
  rw [ex2BoardReturn_def]
  split_ifs with h1
  · left; rfl
  · simp

/-- The `n`-run return sequence `(R_1, ..., R_n)` in Example 3 is exchangeable (`1 ≤ n`,
`2 * n ≤ 45`). -/
theorem isExchangeable_ex2Return (n : ℕ) :
    IsExchangeable (ex2Return n) (turnRunsMeasure n) := by
  intro σ
  have hm : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b i)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b i))
      fun i ↦ measurable_of_countable (f := fun (b : Fin n → Finset Card) ↦ ex2BoardReturn (b i))
  have hmσ : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b (σ i))) :=
    Measurable.of_eval
      (f := fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b (σ i)))
      fun i ↦ measurable_of_countable
        (f := fun (b : Fin n → Finset Card) ↦ ex2BoardReturn (b (σ i)))
  have hm_perm : Measurable (fun (b : Fin n → Finset Card) (i : Fin n) ↦ b (σ i)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (i : Fin n) ↦ b (σ i))
      fun i ↦ measurable_pi_apply (σ i)
  refine ⟨hmσ.aemeasurable, hm.aemeasurable, ?_⟩
  change (turnRunsMeasure n).map
      ((fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b i)) ∘
        (fun (b : Fin n → Finset Card) (i : Fin n) ↦ b (σ i))) =
      (turnRunsMeasure n).map (fun (b : Fin n → Finset Card) (i : Fin n) ↦ ex2BoardReturn (b i))
  rw [← Measure.map_map hm hm_perm, perm_map_turnRunsMeasure σ]

/-- Bridge to `TauCeti.Probability.ExchangeableAt` for the Example 3 `n`-run returns. -/
theorem exchangeableAt_ex2Return (n : ℕ) :
    TauCeti.Probability.ExchangeableAt (turnRunsMeasure n)
      (fun k b ↦ if hk : k < n then ex2Return n ⟨k, hk⟩ b else 0) n := by
  have h := (isExchangeable_iff_exchangeableAt (n := n) (μ := turnRunsMeasure n)
    (R := fun k b ↦ if hk : k < n then ex2Return n ⟨k, hk⟩ b else 0)).mp
  refine (h ?_).1
  simpa [ex2Return_def] using isExchangeable_ex2Return n

/-- Exact single-run return distribution (`139 / 990`, `0`, `851 / 990`) under `turnRunsMeasure n`
for every `n` (`1 ≤ n`, `2 * n ≤ 45`). -/
theorem ex2Return_dist {n : ℕ} (hn : 2 * n ≤ 45) (i : Fin n) :
    (turnRunsMeasure n).real {b | ex2Return n i b = 1} = 139 / 990 ∧
      (turnRunsMeasure n).real {b | ex2Return n i b = 1 / 2} = 0 ∧
      (turnRunsMeasure n).real {b | ex2Return n i b = 0} = 851 / 990 := by
  classical
  have hm : Measurable (fun b : Fin n → Finset Card ↦ b i) := measurable_pi_apply i
  have hpush : ∀ r : ℝ, (turnRunsMeasure n).real {b | ex2Return n i b = r} =
      (uniformOn (ex2Rem45.powersetCard 2 : Set (Finset Card))).real
        {d | ex2BoardReturn d = r} := by
    intro r
    have hmap := congrArg (fun μ : Measure (Finset Card) ↦ μ.real {d | ex2BoardReturn d = r})
      (map_turnRunsMeasure_coord hn i)
    rw [measureReal_def, Measure.map_apply hm MeasurableSet.of_discrete] at hmap
    simpa [measureReal_def, ex2Return_apply] using hmap
  have heval : ∀ (P : Finset Card → Prop),
      (uniformOn (ex2Rem45.powersetCard 2 : Set (Finset Card))).real {d | P d} =
        (((ex2Rem45.powersetCard 2).filter P).card : ℝ) / 990 := by
    intro P
    rw [measureReal_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ex2Rem45_powersetCard_two_card]
    simp only [Set.mem_ofPred_eq]
    congr 1
  have hinit := ex2_init_counts_and_winPairs
  refine ⟨?_, ?_, ?_⟩
  · rw [hpush, heval, Finset.filter_congr fun d hd ↦ ex2BoardReturn_eq_one_iff hd, hinit.2.1]
    norm_num
  · rw [hpush, heval]
    have hemp : (ex2Rem45.powersetCard 2).filter (fun d ↦ ex2BoardReturn d = 1 / 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd h
      exact (ex2BoardReturn_eq_half_iff hd).mp h
    rw [hemp, card_empty]
    norm_num
  · rw [hpush, heval, Finset.filter_congr fun d hd ↦ ex2BoardReturn_eq_zero_iff hd, hinit.2.2.1]
    norm_num

theorem integral_const_mul_indicator_eq {n : ℕ} (f : (Fin n → Finset Card) → ℝ) :
    (turnRunsMeasure n)[f] = ((turnValidRuns n).card : ℝ)⁻¹ * ∑ b ∈ turnValidRuns n, f b := by
  rw [turnRunsMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul]

private lemma sum_indicator_eq_measureReal {n : ℕ}
    (P : (Fin n → Finset Card) → Prop) [DecidablePred P] :
    ((turnValidRuns n).card : ℝ)⁻¹ * ∑ b ∈ turnValidRuns n, (if P b then (1 : ℝ) else 0) =
      (turnRunsMeasure n).real {b | P b} := by
  classical
  rw [measureReal_def, turnRunsMeasure_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.sum_boole, div_eq_inv_mul]
  simp only [Set.mem_ofPred_eq]

theorem inv_card_mul_sum_const_indicator {n : ℕ}
    (P : (Fin n → Finset Card) → Prop) [DecidablePred P] (c : ℝ) :
    ((turnValidRuns n).card : ℝ)⁻¹ * ∑ b ∈ turnValidRuns n, c * (if P b then (1 : ℝ) else 0) =
      c * (turnRunsMeasure n).real {b | P b} := by
  rw [← Finset.mul_sum, mul_left_comm, sum_indicator_eq_measureReal]

theorem memLp_ex2Return {n : ℕ} (hn : 2 * n ≤ 45) (i : Fin n) :
    MemLp (ex2Return n i) 2 (turnRunsMeasure n) := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_eq_abs, ex2Return_apply, ex2BoardReturn_def]
  split_ifs <;> norm_num

/-- Single-run expectation `E[R_i] = 139 / 990` for `1 ≤ n` and `2 * n ≤ 45`. -/
theorem integral_ex2Return {n : ℕ} (hn : 2 * n ≤ 45) (i : Fin n) :
    (turnRunsMeasure n)[ex2Return n i] = 139 / 990 := by
  have hd := ex2Return_dist hn i
  have hsum : ∀ b ∈ turnValidRuns n,
      ex2Return n i b = (1 : ℝ) * (if ex2Return n i b = 1 then 1 else 0) := by
    intro b hb
    have hbi := (mem_turnValidRuns_iff.mp hb).1 i
    rcases ex2BoardReturn_zero_or_one hbi with h | h <;> simp [ex2Return_apply, h]
  rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl hsum, inv_card_mul_sum_const_indicator]
  linarith [hd.1]

/-- Single-run variance `Var(R_i) = 118289 / 980100` for `1 ≤ n` and `2 * n ≤ 45`. -/
theorem variance_ex2Return {n : ℕ} (hn : 2 * n ≤ 45) (i : Fin n) :
    Var[ex2Return n i; turnRunsMeasure n] = 118289 / 980100 := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  have hmem := memLp_ex2Return hn i
  rw [variance_eq_sub hmem, integral_ex2Return hn i]
  have hd := ex2Return_dist hn i
  have hsq : ∀ b ∈ turnValidRuns n,
      (ex2Return n i b) ^ 2 = (1 : ℝ) * (if ex2Return n i b = 1 then 1 else 0) := by
    intro b hb
    have hbi := (mem_turnValidRuns_iff.mp hb).1 i
    rcases ex2BoardReturn_zero_or_one hbi with h | h <;> simp [ex2Return_apply, h]
  have he2 : (turnRunsMeasure n)[ex2Return n i ^ 2] = 139 / 990 := by
    change (turnRunsMeasure n)[fun b ↦ (ex2Return n i b) ^ 2] = 139 / 990
    rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl hsq, inv_card_mul_sum_const_indicator]
    linarith [hd.1]
  rw [he2]
  norm_num

end Papers.arxiv_2409_03607
