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
public import Papers.arxiv_2409_03607.HoldemPreflopData
public import Papers.arxiv_2409_03607.PokerHands
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Section 2.3 Sample Space: `n`-Run Preflop Deals and Multivariate Hypergeometric Marginals

This supporting module constructs the `n`-run preflop sample space `validRuns n` (`1 ≤ n ≤ 9`)
over `ex5Rem48` and proves the combinatorial fiber bijections connecting `runsMeasure n` to
`TauCeti.Probability.multivariateHypergeometricMeasure` for Section 2.3 and Example 4 of
`arXiv:2409.03607`, under standard Lean axioms.

## Main declarations

- `preflopRunItTwiceCount_eq`, `preflop_max_runs_bound`: total pairs of disjoint 5-card boards
  (`1648260405792`) and the burn/muck run-count bound `1 ≤ n ≤ (48 - (2*m + 3)) / 5 → 5*n ≤ 48`.
- `ex5SuitWeight`, `ex5SuitDist`, `map_uniformOn_powersetCard_suitCounts`,
  `map_uniformOn_ex5Rem48_suitCounts`: single-run multivariate hypergeometric pushforward.
- `validRuns`, `runsMeasure`, `isProbabilityMeasure_runsMeasure`, `map_runsMeasure_coord`,
  `map_runsMeasure_suitCounts`, `map_runsMeasure_pair`, `map_runsMeasure_jointSuitCounts_singleton`:
  `n`-run uniform measure, coordinate marginals, and exact two-run transition law.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Preflop Run-It-Twice Count and Burn/Muck Bound -/

/-- When running it twice before the flop, the number of ordered pairs of disjoint 5-card boards
from the 48 unseen cards is `choose 48 5 * choose 43 5 = 1712304 * 962598 = 1648260405792`. -/
theorem preflopRunItTwiceCount_eq :
    Nat.choose 48 5 * Nat.choose 43 5 = 1712304 * 962598 ∧
      Nat.choose 48 5 * Nat.choose 43 5 = 1648260405792 := by
  decide

/-- Burn-card and mucked-hand constraint (`1 ≤ n ≤ ⌊(48 - (2m + 3))/5⌋`): at most `9` runs can
be dealt, and `5 * n` board cards fit inside the `48` remaining cards. -/
theorem preflop_max_runs_bound {m n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (48 - (2 * m + 3)) / 5) :
    5 * n ≤ 48 ∧ 5 * n + (2 * m + 3) ≤ 48 ∧ n ≤ 9 := by
  have hmul : 5 * n ≤ 5 * ((48 - (2 * m + 3)) / 5) := Nat.mul_le_mul_left 5 hn₂
  have hdiv : 5 * ((48 - (2 * m + 3)) / 5) ≤ 48 - (2 * m + 3) := by omega
  have hsub : 5 * n ≤ 48 - (2 * m + 3) := hmul.trans hdiv
  have hle : 2 * m + 3 ≤ 48 := by
    by_contra hgt
    have hzero : 48 - (2 * m + 3) = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  omega

/-! ### Multivariate Hypergeometric Pushforward on `TauCeti` -/

/-- Single-run multivariate hypergeometric weight `P(i,j,k,l)` on `TauCeti`. -/
noncomputable def ex5SuitWeight (t : Fin 4 → ℕ) : ℝ≥0∞ :=
  TauCeti.Probability.multivariateHypergeometricWeight (fun _ : Fin 4 => 12) t

theorem ex5SuitWeight_def (t : Fin 4 → ℕ) :
    ex5SuitWeight t =
      TauCeti.Probability.multivariateHypergeometricWeight (fun _ : Fin 4 => 12) t := by
  rfl

/-- Single-run multivariate hypergeometric law on suit counts (`K = (12, 12, 12, 12)`, `n = 5`). -/
noncomputable def ex5SuitDist : Measure (Fin 4 → ℕ) :=
  TauCeti.Probability.multivariateHypergeometricMeasure (fun _ : Fin 4 => 12) 5

theorem ex5SuitDist_def :
    ex5SuitDist =
      TauCeti.Probability.multivariateHypergeometricMeasure (fun _ : Fin 4 => 12) 5 := by
  rfl

/-- Real value of `ex5SuitWeight t` on `suitSimplex`, matching Example 4
`P(i,j,k,l)`. -/
theorem ex5SuitWeight_toReal {t : Fin 4 → ℕ} (ht : t ∈ suitSimplex) :
    (ex5SuitWeight t).toReal =
      (((12 : ℕ).choose (t 0) * (12 : ℕ).choose (t 1) * (12 : ℕ).choose (t 2) *
        (12 : ℕ).choose (t 3) : ℕ) : ℝ) / (Nat.choose 48 5 : ℝ) := by
  rw [ex5SuitWeight_def, TauCeti.Probability.multivariateHypergeometricWeight_toReal]
  have hsum : ∑ i : Fin 4, t i = 5 := (mem_suitSimplex_iff t).mp ht
  have h48 : ∑ _i : Fin 4, (12 : ℕ) = 48 := by decide
  rw [hsum, h48, Fin.prod_univ_four]
  push_cast
  ring

private lemma sum_suitCap_eq_card (S : Finset Card) : ∑ i : Fin 4, suitCap S i = S.card := by
  have hpart : S = Finset.univ.biUnion
      (fun i : Fin 4 => S.filter (fun c => c.1 = suitEquivFin4.symm i)) := by
    ext c
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    constructor
    · intro hc; exact ⟨suitEquivFin4 c.1, hc, by simp⟩
    · rintro ⟨_, hc, _⟩; exact hc
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 4))
      (fun i => S.filter (fun c => c.1 = suitEquivFin4.symm i)) := by
    intro i _ j _ hij
    change Disjoint (S.filter (fun c => c.1 = suitEquivFin4.symm i))
      (S.filter (fun c => c.1 = suitEquivFin4.symm j))
    rw [disjoint_left]
    intro c hci hcj
    simp only [mem_filter] at hci hcj
    exact hij (suitEquivFin4.symm.injective (hci.2.symm.trans hcj.2))
  conv_rhs => rw [hpart, card_biUnion hdisj]
  simp_rw [suitCap_apply]

theorem sum_suitCounts_eq_card (b : Finset Card) : ∑ i : Fin 4, suitCounts b i = b.card := by
  simp_rw [suitCounts_apply, ← suitCap_apply]
  exact sum_suitCap_eq_card b

private lemma card_filter_powersetCard_suitCounts (S : Finset Card) {m : ℕ} {t : Fin 4 → ℕ}
    (ht : ∑ i : Fin 4, t i = m) :
    ((S.powersetCard m).filter (fun b => suitCounts b = t)).card =
      ∏ i : Fin 4, (suitCap S i).choose (t i) := by
  let Si : Fin 4 → Finset Card := fun i => S.filter (fun c => c.1 = suitEquivFin4.symm i)
  have hbij : ((S.powersetCard m).filter (fun b => suitCounts b = t)).card =
      (Fintype.piFinset fun i : Fin 4 => (Si i).powersetCard (t i)).card := by
    refine Finset.card_bij (fun b _ i => b.filter (fun c => c.1 = suitEquivFin4.symm i))
      ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_powersetCard] at hb
      simp only [Fintype.mem_piFinset, mem_powersetCard]
      intro i
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [mem_filter] at hc
        exact mem_filter.mpr ⟨hb.1.1 hc.1, hc.2⟩
      · rw [← hb.2, suitCounts_apply]
    · intro b₁ _ b₂ _ heq
      have hrec : ∀ b : Finset Card,
          Finset.univ.biUnion
            (fun i : Fin 4 => b.filter (fun c => c.1 = suitEquivFin4.symm i)) = b := by
        intro b
        ext c
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        constructor
        · rintro ⟨_, hc, _⟩; exact hc
        · intro hc; exact ⟨suitEquivFin4 c.1, hc, by simp⟩
      rw [← hrec b₁, ← hrec b₂]
      exact congrArg (Finset.univ.biUnion ·) heq
    · intro f hf
      simp only [Fintype.mem_piFinset, mem_powersetCard] at hf
      let b : Finset Card := Finset.univ.biUnion f
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 4)) f := by
        intro i _ j _ hij
        change Disjoint (f i) (f j)
        rw [disjoint_left]
        intro c hci hcj
        have h1 := (mem_filter.mp ((hf i).1 hci)).2
        have h2 := (mem_filter.mp ((hf j).1 hcj)).2
        exact hij (suitEquivFin4.symm.injective (h1.symm.trans h2))
      have hb_sub : b ⊆ S := by
        intro c hc
        rcases mem_biUnion.mp hc with ⟨i, _, hci⟩
        exact (mem_filter.mp ((hf i).1 hci)).1
      have hb_card : b.card = m := by
        rw [card_biUnion hdisj]
        simp_rw [fun i => (hf i).2]
        exact ht
      have hfi_eq : ∀ i, b.filter (fun c => c.1 = suitEquivFin4.symm i) = f i := by
        intro i
        ext c
        simp only [b, mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, hcj⟩, hcs⟩
          have hcj' := (mem_filter.mp ((hf j).1 hcj)).2
          have hij : j = i := suitEquivFin4.symm.injective (hcj'.symm.trans hcs)
          rwa [← hij]
        · intro hci
          exact ⟨⟨i, hci⟩, (mem_filter.mp ((hf i).1 hci)).2⟩
      have hb_sc : suitCounts b = t := by
        funext i
        rw [suitCounts_apply, hfi_eq i, (hf i).2]
      exact ⟨b, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hb_sub, hb_card⟩, hb_sc⟩,
        funext hfi_eq⟩
  rw [hbij, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.card_powersetCard, suitCap_apply]

/-- Pushing forward uniform `m`-card subsets of any card set `S` along `suitCounts` gives
`TauCeti.Probability.multivariateHypergeometricMeasure (suitCap S) m`. -/
theorem map_uniformOn_powersetCard_suitCounts (S : Finset Card) {m : ℕ} (hm : m ≤ S.card) :
    (uniformOn (S.powersetCard m : Set (Finset Card))).map suitCounts =
      TauCeti.Probability.multivariateHypergeometricMeasure (suitCap S) m := by
  classical
  have hne : (S.powersetCard m).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hm
  have hae : AEMeasurable suitCounts (uniformOn (S.powersetCard m : Set (Finset Card))) :=
    Finset.aemeasurable_uniformOn_finset _ _
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton t),
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply,
    TauCeti.Probability.multivariateHypergeometricMeasure_singleton]
  have hfilter_eq : (S.powersetCard m).filter (fun b => b ∈ suitCounts ⁻¹' {t}) =
      (S.powersetCard m).filter (fun b => suitCounts b = t) := by
    ext b
    simp only [mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hfilter_eq]
  split_ifs with ht
  · rw [card_filter_powersetCard_suitCounts S ht,
      TauCeti.Probability.multivariateHypergeometricWeight_def, card_powersetCard,
      sum_suitCap_eq_card, ht]
    push_cast
    rfl
  · have hempty : (S.powersetCard m).filter (fun b => suitCounts b = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb hbt
      have hc := (mem_powersetCard.mp hb).2
      rw [← sum_suitCounts_eq_card b, hbt] at hc
      exact ht hc
    rw [hempty, card_empty]
    simp

/-- Pushing forward uniform 5-card boards from `ex5Rem48` along `suitCounts` gives `ex5SuitDist`
(`multivariateHypergeometricMeasure (fun _ : Fin 4 => 12) 5`). -/
theorem map_uniformOn_ex5Rem48_suitCounts :
    (uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card))).map suitCounts = ex5SuitDist := by
  have h := map_uniformOn_powersetCard_suitCounts ex5Rem48 (m := 5) (by rw [ex5Rem48_card]; omega)
  have hcap : suitCap ex5Rem48 = fun _ : Fin 4 => 12 := funext suitCap_ex5Rem48
  rw [ex5SuitDist_def, ← hcap]
  exact h

/-- Conditional suit-count law of the second board after removing `b₁` from `ex5Rem48`. -/
theorem map_uniformOn_sdiff_suitCounts {b₁ : Finset Card} (hb₁ : b₁ ∈ ex5Rem48.powersetCard 5) :
    (uniformOn ((ex5Rem48 \ b₁).powersetCard 5 : Set (Finset Card))).map suitCounts =
      TauCeti.Probability.multivariateHypergeometricMeasure
        (fun i => 12 - suitCounts b₁ i) 5 := by
  have hsub := (mem_powersetCard.mp hb₁).1
  have hcard1 := (mem_powersetCard.mp hb₁).2
  have hle : 5 ≤ (ex5Rem48 \ b₁).card := by
    rw [card_sdiff_of_subset hsub, ex5Rem48_card, hcard1]
    omega
  have h := map_uniformOn_powersetCard_suitCounts (ex5Rem48 \ b₁) (m := 5) hle
  have hcap : suitCap (ex5Rem48 \ b₁) = fun i => 12 - suitCounts b₁ i := by
    funext i
    rw [suitCap_apply, ← suitCap_ex5Rem48 i, suitCap_apply]
    have hfilt : (ex5Rem48 \ b₁).filter (fun c => c.1 = suitEquivFin4.symm i) =
        (ex5Rem48.filter (fun c => c.1 = suitEquivFin4.symm i)) \
          (b₁.filter (fun c => c.1 = suitEquivFin4.symm i)) := by
      ext c; simp only [mem_filter, mem_sdiff]; tauto
    rw [suitCounts_apply, hfilt, card_sdiff_of_subset (filter_subset_filter _ hsub)]
  rw [← hcap]
  exact h

/-! ### `n`-Run Sample Space (`1 ≤ n ≤ 9`), Marginalization, and Joint Law -/

/-- All sequences of `n` pairwise disjoint 5-card boards drawn without replacement from `S`. -/
def validRunsIn (S : Finset Card) (n : ℕ) : Finset (Fin n → Finset Card) :=
  (Fintype.piFinset fun _ : Fin n => S.powersetCard 5).filter
    (fun b => ∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j))

theorem validRunsIn_def (S : Finset Card) (n : ℕ) :
    validRunsIn S n =
      (Fintype.piFinset fun _ : Fin n => S.powersetCard 5).filter
        (fun b => ∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  rfl

@[simp]
theorem mem_validRunsIn_iff {S : Finset Card} {n : ℕ} {b : Fin n → Finset Card} :
    b ∈ validRunsIn S n ↔
      (∀ i, b i ∈ S.powersetCard 5) ∧ (∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  simp [validRunsIn_def]

/-- All valid `n`-run deals from the 48 unseen cards `ex5Rem48`. -/
def validRuns (n : ℕ) : Finset (Fin n → Finset Card) :=
  validRunsIn ex5Rem48 n

theorem validRuns_def (n : ℕ) : validRuns n = validRunsIn ex5Rem48 n := by rfl

@[simp]
theorem mem_validRuns_iff {n : ℕ} {b : Fin n → Finset Card} :
    b ∈ validRuns n ↔
      (∀ i, b i ∈ ex5Rem48.powersetCard 5) ∧ (∀ i j : Fin n, i ≠ j → Disjoint (b i) (b j)) := by
  rw [validRuns_def, mem_validRunsIn_iff]

/-- Number of `n`-tuples of pairwise disjoint 5-card subsets from an `N`-card set. -/
def runCount (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => N.choose 5 * runCount (N - 5) n

lemma runCount_pos {N n : ℕ} (h : 5 * n ≤ N) : 0 < runCount N n := by
  induction n generalizing N with
  | zero => simp [runCount]
  | succ n ih =>
    rw [runCount]
    exact mul_pos (Nat.choose_pos (by omega)) (ih (by omega))

theorem validRunsIn_card (S : Finset Card) (n : ℕ) :
    (validRunsIn S n).card = runCount S.card n := by
  induction n generalizing S with
  | zero =>
    have hu : validRunsIn S 0 = Finset.univ := by
      ext b
      simp only [mem_validRunsIn_iff, mem_univ, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [hu, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_zero, runCount]
  | succ n ih =>
    rw [runCount, ← Finset.card_powersetCard 5 S]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => b 0) (t := S.powersetCard 5)
      fun b hb => (mem_validRunsIn_iff.mp hb).1 0]
    have hfib : ∀ b₀ ∈ S.powersetCard 5,
        ((validRunsIn S (n + 1)).filter (fun b => b 0 = b₀)).card =
          runCount (S.card - 5) n := by
      intro b₀ hb₀
      have hsub0 := (mem_powersetCard.mp hb₀).1
      have hcard0 := (mem_powersetCard.mp hb₀).2
      rw [← hcard0, ← card_sdiff_of_subset hsub0, ← ih (S \ b₀)]
      refine Finset.card_bij (fun b _ i => b i.succ) ?_ ?_ ?_
      · intro b hb
        simp only [mem_filter, mem_validRunsIn_iff] at hb
        refine mem_validRunsIn_iff.mpr
          ⟨fun i => ?_, fun i j hij => hb.1.2 i.succ j.succ (by simpa)⟩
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
        have hb'' := mem_validRunsIn_iff.mp hb'
        refine ⟨Fin.cons b₀ b', mem_filter.mpr ⟨mem_validRunsIn_iff.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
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

theorem validRuns_card (n : ℕ) : (validRuns n).card = runCount 48 n := by
  rw [validRuns_def, validRunsIn_card, ex5Rem48_card]

theorem validRuns_card_one : (validRuns 1).card = 1712304 := by
  rw [validRuns_card]
  decide

theorem validRuns_card_two : (validRuns 2).card = 1648260405792 := by
  rw [validRuns_card]
  decide

theorem validRuns_nonempty {n : ℕ} (hn : 5 * n ≤ 48) : (validRuns n).Nonempty := by
  rw [← card_pos, validRuns_card]
  exact runCount_pos hn

/-- Uniform probability measure on all valid `n`-run deals from `ex5Rem48`. -/
noncomputable def runsMeasure (n : ℕ) : Measure (Fin n → Finset Card) :=
  uniformOn (validRuns n : Set (Fin n → Finset Card))

theorem runsMeasure_def (n : ℕ) :
    runsMeasure n = uniformOn (validRuns n : Set (Fin n → Finset Card)) := by
  rfl

theorem isProbabilityMeasure_runsMeasure {n : ℕ} (hn : 5 * n ≤ 48) :
    IsProbabilityMeasure (runsMeasure n) :=
  isProbabilityMeasure_uniformOn (validRuns n).finite_toSet (validRuns_nonempty hn)

private lemma map_uniformOn_of_eq_fiber_card {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β) (k : ℕ)
    (hk : 0 < k) (hf_mem : ∀ a ∈ A, f a ∈ B)
    (hf_card : ∀ b ∈ B, (A.filter (fun a => f a = b)).card = k) :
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
  have hfeq : A.filter (fun a => a ∈ f ⁻¹' {b}) = A.filter (fun a => f a = b) := by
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
  · have hempty : A.filter (fun a => f a = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha hab
      exact hb (hab ▸ hf_mem a ha)
    rw [hempty, card_empty]
    simp

theorem perm_map_runsMeasure {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (runsMeasure n).map (fun b i => b (σ i)) = runsMeasure n := by
  let f : (Fin n → Finset Card) → (Fin n → Finset Card) := fun b i => b (σ i)
  have hbij : Set.BijOn f (validRuns n : Set (Fin n → Finset Card))
      (validRuns n : Set (Fin n → Finset Card)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      simp only [mem_coe, mem_validRuns_iff] at hb ⊢
      exact ⟨fun i => hb.1 (σ i), fun i j hij => hb.2 (σ i) (σ j) (fun h => hij (σ.injective h))⟩
    · intro b₁ _ b₂ _ heq
      funext i
      simpa [f] using congr_fun heq (σ.symm i)
    · intro b hb
      refine ⟨fun i => b (σ.symm i), ?_, ?_⟩
      · simp only [mem_coe, mem_validRuns_iff] at hb ⊢
        exact ⟨fun i => hb.1 (σ.symm i),
          fun i j hij => hb.2 (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))⟩
      · funext i; simp [f]
  exact hbij.map_uniformOn

private lemma map_runsMeasure_prefix {m n : ℕ} (hmn : m ≤ n) (hn : 5 * n ≤ 48) :
    (runsMeasure n).map (fun b (i : Fin m) => b (Fin.castLE hmn i)) = runsMeasure m := by
  let proj : (Fin n → Finset Card) → (Fin m → Finset Card) := fun b i => b (Fin.castLE hmn i)
  refine map_uniformOn_of_eq_fiber_card (validRuns n) (validRuns m) proj
    (runCount (48 - 5 * m) (n - m)) (runCount_pos (by omega)) ?_ ?_
  · intro b hb
    simp only [mem_validRuns_iff] at hb ⊢
    exact ⟨fun i => hb.1 _,
      fun i j hij => hb.2 _ _ (fun h => hij (Fin.castLE_injective hmn h))⟩
  · intro bp hbp
    have hbp' := mem_validRuns_iff.mp hbp
    let U : Finset Card := Finset.univ.biUnion bp
    have hU_sub : U ⊆ ex5Rem48 := by
      intro c hc
      rcases mem_biUnion.mp hc with ⟨i, _, hci⟩
      exact (mem_powersetCard.mp (hbp'.1 i)).1 hci
    have hU_card : U.card = 5 * m := by
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin m)) bp :=
        fun i _ j _ hij => hbp'.2 i j hij
      rw [card_biUnion hdisj]
      simp_rw [fun i => (mem_powersetCard.mp (hbp'.1 i)).2]
      simp [mul_comm]
    have hS_card : (ex5Rem48 \ U).card = 48 - 5 * m := by
      rw [card_sdiff_of_subset hU_sub, ex5Rem48_card, hU_card]
    rw [← hS_card, ← validRunsIn_card (ex5Rem48 \ U) (n - m)]
    refine Finset.card_bij (fun b _ (j : Fin (n - m)) => b ⟨m + j.val, by omega⟩) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_validRuns_iff] at hb
      refine mem_validRunsIn_iff.mpr ⟨fun j => ?_, fun i j hij => ?_⟩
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
      · refine hb.1.2 _ _ (fun h => hij (Fin.ext ?_))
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
      have hb'' := mem_validRunsIn_iff.mp hb'
      let b : Fin n → Finset Card := fun i =>
        if hi : i.val < m then bp ⟨i.val, hi⟩ else b' ⟨i.val - m, by omega⟩
      refine ⟨b, mem_filter.mpr ⟨mem_validRuns_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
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
            (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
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
            (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)))
      · funext i
        simp [proj, b, i.isLt]
      · funext j
        have hnj : ¬ (m + j.val < m) := by omega
        simp [b, hnj]

/-- Marginal law of a single run `b i` under `runsMeasure n` (`1 ≤ n ≤ 9`) is uniform over
`ex5Rem48.powersetCard 5`. -/
theorem map_runsMeasure_coord {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n).map (fun b => b i) =
      uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card)) := by
  have hi_pos : 1 ≤ n := i.pos
  have h1 : (runsMeasure 1).map (fun b => b 0) =
      uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card)) := by
    let f : (Fin 1 → Finset Card) → Finset Card := fun b => b 0
    have hbij : Set.BijOn f (validRuns 1 : Set (Fin 1 → Finset Card))
        (ex5Rem48.powersetCard 5 : Set (Finset Card)) := by
      refine ⟨fun b hb => (mem_validRuns_iff.mp hb).1 0, fun b₁ _ b₂ _ heq => ?_, fun s hs => ?_⟩
      · funext j; rw [Fin.eq_zero j]; exact heq
      · refine ⟨fun _ => s, mem_validRuns_iff.mpr ⟨fun _ => hs, fun a b hab => ?_⟩, rfl⟩
        exact absurd (Subsingleton.elim a b) hab
    exact hbij.map_uniformOn
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hi_pos⟩ i
  have hperm := perm_map_runsMeasure σ
  have hm0 : Measurable (fun b : Fin n → Finset Card => b ⟨0, hi_pos⟩) :=
    measurable_pi_apply _
  have hm_pre :
      Measurable (fun (b : Fin n → Finset Card) (j : Fin 1) => b (Fin.castLE hi_pos j)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (j : Fin 1) => b (Fin.castLE hi_pos j))
      fun j => measurable_pi_apply _
  have hm_σ : Measurable (fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k))
      fun k => measurable_pi_apply (σ k)
  have hcomp :
      (fun b : Fin n → Finset Card => b ⟨0, hi_pos⟩) ∘
        (fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k)) = fun b => b i := by
    funext b; simp [σ]
  have hfact : (fun b : Fin n → Finset Card => b ⟨0, hi_pos⟩) =
      (fun b' : Fin 1 → Finset Card => b' 0) ∘
        (fun (b : Fin n → Finset Card) (j : Fin 1) => b (Fin.castLE hi_pos j)) := rfl
  calc (runsMeasure n).map (fun b => b i)
      = ((runsMeasure n).map (fun b k => b (σ k))).map (fun b => b ⟨0, hi_pos⟩) := by
        rw [Measure.map_map hm0 hm_σ, hcomp]
    _ = (runsMeasure n).map (fun b => b ⟨0, hi_pos⟩) := by rw [hperm]
    _ = ((runsMeasure n).map (fun b (j : Fin 1) => b (Fin.castLE hi_pos j))).map
          (fun b' : Fin 1 → Finset Card => b' 0) := by
        rw [hfact, ← Measure.map_map (measurable_pi_apply 0) hm_pre]
    _ = (runsMeasure 1).map (fun b' => b' 0) := by rw [map_runsMeasure_prefix hi_pos hn]
    _ = uniformOn (ex5Rem48.powersetCard 5 : Set (Finset Card)) := h1

/-- Suit-count pushforward of any coordinate under `runsMeasure n` (`1 ≤ n ≤ 9`) equals
`ex5SuitDist` (`multivariateHypergeometricMeasure (fun _ : Fin 4 => 12) 5`). -/
theorem map_runsMeasure_suitCounts {n : ℕ} (hn : 5 * n ≤ 48) (i : Fin n) :
    (runsMeasure n).map (fun b => suitCounts (b i)) = ex5SuitDist := by
  have hm1 : Measurable (suitCounts : Finset Card → Fin 4 → ℕ) := measurable_of_countable _
  have hm2 : Measurable (fun b : Fin n → Finset Card => b i) := measurable_pi_apply i
  rw [← map_uniformOn_ex5Rem48_suitCounts, ← map_runsMeasure_coord hn i, Measure.map_map hm1 hm2]
  rfl

/-- Pair marginal `(b i, b j)` of any two distinct coordinates (`i ≠ j`) under `runsMeasure n`
(`2 ≤ n ≤ 9`) equals `(b 0, b 1)` under `runsMeasure 2`. -/
theorem map_runsMeasure_pair {n : ℕ} (hn : 5 * n ≤ 48) {i j : Fin n} (hij : i ≠ j) :
    (runsMeasure n).map (fun b => (b i, b j)) = (runsMeasure 2).map (fun b => (b 0, b 1)) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton (Fin n) := ⟨fun a b => by omega⟩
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
  have hm_pair : Measurable (fun b : Fin n → Finset Card => (b i₀, b i₁)) :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)
  have hm_pre :
      Measurable (fun (b : Fin n → Finset Card) (k : Fin 2) => b (Fin.castLE hn2 k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin 2) => b (Fin.castLE hn2 k))
      fun k => measurable_pi_apply _
  have hm_σ : Measurable (fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k)) :=
    Measurable.of_eval (f := fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k))
      fun k => measurable_pi_apply (σ k)
  have hm_2 : Measurable (fun b : Fin 2 → Finset Card => (b 0, b 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hcomp :
      (fun b : Fin n → Finset Card => (b i₀, b i₁)) ∘
        (fun (b : Fin n → Finset Card) (k : Fin n) => b (σ k)) = fun b => (b i, b j) := by
    funext b; simp [hσ0, hσ1]
  calc (runsMeasure n).map (fun b => (b i, b j))
      = ((runsMeasure n).map (fun b k => b (σ k))).map (fun b => (b i₀, b i₁)) := by
        rw [Measure.map_map hm_pair hm_σ, hcomp]
    _ = (runsMeasure n).map (fun b => (b i₀, b i₁)) := by rw [perm_map_runsMeasure σ]
    _ = ((runsMeasure n).map (fun b (k : Fin 2) => b (Fin.castLE hn2 k))).map
          (fun b' : Fin 2 → Finset Card => (b' 0, b' 1)) := by
        rw [Measure.map_map hm_2 hm_pre]
        rfl
    _ = (runsMeasure 2).map (fun b' => (b' 0, b' 1)) := by rw [map_runsMeasure_prefix hn2 hn]

theorem card_filter_validRuns_two_suitCounts (t₁ t₂ : Fin 4 → ℕ) :
    ((validRuns 2).filter (fun b => suitCounts (b 0) = t₁ ∧ suitCounts (b 1) = t₂)).card =
      if t₁ ∈ suitSimplex ∧ t₂ ∈ suitSimplex then
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂
      else 0 := by
  split_ifs with ht
  · rcases ht with ⟨ht₁, ht₂⟩
    have hmem1 := (mem_suitSimplex_iff t₁).mp ht₁
    have hmem2 := (mem_suitSimplex_iff t₂).mp ht₂
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => b 0)
      (t := (ex5Rem48.powersetCard 5).filter (fun b₀ => suitCounts b₀ = t₁))
      fun b hb => by
        have hb' := mem_filter.mp hb
        exact mem_filter.mpr ⟨(mem_validRuns_iff.mp hb'.1).1 0, hb'.2.1⟩]
    have hfib : ∀ b₀ ∈ (ex5Rem48.powersetCard 5).filter (fun b₀ => suitCounts b₀ = t₁),
        (((validRuns 2).filter (fun b => suitCounts (b 0) = t₁ ∧ suitCounts (b 1) = t₂)).filter
          (fun b => b 0 = b₀)).card = suitWeightNat (fun i => 12 - t₁ i) t₂ := by
      intro b₀ hb₀
      simp only [mem_filter] at hb₀
      have hsub0 := (mem_powersetCard.mp hb₀.1).1
      have hbij : (((validRuns 2).filter
            (fun b => suitCounts (b 0) = t₁ ∧ suitCounts (b 1) = t₂)).filter
            (fun b => b 0 = b₀)).card =
          (((ex5Rem48 \ b₀).powersetCard 5).filter (fun b₁ => suitCounts b₁ = t₂)).card := by
        refine Finset.card_bij (fun b _ => b 1) ?_ ?_ ?_
        · intro b hb
          simp only [mem_filter, mem_validRuns_iff] at hb
          have hb1 := mem_powersetCard.mp (hb.1.1.1 1)
          have hdisj : Disjoint (b 0) (b 1) := hb.1.1.2 0 1 (by decide)
          rw [hb.2] at hdisj
          exact mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hb1.1, hdisj.symm⟩, hb1.2⟩, hb.1.2.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [mem_filter] at hb₁ hb₂
          funext i
          fin_cases i
          · exact hb₁.2.trans hb₂.2.symm
          · exact heq
        · intro b₁ hb₁
          simp only [mem_filter, mem_powersetCard, subset_sdiff] at hb₁
          refine ⟨fun i => if i = 0 then b₀ else b₁, mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_validRuns_iff.mpr ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, rfl⟩, rfl⟩
          · fin_cases i
            · exact hb₀.1
            · exact mem_powersetCard.mpr ⟨hb₁.1.1.1, hb₁.1.2⟩
          · fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hb₁.1.1.2.symm
            · exact hb₁.1.1.2
            · exact absurd rfl hij
          · exact ⟨hb₀.2, hb₁.2⟩
      rw [hbij, card_filter_powersetCard_suitCounts (ex5Rem48 \ b₀) hmem2, suitWeightNat_def]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [suitCap_apply, ← suitCap_ex5Rem48 i, suitCap_apply, ← hb₀.2, suitCounts_apply]
      have hfilt : (ex5Rem48 \ b₀).filter (fun c => c.1 = suitEquivFin4.symm i) =
          (ex5Rem48.filter (fun c => c.1 = suitEquivFin4.symm i)) \
            (b₀.filter (fun c => c.1 = suitEquivFin4.symm i)) := by
        ext c; simp only [mem_filter, mem_sdiff]; tauto
      rw [hfilt, card_sdiff_of_subset (filter_subset_filter _ hsub0)]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul,
      card_filter_powersetCard_suitCounts ex5Rem48 hmem1, suitWeightNat_def]
    simp_rw [suitCap_ex5Rem48]
    congr 1
    rw [suitWeightNat_def]
  · rw [card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hbt
    have hb' := mem_validRuns_iff.mp hb
    apply ht
    refine ⟨(mem_suitSimplex_iff _).mpr ?_, (mem_suitSimplex_iff _).mpr ?_⟩
    · rw [← hbt.1, sum_suitCounts_eq_card, (mem_powersetCard.mp (hb'.1 0)).2]
    · rw [← hbt.2, sum_suitCounts_eq_card, (mem_powersetCard.mp (hb'.1 1)).2]

/-- Exact two-run joint probability `\eqref{jointdist}` transition weight on suit-count pairs. -/
theorem map_runsMeasure_jointSuitCounts_singleton {t₁ t₂ : Fin 4 → ℕ}
    (ht₁ : t₁ ∈ suitSimplex) (ht₂ : t₂ ∈ suitSimplex) :
    ((runsMeasure 2).map (fun b => (suitCounts (b 0), suitCounts (b 1)))).real {(t₁, t₂)} =
      (ex5SuitWeight t₁ *
        TauCeti.Probability.multivariateHypergeometricWeight (fun i => 12 - t₁ i) t₂).toReal := by
  classical
  have hprob : IsProbabilityMeasure (runsMeasure 2) := isProbabilityMeasure_runsMeasure (by decide)
  have hm : Measurable (fun b : Fin 2 → Finset Card => (suitCounts (b 0), suitCounts (b 1))) :=
    measurable_of_countable _
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton (t₁, t₂)), runsMeasure_def,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply]
  have hfilt : (validRuns 2).filter
      (fun x => x ∈ (fun b => (suitCounts (b 0), suitCounts (b 1))) ⁻¹' {(t₁, t₂)}) =
      (validRuns 2).filter (fun x => suitCounts (x 0) = t₁ ∧ suitCounts (x 1) = t₂) := by
    ext b; simp
  rw [hfilt, card_filter_validRuns_two_suitCounts,
    ite_eq_left_iff.mpr (fun h => absurd ⟨ht₁, ht₂⟩ h), validRuns_card_two,
    ex5SuitWeight_def, TauCeti.Probability.multivariateHypergeometricWeight_def,
    TauCeti.Probability.multivariateHypergeometricWeight_def]
  have hs1 : ∑ i : Fin 4, t₁ i = 5 := (mem_suitSimplex_iff t₁).mp ht₁
  have hs2 : ∑ i : Fin 4, t₂ i = 5 := (mem_suitSimplex_iff t₂).mp ht₂
  have h48 : ∑ _i : Fin 4, (12 : ℕ) = 48 := by decide
  have h43 : ∑ i : Fin 4, (12 - t₁ i) = 43 := by
    have hle : ∀ i : Fin 4, t₁ i ≤ 12 := fun i =>
      le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (by omega)
    simp only [Fin.sum_univ_four] at hs1 hle ⊢
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    omega
  rw [hs1, hs2, h48, h43]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_prod, suitWeightNat_def]
  have h48_ne : ((Nat.choose 48 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have h43_ne : ((Nat.choose 43 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  field_simp [h48_ne, h43_ne]
  rw [mul_assoc]
  congr 1
  exact_mod_cast preflopRunItTwiceCount_eq.2

end Papers.arxiv_2409_03607
