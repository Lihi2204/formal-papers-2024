module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Agarwal, Sayan Bandyapadhyay,
   "Extraction Theorems With Small Extraction Numbers", arXiv:2411.18655,
   https://arxiv.org/abs/2411.18655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2411_18655.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extraction Theorem for 1D Intervals

This module formalizes Section 3.1 (`\label{1D}`, `main.tex:211-241`) of Arjun Agarwal and
Sayan Bandyapadhyay, *Extraction Theorems With Small Extraction Numbers* (`arXiv:2411.18655`).

## Main definitions

* `Papers.arxiv_2411_18655.ClosedInterval`: closed non-degenerate real interval `[a, b]` with
  `a < b`.
* `Papers.arxiv_2411_18655.keyIntervals`: greedy sequence of key intervals
  $\mathcal{I}' = \{I_{i^1}, \ldots, I_{i^\tau}\} \subseteq \mathcal{I}$.

## Main results

* `Papers.arxiv_2411_18655.keyIntervals_disjoint_of_two_le_dist` and
  `keyIntervals_inter_iff_of_isConnected`: Observation 1 (`main.tex:224-226`) — in a connected
  union, each interior key interval intersects only its immediate neighbors in $\mathcal{I}'$.
* `Papers.arxiv_2411_18655.intervals_proper_two_coloring`: Lemma 1 (`\label{lem:intervals}`,
  `main.tex:213-215`) — every finite set of intervals admits a proper 2-coloring of
  $H(\mathcal{I})$.
* `Papers.arxiv_2411_18655.extraction_theorem_intervals`: Theorem (`main.tex:236-238`) —
  intervals admit an extraction number of `2`, and this bound is tight on a two-interval instance.
-/

public section

namespace Papers.arxiv_2411_18655

/-- A closed non-degenerate interval `[a, b]` on the real line with `a < b` (`main.tex:221-222`). -/
@[ext]
structure ClosedInterval where
  /-- Left endpoint `a`. -/
  a : ℝ
  /-- Right endpoint `b`. -/
  b : ℝ
  /-- Strict endpoint ordering `a < b`. -/
  hab : a < b

/-- The underlying point set `Set.Icc I.a I.b` of a closed interval `I`. -/
def ClosedInterval.toSet (I : ClosedInterval) : Set ℝ :=
  Set.Icc I.a I.b

/-- Membership characterization for `ClosedInterval.toSet`. -/
lemma ClosedInterval.mem_toSet_iff {I : ClosedInterval} {x : ℝ} :
    x ∈ I.toSet ↔ I.a ≤ x ∧ x ≤ I.b :=
  Iff.rfl

private lemma exists_minAMaxB (S : Finset ClosedInterval) (hS : S.Nonempty) :
    ∃ K ∈ S, (∀ I ∈ S, K.a ≤ I.a) ∧ (∀ I ∈ S, I.a = K.a → I.b ≤ K.b) := by
  classical
  obtain ⟨K₀, hK₀, hminA⟩ := Finset.exists_min_image S ClosedInterval.a hS
  let cand := S.filter (fun I ↦ I.a = K₀.a)
  have hcand : cand.Nonempty := ⟨K₀, Finset.mem_filter.mpr ⟨hK₀, rfl⟩⟩
  obtain ⟨K, hK, hmaxB⟩ := Finset.exists_max_image cand ClosedInterval.b hcand
  have hK_mem : K ∈ S := (Finset.mem_filter.mp hK).1
  have hK_a : K.a = K₀.a := (Finset.mem_filter.mp hK).2
  refine ⟨K, hK_mem, fun I hI ↦ hK_a ▸ hminA I hI, fun I hI ha ↦ ?_⟩
  exact hmaxB I (Finset.mem_filter.mpr ⟨hI, ha.trans hK_a⟩)

private lemma exists_maxBMinA (S : Finset ClosedInterval) (hS : S.Nonempty) :
    ∃ K ∈ S, (∀ I ∈ S, I.b ≤ K.b) ∧ (∀ I ∈ S, I.b = K.b → K.a ≤ I.a) := by
  classical
  obtain ⟨K₀, hK₀, hmaxB⟩ := Finset.exists_max_image S ClosedInterval.b hS
  let cand := S.filter (fun I ↦ I.b = K₀.b)
  have hcand : cand.Nonempty := ⟨K₀, Finset.mem_filter.mpr ⟨hK₀, rfl⟩⟩
  obtain ⟨K, hK, hminA⟩ := Finset.exists_min_image cand ClosedInterval.a hcand
  have hK_mem : K ∈ S := (Finset.mem_filter.mp hK).1
  have hK_b : K.b = K₀.b := (Finset.mem_filter.mp hK).2
  refine ⟨K, hK_mem, fun I hI ↦ hK_b ▸ hmaxB I hI, fun I hI hb ↦ ?_⟩
  exact hminA I (Finset.mem_filter.mpr ⟨hI, hb.trans hK_b⟩)

private noncomputable def nextKey (rem : Finset ClosedInterval) (hrem : rem.Nonempty)
    (prev : Option ClosedInterval) : ClosedInterval := by
  classical
  exact match prev with
  | none => (exists_minAMaxB rem hrem).choose
  | some p =>
      if hcand : (rem.filter (fun I ↦ I.a ≤ p.b)).Nonempty then
        (exists_maxBMinA (rem.filter (fun I ↦ I.a ≤ p.b)) hcand).choose
      else
        (exists_minAMaxB rem hrem).choose

private lemma nextKey_mem (rem : Finset ClosedInterval) (hrem : rem.Nonempty)
    (prev : Option ClosedInterval) : nextKey rem hrem prev ∈ rem := by
  classical
  unfold nextKey
  cases prev with
  | none => exact (exists_minAMaxB rem hrem).choose_spec.1
  | some p =>
      dsimp only
      split_ifs with hcand
      · exact (Finset.mem_filter.mp (exists_maxBMinA _ hcand).choose_spec.1).1
      · exact (exists_minAMaxB rem hrem).choose_spec.1

private lemma nextKey_none_spec (rem : Finset ClosedInterval) (hrem : rem.Nonempty) :
    (∀ I ∈ rem, (nextKey rem hrem none).a ≤ I.a) ∧
      (∀ I ∈ rem, I.a = (nextKey rem hrem none).a → I.b ≤ (nextKey rem hrem none).b) := by
  classical
  have h := (exists_minAMaxB rem hrem).choose_spec
  simpa [nextKey] using And.intro h.2.1 h.2.2

private lemma nextKey_some_spec (rem : Finset ClosedInterval) (hrem : rem.Nonempty)
    (p : ClosedInterval) :
    if ∃ I ∈ rem, I.a ≤ p.b then
      (nextKey rem hrem (some p)).a ≤ p.b ∧
        (∀ I ∈ rem, I.a ≤ p.b → I.b ≤ (nextKey rem hrem (some p)).b) ∧
        (∀ I ∈ rem, I.a ≤ p.b → I.b = (nextKey rem hrem (some p)).b →
          (nextKey rem hrem (some p)).a ≤ I.a)
    else
      (∀ I ∈ rem, p.b < I.a) ∧
        (∀ I ∈ rem, (nextKey rem hrem (some p)).a ≤ I.a) ∧
        (∀ I ∈ rem, I.a = (nextKey rem hrem (some p)).a →
          I.b ≤ (nextKey rem hrem (some p)).b) := by
  classical
  split_ifs with hex
  · have hcand : (rem.filter (fun I ↦ I.a ≤ p.b)).Nonempty := by
      rcases hex with ⟨I, hI, ha⟩
      exact ⟨I, Finset.mem_filter.mpr ⟨hI, ha⟩⟩
    have hnk : nextKey rem hrem (some p) =
        (exists_maxBMinA (rem.filter (fun I ↦ I.a ≤ p.b)) hcand).choose := by
      unfold nextKey
      simp only [hcand, ↓reduceDIte]
    rw [hnk]
    have h := (exists_maxBMinA (rem.filter (fun I ↦ I.a ≤ p.b)) hcand).choose_spec
    exact ⟨(Finset.mem_filter.mp h.1).2,
      fun I hI ha ↦ h.2.1 I (Finset.mem_filter.mpr ⟨hI, ha⟩),
      fun I hI ha hb ↦ h.2.2 I (Finset.mem_filter.mpr ⟨hI, ha⟩) hb⟩
  · have hcand : ¬ (rem.filter (fun I ↦ I.a ≤ p.b)).Nonempty := by
      intro ⟨I, hI⟩
      exact hex ⟨I, (Finset.mem_filter.mp hI).1, (Finset.mem_filter.mp hI).2⟩
    have hnk : nextKey rem hrem (some p) = (exists_minAMaxB rem hrem).choose := by
      unfold nextKey
      simp only [hcand, ↓reduceDIte]
    rw [hnk]
    have h := (exists_minAMaxB rem hrem).choose_spec
    exact ⟨fun I hI ↦ lt_of_not_ge fun hle ↦ hex ⟨I, hI, hle⟩, h.2.1, h.2.2⟩

private noncomputable def filterGtB (rem : Finset ClosedInterval) (K : ClosedInterval) :
    Finset ClosedInterval := by
  classical
  exact rem.filter (fun I ↦ K.b < I.b)

private lemma mem_filterGtB_iff {rem : Finset ClosedInterval} {K I : ClosedInterval} :
    I ∈ filterGtB rem K ↔ I ∈ rem ∧ K.b < I.b := by
  classical
  simp [filterGtB]

private lemma card_filterGtB_lt {rem : Finset ClosedInterval} {K : ClosedInterval} (hK : K ∈ rem) :
    (filterGtB rem K).card < rem.card := by
  classical
  refine Finset.card_lt_card ⟨fun I hI ↦ (mem_filterGtB_iff.mp hI).1, fun hsub ↦ ?_⟩
  exact lt_irrefl K.b (mem_filterGtB_iff.mp (hsub hK)).2

/-- Auxiliary recursive builder for the greedy key-interval chain. -/
private noncomputable def keyIntervalsAux (rem : Finset ClosedInterval)
    (prev : Option ClosedInterval) : List ClosedInterval :=
  if hrem : rem.Nonempty then
    let next := nextKey rem hrem prev
    next :: keyIntervalsAux (filterGtB rem next) (some next)
  else []
termination_by rem.card
decreasing_by exact card_filterGtB_lt (nextKey_mem rem hrem prev)

/-- The greedy sequence of key intervals $\mathcal{I}' = [I_{i^1}, \ldots, I_{i^\tau}]$
(`main.tex:222`). -/
noncomputable def keyIntervals (ℐ : Finset ClosedInterval) : List ClosedInterval :=
  keyIntervalsAux ℐ none

/-- Inductive specification of the greedy key-interval chain. -/
private structure IsGreedyChain (rem : Finset ClosedInterval) (prev : Option ClosedInterval)
    (L : List ClosedInterval) : Prop where
  mem_rem : ∀ I ∈ L, I ∈ rem
  strictMono_b : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i].b < L[j].b
  head_prop : ∀ h0 : 0 < L.length,
    match prev with
    | none =>
        (∀ I ∈ rem, L[0].a ≤ I.a) ∧ (∀ I ∈ rem, I.a = L[0].a → I.b ≤ L[0].b)
    | some p =>
        if ∃ I ∈ rem, I.a ≤ p.b then
          L[0].a ≤ p.b ∧ (∀ I ∈ rem, I.a ≤ p.b → I.b ≤ L[0].b) ∧
            (∀ I ∈ rem, I.a ≤ p.b → I.b = L[0].b → L[0].a ≤ I.a)
        else
          (∀ I ∈ rem, p.b < I.a) ∧ (∀ I ∈ rem, L[0].a ≤ I.a) ∧
            (∀ I ∈ rem, I.a = L[0].a → I.b ≤ L[0].b)
  step_prop : ∀ (j : ℕ) (hj : j + 1 < L.length),
    if ∃ I ∈ rem, L[j].b < I.b ∧ I.a ≤ L[j].b then
      L[j + 1].a ≤ L[j].b ∧
        (∀ I ∈ rem, L[j].b < I.b → I.a ≤ L[j].b → I.b ≤ L[j + 1].b) ∧
        (∀ I ∈ rem, L[j].b < I.b → I.a ≤ L[j].b → I.b = L[j + 1].b → L[j + 1].a ≤ I.a)
    else
      (∀ I ∈ rem, L[j].b < I.b → L[j].b < I.a) ∧
        (∀ I ∈ rem, L[j].b < I.b → L[j + 1].a ≤ I.a) ∧
        (∀ I ∈ rem, L[j].b < I.b → I.a = L[j + 1].a → I.b ≤ L[j + 1].b)
  covers_b : ∀ I ∈ rem, ∃ (j : ℕ) (hj : j < L.length), I.b ≤ L[j].b

private lemma keyIntervalsAux_spec (rem : Finset ClosedInterval) (prev : Option ClosedInterval) :
    IsGreedyChain rem prev (keyIntervalsAux rem prev) := by
  induction hcard : rem.card using Nat.strong_induction_on generalizing rem prev with
  | ind n ih =>
    rw [keyIntervalsAux]
    by_cases hrem : rem.Nonempty
    · simp only [hrem, ↓reduceDIte]
      set next := nextKey rem hrem prev
      have hnext_mem : next ∈ rem := nextKey_mem rem hrem prev
      set rem' := filterGtB rem next
      have hlt : rem'.card < n := hcard ▸ card_filterGtB_lt hnext_mem
      have htail := ih rem'.card hlt rem' (some next) rfl
      set tail := keyIntervalsAux rem' (some next)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro I hI
        rcases List.mem_cons.mp hI with rfl | hI'
        · exact hnext_mem
        · exact (mem_filterGtB_iff.mp (htail.mem_rem I hI')).1
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < tail.length := by simpa using hj
            have hmem : tail[j'] ∈ rem' := htail.mem_rem _ (List.getElem_mem hj')
            simpa using (mem_filterGtB_iff.mp hmem).2
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simpa using htail.strictMono_b i' j' (by simpa using hi) (by simpa using hj)
              (by omega)
      · intro _
        cases prev with
        | none => exact nextKey_none_spec rem hrem
        | some p => exact nextKey_some_spec rem hrem p
      · intro j hj
        cases j with
        | zero =>
          have h0 : 0 < tail.length := by simpa using hj
          have hp := htail.head_prop h0
          dsimp only at hp
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hex_iff : (∃ I ∈ rem', I.a ≤ next.b) ↔ (∃ I ∈ rem, next.b < I.b ∧ I.a ≤ next.b) := by
            constructor
            · rintro ⟨I, hI, ha⟩
              rcases mem_filterGtB_iff.mp hI with ⟨hIr, hb⟩
              exact ⟨I, hIr, hb, ha⟩
            · rintro ⟨I, hI, hb, ha⟩
              exact ⟨I, mem_filterGtB_iff.mpr ⟨hI, hb⟩, ha⟩
          by_cases hex : ∃ I ∈ rem, next.b < I.b ∧ I.a ≤ next.b
          · simp only [hex, ↓reduceIte]
            simp only [hex_iff.mpr hex, ↓reduceIte] at hp
            exact ⟨hp.1,
              fun I hI hb ha ↦ hp.2.1 I (mem_filterGtB_iff.mpr ⟨hI, hb⟩) ha,
              fun I hI hb ha hbeq ↦ hp.2.2 I (mem_filterGtB_iff.mpr ⟨hI, hb⟩) ha hbeq⟩
          · simp only [hex, ↓reduceIte]
            simp only [mt hex_iff.mp hex, ↓reduceIte] at hp
            exact ⟨fun I hI hb ↦ hp.1 I (mem_filterGtB_iff.mpr ⟨hI, hb⟩),
              fun I hI hb ↦ hp.2.1 I (mem_filterGtB_iff.mpr ⟨hI, hb⟩),
              fun I hI hb ha ↦ hp.2.2 I (mem_filterGtB_iff.mpr ⟨hI, hb⟩) ha⟩
        | succ j' =>
          have hj' : j' + 1 < tail.length := by simpa using hj
          have hsp := htail.step_prop j' hj'
          have hlt_next : next.b < tail[j'].b :=
            (mem_filterGtB_iff.mp (htail.mem_rem _ (List.getElem_mem (by omega)))).2
          have hex_iff : (∃ I ∈ rem', tail[j'].b < I.b ∧ I.a ≤ tail[j'].b) ↔
              (∃ I ∈ rem, tail[j'].b < I.b ∧ I.a ≤ tail[j'].b) := by
            constructor
            · rintro ⟨I, hI, hb, ha⟩
              exact ⟨I, (mem_filterGtB_iff.mp hI).1, hb, ha⟩
            · rintro ⟨I, hI, hb, ha⟩
              exact ⟨I, mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩, hb, ha⟩
          simp only [List.getElem_cons_succ]
          by_cases hex : ∃ I ∈ rem, tail[j'].b < I.b ∧ I.a ≤ tail[j'].b
          · simp only [hex, ↓reduceIte]
            simp only [hex_iff.mpr hex, ↓reduceIte] at hsp
            refine ⟨hsp.1,
              fun I hI hb ha ↦ hsp.2.1 I (mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩) hb ha,
              fun I hI hb ha hbeq ↦
                hsp.2.2 I (mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩) hb ha hbeq⟩
          · simp only [hex, ↓reduceIte]
            simp only [mt hex_iff.mp hex, ↓reduceIte] at hsp
            refine ⟨fun I hI hb ↦ hsp.1 I (mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩) hb,
              fun I hI hb ↦ hsp.2.1 I (mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩) hb,
              fun I hI hb ha ↦ hsp.2.2 I (mem_filterGtB_iff.mpr ⟨hI, lt_trans hlt_next hb⟩) hb ha⟩
      · intro I hI
        by_cases hb : I.b ≤ next.b
        · exact ⟨0, by simp, hb⟩
        · have hI' : I ∈ rem' := mem_filterGtB_iff.mpr ⟨hI, lt_of_not_ge hb⟩
          rcases htail.covers_b I hI' with ⟨j, hj, hle⟩
          exact ⟨j + 1, by simpa using hj, hle⟩
    · simp only [hrem, ↓reduceDIte]
      refine ⟨by simp, by simp, by simp, by simp, fun I hI ↦ (hrem ⟨I, hI⟩).elim⟩

private lemma keyIntervals_spec (ℐ : Finset ClosedInterval) :
    IsGreedyChain ℐ none (keyIntervals ℐ) :=
  keyIntervalsAux_spec ℐ none

/-- Every key interval belongs to `ℐ`. -/
lemma keyIntervals_mem {ℐ : Finset ClosedInterval} {I : ClosedInterval}
    (hI : I ∈ keyIntervals ℐ) : I ∈ ℐ :=
  (keyIntervals_spec ℐ).mem_rem I hI

/-- Key intervals have strictly increasing right endpoints. -/
lemma keyIntervals_strictMono_b (ℐ : Finset ClosedInterval) {i j : ℕ}
    (hi : i < (keyIntervals ℐ).length) (hj : j < (keyIntervals ℐ).length) (hij : i < j) :
    (keyIntervals ℐ)[i].b < (keyIntervals ℐ)[j].b :=
  (keyIntervals_spec ℐ).strictMono_b i j hi hj hij

/-- Key intervals are pairwise distinct. -/
lemma keyIntervals_nodup (ℐ : Finset ClosedInterval) : (keyIntervals ℐ).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hltb := keyIntervals_strictMono_b ℐ i.isLt j.isLt hlt
    rw [hij] at hltb
    exact lt_irrefl _ hltb
  · have hltb := keyIntervals_strictMono_b ℐ j.isLt i.isLt hgt
    rw [hij] at hltb
    exact lt_irrefl _ hltb

/-- **Observation 1 (disjointness part, `main.tex:224-226`)**: non-consecutive key intervals
satisfy `b_i < a_j` whenever `i + 2 ≤ j`, hence are pairwise disjoint. -/
theorem keyIntervals_b_lt_a_of_two_le_dist (ℐ : Finset ClosedInterval) {i j : ℕ}
    (hi : i < (keyIntervals ℐ).length) (hj : j < (keyIntervals ℐ).length) (hdist : i + 2 ≤ j) :
    (keyIntervals ℐ)[i].b < (keyIntervals ℐ)[j].a := by
  have hspec := keyIntervals_spec ℐ
  have hsp := hspec.step_prop i (by omega)
  have hmem_j : (keyIntervals ℐ)[j] ∈ ℐ := hspec.mem_rem _ (List.getElem_mem hj)
  have hbi_lt_bj : (keyIntervals ℐ)[i].b < (keyIntervals ℐ)[j].b :=
    hspec.strictMono_b i j hi hj (by omega)
  have hbi1_lt_bj : (keyIntervals ℐ)[i + 1].b < (keyIntervals ℐ)[j].b :=
    hspec.strictMono_b (i + 1) j (by omega) hj (by omega)
  by_cases hex : ∃ I ∈ ℐ, (keyIntervals ℐ)[i].b < I.b ∧ I.a ≤ (keyIntervals ℐ)[i].b
  · simp only [hex, ↓reduceIte] at hsp
    by_contra hle
    have hle' : (keyIntervals ℐ)[j].a ≤ (keyIntervals ℐ)[i].b := not_lt.mp hle
    have := hsp.2.1 (keyIntervals ℐ)[j] hmem_j hbi_lt_bj hle'
    linarith
  · simp only [hex, ↓reduceIte] at hsp
    exact hsp.1 (keyIntervals ℐ)[j] hmem_j hbi_lt_bj

/-- **Observation 1 (`main.tex:224-226`)**: two key intervals at index distance at least `2` are
disjoint. -/
theorem keyIntervals_disjoint_of_two_le_dist (ℐ : Finset ClosedInterval) {i j : ℕ}
    (hi : i < (keyIntervals ℐ).length) (hj : j < (keyIntervals ℐ).length)
    (hdist : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Disjoint (keyIntervals ℐ)[i].toSet (keyIntervals ℐ)[j].toSet := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases hdist with h | h
  · have hlt := keyIntervals_b_lt_a_of_two_le_dist ℐ hi hj h
    linarith [hxi.2, hxj.1]
  · have hlt := keyIntervals_b_lt_a_of_two_le_dist ℐ hj hi h
    linarith [hxj.2, hxi.1]

/-- **Observation 1 (connected union, `main.tex:224-226`)**: when the union of `ℐ` is connected,
consecutive key intervals overlap, so for `0 < j` and `j + 1 < τ`, the key intervals of
$\mathcal{I}' \setminus \{I_{i^j}\}$ intersecting $I_{i^j}$ are precisely $I_{i^{j-1}}$ and
$I_{i^{j+1}}$. -/
theorem keyIntervals_inter_iff_of_isConnected (ℐ : Finset ClosedInterval)
    (hconn : IsConnected (⋃ I ∈ ℐ, I.toSet)) {j k : ℕ}
    (hj : j < (keyIntervals ℐ).length) (hk : k < (keyIntervals ℐ).length) (hne : j ≠ k) :
    ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[k].toSet).Nonempty ↔
      k + 1 = j ∨ j + 1 = k := by
  have hspec := keyIntervals_spec ℐ
  have hconsec : ∀ (r : ℕ) (hr : r + 1 < (keyIntervals ℐ).length),
      (keyIntervals ℐ)[r + 1].a ≤ (keyIntervals ℐ)[r].b := by
    intro r hr
    by_contra hgap
    have hgap' : (keyIntervals ℐ)[r].b < (keyIntervals ℐ)[r + 1].a := lt_of_not_ge hgap
    have hsp := hspec.step_prop r hr
    have hno : ¬ ∃ I ∈ ℐ, (keyIntervals ℐ)[r].b < I.b ∧ I.a ≤ (keyIntervals ℐ)[r].b := by
      intro hex
      simp only [hex, ↓reduceIte] at hsp
      linarith [hsp.1]
    simp only [hno, ↓reduceIte] at hsp
    let mid : ℝ := ((keyIntervals ℐ)[r].b + (keyIntervals ℐ)[r + 1].a) / 2
    have hmid_mem : mid ∈ ⋃ I ∈ ℐ, I.toSet := by
      have h1 : (keyIntervals ℐ)[r].b ∈ ⋃ I ∈ ℐ, I.toSet :=
        Set.mem_biUnion (hspec.mem_rem _ (List.getElem_mem (by omega)))
          ⟨le_of_lt (keyIntervals ℐ)[r].hab, le_rfl⟩
      have h2 : (keyIntervals ℐ)[r + 1].a ∈ ⋃ I ∈ ℐ, I.toSet :=
        Set.mem_biUnion (hspec.mem_rem _ (List.getElem_mem hr))
          ⟨le_rfl, le_of_lt (keyIntervals ℐ)[r + 1].hab⟩
      have hIcc : Set.Icc (keyIntervals ℐ)[r].b (keyIntervals ℐ)[r + 1].a ⊆ ⋃ I ∈ ℐ, I.toSet :=
        hconn.Icc_subset h1 h2
      exact hIcc ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    rcases Set.mem_iUnion₂.mp hmid_mem with ⟨I, hI, ha_mid, hmid_b⟩
    dsimp only [mid] at ha_mid hmid_b
    by_cases hIb : I.b ≤ (keyIntervals ℐ)[r].b
    · linarith
    · have hgt : (keyIntervals ℐ)[r].b < I.b := lt_of_not_ge hIb
      have hge := hsp.2.1 I hI hgt
      linarith
  constructor
  · intro ⟨x, hxj, hxk⟩
    by_contra hnot
    have hdist : j + 2 ≤ k ∨ k + 2 ≤ j := by omega
    exact Set.disjoint_left.mp (keyIntervals_disjoint_of_two_le_dist ℐ hj hk hdist) hxj hxk
  · intro h
    rcases h with rfl | rfl
    · have hle := hconsec k hj
      have hblt := hspec.strictMono_b k (k + 1) hk hj (by omega)
      exact ⟨(keyIntervals ℐ)[k].b, ⟨hle, le_of_lt hblt⟩,
        ⟨le_of_lt (keyIntervals ℐ)[k].hab, le_rfl⟩⟩
    · have hle := hconsec j hk
      have hblt := hspec.strictMono_b j (j + 1) hj hk (by omega)
      exact ⟨(keyIntervals ℐ)[j].b, ⟨le_of_lt (keyIntervals ℐ)[j].hab, le_rfl⟩,
        ⟨hle, le_of_lt hblt⟩⟩

/-- Structural classification of every interval `I ∈ ℐ` relative to `keyIntervals ℐ`. -/
private lemma interval_mem_classification (ℐ : Finset ClosedInterval) {I : ClosedInterval}
    (hI : I ∈ ℐ) :
    (∃ (j : ℕ) (hj : j < (keyIntervals ℐ).length), I.toSet ⊆ (keyIntervals ℐ)[j].toSet) ∨
    (∃ (j : ℕ) (hj : j + 1 < (keyIntervals ℐ).length),
      ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet).Nonempty ∧
      (keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet ⊆ I.toSet ∧
      I.toSet ⊆ (keyIntervals ℐ)[j].toSet ∪ (keyIntervals ℐ)[j + 1].toSet) := by
  classical
  have hspec := keyIntervals_spec ℐ
  have hex : ∃ j : ℕ, ∃ _ : j < (keyIntervals ℐ).length, I.a ≤ (keyIntervals ℐ)[j].b := by
    rcases hspec.covers_b I hI with ⟨j, hj, hle⟩
    exact ⟨j, hj, le_trans (le_of_lt I.hab) hle⟩
  let j := Nat.find hex
  have hj_spec : ∃ _ : j < (keyIntervals ℐ).length, I.a ≤ (keyIntervals ℐ)[j].b := Nat.find_spec hex
  have hj : j < (keyIntervals ℐ).length := hj_spec.1
  have hIa_le : I.a ≤ (keyIntervals ℐ)[j].b := hj_spec.2
  have hLja_le : (keyIntervals ℐ)[j].a ≤ I.a := by
    by_cases hj0 : j = 0
    · have h0 := hspec.head_prop (by omega)
      simpa [hj0] using h0.1 I hI
    · obtain ⟨j', hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hj'_lt : j' < j := by omega
      have hnot : ¬ ∃ _ : j' < (keyIntervals ℐ).length, I.a ≤ (keyIntervals ℐ)[j'].b :=
        Nat.find_min hex hj'_lt
      have hgt : (keyIntervals ℐ)[j'].b < I.a := lt_of_not_ge fun hle ↦ hnot ⟨by omega, hle⟩
      have hsp := hspec.step_prop j' (by omega)
      by_cases hcand :
          ∃ J ∈ ℐ, (keyIntervals ℐ)[j'].b < J.b ∧ J.a ≤ (keyIntervals ℐ)[j'].b
      · simp only [hcand, ↓reduceIte] at hsp
        have hstep : (keyIntervals ℐ)[j].a ≤ (keyIntervals ℐ)[j'].b := by simpa [hj_eq] using hsp.1
        linarith
      · simp only [hcand, ↓reduceIte] at hsp
        simpa [hj_eq] using hsp.2.1 I hI (lt_trans hgt I.hab)
  by_cases hIb_le : I.b ≤ (keyIntervals ℐ)[j].b
  · left
    exact ⟨j, hj, fun x hx ↦ ⟨le_trans hLja_le hx.1, le_trans hx.2 hIb_le⟩⟩
  · have hIb_gt : (keyIntervals ℐ)[j].b < I.b := lt_of_not_ge hIb_le
    have hj1 : j + 1 < (keyIntervals ℐ).length := by
      by_contra hnot
      rcases hspec.covers_b I hI with ⟨k, hk, hle⟩
      have hkj : k ≤ j := by omega
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · linarith
      · have := hspec.strictMono_b k j hk hj hlt
        linarith
    have hsp := hspec.step_prop j hj1
    have hcand : ∃ J ∈ ℐ, (keyIntervals ℐ)[j].b < J.b ∧ J.a ≤ (keyIntervals ℐ)[j].b :=
      ⟨I, hI, hIb_gt, hIa_le⟩
    simp only [hcand, ↓reduceIte] at hsp
    have hIb_le1 : I.b ≤ (keyIntervals ℐ)[j + 1].b := hsp.2.1 I hI hIb_gt hIa_le
    by_cases hIa_ge1 : (keyIntervals ℐ)[j + 1].a ≤ I.a
    · left
      exact ⟨j + 1, hj1, fun x hx ↦ ⟨le_trans hIa_ge1 hx.1, le_trans hx.2 hIb_le1⟩⟩
    · right
      have hIa_lt1 : I.a < (keyIntervals ℐ)[j + 1].a := lt_of_not_ge hIa_ge1
      refine ⟨j, hj1, ⟨(keyIntervals ℐ)[j].b, ⟨le_of_lt (keyIntervals ℐ)[j].hab, le_rfl⟩,
        ⟨hsp.1, le_of_lt (hspec.strictMono_b j (j + 1) hj hj1 (by omega))⟩⟩, ?_, ?_⟩
      · intro x ⟨hxj, hxj1⟩
        exact ⟨le_trans (le_of_lt hIa_lt1) hxj1.1, le_trans hxj.2 (le_of_lt hIb_gt)⟩
      · intro x hx
        by_cases hxb : x ≤ (keyIntervals ℐ)[j].b
        · exact Or.inl ⟨le_trans hLja_le hx.1, hxb⟩
        · exact Or.inr ⟨le_trans hsp.1 (le_of_lt (lt_of_not_ge hxb)), le_trans hx.2 hIb_le1⟩

/-- Uniqueness of the consecutive key overlap contained in a non-key interval `I ∈ ℐ \ ℐ'`. -/
private lemma keyIntervals_overlap_unique (ℐ : Finset ClosedInterval) {I : ClosedInterval}
    (hI : I ∈ ℐ) (hnot : I ∉ keyIntervals ℐ) {r s : ℕ}
    (hr : r + 1 < (keyIntervals ℐ).length) (hs : s + 1 < (keyIntervals ℐ).length)
    (hne_r : ((keyIntervals ℐ)[r].toSet ∩ (keyIntervals ℐ)[r + 1].toSet).Nonempty)
    (hne_s : ((keyIntervals ℐ)[s].toSet ∩ (keyIntervals ℐ)[s + 1].toSet).Nonempty)
    (hsub_r : (keyIntervals ℐ)[r].toSet ∩ (keyIntervals ℐ)[r + 1].toSet ⊆ I.toSet)
    (hsub_s : (keyIntervals ℐ)[s].toSet ∩ (keyIntervals ℐ)[s + 1].toSet ⊆ I.toSet) :
    r = s := by
  have haux : ∀ r s (hr : r + 1 < (keyIntervals ℐ).length) (hs : s + 1 < (keyIntervals ℐ).length),
      ((keyIntervals ℐ)[r].toSet ∩ (keyIntervals ℐ)[r + 1].toSet).Nonempty →
      ((keyIntervals ℐ)[s].toSet ∩ (keyIntervals ℐ)[s + 1].toSet).Nonempty →
      (keyIntervals ℐ)[r].toSet ∩ (keyIntervals ℐ)[r + 1].toSet ⊆ I.toSet →
      (keyIntervals ℐ)[s].toSet ∩ (keyIntervals ℐ)[s + 1].toSet ⊆ I.toSet →
      r < s → False := by
    intro r s hr hs hne_r hne_s hsub_r hsub_s hrs
    have hspec := keyIntervals_spec ℐ
    rcases hne_r with ⟨xr, hxr_r, hxr_r1⟩
    rcases hne_s with ⟨xs, hxs_s, hxs_s1⟩
    have hLar1_le : (keyIntervals ℐ)[r + 1].a ≤ (keyIntervals ℐ)[r].b := le_trans hxr_r1.1 hxr_r.2
    have hLas1_le : (keyIntervals ℐ)[s + 1].a ≤ (keyIntervals ℐ)[s].b := le_trans hxs_s1.1 hxs_s.2
    have hLrb_in : (keyIntervals ℐ)[r].b ∈
        (keyIntervals ℐ)[r].toSet ∩ (keyIntervals ℐ)[r + 1].toSet :=
      ⟨⟨le_of_lt (keyIntervals ℐ)[r].hab, le_rfl⟩,
        ⟨hLar1_le, le_of_lt (hspec.strictMono_b r (r + 1) (by omega) hr (by omega))⟩⟩
    have hLsb_in : (keyIntervals ℐ)[s].b ∈
        (keyIntervals ℐ)[s].toSet ∩ (keyIntervals ℐ)[s + 1].toSet :=
      ⟨⟨le_of_lt (keyIntervals ℐ)[s].hab, le_rfl⟩,
        ⟨hLas1_le, le_of_lt (hspec.strictMono_b s (s + 1) (by omega) hs (by omega))⟩⟩
    have hIa_le_Lrb : I.a ≤ (keyIntervals ℐ)[r].b := (hsub_r hLrb_in).1
    have hLsb_le_Ib : (keyIntervals ℐ)[s].b ≤ I.b := (hsub_s hLsb_in).2
    have hLr1b_le_Lsb : (keyIntervals ℐ)[r + 1].b ≤ (keyIntervals ℐ)[s].b := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrs) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hspec.strictMono_b (r + 1) s hr (by omega) hlt)
    have hLrb_lt_Ib : (keyIntervals ℐ)[r].b < I.b :=
      lt_of_lt_of_le (hspec.strictMono_b r (r + 1) (by omega) hr (by omega))
        (le_trans hLr1b_le_Lsb hLsb_le_Ib)
    have hsp := hspec.step_prop r hr
    have hcand : ∃ J ∈ ℐ, (keyIntervals ℐ)[r].b < J.b ∧ J.a ≤ (keyIntervals ℐ)[r].b :=
      ⟨I, hI, hLrb_lt_Ib, hIa_le_Lrb⟩
    simp only [hcand, ↓reduceIte] at hsp
    have hIb_le : I.b ≤ (keyIntervals ℐ)[r + 1].b := hsp.2.1 I hI hLrb_lt_Ib hIa_le_Lrb
    have hIb_eq : I.b = (keyIntervals ℐ)[r + 1].b :=
      le_antisymm hIb_le (le_trans hLr1b_le_Lsb hLsb_le_Ib)
    have hLr1a_le_Ia : (keyIntervals ℐ)[r + 1].a ≤ I.a :=
      hsp.2.2 I hI hLrb_lt_Ib hIa_le_Lrb hIb_eq
    have hIa_le_Lr1a : I.a ≤ (keyIntervals ℐ)[r + 1].a := by
      by_cases hcmp : (keyIntervals ℐ)[r].a ≤ (keyIntervals ℐ)[r + 1].a
      · exact (hsub_r ⟨⟨hcmp, hLar1_le⟩, ⟨le_rfl, le_of_lt (keyIntervals ℐ)[r + 1].hab⟩⟩).1
      · exfalso
        by_cases hr0 : r = 0
        · subst hr0
          have h0 := hspec.head_prop (by omega)
          have hmem := hspec.mem_rem _ (List.getElem_mem hr)
          exact hcmp (h0.1 (keyIntervals ℐ)[1] hmem)
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hlt := keyIntervals_b_lt_a_of_two_le_dist ℐ
            (by omega : r' < (keyIntervals ℐ).length) hr (by omega)
          have hsp' := hspec.step_prop r' (by omega)
          by_cases hc' :
              ∃ J ∈ ℐ, (keyIntervals ℐ)[r'].b < J.b ∧ J.a ≤ (keyIntervals ℐ)[r'].b
          · simp only [hc', ↓reduceIte] at hsp'
            linarith [hsp'.1]
          · simp only [hc', ↓reduceIte] at hsp'
            have hmem := hspec.mem_rem _ (List.getElem_mem hr)
            have hgt : (keyIntervals ℐ)[r'].b < (keyIntervals ℐ)[r' + 2].b :=
              hspec.strictMono_b r' (r' + 2) (by omega) hr (by omega)
            exact hcmp (hsp'.2.1 (keyIntervals ℐ)[r' + 2] hmem hgt)
    have hI_eq : I = (keyIntervals ℐ)[r + 1] :=
      ClosedInterval.ext (le_antisymm hIa_le_Lr1a hLr1a_le_Ia) hIb_eq
    exact hnot (hI_eq ▸ List.getElem_mem hr)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux r s hr hs hne_r hne_s hsub_r hsub_s hlt
  · exact haux s r hs hr hne_s hne_r hsub_s hsub_r hgt

/-- **Lemma 1 (`\label{lem:intervals}`, `main.tex:213-215`)**: every finite set `ℐ` of intervals
admits a proper 2-coloring of its induced geometric hypergraph $H(\mathcal{I})$. -/
theorem intervals_proper_two_coloring (ℐ : Finset ClosedInterval) :
    ∃ φ : ClosedInterval → Fin 2,
      (inducedHypergraph ℐ ClosedInterval.toSet).IsProperColoring φ := by
  classical
  let coversOverlap : ℕ → Prop := fun j ↦
    ∃ hj : j + 1 < (keyIntervals ℐ).length,
      ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet).Nonempty ∧
      ∃ I ∈ ℐ, I ∉ keyIntervals ℐ ∧
        (keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet ⊆ I.toSet
  let keyColor : ℕ → Fin 2 := Nat.rec 0 fun j prev ↦
    if coversOverlap j then prev else 1 - prev
  have hkeyColor_succ : ∀ j, keyColor (j + 1) =
      if coversOverlap j then keyColor j else 1 - keyColor j := fun _ ↦ rfl
  let φ : ClosedInterval → Fin 2 := fun I ↦
    if h1 : ∃ j : Fin (keyIntervals ℐ).length, (keyIntervals ℐ)[j] = I then
      keyColor h1.choose.val
    else if h2 : ∃ j : ℕ, ∃ hj : j + 1 < (keyIntervals ℐ).length,
        ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet).Nonempty ∧
        (keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet ⊆ I.toSet then
      1 - keyColor h2.choose
    else if h3 : ∃ j : Fin (keyIntervals ℐ).length, I.toSet ⊆ (keyIntervals ℐ)[j].toSet then
      1 - keyColor h3.choose.val
    else
      0
  have hφ_key : ∀ (j : ℕ) (hj : j < (keyIntervals ℐ).length),
      φ (keyIntervals ℐ)[j] = keyColor j := by
    intro j hj
    have h1 : ∃ k : Fin (keyIntervals ℐ).length, (keyIntervals ℐ)[k] = (keyIntervals ℐ)[j] :=
      ⟨⟨j, hj⟩, rfl⟩
    dsimp only [φ]
    simp only [h1, ↓reduceDIte]
    have hnd := List.nodup_iff_injective_getElem.mp (keyIntervals_nodup ℐ)
    have heq : h1.choose = ⟨j, hj⟩ := hnd h1.choose_spec
    rw [heq]
  have hne_flip : ∀ c : Fin 2, 1 - c ≠ c := by
    intro c; fin_cases c <;> decide
  refine ⟨φ, (isProperColoring_inducedHypergraph_iff ℐ ClosedInterval.toSet φ).mpr ?_⟩
  intro p I₁ hI₁ I₂ hI₂ hne hp₁ hp₂
  have hp_in_key : ∃ k : ℕ, ∃ _ : k < (keyIntervals ℐ).length, p ∈ (keyIntervals ℐ)[k].toSet := by
    rcases interval_mem_classification ℐ hI₁ with ⟨k, hk, hsub⟩ | ⟨k, hk, _, _, hsub⟩
    · exact ⟨k, hk, hsub hp₁⟩
    · rcases hsub hp₁ with hp | hp
      · exact ⟨k, by omega, hp⟩
      · exact ⟨k + 1, hk, hp⟩
  rcases hp_in_key with ⟨k, hk, hpk⟩
  by_cases htwo : ∃ r : ℕ, ∃ hr : r + 1 < (keyIntervals ℐ).length,
      p ∈ (keyIntervals ℐ)[r].toSet ∧ p ∈ (keyIntervals ℐ)[r + 1].toSet
  · rcases htwo with ⟨r, hr, hpr, hpr1⟩
    by_cases hcov : coversOverlap r
    · rcases hcov with ⟨_, hne_ov, I, hI, hInot, hsub_ov⟩
      have h1_neg : ¬ ∃ j : Fin (keyIntervals ℐ).length, (keyIntervals ℐ)[j] = I := by
        rintro ⟨j, rfl⟩
        exact hInot (List.getElem_mem j.isLt)
      have h2_pos : ∃ j : ℕ, ∃ hj : j + 1 < (keyIntervals ℐ).length,
          ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet).Nonempty ∧
          (keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet ⊆ I.toSet :=
        ⟨r, hr, hne_ov, hsub_ov⟩
      have hchoose_eq : h2_pos.choose = r := by
        rcases h2_pos.choose_spec with ⟨hj, hne_j, hsub_j⟩
        exact keyIntervals_overlap_unique ℐ hI hInot hj hr hne_j hne_ov hsub_j hsub_ov
      have hφI : φ I = 1 - keyColor r := by
        dsimp only [φ]
        simp only [h1_neg, h2_pos, ↓reduceDIte, hchoose_eq]
      refine ⟨I, hI, (keyIntervals ℐ)[r], keyIntervals_mem (List.getElem_mem (by omega)),
        hsub_ov ⟨hpr, hpr1⟩, hpr, ?_⟩
      rw [hφI, hφ_key r (by omega)]
      exact hne_flip (keyColor r)
    · refine ⟨(keyIntervals ℐ)[r + 1], keyIntervals_mem (List.getElem_mem hr),
        (keyIntervals ℐ)[r], keyIntervals_mem (List.getElem_mem (by omega)), hpr1, hpr, ?_⟩
      rw [hφ_key (r + 1) hr, hφ_key r (by omega), hkeyColor_succ]
      simp only [hcov, ↓reduceIte]
      exact hne_flip (keyColor r)
  · have hk_uniq : ∀ (m : ℕ) (hm : m < (keyIntervals ℐ).length),
        p ∈ (keyIntervals ℐ)[m].toSet → m = k := by
      intro m hm hpm
      by_contra hmk
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · by_cases hdist : m + 2 ≤ k
        · exact Set.disjoint_left.mp
            (keyIntervals_disjoint_of_two_le_dist ℐ hm hk (Or.inl hdist)) hpm hpk
        · have heq : m + 1 = k := by omega
          exact htwo ⟨m, heq ▸ hk, hpm, heq ▸ hpk⟩
      · by_cases hdist : k + 2 ≤ m
        · exact Set.disjoint_left.mp
            (keyIntervals_disjoint_of_two_le_dist ℐ hk hm (Or.inl hdist)) hpk hpm
        · have heq : k + 1 = m := by omega
          exact htwo ⟨k, heq ▸ hm, hpk, heq ▸ hpm⟩
    obtain ⟨I, hI, hpI, hIne⟩ : ∃ I ∈ ℐ, p ∈ I.toSet ∧ I ≠ (keyIntervals ℐ)[k] := by
      by_cases h : I₁ = (keyIntervals ℐ)[k]
      · exact ⟨I₂, hI₂, hp₂, fun h2 ↦ hne (h.trans h2.symm)⟩
      · exact ⟨I₁, hI₁, hp₁, h⟩
    have hInot : I ∉ keyIntervals ℐ := by
      intro hmem
      rcases List.getElem_of_mem hmem with ⟨m, hm, rfl⟩
      have hmk := hk_uniq m hm hpI
      exact hIne (by subst hmk; rfl)
    have h1_neg : ¬ ∃ j : Fin (keyIntervals ℐ).length, (keyIntervals ℐ)[j] = I := by
      rintro ⟨j, rfl⟩
      exact hInot (List.getElem_mem j.isLt)
    by_cases h2 : ∃ j : ℕ, ∃ hj : j + 1 < (keyIntervals ℐ).length,
        ((keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet).Nonempty ∧
        (keyIntervals ℐ)[j].toSet ∩ (keyIntervals ℐ)[j + 1].toSet ⊆ I.toSet
    · have hspec2 := h2.choose_spec
      rcases hspec2 with ⟨hr, hne_ov, hsub_ov⟩
      have hcov_r : coversOverlap h2.choose := ⟨hr, hne_ov, I, hI, hInot, hsub_ov⟩
      have hI_sub_union :
          I.toSet ⊆ (keyIntervals ℐ)[h2.choose].toSet ∪ (keyIntervals ℐ)[h2.choose + 1].toSet := by
        rcases interval_mem_classification ℐ hI with
          ⟨m, hm, hsub_m⟩ | ⟨s, hs, hne_s, hsub_s, hsub_u⟩
        · rcases hne_ov with ⟨x, hxr, hxr1⟩
          have hxm : x ∈ (keyIntervals ℐ)[m].toSet := hsub_m (hsub_ov ⟨hxr, hxr1⟩)
          have hmr : m = h2.choose ∨ m = h2.choose + 1 := by
            by_contra hnot
            push Not at hnot
            by_cases hlt : m < h2.choose
            · have hdist : m + 2 ≤ h2.choose + 1 := by omega
              exact Set.disjoint_left.mp
                (keyIntervals_disjoint_of_two_le_dist ℐ hm hr (Or.inl hdist)) hxm hxr1
            · have hdist : h2.choose + 2 ≤ m := by omega
              have hlt_len : h2.choose < (keyIntervals ℐ).length := by omega
              exact Set.disjoint_left.mp
                (keyIntervals_disjoint_of_two_le_dist ℐ hlt_len hm (Or.inl hdist)) hxr hxm
          rcases hmr with rfl | rfl
          · exact hsub_m.trans Set.subset_union_left
          · exact hsub_m.trans Set.subset_union_right
        · have hsr : s = h2.choose :=
            keyIntervals_overlap_unique ℐ hI hInot hs hr hne_s hne_ov hsub_s hsub_ov
          subst hsr
          exact hsub_u
      have hk_eq : k = h2.choose ∨ k = h2.choose + 1 := by
        rcases hI_sub_union hpI with hpr | hpr1
        · exact Or.inl (hk_uniq h2.choose (by omega) hpr).symm
        · exact Or.inr (hk_uniq (h2.choose + 1) hr hpr1).symm
      have hkc_eq : keyColor k = keyColor h2.choose := by
        rcases hk_eq with hk_eq | hk_eq
        · rw [hk_eq]
        · rw [hk_eq, hkeyColor_succ]
          simp only [hcov_r, ↓reduceIte]
      have hφI : φ I = 1 - keyColor h2.choose := by
        dsimp only [φ]
        simp only [h1_neg, h2, ↓reduceDIte]
      refine ⟨I, hI, (keyIntervals ℐ)[k], keyIntervals_mem (List.getElem_mem hk), hpI, hpk, ?_⟩
      rw [hφI, hφ_key k hk, hkc_eq]
      exact hne_flip (keyColor h2.choose)
    · have h3 : ∃ j : Fin (keyIntervals ℐ).length, I.toSet ⊆ (keyIntervals ℐ)[j].toSet := by
        rcases interval_mem_classification ℐ hI with
          ⟨m, hm, hsub_m⟩ | ⟨s, hs, hne_s, hsub_s, _⟩
        · exact ⟨⟨m, hm⟩, hsub_m⟩
        · exact (h2 ⟨s, hs, hne_s, hsub_s⟩).elim
      have hchoose_eq : h3.choose.val = k :=
        hk_uniq h3.choose.val h3.choose.isLt (h3.choose_spec hpI)
      have hφI : φ I = 1 - keyColor k := by
        dsimp only [φ]
        simp only [h1_neg, h2, h3, ↓reduceDIte, hchoose_eq]
      refine ⟨I, hI, (keyIntervals ℐ)[k], keyIntervals_mem (List.getElem_mem hk), hpI, hpk, ?_⟩
      rw [hφI, hφ_key k hk]
      exact hne_flip (keyColor k)

/-- Upper bound for intervals (`main.tex:236-240`): intervals admit an extraction number of `2`. -/
theorem hasExtractionNumber_intervals : HasExtractionNumber ClosedInterval.toSet 2 := by
  simpa using hasExtractionNumber_of_proper_coloring (κ := 2) (by decide)
    intervals_proper_two_coloring

/-- Concrete two-interval instance (`main.tex:240`): two unit-weight overlapping intervals sharing a
point force any cover to keep at least `1` interval, so at most half the total weight can be
extracted. -/
theorem exists_intervals_tight_instance :
    ∃ (ℐ : Finset ClosedInterval) (T : Finset ℝ),
      ℐ.Nonempty ∧ CoveredAtLeastTwice ℐ ClosedInterval.toSet (T : Set ℝ) ∧
        ∀ sol ⊆ ℐ, Covers sol ClosedInterval.toSet (T : Set ℝ) →
          weightSum (fun _ ↦ (1 : ℝ)) ℐ - weightSum (fun _ ↦ (1 : ℝ)) sol ≤
            weightSum (fun _ ↦ (1 : ℝ)) ℐ / 2 := by
  classical
  let I₁ : ClosedInterval := ⟨0, 2, by norm_num⟩
  let I₂ : ClosedInterval := ⟨1, 3, by norm_num⟩
  have hne : I₁ ≠ I₂ := by
    intro h
    have : I₁.a = I₂.a := congrArg ClosedInterval.a h
    norm_num [I₁, I₂] at this
  refine ⟨{I₁, I₂}, {1}, ⟨I₁, by simp⟩, ?_, ?_⟩
  · rw [coveredAtLeastTwice_iff]
    intro p hp
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨I₁, by simp, I₂, by simp, hne, ?_, ?_⟩
    · exact ⟨by norm_num [I₁], by norm_num [I₁]⟩
    · exact ⟨by norm_num [I₂], by norm_num [I₂]⟩
  · intro sol _ hcov
    rcases (covers_iff.mp hcov) 1 (by simp) with ⟨I, hI_sol, -⟩
    have hsol_pos : 1 ≤ sol.card := Finset.card_pos.mpr ⟨I, hI_sol⟩
    have hcard : ({I₁, I₂} : Finset ClosedInterval).card = 2 := Finset.card_pair hne
    rw [weightSum_ones, weightSum_ones, hcard]
    have h1 : (1 : ℝ) ≤ (sol.card : ℝ) := by exact_mod_cast hsol_pos
    linarith

/-- No `α < 2` is an extraction number for intervals (`main.tex:236-241`). -/
theorem not_hasExtractionNumber_intervals_of_lt_two {α : ℝ} (hα : α < 2) :
    ¬ HasExtractionNumber ClosedInterval.toSet α := by
  intro h
  rcases exists_intervals_tight_instance with ⟨ℐ, T, hne, htwice, hbound⟩
  rcases h.extract (fun _ _ ↦ zero_lt_one) htwice with ⟨sol, hsub, hcov, hextr⟩
  have hle := hbound sol hsub hcov
  have hW_pos : 0 < weightSum (fun _ ↦ (1 : ℝ)) ℐ := by
    rw [weightSum_ones]
    exact_mod_cast Finset.card_pos.mpr hne
  have hdiv_lt : weightSum (fun _ ↦ (1 : ℝ)) ℐ / 2 < weightSum (fun _ ↦ (1 : ℝ)) ℐ / α :=
    div_lt_div_of_pos_left hW_pos h.pos hα
  linarith

/-- **Theorem (Section 3.1, `main.tex:236-238`)**: intervals admit an extraction number of `2`,
no `α < 2` is an extraction number, and the minimum extraction number of intervals is `2`. -/
theorem extraction_theorem_intervals :
    HasExtractionNumber ClosedInterval.toSet 2 ∧
      (∀ α < 2, ¬ HasExtractionNumber ClosedInterval.toSet α) ∧
      sInf { α : ℝ | HasExtractionNumber ClosedInterval.toSet α } = 2 :=
  ⟨hasExtractionNumber_intervals,
    fun _ hα ↦ not_hasExtractionNumber_intervals_of_lt_two hα,
    sInf_hasExtractionNumber_eq hasExtractionNumber_intervals
      (fun _ hα ↦ not_hasExtractionNumber_intervals_of_lt_two hα)⟩

end Papers.arxiv_2411_18655
