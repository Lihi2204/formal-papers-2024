module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.Defs
import Papers.arxiv_2409_01963.ApproxMMS
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Simultaneous `2/3`-MMS and EFX Partial Allocations

This module formalizes Section 5 (`sec:main-1`, `main.tex:581-667`) of Hannaneh Akrami and
Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

## Main definitions

* `Papers.arxiv_2409_01963.approxMMSandEFX`: Algorithm 2 (`alg:approx-mms+efx`,
  `main.tex:596-625`), maintaining a partial `2/3`-`MMS` and `EFX` allocation over the allocated
  agents while iteratively shrinking bundles, updating via a most envious agent when strong envy
  occurs, and otherwise matching a closed nonempty subset of remaining agents in the threshold
  graph.

## Main results

* `Papers.arxiv_2409_01963.approxMMSandEFX_spec`: Theorem `thm:efx+MMS-1` (`main.tex:644-667`)
  — for any fair division instance with additive valuations, Algorithm 2 returns a (partial)
  allocation that is both `EFX` and `2/3`-`MMS`.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section AlgorithmTwo

/-- Finite set of all achievable social-welfare sums `∑ a, v_a(B_a)` over arbitrary bundle tuples
`B : Fin n → Finset (Fin m)`. Used to form a natural-number termination rank over `ℝ`. -/
private noncomputable def allWelfareSums {n m : ℕ} (W : AdditiveValuation n m ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin n → Finset (Fin m))).image fun B =>
    ∑ a : Fin n, W.bundleVal a (B a)

private theorem welfareSum_mem_allWelfareSums {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (X : BundleAllocation n m) :
    (∑ a : Fin n, W.bundleVal a (X.bundle a)) ∈ allWelfareSums W := by
  classical
  exact Finset.mem_image.2 ⟨X.bundle, Finset.mem_univ _, rfl⟩

/-- Count of achievable social-welfare sums strictly above `X`'s current social welfare. -/
private noncomputable def welfareDeficit {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (X : BundleAllocation n m) : ℕ := by
  classical
  exact ((allWelfareSums W).filter fun s => (∑ a : Fin n, W.bundleVal a (X.bundle a)) < s).card

private theorem welfareDeficit_le_of_le {n m : ℕ} (W : AdditiveValuation n m ℝ)
    {X Y : BundleAllocation n m}
    (hle : ∑ a : Fin n, W.bundleVal a (X.bundle a) ≤ ∑ a : Fin n, W.bundleVal a (Y.bundle a)) :
    welfareDeficit W Y ≤ welfareDeficit W X := by
  classical
  refine Finset.card_le_card fun s hs => ?_
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hmem, lt_of_le_of_lt hle hlt⟩

private theorem welfareDeficit_lt_of_lt {n m : ℕ} (W : AdditiveValuation n m ℝ)
    {X Y : BundleAllocation n m}
    (hlt : ∑ a : Fin n, W.bundleVal a (X.bundle a) < ∑ a : Fin n, W.bundleVal a (Y.bundle a)) :
    welfareDeficit W Y < welfareDeficit W X := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun s hs => ?_, fun hEq => ?_⟩)
  · obtain ⟨hmem, hs⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hmem, lt_trans hlt hs⟩
  · have hmemX : (∑ a : Fin n, W.bundleVal a (Y.bundle a)) ∈
        (allWelfareSums W).filter fun s => (∑ a : Fin n, W.bundleVal a (X.bundle a)) < s :=
      Finset.mem_filter.2 ⟨welfareSum_mem_allWelfareSums W Y, hlt⟩
    rw [← hEq] at hmemX
    exact lt_irrefl _ (Finset.mem_filter.1 hmemX).2

/-- Loop invariant for Algorithm 2 (`alg:approx-mms+efx`, `main.tex:596-625`). -/
private structure EFXState {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) where
  remAgents : Finset (Fin n)
  alloc : BundleAllocation n m
  rem_empty : ∀ i ∈ remAgents, alloc.bundle i = ∅
  alloc_mms : ∀ a : Fin n, a ∉ remAgents →
    (2 / 3 : ℝ) * mmsValue W hn a ≤ W.bundleVal a (alloc.bundle a)
  alloc_efx : ∀ a b : Fin n, a ∉ remAgents → b ∉ remAgents →
    ∀ g ∈ alloc.bundle b, W.bundleVal a (alloc.bundle b \ {g}) ≤ W.bundleVal a (alloc.bundle a)
  rem_lt : ∀ i ∈ remAgents, ∀ a : Fin n, a ∉ remAgents →
    W.bundleVal i (alloc.bundle a) < (2 / 3 : ℝ) * mmsValue W hn i

/-- Decreasing natural-number termination rank for Algorithm 2 (`main.tex:666`). -/
private noncomputable def EFXState.rank {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : EFXState W hn) : ℕ :=
  welfareDeficit W st.alloc + st.remAgents.card

/-- Minimal subset shrink step (Line 8 of Algorithm 2, `main.tex:608`): given `B` valued at least
`(2/3) * MMS_{i'}` by some remaining agent `i' ∈ remAgents`, returns an inclusion-minimal
(in fact minimum-cardinality) subset `B' ⊆ B` retaining this property. -/
private theorem exists_minimal_threshold_subset {n m : ℕ} (W : AdditiveValuation n m ℝ)
    (hn : 0 < n) (remAgents : Finset (Fin n)) (B : Finset (Fin m))
    (hex : ∃ i ∈ remAgents, (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i B) :
    ∃ B' ⊆ B,
      (∃ i ∈ remAgents, (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i B') ∧
      ∀ Y ⊂ B', ∀ i ∈ remAgents, W.bundleVal i Y < (2 / 3 : ℝ) * mmsValue W hn i := by
  classical
  let cand : Finset (Finset (Fin m)) :=
    B.powerset.filter fun S => ∃ i ∈ remAgents, (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i S
  have hne : cand.Nonempty :=
    ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hex⟩⟩
  obtain ⟨B', hB'mem, hB'min⟩ := Finset.exists_min_image cand Finset.card hne
  obtain ⟨hB'pow, hB'ex⟩ := Finset.mem_filter.1 hB'mem
  have hB'sub : B' ⊆ B := Finset.mem_powerset.1 hB'pow
  refine ⟨B', hB'sub, hB'ex, fun Y hY i hi => ?_⟩
  by_contra hge
  push Not at hge
  have hYmem : Y ∈ cand := Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (hY.subset.trans hB'sub), ⟨i, hi, hge⟩⟩
  have hcard_le : B'.card ≤ Y.card := hB'min Y hYmem
  have hcard_lt : Y.card < B'.card := Finset.card_lt_card hY
  omega

/-- One iteration of the while-loop of Algorithm 2 (`alg:approx-mms+efx`, `main.tex:603-622`),
strictly decreasing `EFXState.rank`. -/
private noncomputable def approxMMSandEFXStep {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : EFXState W hn) (hne : st.remAgents.Nonempty) :
    { st' : EFXState W hn // st'.rank < st.rank } := by
  classical
  let allocAgents : Finset (Fin n) := Finset.univ \ st.remAgents
  let k := allocAgents.card
  let n' := st.remAgents.card
  have hn'_pos : 0 < n' := Finset.card_pos.2 hne
  have hsum_kn : k + n' = n := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ st.remAgents)
    simpa [allocAgents, k, n', Finset.card_univ, Fintype.card_fin] using hcard
  have hk_lt : k < n := by omega
  have hnk_eq : n - k = n' := by omega
  -- Line 5-6: Pick `i₀ ∈ remAgents` and partition `pool st.alloc` into `n'` bundles via Lemma 4.2.
  let i₀ : Fin n := hne.choose
  have hi₀ : i₀ ∈ st.remAgents := hne.choose_spec
  let eAlloc : Fin k ≃ {a : Fin n // a ∈ allocAgents} := allocAgents.equivFin.symm
  let A : Fin k → Finset (Fin m) := fun j => st.alloc.bundle (eAlloc j).1
  have hA_lt : ∀ j : Fin k, W.bundleVal i₀ (A j) < (2 / 3 : ℝ) * mmsValue W hn i₀ := fun j =>
    st.rem_lt i₀ hi₀ (eAlloc j).1 (Finset.mem_sdiff.1 (eAlloc j).2).2
  have hpart := lemma_reduction hn i₀ hk_lt A hA_lt
  let B₀ : Fin (n - k) → Finset (Fin m) := hpart.choose
  have hB₀_spec := hpart.choose_spec
  let B : Fin n' → Finset (Fin m) := fun j => B₀ ⟨j.val, by omega⟩
  have hU_eq : Finset.univ.biUnion A = st.alloc.allocatedGoods := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      BundleAllocation.mem_allocatedGoods, A]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨(eAlloc j).1, hj⟩
    · rintro ⟨a, ha⟩
      have hanot : a ∉ st.remAgents := fun hmem => by
        rw [st.rem_empty a hmem] at ha
        exact Finset.notMem_empty g ha
      let haS : a ∈ allocAgents := Finset.mem_sdiff.2 ⟨Finset.mem_univ a, hanot⟩
      refine ⟨eAlloc.symm ⟨a, haS⟩, ?_⟩
      simpa using ha
  have hB_disj : Pairwise fun a b : Fin n' => Disjoint (B a) (B b) := fun a b hab =>
    hB₀_spec.1 fun hEq => hab (Fin.ext (by have := congrArg Fin.val hEq; simpa using this))
  have hB_union : Finset.univ.biUnion B = pool st.alloc := by
    rw [pool_eq_sdiff_allocatedGoods, ← hU_eq, ← hB₀_spec.2.1]
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B]
    exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩⟩
  -- Line 8: Shrink each `B j` to a minimal subset `B' j ⊆ B j`.
  have hshrink : ∀ j : Fin n', ∃ S ⊆ B j,
      (∃ i ∈ st.remAgents, (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i S) ∧
      ∀ Y ⊂ S, ∀ i ∈ st.remAgents, W.bundleVal i Y < (2 / 3 : ℝ) * mmsValue W hn i :=
    fun j => exists_minimal_threshold_subset W hn st.remAgents (B j)
      ⟨i₀, hi₀, hB₀_spec.2.2 ⟨j.val, by omega⟩⟩
  let B' : Fin n' → Finset (Fin m) := fun j => (hshrink j).choose
  have hB'_sub : ∀ j : Fin n', B' j ⊆ B j := fun j => (hshrink j).choose_spec.1
  have hB'_cover : ∀ j : Fin n', ∃ i ∈ st.remAgents,
      (2 / 3 : ℝ) * mmsValue W hn i ≤ W.bundleVal i (B' j) :=
    fun j => (hshrink j).choose_spec.2.1
  have hB'_min : ∀ j : Fin n', ∀ Y ⊂ B' j, ∀ i ∈ st.remAgents,
      W.bundleVal i Y < (2 / 3 : ℝ) * mmsValue W hn i :=
    fun j => (hshrink j).choose_spec.2.2
  have hB'_disj : Pairwise fun a b : Fin n' => Disjoint (B' a) (B' b) := fun a b hab =>
    (hB_disj hab).mono (hB'_sub a) (hB'_sub b)
  have hB'_sub_pool : ∀ j : Fin n', B' j ⊆ pool st.alloc := fun j =>
    (hB'_sub j).trans (hB_union ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ j))
  -- Line 9: Case split on whether any already-allocated agent strongly envies some `B' j`.
  by_cases hEnvy : ∃ j : Fin n', ∃ a ∈ allocAgents,
      StronglyEnviesBundle W a (st.alloc.bundle a) (B' j)
  · -- Case 1: Update the most envious agent `a* ∈ allocAgents` with a proper subset `Z ⊂ B' j`.
    let j₀ : Fin n' := hEnvy.choose
    have hj₀_strong : ∃ a ∈ allocAgents,
        ApproxStronglyEnviesBundle W 1 a (st.alloc.bundle a) (B' j₀) := by
      obtain ⟨a, ha, hstr⟩ := hEnvy.choose_spec
      exact ⟨a, ha, (approxStronglyEnviesBundle_one_iff W a _ _).2 hstr⟩
    have hmost :=
      exists_minCard_approxMostEnviousAgent W st.alloc allocAgents 1 (B' j₀) hj₀_strong
    let aStar : Fin n := hmost.choose
    have haStar_alloc : aStar ∈ allocAgents := hmost.choose_spec.1
    have haStar_notRem : aStar ∉ st.remAgents := (Finset.mem_sdiff.1 haStar_alloc).2
    let Z : Finset (Fin m) := hmost.choose_spec.2.choose
    have hZ_spec := hmost.choose_spec.2.choose_spec
    have hZ_ssub : Z ⊂ B' j₀ := hZ_spec.1
    have hZ_gt : W.bundleVal aStar (st.alloc.bundle aStar) < W.bundleVal aStar Z := by
      simpa [aStar, Z] using hZ_spec.2.1
    have hZ_noEnvy : ∀ b ∈ allocAgents, ¬ StronglyEnviesBundle W b (st.alloc.bundle b) Z :=
      fun b hb hstr =>
        hZ_spec.2.2 b hb ((approxStronglyEnviesBundle_one_iff W b _ Z).2 hstr)
    let newBundle : Fin n → Finset (Fin m) := fun b =>
      if b = aStar then Z else st.alloc.bundle b
    have hZ_disj_old : ∀ b : Fin n, Disjoint Z (st.alloc.bundle b) := fun b =>
      (disjoint_pool_bundle st.alloc b).mono_left (hZ_ssub.subset.trans (hB'_sub_pool j₀))
    let newAlloc : BundleAllocation n m :=
      { bundle := newBundle
        pairwiseDisjoint := fun a b hab => by
          dsimp only [newBundle]
          by_cases ha : a = aStar <;> by_cases hb : b = aStar
          · exact absurd (ha.trans hb.symm) hab
          · rw [ite_eq_left ha, ite_eq_right hb]; exact hZ_disj_old b
          · rw [ite_eq_right ha, ite_eq_left hb]; exact (hZ_disj_old a).symm
          · rw [ite_eq_right ha, ite_eq_right hb]; exact st.alloc.pairwiseDisjoint hab }
    have hval_ge : ∀ b : Fin n,
        W.bundleVal b (st.alloc.bundle b) ≤ W.bundleVal b (newAlloc.bundle b) := by
      intro b
      change W.bundleVal b (st.alloc.bundle b) ≤ W.bundleVal b (newBundle b)
      dsimp only [newBundle]
      by_cases hb : b = aStar
      · subst hb; rw [ite_eq_left rfl]; exact le_of_lt hZ_gt
      · rw [ite_eq_right hb]
    have hsum_lt : ∑ b : Fin n, W.bundleVal b (st.alloc.bundle b) <
        ∑ b : Fin n, W.bundleVal b (newAlloc.bundle b) := by
      refine Finset.sum_lt_sum (fun b _ => hval_ge b) ⟨aStar, Finset.mem_univ aStar, ?_⟩
      change W.bundleVal aStar (st.alloc.bundle aStar) < W.bundleVal aStar (newBundle aStar)
      dsimp only [newBundle]
      rw [ite_eq_left rfl]
      exact hZ_gt
    have hrank_lt : welfareDeficit W newAlloc + st.remAgents.card <
        welfareDeficit W st.alloc + st.remAgents.card := by
      have := welfareDeficit_lt_of_lt W hsum_lt
      omega
    refine ⟨⟨st.remAgents, newAlloc, ?_, ?_, ?_, ?_⟩, hrank_lt⟩
    · intro i hi
      have hne_a : i ≠ aStar := fun h => haStar_notRem (h ▸ hi)
      change newBundle i = ∅
      dsimp only [newBundle]
      rw [ite_eq_right hne_a]
      exact st.rem_empty i hi
    · intro a ha
      exact (st.alloc_mms a ha).trans (hval_ge a)
    · intro a b ha hb g hg
      change g ∈ newBundle b at hg
      change W.bundleVal a (newBundle b \ {g}) ≤ W.bundleVal a (newAlloc.bundle a)
      dsimp only [newBundle] at hg ⊢
      by_cases hba : b = aStar
      · rw [ite_eq_left hba] at hg ⊢
        have hnot : ¬ StronglyEnviesBundle W a (st.alloc.bundle a) Z :=
          hZ_noEnvy a (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, ha⟩)
        rw [stronglyEnviesBundle_iff] at hnot
        push Not at hnot
        exact (hnot g hg).trans (hval_ge a)
      · rw [ite_eq_right hba] at hg ⊢
        exact (st.alloc_efx a b ha hb g hg).trans (hval_ge a)
    · intro i hi a ha
      change W.bundleVal i (newBundle a) < (2 / 3 : ℝ) * mmsValue W hn i
      dsimp only [newBundle]
      by_cases haa : a = aStar
      · rw [ite_eq_left haa]
        exact hB'_min j₀ Z hZ_ssub i hi
      · rw [ite_eq_right haa]
        exact st.rem_lt i hi a ha
  · -- Case 2: No allocated agent strongly envies any `B' j`; match via Lemma `lem:matching_efx`.
    push Not at hEnvy
    let eRem : Fin n' ≃ {a : Fin n // a ∈ st.remAgents} := st.remAgents.equivFin.symm
    let adj : Fin n' → Fin n' → Prop := fun a j =>
      (2 / 3 : ℝ) * mmsValue W hn (eRem a).1 ≤ W.bundleVal (eRem a).1 (B' j)
    have hcover : ∀ j : Fin n', ∃ a : Fin n', adj a j := fun j => by
      obtain ⟨i, hi, hge⟩ := hB'_cover j
      exact ⟨eRem.symm ⟨i, hi⟩, by simpa [adj] using hge⟩
    have hmatch := exists_nonempty_closed_matching hn'_pos adj hcover
    let S : Finset (Fin n') := hmatch.choose
    let matchIdx : Fin n' → Fin n' := hmatch.choose_spec.choose
    have hS_spec := hmatch.choose_spec.choose_spec
    have hSne : S.Nonempty := hS_spec.1
    have hinj : Set.InjOn matchIdx S := hS_spec.2.1
    have hadj : ∀ j ∈ S, adj (matchIdx j) j := hS_spec.2.2.1
    have hclosed : ∀ a : Fin n', (∃ j ∈ S, adj a j) → ∃ j ∈ S, matchIdx j = a := hS_spec.2.2.2
    let matchedAgents : Finset (Fin n) := S.image fun j => (eRem (matchIdx j)).1
    have hmatched_sub : matchedAgents ⊆ st.remAgents := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
      exact (eRem (matchIdx j)).2
    let newBundle : Fin n → Finset (Fin m) := fun a =>
      if h : ∃ j ∈ S, (eRem (matchIdx j)).1 = a then B' h.choose else st.alloc.bundle a
    have hnew_matched : ∀ j ∈ S, newBundle (eRem (matchIdx j)).1 = B' j := by
      intro j hj
      have hex : ∃ j' ∈ S, (eRem (matchIdx j')).1 = (eRem (matchIdx j)).1 := ⟨j, hj, rfl⟩
      dsimp only [newBundle]
      rw [dite_eq_left hex]
      have hch := hex.choose_spec
      have hEq : hex.choose = j := hinj hch.1 hj (eRem.injective (Subtype.ext hch.2))
      rw [hEq]
    have hnew_unmatched : ∀ a : Fin n, a ∉ matchedAgents → newBundle a = st.alloc.bundle a := by
      intro a ha
      have hnot : ¬ ∃ j ∈ S, (eRem (matchIdx j)).1 = a := fun hex =>
        ha (Finset.mem_image.2 hex)
      dsimp only [newBundle]
      rw [dite_eq_right hnot]
    have hB'_disj_old : ∀ j : Fin n', ∀ a : Fin n, Disjoint (B' j) (st.alloc.bundle a) :=
      fun j a => (disjoint_pool_bundle st.alloc a).mono_left (hB'_sub_pool j)
    let newAlloc : BundleAllocation n m :=
      { bundle := newBundle
        pairwiseDisjoint := fun a b hab => by
          dsimp only
          by_cases ha : a ∈ matchedAgents <;> by_cases hb : b ∈ matchedAgents
          · obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hb
            rw [hnew_matched ja hja, hnew_matched jb hjb]
            exact hB'_disj fun hEq => hab (by rw [hEq])
          · obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ha
            rw [hnew_matched ja hja, hnew_unmatched b hb]
            exact hB'_disj_old ja b
          · obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hb
            rw [hnew_unmatched a ha, hnew_matched jb hjb]
            exact (hB'_disj_old jb a).symm
          · rw [hnew_unmatched a ha, hnew_unmatched b hb]
            exact st.alloc.pairwiseDisjoint hab }
    let newRem : Finset (Fin n) := st.remAgents \ matchedAgents
    have hval_ge : ∀ a : Fin n,
        W.bundleVal a (st.alloc.bundle a) ≤ W.bundleVal a (newAlloc.bundle a) := by
      intro a
      by_cases ham : a ∈ matchedAgents
      · have hrem : a ∈ st.remAgents := hmatched_sub ham
        rw [st.rem_empty a hrem, W.bundleVal_empty]
        exact W.bundleVal_nonneg a _
      · change W.bundleVal a (st.alloc.bundle a) ≤ W.bundleVal a (newBundle a)
        rw [hnew_unmatched a ham]
    have hsum_le : ∑ a : Fin n, W.bundleVal a (st.alloc.bundle a) ≤
        ∑ a : Fin n, W.bundleVal a (newAlloc.bundle a) :=
      Finset.sum_le_sum fun a _ => hval_ge a
    have hdef_le : welfareDeficit W newAlloc ≤ welfareDeficit W st.alloc :=
      welfareDeficit_le_of_le W hsum_le
    have hcard_lt : newRem.card < st.remAgents.card := by
      obtain ⟨j, hj⟩ := hSne
      have hmem : (eRem (matchIdx j)).1 ∈ matchedAgents := Finset.mem_image.2 ⟨j, hj, rfl⟩
      have hpos : 0 < matchedAgents.card := Finset.card_pos.2 ⟨_, hmem⟩
      have hle : matchedAgents.card ≤ st.remAgents.card := Finset.card_le_card hmatched_sub
      have hsd : newRem.card = st.remAgents.card - matchedAgents.card :=
        Finset.card_sdiff_of_subset hmatched_sub
      omega
    have hrank_lt : welfareDeficit W newAlloc + newRem.card <
        welfareDeficit W st.alloc + st.remAgents.card := by omega
    refine ⟨⟨newRem, newAlloc, ?_, ?_, ?_, ?_⟩, hrank_lt⟩
    · intro i hi
      obtain ⟨hiold, hinot⟩ := Finset.mem_sdiff.1 hi
      change newBundle i = ∅
      rw [hnew_unmatched i hinot, st.rem_empty i hiold]
    · intro a hanot
      by_cases ham : a ∈ matchedAgents
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ham
        change (2 / 3 : ℝ) * mmsValue W hn (eRem (matchIdx j)).1 ≤
          W.bundleVal (eRem (matchIdx j)).1 (newBundle (eRem (matchIdx j)).1)
        rw [hnew_matched j hj]
        exact hadj j hj
      · have haold : a ∉ st.remAgents := fun hmem => hanot (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
        change (2 / 3 : ℝ) * mmsValue W hn a ≤ W.bundleVal a (newBundle a)
        rw [hnew_unmatched a ham]
        exact st.alloc_mms a haold
    · intro a b ha hb g hg
      change g ∈ newBundle b at hg
      change W.bundleVal a (newBundle b \ {g}) ≤ W.bundleVal a (newBundle a)
      by_cases ham : a ∈ matchedAgents <;> by_cases hbm : b ∈ matchedAgents
      · -- Both `a, b ∈ matchedAgents`: minimality gives `v_a(B' jb \ {g}) < (2/3) MMS_a`.
        obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ham
        obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hbm
        rw [hnew_matched jb hjb] at hg ⊢
        rw [hnew_matched ja hja]
        have hssub : B' jb \ {g} ⊂ B' jb := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.sdiff_subset, fun hEq =>
            (Finset.mem_sdiff.1 (hEq ▸ hg)).2 (Finset.mem_singleton_self g)⟩
        have hlt := hB'_min jb (B' jb \ {g}) hssub (eRem (matchIdx ja)).1 (eRem (matchIdx ja)).2
        exact (le_of_lt hlt).trans (hadj ja hja)
      · -- `a ∈ matchedAgents`, `b ∈ allocAgents`: `v_a(X_b \ {g}) < (2/3) MMS_a ≤ v_a(X'_a)`.
        obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.1 ham
        have hbold : b ∉ st.remAgents := fun hmem => hb (Finset.mem_sdiff.2 ⟨hmem, hbm⟩)
        rw [hnew_matched ja hja, hnew_unmatched b hbm]
        have hmono : W.bundleVal (eRem (matchIdx ja)).1 (st.alloc.bundle b \ {g}) ≤
            W.bundleVal (eRem (matchIdx ja)).1 (st.alloc.bundle b) :=
          bundleVal_mono W _ Finset.sdiff_subset
        have hlt := st.rem_lt (eRem (matchIdx ja)).1 (eRem (matchIdx ja)).2 b hbold
        exact (hmono.trans (le_of_lt hlt)).trans (hadj ja hja)
      · -- `a ∈ allocAgents`, `b ∈ matchedAgents`: Case 2 forbids strong envy toward `B' jb`.
        obtain ⟨jb, hjb, rfl⟩ := Finset.mem_image.1 hbm
        have haold : a ∉ st.remAgents := fun hmem => ha (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
        rw [hnew_matched jb hjb] at hg ⊢
        rw [hnew_unmatched a ham]
        have hnot := hEnvy jb a (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, haold⟩)
        rw [stronglyEnviesBundle_iff] at hnot
        push Not at hnot
        exact hnot g hg
      · -- Both `a, b ∈ allocAgents`: preserved by IH.
        have haold : a ∉ st.remAgents := fun hmem => ha (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
        have hbold : b ∉ st.remAgents := fun hmem => hb (Finset.mem_sdiff.2 ⟨hmem, hbm⟩)
        rw [hnew_unmatched b hbm] at hg ⊢
        rw [hnew_unmatched a ham]
        exact st.alloc_efx a b haold hbold g hg
    · intro i hi a hanot
      obtain ⟨hiold, hinot⟩ := Finset.mem_sdiff.1 hi
      by_cases ham : a ∈ matchedAgents
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ham
        change W.bundleVal i (newBundle (eRem (matchIdx j)).1) < (2 / 3 : ℝ) * mmsValue W hn i
        rw [hnew_matched j hj]
        by_contra hge
        push Not at hge
        have hadj_i : adj (eRem.symm ⟨i, hiold⟩) j := by simpa [adj] using hge
        obtain ⟨j', hj', hEq⟩ := hclosed (eRem.symm ⟨i, hiold⟩) ⟨j, hj, hadj_i⟩
        have him : i ∈ matchedAgents := Finset.mem_image.2 ⟨j', hj', by simp [hEq]⟩
        exact hinot him
      · have haold : a ∉ st.remAgents := fun hmem => hanot (Finset.mem_sdiff.2 ⟨hmem, ham⟩)
        change W.bundleVal i (newBundle a) < (2 / 3 : ℝ) * mmsValue W hn i
        rw [hnew_unmatched a ham]
        exact st.rem_lt i hiold a haold

private noncomputable def approxMMSandEFXRun {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : EFXState W hn) : BundleAllocation n m :=
  if hne : st.remAgents.Nonempty then
    approxMMSandEFXRun (approxMMSandEFXStep st hne).1
  else
    st.alloc
termination_by st.rank
decreasing_by exact (approxMMSandEFXStep st hne).2

private theorem approxMMSandEFXRun_spec {n m : ℕ} {W : AdditiveValuation n m ℝ} {hn : 0 < n}
    (st : EFXState W hn) :
    IsEFX W (approxMMSandEFXRun st) ∧ IsApproxMMS W hn (2 / 3) (approxMMSandEFXRun st) := by
  unfold approxMMSandEFXRun
  split_ifs with hne
  · exact approxMMSandEFXRun_spec (approxMMSandEFXStep st hne).1
  · have hemp : st.remAgents = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    refine ⟨fun a b g hg => st.alloc_efx a b (hemp ▸ Finset.notMem_empty a)
      (hemp ▸ Finset.notMem_empty b) g hg, ?_⟩
    rw [isApproxMMS_iff]
    intro a
    exact st.alloc_mms a (hemp ▸ Finset.notMem_empty a)
termination_by st.rank
decreasing_by exact (approxMMSandEFXStep st hne).2

/-- **Algorithm 2 (`alg:approx-mms+efx`, `main.tex:596-625`)**: computes a partial allocation
that is simultaneously `EFX` and `2/3`-`MMS`. -/
noncomputable def approxMMSandEFX {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    BundleAllocation n m :=
  approxMMSandEFXRun (W := W) (hn := hn)
    { remAgents := Finset.univ
      alloc := BundleAllocation.empty
      rem_empty := fun _ _ => rfl
      alloc_mms := fun a h => absurd (Finset.mem_univ a) h
      alloc_efx := fun a _ h => absurd (Finset.mem_univ a) h
      rem_lt := fun _ _ a h => absurd (Finset.mem_univ a) h }

/-- **Theorem `thm:efx+MMS-1` (`main.tex:644-667`)**: For any fair division instance with
additive valuations, Algorithm 2 (`approxMMSandEFX`) returns a (partial) allocation that is both
`EFX` and `2/3`-`MMS`. -/
theorem approxMMSandEFX_spec {n m : ℕ} (W : AdditiveValuation n m ℝ) (hn : 0 < n) :
    IsEFX W (approxMMSandEFX W hn) ∧ IsApproxMMS W hn (2 / 3) (approxMMSandEFX W hn) :=
  approxMMSandEFXRun_spec (W := W) (hn := hn) _

end AlgorithmTwo

end Papers.arxiv_2409_01963
