module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
public import Papers.arxiv_2402_00921.SeriesParallelDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part 1): Good Allocations on `s,t`-Series-Parallel Graphs (Theorem 14)

Repaired recursive construction and complete proof of **Theorem `thm:series-parallel`**
(Theorem 14) from Section 5 of `arXiv:2402.00921` (*Allocation of Indivisible Items with a
Common Preference Graph: Minimizing Total Dissatisfaction*).

## Main definitions

* `Papers.arxiv_2402_00921.spLabelCore`, `Papers.arxiv_2402_00921.spLabel`,
  `Papers.arxiv_2402_00921.spAllocation`: computable recursive good allocation for any
  `s,t`-series-parallel decomposition tree `T` and any number `k` of agents.

## Main results

* `Papers.arxiv_2402_00921.spLabelCore_spec`: inductive goodness and source-labeling invariant
  (repaired Claims 1 and 2 of Theorem 14).
* `Papers.arxiv_2402_00921.spAllocation_isGood`, `spAllocation_isOptimal`,
  `isSTSeriesParallel_exists_good_allocation`: **Theorem `thm:series-parallel`** — every
  `s,t`-series-parallel preference graph admits a good (hence optimal) allocation for every `k`.
* `Papers.arxiv_2402_00921.threePathsSP_witness`: non-degenerate 5-vertex witness (`P₂ ∥ P₂ ∥ P₂`)
  with exact total dissatisfaction `13`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 5.
-/

namespace Papers.arxiv_2402_00921

open Relation

public section

/-! ### Repaired recursive construction for Theorem 14 (`thm:series-parallel`) -/

/-- Repaired recursive good labeling `spLabelCore T k hk1 hkle` for an `s,t`-series-parallel
digraph `T` and `1 ≤ k ≤ T.numVerts`. Always assigns `T.source ↦ some 0` and never assigns `0`
to any other vertex. -/
def spLabelCore : (T : SPTree) → (k : ℕ) → 1 ≤ k → k ≤ T.numVerts →
    Fin T.numVerts → Option (Fin k)
  | .edge, k, hk1, _ =>
    if hk : k = 1 then
      fun v => if v.val = 0 then some ⟨0, by omega⟩ else none
    else
      fun v => if v.val = 0 then some ⟨0, by omega⟩ else some ⟨1, by omega⟩
  | .series T₁ T₂, k, hk1, hkle =>
    if hk : k = 1 then
      fun v => if v.val = 0 then some ⟨0, by omega⟩ else none
    else
      let n₁ := T₁.numVerts
      let n₂ := T₂.numVerts
      have h1 : 2 ≤ n₁ := T₁.two_le_numVerts
      have h2 : 2 ≤ n₂ := T₂.two_le_numVerts
      if hle1 : k ≤ n₁ then
        fun v =>
          if hv : v.val < n₁ then
            spLabelCore T₁ k hk1 hle1 ⟨v.val, hv⟩
          else
            none
      else
        let k₂ := k - n₁ + 1
        have hk₂1 : 1 ≤ k₂ := by omega
        have hk₂le : k₂ ≤ n₂ := by simp only [SPTree.numVerts_series] at hkle; omega
        fun v =>
          if hv : v.val < n₁ then
            (spLabelCore T₁ n₁ (by omega) le_rfl ⟨v.val, hv⟩).map
              (Fin.castLE (by omega : n₁ ≤ k))
          else
            (spLabelCore T₂ k₂ hk₂1 hk₂le
              ⟨v.val - (n₁ - 1), by
                have hlt := v.isLt; simp only [SPTree.numVerts_series] at hlt; omega⟩).map
              fun a => ⟨if a.val = 0 then 0 else a.val + n₁ - 1, by
                have ha := a.isLt; split_ifs <;> omega⟩
  | .parallel T₁ T₂, k, hk1, hkle =>
    if hk : k = 1 then
      fun v => if v.val = 0 then some ⟨0, by omega⟩ else none
    else
      let n₁ := T₁.numVerts
      let n₂ := T₂.numVerts
      have h1 : 2 ≤ n₁ := T₁.two_le_numVerts
      have h2 : 2 ≤ n₂ := T₂.two_le_numVerts
      if hle1 : k ≤ n₁ then
        fun v =>
          if hv : v.val < n₁ - 1 then
            spLabelCore T₁ k hk1 hle1 ⟨v.val, by omega⟩
          else if v.val = n₁ + n₂ - 3 then
            spLabelCore T₁ k hk1 hle1 T₁.sink
          else
            (spLabelCore T₂ (min k n₂) (by omega) (Nat.min_le_right k n₂)
              ⟨v.val - (n₁ - 2), by
                have hlt := v.isLt; simp only [SPTree.numVerts_parallel] at hlt; omega⟩).map
              (Fin.castLE (Nat.min_le_left k n₂))
      else if hle2 : k ≤ n₂ then
        fun v =>
          if hv : v.val < n₁ - 1 then
            (spLabelCore T₁ n₁ (by omega) le_rfl ⟨v.val, by omega⟩).map
              (Fin.castLE (by omega : n₁ ≤ k))
          else if v.val = n₁ + n₂ - 3 then
            spLabelCore T₂ k hk1 hle2 T₂.sink
          else
            spLabelCore T₂ k hk1 hle2
              ⟨v.val - (n₁ - 2), by
                have hlt := v.isLt; simp only [SPTree.numVerts_parallel] at hlt; omega⟩
      else
        fun v =>
          if hv : v.val < n₁ - 1 then
            some ⟨v.val, by omega⟩
          else if v.val = n₁ + n₂ - 3 then
            some ⟨n₁ - 1, by omega⟩
          else
            let r := v.val - (n₁ - 1)
            some ⟨1 + (r + (n₁ - 1)) % (k - 1), by
              have : (r + (n₁ - 1)) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
              omega⟩

/-- Total computable good labeling for any `T : SPTree` and any number `k : ℕ` of agents. -/
def spLabel (T : SPTree) (k : ℕ) : Fin T.numVerts → Option (Fin k) :=
  if hk : 1 ≤ k then
    fun v =>
      (spLabelCore T (min k T.numVerts) (by have := T.two_le_numVerts; omega)
        (Nat.min_le_right _ _) v).map (Fin.castLE (Nat.min_le_left _ _))
  else
    fun _ => none

/-- Computable good allocation for any `T : SPTree` and any `k : ℕ`. -/
noncomputable def spAllocation (T : SPTree) (k : ℕ) : Allocation (Fin T.numVerts) (Fin k) :=
  Allocation.ofLabeling (spLabel T k)

/-! ### Auxiliary lemmas for `spLabelCore_spec` -/

private theorem spLabelOne_good (T : SPTree) :
    IsGood T.toDigraph
      (Allocation.ofLabeling fun v : Fin T.numVerts =>
        if v.val = 0 then some (0 : Fin 1) else none) := by
  rw [isGood_iff_card_dominatingAgents]
  intro v
  have hdom : dominatingAgents T.toDigraph
      (Allocation.ofLabeling fun u : Fin T.numVerts =>
        if u.val = 0 then some (0 : Fin 1) else none) v = {0} := by
    ext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    simp only [mem_dominatingAgents, agentDominates_iff_predClosed, Finset.mem_singleton, iff_true]
    refine ⟨T.source, (mem_predClosed _).mpr (SPTree.source_dominates T v), ?_⟩
    rw [Allocation.toLabeling_ofLabeling]
    simp [SPTree.source_val]
  rw [hdom, Finset.card_singleton, Fintype.card_fin]
  have hpos := card_predClosed_pos T.toDigraph v
  omega

private theorem spLabelCore_full_surj {T : SPTree} {f : Fin T.numVerts → Option (Fin T.numVerts)}
    (hgood : IsGood T.toDigraph (Allocation.ofLabeling f)) :
    ∀ j : Fin T.numVerts, ∃ v : Fin T.numVerts, f v = some j := by
  have hsnk := (isGood_iff_card_dominatingAgents.mp hgood) T.sink
  rw [SPTree.predClosed_sink, Finset.card_univ, Fintype.card_fin, min_self] at hsnk
  have huniv : dominatingAgents T.toDigraph (Allocation.ofLabeling f) T.sink = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hsnk)
  intro j
  have hj : j ∈ dominatingAgents T.toDigraph (Allocation.ofLabeling f) T.sink := by
    rw [huniv]; exact Finset.mem_univ j
  rw [mem_dominatingAgents, agentDominates_iff_predClosed] at hj
  obtain ⟨v, -, hv⟩ := hj
  rw [Allocation.toLabeling_ofLabeling] at hv
  exact ⟨v, hv⟩

private theorem spLabelCore_surj {T : SPTree} {k : ℕ} (hkle : k ≤ T.numVerts)
    {f : Fin T.numVerts → Option (Fin k)}
    (hgood : IsGood T.toDigraph (Allocation.ofLabeling f)) :
    ∀ j : Fin k, ∃ v : Fin T.numVerts, f v = some j := by
  have hsnk := (isGood_iff_card_dominatingAgents.mp hgood) T.sink
  rw [SPTree.predClosed_sink, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    min_eq_left hkle] at hsnk
  have huniv : dominatingAgents T.toDigraph (Allocation.ofLabeling f) T.sink = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hsnk)
  intro j
  have hj : j ∈ dominatingAgents T.toDigraph (Allocation.ofLabeling f) T.sink := by
    rw [huniv]; exact Finset.mem_univ j
  rw [mem_dominatingAgents, agentDominates_iff_predClosed] at hj
  obtain ⟨v, -, hv⟩ := hj
  rw [Allocation.toLabeling_ofLabeling] at hv
  exact ⟨v, hv⟩

private theorem card_dominatingAgents_map {V : Type*} [Fintype V] {G : Digraph V}
    {k₁ k₂ : ℕ} (f : V → Option (Fin k₁)) (g : Fin k₁ → Fin k₂) (hg : Function.Injective g)
    (v : V) :
    (dominatingAgents G (Allocation.ofLabeling fun u => (f u).map g) v).card =
      (dominatingAgents G (Allocation.ofLabeling f) v).card := by
  symm
  refine Finset.card_nbij g (fun i hi => ?_) (fun _ _ _ _ h => hg h) ?_
  · rw [Finset.mem_coe, mem_dominatingAgents, agentDominates_iff_predClosed] at hi ⊢
    obtain ⟨w, hw, hfw⟩ := hi
    rw [Allocation.toLabeling_ofLabeling] at hfw ⊢
    exact ⟨w, hw, by simp [hfw]⟩
  · intro j hj
    rw [Finset.mem_coe, mem_dominatingAgents, agentDominates_iff_predClosed] at hj
    obtain ⟨w, hw, hfw⟩ := hj
    rw [Allocation.toLabeling_ofLabeling, Option.map_eq_some_iff] at hfw
    obtain ⟨i, hfi, rfl⟩ := hfw
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_coe, mem_dominatingAgents, agentDominates_iff_predClosed]
    exact ⟨w, hw, by rw [Allocation.toLabeling_ofLabeling]; exact hfi⟩

private theorem mod_shift_injective {m d s : ℕ} (hm : 0 < m) (hdm : d ≤ m)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d)
    (heq : (r₁ + s) % m = (r₂ + s) % m) : r₁ = r₂ := by
  have hmod : ∀ r < d, (r + s % m) % m =
      if r + s % m < m then r + s % m else r + s % m - m := by
    intro r hr
    have hs := Nat.mod_lt s hm
    by_cases hlt : r + s % m < m
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hsub : r + s % m = (r + s % m - m) + m := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : (r₁ + s) % m = (r₁ + s % m) % m := by rw [Nat.add_mod_mod]
  have h2 : (r₂ + s) % m = (r₂ + s % m) % m := by rw [Nat.add_mod_mod]
  rw [h1, h2, hmod r₁ hr₁, hmod r₂ hr₂] at heq
  split_ifs at heq <;> omega

/-! ### Main inductive proof of Theorem 14 (`thm:series-parallel`) -/

/-- Core inductive invariant for **Theorem `thm:series-parallel`** (repaired Claims 1 & 2):
for every `T : SPTree` and every `1 ≤ k ≤ T.numVerts`, `spLabelCore T k` assigns `T.source ↦ 0`,
never assigns `0` to any other vertex, and yields a good allocation on `T.toDigraph`. -/
theorem spLabelCore_spec : ∀ (T : SPTree) (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ T.numVerts),
    spLabelCore T k hk1 hkle T.source = some ⟨0, by omega⟩ ∧
    (∀ v : Fin T.numVerts, v ≠ T.source → spLabelCore T k hk1 hkle v ≠ some ⟨0, by omega⟩) ∧
    IsGood T.toDigraph (Allocation.ofLabeling (spLabelCore T k hk1 hkle)) := by
  intro T
  induction T with
  | edge =>
    intro k hk1 hkle
    by_cases hk : k = 1
    · subst hk
      refine ⟨by simp [spLabelCore, SPTree.source_val], ?_, ?_⟩
      · intro v hv
        have hv0 : v.val ≠ 0 := fun h0 => hv (Fin.ext h0)
        simp [spLabelCore, hv0]
      · simpa [spLabelCore] using spLabelOne_good .edge
    · have hk2 : k = 2 := by simp only [SPTree.numVerts_edge] at hkle; omega
      subst hk2
      refine ⟨by simp [spLabelCore, SPTree.source_val], ?_, ?_⟩
      · intro v hv
        have hv0 : v.val ≠ 0 := fun h0 => hv (Fin.ext h0)
        simp [spLabelCore, hv0]
      · have heq_f : spLabelCore .edge 2 hk1 hkle = fun v => some ⟨v.val, v.isLt⟩ := by
          funext v
          have hv := v.isLt
          simp only [SPTree.numVerts_edge] at hv
          simp only [spLabelCore, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          split_ifs with h0
          · exact congrArg some (Fin.ext (by dsimp only; omega))
          · exact congrArg some (Fin.ext (by dsimp only; omega))
        rw [heq_f]
        exact isGood_of_injective_labeling .edge (fun v => ⟨v.val, v.isLt⟩)
          (fun _ _ h => Fin.ext (congrArg Fin.val h))
  | series T₁ T₂ ih₁ ih₂ =>
    intro k hk1 hkle
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    by_cases hk : k = 1
    · subst hk
      refine ⟨by simp [spLabelCore, SPTree.source_val], ?_, ?_⟩
      · intro v hv
        have hv0 : v.val ≠ 0 := fun h0 => hv (Fin.ext h0)
        simp [spLabelCore, hv0]
      · simpa [spLabelCore] using spLabelOne_good (T₁.series T₂)
    · by_cases hle1 : k ≤ T₁.numVerts
      · -- Subcase S1: 2 ≤ k ≤ |V₁|
        obtain ⟨hsrc₁, hne0₁, hgood₁⟩ := ih₁ k hk1 hle1
        have hval : ∀ v : Fin (T₁.series T₂).numVerts,
            spLabelCore (T₁.series T₂) k hk1 hkle v =
              if hv : v.val < T₁.numVerts then spLabelCore T₁ k hk1 hle1 ⟨v.val, hv⟩ else none := by
          intro v; rw [spLabelCore]; simp only [hk, hle1, ↓reduceDIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hval]
          have h0lt : (T₁.series T₂).source.val < T₁.numVerts := by rw [SPTree.source_val]; omega
          simp only [h0lt, ↓reduceDIte]
          exact hsrc₁
        · intro v hv
          rw [hval]
          split_ifs with hlt
          · refine hne0₁ ⟨v.val, hlt⟩ fun h => hv (Fin.ext ?_)
            have hv0 := congrArg Fin.val h
            simpa [SPTree.source_val] using hv0
          · simp
        · rw [isGood_iff_card_dominatingAgents]
          intro v
          by_cases hlt : v.val < T₁.numVerts
          · let u₁ : Fin T₁.numVerts := ⟨v.val, hlt⟩
            have hv_eq : v = T₁.seriesLeft T₂ u₁ := Fin.ext rfl
            rw [hv_eq, SPTree.card_predClosed_series_left]
            have hdom_eq : dominatingAgents (T₁.series T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.series T₂) k hk1 hkle))
                (T₁.seriesLeft T₂ u₁) =
                dominatingAgents T₁.toDigraph
                  (Allocation.ofLabeling (spLabelCore T₁ k hk1 hle1)) u₁ := by
              ext i
              simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                Allocation.toLabeling_ofLabeling]
              constructor
              · rintro ⟨w, hw, hlw⟩
                rw [SPTree.mem_predClosed_series_left] at hw
                obtain ⟨w₁, hw₁, rfl⟩ := hw
                rw [hval] at hlw
                have hw1lt : (T₁.seriesLeft T₂ w₁).val < T₁.numVerts := w₁.isLt
                simp only [hw1lt, ↓reduceDIte] at hlw
                exact ⟨w₁, hw₁, hlw⟩
              · rintro ⟨w₁, hw₁, hlw₁⟩
                refine ⟨T₁.seriesLeft T₂ w₁,
                  (SPTree.mem_predClosed_series_left T₁ T₂ u₁ _).mpr ⟨w₁, hw₁, rfl⟩, ?_⟩
                rw [hval]
                have hw1lt : (T₁.seriesLeft T₂ w₁).val < T₁.numVerts := w₁.isLt
                simp only [hw1lt, ↓reduceDIte]
                exact hlw₁
            rw [hdom_eq]
            exact (isGood_iff_card_dominatingAgents.mp hgood₁) u₁
          · let u₂ : Fin T₂.numVerts := ⟨v.val - (T₁.numVerts - 1), by
              have := v.isLt; simp only [SPTree.numVerts_series] at this; omega⟩
            have hu₂_ne : u₂ ≠ T₂.source := by
              intro h; have : v.val - (T₁.numVerts - 1) = 0 := congrArg Fin.val h; omega
            have hv_eq : v = T₁.seriesRight T₂ u₂ :=
              Fin.ext (by rw [SPTree.seriesRight_val]; dsimp only [u₂]; omega)
            have hdom_univ : dominatingAgents (T₁.series T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.series T₂) k hk1 hkle)) v =
                Finset.univ := by
              ext i
              simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                Allocation.toLabeling_ofLabeling, Finset.mem_univ, iff_true]
              obtain ⟨w₁, hw₁⟩ := spLabelCore_surj hle1 hgood₁ i
              refine ⟨T₁.seriesLeft T₂ w₁, ?_, ?_⟩
              · rw [hv_eq, SPTree.mem_predClosed_series_right T₁ T₂ u₂ hu₂_ne]
                exact Or.inl w₁.isLt
              · rw [hval]; simp only [SPTree.seriesLeft_val, w₁.isLt, ↓reduceDIte]; exact hw₁
            rw [hdom_univ, Finset.card_univ, Fintype.card_fin]
            have hle_pred : T₁.numVerts ≤ (predClosed (T₁.series T₂).toDigraph v).card := by
              rw [hv_eq, SPTree.card_predClosed_series_right T₁ T₂ u₂ hu₂_ne]
              have := card_predClosed_pos T₂.toDigraph u₂; omega
            omega
      · -- Subcase S2: |V₁| < k ≤ |V₁| + |V₂| - 1
        set n₁ := T₁.numVerts
        set k₂ := k - n₁ + 1
        have hk₂1 : 1 ≤ k₂ := by omega
        have hk₂le : k₂ ≤ T₂.numVerts := by simp only [SPTree.numVerts_series] at hkle; omega
        obtain ⟨hsrc₁, hne0₁, hgood₁⟩ := ih₁ n₁ (by omega) le_rfl
        obtain ⟨hsrc₂, hne0₂, hgood₂⟩ := ih₂ k₂ hk₂1 hk₂le
        have hval : ∀ v : Fin (T₁.series T₂).numVerts,
            spLabelCore (T₁.series T₂) k hk1 hkle v =
              if hv : v.val < n₁ then
                (spLabelCore T₁ n₁ (by omega) le_rfl ⟨v.val, hv⟩).map
                  (Fin.castLE (by omega : n₁ ≤ k))
              else
                (spLabelCore T₂ k₂ hk₂1 hk₂le
                  ⟨v.val - (n₁ - 1), by
                    have hlt := v.isLt; simp only [SPTree.numVerts_series] at hlt; omega⟩).map
                  fun a => ⟨if a.val = 0 then 0 else a.val + n₁ - 1, by
                    have ha := a.isLt; split_ifs <;> omega⟩ := by
          intro v; rw [spLabelCore]; simp only [hk, hle1, ↓reduceDIte, n₁, k₂]
        refine ⟨?_, ?_, ?_⟩
        · rw [hval]
          have h0lt : (T₁.series T₂).source.val < n₁ := by rw [SPTree.source_val]; omega
          simp only [h0lt, ↓reduceDIte]
          change (spLabelCore T₁ n₁ (by omega) le_rfl T₁.source).map _ = _
          rw [hsrc₁]; rfl
        · intro v hv
          rw [hval]
          split_ifs with hlt
          · intro heq
            rw [Option.map_eq_some_iff] at heq
            obtain ⟨a, ha, ha0⟩ := heq
            have ha0v : a.val = 0 := congrArg Fin.val ha0
            have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0v
            rw [ha_eq] at ha
            refine hne0₁ ⟨v.val, hlt⟩ (fun h => hv (Fin.ext ?_)) ha
            have hv0 := congrArg Fin.val h
            simpa [SPTree.source_val] using hv0
          · intro heq
            rw [Option.map_eq_some_iff] at heq
            obtain ⟨a, ha, ha0⟩ := heq
            have hv_ne : (⟨v.val - (n₁ - 1), by
                have := v.isLt; simp only [SPTree.numVerts_series] at this
                omega⟩ : Fin T₂.numVerts) ≠
                T₂.source := by
              intro h; have : v.val - (n₁ - 1) = 0 := congrArg Fin.val h; omega
            have ha_ne : a ≠ ⟨0, by omega⟩ := fun h => hne0₂ _ hv_ne (h ▸ ha)
            have ha_pos : a.val ≠ 0 := fun h => ha_ne (Fin.ext h)
            have h0 := congrArg Fin.val ha0
            simp only [ha_pos, ↓reduceIte] at h0
            omega
        · rw [isGood_iff_card_dominatingAgents]
          intro v
          by_cases hlt : v.val < n₁
          · let u₁ : Fin n₁ := ⟨v.val, hlt⟩
            have hv_eq : v = T₁.seriesLeft T₂ u₁ := Fin.ext rfl
            rw [hv_eq, SPTree.card_predClosed_series_left]
            have hdom_eq : dominatingAgents (T₁.series T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.series T₂) k hk1 hkle))
                (T₁.seriesLeft T₂ u₁) =
                dominatingAgents T₁.toDigraph
                  (Allocation.ofLabeling fun w =>
                    (spLabelCore T₁ n₁ (by omega) le_rfl w).map (Fin.castLE (by omega : n₁ ≤ k)))
                  u₁ := by
              ext i
              simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                Allocation.toLabeling_ofLabeling]
              constructor
              · rintro ⟨w, hw, hlw⟩
                rw [SPTree.mem_predClosed_series_left] at hw
                obtain ⟨w₁, hw₁, rfl⟩ := hw
                rw [hval] at hlw
                have hw1lt : (T₁.seriesLeft T₂ w₁).val < n₁ := w₁.isLt
                simp only [hw1lt, ↓reduceDIte] at hlw
                exact ⟨w₁, hw₁, hlw⟩
              · rintro ⟨w₁, hw₁, hlw₁⟩
                refine ⟨T₁.seriesLeft T₂ w₁,
                  (SPTree.mem_predClosed_series_left T₁ T₂ u₁ _).mpr ⟨w₁, hw₁, rfl⟩, ?_⟩
                rw [hval]
                have hw1lt : (T₁.seriesLeft T₂ w₁).val < n₁ := w₁.isLt
                simp only [hw1lt, ↓reduceDIte]
                exact hlw₁
            rw [hdom_eq, card_dominatingAgents_map _ _ (Fin.castLE_injective _)]
            have hg1 := (isGood_iff_card_dominatingAgents.mp hgood₁) u₁
            rw [Fintype.card_fin] at hg1 ⊢
            have hle_p : (predClosed T₁.toDigraph u₁).card ≤ n₁ := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T₁.toDigraph u₁)
            omega
          · let u₂ : Fin T₂.numVerts := ⟨v.val - (n₁ - 1), by
              have := v.isLt; simp only [SPTree.numVerts_series] at this; omega⟩
            have hu₂_ne : u₂ ≠ T₂.source := by
              intro h; have : v.val - (n₁ - 1) = 0 := congrArg Fin.val h; omega
            have hv_eq : v = T₁.seriesRight T₂ u₂ :=
              Fin.ext (by rw [SPTree.seriesRight_val]; dsimp only [u₂]; omega)
            let shift : Fin k₂ → Fin k := fun a =>
              ⟨if a.val = 0 then 0 else a.val + n₁ - 1, by
                have ha := a.isLt; split_ifs <;> omega⟩
            let D₁ : Finset (Fin k) := Finset.univ.image (Fin.castLE (by omega : n₁ ≤ k))
            let D₂ : Finset (Fin k) :=
              ((dominatingAgents T₂.toDigraph
                (Allocation.ofLabeling (spLabelCore T₂ k₂ hk₂1 hk₂le)) u₂).erase
                ⟨0, by omega⟩).image shift
            have hD_eq : dominatingAgents (T₁.series T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.series T₂) k hk1 hkle)) v = D₁ ∪ D₂ := by
              ext i
              rw [Finset.mem_union]
              simp only [D₁, D₂, mem_dominatingAgents, agentDominates_iff_predClosed,
                Allocation.toLabeling_ofLabeling, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_erase]
              constructor
              · rintro ⟨w, hw, hlw⟩
                rw [hv_eq, SPTree.mem_predClosed_series_right T₁ T₂ u₂ hu₂_ne] at hw
                rcases hw with hwlt | ⟨w₂, hw₂, hw2n, rfl⟩
                · rw [hval] at hlw
                  have hwlt' : w.val < n₁ := hwlt
                  simp only [hwlt', ↓reduceDIte, Option.map_eq_some_iff] at hlw
                  obtain ⟨a, -, rfl⟩ := hlw
                  exact Or.inl ⟨a, rfl⟩
                · rw [hval] at hlw
                  have hw2pos : 0 < w₂.val := by
                    have : w₂.val ≠ 0 := fun h => hw2n (Fin.ext h); omega
                  have hnlt : ¬ (T₁.seriesRight T₂ w₂).val < n₁ := by
                    rw [SPTree.seriesRight_val]; omega
                  simp only [hnlt, ↓reduceDIte, Option.map_eq_some_iff] at hlw
                  obtain ⟨a, ha, rfl⟩ := hlw
                  have hw2_eq : (⟨(T₁.seriesRight T₂ w₂).val - (n₁ - 1), by
                      have := (T₁.seriesRight T₂ w₂).isLt
                      simp only [SPTree.numVerts_series] at this; omega⟩ : Fin T₂.numVerts) = w₂ :=
                    Fin.ext (by dsimp only; rw [SPTree.seriesRight_val]; omega)
                  rw [hw2_eq] at ha
                  have ha_ne0 : a ≠ ⟨0, by omega⟩ := fun h0 => hne0₂ w₂ hw2n (h0 ▸ ha)
                  exact Or.inr ⟨a, ⟨ha_ne0, w₂, hw₂, ha⟩, rfl⟩
              · rintro (⟨a, rfl⟩ | ⟨a, ⟨ha_ne0, w₂, hw₂, hlw₂⟩, rfl⟩)
                · obtain ⟨w₁, hw₁⟩ := spLabelCore_full_surj hgood₁ a
                  refine ⟨T₁.seriesLeft T₂ w₁, ?_, ?_⟩
                  · rw [hv_eq, SPTree.mem_predClosed_series_right T₁ T₂ u₂ hu₂_ne]
                    exact Or.inl w₁.isLt
                  · rw [hval]
                    have hw1lt : (T₁.seriesLeft T₂ w₁).val < n₁ := w₁.isLt
                    simp only [hw1lt, ↓reduceDIte]
                    have hw1_eq : (⟨(T₁.seriesLeft T₂ w₁).val, hw1lt⟩ : Fin n₁) = w₁ := Fin.ext rfl
                    rw [hw1_eq, hw₁]; rfl
                · have hw2n : w₂ ≠ T₂.source := by
                    intro h0; subst h0; rw [hsrc₂] at hlw₂
                    exact ha_ne0 (Option.some.inj hlw₂).symm
                  refine ⟨T₁.seriesRight T₂ w₂, ?_, ?_⟩
                  · rw [hv_eq, SPTree.mem_predClosed_series_right T₁ T₂ u₂ hu₂_ne]
                    exact Or.inr ⟨w₂, hw₂, hw2n, rfl⟩
                  · rw [hval]
                    have hw2pos : 0 < w₂.val := by
                      have : w₂.val ≠ 0 := fun h => hw2n (Fin.ext h); omega
                    have hnlt : ¬ (T₁.seriesRight T₂ w₂).val < n₁ := by
                      rw [SPTree.seriesRight_val]; omega
                    simp only [hnlt, ↓reduceDIte]
                    have hw2_eq : (⟨(T₁.seriesRight T₂ w₂).val - (n₁ - 1), by
                        have := (T₁.seriesRight T₂ w₂).isLt
                        simp only [SPTree.numVerts_series] at this
                        omega⟩ : Fin T₂.numVerts) = w₂ :=
                      Fin.ext (by dsimp only; rw [SPTree.seriesRight_val]; omega)
                    rw [hw2_eq, hlw₂]; rfl
            have hdisj : Disjoint D₁ D₂ := by
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              simp only [D₁, D₂, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_erase] at hi1 hi2
              obtain ⟨a, rfl⟩ := hi1
              obtain ⟨b, ⟨hb0, -⟩, hab⟩ := hi2
              have hb_pos : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
              have hv := congrArg Fin.val hab
              simp only [shift, hb_pos, ↓reduceIte, Fin.val_castLE] at hv
              have := a.isLt
              omega
            have hc1 : D₁.card = n₁ := by
              rw [Finset.card_image_of_injective _ (Fin.castLE_injective _),
                Finset.card_univ, Fintype.card_fin]
            have hshift_inj : Set.InjOn shift
                ((dominatingAgents T₂.toDigraph
                  (Allocation.ofLabeling (spLabelCore T₂ k₂ hk₂1 hk₂le)) u₂).erase
                  ⟨0, by omega⟩) := by
              intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_erase] at ha hb
              have ha0 : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
              have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
              have hv := congrArg Fin.val hab
              simp only [shift, ha0, hb0, ↓reduceIte] at hv
              exact Fin.ext (by omega)
            have h0_mem : (⟨0, by omega⟩ : Fin k₂) ∈ dominatingAgents T₂.toDigraph
                (Allocation.ofLabeling (spLabelCore T₂ k₂ hk₂1 hk₂le)) u₂ := by
              rw [mem_dominatingAgents, agentDominates_iff_predClosed]
              exact ⟨T₂.source, (mem_predClosed _).mpr (SPTree.source_dominates T₂ u₂),
                by rw [Allocation.toLabeling_ofLabeling]; exact hsrc₂⟩
            have hc2 : D₂.card =
                (dominatingAgents T₂.toDigraph
                  (Allocation.ofLabeling (spLabelCore T₂ k₂ hk₂1 hk₂le)) u₂).card - 1 := by
              rw [Finset.card_image_of_injOn hshift_inj, Finset.card_erase_of_mem h0_mem]
            have hg2 := (isGood_iff_card_dominatingAgents.mp hgood₂) u₂
            rw [Fintype.card_fin] at hg2
            rw [hD_eq, Finset.card_union_of_disjoint hdisj, hc1, hc2, hg2, hv_eq,
              SPTree.card_predClosed_series_right T₁ T₂ u₂ hu₂_ne, Fintype.card_fin]
            have hpos := card_predClosed_pos T₂.toDigraph u₂
            omega
  | parallel T₁ T₂ ih₁ ih₂ =>
    intro k hk1 hkle
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    set n₁ := T₁.numVerts
    set n₂ := T₂.numVerts
    by_cases hk : k = 1
    · subst hk
      refine ⟨by simp [spLabelCore, SPTree.source_val], ?_, ?_⟩
      · intro v hv
        have hv0 : v.val ≠ 0 := fun h0 => hv (Fin.ext h0)
        simp [spLabelCore, hv0]
      · simpa [spLabelCore] using spLabelOne_good (T₁.parallel T₂)
    · by_cases hle1 : k ≤ n₁
      · -- Subcase P1: 2 ≤ k ≤ |V₁|
        obtain ⟨hsrc₁, hne0₁, hgood₁⟩ := ih₁ k hk1 hle1
        obtain ⟨hsrc₂, hne0₂, hgood₂⟩ := ih₂ (min k n₂) (by omega) (Nat.min_le_right k n₂)
        have hval : ∀ v : Fin (T₁.parallel T₂).numVerts,
            spLabelCore (T₁.parallel T₂) k hk1 hkle v =
              if hv : v.val < n₁ - 1 then
                spLabelCore T₁ k hk1 hle1 ⟨v.val, by omega⟩
              else if v.val = n₁ + n₂ - 3 then
                spLabelCore T₁ k hk1 hle1 T₁.sink
              else
                (spLabelCore T₂ (min k n₂) (by omega) (Nat.min_le_right k n₂)
                  ⟨v.val - (n₁ - 2), by
                    have hlt := v.isLt; simp only [SPTree.numVerts_parallel] at hlt; omega⟩).map
                  (Fin.castLE (Nat.min_le_left k n₂)) := by
          intro v; rw [spLabelCore]; simp only [hk, hle1, ↓reduceDIte, n₁, n₂]
        have hleft_val : ∀ u₁ : Fin n₁,
            spLabelCore (T₁.parallel T₂) k hk1 hkle (T₁.parLeft T₂ u₁) =
              spLabelCore T₁ k hk1 hle1 u₁ := by
          intro u₁
          rw [hval]
          by_cases hu : u₁.val < n₁ - 1
          · have hpv : (T₁.parLeft T₂ u₁).val = u₁.val := by
              rw [SPTree.parLeft_val]; simp [hu, n₁]
            have hlt : (T₁.parLeft T₂ u₁).val < n₁ - 1 := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; exact Fin.ext hpv
          · have hu_snk : u₁ = T₁.sink := by
              have := u₁.isLt; exact Fin.ext (by rw [SPTree.sink_val]; omega)
            subst hu_snk
            have hpv : (T₁.parLeft T₂ T₁.sink).val = n₁ + n₂ - 3 := by
              rw [SPTree.parLeft_val, SPTree.sink_val]; simp [n₁, n₂]
            have hnlt : ¬ (T₁.parLeft T₂ T₁.sink).val < n₁ - 1 := by omega
            simp only [hnlt, ↓reduceDIte]
            simp only [hpv, ↓reduceIte]
        have hright_val : ∀ u₂ : Fin n₂, u₂ ≠ T₂.sink →
            spLabelCore (T₁.parallel T₂) k hk1 hkle (T₁.parRight T₂ u₂) =
              (spLabelCore T₂ (min k n₂) (by omega) (Nat.min_le_right k n₂) u₂).map
                (Fin.castLE (Nat.min_le_left k n₂)) := by
          intro u₂ hu₂
          by_cases h0 : u₂ = T₂.source
          · subst h0
            have hsrc_eq : T₁.parRight T₂ T₂.source = T₁.parLeft T₂ T₁.source :=
              Fin.ext (by
                rw [SPTree.parRight_val, SPTree.parLeft_val, SPTree.source_val, SPTree.source_val]
                split_ifs <;> omega)
            rw [hsrc_eq, hleft_val, hsrc₁, hsrc₂]; rfl
          · have h0' : u₂.val ≠ 0 := fun h => h0 (Fin.ext h)
            have ht' : u₂.val ≠ n₂ - 1 := fun h => hu₂ (Fin.ext h)
            rw [hval]
            have hpr : (T₁.parRight T₂ u₂).val = n₁ - 2 + u₂.val := by
              rw [SPTree.parRight_val]; simp [h0', ht', n₁, n₂]
            have hnlt : ¬ (T₁.parRight T₂ u₂).val < n₁ - 1 := by omega
            have hnsnk : (T₁.parRight T₂ u₂).val ≠ n₁ + n₂ - 3 := by
              have := u₂.isLt; omega
            simp only [hnlt, hnsnk, ↓reduceDIte, ↓reduceIte]
            congr 2; exact Fin.ext (by dsimp only; omega)
        refine ⟨?_, ?_, ?_⟩
        · have hsrc_eq : (T₁.parallel T₂).source = T₁.parLeft T₂ T₁.source :=
            Fin.ext (by
              rw [SPTree.source_val, SPTree.parLeft_val, SPTree.source_val]
              split_ifs <;> omega)
          rw [hsrc_eq, hleft_val]; exact hsrc₁
        · intro v hv
          rw [hval]
          split_ifs with hlt hsnk
          · refine hne0₁ ⟨v.val, by omega⟩ fun h => hv (Fin.ext ?_)
            have hv0 := congrArg Fin.val h
            simpa [SPTree.source_val] using hv0
          · exact hne0₁ T₁.sink T₁.sink_ne_source
          · intro heq
            rw [Option.map_eq_some_iff] at heq
            obtain ⟨a, ha, ha0⟩ := heq
            have ha0v : a.val = 0 := congrArg Fin.val ha0
            have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0v
            rw [ha_eq] at ha
            have hv_ne : (⟨v.val - (n₁ - 2), by
                have := v.isLt; simp only [SPTree.numVerts_parallel] at this; omega⟩ : Fin n₂) ≠
                T₂.source := by
              intro h; have : v.val - (n₁ - 2) = 0 := congrArg Fin.val h; omega
            exact hne0₂ _ hv_ne ha
        · rw [isGood_iff_card_dominatingAgents]
          intro v
          by_cases hlt : v.val < n₁ - 1
          · let u₁ : Fin n₁ := ⟨v.val, by omega⟩
            have hu₁ : u₁ ≠ T₁.sink := by
              intro h; have : v.val = n₁ - 1 := congrArg Fin.val h; omega
            have hv_eq : v = T₁.parLeft T₂ u₁ :=
              Fin.ext (by rw [SPTree.parLeft_val]; dsimp only [u₁]; split_ifs <;> omega)
            rw [hv_eq, SPTree.card_predClosed_par_left T₁ T₂ u₁ hu₁]
            have hdom_eq : dominatingAgents (T₁.parallel T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle))
                (T₁.parLeft T₂ u₁) =
                dominatingAgents T₁.toDigraph
                  (Allocation.ofLabeling (spLabelCore T₁ k hk1 hle1)) u₁ := by
              ext i
              simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                Allocation.toLabeling_ofLabeling]
              constructor
              · rintro ⟨w, hw, hlw⟩
                rw [SPTree.mem_predClosed_par_left T₁ T₂ u₁ hu₁] at hw
                obtain ⟨w₁, hw₁, rfl⟩ := hw
                rw [hleft_val] at hlw
                exact ⟨w₁, hw₁, hlw⟩
              · rintro ⟨w₁, hw₁, hlw₁⟩
                exact ⟨T₁.parLeft T₂ w₁,
                  (SPTree.mem_predClosed_par_left T₁ T₂ u₁ hu₁ _).mpr ⟨w₁, hw₁, rfl⟩,
                  by rw [hleft_val]; exact hlw₁⟩
            rw [hdom_eq]
            exact (isGood_iff_card_dominatingAgents.mp hgood₁) u₁
          · by_cases hsnk : v.val = n₁ + n₂ - 3
            · have hv_eq : v = (T₁.parallel T₂).sink :=
                Fin.ext (by rw [SPTree.sink_val]; simp only [SPTree.numVerts_parallel]; omega)
              have hdom_univ : dominatingAgents (T₁.parallel T₂).toDigraph
                  (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle)) v =
                  Finset.univ := by
                ext i
                simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                  Allocation.toLabeling_ofLabeling, Finset.mem_univ, iff_true]
                obtain ⟨w₁, hw₁⟩ := spLabelCore_surj hle1 hgood₁ i
                exact ⟨T₁.parLeft T₂ w₁,
                  by rw [hv_eq, SPTree.predClosed_sink]; exact Finset.mem_univ _,
                  by rw [hleft_val]; exact hw₁⟩
              rw [hdom_univ, Finset.card_univ, Fintype.card_fin, hv_eq, SPTree.predClosed_sink,
                Finset.card_univ, Fintype.card_fin]
              omega
            · let u₂ : Fin n₂ := ⟨v.val - (n₁ - 2), by
                have := v.isLt; simp only [SPTree.numVerts_parallel] at this; omega⟩
              have hu₂ : u₂ ≠ T₂.sink := by
                intro h; have : v.val - (n₁ - 2) = n₂ - 1 := congrArg Fin.val h; omega
              have hv_eq : v = T₁.parRight T₂ u₂ :=
                Fin.ext (by rw [SPTree.parRight_val]; dsimp only [u₂]; split_ifs <;> omega)
              rw [hv_eq, SPTree.card_predClosed_par_right T₁ T₂ u₂ hu₂]
              have hdom_eq : dominatingAgents (T₁.parallel T₂).toDigraph
                  (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle))
                  (T₁.parRight T₂ u₂) =
                  dominatingAgents T₂.toDigraph
                    (Allocation.ofLabeling fun w =>
                      (spLabelCore T₂ (min k n₂) (by omega) (Nat.min_le_right k n₂) w).map
                        (Fin.castLE (Nat.min_le_left k n₂))) u₂ := by
                ext i
                simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                  Allocation.toLabeling_ofLabeling]
                constructor
                · rintro ⟨w, hw, hlw⟩
                  rw [SPTree.mem_predClosed_par_right T₁ T₂ u₂ hu₂] at hw
                  obtain ⟨w₂, hw₂, rfl⟩ := hw
                  have hw2_ne : w₂ ≠ T₂.sink := by
                    intro h0; subst h0
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed _).mp hw₂) with
                      heq | htr
                    · exact hu₂ heq
                    · have hlt' := SPTree.transGen_lt htr; have := u₂.isLt
                      rw [SPTree.sink_val] at hlt'; omega
                  rw [hright_val w₂ hw2_ne] at hlw
                  exact ⟨w₂, hw₂, hlw⟩
                · rintro ⟨w₂, hw₂, hlw₂⟩
                  have hw2_ne : w₂ ≠ T₂.sink := by
                    intro h0; subst h0
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed _).mp hw₂) with
                      heq | htr
                    · exact hu₂ heq
                    · have hlt' := SPTree.transGen_lt htr; have := u₂.isLt
                      rw [SPTree.sink_val] at hlt'; omega
                  exact ⟨T₁.parRight T₂ w₂,
                    (SPTree.mem_predClosed_par_right T₁ T₂ u₂ hu₂ _).mpr ⟨w₂, hw₂, rfl⟩,
                    by rw [hright_val w₂ hw2_ne]; exact hlw₂⟩
              rw [hdom_eq, card_dominatingAgents_map _ _ (Fin.castLE_injective _)]
              have hg2 := (isGood_iff_card_dominatingAgents.mp hgood₂) u₂
              rw [Fintype.card_fin] at hg2 ⊢
              have hle_p : (predClosed T₂.toDigraph u₂).card ≤ n₂ := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T₂.toDigraph u₂)
              omega
      · by_cases hle2 : k ≤ n₂
        · -- Subcase P2: |V₁| < k ≤ |V₂|
          obtain ⟨hsrc₁, hne0₁, hgood₁⟩ := ih₁ n₁ (by omega) le_rfl
          obtain ⟨hsrc₂, hne0₂, hgood₂⟩ := ih₂ k hk1 hle2
          have hval : ∀ v : Fin (T₁.parallel T₂).numVerts,
              spLabelCore (T₁.parallel T₂) k hk1 hkle v =
                if hv : v.val < n₁ - 1 then
                  (spLabelCore T₁ n₁ (by omega) le_rfl ⟨v.val, by omega⟩).map
                    (Fin.castLE (by omega : n₁ ≤ k))
                else if v.val = n₁ + n₂ - 3 then
                  spLabelCore T₂ k hk1 hle2 T₂.sink
                else
                  spLabelCore T₂ k hk1 hle2
                    ⟨v.val - (n₁ - 2), by
                      have hlt := v.isLt; simp only [SPTree.numVerts_parallel] at hlt; omega⟩ := by
            intro v; rw [spLabelCore]; simp only [hk, hle1, hle2, ↓reduceDIte, n₁, n₂]
          have hleft_val : ∀ u₁ : Fin n₁, u₁ ≠ T₁.sink →
              spLabelCore (T₁.parallel T₂) k hk1 hkle (T₁.parLeft T₂ u₁) =
                (spLabelCore T₁ n₁ (by omega) le_rfl u₁).map (Fin.castLE (by omega : n₁ ≤ k)) := by
            intro u₁ hu₁
            have hlt : u₁.val < n₁ - 1 := by
              have := u₁.isLt; have : u₁.val ≠ n₁ - 1 := fun h => hu₁ (Fin.ext h); omega
            have hpv : (T₁.parLeft T₂ u₁).val = u₁.val := by
              rw [SPTree.parLeft_val]; simp [hlt, n₁]
            have hpv_lt : (T₁.parLeft T₂ u₁).val < n₁ - 1 := by omega
            rw [hval]; simp only [hpv_lt, ↓reduceDIte]
            congr 2; exact Fin.ext hpv
          have hright_val : ∀ u₂ : Fin n₂,
              spLabelCore (T₁.parallel T₂) k hk1 hkle (T₁.parRight T₂ u₂) =
                spLabelCore T₂ k hk1 hle2 u₂ := by
            intro u₂
            by_cases h0 : u₂ = T₂.source
            · subst h0
              have hsrc_eq : T₁.parRight T₂ T₂.source = T₁.parLeft T₂ T₁.source :=
                Fin.ext (by
                  rw [SPTree.parRight_val, SPTree.parLeft_val, SPTree.source_val, SPTree.source_val]
                  split_ifs <;> omega)
              rw [hsrc_eq, hleft_val T₁.source T₁.sink_ne_source.symm, hsrc₁, hsrc₂]; rfl
            · by_cases ht : u₂ = T₂.sink
              · subst ht
                rw [hval]
                have hpr : (T₁.parRight T₂ T₂.sink).val = n₁ + n₂ - 3 := by
                  rw [SPTree.parRight_val, SPTree.sink_val]; split_ifs <;> omega
                have hnlt : ¬ (T₁.parRight T₂ T₂.sink).val < n₁ - 1 := by omega
                simp only [hnlt, ↓reduceDIte]
                simp only [hpr, ↓reduceIte]
              · have h0' : u₂.val ≠ 0 := fun h => h0 (Fin.ext h)
                have ht' : u₂.val ≠ n₂ - 1 := fun h => ht (Fin.ext h)
                rw [hval]
                have hpr : (T₁.parRight T₂ u₂).val = n₁ - 2 + u₂.val := by
                  rw [SPTree.parRight_val]; simp [h0', ht', n₁, n₂]
                have hnlt : ¬ (T₁.parRight T₂ u₂).val < n₁ - 1 := by omega
                have hnsnk : (T₁.parRight T₂ u₂).val ≠ n₁ + n₂ - 3 := by
                  have := u₂.isLt; omega
                simp only [hnlt, hnsnk, ↓reduceDIte, ↓reduceIte]
                congr 1; exact Fin.ext (by dsimp only; omega)
          refine ⟨?_, ?_, ?_⟩
          · have hsrc_eq : (T₁.parallel T₂).source = T₁.parRight T₂ T₂.source :=
              Fin.ext (by rw [SPTree.source_val, SPTree.parRight_val, SPTree.source_val]; simp)
            rw [hsrc_eq, hright_val]; exact hsrc₂
          · intro v hv
            rw [hval]
            split_ifs with hlt hsnk
            · intro heq
              rw [Option.map_eq_some_iff] at heq
              obtain ⟨a, ha, ha0⟩ := heq
              have ha0v : a.val = 0 := congrArg Fin.val ha0
              have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0v
              rw [ha_eq] at ha
              refine hne0₁ ⟨v.val, by omega⟩ (fun h => hv (Fin.ext ?_)) ha
              have hv0 := congrArg Fin.val h
              simpa [SPTree.source_val] using hv0
            · exact hne0₂ T₂.sink T₂.sink_ne_source
            · have hv_ne : (⟨v.val - (n₁ - 2), by
                  have := v.isLt; simp only [SPTree.numVerts_parallel] at this; omega⟩ : Fin n₂) ≠
                  T₂.source := by
                intro h; have : v.val - (n₁ - 2) = 0 := congrArg Fin.val h; omega
              exact hne0₂ _ hv_ne
          · rw [isGood_iff_card_dominatingAgents]
            intro v
            by_cases hlt : v.val < n₁ - 1
            · let u₁ : Fin n₁ := ⟨v.val, by omega⟩
              have hu₁ : u₁ ≠ T₁.sink := by
                intro h; have : v.val = n₁ - 1 := congrArg Fin.val h; omega
              have hv_eq : v = T₁.parLeft T₂ u₁ :=
                Fin.ext (by rw [SPTree.parLeft_val]; dsimp only [u₁]; split_ifs <;> omega)
              rw [hv_eq, SPTree.card_predClosed_par_left T₁ T₂ u₁ hu₁]
              have hdom_eq : dominatingAgents (T₁.parallel T₂).toDigraph
                  (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle))
                  (T₁.parLeft T₂ u₁) =
                  dominatingAgents T₁.toDigraph
                    (Allocation.ofLabeling fun w =>
                      (spLabelCore T₁ n₁ (by omega) le_rfl w).map (Fin.castLE (by omega : n₁ ≤ k)))
                    u₁ := by
                ext i
                simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                  Allocation.toLabeling_ofLabeling]
                constructor
                · rintro ⟨w, hw, hlw⟩
                  rw [SPTree.mem_predClosed_par_left T₁ T₂ u₁ hu₁] at hw
                  obtain ⟨w₁, hw₁, rfl⟩ := hw
                  have hw1_ne : w₁ ≠ T₁.sink := by
                    intro h0; subst h0
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed _).mp hw₁) with
                      heq | htr
                    · exact hu₁ heq
                    · have hlt' := SPTree.transGen_lt htr; have := u₁.isLt
                      rw [SPTree.sink_val] at hlt'; omega
                  rw [hleft_val w₁ hw1_ne] at hlw
                  exact ⟨w₁, hw₁, hlw⟩
                · rintro ⟨w₁, hw₁, hlw₁⟩
                  have hw1_ne : w₁ ≠ T₁.sink := by
                    intro h0; subst h0
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed _).mp hw₁) with
                      heq | htr
                    · exact hu₁ heq
                    · have hlt' := SPTree.transGen_lt htr; have := u₁.isLt
                      rw [SPTree.sink_val] at hlt'; omega
                  exact ⟨T₁.parLeft T₂ w₁,
                    (SPTree.mem_predClosed_par_left T₁ T₂ u₁ hu₁ _).mpr ⟨w₁, hw₁, rfl⟩,
                    by rw [hleft_val w₁ hw1_ne]; exact hlw₁⟩
              rw [hdom_eq, card_dominatingAgents_map _ _ (Fin.castLE_injective _)]
              have hg1 := (isGood_iff_card_dominatingAgents.mp hgood₁) u₁
              rw [Fintype.card_fin] at hg1 ⊢
              have hle_p : (predClosed T₁.toDigraph u₁).card ≤ n₁ := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T₁.toDigraph u₁)
              omega
            · by_cases hsnk : v.val = n₁ + n₂ - 3
              · have hv_eq : v = (T₁.parallel T₂).sink :=
                  Fin.ext (by rw [SPTree.sink_val]; simp only [SPTree.numVerts_parallel]; omega)
                have hdom_univ : dominatingAgents (T₁.parallel T₂).toDigraph
                    (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle)) v =
                    Finset.univ := by
                  ext i
                  simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                    Allocation.toLabeling_ofLabeling, Finset.mem_univ, iff_true]
                  obtain ⟨w₂, hw₂⟩ := spLabelCore_surj hle2 hgood₂ i
                  exact ⟨T₁.parRight T₂ w₂,
                    by rw [hv_eq, SPTree.predClosed_sink]; exact Finset.mem_univ _,
                    by rw [hright_val]; exact hw₂⟩
                rw [hdom_univ, Finset.card_univ, Fintype.card_fin, hv_eq, SPTree.predClosed_sink,
                  Finset.card_univ, Fintype.card_fin]
                omega
              · let u₂ : Fin n₂ := ⟨v.val - (n₁ - 2), by
                  have := v.isLt; simp only [SPTree.numVerts_parallel] at this; omega⟩
                have hu₂ : u₂ ≠ T₂.sink := by
                  intro h; have : v.val - (n₁ - 2) = n₂ - 1 := congrArg Fin.val h; omega
                have hv_eq : v = T₁.parRight T₂ u₂ :=
                  Fin.ext (by rw [SPTree.parRight_val]; dsimp only [u₂]; split_ifs <;> omega)
                rw [hv_eq, SPTree.card_predClosed_par_right T₁ T₂ u₂ hu₂]
                have hdom_eq : dominatingAgents (T₁.parallel T₂).toDigraph
                    (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle))
                    (T₁.parRight T₂ u₂) =
                    dominatingAgents T₂.toDigraph
                      (Allocation.ofLabeling (spLabelCore T₂ k hk1 hle2)) u₂ := by
                  ext i
                  simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
                    Allocation.toLabeling_ofLabeling]
                  constructor
                  · rintro ⟨w, hw, hlw⟩
                    rw [SPTree.mem_predClosed_par_right T₁ T₂ u₂ hu₂] at hw
                    obtain ⟨w₂, hw₂, rfl⟩ := hw
                    rw [hright_val] at hlw
                    exact ⟨w₂, hw₂, hlw⟩
                  · rintro ⟨w₂, hw₂, hlw₂⟩
                    exact ⟨T₁.parRight T₂ w₂,
                      (SPTree.mem_predClosed_par_right T₁ T₂ u₂ hu₂ _).mpr ⟨w₂, hw₂, rfl⟩,
                      by rw [hright_val]; exact hlw₂⟩
                rw [hdom_eq]
                exact (isGood_iff_card_dominatingAgents.mp hgood₂) u₂
        · -- Subcase P3: |V₁| < k ∧ |V₂| < k ∧ k ≤ |V₁| + |V₂| - 2
          let f : Fin (T₁.parallel T₂).numVerts → Fin k := fun w =>
            if _hw : w.val < n₁ - 1 then
              ⟨w.val, by omega⟩
            else if w.val = n₁ + n₂ - 3 then
              ⟨n₁ - 1, by omega⟩
            else
              ⟨1 + ((w.val - (n₁ - 1)) + (n₁ - 1)) % (k - 1), by
                have : ((w.val - (n₁ - 1)) + (n₁ - 1)) % (k - 1) < k - 1 :=
                  Nat.mod_lt _ (by omega)
                omega⟩
          have hval : ∀ v : Fin (T₁.parallel T₂).numVerts,
              spLabelCore (T₁.parallel T₂) k hk1 hkle v = some (f v) := by
            intro v
            rw [spLabelCore]
            simp only [hk, hle1, hle2, ↓reduceDIte, f, n₁, n₂]
            split_ifs <;> rfl
          have hdom_img : ∀ v : Fin (T₁.parallel T₂).numVerts,
              dominatingAgents (T₁.parallel T₂).toDigraph
                (Allocation.ofLabeling (spLabelCore (T₁.parallel T₂) k hk1 hkle)) v =
                (predClosed (T₁.parallel T₂).toDigraph v).image f := by
            intro v; ext i
            simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
              Allocation.toLabeling_ofLabeling, hval, Option.some.injEq, Finset.mem_image]
          refine ⟨?_, ?_, ?_⟩
          · rw [hval]; congr 1; ext
            simp only [f, SPTree.source_val, show (0 : ℕ) < n₁ - 1 by omega, ↓reduceDIte]
          · intro v hv
            rw [hval]
            have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
            intro h
            have hf0 := congrArg Fin.val (Option.some.inj h)
            simp only [f] at hf0
            split_ifs at hf0 <;> (dsimp only at hf0; omega)
          · rw [isGood_iff_card_dominatingAgents]
            intro v
            rw [hdom_img v, Fintype.card_fin]
            by_cases hlt : v.val < n₁ - 1
            · let u₁ : Fin n₁ := ⟨v.val, by omega⟩
              have hu₁ : u₁ ≠ T₁.sink := by
                intro h; have : v.val = n₁ - 1 := congrArg Fin.val h; omega
              have hv_eq : v = T₁.parLeft T₂ u₁ :=
                Fin.ext (by rw [SPTree.parLeft_val]; dsimp only [u₁]; split_ifs <;> omega)
              have hinj : Set.InjOn f (predClosed (T₁.parallel T₂).toDigraph v) := by
                intro a ha b hb hab
                have ha_lt : a.val < n₁ - 1 := by
                  rcases reflTransGen_iff_eq_or_transGen.mp
                      ((mem_predClosed _).mp (Finset.mem_coe.mp ha)) with rfl | htr
                  · exact hlt
                  · exact lt_trans (SPTree.transGen_lt htr) hlt
                have hb_lt : b.val < n₁ - 1 := by
                  rcases reflTransGen_iff_eq_or_transGen.mp
                      ((mem_predClosed _).mp (Finset.mem_coe.mp hb)) with rfl | htr
                  · exact hlt
                  · exact lt_trans (SPTree.transGen_lt htr) hlt
                have hfv := congrArg Fin.val hab
                simp only [f, ha_lt, hb_lt, ↓reduceDIte] at hfv
                exact Fin.ext hfv
              rw [Finset.card_image_of_injOn hinj]
              have hle_p : (predClosed (T₁.parallel T₂).toDigraph v).card ≤ n₁ := by
                rw [hv_eq, SPTree.card_predClosed_par_left T₁ T₂ u₁ hu₁]
                simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T₁.toDigraph u₁)
              omega
            · by_cases hsnk : v.val = n₁ + n₂ - 3
              · have hv_eq : v = (T₁.parallel T₂).sink :=
                  Fin.ext (by rw [SPTree.sink_val]; simp only [SPTree.numVerts_parallel]; omega)
                have himg_univ : (predClosed (T₁.parallel T₂).toDigraph v).image f =
                    Finset.univ := by
                  rw [hv_eq, SPTree.predClosed_sink]
                  ext j
                  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                  by_cases hj1 : j.val < n₁ - 1
                  · refine ⟨⟨j.val, by simp only [SPTree.numVerts_parallel]; omega⟩, ?_⟩
                    ext; simp only [f, hj1, ↓reduceDIte]
                  · by_cases hj2 : j.val = n₁ - 1
                    · refine ⟨(T₁.parallel T₂).sink, ?_⟩
                      ext
                      have hsnk_val : (T₁.parallel T₂).sink.val = n₁ + n₂ - 3 := by
                        rw [SPTree.sink_val]; simp only [SPTree.numVerts_parallel]; omega
                      have hnlt : ¬ (T₁.parallel T₂).sink.val < n₁ - 1 := by omega
                      simp only [f, hnlt, ↓reduceDIte]
                      simp only [hsnk_val, ↓reduceIte]
                      omega
                    · have hjlt := j.isLt
                      have hkle' : k ≤ n₁ + n₂ - 2 := by
                        simpa [SPTree.numVerts_parallel, n₁, n₂] using hkle
                      let w : Fin (T₁.parallel T₂).numVerts :=
                        ⟨j.val - 1, by simp only [SPTree.numVerts_parallel]; omega⟩
                      refine ⟨w, ?_⟩
                      have hwnlt : ¬ w.val < n₁ - 1 := by simp only [w]; omega
                      have hwnsnk : w.val ≠ n₁ + n₂ - 3 := by simp only [w]; omega
                      ext
                      simp only [f, hwnlt, hwnsnk, ↓reduceDIte, ↓reduceIte, w]
                      have hadd : j.val - 1 - (n₁ - 1) + (n₁ - 1) = j.val - 1 := by omega
                      rw [hadd, Nat.mod_eq_of_lt (by omega)]
                      omega
                rw [himg_univ, Finset.card_univ, Fintype.card_fin, hv_eq, SPTree.predClosed_sink,
                  Finset.card_univ, Fintype.card_fin]
                omega
              · let u₂ : Fin n₂ := ⟨v.val - (n₁ - 2), by
                  have := v.isLt; simp only [SPTree.numVerts_parallel] at this; omega⟩
                have hu₂ : u₂ ≠ T₂.sink := by
                  intro h; have : v.val - (n₁ - 2) = n₂ - 1 := congrArg Fin.val h; omega
                have hv_eq : v = T₁.parRight T₂ u₂ :=
                  Fin.ext (by rw [SPTree.parRight_val]; dsimp only [u₂]; split_ifs <;> omega)
                have hmem_range : ∀ w ∈ predClosed (T₁.parallel T₂).toDigraph v,
                    w.val = 0 ∨ (n₁ - 1 ≤ w.val ∧ w.val < n₁ + n₂ - 3) := by
                  intro w hw
                  rw [hv_eq, SPTree.mem_predClosed_par_right T₁ T₂ u₂ hu₂] at hw
                  obtain ⟨w₂, hw₂, rfl⟩ := hw
                  have hw2_ne : w₂ ≠ T₂.sink := by
                    intro h0; subst h0
                    rcases reflTransGen_iff_eq_or_transGen.mp ((mem_predClosed _).mp hw₂) with
                      heq | htr
                    · exact hu₂ heq
                    · have hlt' := SPTree.transGen_lt htr; have := u₂.isLt
                      rw [SPTree.sink_val] at hlt'; omega
                  by_cases h0 : w₂.val = 0
                  · left; rw [SPTree.parRight_val]; simp [h0]
                  · right
                    have hnt : w₂.val ≠ n₂ - 1 := fun h => hw2_ne (Fin.ext h)
                    have hw2lt := w₂.isLt
                    rw [SPTree.parRight_val]
                    simp only [h0, hnt, ↓reduceIte, n₁, n₂]
                    omega
                have hinj : Set.InjOn f (predClosed (T₁.parallel T₂).toDigraph v) := by
                  intro a ha b hb hab
                  have hra := hmem_range a (Finset.mem_coe.mp ha)
                  have hrb := hmem_range b (Finset.mem_coe.mp hb)
                  have hfv := congrArg Fin.val hab
                  rcases hra with ha0 | ⟨ha1, ha2⟩ <;> rcases hrb with hb0 | ⟨hb1, hb2⟩
                  · exact Fin.ext (ha0.trans hb0.symm)
                  · exfalso
                    have h1' : a.val < n₁ - 1 := by omega
                    have h2' : ¬ b.val < n₁ - 1 := by omega
                    have h3' : b.val ≠ n₁ + n₂ - 3 := by omega
                    simp only [f, h1', h2', ↓reduceDIte] at hfv
                    simp only [h3', ↓reduceIte, ha0] at hfv
                    omega
                  · exfalso
                    have h1' : ¬ a.val < n₁ - 1 := by omega
                    have h2' : a.val ≠ n₁ + n₂ - 3 := by omega
                    have h3' : b.val < n₁ - 1 := by omega
                    simp only [f, h1', h3', ↓reduceDIte] at hfv
                    simp only [h2', ↓reduceIte, hb0] at hfv
                    omega
                  · have h1a : ¬ a.val < n₁ - 1 := by omega
                    have h2a : a.val ≠ n₁ + n₂ - 3 := by omega
                    have h1b : ¬ b.val < n₁ - 1 := by omega
                    have h2b : b.val ≠ n₁ + n₂ - 3 := by omega
                    simp only [f, h1a, h2a, h1b, h2b, ↓reduceDIte, ↓reduceIte] at hfv
                    have hmod_eq : ((a.val - (n₁ - 1)) + (n₁ - 1)) % (k - 1) =
                        ((b.val - (n₁ - 1)) + (n₁ - 1)) % (k - 1) := by omega
                    have hreq := mod_shift_injective (m := k - 1) (d := n₂ - 2) (s := n₁ - 1)
                      (by omega) (by omega) (by omega) (by omega) hmod_eq
                    exact Fin.ext (by omega)
                rw [Finset.card_image_of_injOn hinj]
                have hle_p : (predClosed (T₁.parallel T₂).toDigraph v).card ≤ n₂ := by
                  rw [hv_eq, SPTree.card_predClosed_par_right T₁ T₂ u₂ hu₂]
                  simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T₂.toDigraph u₂)
                omega

/-- **Theorem `thm:series-parallel` (goodness on `SPTree`)**: `spAllocation T k` is a good
allocation for every `s,t`-series-parallel decomposition tree `T` and every `k : ℕ`. -/
theorem spAllocation_isGood (T : SPTree) (k : ℕ) : IsGood T.toDigraph (spAllocation T k) := by
  unfold spAllocation spLabel
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceDIte]
    rw [isGood_iff_card_dominatingAgents]
    intro v
    rw [card_dominatingAgents_map _ _ (Fin.castLE_injective _)]
    have hspec := (spLabelCore_spec T (min k T.numVerts) (by have := T.two_le_numVerts; omega)
      (Nat.min_le_right _ _)).2.2
    have hg := (isGood_iff_card_dominatingAgents.mp hspec) v
    rw [Fintype.card_fin] at hg ⊢
    have hle : (predClosed T.toDigraph v).card ≤ T.numVerts := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T.toDigraph v)
    omega
  · simp only [hk, ↓reduceDIte]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [isGood_iff_card_dominatingAgents]
    intro v
    have hemp : dominatingAgents T.toDigraph
        (Allocation.ofLabeling (fun _ => (none : Option (Fin 0)))) v = ∅ := by
      ext i; exact Fin.elim0 i
    simp [hemp]

/-- **Theorem `thm:series-parallel` (optimality on `SPTree`)**: `spAllocation T k` is optimal for
every `s,t`-series-parallel decomposition tree `T` and every `k : ℕ`. -/
theorem spAllocation_isOptimal (T : SPTree) (k : ℕ) : IsOptimal T.toDigraph (spAllocation T k) :=
  (spAllocation_isGood T k).isOptimal

/-- **Theorem `thm:series-parallel` (arbitrary carrier)**: every `s,t`-series-parallel digraph
admits a good (hence optimal) allocation for every number `k` of agents. -/
theorem isSTSeriesParallel_exists_good_allocation {V : Type*} [Fintype V]
    {G : Digraph V} {s t : V} (hSP : IsSTSeriesParallel G s t) (k : ℕ) :
    ∃ π : Allocation V (Fin k), IsGood G π ∧ IsOptimal G π := by
  obtain ⟨T, e, -, -, hadj⟩ := isSTSeriesParallel_iff.mp hSP
  let π : Allocation V (Fin k) :=
    Allocation.ofLabeling fun v => spLabel T k (e.symm v)
  have hrtg : ∀ a b : V, ReflTransGen G.Adj a b ↔
      ReflTransGen T.toDigraph.Adj (e.symm a) (e.symm b) := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ ebc ih =>
        exact ReflTransGen.tail ih ((hadj (e.symm _) (e.symm _)).mp (by simpa using ebc))
    · intro h
      have h' : ∀ x y : Fin T.numVerts, ReflTransGen T.toDigraph.Adj x y →
          ReflTransGen G.Adj (e x) (e y) := by
        intro x y hxy
        induction hxy with
        | refl => exact ReflTransGen.refl
        | tail _ eyz ih => exact ReflTransGen.tail ih ((hadj _ _).mpr eyz)
      simpa using h' (e.symm a) (e.symm b) h
  have hgood : IsGood G π := by
    rw [isGood_iff_card_dominatingAgents]
    intro v
    have hdom_eq : dominatingAgents G π v =
        dominatingAgents T.toDigraph (spAllocation T k) (e.symm v) := by
      ext i
      simp only [mem_dominatingAgents, agentDominates_iff_predClosed, mem_predClosed,
        π, spAllocation, Allocation.toLabeling_ofLabeling]
      constructor
      · rintro ⟨w, hw, hlw⟩
        exact ⟨e.symm w, (hrtg w v).mp hw, hlw⟩
      · rintro ⟨u, hu, hlu⟩
        exact ⟨e u, (hrtg (e u) v).mpr (by simpa using hu), by simpa using hlu⟩
    have hpred_card : (predClosed G v).card = (predClosed T.toDigraph (e.symm v)).card := by
      symm
      refine Finset.card_nbij e (fun u hu => ?_) (fun _ _ _ _ h => e.injective h) ?_
      · rw [Finset.mem_coe, mem_predClosed, hrtg]
        simpa using (mem_predClosed T.toDigraph).mp (Finset.mem_coe.mp hu)
      · intro w hw
        exact ⟨e.symm w, Finset.mem_coe.mpr ((mem_predClosed T.toDigraph).mpr
          ((hrtg w v).mp ((mem_predClosed G).mp (Finset.mem_coe.mp hw)))), e.apply_symm_apply w⟩
    rw [hdom_eq, hpred_card]
    exact (isGood_iff_card_dominatingAgents.mp (spAllocation_isGood T k)) (e.symm v)
  exact ⟨π, hgood, hgood.isOptimal⟩

/-! ### Non-degenerate nested series-parallel witness -/

/-- Non-degenerate 5-vertex `s,t`-series-parallel graph `P₂ ∥ (P₂ ∥ P₂)` (three internally
vertex-disjoint `s-t` paths of length 2): witnesses Theorem 14 (and the `s,t`-series-parallel
side of the incomparability remark on `main.tex` line 1232). -/
def threePathsSP : SPTree :=
  .parallel (.series .edge .edge) (.parallel (.series .edge .edge) (.series .edge .edge))

theorem threePathsSP_witness :
    threePathsSP.numVerts = 5 ∧
    IsSTSeriesParallel threePathsSP.toDigraph threePathsSP.source threePathsSP.sink ∧
    IsGood threePathsSP.toDigraph (spAllocation threePathsSP 5) ∧
    IsOptimal threePathsSP.toDigraph (spAllocation threePathsSP 5) ∧
    totalDissatisfaction threePathsSP.toDigraph (spAllocation threePathsSP 5) = 13 := by
  have hgood := spAllocation_isGood threePathsSP 5
  have hopt := spAllocation_isOptimal threePathsSP 5
  refine ⟨rfl, threePathsSP.isSTSeriesParallel_toDigraph, hgood, hopt, ?_⟩
  rw [(totalDissatisfaction_eq_lowerBound_iff_isGood _ _).mpr hgood]
  have hcard0 : (predClosed threePathsSP.toDigraph threePathsSP.source).card = 1 := by
    rw [SPTree.predClosed_source, Finset.card_singleton]
  have hcard4 : (predClosed threePathsSP.toDigraph threePathsSP.sink).card = 5 := by
    rw [SPTree.predClosed_sink, Finset.card_univ, Fintype.card_fin]; rfl
  have hP2 : ∀ a b : Fin (SPTree.series .edge .edge).numVerts,
      (SPTree.series .edge .edge).toDigraph.Adj a b →
        (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) := by
    intro a b hab
    rcases (SPTree.series_adj_iff .edge .edge a b).mp hab with
      ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
    · rw [SPTree.edge_adj_iff] at h
      left; simp [SPTree.seriesLeft_val, h.1, h.2]
    · rw [SPTree.edge_adj_iff] at h
      right; simp [SPTree.seriesRight_val, SPTree.numVerts_edge, h.1, h.2]
  have hno : ∀ a b : Fin threePathsSP.numVerts, threePathsSP.toDigraph.Adj a b →
      (b.val = 1 ∨ b.val = 2 ∨ b.val = 3) → a.val = 0 := by
    intro a b hab hb
    rcases (SPTree.parallel_adj_iff _ _ a b).mp hab with
      ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩
    · rcases hP2 u v h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        simp [SPTree.parLeft_val, SPTree.numVerts_series, SPTree.numVerts_parallel,
          SPTree.numVerts_edge, hu, hv] at hb ⊢
    · rcases (SPTree.parallel_adj_iff _ _ u v).mp h with
        ⟨u', v', rfl, rfl, h'⟩ | ⟨u', v', rfl, rfl, h'⟩
      · rcases hP2 u' v' h' with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [SPTree.parLeft_val, SPTree.parRight_val, SPTree.numVerts_series,
            SPTree.numVerts_parallel, SPTree.numVerts_edge, hu, hv] at hb ⊢
      · rcases hP2 u' v' h' with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          simp [SPTree.parRight_val, SPTree.numVerts_series, SPTree.numVerts_parallel,
            SPTree.numVerts_edge, hu, hv] at hb ⊢
  have hmid : ∀ v : Fin threePathsSP.numVerts, v.val = 1 ∨ v.val = 2 ∨ v.val = 3 →
      (predClosed threePathsSP.toDigraph v).card = 2 := by
    intro v hv
    have hp : predClosed threePathsSP.toDigraph v = {threePathsSP.source, v} := by
      ext x
      simp only [mem_predClosed, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
        · exact Or.inr rfl
        · left
          cases ht with
          | single hav => exact Fin.ext (hno x v hav hv)
          | @tail a _ hxa hav =>
            have ha0 : a.val = 0 := hno a v hav hv
            have := SPTree.transGen_lt hxa
            omega
      · rintro (rfl | rfl)
        · exact SPTree.source_dominates threePathsSP v
        · exact ReflTransGen.refl
    have hne : threePathsSP.source ≠ v := by
      intro h; have := congrArg Fin.val h; rw [SPTree.source_val] at this; omega
    rw [hp, Finset.card_pair hne]
  rw [lowerBound_eq_sum]
  simp only [Fintype.card_fin]
  have hsum : (∑ v : Fin threePathsSP.numVerts,
      (5 - (predClosed threePathsSP.toDigraph v).card)) =
      (5 - (predClosed threePathsSP.toDigraph threePathsSP.source).card) +
      (5 - (predClosed threePathsSP.toDigraph ⟨1, by decide⟩).card) +
      (5 - (predClosed threePathsSP.toDigraph ⟨2, by decide⟩).card) +
      (5 - (predClosed threePathsSP.toDigraph ⟨3, by decide⟩).card) +
      (5 - (predClosed threePathsSP.toDigraph threePathsSP.sink).card) := by
    have huniv : (Finset.univ : Finset (Fin threePathsSP.numVerts)) =
        {threePathsSP.source, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
          threePathsSP.sink} := by
      ext x; fin_cases x <;> decide
    rw [huniv]
    have h01 : threePathsSP.source ≠ (⟨1, by decide⟩ : Fin threePathsSP.numVerts) := by decide
    have h02 : threePathsSP.source ≠ (⟨2, by decide⟩ : Fin threePathsSP.numVerts) := by decide
    have h03 : threePathsSP.source ≠ (⟨3, by decide⟩ : Fin threePathsSP.numVerts) := by decide
    have h04 : threePathsSP.source ≠ threePathsSP.sink := by decide
    have h12 : (⟨1, by decide⟩ : Fin threePathsSP.numVerts) ≠ ⟨2, by decide⟩ := by decide
    have h13 : (⟨1, by decide⟩ : Fin threePathsSP.numVerts) ≠ ⟨3, by decide⟩ := by decide
    have h14 : (⟨1, by decide⟩ : Fin threePathsSP.numVerts) ≠ threePathsSP.sink := by decide
    have h23 : (⟨2, by decide⟩ : Fin threePathsSP.numVerts) ≠ ⟨3, by decide⟩ := by decide
    have h24 : (⟨2, by decide⟩ : Fin threePathsSP.numVerts) ≠ threePathsSP.sink := by decide
    have h34 : (⟨3, by decide⟩ : Fin threePathsSP.numVerts) ≠ threePathsSP.sink := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
    omega
  rw [hsum, hcard0, hmid ⟨1, by decide⟩ (Or.inl rfl),
    hmid ⟨2, by decide⟩ (Or.inr (Or.inl rfl)),
    hmid ⟨3, by decide⟩ (Or.inr (Or.inr rfl)), hcard4]

end

end Papers.arxiv_2402_00921
