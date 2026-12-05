module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01246.CachingModel
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GreedyDual-Size (GDS): Invariants (Proposition 1) and `k`-Competitiveness

This module formalizes the standard GreedyDual-Size (GDS) algorithm of Cao and Irani (1997)
(the intended algorithm behind Algorithm 1 in `main.tex`, Section 2,
lines 189–234 and 444–484, `arXiv:2411.01246`; see `SourceNotes.lean` for the literal Algorithm 1
pseudocode transcription discrepancies), proves Proposition 1 (`main.tex:210-216`) for arbitrary
minimum-priority tie-breaking, proves `k`-competitiveness of GDS unconditionally under standard
Lean axioms via the Young / Cao–Irani potential function, and instantiates
`Cslib.DataStructure.Online.DetStrategy` for integer-weighted caching.

## Main definitions

* `Papers.arxiv_2411_01246.GdsState`: cache set, global inflation parameter `L`, priority map
  `H`, last-request timestamps, and logical clock.
* `Papers.arxiv_2411_01246.GdsInv`: Proposition 1 invariant together with capacity and timestamp
  invariants.
* `Papers.arxiv_2411_01246.MinSelector` and `lruMinSelector`: arbitrary minimum-`H` tie-breaking
  and deterministic LRU tie-breaking via lexicographic `(H q, lastUsed q)`.
* `Papers.arxiv_2411_01246.gdsStep`, `gdsRun`, `gdsStates`, `gdsCost`: GDS transition, run,
  observable cache trajectory, and total miss cost.
* `Papers.arxiv_2411_01246.gdsPotential`: Young / Cao–Irani potential function
  `κ * B + (κ - 1) * A`.
* `Papers.arxiv_2411_01246.gdsDetStrategy`: `Cslib.DataStructure.Online.DetStrategy` realization
  of GDS for `weightedCachingProblem`.

## Main results

* `Papers.arxiv_2411_01246.gdsStep_level_mono` and `gdsRun_level_mono`: Proposition 1, part 1
  (`L` is non-decreasing in time, `main.tex:213`).
* `Papers.arxiv_2411_01246.gdsStep_inv` and `gdsRun_inv`: Proposition 1, part 2
  (`L ≤ H(p) ≤ L + cost(p) / size(p)` for all `p ∈ M`, `main.tex:214`).
* `Papers.arxiv_2411_01246.gds_competitive_general`, `gds_competitive`, and
  `gds_competitive_opt`: `k`-competitiveness of GDS under any minimum-priority tie-breaking rule
  (Cao–Irani 1997, cited at `main.tex:444-445, 477-478`).
* `Papers.arxiv_2411_01246.gdsDetStrategy_isCompetitiveFrom_empty`: `IsCompetitiveFrom ∅ k 0`
  in `Cslib.DataStructure.Online`.
-/

public section

namespace Papers.arxiv_2411_01246

open Cslib.DataStructure.Online

universe u

/-! ### GDS state, invariants, and tie-breaking selectors -/

/-- State maintained by GreedyDual-Size (GDS): resident cache `cache`, global inflation offset
`level` (`L`), priority map `prio` (`H`), last-access timestamps `lastUsed`, and request counter
`clock`. -/
@[ext]
structure GdsState (α : Type u) where
  /-- Currently cached key-value pairs (`M`). -/
  cache : Finset α
  /-- Global non-decreasing inflation parameter (`L`). -/
  level : ℝ
  /-- Priority `H(q)` of each key-value pair. -/
  prio : α → ℝ
  /-- Last-request timestamp of each key-value pair (used for LRU tie-breaking). -/
  lastUsed : α → ℕ
  /-- Number of requests processed so far. -/
  clock : ℕ

/-- Initial empty GDS state (`M = ∅`, `L = 0`). -/
@[expose, simps]
def GdsState.init (α : Type u) : GdsState α where
  cache := ∅
  level := 0
  prio := fun _ ↦ 0
  lastUsed := fun _ ↦ 0
  clock := 0

/-- Representation and Proposition 1 invariant for GDS under cache capacity `C`. -/
structure GdsInv {α : Type u} (size cost : α → ℝ) (C : ℝ) (s : GdsState α) : Prop where
  /-- The inflation offset `L` is nonnegative. -/
  level_nonneg : 0 ≤ s.level
  /-- The cache respects total memory capacity `C`. -/
  cache_valid : usedSize size s.cache ≤ C
  /-- Proposition 1(2): every resident item satisfies `L ≤ H(q) ≤ L + cost(q) / size(q)`. -/
  prio_bounds : ∀ q ∈ s.cache, s.level ≤ s.prio q ∧ s.prio q ≤ s.level + cost q / size q
  /-- Every resident item's last-access timestamp strictly precedes `clock`. -/
  lastUsed_lt_clock : ∀ q ∈ s.cache, s.lastUsed q < s.clock
  /-- Distinct resident items have distinct last-access timestamps. -/
  lastUsed_injOn : Set.InjOn s.lastUsed (s.cache : Set α)

/-- The initial empty state satisfies `GdsInv` whenever `0 ≤ C`. -/
theorem gdsInv_init {α : Type u} {size cost : α → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    GdsInv size cost C (GdsState.init α) where
  level_nonneg := le_refl 0
  cache_valid := by simpa only [GdsState.init, usedSize_empty] using hC
  prio_bounds := fun _ h ↦ absurd h (Finset.notMem_empty _)
  lastUsed_lt_clock := fun _ h ↦ absurd h (Finset.notMem_empty _)
  lastUsed_injOn := by simp only [GdsState.init, Finset.coe_empty, Set.injOn_empty]

/-- An arbitrary tie-breaking rule selecting an element of a nonempty cache `M` that achieves
the minimum priority `H`. -/
structure MinSelector (α : Type u) where
  /-- Selects a candidate item for eviction from a nonempty cache `M`. -/
  choose : (M : Finset α) → M.Nonempty → (α → ℝ) → (α → ℕ) → α
  /-- The selected item belongs to `M`. -/
  choose_mem : ∀ (M : Finset α) (hM : M.Nonempty) (H : α → ℝ) (t : α → ℕ), choose M hM H t ∈ M
  /-- The selected item achieves minimum priority `H` in `M`. -/
  choose_min : ∀ (M : Finset α) (hM : M.Nonempty) (H : α → ℝ) (t : α → ℕ),
    ∀ q ∈ M, H (choose M hM H t) ≤ H q

/-- Deterministic LRU tie-breaking selector: picks a resident item minimizing the lexicographic
pair `(H q, t q)` (`main.tex:301-303`). When `t` is injective on `M`, this minimizer is unique. -/
noncomputable def lruMinSelector (α : Type u) : MinSelector α where
  choose M hM H t := (M.exists_min_image (fun q ↦ toLex (H q, t q)) hM).choose
  choose_mem M hM H t := (M.exists_min_image (fun q ↦ toLex (H q, t q)) hM).choose_spec.1
  choose_min M hM H t q hq := by
    have hlex := (M.exists_min_image (fun q ↦ toLex (H q, t q)) hM).choose_spec.2 q hq
    rw [Prod.Lex.le_iff] at hlex
    rcases hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- `lruMinSelector` minimizes the lexicographic `(H q, t q)` key over `M`. -/
theorem lruMinSelector_le_lex {α : Type u} (M : Finset α) (hM : M.Nonempty)
    (H : α → ℝ) (t : α → ℕ) {q : α} (hq : q ∈ M) :
    toLex (H ((lruMinSelector α).choose M hM H t), t ((lruMinSelector α).choose M hM H t)) ≤
      toLex (H q, t q) :=
  (M.exists_min_image (fun x ↦ toLex (H x, t x)) hM).choose_spec.2 q hq

/-- Uniqueness of the LRU-tie-broken minimizer when timestamps `t` are injective on `M`. -/
theorem lruMinSelector_eq_of_isMin {α : Type u} {M : Finset α} (hM : M.Nonempty)
    {H : α → ℝ} {t : α → ℕ} (hinj : Set.InjOn t (M : Set α)) {q : α} (hq : q ∈ M)
    (hmin : ∀ x ∈ M, toLex (H q, t q) ≤ toLex (H x, t x)) :
    (lruMinSelector α).choose M hM H t = q := by
  set c := (lruMinSelector α).choose M hM H t
  have hc_mem : c ∈ M := (lruMinSelector α).choose_mem M hM H t
  have h1 : toLex (H c, t c) ≤ toLex (H q, t q) := lruMinSelector_le_lex M hM H t hq
  have h2 : toLex (H q, t q) ≤ toLex (H c, t c) := hmin c hc_mem
  have heq : toLex (H c, t c) = toLex (H q, t q) := le_antisymm h1 h2
  have ht : t c = t q := congrArg (fun z ↦ (ofLex z).2) heq
  exact hinj hc_mem hq ht

/-! ### Standard GDS transitions -/

section GdsAlgorithm

variable {α : Type u} [DecidableEq α]

/-- GDS eviction loop: while there is not enough room for `p`, set `L ← H(q)` for a minimum-`H`
item `q ∈ M` and evict `q` from `M` (Cao–Irani 1997). Terminates by strict decrease of `M.card`. -/
noncomputable def gdsEvictLoop (size : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (M : Finset α) (L : ℝ) (H : α → ℝ) (t : α → ℕ) (p : α) : Finset α × ℝ :=
  let _ : Decidable (usedSize size M + size p ≤ C) := Classical.propDecidable _
  if usedSize size M + size p ≤ C then
    (M, L)
  else if hne : M.Nonempty then
    let q := sel.choose M hne H t
    gdsEvictLoop size C sel (M.erase q) (H q) H t p
  else
    (M, L)
termination_by M.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (sel.choose_mem M hne H t)

/-- Unfolding `gdsEvictLoop` when `p` already fits in cache `M`. -/
theorem gdsEvictLoop_of_le {size : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hroom : usedSize size M + size p ≤ C) :
    gdsEvictLoop size C sel M L H t p = (M, L) := by
  rw [gdsEvictLoop]
  simp only [hroom, ↓reduceIte]

/-- Unfolding `gdsEvictLoop` when `p` does not fit and `M` is nonempty. -/
theorem gdsEvictLoop_of_gt {size : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hgt : C < usedSize size M + size p) (hne : M.Nonempty) :
    gdsEvictLoop size C sel M L H t p =
      gdsEvictLoop size C sel (M.erase (sel.choose M hne H t))
        (H (sel.choose M hne H t)) H t p := by
  rw [gdsEvictLoop]
  have hnot : ¬ usedSize size M + size p ≤ C := not_le_of_gt hgt
  simp only [hnot, ↓reduceIte, hne, ↓reduceDIte]

/-- `gdsEvictLoop` only removes elements from `M`. -/
theorem gdsEvictLoop_subset {size : α → ℝ} {C : ℝ} {sel : MinSelector α}
    (M : Finset α) (L : ℝ) (H : α → ℝ) (t : α → ℕ) (p : α) :
    (gdsEvictLoop size C sel M L H t p).1 ⊆ M := by
  induction hn : M.card using Nat.strong_induction_on generalizing M L with
  | ind n ih =>
    by_cases hroom : usedSize size M + size p ≤ C
    · rw [gdsEvictLoop_of_le hroom]
    · by_cases hne : M.Nonempty
      · rw [gdsEvictLoop_of_gt (lt_of_not_ge hroom) hne]
        set q := sel.choose M hne H t
        have hq := sel.choose_mem M hne H t
        exact (ih (M.erase q).card (hn ▸ Finset.card_erase_lt_of_mem hq)
          (M.erase q) (H q) rfl).trans (Finset.erase_subset q M)
      · rw [gdsEvictLoop]
        simp only [hroom, ↓reduceIte, hne, ↓reduceDIte, Finset.Subset.refl]

/-- Single-request transition of standard GreedyDual-Size (Cao–Irani 1997). -/
noncomputable def gdsStep (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (p : α) : GdsState α :=
  if p ∈ s.cache then
    { cache := s.cache
      level := s.level
      prio := Function.update s.prio p (s.level + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }
  else
    let res := gdsEvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    { cache := insert p res.1
      level := res.2
      prio := Function.update s.prio p (res.2 + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }

/-- Run GDS across a sequence of requests starting from state `s`. -/
noncomputable def gdsRun (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → GdsState α
  | [] => s
  | p :: ps => gdsRun size cost C sel (gdsStep size cost C sel s p) ps

/-- Observable cache trajectory emitted by GDS starting from state `s`. -/
noncomputable def gdsStates (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → List (Finset α)
  | [] => []
  | p :: ps =>
    let s' := gdsStep size cost C sel s p
    s'.cache :: gdsStates size cost C sel s' ps

/-- Total miss cost incurred by GDS starting from state `s` on request sequence `reqs`. -/
noncomputable def gdsCost (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (reqs : List α) : ℝ :=
  scheduleCost cost s.cache reqs (gdsStates size cost C sel s reqs)

@[simp]
theorem gdsRun_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    gdsRun size cost C sel s [] = s := by
  rw [gdsRun]

@[simp]
theorem gdsRun_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    gdsRun size cost C sel s (p :: ps) =
      gdsRun size cost C sel (gdsStep size cost C sel s p) ps := by
  rw [gdsRun]

@[simp]
theorem gdsStates_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    gdsStates size cost C sel s [] = [] := by
  rw [gdsStates]

@[simp]
theorem gdsStates_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    gdsStates size cost C sel s (p :: ps) =
      (gdsStep size cost C sel s p).cache ::
        gdsStates size cost C sel (gdsStep size cost C sel s p) ps := by
  rw [gdsStates]

@[simp]
theorem gdsCost_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    gdsCost size cost C sel s [] = 0 := by
  rw [gdsCost, gdsStates_nil, scheduleCost_nil]

@[simp]
theorem gdsCost_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    gdsCost size cost C sel s (p :: ps) =
      stepCost cost s.cache p +
        gdsCost size cost C sel (gdsStep size cost C sel s p) ps := by
  rw [gdsCost, gdsStates_cons, scheduleCost_cons, gdsCost]

theorem gdsRun_append (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (reqs₁ reqs₂ : List α) :
    gdsRun size cost C sel s (reqs₁ ++ reqs₂) =
      gdsRun size cost C sel (gdsRun size cost C sel s reqs₁) reqs₂ := by
  induction reqs₁ generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (gdsStep size cost C sel s p)

theorem gdsStep_of_mem {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {s : GdsState α} {p : α} (hp : p ∈ s.cache) :
    gdsStep size cost C sel s p =
      { cache := s.cache
        level := s.level
        prio := Function.update s.prio p (s.level + cost p / size p)
        lastUsed := Function.update s.lastUsed p s.clock
        clock := s.clock + 1 } := by
  simp only [gdsStep, hp, ↓reduceIte]

theorem gdsStep_of_notMem {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {s : GdsState α} {p : α} (hp : p ∉ s.cache) :
    gdsStep size cost C sel s p =
      let res := gdsEvictLoop size C sel s.cache s.level s.prio s.lastUsed p
      { cache := insert p res.1
        level := res.2
        prio := Function.update s.prio p (res.2 + cost p / size p)
        lastUsed := Function.update s.lastUsed p s.clock
        clock := s.clock + 1 } := by
  simp only [gdsStep, hp, ↓reduceIte]

/-! ### Proposition 1 (`main.tex:210-216`) for standard GDS -/

/-- Eviction-loop invariant preservation: `gdsEvictLoop` produces a subset of `M`, never decreases
`L`, frees enough space for `p`, and preserves `L' ≤ H(q) ≤ L' + cost(q) / size(q)`. -/
theorem gdsEvictLoop_spec {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hp_fit : size p ≤ C)
    (hbounds : ∀ q ∈ M, L ≤ H q ∧ H q ≤ L + cost q / size q) :
    let res := gdsEvictLoop size C sel M L H t p
    res.1 ⊆ M ∧ L ≤ res.2 ∧ usedSize size res.1 + size p ≤ C ∧
      ∀ q ∈ res.1, res.2 ≤ H q ∧ H q ≤ res.2 + cost q / size q := by
  induction hn : M.card using Nat.strong_induction_on generalizing M L with
  | ind n ih =>
    by_cases hroom : usedSize size M + size p ≤ C
    · rw [gdsEvictLoop_of_le hroom]
      exact ⟨Finset.Subset.refl M, le_refl L, hroom, hbounds⟩
    · have hgt : C < usedSize size M + size p := lt_of_not_ge hroom
      have hne : M.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp only [usedSize_empty, zero_add] at hgt
        linarith
      rw [gdsEvictLoop_of_gt hgt hne]
      set q := sel.choose M hne H t
      have hq_mem : q ∈ M := sel.choose_mem M hne H t
      have hL_le : L ≤ H q := (hbounds q hq_mem).1
      have hbounds' : ∀ x ∈ M.erase q, H q ≤ H x ∧ H x ≤ H q + cost x / size x := by
        intro x hx
        have hxM : x ∈ M := Finset.mem_of_mem_erase hx
        refine ⟨sel.choose_min M hne H t x hxM, ?_⟩
        have hhi := (hbounds x hxM).2
        linarith
      have hcard : (M.erase q).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hq_mem
      obtain ⟨hsub, hL2, hroom2, hb2⟩ := ih (M.erase q).card hcard hbounds' rfl
      exact ⟨hsub.trans (Finset.erase_subset q M), le_trans hL_le hL2, hroom2, hb2⟩

/-- **Proposition 1, part 1** (`main.tex:213`, single step): `L` is non-decreasing. -/
theorem gdsStep_level_mono {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {s : GdsState α} {p : α}
    (hp_fit : size p ≤ C) (hs : GdsInv size cost C s) :
    s.level ≤ (gdsStep size cost C sel s p).level := by
  by_cases hp : p ∈ s.cache
  · rw [gdsStep_of_mem hp]
  · rw [gdsStep_of_notMem hp]
    exact (gdsEvictLoop_spec hp_fit hs.prio_bounds).2.1

/-- **Proposition 1, part 2** (`main.tex:214`, plus capacity and timestamp invariants):
`gdsStep` preserves `GdsInv` and emits a `ValidStep`. -/
theorem gdsStep_inv_and_valid {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {s : GdsState α} {p : α}
    (hsize_pos : 0 < size p) (hcost_nonneg : 0 ≤ cost p) (hp_fit : size p ≤ C)
    (hs : GdsInv size cost C s) :
    GdsInv size cost C (gdsStep size cost C sel s p) ∧
      ValidStep size C s.cache p (gdsStep size cost C sel s p).cache := by
  have hratio_nonneg : 0 ≤ cost p / size p := div_nonneg hcost_nonneg (le_of_lt hsize_pos)
  by_cases hp : p ∈ s.cache
  · rw [gdsStep_of_mem hp]
    refine ⟨⟨hs.level_nonneg, hs.cache_valid, ?_, ?_, ?_⟩,
      hs.cache_valid, hs.cache_valid, hp, Finset.subset_insert p s.cache⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact ⟨by linarith, le_refl _⟩
      · simp only [Function.update_of_ne hqp]
        exact hs.prio_bounds q hq
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Nat.lt_succ_self]
      · simp only [Function.update_of_ne hqp]
        exact Nat.lt_succ_of_lt (hs.lastUsed_lt_clock q hq)
    · intro x hx y hy hxy
      by_cases hxp : x = p <;> by_cases hyp : y = p
      · exact hxp.trans hyp.symm
      · subst hxp
        simp only [Function.update_self, Function.update_of_ne hyp] at hxy
        exact absurd hxy (ne_of_gt (hs.lastUsed_lt_clock y hy))
      · subst hyp
        simp only [Function.update_of_ne hxp, Function.update_self] at hxy
        exact absurd hxy (ne_of_lt (hs.lastUsed_lt_clock x hx))
      · simp only [Function.update_of_ne hxp, Function.update_of_ne hyp] at hxy
        exact hs.lastUsed_injOn hx hy hxy
  · rw [gdsStep_of_notMem hp]
    have hloop := gdsEvictLoop_spec (sel := sel) (t := s.lastUsed) hp_fit hs.prio_bounds
    set res := gdsEvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    obtain ⟨hsub, hL_mono, hroom, hprio⟩ := hloop
    have hp_not_res : p ∉ res.1 := fun h ↦ hp (hsub h)
    have hcap' : usedSize size (insert p res.1) ≤ C := by
      rw [usedSize_insert_of_notMem hp_not_res]
      linarith
    refine ⟨⟨le_trans hs.level_nonneg hL_mono, hcap', ?_, ?_, ?_⟩,
      hs.cache_valid, hcap', Finset.mem_insert_self p res.1,
      Finset.insert_subset_insert p hsub⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact ⟨by linarith, le_refl _⟩
      · have hq_res : q ∈ res.1 := Finset.mem_of_mem_insert_of_ne hq hqp
        simp only [Function.update_of_ne hqp]
        exact hprio q hq_res
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Nat.lt_succ_self]
      · have hq_res : q ∈ res.1 := Finset.mem_of_mem_insert_of_ne hq hqp
        simp only [Function.update_of_ne hqp]
        exact Nat.lt_succ_of_lt (hs.lastUsed_lt_clock q (hsub hq_res))
    · intro x hx y hy hxy
      by_cases hxp : x = p <;> by_cases hyp : y = p
      · exact hxp.trans hyp.symm
      · subst hxp
        have hy_res : y ∈ res.1 := Finset.mem_of_mem_insert_of_ne hy hyp
        simp only [Function.update_self, Function.update_of_ne hyp] at hxy
        exact absurd hxy (ne_of_gt (hs.lastUsed_lt_clock y (hsub hy_res)))
      · subst hyp
        have hx_res : x ∈ res.1 := Finset.mem_of_mem_insert_of_ne hx hxp
        simp only [Function.update_of_ne hxp, Function.update_self] at hxy
        exact absurd hxy (ne_of_lt (hs.lastUsed_lt_clock x (hsub hx_res)))
      · have hx_res : x ∈ res.1 := Finset.mem_of_mem_insert_of_ne hx hxp
        have hy_res : y ∈ res.1 := Finset.mem_of_mem_insert_of_ne hy hyp
        simp only [Function.update_of_ne hxp, Function.update_of_ne hyp] at hxy
        exact hs.lastUsed_injOn (hsub hx_res) (hsub hy_res) hxy

/-- **Proposition 1** (`main.tex:210-216`, multi-step): across any request sequence `reqs`,
`L` is non-decreasing, `GdsInv` is preserved (in particular `L ≤ H(q) ≤ L + cost(q)/size(q)`
for every resident `q`), and GDS emits a `ValidSchedule`. -/
theorem gdsRun_prop1 {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    (hsize_pos : ∀ q, 0 < size q) (hcost_nonneg : ∀ q, 0 ≤ cost q)
    (hfit : ∀ q, size q ≤ C) {s : GdsState α} (hs : GdsInv size cost C s)
    (reqs : List α) :
    s.level ≤ (gdsRun size cost C sel s reqs).level ∧
      GdsInv size cost C (gdsRun size cost C sel s reqs) ∧
      ValidSchedule size C s.cache reqs (gdsStates size cost C sel s reqs) := by
  induction reqs generalizing s with
  | nil => exact ⟨le_refl s.level, hs, trivial⟩
  | cons p ps ih =>
    have hstep_mono := gdsStep_level_mono (sel := sel) (hfit p) hs
    obtain ⟨hs', hvalid⟩ := gdsStep_inv_and_valid (sel := sel)
      (hsize_pos p) (hcost_nonneg p) (hfit p) hs
    obtain ⟨hmono_rest, hinv_rest, hsched_rest⟩ := ih hs'
    exact ⟨le_trans hstep_mono hmono_rest, hinv_rest, hvalid, hsched_rest⟩

/-! ### Potential function and `k`-competitiveness of GDS (Cao–Irani 1997) -/

omit [DecidableEq α] in
/-- Remaining weighted credit `A = ∑_{q ∈ M} size(q) * (H(q) - L)` held in GDS's cache. -/
noncomputable def gdsCredit (size : α → ℝ) (M : Finset α) (L : ℝ) (H : α → ℝ) : ℝ :=
  ∑ q ∈ M, size q * (H q - L)

/-- Offline deficit `B = ∑_{q ∈ O} (cost(q) - 1_{q ∈ M} * size(q) * (H(q) - L))`. -/
noncomputable def gdsDeficit (size cost : α → ℝ) (M : Finset α) (L : ℝ) (H : α → ℝ)
    (O : Finset α) : ℝ :=
  ∑ q ∈ O, if q ∈ M then cost q - size q * (H q - L) else cost q

/-- Young / Cao–Irani potential function `Φ = κ * B + (κ - 1) * A`. -/
noncomputable def gdsPotential (κ : ℝ) (size cost : α → ℝ) (M : Finset α) (L : ℝ) (H : α → ℝ)
    (O : Finset α) : ℝ :=
  κ * gdsDeficit size cost M L H O + (κ - 1) * gdsCredit size M L H

omit [DecidableEq α] in
@[simp]
theorem gdsCredit_empty (size : α → ℝ) (L : ℝ) (H : α → ℝ) :
    gdsCredit size ∅ L H = 0 :=
  Finset.sum_empty

@[simp]
theorem gdsDeficit_empty_right (size cost : α → ℝ) (M : Finset α) (L : ℝ) (H : α → ℝ) :
    gdsDeficit size cost M L H ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem gdsPotential_empty (κ : ℝ) (size cost : α → ℝ) (L : ℝ) (H : α → ℝ) :
    gdsPotential κ size cost ∅ L H ∅ = 0 := by
  simp only [gdsPotential, gdsDeficit_empty_right, gdsCredit_empty, mul_zero, add_zero]

omit [DecidableEq α] in
theorem gdsCredit_nonneg {size : α → ℝ} {M : Finset α} {L : ℝ} {H : α → ℝ}
    (hsize : ∀ q, 0 ≤ size q) (hlo : ∀ q ∈ M, L ≤ H q) :
    0 ≤ gdsCredit size M L H := by
  apply Finset.sum_nonneg
  intro q hq
  exact mul_nonneg (hsize q) (sub_nonneg.2 (hlo q hq))

theorem gdsDeficit_nonneg {size cost : α → ℝ} {M O : Finset α} {L : ℝ} {H : α → ℝ}
    (hsize : ∀ q, 0 < size q) (hcost : ∀ q, 0 ≤ cost q)
    (hhi : ∀ q ∈ M, H q ≤ L + cost q / size q) :
    0 ≤ gdsDeficit size cost M L H O := by
  apply Finset.sum_nonneg
  intro q _
  by_cases hq : q ∈ M
  · simp only [hq, ↓reduceIte]
    have h1 : H q - L ≤ cost q / size q := by linarith [hhi q hq]
    have h2 : size q * (H q - L) ≤ size q * (cost q / size q) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (hsize q))
    rw [mul_div_cancel₀ _ (ne_of_gt (hsize q))] at h2
    linarith
  · simp only [hq, ↓reduceIte, hcost q]

theorem gdsPotential_nonneg {κ : ℝ} {size cost : α → ℝ} {M O : Finset α} {L : ℝ} {H : α → ℝ}
    (hκ : 1 ≤ κ) (hsize : ∀ q, 0 < size q) (hcost : ∀ q, 0 ≤ cost q)
    (hbounds : ∀ q ∈ M, L ≤ H q ∧ H q ≤ L + cost q / size q) :
    0 ≤ gdsPotential κ size cost M L H O := by
  unfold gdsPotential
  have hA := gdsCredit_nonneg (fun q ↦ le_of_lt (hsize q)) (fun q hq ↦ (hbounds q hq).1)
  have hB := gdsDeficit_nonneg (O := O) hsize hcost (fun q hq ↦ (hbounds q hq).2)
  have hκ0 : 0 ≤ κ := by linarith
  have hκ1 : 0 ≤ κ - 1 := by linarith
  exact add_nonneg (mul_nonneg hκ0 hB) (mul_nonneg hκ1 hA)

/-- Step 1 of the potential analysis: OPT's transition `O ↦ O'` increases `gdsPotential` by at
most `κ * stepCost cost O p`. -/
private theorem gdsPotential_offline_step {κ : ℝ} {size cost : α → ℝ} {C : ℝ}
    {M O O' : Finset α} {L : ℝ} {H : α → ℝ} {p : α}
    (hκ : 0 ≤ κ) (hsize : ∀ q, 0 < size q) (hcost : ∀ q, 0 ≤ cost q)
    (hbounds : ∀ q ∈ M, L ≤ H q ∧ H q ≤ L + cost q / size q)
    (hv : ValidStep size C O p O') :
    gdsPotential κ size cost M L H O' ≤
      gdsPotential κ size cost M L H O + κ * stepCost cost O p := by
  set f : α → ℝ := fun q ↦ if q ∈ M then cost q - size q * (H q - L) else cost q
  have hf_nonneg : ∀ q, 0 ≤ f q := by
    intro q
    by_cases hq : q ∈ M
    · simp only [f, hq, ↓reduceIte]
      have h1 : H q - L ≤ cost q / size q := by linarith [(hbounds q hq).2]
      have h2 : size q * (H q - L) ≤ size q * (cost q / size q) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (hsize q))
      rw [mul_div_cancel₀ _ (ne_of_gt (hsize q))] at h2
      linarith
    · simp only [f, hq, ↓reduceIte, hcost q]
  have hf_le : ∀ q, f q ≤ cost q := by
    intro q
    by_cases hq : q ∈ M
    · simp only [f, hq, ↓reduceIte]
      have hnonneg : 0 ≤ size q * (H q - L) :=
        mul_nonneg (le_of_lt (hsize q)) (sub_nonneg.2 (hbounds q hq).1)
      linarith
    · simp only [f, hq, ↓reduceIte, le_refl]
  have hB : gdsDeficit size cost M L H O' ≤ gdsDeficit size cost M L H O + stepCost cost O p := by
    change ∑ q ∈ O', f q ≤ ∑ q ∈ O, f q + stepCost cost O p
    have hsub : O' ⊆ insert p O := hv.2.2.2
    have hle_ins : ∑ q ∈ O', f q ≤ ∑ q ∈ insert p O, f q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hf_nonneg q
    by_cases hp : p ∈ O
    · rw [Finset.insert_eq_of_mem hp] at hle_ins
      rw [stepCost_of_mem hp, add_zero]
      exact hle_ins
    · rw [Finset.sum_insert hp] at hle_ins
      rw [stepCost_of_notMem hp]
      linarith [hf_le p]
  unfold gdsPotential
  nlinarith

/-- Step 2 of the potential analysis: a GDS hit on `p ∈ M ∩ O'` never increases `gdsPotential`. -/
private theorem gdsPotential_hit_step {κ : ℝ} {size cost : α → ℝ}
    {M O' : Finset α} {L : ℝ} {H : α → ℝ} {p : α}
    (hsize_p : 0 < size p) (hpM : p ∈ M) (hpO : p ∈ O')
    (hhi_p : H p ≤ L + cost p / size p) :
    gdsPotential κ size cost M L (Function.update H p (L + cost p / size p)) O' ≤
      gdsPotential κ size cost M L H O' := by
  set H' := Function.update H p (L + cost p / size p)
  set δ := cost p - size p * (H p - L)
  have hδ : 0 ≤ δ := by
    have h1 : H p - L ≤ cost p / size p := by linarith
    have h2 : size p * (H p - L) ≤ size p * (cost p / size p) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hsize_p)
    rw [mul_div_cancel₀ _ (ne_of_gt hsize_p)] at h2
    linarith
  have hA : gdsCredit size M L H' = gdsCredit size M L H + δ := by
    unfold gdsCredit
    rw [← Finset.add_sum_erase M (fun q ↦ size q * (H' q - L)) hpM,
      ← Finset.add_sum_erase M (fun q ↦ size q * (H q - L)) hpM]
    have hrest : ∑ q ∈ M.erase p, size q * (H' q - L) = ∑ q ∈ M.erase p, size q * (H q - L) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [H', Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest]
    have hp_val : size p * (H' p - L) = cost p := by
      simp only [H', Function.update_self, add_sub_cancel_left]
      exact mul_div_cancel₀ (cost p) (ne_of_gt hsize_p)
    rw [hp_val]
    linarith
  have hB : gdsDeficit size cost M L H' O' = gdsDeficit size cost M L H O' - δ := by
    unfold gdsDeficit
    rw [← Finset.add_sum_erase O' (fun q ↦ if q ∈ M then cost q - size q * (H' q - L) else cost q)
        hpO,
      ← Finset.add_sum_erase O' (fun q ↦ if q ∈ M then cost q - size q * (H q - L) else cost q)
        hpO]
    have hrest :
        ∑ q ∈ O'.erase p, (if q ∈ M then cost q - size q * (H' q - L) else cost q) =
          ∑ q ∈ O'.erase p, (if q ∈ M then cost q - size q * (H q - L) else cost q) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [H', Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest]
    have hp_val : size p * (H' p - L) = cost p := by
      simp only [H', Function.update_self, add_sub_cancel_left]
      exact mul_div_cancel₀ (cost p) (ne_of_gt hsize_p)
    simp only [hpM, ↓reduceIte, hp_val]
    linarith
  unfold gdsPotential
  rw [hA, hB]
  linarith

/-- Step 3a of the potential analysis: raising `L` to `L' ≥ L` while `usedSize M + size p > C`
and `p ∈ O' \ M` does not increase `gdsPotential` for `κ = C / s_min`. -/
private theorem gdsPotential_raise_level {C s_min : ℝ} {size cost : α → ℝ}
    {M O' : Finset α} {L L' : ℝ} {H : α → ℝ} {p : α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q)
    (hO_cap : usedSize size O' ≤ C) (hpO : p ∈ O') (hpM : p ∉ M)
    (hgt : C < usedSize size M + size p) (hLL' : L ≤ L') :
    gdsPotential (C / s_min) size cost M L' H O' ≤
      gdsPotential (C / s_min) size cost M L H O' := by
  set κ := C / s_min
  set Δ := L' - L
  have hΔ : 0 ≤ Δ := sub_nonneg.2 hLL'
  have hA : gdsCredit size M L' H = gdsCredit size M L H - Δ * usedSize size M := by
    unfold gdsCredit
    rw [mul_usedSize, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Δ]
    ring
  have hB : gdsDeficit size cost M L' H O' =
      gdsDeficit size cost M L H O' + Δ * usedSize size (M ∩ O') := by
    unfold gdsDeficit
    have hdiff :
        ∑ q ∈ O', (if q ∈ M then cost q - size q * (H q - L') else cost q) -
          ∑ q ∈ O', (if q ∈ M then cost q - size q * (H q - L) else cost q) =
          Δ * usedSize size (M ∩ O') := by
      rw [← Finset.sum_sub_distrib, mul_usedSize, Finset.inter_comm]
      have hterm :
          ∀ q ∈ O',
            (if q ∈ M then cost q - size q * (H q - L') else cost q) -
              (if q ∈ M then cost q - size q * (H q - L) else cost q) =
              if q ∈ M then Δ * size q else 0 := by
        intro q _
        by_cases hq : q ∈ M
        · simp only [hq, ↓reduceIte, Δ]
          ring
        · simp only [hq, ↓reduceIte, sub_self]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      rfl
    linarith
  have hsize_nonneg : ∀ q, 0 ≤ size q := fun q ↦ le_trans (le_of_lt hs_min) (hsize_ge q)
  -- Bound `usedSize (M ∩ O') ≤ C - size p ≤ (κ - 1) * s_min`
  have hp_not_inter : p ∉ M ∩ O' := fun h ↦ hpM (Finset.mem_inter.1 h).1
  have hins_sub : insert p (M ∩ O') ⊆ O' := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hpO
    · exact (Finset.mem_inter.1 hq).2
  have hu_le : usedSize size (M ∩ O') + size p ≤ C := by
    calc
      usedSize size (M ∩ O') + size p = usedSize size (insert p (M ∩ O')) := by
        rw [usedSize_insert_of_notMem hp_not_inter, add_comm]
      _ ≤ usedSize size O' := usedSize_mono hsize_nonneg hins_sub
      _ ≤ C := hO_cap
  -- Since `usedSize M > C - size p ≥ usedSize (M ∩ O')`, `M \ O'` is nonempty,
  -- hence `usedSize (M \ O') ≥ s_min`.
  have hsdiff_pos : 0 < usedSize size (M \ O') := by
    have hsplit := usedSize_sdiff_add_inter size M O'
    linarith
  have hsdiff_ne : (M \ O').Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, usedSize_empty] at hsdiff_pos
    exact lt_irrefl 0 hsdiff_pos
  obtain ⟨q₀, hq₀⟩ := hsdiff_ne
  have hd_ge : s_min ≤ usedSize size (M \ O') :=
    le_trans (hsize_ge q₀) (size_le_usedSize hsize_nonneg hq₀)
  have hκ_ge : 1 ≤ κ := (one_le_div hs_min).2 hC_ge
  have hκ_mul : (κ - 1) * s_min = C - s_min := by
    simp only [κ]
    field_simp [ne_of_gt hs_min]
  have hu_le_κ : usedSize size (M ∩ O') ≤ (κ - 1) * s_min := by
    rw [hκ_mul]
    linarith [hsize_ge p]
  have hcoeff : κ * usedSize size (M ∩ O') - (κ - 1) * usedSize size M ≤ 0 := by
    have hsplit := usedSize_sdiff_add_inter size M O'
    have hmul : (κ - 1) * s_min ≤ (κ - 1) * usedSize size (M \ O') :=
      mul_le_mul_of_nonneg_left hd_ge (by linarith)
    nlinarith
  unfold gdsPotential
  change κ * gdsDeficit size cost M L' H O' + (κ - 1) * gdsCredit size M L' H ≤
    κ * gdsDeficit size cost M L H O' + (κ - 1) * gdsCredit size M L H
  rw [hA, hB]
  nlinarith

/-- Step 3b of the potential analysis: evicting an item `q ∈ M` whose priority equals `L'`
(`H q = L'`) leaves `gdsPotential` completely unchanged. -/
private theorem gdsPotential_erase_zero_credit {κ : ℝ} {size cost : α → ℝ}
    {M O' : Finset α} {L' : ℝ} {H : α → ℝ} {q : α}
    (hqM : q ∈ M) (hHq : H q = L') :
    gdsPotential κ size cost (M.erase q) L' H O' =
      gdsPotential κ size cost M L' H O' := by
  have hA : gdsCredit size (M.erase q) L' H = gdsCredit size M L' H := by
    unfold gdsCredit
    rw [← Finset.add_sum_erase M (fun x ↦ size x * (H x - L')) hqM, hHq, sub_self, mul_zero,
      zero_add]
  have hB : gdsDeficit size cost (M.erase q) L' H O' = gdsDeficit size cost M L' H O' := by
    unfold gdsDeficit
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxq : x = q
    · subst hxq
      simp only [Finset.notMem_erase, ↓reduceIte, hqM, hHq, sub_self, mul_zero, sub_zero]
    · simp only [Finset.mem_erase, hxq, ne_eq, not_false_eq_true, true_and]
  unfold gdsPotential
  rw [hA, hB]

/-- Step 3 (combined): the entire `gdsEvictLoop` does not increase `gdsPotential`. -/
private theorem gdsEvictLoop_potential_le {C s_min : ℝ} {size cost : α → ℝ} {sel : MinSelector α}
    {M O' : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hp_fit : size p ≤ C)
    (hO_cap : usedSize size O' ≤ C) (hpO : p ∈ O') (hpM : p ∉ M)
    (hbounds : ∀ q ∈ M, L ≤ H q ∧ H q ≤ L + cost q / size q) :
    let res := gdsEvictLoop size C sel M L H t p
    gdsPotential (C / s_min) size cost res.1 res.2 H O' ≤
      gdsPotential (C / s_min) size cost M L H O' := by
  induction hn : M.card using Nat.strong_induction_on generalizing M L with
  | ind n ih =>
    by_cases hroom : usedSize size M + size p ≤ C
    · rw [gdsEvictLoop_of_le hroom]
    · have hgt : C < usedSize size M + size p := lt_of_not_ge hroom
      have hne : M.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp only [usedSize_empty, zero_add] at hgt
        linarith
      rw [gdsEvictLoop_of_gt hgt hne]
      set q := sel.choose M hne H t
      have hqM : q ∈ M := sel.choose_mem M hne H t
      have hLL' : L ≤ H q := (hbounds q hqM).1
      have hraise := gdsPotential_raise_level (cost := cost) (H := H)
        hs_min hC_ge hsize_ge hO_cap hpO hpM hgt hLL'
      have herase := gdsPotential_erase_zero_credit (κ := C / s_min) (size := size)
        (cost := cost) (H := H) (O' := O') hqM rfl
      have hbounds' : ∀ x ∈ M.erase q, H q ≤ H x ∧ H x ≤ H q + cost x / size x := by
        intro x hx
        have hxM : x ∈ M := Finset.mem_of_mem_erase hx
        refine ⟨sel.choose_min M hne H t x hxM, ?_⟩
        linarith [(hbounds x hxM).2]
      have hp_not_erase : p ∉ M.erase q := fun h ↦ hpM (Finset.mem_of_mem_erase h)
      have hcard : (M.erase q).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hqM
      have hrec := ih (M.erase q).card hcard hp_not_erase hbounds' rfl
      linarith

/-- Step 4 of the potential analysis: loading a missing item `p ∈ O' \ M₁` with priority
`L₁ + cost p / size p` cancels its miss cost `cost p` against the potential decrease. -/
private theorem gdsPotential_load_step {κ : ℝ} {size cost : α → ℝ}
    {M₁ O' : Finset α} {L₁ : ℝ} {H : α → ℝ} {p : α}
    (hsize_p : 0 < size p) (hpM₁ : p ∉ M₁) (hpO : p ∈ O') :
    cost p +
        gdsPotential κ size cost (insert p M₁) L₁
          (Function.update H p (L₁ + cost p / size p)) O' =
      gdsPotential κ size cost M₁ L₁ H O' := by
  set H' := Function.update H p (L₁ + cost p / size p)
  have hp_val : size p * (H' p - L₁) = cost p := by
    simp only [H', Function.update_self, add_sub_cancel_left]
    exact mul_div_cancel₀ (cost p) (ne_of_gt hsize_p)
  have hA : gdsCredit size (insert p M₁) L₁ H' = gdsCredit size M₁ L₁ H + cost p := by
    unfold gdsCredit
    rw [Finset.sum_insert hpM₁, hp_val]
    have hrest : ∑ q ∈ M₁, size q * (H' q - L₁) = ∑ q ∈ M₁, size q * (H q - L₁) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqp : q ≠ p := fun h ↦ hpM₁ (h ▸ hq)
      simp only [H', Function.update_of_ne hqp]
    rw [hrest, add_comm]
  have hB : gdsDeficit size cost (insert p M₁) L₁ H' O' =
      gdsDeficit size cost M₁ L₁ H O' - cost p := by
    unfold gdsDeficit
    rw [← Finset.add_sum_erase O'
        (fun q ↦ if q ∈ insert p M₁ then cost q - size q * (H' q - L₁) else cost q) hpO,
      ← Finset.add_sum_erase O'
        (fun q ↦ if q ∈ M₁ then cost q - size q * (H q - L₁) else cost q) hpO]
    have hrest :
        ∑ q ∈ O'.erase p,
            (if q ∈ insert p M₁ then cost q - size q * (H' q - L₁) else cost q) =
          ∑ q ∈ O'.erase p, (if q ∈ M₁ then cost q - size q * (H q - L₁) else cost q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq
      simp only [Finset.mem_insert, hqp, false_or, H', Function.update_of_ne hqp]
    rw [hrest]
    simp only [Finset.mem_insert_self, ↓reduceIte, hp_val, sub_self, hpM₁]
    linarith
  unfold gdsPotential
  rw [hA, hB]
  ring

/-- Complete single-step amortized inequality for standard GDS (under any tie-breaking selector). -/
theorem gdsStep_potential_le {C s_min : ℝ} {size cost : α → ℝ} {sel : MinSelector α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C) (hcost : ∀ q, 0 ≤ cost q)
    {s : GdsState α} (hs : GdsInv size cost C s) {O O' : Finset α} {p : α}
    (hv : ValidStep size C O p O') :
    let s' := gdsStep size cost C sel s p
    stepCost cost s.cache p + gdsPotential (C / s_min) size cost s'.cache s'.level s'.prio O' ≤
      (C / s_min) * stepCost cost O p +
        gdsPotential (C / s_min) size cost s.cache s.level s.prio O := by
  have hsize_pos : ∀ q, 0 < size q := fun q ↦ lt_of_lt_of_le hs_min (hsize_ge q)
  have hκ0 : 0 ≤ C / s_min := div_nonneg (le_trans (le_of_lt hs_min) hC_ge) (le_of_lt hs_min)
  have hoff := gdsPotential_offline_step hκ0 hsize_pos hcost hs.prio_bounds hv
  have hpO' : p ∈ O' := hv.2.2.1
  by_cases hp : p ∈ s.cache
  · simp only [gdsStep_of_mem hp, stepCost_of_mem hp, zero_add]
    have hhit := gdsPotential_hit_step (κ := C / s_min) (hsize_pos p) hp hpO'
      (hs.prio_bounds p hp).2
    linarith
  · simp only [gdsStep_of_notMem hp, stepCost_of_notMem hp]
    set res := gdsEvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    have hevict := gdsEvictLoop_potential_le (sel := sel) (t := s.lastUsed)
      hs_min hC_ge hsize_ge (hfit p) hv.2.1 hpO' hp hs.prio_bounds
    have hsub := (gdsEvictLoop_spec (sel := sel) (t := s.lastUsed) (hfit p) hs.prio_bounds).1
    have hp_not_res : p ∉ res.1 := fun h ↦ hp (hsub h)
    have hload := gdsPotential_load_step (κ := C / s_min) (cost := cost) (L₁ := res.2)
      (H := s.prio) (hsize_pos p) hp_not_res hpO'
    linarith

/-- Telescoping amortized bound for standard GDS from arbitrary initial states. -/
theorem gdsCost_le_mul_scheduleCost_add_potential {C s_min : ℝ} {size cost : α → ℝ}
    {sel : MinSelector α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C) (hcost : ∀ q, 0 ≤ cost q)
    {s : GdsState α} (hs : GdsInv size cost C s)
    {O : Finset α} {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size C O reqs states) :
    gdsCost size cost C sel s reqs ≤
      (C / s_min) * scheduleCost cost O reqs states +
        gdsPotential (C / s_min) size cost s.cache s.level s.prio O := by
  have hsize_pos : ∀ q, 0 < size q := fun q ↦ lt_of_lt_of_le hs_min (hsize_ge q)
  have hκ_ge : 1 ≤ C / s_min := (one_le_div hs_min).2 hC_ge
  have haux :
      gdsCost size cost C sel s reqs +
          gdsPotential (C / s_min) size cost
            (gdsRun size cost C sel s reqs).cache
            (gdsRun size cost C sel s reqs).level
            (gdsRun size cost C sel s reqs).prio
            (finalState O states) ≤
        (C / s_min) * scheduleCost cost O reqs states +
          gdsPotential (C / s_min) size cost s.cache s.level s.prio O := by
    induction hv using ValidSchedule.induction generalizing s with
    | nil O =>
      simp only [gdsCost_nil, gdsRun_nil, finalState_nil, scheduleCost_nil, mul_zero, zero_add,
        le_refl]
    | cons O p ps O' Ms hstep hrest ih =>
      simp only [gdsCost_cons, gdsRun_cons, finalState_cons, scheduleCost_cons, mul_add]
      have hpot := gdsStep_potential_le (sel := sel) hs_min hC_ge hsize_ge hfit hcost hs hstep
      have hs' := (gdsStep_inv_and_valid (sel := sel)
        (hsize_pos p) (hcost p) (hfit p) hs).1
      have hrec := ih hs'
      linarith
  have hfinal_inv := (gdsRun_prop1 (sel := sel) hsize_pos hcost hfit hs reqs).2.1
  have hfinal_nonneg := gdsPotential_nonneg (O := finalState O states) hκ_ge hsize_pos hcost
    hfinal_inv.prio_bounds
  linarith

/-- **General `(C / s_min)`-competitiveness of standard GDS** (Cao–Irani 1997, cited at
`main.tex:444-445, 477-478`): starting from an empty cache, GDS incurs cost at most `(C / s_min)`
times the cost of every valid offline schedule, under any minimum-priority tie-breaking rule. -/
theorem gds_competitive_general {C s_min : ℝ} {size cost : α → ℝ} {sel : MinSelector α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C) (hcost : ∀ q, 0 ≤ cost q)
    {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size C ∅ reqs states) :
    gdsCost size cost C sel (GdsState.init α) reqs ≤
      (C / s_min) * scheduleCost cost ∅ reqs states := by
  have hC0 : 0 ≤ C := le_trans (le_of_lt hs_min) hC_ge
  have hbound := gdsCost_le_mul_scheduleCost_add_potential (sel := sel)
    hs_min hC_ge hsize_ge hfit hcost (gdsInv_init hC0) hv
  simpa only [GdsState.init, gdsPotential_empty, add_zero] using hbound

/-- **`k`-competitiveness of standard GDS** (normalized minimum item size `1 ≤ size q ≤ k`):
`GDS(σ) ≤ k * scheduleCost(S)` for every valid offline schedule `S`. -/
theorem gds_competitive {k : ℝ} {size cost : α → ℝ} {sel : MinSelector α}
    (hk : 1 ≤ k) (hsize_ge : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k)
    (hcost : ∀ q, 0 ≤ cost q) {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size k ∅ reqs states) :
    gdsCost size cost k sel (GdsState.init α) reqs ≤ k * scheduleCost cost ∅ reqs states := by
  have h := gds_competitive_general (sel := sel) zero_lt_one hk hsize_ge hfit hcost hv
  simpa only [div_one] using h

/-- **`k`-competitiveness of standard GDS against `OPT(σ)`** (`GDS(σ) ≤ k * OPT(σ)`,
`main.tex:478, 482`). -/
theorem gds_competitive_opt {C s_min : ℝ} {size cost : α → ℝ} {sel : MinSelector α}
    (hs_min : 0 < s_min) (hC_ge : s_min ≤ C)
    (hsize_ge : ∀ q, s_min ≤ size q) (hfit : ∀ q, size q ≤ C) (hcost : ∀ q, 0 ≤ cost q)
    (reqs : List α) :
    gdsCost size cost C sel (GdsState.init α) reqs ≤
      (C / s_min) * optCost size cost C ∅ reqs := by
  have hC0 : 0 ≤ C := le_trans (le_of_lt hs_min) hC_ge
  have hκ_pos : 0 < C / s_min := div_pos (lt_of_lt_of_le hs_min hC_ge) hs_min
  rw [← div_le_iff₀' hκ_pos]
  apply le_optCost (exists_validSchedule (validCache_empty hC0) fun p _ ↦ hfit p)
  intro states hv
  rw [div_le_iff₀' hκ_pos]
  exact gds_competitive_general (sel := sel) hs_min hC_ge hsize_ge hfit hcost hv

end GdsAlgorithm

/-! ### `Cslib.DataStructure.Online.DetStrategy` instantiation for GDS -/

section CslibGds

variable {α : Type} [DecidableEq α]

/-- Helper initializing `GdsState` from an arbitrary admissible cache `M₀`, assigning distinct
initial timestamps `< M₀.card` via `Finset.equivFin` and initial priority `0`. -/
@[expose]
noncomputable def gdsInitFrom (M₀ : Finset α) : GdsState α where
  cache := M₀
  level := 0
  prio := fun _ ↦ 0
  lastUsed := fun q ↦ if h : q ∈ M₀ then (M₀.equivFin ⟨q, h⟩).val else 0
  clock := M₀.card

/-- Initializing from the empty cache yields `GdsState.init α`. -/
theorem gdsInitFrom_empty : gdsInitFrom (∅ : Finset α) = GdsState.init α := by
  ext q <;> simp only [gdsInitFrom, GdsState.init, Finset.notMem_empty, ↓reduceDIte,
    Finset.card_empty]

/-- Proof that `gdsInitFrom` satisfies `GdsInv` on any admissible initial cache. -/
theorem gdsInitFrom_inv {size cost : α → ℕ} {k : ℕ}
    (hsize_pos : ∀ q, 1 ≤ size q) {s₀ : Finset α} (hs₀ : usedSizeNat size s₀ ≤ k) :
    GdsInv (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ) (gdsInitFrom s₀) := by
  refine ⟨le_refl 0, ?_, ?_, ?_, ?_⟩
  · change usedSize (fun q ↦ (size q : ℝ)) s₀ ≤ (k : ℝ)
    rw [usedSize_natCast]
    exact_mod_cast hs₀
  · intro q _
    refine ⟨le_refl 0, ?_⟩
    have hpos : (0 : ℝ) < (size q : ℝ) := by exact_mod_cast hsize_pos q
    have hdiv : (0 : ℝ) ≤ (cost q : ℝ) / (size q : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
    change (0 : ℝ) ≤ 0 + (cost q : ℝ) / (size q : ℝ)
    linarith
  · intro q hq
    have hq' : q ∈ s₀ := hq
    change (if h : q ∈ s₀ then (s₀.equivFin ⟨q, h⟩).val else 0) < s₀.card
    simp only [hq', ↓reduceDIte]
    exact (s₀.equivFin ⟨q, hq'⟩).isLt
  · intro x hx y hy hxy
    have hx' : x ∈ s₀ := hx
    have hy' : y ∈ s₀ := hy
    simp only [gdsInitFrom, hx', hy', ↓reduceDIte] at hxy
    have hfin : s₀.equivFin ⟨x, hx'⟩ = s₀.equivFin ⟨y, hy'⟩ := Fin.ext hxy
    exact congrArg Subtype.val (s₀.equivFin.injective hfin)

/-- Single-step invariant and `weightedCachingProblem` validity for `gdsStep`. -/
theorem gdsStep_weighted_valid {size cost : α → ℕ} {k : ℕ}
    (hsize_pos : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k)
    {m : GdsState α} (r : α)
    (hm : GdsInv (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ) m) :
    GdsInv (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ)
        (gdsStep (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ)
          (lruMinSelector α) m r) ∧
      (weightedCachingProblem α size cost k).ValidStep m.cache r
        (gdsStep (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ)
          (lruMinSelector α) m r).cache := by
  have hr_pos : (0 : ℝ) < (size r : ℝ) := by exact_mod_cast hsize_pos r
  have hr_cost : (0 : ℝ) ≤ (cost r : ℝ) := Nat.cast_nonneg _
  have hr_fit : (size r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hfit r
  obtain ⟨hm', hstep⟩ := gdsStep_inv_and_valid
    (size := fun q ↦ (size q : ℝ)) (cost := fun q ↦ (cost q : ℝ)) (C := (k : ℝ))
    (sel := lruMinSelector α) hr_pos hr_cost hr_fit hm
  refine ⟨hm', ?_, ?_, hstep.2.2.1, hstep.2.2.2⟩
  · have h1 := hstep.1
    rw [usedSize_natCast] at h1
    exact_mod_cast h1
  · have h2 := hstep.2.1
    rw [usedSize_natCast] at h2
    exact_mod_cast h2

/-- Standard GDS (with LRU tie-breaking) packaged as a `Cslib.DataStructure.Online.DetStrategy`
for `weightedCachingProblem α size cost k`. -/
noncomputable abbrev gdsDetStrategy (size cost : α → ℕ) (k : ℕ)
    (hsize_pos : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k) :
    DetStrategy (weightedCachingProblem α size cost k) where
  Mem := GdsState α
  ValidMem s := GdsInv (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ) s
  project s := s.cache
  init M₀ := gdsInitFrom M₀
  step s p :=
    gdsStep (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ) (lruMinSelector α) s p
  valid_init hs₀ := ⟨gdsInitFrom_inv hsize_pos hs₀, rfl⟩
  valid_step r hm := gdsStep_weighted_valid hsize_pos hfit r hm

/-- The `Cslib.DataStructure.Online.DetStrategy` cost of `gdsDetStrategy` matches `gdsCost`
when cast to `ℝ`. -/
theorem gdsDetStrategy_costFrom_toReal {size cost : α → ℕ} {k : ℕ}
    (hsize_pos : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k)
    (s : GdsState α) (reqs : List α) :
    (((gdsDetStrategy size cost k hsize_pos hfit).costFrom s reqs : ℕ) : ℝ) =
      gdsCost (fun q ↦ (size q : ℝ)) (fun q ↦ (cost q : ℝ)) (k : ℝ)
        (lruMinSelector α) s reqs := by
  induction reqs generalizing s with
  | nil => rw [DetStrategy.costFrom_nil, Nat.cast_zero, gdsCost_nil]
  | cons p ps ih =>
    rw [DetStrategy.costFrom_cons, Nat.cast_add, ih, gdsCost_cons]
    congr 1
    by_cases hp : p ∈ s.cache
    · simp only [hp, ↓reduceIte, Nat.cast_zero, stepCost_of_mem hp]
    · simp only [hp, ↓reduceIte, stepCost_of_notMem hp]

/-- Standard GDS is `(k, 0)`-competitive from the empty cache in the upstream
`Cslib.DataStructure.Online` framework (`IsCompetitiveFrom ∅ k 0`). -/
theorem gdsDetStrategy_isCompetitiveFrom_empty {size cost : α → ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hsize_pos : ∀ q, 1 ≤ size q) (hfit : ∀ q, size q ≤ k) :
    (gdsDetStrategy size cost k hsize_pos hfit).IsCompetitiveFrom ∅ k 0 := by
  intro reqs offStates hv
  have hvalid0 : (weightedCachingProblem α size cost k).ValidInit ∅ :=
    weightedCachingProblem_validInit_empty size cost k
  rw [DetStrategy.cost_eq_costFrom _ hvalid0, Nat.add_zero]
  have hcast :
      (((gdsDetStrategy size cost k hsize_pos hfit).costFrom
          ((gdsDetStrategy size cost k hsize_pos hfit).init ∅) reqs : ℕ) : ℝ) ≤
        ((k * (weightedCachingProblem α size cost k).scheduleCost ∅ reqs offStates : ℕ) : ℝ) := by
    rw [gdsDetStrategy_costFrom_toReal]
    have hinit : (gdsDetStrategy size cost k hsize_pos hfit).init ∅ = GdsState.init α :=
      gdsInitFrom_empty
    rw [hinit]
    obtain ⟨hv_r, hcost_r⟩ := weightedCachingProblem_validSchedule_toReal hv
    rw [Nat.cast_mul, hcost_r]
    exact gds_competitive (sel := lruMinSelector α)
      (by exact_mod_cast hk)
      (fun q ↦ by exact_mod_cast hsize_pos q)
      (fun q ↦ by exact_mod_cast hfit q)
      (fun q ↦ Nat.cast_nonneg _)
      hv_r
  exact_mod_cast hcast

end CslibGds

end Papers.arxiv_2411_01246
