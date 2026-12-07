module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.NonBlockingLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Roadblocks and Cordon Pinning: Section 6.2 and Appendix D

This module formalizes the roadblock avoidance and cordon pinning core of Section 6.2 and
Appendix D of Christoph Berkholz, Moritz Lichter, and Harry Vinall-Smeeth, *Supercritical
Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism* (`arXiv:2407.17947`),
completely unconditionally under standard Lean axioms:

- The `1`-periodic straight-row cycle (`straightRowCycle`) and the pair of `2`-periodic zig-zag
  cycles (`zigzagCycle₁`, `zigzagCycle₂`, Figure `fig:paths`) in adjacent rows `(i, rowDown i)`.
- **Lemma `lem:no-separator-with-too-many-roadblocks`** (`no_separator_of_few_cop_rows` and
  `no_separator_with_too_many_roadblocks`): whenever `4 * c + m < 3 * k` (covering both the
  robust regime `c ≤ 2k/5 - 1` and the sharp `t = 1, k ≥ 3, c = 0` regime of Theorem 1), there
  exists a `gridComp P`-compressible end-to-end twisting avoiding all cops and roadblocks.
- Board class projections (`boardClasses`, `boardCopClasses`),
  **Claim `clm:only-constant-rows-per-round`** (`only_constant_rows_per_round`): proved via the
  short-circuiting `O(k²)`-radius Pinning Lemma (`pinning_bound`), bounding cordon drift across
  arbitrarily many blocking moves within one round by `(3 * k + 3) * (2 * k - 1)`, together with
  the compiling counterexample `only_constant_rows_per_round_linear_drift_counterexample` showing
  that no `O(k)` bound holds even under `5 * t + 5 ≤ 2 * k`, `2 * k ≤ 5 * c`, and single-slot
  roadblock updates.

## Main definitions

- `Papers.arxiv_2407_17947.straightRowCycle`
- `Papers.arxiv_2407_17947.zigzagCycle₁`, `Papers.arxiv_2407_17947.zigzagCycle₂`
- `Papers.arxiv_2407_17947.boardClasses`, `Papers.arxiv_2407_17947.boardCopClasses`

## Main results

- `Papers.arxiv_2407_17947.no_separator_of_few_cop_rows`,
  `Papers.arxiv_2407_17947.no_separator_with_too_many_roadblocks`
  (Lemma `lem:no-separator-with-too-many-roadblocks`)
- `Papers.arxiv_2407_17947.only_constant_rows_per_round`
  (Claim `clm:only-constant-rows-per-round`)
- `Papers.arxiv_2407_17947.only_constant_rows_per_round_linear_drift_counterexample`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Straight-row and `2`-periodic zig-zag cycles (Figure `fig:paths`) -/

section RoadblockTwistings

/-- The `1`-periodic horizontal cycle straight through row `i`. -/
def straightRowCycle {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : PeriodicCycle k 1 hk where
  hq := Nat.one_pos
  hEdge r _ := decide (r = i)
  vEdge _ _ := false
  hEdge_periodic _ _ := rfl
  vEdge_periodic _ _ := rfl
  even_deg r _ := by cases decide (r = i) <;> decide
  odd_cut := fold_xor_fin_eq_true i

/-- First `2`-periodic zig-zag cycle `π₁` in adjacent rows `(i, rowDown i)` (Figure `fig:paths`):
horizontal on `(i, 2m)-(i, 2m+1)` and `(i+1, 2m+1)-(i+1, 2m+2)`, vertical between `i` and `i+1` at
every column `z`. -/
def zigzagCycle₁ {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : PeriodicCycle k 2 hk where
  hq := by decide
  hEdge r z :=
    if r = i then decide (z % 2 = 0)
    else if r = rowDown (by omega) i then decide (z % 2 = 1)
    else false
  vEdge r _ := decide (r = i)
  hEdge_periodic r z := by
    simp only [Nat.cast_ofNat, Int.add_emod_right]
  vEdge_periodic _ _ := rfl
  even_deg r z := by
    have hdi : rowDown (by omega) i ≠ i := rowDown_ne_self hk i
    have hmod : (z - 1) % 2 = if z % 2 = 0 then 1 else 0 := by omega
    by_cases hr1 : r = i
    · subst hr1
      have hru : rowUp (by omega) r ≠ r := rowUp_ne_self hk r
      simp only [↓reduceIte, decide_true, hru, decide_false, hmod]
      have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases hz with hz | hz <;> simp [hz]
    · by_cases hr2 : r = rowDown (by omega) i
      · subst hr2
        have hru : rowUp (by omega) (rowDown (by omega) i) = i := rowUp_rowDown (by omega) i
        simp only [hr1, ↓reduceIte, hru, decide_true, decide_false, hmod]
        have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
        rcases hz with hz | hz <;> simp [hz]
      · have hru : rowUp (by omega) r ≠ i := fun h ↦ hr2 (by rw [← h, rowDown_rowUp])
        simp [hr1, hr2, hru]
  odd_cut := by
    have hfn : (fun r : Fin k ↦
        if r = i then decide ((0 : ℤ) % 2 = 0)
        else if r = rowDown (by omega) i then decide ((0 : ℤ) % 2 = 1)
        else false) = fun r ↦ decide (r = i) := by
      ext r
      by_cases h1 : r = i
      · simp [h1]
      · by_cases h2 : r = rowDown (by omega) i <;> simp [h1, h2]
    rw [hfn]
    exact fold_xor_fin_eq_true i

/-- Second `2`-periodic zig-zag cycle `π₂` in adjacent rows `(i, rowDown i)` (Figure `fig:paths`):
shifted horizontally by `1` column relative to `zigzagCycle₁`. -/
def zigzagCycle₂ {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : PeriodicCycle k 2 hk where
  hq := by decide
  hEdge r z :=
    if r = i then decide (z % 2 = 1)
    else if r = rowDown (by omega) i then decide (z % 2 = 0)
    else false
  vEdge r _ := decide (r = i)
  hEdge_periodic r z := by
    simp only [Nat.cast_ofNat, Int.add_emod_right]
  vEdge_periodic _ _ := rfl
  even_deg r z := by
    have hdi : rowDown (by omega) i ≠ i := rowDown_ne_self hk i
    have hmod : (z - 1) % 2 = if z % 2 = 0 then 1 else 0 := by omega
    by_cases hr1 : r = i
    · subst hr1
      have hru : rowUp (by omega) r ≠ r := rowUp_ne_self hk r
      simp only [↓reduceIte, decide_true, hru, decide_false, hmod]
      have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases hz with hz | hz <;> simp [hz]
    · by_cases hr2 : r = rowDown (by omega) i
      · subst hr2
        have hru : rowUp (by omega) (rowDown (by omega) i) = i := rowUp_rowDown (by omega) i
        simp only [hr1, ↓reduceIte, hru, decide_true, decide_false, hmod]
        have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
        rcases hz with hz | hz <;> simp [hz]
      · have hru : rowUp (by omega) r ≠ i := fun h ↦ hr2 (by rw [← h, rowDown_rowUp])
        simp [hr1, hr2, hru]
  odd_cut := by
    have hdi : rowDown (by omega) i ≠ i := rowDown_ne_self hk i
    have hfn : (fun r : Fin k ↦
        if r = i then decide ((0 : ℤ) % 2 = 1)
        else if r = rowDown (by omega) i then decide ((0 : ℤ) % 2 = 0)
        else false) = fun r ↦ decide (r = rowDown (by omega) i) := by
      ext r
      by_cases h1 : r = i
      · simp [h1, hdi.symm]
      · by_cases h2 : r = rowDown (by omega) i <;> simp [h1, h2, hdi]
    rw [hfn]
    exact fold_xor_fin_eq_true (rowDown (by omega) i)

/-- Explicit `twistingLocalSet` of `twistingOfPeriodicCycle C jL jR` at any vertex `u` with
`jL < u.col < jR` in terms of `interiorDirIdx`. -/
private theorem twistingLocalSet_periodicCycle_mid {k t q : ℕ} (P : GridCompParams k t)
    (C : PeriodicCycle k q P.hk) (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (u : GridPos k P.totalLen) (hu1 : jL.val < u.col.val) (hu2 : u.col.val < jR.val) :
    let T := twistingOfPeriodicCycle C jL jR
    ∀ d : GridDir,
      interiorDirIdx k u.row d ∈ twistingLocalSet (cylGrid k P.totalLen) T u ↔
        match d with
        | .left => C.hEdge u.row ((u.col.val : ℤ) - 1) = true
        | .right => C.hEdge u.row (u.col.val : ℤ) = true
        | .up => C.vEdge (rowUp (by have := P.hk; omega) u.row) (u.col.val : ℤ) = true
        | .down => C.vEdge u.row (u.col.val : ℤ) = true := by
  intro T d
  have hk := P.hk
  have hlo : 0 < u.col.val := by omega
  have hhi : u.col.val + 1 < P.totalLen := by omega
  have htab := neighborIdx_cylGrid_interior hk u hlo hhi
  have hmid := mem_twistingOfPeriodicCycle_mid C jL jR u hu1 hu2
  cases d with
  | left =>
    have hadj : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩ :=
      (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    rw [← htab.1, mem_twistingLocalSet _ hadj]
    exact hmid.1
  | right =>
    have hadj : (cylGrid k P.totalLen).Adj u ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩ :=
      (cylGrid_adj_iff _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    rw [← htab.2.1, mem_twistingLocalSet _ hadj]
    exact hmid.2.1
  | up =>
    have hadj : (cylGrid k P.totalLen).Adj u ⟨rowUp (by omega) u.row, u.col⟩ :=
      (cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl)
    rw [← htab.2.2.1, mem_twistingLocalSet _ hadj]
    exact hmid.2.2.1
  | down =>
    have hadj : (cylGrid k P.totalLen).Adj u ⟨rowDown (by omega) u.row, u.col⟩ :=
      (cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl)
    rw [← htab.2.2.2, mem_twistingLocalSet _ hadj]
    exact hmid.2.2.2

/-- Helper: characterizing `twistingLocalSet` equality for an interior vertex `u` (`0 < u.col <
totalLen - 1`) via `interiorDirIdx`. -/
private theorem twistingLocalSet_eq_pair_of_iff {k t q : ℕ} (P : GridCompParams k t)
    (C : PeriodicCycle k q P.hk) (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (u : GridPos k P.totalLen) (hu1 : jL.val < u.col.val) (hu2 : u.col.val < jR.val)
    (d₁ d₂ : GridDir)
    (hiff : ∀ d : GridDir,
      (match d with
        | .left => C.hEdge u.row ((u.col.val : ℤ) - 1) = true
        | .right => C.hEdge u.row (u.col.val : ℤ) = true
        | .up => C.vEdge (rowUp (by have := P.hk; omega) u.row) (u.col.val : ℤ) = true
        | .down => C.vEdge u.row (u.col.val : ℤ) = true) ↔ (d = d₁ ∨ d = d₂)) :
    twistingLocalSet (cylGrid k P.totalLen) (twistingOfPeriodicCycle C jL jR) u =
      {interiorDirIdx k u.row d₁, interiorDirIdx k u.row d₂} := by
  have hk := P.hk
  have hlo : 0 < u.col.val := by omega
  have hhi : u.col.val + 1 < P.totalLen := by omega
  ext idx
  by_cases hlt : idx < 4
  · obtain ⟨d, rfl⟩ := exists_gridDir_interiorDirIdx_eq u.row hlt
    rw [twistingLocalSet_periodicCycle_mid P C jL jR hjL_pos hjR_lt u hu1 hu2 d, hiff d]
    simp only [Finset.mem_insert, Finset.mem_singleton, (interiorDirIdx_injective u.row).eq_iff]
  · have hnotL : idx ∉
        twistingLocalSet (cylGrid k P.totalLen) (twistingOfPeriodicCycle C jL jR) u := by
      intro hmem
      have hsub := twistingLocalSet_subset_range (cylGrid k P.totalLen) _ u hmem
      rw [cylGrid_degree_interior hk u hlo hhi, Finset.mem_range] at hsub
      omega
    have hnotR : idx ∉ ({interiorDirIdx k u.row d₁, interiorDirIdx k u.row d₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hdir_lt : ∀ d : GridDir, interiorDirIdx k u.row d < 4 := by
        intro d
        have htab := neighborIdx_cylGrid_interior hk u hlo hhi
        cases d
        · rw [← htab.1]; have := neighborIdx_lt_degree (cylGrid k P.totalLen)
            ((cylGrid_adj_iff u ⟨u.row, ⟨u.col.val - 1, by omega⟩⟩).2
              (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩))
          rwa [cylGrid_degree_interior hk u hlo hhi] at this
        · rw [← htab.2.1]; have := neighborIdx_lt_degree (cylGrid k P.totalLen)
            ((cylGrid_adj_iff u ⟨u.row, ⟨u.col.val + 1, hhi⟩⟩).2 (Or.inl ⟨rfl, Or.inl rfl⟩))
          rwa [cylGrid_degree_interior hk u hlo hhi] at this
        · rw [← htab.2.2.1]; have := neighborIdx_lt_degree (cylGrid k P.totalLen)
            ((cylGrid_vert_adj_iff hk u ⟨rowUp (by omega) u.row, u.col⟩ rfl).2 (Or.inr rfl))
          rwa [cylGrid_degree_interior hk u hlo hhi] at this
        · rw [← htab.2.2.2]; have := neighborIdx_lt_degree (cylGrid k P.totalLen)
            ((cylGrid_vert_adj_iff hk u ⟨rowDown (by omega) u.row, u.col⟩ rfl).2 (Or.inl rfl))
          rwa [cylGrid_degree_interior hk u hlo hhi] at this
      have h1 := hdir_lt d₁
      have h2 := hdir_lt d₂
      exact ⟨by omega, by omega⟩
    simp [hnotL, hnotR]

/-- Set of rows occupied by at least one cop on a blocking Cops-and-Robber board `B`. -/
def boardCopRows {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) : Finset (Fin k) :=
  Finset.univ.biUnion fun p ↦
    match B p with
    | some (.cop u) => {u.row}
    | _ => ∅

/-- Membership characterization for `boardCopRows`. -/
theorem mem_boardCopRows {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) (r : Fin k) :
    r ∈ boardCopRows P B ↔ ∃ p u, B p = some (.cop u) ∧ u.row = r := by
  simp only [boardCopRows, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : B p with
    | none => rw [h] at hp; simp at hp
    | some pc =>
      cases pc with
      | cop u => rw [h] at hp; exact ⟨p, u, h, (Finset.mem_singleton.1 hp).symm⟩
      | roadblock _ _ => rw [h] at hp; simp at hp
  · rintro ⟨p, u, h, rfl⟩
    exact ⟨p, by rw [h]; simp⟩

/-- Core generalized counting theorem (**Lemma `lem:no-separator-with-too-many-roadblocks`**,
unified form covering both `c ≤ 2k/5 - 1` and sharp `t = 1, k ≥ 3, c = 0`):
on any valid board `B : CRBlockingPos m (GridPos k P.totalLen)` whose `jL, jR` end columns are
free of all pieces, if the number `c` of cop-occupied rows satisfies `4 * c + m < 3 * k`, then
there exists a `gridComp P`-compressible twisting `T` twisting ONLY `colCapEdge P.hk jL` and
`colCapEdge P.hk jR`, fixing every cop-occupied class, and avoiding every roadblock of `B`. -/
theorem no_separator_of_few_cop_rows {k t m : ℕ} (P : GridCompParams k t)
    {B : CRBlockingPos m (GridPos k P.totalLen)}
    (hvalid : ValidBoard (cylGrid k P.totalLen) B)
    (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjL_end : jL.val < P.fLen)
    (hjR_end : P.fLen + P.intLen ≤ jR.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (hfreeL : ∀ (p : Fin m) (u : GridPos k P.totalLen),
      (B p = some (.cop u) ∨ ∃ N, B p = some (.roadblock u N)) → u.col ≠ jL)
    (hfreeR : ∀ (p : Fin m) (u : GridPos k P.totalLen),
      (B p = some (.cop u) ∨ ∃ N, B p = some (.roadblock u N)) → u.col ≠ jR)
    (hc_bound : 4 * (boardCopRows P B).card + m < 3 * k) :
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔
          s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
      (∀ p c, B p = some (.cop c) → ∀ u, P.gridComp u c → FixesVertex T u) ∧
      (∀ p c N, B p = some (.roadblock c N) → twistingLocalSet (cylGrid k P.totalLen) T c ≠ N) := by
  classical
  have hk := P.hk
  have htot := P.totalLen_eq
  have hf := P.fLen_eq
  let copRows : Finset (Fin k) := boardCopRows P B
  let copSlots : Finset (Fin m) := Finset.univ.filter fun p ↦ ∃ u, B p = some (.cop u)
  let rbSlots : Finset (Fin m) := Finset.univ.filter fun p ↦ ∃ u N, B p = some (.roadblock u N)
  have hdisj_slots : Disjoint copSlots rbSlots := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨v, N, hv⟩ := (Finset.mem_filter.1 h2).2
    rw [hu] at hv; simp at hv
  have hcopRows_le_slots : copRows.card ≤ copSlots.card := by
    have hsurj : copRows ⊆ copSlots.image fun p ↦
        if hp : ∃ u, B p = some (.cop u) then (Classical.choose hp).row else ⟨0, by omega⟩ := by
      intro r hr
      obtain ⟨p, u, hp, hru⟩ := (mem_boardCopRows P B r).1 hr
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, u, hp⟩, ?_⟩
      have hex : ∃ v, B p = some (.cop v) := ⟨u, hp⟩
      simp only [hex, ↓reduceDIte]
      have hspec : B p = some (.cop (Classical.choose hex)) := Classical.choose_spec hex
      have heq := hp.symm.trans hspec
      simp only [Option.some.injEq, CRPiece.cop.injEq] at heq
      rw [← heq, hru]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hslots_sum : copRows.card + rbSlots.card ≤ m := by
    have h1 : copSlots.card + rbSlots.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj_slots]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    omega
  -- Suppose for contradiction that NO avoiding end-to-end twisting exists!
  by_contra hno
  -- Helper: check `twistingOfPeriodicCycle C jL jR` avoids cops & roadblocks; if not, extract a
  -- blocking roadblock slot `p ∈ rbSlots` with `jL < u.col < jR` and `twistingLocalSet = N`!
  have h2dvd : ∀ r : Fin k, 2 ∣ P.rowPeriod r := fun r ↦
    (show 2 ∣ 4 * k from ⟨2 * k, by ring⟩).trans (P.four_k_dvd_rowPeriod r)
  have hblock_of_cycle : ∀ {q : ℕ} (C : PeriodicCycle k q P.hk)
      (hq : ∀ r : Fin k, (∃ z : ℤ, C.hEdge r z = true ∨ C.vEdge r z = true ∨
          C.vEdge (rowUp (by omega) r) z = true) → q ∣ P.rowPeriod r)
      (hcop_free : ∀ p c, B p = some (.cop c) → ∀ z : ℤ,
        C.hEdge c.row z = false ∧ C.vEdge c.row z = false ∧
        C.vEdge (rowUp (by omega) c.row) z = false),
      ∃ p u N, B p = some (.roadblock u N) ∧ jL.val < u.col.val ∧ u.col.val < jR.val ∧
        twistingLocalSet (cylGrid k P.totalLen) (twistingOfPeriodicCycle C jL jR) u = N := by
    intro q C hq hcop_free
    obtain ⟨hComp, hTw, hout, hmid⟩ :=
      periodicCycle_to_twisting P C jL jR hjL_pos hjL_end hjR_end hjR_lt hq
    have hfixes_cops : ∀ p c, B p = some (.cop c) → ∀ u, P.gridComp u c →
        FixesVertex (twistingOfPeriodicCycle C jL jR) u := by
      intro p c hpc u hrel
      have hrow : u.row = c.row := by
        rcases (P.gridComp_iff u c).1 hrel with rfl | ⟨hr, _⟩ <;> [rfl; exact hr]
      have hneL : u.col ≠ jL := by
        intro hc
        rcases (P.gridComp_iff u c).1 hrel with rfl | ⟨_, hui, _, _⟩
        · exact hfreeL p u (Or.inl hpc) hc
        · rw [P.isInterior_iff] at hui; rw [hc] at hui; omega
      have hneR : u.col ≠ jR := by
        intro hc
        rcases (P.gridComp_iff u c).1 hrel with rfl | ⟨_, hui, _, _⟩
        · exact hfreeR p u (Or.inl hpc) hc
        · rw [P.isInterior_iff] at hui; rw [hc] at hui; omega
      by_cases hrange : jL.val < u.col.val ∧ u.col.val < jR.val
      · rw [hmid u hrange.1 hrange.2, hrow]
        exact ⟨(hcop_free p c hpc _).1, (hcop_free p c hpc _).1,
          (hcop_free p c hpc _).2.2, (hcop_free p c hpc _).2.1⟩
      · apply hout u
        have h1 : u.col.val ≠ jL.val := fun h ↦ hneL (Fin.ext h)
        have h2 : u.col.val ≠ jR.val := fun h ↦ hneR (Fin.ext h)
        omega
    by_contra hno_rb
    push Not at hno_rb
    apply hno
    refine ⟨twistingOfPeriodicCycle C jL jR, hComp, hTw, hfixes_cops, fun p u N hrb ↦ ?_⟩
    have hneL : u.col ≠ jL := hfreeL p u (Or.inr ⟨N, hrb⟩)
    have hneR : u.col ≠ jR := hfreeR p u (Or.inr ⟨N, hrb⟩)
    by_cases hrange : jL.val < u.col.val ∧ u.col.val < jR.val
    · exact hno_rb p u N hrb hrange.1 hrange.2
    · have hfix : FixesVertex (twistingOfPeriodicCycle C jL jR) u := by
        apply hout u
        have h1 : u.col.val ≠ jL.val := fun h ↦ hneL (Fin.ext h)
        have h2 : u.col.val ≠ jR.val := fun h ↦ hneR (Fin.ext h)
        omega
      rw [(twistingLocalSet_eq_empty_iff hComp.isTwisting u).2 hfix]
      exact ((validBoard_iff.1 hvalid) p u N hrb).1.ne_empty.symm
  -- Define the `3 * k` pairwise disjoint roadblock slot buckets!
  let horizSlot (i : Fin k) : Finset (Fin m) :=
    rbSlots.filter fun p ↦ ∃ u N, B p = some (.roadblock u N) ∧ u.row = i ∧
      N = {interiorDirIdx k i .left, interiorDirIdx k i .right}
  let downSlot (i : Fin k) : Finset (Fin m) :=
    rbSlots.filter fun p ↦ ∃ u N, B p = some (.roadblock u N) ∧ u.row = i ∧
      (N = {interiorDirIdx k i .left, interiorDirIdx k i .down} ∨
       N = {interiorDirIdx k i .right, interiorDirIdx k i .down})
  let upSlot (i : Fin k) : Finset (Fin m) :=
    rbSlots.filter fun p ↦ ∃ u N, B p = some (.roadblock u N) ∧ u.row = i ∧
      (N = {interiorDirIdx k i .left, interiorDirIdx k i .up} ∨
       N = {interiorDirIdx k i .right, interiorDirIdx k i .up})
  -- Disjointness among `(horizSlot, downSlot, upSlot)` across all `i : Fin k`!
  have hsum_buckets_le :
      (∑ i : Fin k, (horizSlot i).card) + (∑ i : Fin k, (downSlot i).card) +
      (∑ i : Fin k, (upSlot i).card) ≤ rbSlots.card := by
    let tag : Fin m → Option (Fin k × Fin 3) := fun p ↦
      match B p with
      | some (.roadblock u N) =>
        if N = {interiorDirIdx k u.row .left, interiorDirIdx k u.row .right} then some (u.row, 0)
        else if N = {interiorDirIdx k u.row .left, interiorDirIdx k u.row .down} ∨
                N = {interiorDirIdx k u.row .right, interiorDirIdx k u.row .down} then some (u.row,
                  1)
        else if N = {interiorDirIdx k u.row .left, interiorDirIdx k u.row .up} ∨
                N = {interiorDirIdx k u.row .right, interiorDirIdx k u.row .up} then some (u.row, 2)
        else none
      | _ => none
    have hfib0 : ∀ i : Fin k, horizSlot i ⊆ rbSlots.filter (fun p ↦ tag p = some (i, 0)) := by
      intro i p hp
      obtain ⟨hpr, u, N, hBp, rfl, rfl⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨hpr, by simp [tag, hBp]⟩
    have hfib1 : ∀ i : Fin k, downSlot i ⊆ rbSlots.filter (fun p ↦ tag p = some (i, 1)) := by
      intro i p hp
      obtain ⟨hpr, u, N, hBp, rfl, hN⟩ := Finset.mem_filter.1 hp
      have hnotH : N ≠ {interiorDirIdx k u.row .left, interiorDirIdx k u.row .right} := by
        rcases hN with rfl | rfl <;> intro h <;>
        · have : interiorDirIdx k u.row .down ∈
              ({interiorDirIdx k u.row .left, interiorDirIdx k u.row .right} : Finset ℕ) := by
            rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective u.row).eq_iff] at this
          rcases this with h1 | h1 <;> cases h1
      exact Finset.mem_filter.2 ⟨hpr, by simp [tag, hBp, hnotH, hN]⟩
    have hfib2 : ∀ i : Fin k, upSlot i ⊆ rbSlots.filter (fun p ↦ tag p = some (i, 2)) := by
      intro i p hp
      obtain ⟨hpr, u, N, hBp, rfl, hN⟩ := Finset.mem_filter.1 hp
      have hnotH : N ≠ {interiorDirIdx k u.row .left, interiorDirIdx k u.row .right} := by
        rcases hN with rfl | rfl <;> intro h <;>
        · have : interiorDirIdx k u.row .up ∈
              ({interiorDirIdx k u.row .left, interiorDirIdx k u.row .right} : Finset ℕ) := by
            rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective u.row).eq_iff] at this
          rcases this with h1 | h1 <;> cases h1
      have hnotD : ¬ (N = {interiorDirIdx k u.row .left, interiorDirIdx k u.row .down} ∨
          N = {interiorDirIdx k u.row .right, interiorDirIdx k u.row .down}) := by
        rintro (h | h)
        · have hmem : interiorDirIdx k u.row .up ∈
              ({interiorDirIdx k u.row .left, interiorDirIdx k u.row .down} : Finset ℕ) := by
            rw [← h]; rcases hN with rfl | rfl <;> simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective u.row).eq_iff] at hmem
          rcases hmem with h1 | h1 <;> cases h1
        · have hmem : interiorDirIdx k u.row .up ∈
              ({interiorDirIdx k u.row .right, interiorDirIdx k u.row .down} : Finset ℕ) := by
            rw [← h]; rcases hN with rfl | rfl <;> simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective u.row).eq_iff] at hmem
          rcases hmem with h1 | h1 <;> cases h1
      exact Finset.mem_filter.2 ⟨hpr, by simp [tag, hBp, hnotH, hnotD, hN]⟩
    have hsum_all : ∑ x : Fin k × Fin 3, (rbSlots.filter fun p ↦ tag p =
      some x).card ≤ rbSlots.card := by
      have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := tag) (s := rbSlots)
        (t := (Finset.univ : Finset (Option (Fin k × Fin 3)))) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib_sum]
      let emb : Fin k × Fin 3 ↪ Option (Fin k × Fin 3) := ⟨some, Option.some_injective _⟩
      calc ∑ x : Fin k × Fin 3, (rbSlots.filter fun p ↦ tag p = some x).card
          = ∑ o ∈ Finset.univ.map emb, (rbSlots.filter fun p ↦ tag p = o).card := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ o : Option (Fin k × Fin 3), (rbSlots.filter fun p ↦ tag p = o).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    calc (∑ i : Fin k, (horizSlot i).card) + (∑ i : Fin k, (downSlot i).card) +
          (∑ i : Fin k, (upSlot i).card)
        = ∑ i : Fin k, ((horizSlot i).card + (downSlot i).card + (upSlot i).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ∑ i : Fin k,
          ((rbSlots.filter fun p ↦ tag p = some (i, 0)).card +
           (rbSlots.filter fun p ↦ tag p = some (i, 1)).card +
           (rbSlots.filter fun p ↦ tag p = some (i, 2)).card) :=
          Finset.sum_le_sum fun i _ ↦ Nat.add_le_add (Nat.add_le_add
            (Finset.card_le_card (hfib0 i)) (Finset.card_le_card (hfib1 i)))
            (Finset.card_le_card (hfib2 i))
      _ = ∑ x : Fin k × Fin 3, (rbSlots.filter fun p ↦ tag p = some x).card := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_three]
      _ ≤ rbSlots.card := hsum_all
  -- 1. Every cop-free row `i ∉ copRows` has `(horizSlot i).card ≥ 1`!
  have hhoriz_ge : ∀ i : Fin k, i ∉ copRows → 1 ≤ (horizSlot i).card := by
    intro i hi
    obtain ⟨p, u, N, hrb, hu1, hu2, hloc⟩ :=
      hblock_of_cycle (straightRowCycle hk i) (fun _ _ ↦ one_dvd _) fun p c hpc z ↦ by
        have hne : c.row ≠ i := fun h ↦
          hi ((mem_boardCopRows P B i).2 ⟨p, c, hpc, h⟩)
        simp [straightRowCycle, hne]
    have hrow : u.row = i := by
      by_contra hne
      have hfix : FixesVertex (twistingOfPeriodicCycle (straightRowCycle hk i) jL jR) u := by
        obtain ⟨_, _, _, hmid⟩ :=
          periodicCycle_to_twisting P (straightRowCycle hk i) jL jR hjL_pos hjL_end hjR_end hjR_lt
            (fun _ _ ↦ one_dvd _)
        rw [hmid u hu1 hu2]
        simp [straightRowCycle, hne]
      have hComp := (periodicCycle_to_twisting P (straightRowCycle hk i) jL jR hjL_pos hjL_end
        hjR_end hjR_lt (fun _ _ ↦ one_dvd _)).1
      rw [(twistingLocalSet_eq_empty_iff hComp.isTwisting u).2 hfix] at hloc
      exact ((validBoard_iff.1 hvalid) p u N hrb).1.ne_empty hloc.symm
    have hN_eq : N = {interiorDirIdx k i .left, interiorDirIdx k i .right} := by
      have hEq := twistingLocalSet_eq_pair_of_iff P (straightRowCycle hk i) jL jR hjL_pos hjR_lt
        u hu1 hu2 .left .right (fun d ↦ by cases d <;> simp [straightRowCycle, hrow])
      rw [← hloc, hEq, hrow]
    exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p, u, N,
      hrb⟩, u, N, hrb, hrow, hN_eq⟩⟩
  -- 2. Every adjacent cop-free pair `(i, rowDown i)` has `2 ≤ (downSlot i).card + (upSlot (rowDown
  -- i)).card`!
  have hzigzag_ge : ∀ i : Fin k, i ∉ copRows → rowDown (by omega) i ∉ copRows →
      2 ≤ (downSlot i).card + (upSlot (rowDown (by omega) i)).card := by
    intro i hi1 hi2
    have hcop_free_z : ∀ (C : PeriodicCycle k 2 hk),
        (∀ r z, (C.hEdge r z = true ∨ C.vEdge r z = true ∨ C.vEdge (rowUp (by omega) r) z = true) →
          r = i ∨ r = rowDown (by omega) i) →
        ∀ p c, B p = some (.cop c) → ∀ z : ℤ,
          C.hEdge c.row z = false ∧ C.vEdge c.row z = false ∧
          C.vEdge (rowUp (by omega) c.row) z = false := by
      intro C hsupp p c hpc z
      have hne1 : c.row ≠ i := fun h ↦ hi1 ((mem_boardCopRows P B i).2 ⟨p, c, hpc, h⟩)
      have hne2 : c.row ≠ rowDown (by omega) i := fun h ↦
        hi2 ((mem_boardCopRows P B _).2 ⟨p, c, hpc, h⟩)
      refine ⟨?_, ?_, ?_⟩
      · cases h : C.hEdge c.row z <;> [rfl; exact absurd (hsupp _ _ (Or.inl h)) (by tauto)]
      · cases h : C.vEdge c.row z <;> [rfl; exact absurd (hsupp _ _ (Or.inr (Or.inl h))) (by tauto)]
      · cases h : C.vEdge (rowUp (by omega) c.row) z <;>
          [rfl; exact absurd (hsupp _ _ (Or.inr (Or.inr h))) (by tauto)]
    have hsupp1 : ∀ r z,
        ((zigzagCycle₁ hk i).hEdge r z = true ∨ (zigzagCycle₁ hk i).vEdge r z = true ∨
          (zigzagCycle₁ hk i).vEdge (rowUp (by omega) r) z = true) →
        r = i ∨ r = rowDown (by omega) i := by
      intro r z h
      by_cases h1 : r = i
      · exact Or.inl h1
      · by_cases h2 : r = rowDown (by omega) i
        · exact Or.inr h2
        · exfalso
          have hru : rowUp (by omega) r ≠ i := fun hu ↦ h2 (by rw [← hu, rowDown_rowUp])
          simp [zigzagCycle₁, h1, h2, hru] at h
    have hsupp2 : ∀ r z,
        ((zigzagCycle₂ hk i).hEdge r z = true ∨ (zigzagCycle₂ hk i).vEdge r z = true ∨
          (zigzagCycle₂ hk i).vEdge (rowUp (by omega) r) z = true) →
        r = i ∨ r = rowDown (by omega) i := by
      intro r z h
      by_cases h1 : r = i
      · exact Or.inl h1
      · by_cases h2 : r = rowDown (by omega) i
        · exact Or.inr h2
        · exfalso
          have hru : rowUp (by omega) r ≠ i := fun hu ↦ h2 (by rw [← hu, rowDown_rowUp])
          simp [zigzagCycle₂, h1, h2, hru] at h
    obtain ⟨p₁, u₁, N₁, hrb₁, hu1a, hu1b, hloc₁⟩ :=
      hblock_of_cycle (zigzagCycle₁ hk i) (fun r _ ↦ h2dvd r) (hcop_free_z _ hsupp1)
    obtain ⟨p₂, u₂, N₂, hrb₂, hu2a, hu2b, hloc₂⟩ :=
      hblock_of_cycle (zigzagCycle₂ hk i) (fun r _ ↦ h2dvd r) (hcop_free_z _ hsupp2)
    -- Compute `twistingLocalSet` of `zigzagCycle₁` and `zigzagCycle₂` on rows `i` and `rowDown i`!
    have hloc_z1 : ∀ u : GridPos k P.totalLen, jL.val < u.col.val → u.col.val < jR.val →
        (u.row = i → twistingLocalSet (cylGrid k P.totalLen)
          (twistingOfPeriodicCycle (zigzagCycle₁ hk i) jL jR) u =
          if (u.col.val : ℤ) % 2 = 0 then {interiorDirIdx k i .right, interiorDirIdx k i .down}
          else {interiorDirIdx k i .left, interiorDirIdx k i .down}) ∧
        (u.row = rowDown (by omega) i → twistingLocalSet (cylGrid k P.totalLen)
          (twistingOfPeriodicCycle (zigzagCycle₁ hk i) jL jR) u =
          if (u.col.val : ℤ) % 2 = 0
          then {interiorDirIdx k (rowDown (by omega) i) .left,
            interiorDirIdx k (rowDown (by omega) i) .up}
          else {interiorDirIdx k (rowDown (by omega) i) .right,
            interiorDirIdx k (rowDown (by omega) i) .up}) := by
      intro u h1 h2
      have hmod : ((u.col.val : ℤ) - 1) % 2 = if (u.col.val : ℤ) % 2 = 0 then 1 else 0 := by omega
      have hru_i : rowUp (by omega) i ≠ i := rowUp_ne_self hk i
      have hdi : rowDown (by omega) i ≠ i := rowDown_ne_self hk i
      have hz : (u.col.val : ℤ) % 2 = 0 ∨ (u.col.val : ℤ) % 2 = 1 := by omega
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · rcases hz with h0 | h1'
        · simp only [h0, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₁ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .right .down (fun d ↦ by cases d <;> simp [zigzagCycle₁, hr, hmod, h0, hru_i])
          rwa [hr] at hEq
        · simp only [h1', show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₁ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .left .down (fun d ↦ by cases d <;> simp [zigzagCycle₁, hr, hmod, h1', hru_i])
          rwa [hr] at hEq
      · rcases hz with h0 | h1'
        · simp only [h0, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₁ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .left .up
            (fun d ↦ by cases d <;> simp [zigzagCycle₁, hr, hmod, h0, hdi, rowUp_rowDown])
          rwa [hr] at hEq
        · simp only [h1', show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₁ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .right .up
            (fun d ↦ by cases d <;> simp [zigzagCycle₁, hr, hmod, h1', hdi, rowUp_rowDown])
          rwa [hr] at hEq
    have hloc_z2 : ∀ u : GridPos k P.totalLen, jL.val < u.col.val → u.col.val < jR.val →
        (u.row = i → twistingLocalSet (cylGrid k P.totalLen)
          (twistingOfPeriodicCycle (zigzagCycle₂ hk i) jL jR) u =
          if (u.col.val : ℤ) % 2 = 0 then {interiorDirIdx k i .left, interiorDirIdx k i .down}
          else {interiorDirIdx k i .right, interiorDirIdx k i .down}) ∧
        (u.row = rowDown (by omega) i → twistingLocalSet (cylGrid k P.totalLen)
          (twistingOfPeriodicCycle (zigzagCycle₂ hk i) jL jR) u =
          if (u.col.val : ℤ) % 2 = 0
          then {interiorDirIdx k (rowDown (by omega) i) .right,
            interiorDirIdx k (rowDown (by omega) i) .up}
          else {interiorDirIdx k (rowDown (by omega) i) .left,
            interiorDirIdx k (rowDown (by omega) i) .up}) := by
      intro u h1 h2
      have hmod : ((u.col.val : ℤ) - 1) % 2 = if (u.col.val : ℤ) % 2 = 0 then 1 else 0 := by omega
      have hru_i : rowUp (by omega) i ≠ i := rowUp_ne_self hk i
      have hdi : rowDown (by omega) i ≠ i := rowDown_ne_self hk i
      have hz : (u.col.val : ℤ) % 2 = 0 ∨ (u.col.val : ℤ) % 2 = 1 := by omega
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · rcases hz with h0 | h1'
        · simp only [h0, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₂ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .left .down (fun d ↦ by cases d <;> simp [zigzagCycle₂, hr, hmod, h0, hru_i])
          rwa [hr] at hEq
        · simp only [h1', show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₂ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .right .down (fun d ↦ by cases d <;> simp [zigzagCycle₂, hr, hmod, h1', hru_i])
          rwa [hr] at hEq
      · rcases hz with h0 | h1'
        · simp only [h0, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₂ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .right .up
            (fun d ↦ by cases d <;> simp [zigzagCycle₂, hr, hmod, h0, hdi, rowUp_rowDown])
          rwa [hr] at hEq
        · simp only [h1', show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          have hEq := twistingLocalSet_eq_pair_of_iff P (zigzagCycle₂ hk i) jL jR hjL_pos hjR_lt
            u h1 h2 .left .up
            (fun d ↦ by cases d <;> simp [zigzagCycle₂, hr, hmod, h1', hdi, rowUp_rowDown])
          rwa [hr] at hEq
    have hrow_in : ∀ {C : PeriodicCycle k 2 hk},
        (∀ r z, (C.hEdge r z = true ∨ C.vEdge r z = true ∨ C.vEdge (rowUp (by omega) r) z = true) →
          r = i ∨ r = rowDown (by omega) i) →
        ∀ p u N, B p = some (.roadblock u N) → jL.val < u.col.val → u.col.val < jR.val →
        twistingLocalSet (cylGrid k P.totalLen) (twistingOfPeriodicCycle C jL jR) u = N →
        u.row = i ∨ u.row = rowDown (by omega) i := by
      intro C hsupp p u N hrb h1 h2 hloc
      by_contra hnot
      push Not at hnot
      obtain ⟨hComp, _, _, hmid⟩ :=
        periodicCycle_to_twisting P C jL jR hjL_pos hjL_end hjR_end hjR_lt (fun r _ ↦ h2dvd r)
      have hfix : FixesVertex (twistingOfPeriodicCycle C jL jR) u := by
        rw [hmid u h1 h2]
        refine ⟨?_, ?_, ?_, ?_⟩
        · cases h : C.hEdge u.row _ <;> [rfl; exact absurd (hsupp _ _ (Or.inl h)) (by tauto)]
        · cases h : C.hEdge u.row _ <;> [rfl; exact absurd (hsupp _ _ (Or.inl h)) (by tauto)]
        · cases h : C.vEdge (rowUp (by omega) u.row) _ <;>
            [rfl; exact absurd (hsupp _ _ (Or.inr (Or.inr h))) (by tauto)]
        · cases h : C.vEdge u.row _ <;>
            [rfl; exact absurd (hsupp _ _ (Or.inr (Or.inl h))) (by tauto)]
      rw [(twistingLocalSet_eq_empty_iff hComp.isTwisting u).2 hfix] at hloc
      exact ((validBoard_iff.1 hvalid) p u N hrb).1.ne_empty hloc.symm
    have hrow1 := hrow_in hsupp1 p₁ u₁ N₁ hrb₁ hu1a hu1b hloc₁
    have hrow2 := hrow_in hsupp2 p₂ u₂ N₂ hrb₂ hu2a hu2b hloc₂
    -- `p₁ ≠ p₂` because `zigzagCycle₁` and `zigzagCycle₂` have DISTINCT `twistingLocalSet` at every
    -- vertex!
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      subst heq
      rw [hrb₁, Option.some.injEq, CRPiece.roadblock.injEq] at hrb₂
      obtain ⟨rfl, rfl⟩ := hrb₂
      have hEqLoc := hloc₁.trans hloc₂.symm
      rcases hrow1 with hr | hr
      · rw [(hloc_z1 u₁ hu1a hu1b).1 hr, (hloc_z2 u₁ hu1a hu1b).1 hr] at hEqLoc
        split_ifs at hEqLoc
        · have : interiorDirIdx k i .right ∈ ({interiorDirIdx k i .left,
          interiorDirIdx k i .down} : Finset ℕ) := by
            rw [← hEqLoc]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective i).eq_iff] at this
          rcases this with h | h <;> cases h
        · have : interiorDirIdx k i .left ∈ ({interiorDirIdx k i .right,
          interiorDirIdx k i .down} : Finset ℕ) := by
            rw [← hEqLoc]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective i).eq_iff] at this
          rcases this with h | h <;> cases h
      · rw [(hloc_z1 u₁ hu1a hu1b).2 hr, (hloc_z2 u₁ hu1a hu1b).2 hr] at hEqLoc
        split_ifs at hEqLoc
        · have : interiorDirIdx k (rowDown (by omega) i) .left ∈
              ({interiorDirIdx k (rowDown (by omega) i) .right,
                interiorDirIdx k (rowDown (by omega) i) .up} : Finset ℕ) := by
            rw [← hEqLoc]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective (rowDown (by omega) i)).eq_iff] at this
          rcases this with h | h <;> cases h
        · have : interiorDirIdx k (rowDown (by omega) i) .right ∈
              ({interiorDirIdx k (rowDown (by omega) i) .left,
                interiorDirIdx k (rowDown (by omega) i) .up} : Finset ℕ) := by
            rw [← hEqLoc]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton,
            (interiorDirIdx_injective (rowDown (by omega) i)).eq_iff] at this
          rcases this with h | h <;> cases h
    -- Both `p₁` and `p₂` lie in `downSlot i ∪ upSlot (rowDown i)`!
    have hp1_mem : p₁ ∈ downSlot i ∪ upSlot (rowDown (by omega) i) := by
      rw [Finset.mem_union]
      rcases hrow1 with hr | hr
      · left
        have hloc' := (hloc_z1 u₁ hu1a hu1b).1 hr
        rw [hloc₁] at hloc'
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p₁, u₁, N₁, hrb₁⟩,
          u₁, N₁, hrb₁, hr, ?_⟩
        split_ifs at hloc' <;> [exact Or.inr hloc'; exact Or.inl hloc']
      · right
        have hloc' := (hloc_z1 u₁ hu1a hu1b).2 hr
        rw [hloc₁] at hloc'
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p₁, u₁, N₁, hrb₁⟩,
          u₁, N₁, hrb₁, hr, ?_⟩
        split_ifs at hloc' <;> [exact Or.inl hloc'; exact Or.inr hloc']
    have hp2_mem : p₂ ∈ downSlot i ∪ upSlot (rowDown (by omega) i) := by
      rw [Finset.mem_union]
      rcases hrow2 with hr | hr
      · left
        have hloc' := (hloc_z2 u₂ hu2a hu2b).1 hr
        rw [hloc₂] at hloc'
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p₂, u₂, N₂, hrb₂⟩,
          u₂, N₂, hrb₂, hr, ?_⟩
        split_ifs at hloc' <;> [exact Or.inl hloc'; exact Or.inr hloc']
      · right
        have hloc' := (hloc_z2 u₂ hu2a hu2b).2 hr
        rw [hloc₂] at hloc'
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p₂, u₂, N₂, hrb₂⟩,
          u₂, N₂, hrb₂, hr, ?_⟩
        split_ifs at hloc' <;> [exact Or.inr hloc'; exact Or.inl hloc']
    have hpair_le : ({p₁, p₂} : Finset (Fin m)).card ≤
        (downSlot i ∪ upSlot (rowDown (by omega) i)).card :=
      Finset.card_le_card (by intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
                              · exact hp1_mem
                              · exact (Finset.mem_singleton.1 hx) ▸ hp2_mem)
    rw [Finset.card_pair hp_ne] at hpair_le
    exact hpair_le.trans (Finset.card_union_le _ _)
  -- 3. Sum over `i : Fin k` and derive `3 * k ≤ 4 * copRows.card + m`, contradicting `hc_bound`!
  have hsum_h : k ≤ copRows.card + ∑ i : Fin k, (horizSlot i).card := by
    have h1 : (Finset.univ \ copRows).card ≤ ∑ i ∈ Finset.univ \ copRows, (horizSlot i).card := by
      calc (Finset.univ \ copRows).card = ∑ _i ∈ Finset.univ \ copRows, 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ \ copRows, (horizSlot i).card :=
          Finset.sum_le_sum fun i hi ↦ hhoriz_ge i (Finset.mem_sdiff.1 hi).2
    have h2 : ∑ i ∈ Finset.univ \ copRows, (horizSlot i).card ≤ ∑ i : Fin k, (horizSlot i).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    have h3 : copRows.card + (Finset.univ \ copRows).card = k := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ copRows)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have hsum_du : 2 * k ≤ 4 * copRows.card +
      ((∑ i : Fin k, (downSlot i).card) + (∑ i : Fin k, (upSlot i).card)) := by
    let bad := copRows ∪ copRows.image (rowUp (by omega))
    have hbad_le : bad.card ≤ 2 * copRows.card := by
      have h1 := Finset.card_union_le copRows (copRows.image (rowUp (by omega)))
      have h2 := Finset.card_image_le (f := rowUp (by omega)) (s := copRows)
      dsimp only [bad]
      omega
    have hsum_rot : ∑ i : Fin k, (upSlot (rowDown (by omega) i)).card =
      ∑ i : Fin k, (upSlot i).card := by
      let e : Fin k ≃ Fin k :=
        { toFun := rowDown (by omega), invFun := rowUp (by omega),
          left_inv := rowUp_rowDown (by omega), right_inv := rowDown_rowUp (by omega) }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    have hgood_sum : 2 * (Finset.univ \ bad).card ≤
        ∑ i : Fin k, ((downSlot i).card + (upSlot (rowDown (by omega) i)).card) := by
      calc 2 * (Finset.univ \ bad).card
          = ∑ _i ∈ Finset.univ \ bad, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ Finset.univ \ bad, ((downSlot i).card +
          (upSlot (rowDown (by omega) i)).card) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot := (Finset.mem_sdiff.1 hi).2
          simp only [bad, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hnot
          refine hzigzag_ge i hnot.1 fun hd ↦
            hnot.2 (rowDown (by omega) i) hd (rowUp_rowDown (by omega) i)
        _ ≤ ∑ i : Fin k, ((downSlot i).card + (upSlot (rowDown (by omega) i)).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_add_distrib, hsum_rot] at hgood_sum
    have hcard_k : k ≤ bad.card + (Finset.univ \ bad).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  dsimp only [copRows] at hsum_h hsum_du hslots_sum
  omega

/-- **Lemma `lem:no-separator-with-too-many-roadblocks`** (`arXiv:2407.17947`, Section 6.2 &
Appendix D):
for `1 ≤ t ≤ k - 1` and `c ≤ 2k / 5 - 1` (i.e., `5 * c + 5 ≤ 2 * k`), on any valid board
`B : CRBlockingPos (k + c) (GridPos k P.totalLen)` with cops in at most `c` rows and end columns
`jL, jR` free of pieces, there exists a `gridComp P`-compressible end-to-end twisting avoiding all
cop-occupied classes and all roadblocks. -/
theorem no_separator_with_too_many_roadblocks {k t c : ℕ} (P : GridCompParams k t)
    (hc : 5 * c + 5 ≤ 2 * k)
    {B : CRBlockingPos (k + c) (GridPos k P.totalLen)}
    (hvalid : ValidBoard (cylGrid k P.totalLen) B)
    (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjL_end : jL.val < P.fLen)
    (hjR_end : P.fLen + P.intLen ≤ jR.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (hfreeL : ∀ (p : Fin (k + c)) (u : GridPos k P.totalLen),
      (B p = some (.cop u) ∨ ∃ N, B p = some (.roadblock u N)) → u.col ≠ jL)
    (hfreeR : ∀ (p : Fin (k + c)) (u : GridPos k P.totalLen),
      (B p = some (.cop u) ∨ ∃ N, B p = some (.roadblock u N)) → u.col ≠ jR)
    (hcop_rows : (boardCopRows P B).card ≤ c) :
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔
          s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
      (∀ p u', B p = some (.cop u') → ∀ u, P.gridComp u u' → FixesVertex T u) ∧
      (∀ p u' N, B p = some (.roadblock u' N) →
        twistingLocalSet (cylGrid k P.totalLen) T u' ≠ N) :=
  no_separator_of_few_cop_rows P hvalid jL jR hjL_pos hjL_end hjR_end hjR_lt hfreeL hfreeR
    (by omega)

end RoadblockTwistings

/-! ### Claim `clm:only-constant-rows-per-round` and Lemma `lem:compression-lower-bound-blocking` -/

section BlockingLowerBound

/-- Set of all `gridComp P`-equivalence classes occupied by ANY piece (cop or roadblock) on `B`. -/
def boardClasses {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) : Finset (GridClass P) :=
  Finset.univ.biUnion fun p ↦
    match B p with
    | none => ∅
    | some (.cop u) => {gridClass P u}
    | some (.roadblock u _) => {gridClass P u}

/-- Membership characterization for `boardClasses`. -/
theorem mem_boardClasses {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) (C : GridClass P) :
    C ∈ boardClasses P B ↔
      ∃ p u, (B p = some (.cop u) ∨ ∃ N, B p = some (.roadblock u N)) ∧ gridClass P u = C := by
  simp only [boardClasses, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : B p with
    | none => rw [h] at hp; simp at hp
    | some pc =>
      cases pc with
      | cop u => rw [h] at hp; exact ⟨p, u, Or.inl h, (Finset.mem_singleton.1 hp).symm⟩
      | roadblock u N => rw [h] at hp; exact ⟨p, u, Or.inr ⟨N, h⟩, (Finset.mem_singleton.1 hp).symm⟩
  · rintro ⟨p, u, h | ⟨N, h⟩, rfl⟩
    · exact ⟨p, by rw [h]; simp⟩
    · exact ⟨p, by rw [h]; simp⟩

/-- Set of `gridComp P`-equivalence classes occupied specifically by COPS on `B`. -/
def boardCopClasses {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) : Finset (GridClass P) :=
  Finset.univ.biUnion fun p ↦
    match B p with
    | some (.cop u) => {gridClass P u}
    | _ => ∅

/-- Membership characterization for `boardCopClasses`. -/
theorem mem_boardCopClasses {k t m : ℕ} (P : GridCompParams k t)
    (B : CRBlockingPos m (GridPos k P.totalLen)) (C : GridClass P) :
    C ∈ boardCopClasses P B ↔ ∃ p u, B p = some (.cop u) ∧ gridClass P u = C := by
  simp only [boardCopClasses, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : B p with
    | none => simp [h] at hp
    | some pc => cases pc with
      | cop u => rw [h] at hp; exact ⟨p, u, h, (Finset.mem_singleton.1 hp).symm⟩
      | roadblock _ _ => simp [h] at hp
  · rintro ⟨p, u, h, rfl⟩
    exact ⟨p, by rw [h]; simp⟩

/-- Updating roadblocks preserves `boardClasses` and `boardCopClasses`. -/
theorem boardClasses_updateRoadblocks {k t m : ℕ} (P : GridCompParams k t)
    (T : Finset (GridPos k P.totalLen × GridPos k P.totalLen))
    (B : CRBlockingPos m (GridPos k P.totalLen)) :
    boardClasses P (updateRoadblocks (cylGrid k P.totalLen) T B) = boardClasses P B ∧
    boardCopClasses P (updateRoadblocks (cylGrid k P.totalLen) T B) = boardCopClasses P B := by
  constructor <;> (ext C; simp only [mem_boardClasses, mem_boardCopClasses, updateRoadblocks_apply])
  · constructor
    · rintro ⟨p, u, h, rfl⟩
      cases hB : B p with
      | none => simp [hB] at h
      | some pc => cases pc with
        | cop u' =>
          simp only [hB, Option.some.injEq, CRPiece.cop.injEq, reduceCtorEq, exists_false,
            or_false] at h
          exact ⟨p, u', Or.inl hB, by rw [h]⟩
        | roadblock u' N =>
          simp only [hB, Option.some.injEq, reduceCtorEq, CRPiece.roadblock.injEq, false_or] at h
          obtain ⟨_, rfl, _⟩ := h; exact ⟨p, u', Or.inr ⟨N, hB⟩, rfl⟩
    · rintro ⟨p, u, h | ⟨N, h⟩, rfl⟩
      · exact ⟨p, u, Or.inl (by simp [h]), rfl⟩
      · exact ⟨p, u, Or.inr ⟨symmDiff N (twistingLocalSet (cylGrid k P.totalLen) T u),
          by simp [h]⟩, rfl⟩
  · constructor
    · rintro ⟨p, u, h, rfl⟩
      cases hB : B p with
      | none => simp [hB] at h
      | some pc => cases pc with
        | cop u' =>
          simp only [hB, Option.some.injEq, CRPiece.cop.injEq] at h
          exact ⟨p, u', hB, by rw [h]⟩
        | roadblock _ _ => simp [hB] at h
    · rintro ⟨p, u, h, rfl⟩
      exact ⟨p, u, by simp [h], rfl⟩

/-- **Claim `clm:only-constant-rows-per-round` (unconditional `O(k²)` pinning drift bound)**
(`arXiv:2407.17947`, Appendix D):
for any sequence `B 0, ..., B m` of `(k + t)`-piece boards with intermediate lifted boards
`Bminus 0, ..., Bminus (m - 1)` where every `boardClasses P (Bminus i)` is `t`-critical and has at
least `t` cop-occupied rows (and `boardCopClasses P (B (i + 1)) = boardCopClasses P (Bminus i)`
since only roadblocks are placed in the avoid branch), EVERY pair of torus `t`-virtual cordons for
`boardClasses P (B 0)` and `boardClasses P (B m)` lies within circular distance
`(3 * k + 3) * (2 * k - 1)` on every row `r : Fin k`. -/
theorem only_constant_rows_per_round {k t m : ℕ} (P : GridCompParams k t)
    (B Bminus : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen))
    (hminus_sub : ∀ i < m, boardClasses P (Bminus i) ⊆ boardClasses P (B i) ∧
      boardClasses P (Bminus i) ⊆ boardClasses P (B (i + 1)) ∧
      (boardClasses P (Bminus i)).card ≤ k + t - 1)
    (hcops_step : ∀ i < m, boardCopClasses P (Bminus i) ⊆ boardCopClasses P (B i) ∧
      boardCopClasses P (B (i + 1)) = boardCopClasses P (Bminus i))
    (hcrit : ∀ i < m, IsTCritical P (boardClasses P (Bminus i)))
    (hmany_cops : ∀ i < m, t ≤ (boardCopRows P (Bminus i)).card)
    {yStart yEnd : Fin k → ℕ}
    (hyStart : IsTorusCordon P (boardClasses P (B 0)) yStart)
    (hyEnd : IsTorusCordon P (boardClasses P (B m)) yEnd) :
    ∀ r : Fin k, torDist P.fullPeriod (yStart r) (yEnd r) ≤ (3 * k + 3) * (2 * k - 1) := by
  classical
  have hk := P.hk
  have hJ := P.fullPeriod_pos
  have hcard_B : ∀ i, (boardClasses P (B i)).card ≤ k + t := fun i ↦ by
    let f : Fin (k + t) → Finset (GridClass P) := fun p ↦ match B i p with
      | none => ∅ | some (.cop u) => {gridClass P u} | some (.roadblock u _) => {gridClass P u}
    calc (boardClasses P (B i)).card
        ≤ ∑ p : Fin (k + t), (f p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin (k + t), 1 := Finset.sum_le_sum fun p _ ↦ by
          dsimp [f]; cases B i p with | none => simp | some pc => cases pc <;> simp
      _ = k + t := by simp
  cases m with
  | zero =>
    intro r
    exact ((torusCordon_agree_on_single_rows P (hcard_B 0) hyStart hyEnd).2 r).trans
      (Nat.mul_le_mul_right _ (by omega))
  | succ m =>
    -- Pick for each `i ≤ m` a cordon `y i` of `Wminus i` and a pinned cop row `rPin i`!
    have hpin_ex : ∀ i ≤ m, ∃ (y : Fin k → ℕ) (r : Fin k) (C : GridClass P),
        IsTorusCordon P (boardClasses P (Bminus i)) y ∧
        C ∈ boardCopClasses P (Bminus i) ∧
        rowClasses P (boardClasses P (Bminus i)) r = {C} := by
      intro i hi
      obtain ⟨y, hy⟩ := hcrit i (by omega)
      let W := boardClasses P (Bminus i)
      let I₂ : Finset (Fin k) := Finset.univ.filter fun r ↦ 2 ≤ (rowClasses P W r).card
      have hI₂_lt : I₂.card ≤ t - 1 := by
        have hsum : k + I₂.card ≤ ∑ r : Fin k, (rowClasses P W r).card := by
          calc k + I₂.card = (∑ _r : Fin k, 1) + (∑ r : Fin k, if r ∈ I₂ then 1 else 0) := by
                simp [Finset.sum_ite_mem]
            _ = ∑ r : Fin k, (1 + if r ∈ I₂ then 1 else 0) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ r : Fin k, (rowClasses P W r).card := Finset.sum_le_sum fun r _ ↦ by
                have hpos : 1 ≤ (rowClasses P W r).card := Finset.card_pos.2 (hy.1 r)
                by_cases hr : r ∈ I₂
                · simp only [hr, ↓reduceIte]; exact (Finset.mem_filter.1 hr).2
                · simp only [hr, ↓reduceIte]; omega
        rw [sum_card_rowClasses] at hsum; dsimp [W] at hsum
        have := (hminus_sub i (by omega)).2.2; omega
      let copR : Finset (Fin k) := boardCopRows P (Bminus i)
      have hdiff_ne : (copR \ I₂).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h)
        have := hmany_cops i (by omega); have := P.ht1; dsimp [copR] at *; omega
      obtain ⟨r, hr⟩ := hdiff_ne
      obtain ⟨hrcop, hrnot⟩ := Finset.mem_sdiff.1 hr
      obtain ⟨p, u, hp, rfl⟩ := (mem_boardCopRows P (Bminus i) r).1 hrcop
      have hcard1 : (rowClasses P W u.row).card = 1 := by
        have hpos : 1 ≤ (rowClasses P W u.row).card := Finset.card_pos.2 (hy.1 u.row)
        have hlt2 : ¬ 2 ≤ (rowClasses P W u.row).card := fun h ↦
          hrnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        omega
      obtain ⟨C, hC⟩ := Finset.card_eq_one.1 hcard1
      have hmem : gridClass P u ∈ rowClasses P W u.row :=
        (mem_rowClasses P).2 ⟨(mem_boardClasses P _ _).2 ⟨p, u, Or.inl hp, rfl⟩, classRow_mk P _⟩
      rw [hC, Finset.mem_singleton] at hmem
      subst hmem
      exact ⟨y, u.row, gridClass P u, hy, (mem_boardCopClasses P _ _).2 ⟨p, u, hp, rfl⟩, hC⟩
    let ySeq : ℕ → Fin k → ℕ := fun i ↦
      if hi : i ≤ m then Classical.choose (hpin_ex i hi) else fun _ ↦ 0
    let rPin : ℕ → Fin k := fun i ↦
      if hi : i ≤ m then Classical.choose (Classical.choose_spec (hpin_ex i hi)) else ⟨0, by omega⟩
    let cPin : ℕ → GridClass P := fun i ↦
      if hi : i ≤ m then
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hpin_ex i hi)))
      else gridClass P ⟨⟨0, by omega⟩, ⟨0, by have := P.two_le_totalLen; omega⟩⟩
    have hspec : ∀ i (hi : i ≤ m),
        IsTorusCordon P (boardClasses P (Bminus i)) (ySeq i) ∧
        cPin i ∈ boardCopClasses P (Bminus i) ∧
        rowClasses P (boardClasses P (Bminus i)) (rPin i) = {cPin i} := fun i hi ↦ by
      simp only [ySeq, rPin, cPin, hi, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpin_ex i hi)))
    -- Cop classes monotonically shrink: `i ≤ j ≤ m → boardCopClasses (Bminus j) ⊆ boardCopClasses
    -- (Bminus i)`!
    have hcop_mono : ∀ i j, i ≤ j → j ≤ m →
        boardCopClasses P (Bminus j) ⊆ boardCopClasses P (Bminus i) := by
      intro i j hij hj; induction j with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact Finset.Subset.rfl
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact Finset.Subset.rfl
        · have h1 := (hcops_step (j + 1) (by omega)).1
          rw [(hcops_step j (by omega)).2] at h1; exact h1.trans (ih (by omega) (by omega))
    -- Therefore revisited pinned rows ALWAYS have the SAME pinned cop class `cPin`!
    have hpin_agree : ∀ i ≤ m, ∀ j ≤ m, rPin i = rPin j → cPin i = cPin j := by
      have hle : ∀ a b, a ≤ b → b ≤ m → rPin a = rPin b → cPin a = cPin b := by
        intro a b hab hb hr
        have hCb : cPin b ∈ boardCopClasses P (Bminus a) :=
          hcop_mono a b hab hb (hspec b hb).2.1
        have hCbW : cPin b ∈ boardClasses P (Bminus a) := by
          obtain ⟨p, u, hp, hgu⟩ := (mem_boardCopClasses P _ _).1 hCb
          exact (mem_boardClasses P _ _).2 ⟨p, u, Or.inl hp, hgu⟩
        have hCb_row : classRow P (cPin b) = rPin a := by
          rw [hr]; exact ((mem_rowClasses P).1 (by rw [(hspec b hb).2.2]; simp)).2
        have hmemA : cPin b ∈ rowClasses P (boardClasses P (Bminus a)) (rPin a) :=
          (mem_rowClasses P).2 ⟨hCbW, hCb_row⟩
        rw [(hspec a (by omega)).2.2, Finset.mem_singleton] at hmemA
        exact hmemA.symm
      intro i hi j hj hr; rcases le_total i j with h | h
      · exact hle i j h hj hr
      · exact (hle j i h hi hr.symm).symm
    let aTable : Fin k → ℕ := fun r ↦
      if h : ∃ i ≤ m, rPin i = r then classMod P (cPin (Classical.choose h)) else 0
    have hpin_bound := pinning_bound (by omega : 1 ≤ k) hJ P.rowPeriod aTable
      P.rowPeriod_dvd_fullPeriod P.six_k_mul_diam_lt_rowPeriod ySeq rPin
      (fun i hi r₁ r₂ ↦ (hspec i hi).1.2.2 r₁ r₂)
      (fun i hi r ↦ by
        have hy1 : IsTorusCordon P (boardClasses P (B (i + 1))) (ySeq i) :=
          (hspec i (by omega)).1.mono (hminus_sub i (by omega)).2.1
        have hy2 : IsTorusCordon P (boardClasses P (B (i + 1))) (ySeq (i + 1)) :=
          (hspec (i + 1) (by omega)).1.mono (hminus_sub (i + 1) (by omega)).1
        exact (torusCordon_agree_on_single_rows P (hcard_B (i + 1)) hy1 hy2).2 r)
      (fun i hi ↦ by
        have hex : ∃ j ≤ m, rPin j = rPin i := ⟨i, hi, rfl⟩
        have hce : cPin (Classical.choose hex) = cPin i :=
          hpin_agree _ (Classical.choose_spec hex).1 i hi (Classical.choose_spec hex).2
        have hm1 : ySeq i (rPin i) % P.rowPeriod (rPin i) = classMod P (cPin i) :=
          (hspec i hi).1.2.1 (rPin i) (cPin i) (hspec i hi).2.2
        have hltC : classMod P (cPin i) < P.rowPeriod (rPin i) := by
          have hcr : classRow P (cPin i) = rPin i :=
            ((mem_rowClasses P).1 (by rw [(hspec i hi).2.2]; simp)).2
          rw [← hcr]; exact classMod_lt P _
        dsimp [aTable]; simp only [hex, ↓reduceDIte]; rw [hce, hm1, Nat.mod_eq_of_lt hltC])
    intro r
    have hd0 : torDist P.fullPeriod (yStart r) (ySeq 0 r) ≤ 2 * (2 * k - 1) :=
      (torusCordon_agree_on_single_rows P (hcard_B 0) hyStart
        ((hspec 0 (Nat.zero_le m)).1.mono (hminus_sub 0 (Nat.zero_lt_succ m)).1)).2 r
    have hdm : torDist P.fullPeriod (ySeq m r) (yEnd r) ≤ 2 * (2 * k - 1) :=
      (torusCordon_agree_on_single_rows P (hcard_B (m + 1))
        ((hspec m le_rfl).1.mono (hminus_sub m (Nat.lt_succ_self m)).2.1) hyEnd).2 r
    have hmid := hpin_bound m le_rfl r
    calc torDist P.fullPeriod (yStart r) (yEnd r)
        ≤ torDist P.fullPeriod (yStart r) (ySeq 0 r) +
          torDist P.fullPeriod (ySeq 0 r) (yEnd r) := torDist_triangle hJ _ _ _
      _ ≤ torDist P.fullPeriod (yStart r) (ySeq 0 r) +
          (torDist P.fullPeriod (ySeq 0 r) (ySeq m r) +
            torDist P.fullPeriod (ySeq m r) (yEnd r)) :=
          Nat.add_le_add_left (torDist_triangle hJ _ _ _) _
      _ ≤ 2 * (2 * k - 1) + ((3 * k - 1) * (2 * k - 1) + 2 * (2 * k - 1)) :=
          Nat.add_le_add hd0 (Nat.add_le_add hmid hdm)
      _ = (3 * k + 3) * (2 * k - 1) := by
          have : 3 * k - 1 + 4 = 3 * k + 3 := by omega
          nlinarith

/-- **Formalization Note Counterexample for Claim `clm:only-constant-rows-per-round`**
(`arXiv:2407.17947`, `arxiv.tex:3060–3069`, `arxiv.tex:3156–3166`): for every `C : ℕ`, there exist
`k, t` (`5 * t + 5 ≤ 2 * k`), `P : GridCompParams k t`, and a valid single-slot update sequence
`B, Bminus` satisfying all hypotheses of `only_constant_rows_per_round`, `ValidBoard`, and
`2 * k ≤ 5 * (boardCopRows P (Bminus i)).card`, whose torus `t`-virtual cordons drift by `> C * k`
(`Ω(k²)`), justifying the unconditional `(3 * k + 3) * (2 * k - 1)` bound above. -/
theorem only_constant_rows_per_round_linear_drift_counterexample (C : ℕ) :
    ∃ (k t m : ℕ) (P : GridCompParams k t)
      (B Bminus : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen))
      (yStart yEnd : Fin k → ℕ) (r : Fin k),
      5 * t + 5 ≤ 2 * k ∧
      (∀ i ≤ m, ValidBoard (cylGrid k P.totalLen) (B i)) ∧
      (∀ i < m, ValidBoard (cylGrid k P.totalLen) (Bminus i)) ∧
      (∀ i < m, ∃ slot u N,
        Bminus i = Function.update (B i) slot none ∧
        B (i + 1) = Function.update (Bminus i) slot (some (.roadblock u N))) ∧
      (∀ i < m, boardClasses P (Bminus i) ⊆ boardClasses P (B i) ∧
        boardClasses P (Bminus i) ⊆ boardClasses P (B (i + 1)) ∧
        (boardClasses P (Bminus i)).card ≤ k + t - 1) ∧
      (∀ i < m, boardCopClasses P (Bminus i) ⊆ boardCopClasses P (B i) ∧
        boardCopClasses P (B (i + 1)) = boardCopClasses P (Bminus i)) ∧
      (∀ i < m, IsTCritical P (boardClasses P (Bminus i))) ∧
      (∀ i < m, t ≤ (boardCopRows P (Bminus i)).card ∧
        2 * k ≤ 5 * (boardCopRows P (Bminus i)).card) ∧
      IsTorusCordon P (boardClasses P (B 0)) yStart ∧
      IsTorusCordon P (boardClasses P (B m)) yEnd ∧
      C * k < torDist P.fullPeriod (yStart r) (yEnd r) := by
  classical
  let q : ℕ := C + 2; let k : ℕ := 5 * q; let t : ℕ := 2 * q - 1; let c : ℕ := 2 * q
  let D : ℕ := 2 * k - 1
  have hk : 3 ≤ k := by omega
  have ⟨ht1, htk⟩ : 1 ≤ t ∧ t ≤ k - 1 := by omega
  obtain ⟨p, _, hp_ge, hp_cop_f, hp_cop⟩ :=
    exists_pairwise_coprime_in_half_interval hk (le_refl (4 * k ^ 2 * (4 * k).factorial))
  let P : GridCompParams k t := ⟨hk, ht1, htk, p, hp_ge, hp_cop_f, hp_cop⟩
  have hJ := P.fullPeriod_pos
  have htD_lt_int : P.fLen + t * D < P.intLen := by
    have h1 := (Nat.mul_le_mul_left (2 * k)
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ k))).trans P.intLen_ge
    have h2 : t * D ≤ k * (2 * k) := Nat.mul_le_mul (by omega) (by omega)
    rw [P.fLen_eq]; nlinarith
  have htD_lt_full : P.fLen + t * D < P.fullPeriod := by have := P.two_mul_intLen; omega
  have hlt_tot : ∀ x ≤ t * D, P.fLen + x + 1 < P.totalLen := fun x hx ↦ by
    have := P.totalLen_eq; have := P.two_mul_intLen; have := P.fLen_eq; omega
  have hlt_row : ∀ (r : Fin k) (x : ℕ), x ≤ t * D → P.fLen + x < P.rowPeriod r := fun r x hx ↦ by
    have h6 := P.six_k_mul_diam_lt_rowPeriod r; have hD : 1 ≤ D := by omega
    have h1 : x ≤ k * D := hx.trans (Nat.mul_le_mul_right D (by omega))
    have h2 : P.fLen ≤ 4 * k * D := by rw [P.fLen_eq]; exact Nat.le_mul_of_pos_right _ hD
    have h4 : P.fLen + x ≤ 5 * k * D := by linarith
    exact lt_of_le_of_lt (h4.trans (by dsimp [D]; nlinarith)) h6
  let N0 : Finset ℕ := {0, 1}
  let mkP (r : Fin k) (x : ℕ) : GridPos k P.totalLen :=
    ⟨r, ⟨P.fLen + min x (t * D), by have := hlt_tot _ (Nat.min_le_right x (t * D)); omega⟩⟩
  have hmkP_col : ∀ r x, x ≤ t * D → (mkP r x).col.val = P.fLen + x := fun r x hx ↦ by
    simp [mkP, hx]
  have hmkP_deg : ∀ r x, (cylGrid k P.totalLen).degree (mkP r x) = 4 := fun r x ↦
    cylGrid_degree_interior hk (mkP r x) (by dsimp [mkP]; rw [P.fLen_eq]; omega)
      (by dsimp [mkP]; have := hlt_tot _ (Nat.min_le_right x (t * D)); omega)
  have hmkP_mod : ∀ r x, x ≤ t * D → classMod P (gridClass P (mkP r x)) = P.fLen + x :=
    fun r x hx ↦ by
      rw [classMod_mk, show (mkP r x).row = r from rfl, hmkP_col r x hx]
      exact Nat.mod_eq_of_lt (hlt_row r x hx)
  have hcordon_of_mem : ∀ (W : Finset (GridClass P)) (s₀ : ℕ) (xOf : Fin k → ℕ),
      (∀ r, s₀ * D ≤ xOf r ∧ xOf r ≤ (s₀ + 1) * D) → (s₀ + 1) * D ≤ t * D →
      (∀ r, gridClass P (mkP r (xOf r)) ∈ W) →
      IsTorusCordon P W (fun r ↦ P.fLen + xOf r) := fun W s₀ xOf hxb hs1 hmem ↦ by
    refine ⟨fun r ↦ ⟨gridClass P (mkP r (xOf r)), (mem_rowClasses P).2 ⟨hmem r, classRow_mk P _⟩⟩,
      fun r C hC ↦ ?_, fun r₁ r₂ ↦ ?_⟩
    · have hmemr := (Finset.mem_singleton.1 (hC ▸ (mem_rowClasses P).2 ⟨hmem r, classRow_mk P _⟩))
      rw [← hmemr, hmkP_mod r (xOf r) ((hxb r).2.trans hs1)]
      exact Nat.mod_eq_of_lt (hlt_row r _ ((hxb r).2.trans hs1))
    · have := (hxb r₁).1; have := (hxb r₁).2; have := (hxb r₂).1; have := (hxb r₂).2
      have hD_exp : (s₀ + 1) * D = s₀ * D + D := by ring
      rcases le_total (xOf r₁) (xOf r₂) with hle | hle
      · exact (torDist_le_sub hJ (by dsimp; omega)).trans (by dsimp [D] at *; omega)
      · rw [torDist_comm]
        exact (torDist_le_sub hJ (by dsimp; omega)).trans (by dsimp [D] at *; omega)
  let buf : Fin (k + t) := ⟨k + t - 1, by omega⟩
  let slotRow (s : ℕ) (sl : Fin (k + t)) : Fin k :=
    if h1 : sl.val < k then ⟨sl.val, h1⟩
    else let j := sl.val - k
      if h2 : j < s then ⟨j, by omega⟩
      else if h3 : j + 2 < k then ⟨j + 2, h3⟩ else ⟨0, by omega⟩
  let phaseMidState (s u : ℕ) : CRBlockingPos (k + t) (GridPos k P.totalLen) := fun p ↦
    if _h1 : p.val < c then some (.cop (mkP ⟨p.val, by omega⟩ (p.val * D)))
    else if p.val < k + t - 1 then
      some (.roadblock (mkP (slotRow s p) (if p.val - c < u then (s + 1) * D else s * D)) N0)
    else none
  let P_len : ℕ := k - 1
  let op (idx : ℕ) : Fin (k + t) × GridPos k P.totalLen :=
    let s := idx / P_len; let u := idx % P_len
    if _hu : u < k - 2 then
      let sl : Fin (k + t) := ⟨c + u, by omega⟩; (sl, mkP (slotRow s sl) ((s + 1) * D))
    else (⟨k + min s (t - 2), by omega⟩, mkP ⟨min s (k - 1), by omega⟩ ((s + 1) * D))
  let stateAt : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen) := Nat.rec (phaseMidState 0 0)
    fun idx prev ↦ Function.update prev (op idx).1 (some (.roadblock (op idx).2 N0))
  have hstate_succ : ∀ idx, stateAt (idx + 1) =
      Function.update (stateAt idx) (op idx).1 (some (.roadblock (op idx).2 N0)) := fun _ ↦ rfl
  let L : ℕ := (t - 1) * P_len; let m : ℕ := 2 * L
  let dummyU : ℕ → GridPos k P.totalLen := Nat.rec (mkP ⟨c, by omega⟩ 0) fun idx _ ↦ (op idx).2
  have hdummy_succ : ∀ idx, dummyU (idx + 1) = (op idx).2 := fun _ ↦ rfl
  let B : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen) := fun i ↦
    Function.update (stateAt (i / 2)) buf
      (some (.roadblock (if i % 2 = 0 then dummyU (i / 2) else (op (i / 2)).2) N0))
  let Bminus : ℕ → CRBlockingPos (k + t) (GridPos k P.totalLen) := fun i ↦
    if i % 2 = 0 then stateAt (i / 2) else Function.update (B i) (op (i / 2)).1 none
  have hop_ne_buf : ∀ idx, (op idx).1 ≠ buf := fun idx h ↦ by
    have hv := congrArg Fin.val h; dsimp [op, buf] at hv
    have := Nat.min_le_right (idx / P_len) (t - 2); split_ifs at hv <;> dsimp at hv <;> omega
  have hstate_eq : ∀ idx ≤ L, stateAt idx = phaseMidState (idx / P_len) (idx % P_len) := by
    intro idx; induction idx with
    | zero => intro _; change phaseMidState 0 0 = _; simp
    | succ idx ih =>
      intro hidx
      have hP_pos : 0 < P_len := by omega
      have hs_lt : idx / P_len < t - 1 :=
        (Nat.div_lt_iff_lt_mul hP_pos).2 (Nat.lt_of_succ_le hidx)
      let s := idx / P_len; let u := idx % P_len; have hu_lt : u < P_len := Nat.mod_lt idx hP_pos
      funext p; rw [hstate_succ, Function.update_apply, ih (by omega)]
      change (if p = (op idx).1 then some (.roadblock (op idx).2 N0) else phaseMidState s u p) =
        phaseMidState ((idx + 1) / P_len) ((idx + 1) % P_len) p
      by_cases hu : u < k - 2
      · have hu1 : (idx + 1) % P_len = u + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P_len)]
          exact Nat.mod_eq_of_lt (by dsimp [u, P_len] at *; omega)
        have hs1 : (idx + 1) / P_len = s := by
          have h2 : idx + 1 = (u + 1) + P_len * s := by
            have hdm : P_len * s + u = idx := Nat.div_add_mod idx P_len; omega
          rw [h2, Nat.add_mul_div_left _ _ hP_pos, Nat.div_eq_of_lt (by dsimp [P_len] at *; omega),
            zero_add]
        rw [hs1, hu1]; have hu' : idx % P_len < k - 2 := hu
        have hop_sl : (op idx).1 = ⟨c + u, by omega⟩ := by
          dsimp [op, s, u]; simp only [hu', ↓reduceDIte]
        have hop_u : (op idx).2 = mkP (slotRow s ⟨c + u, by omega⟩) ((s + 1) * D) := by
          dsimp [op, s, u]; simp only [hu', ↓reduceDIte]
        by_cases hp : p = (op idx).1
        · subst hp; simp only [↓reduceIte, hop_u]; rw [hop_sl]; dsimp [phaseMidState]
          simp only [show ¬ (c + u < c) by omega, ↓reduceDIte, show c + u < k + t - 1 by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, show u < u + 1 by omega]
        · simp only [hp, ↓reduceIte]; dsimp [phaseMidState]
          by_cases h1 : p.val < c; · simp only [h1, ↓reduceDIte]
          by_cases h2 : p.val < k + t - 1
          · have hne : p.val - c ≠ u := fun h ↦ hp (Fin.ext (by
              have := congrArg Fin.val hop_sl; dsimp at this; omega))
            simp only [h1, ↓reduceDIte, h2, ↓reduceIte,
              show (p.val - c < u + 1) ↔ (p.val - c < u) by omega]
          · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      · have hu_eq : u = k - 2 := by dsimp [P_len] at hu_lt; omega
        have h2 : idx + 1 = (s + 1) * P_len := by
          have hdm : P_len * s + u = idx := Nat.div_add_mod idx P_len
          have hmul : P_len * s + P_len = (s + 1) * P_len := by ring
          dsimp [P_len] at *; omega
        rw [h2, Nat.mul_div_left _ hP_pos, Nat.mul_mod_left]
        have hu' : ¬ (idx % P_len < k - 2) := hu
        have hnk : ¬ (k + s < k) := Nat.not_lt.2 (Nat.le_add_right k s)
        have hnc : ¬ (k + s < c) := by dsimp [c, k]; omega
        have hkt1 : k + s < k + t - 1 := by omega
        have hsub_lt : k + s - k < s + 1 := by
          rw [Nat.add_sub_cancel_left]; exact Nat.lt_succ_self s
        have hop_sl : (op idx).1 = ⟨k + s, by omega⟩ := Fin.ext (by
          dsimp [op, s, u]; simp only [hu', ↓reduceDIte]
          exact congrArg (k + ·) (Nat.min_eq_left (by omega)))
        have hop_u : (op idx).2 = mkP ⟨s, by omega⟩ ((s + 1) * D) := by
          dsimp [op, s, u]; simp only [hu', ↓reduceDIte]
          exact congrArg (fun z : Fin k ↦ mkP z ((s + 1) * D))
            (Fin.ext (Nat.min_eq_left (by omega : s ≤ k - 1)))
        by_cases hp : p = (op idx).1
        · subst hp; simp only [↓reduceIte, hop_u]; rw [hop_sl]; dsimp [phaseMidState]
          have hsr : slotRow (s + 1) ⟨k + s, by omega⟩ = ⟨s, by omega⟩ := Fin.ext (by
            dsimp [slotRow]; simp only [hnk, ↓reduceDIte, hsub_lt]
            exact Nat.add_sub_cancel_left k s)
          simp only [hnc, ↓reduceDIte, hkt1, ↓reduceIte, hsr]
        · simp only [hp, ↓reduceIte]; dsimp [phaseMidState]
          by_cases h1 : p.val < c; · simp only [h1, ↓reduceDIte]
          by_cases h2 : p.val < k + t - 1
          · have hsr : slotRow (s + 1) p = slotRow s p := by
              dsimp [slotRow]; by_cases hpk : p.val < k; · simp only [hpk, ↓reduceDIte]
              have hne_s : p.val - k ≠ s := fun h ↦ hp (Fin.ext (by
                have := congrArg Fin.val hop_sl; dsimp at this; omega))
              simp only [hpk, ↓reduceDIte, show (p.val - k < s + 1) ↔ (p.val - k < s) by omega]
            have hlt_u : (p.val - c < u) ↔ True := iff_true_intro (by omega)
            simp only [h1, ↓reduceDIte, h2, ↓reduceIte, hsr, hlt_u]
          · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  have hBminus_buf : ∀ idx ≤ L, stateAt idx buf = none := fun idx hidx ↦ by
    rw [hstate_eq idx hidx]; dsimp [phaseMidState, buf]
    simp only [show ¬ (k + t - 1 < c) by omega, ↓reduceDIte, Nat.lt_irrefl, ↓reduceIte]
  have hslot_step : ∀ i < m, ∃ slot u N,
      Bminus i = Function.update (B i) slot none ∧
      B (i + 1) = Function.update (Bminus i) slot (some (.roadblock u N)) := by
    intro i hi; have hi_div : i / 2 ≤ L := by dsimp [m] at hi; omega
    by_cases hev : i % 2 = 0
    · refine ⟨buf, (op (i / 2)).2, N0, ?_, ?_⟩
      · dsimp [B, Bminus]; simp only [hev, ↓reduceIte]; funext p; by_cases hp : p = buf
        · subst hp; rw [Function.update_self, hBminus_buf (i / 2) hi_div]
        · rw [Function.update_of_ne hp, Function.update_of_ne hp]
      · dsimp [B, Bminus]
        simp [hev, show (i + 1) % 2 = 1 by omega, show (i + 1) / 2 = i / 2 by omega]
    · have hev1 : i % 2 = 1 := by omega
      have hne := hop_ne_buf (i / 2)
      refine ⟨(op (i / 2)).1, (op (i / 2)).2, N0, by dsimp [Bminus]; simp [hev1], ?_⟩
      dsimp [B, Bminus]
      simp only [hev1, show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega,
        ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      funext p; rw [hstate_succ, hdummy_succ]
      by_cases hp1 : p = (op (i / 2)).1
      · subst hp1; rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
      · by_cases hp2 : p = buf
        · subst hp2; rw [Function.update_self, Function.update_of_ne hne.symm,
            Function.update_of_ne hne.symm, Function.update_self]
        · simp only [Function.update_apply, hp1, hp2, ↓reduceIte]
  have hop_mkP : ∀ idx, ∃ r x, (op idx).2 = mkP r x := fun idx ↦ by
    dsimp [op]; by_cases h : idx % P_len < k - 2
    · exact ⟨slotRow (idx / P_len) ⟨c + idx % P_len, by omega⟩, (idx / P_len + 1) * D,
        by simp only [h, ↓reduceDIte]⟩
    · exact ⟨⟨min (idx / P_len) (k - 1), by omega⟩, (idx / P_len + 1) * D,
        by simp only [h, ↓reduceDIte]⟩
  have hdummy_mkP : ∀ idx, ∃ r x, dummyU idx = mkP r x := fun idx ↦ by
    cases idx with | zero => exact ⟨_, _, rfl⟩ | succ n => exact hop_mkP n
  have hvalid_B : ∀ i ≤ m, ValidBoard (cylGrid k P.totalLen) (B i) := by
    intro i hi; rw [validBoard_iff]; intro p u N hp; dsimp [B] at hp
    have hi_div : i / 2 ≤ L := by dsimp [m] at hi; omega
    by_cases hp_buf : p = buf
    · subst hp_buf; rw [Function.update_self] at hp; cases hp
      obtain ⟨r, x, hx⟩ : ∃ r x,
          (if i % 2 = 0 then dummyU (i / 2) else (op (i / 2)).2) = mkP r x := by
        split_ifs <;> [exact hdummy_mkP _; exact hop_mkP _]
      rw [hx, hmkP_deg]; exact ⟨⟨0, by decide⟩, by decide, ⟨1, by decide⟩⟩
    · rw [Function.update_of_ne hp_buf, hstate_eq _ hi_div] at hp; dsimp [phaseMidState] at hp
      by_cases h1 : p.val < c; · simp only [h1, ↓reduceDIte] at hp; cases hp
      by_cases h2 : p.val < k + t - 1
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte] at hp; cases hp
        rw [hmkP_deg]; exact ⟨⟨0, by decide⟩, by decide, ⟨1, by decide⟩⟩
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte] at hp; cases hp
  have hvalid_Bm : ∀ i < m, ValidBoard (cylGrid k P.totalLen) (Bminus i) := fun i hi ↦ by
    obtain ⟨slot, _, _, h1, _⟩ := hslot_step i hi; rw [validBoard_iff]; intro p u N hp
    rw [h1, Function.update_apply] at hp; split_ifs at hp
    exact (validBoard_iff.1 (hvalid_B i (by omega))) p u N hp
  have hperm_eq : ∀ (X Y : CRBlockingPos (k + t) (GridPos k P.totalLen))
      (σ : Equiv.Perm (Fin (k + t))), (∀ p, X (σ p) = Y p) →
      boardClasses P X = boardClasses P Y ∧ boardCopRows P X = boardCopRows P Y := fun X Y σ hσ ↦ by
    constructor <;> [ext z; ext z] <;>
      [simp only [mem_boardClasses]; simp only [mem_boardCopRows]] <;>
      exact ⟨fun ⟨p, u, hp, e⟩ ↦ ⟨σ.symm p, u, by rwa [← Equiv.apply_symm_apply σ p, hσ] at hp, e⟩,
        fun ⟨p, u, hp, e⟩ ↦ ⟨σ p, u, by rwa [← hσ p] at hp, e⟩⟩
  have hBm_odd_perm : ∀ i < m, i % 2 = 1 →
      ∀ p, Bminus i (Equiv.swap buf (op (i / 2)).1 p) = stateAt (i / 2 + 1) p := by
    intro i hi hev p; have hi_div : i / 2 ≤ L := by dsimp [m] at hi; omega
    have hne := (hop_ne_buf (i / 2)).symm
    have hBm_eq : Bminus i = Function.update
        (Function.update (stateAt (i / 2)) buf (some (.roadblock (op (i / 2)).2 N0)))
        (op (i / 2)).1 none := by dsimp [Bminus, B]; simp [hev]
    rw [hBm_eq, hstate_succ]
    by_cases hp1 : p = buf
    · subst hp1; rw [Equiv.swap_apply_left, Function.update_of_ne hne, Function.update_self,
        hBminus_buf (i / 2) hi_div]
    · by_cases hp2 : p = (op (i / 2)).1
      · subst hp2; rw [Equiv.swap_apply_right, Function.update_of_ne hne,
          Function.update_self, Function.update_self]
      · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Function.update_of_ne hp2,
          Function.update_of_ne hp1, Function.update_of_ne hp2]
  have hcop_rows_state : ∀ idx ≤ L,
      boardCopRows P (stateAt idx) = Finset.univ.filter (fun r : Fin k ↦ r.val < c) := by
    intro idx hidx; ext r
    simp only [mem_boardCopRows, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hstate_eq idx hidx]; constructor
    · rintro ⟨p, u, hp, rfl⟩; dsimp [phaseMidState] at hp
      split_ifs at hp with h1 _h2 <;> [(cases hp; exact h1); cases hp; cases hp]
    · intro hr; refine ⟨⟨r.val, by omega⟩, mkP r (r.val * D), ?_, rfl⟩
      dsimp [phaseMidState]; simp only [hr]; rfl
  have hcop_rows_Bm : ∀ i < m, t ≤ (boardCopRows P (Bminus i)).card ∧
      2 * k ≤ 5 * (boardCopRows P (Bminus i)).card := by
    intro i hi; have hi_div : i / 2 + 1 ≤ L := by dsimp [m] at hi; omega
    have hBm_cop : boardCopRows P (Bminus i) = Finset.univ.filter (fun r : Fin k ↦ r.val < c) := by
      by_cases hev : i % 2 = 0
      · rw [show Bminus i = stateAt (i / 2) by dsimp [Bminus]; simp [hev],
          hcop_rows_state _ (by omega)]
      · rw [(hperm_eq _ _ _ (hBm_odd_perm i hi (by omega))).2, hcop_rows_state _ hi_div]
    have hbij : Finset.univ.filter (fun r : Fin k ↦ r.val < c) =
        (Finset.univ : Finset (Fin c)).image (fun j : Fin c ↦ ⟨j.val, by omega⟩) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hBm_cop, hbij, Finset.card_image_of_injective Finset.univ
      (f := fun j : Fin c ↦ (⟨j.val, by omega⟩ : Fin k)) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))]
    simp; omega
  let xPhase (s u : ℕ) (r : Fin k) : ℕ :=
    if r.val = s + 1 then (s + 1) * D else if r.val = s then s * D
    else if r.val < c then
      let j := if r.val < s then r.val else r.val - 2
      if k + j - c < u then (s + 1) * D else s * D
    else if r.val - c < u then (s + 1) * D else s * D
  have hphase_cordon : ∀ (s u : ℕ) (hs : s ≤ t - 1) (hu : u ≤ k - 2), s < t - 1 ∨ u = 0 →
      IsTorusCordon P (boardClasses P (phaseMidState s u)) (fun r ↦ P.fLen + xPhase s u r) := by
    intro s u hs hu hsu
    have hD_exp : (s + 1) * D = s * D + D := by ring
    refine hcordon_of_mem _ s (xPhase s u) (fun r ↦ by dsimp [xPhase]; split_ifs <;> omega)
      (Nat.mul_le_mul_right D (by rcases hsu with h | rfl <;> omega)) fun r ↦ ?_
    by_cases hrs1 : r.val = s + 1
    · rw [show xPhase s u r = (s + 1) * D by dsimp [xPhase]; simp [hrs1]]
      refine (mem_boardClasses P _ _).2 ⟨⟨s + 1, by omega⟩, _, Or.inl ?_, rfl⟩
      dsimp [phaseMidState]; simp only [show s + 1 < c by omega, ↓reduceDIte]
      rw [show (⟨s + 1, by omega⟩ : Fin k) = r from Fin.ext hrs1.symm]
    · by_cases hrs0 : r.val = s
      · rw [show xPhase s u r = s * D by dsimp [xPhase]; simp [hrs0]]
        refine (mem_boardClasses P _ _).2 ⟨⟨s, by omega⟩, _, Or.inl ?_, rfl⟩
        dsimp [phaseMidState]; simp only [show s < c by omega, ↓reduceDIte]
        rw [show (⟨s, by omega⟩ : Fin k) = r from Fin.ext hrs0.symm]
      · by_cases hrc : r.val < c
        · let j : ℕ := if r.val < s then r.val else r.val - 2
          have hj_lt : j < t - 1 := by dsimp [j]; split_ifs <;> omega
          let sl : Fin (k + t) := ⟨k + j, by omega⟩
          have hsr : slotRow s sl = r := by
            dsimp [slotRow, sl]; simp only [show ¬ (k + j < k) by omega, ↓reduceDIte]
            dsimp [j]; split_ifs <;> ext <;> dsimp <;> omega
          rw [show xPhase s u r = if k + j - c < u then (s + 1) * D else s * D by
            dsimp [xPhase]; simp [hrs1, hrs0, hrc, j]]
          refine (mem_boardClasses P _ _).2 ⟨sl, _, Or.inr ⟨N0, ?_⟩, rfl⟩
          dsimp [phaseMidState, sl]; simp only [show ¬ (k + j < c) by omega, ↓reduceDIte,
            show k + j < k + t - 1 by omega, ↓reduceIte]; rw [hsr]
        · rw [show xPhase s u r = if r.val - c < u then (s + 1) * D else s * D by
            dsimp [xPhase]; simp [hrs1, hrs0, hrc]]
          refine (mem_boardClasses P _ _).2 ⟨⟨r.val, by omega⟩, _, Or.inr ⟨N0, ?_⟩, rfl⟩
          dsimp [phaseMidState]
          simp only [hrc, show r.val < k + t - 1 by omega, ↓reduceIte]
          rw [show slotRow s ⟨r.val, by omega⟩ = r by simp [slotRow, r.isLt]]
  have hcrit_Bm : ∀ i < m, IsTCritical P (boardClasses P (Bminus i)) := by
    intro i hi; have hP_pos : 0 < P_len := by omega
    by_cases hev : i % 2 = 0
    · have hdiv : i / 2 < L := by dsimp [m] at hi; omega
      have hs : (i / 2) / P_len < t - 1 := (Nat.div_lt_iff_lt_mul hP_pos).2 hdiv
      have hu : (i / 2) % P_len ≤ k - 2 := by
        have := Nat.mod_lt (i / 2) hP_pos; dsimp [P_len] at *; omega
      rw [show Bminus i = stateAt (i / 2) by dsimp [Bminus]; simp [hev], hstate_eq _ hdiv.le]
      exact ⟨_, hphase_cordon _ _ hs.le hu (Or.inl hs)⟩
    · have hidx1 : i / 2 + 1 ≤ L := by dsimp [m] at hi; omega
      rw [(hperm_eq _ _ _ (hBm_odd_perm i hi (by omega))).1, hstate_eq _ hidx1]
      have hu : (i / 2 + 1) % P_len ≤ k - 2 := by
        have := Nat.mod_lt (i / 2 + 1) hP_pos; dsimp [P_len] at *; omega
      by_cases hlt : i / 2 + 1 < L
      · have hs : (i / 2 + 1) / P_len < t - 1 := (Nat.div_lt_iff_lt_mul hP_pos).2 hlt
        exact ⟨_, hphase_cordon _ _ hs.le hu (Or.inl hs)⟩
      · rw [show i / 2 + 1 = (t - 1) * P_len by dsimp [L] at hidx1 hlt; omega,
          Nat.mul_div_left _ hP_pos, Nat.mul_mod_left]
        exact ⟨_, hphase_cordon (t - 1) 0 le_rfl (Nat.zero_le _) (Or.inr rfl)⟩
  have hsub_of_upd_none : ∀ (X : CRBlockingPos (k + t) (GridPos k P.totalLen)) slot,
      boardClasses P (Function.update X slot none) ⊆ boardClasses P X ∧
      boardCopClasses P (Function.update X slot none) ⊆ boardCopClasses P X := fun X slot ↦
    ⟨fun _ hC ↦ by
      obtain ⟨p, u, hp, rfl⟩ := (mem_boardClasses P _ _).1 hC
      have hne : p ≠ slot := fun h ↦ by
        subst h; rw [Function.update_self] at hp; rcases hp with hp | ⟨_, hp⟩ <;> cases hp
      exact (mem_boardClasses P X _).2 ⟨p, u, by rwa [Function.update_of_ne hne] at hp, rfl⟩,
    fun _ hC ↦ by
      obtain ⟨p, u, hp, rfl⟩ := (mem_boardCopClasses P _ _).1 hC
      have hne : p ≠ slot := fun h ↦ by subst h; rw [Function.update_self] at hp; cases hp
      exact (mem_boardCopClasses P X _).2 ⟨p, u, by rwa [Function.update_of_ne hne] at hp, rfl⟩⟩
  have hsub_of_upd_rb : ∀ (X : CRBlockingPos (k + t) (GridPos k P.totalLen)) slot u N,
      X slot = none →
      boardClasses P X ⊆ boardClasses P (Function.update X slot (some (.roadblock u N))) ∧
      boardCopClasses P (Function.update X slot (some (.roadblock u N))) =
        boardCopClasses P X := fun X slot u N hnone ↦ by
    refine ⟨fun C hC ↦ ?_, ?_⟩
    · obtain ⟨p, v, hv, rfl⟩ := (mem_boardClasses P X C).1 hC
      have hp : p ≠ slot := fun h ↦ by subst h; rcases hv with hv | ⟨_, hv⟩ <;> simp [hnone] at hv
      exact (mem_boardClasses P _ _).2 ⟨p, v, by rwa [Function.update_of_ne hp], rfl⟩
    · ext C; simp only [mem_boardCopClasses, Function.update_apply]; constructor
      · rintro ⟨p, v, hv, rfl⟩; split_ifs at hv <;> [simp at hv; exact ⟨p, v, hv, rfl⟩]
      · rintro ⟨p, v, hv, rfl⟩
        have hne : p ≠ slot := fun h ↦ by subst h; simp [hnone] at hv
        exact ⟨p, v, by simp only [hne, ↓reduceIte]; exact hv, rfl⟩
  have hBm_card : ∀ i < m, (boardClasses P (Bminus i)).card ≤ k + t - 1 := fun i hi ↦ by
    obtain ⟨slot, _, _, h1, _⟩ := hslot_step i hi
    have hnone : Bminus i slot = none := by rw [h1, Function.update_self]
    let f : Fin (k + t) → Finset (GridClass P) := fun p ↦ match Bminus i p with
      | none => ∅ | some (.cop u) => {gridClass P u} | some (.roadblock u _) => {gridClass P u}
    have hsub : boardClasses P (Bminus i) ⊆ (Finset.univ.erase slot).biUnion f := by
      intro C hC; obtain ⟨p, u, hp, rfl⟩ := (mem_boardClasses P _ C).1 hC
      have hpn : p ≠ slot := fun h ↦ by subst h; rcases hp with hp | ⟨_, hp⟩ <;> simp [hnone] at hp
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_erase.2 ⟨hpn, Finset.mem_univ _⟩, ?_⟩
      rcases hp with hp | ⟨_, hp⟩ <;> simp [f, hp]
    have hsum : ∑ p ∈ Finset.univ.erase slot, (f p).card ≤ ∑ _p ∈ Finset.univ.erase slot, 1 :=
      Finset.sum_le_sum fun p _ ↦ by
        dsimp [f]; cases Bminus i p with | none => simp | some pc => cases pc <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (hsum.trans_eq (by simp [Finset.card_erase_of_mem (Finset.mem_univ slot)])))
  refine ⟨k, t, m, P, B, Bminus, fun r ↦ P.fLen + xPhase 0 0 r,
    fun r ↦ P.fLen + xPhase (t - 1) 0 r, ⟨t, by omega⟩, by omega, hvalid_B, hvalid_Bm,
    hslot_step, fun i hi ↦ ?_, fun i hi ↦ ?_, hcrit_Bm, hcop_rows_Bm, ?_, ?_, ?_⟩
  · obtain ⟨slot, u, N, h1, h2⟩ := hslot_step i hi
    have hn : Bminus i slot = none := by rw [h1, Function.update_self]
    have ha := (hsub_of_upd_none (B i) slot).1; rw [← h1] at ha
    have hb := (hsub_of_upd_rb (Bminus i) slot u N hn).1; rw [← h2] at hb
    exact ⟨ha, hb, hBm_card i hi⟩
  · obtain ⟨slot, u, N, h1, h2⟩ := hslot_step i hi
    have hn : Bminus i slot = none := by rw [h1, Function.update_self]
    have ha := (hsub_of_upd_none (B i) slot).2; rw [← h1] at ha
    have hb := (hsub_of_upd_rb (Bminus i) slot u N hn).2; rw [← h2] at hb
    exact ⟨ha, hb⟩
  · have hB0 : B 0 = Function.update (stateAt 0) buf (some (.roadblock (dummyU 0) N0)) := rfl
    have hs0 := (hsub_of_upd_rb (stateAt 0) buf (dummyU 0) N0 (hBminus_buf 0 (by omega))).1
    change boardClasses P (phaseMidState 0 0) ⊆ _ at hs0; rw [← hB0] at hs0
    exact (hphase_cordon 0 0 (Nat.zero_le _) (Nat.zero_le _) (Or.inl (by omega))).mono hs0
  · have hL_st : stateAt L = phaseMidState (t - 1) 0 := by
      rw [hstate_eq L le_rfl]; dsimp [L]
      rw [Nat.mul_div_left _ (by omega : 0 < P_len), Nat.mul_mod_left]
    have hBm_def : B m = Function.update (stateAt L) buf (some (.roadblock (dummyU L) N0)) := by
      dsimp [B, m]; simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hsm := (hsub_of_upd_rb (stateAt L) buf (dummyU L) N0 (hBminus_buf L le_rfl)).1
    rw [← hBm_def, hL_st] at hsm
    exact (hphase_cordon (t - 1) 0 le_rfl (Nat.zero_le _) (Or.inr rfl)).mono hsm
  · dsimp only; have htD_pos : 0 < t * D := Nat.mul_pos ht1 (by omega)
    rw [show P.fLen + xPhase 0 0 ⟨t, by omega⟩ = P.fLen + 0 by
        simp [xPhase, show t ≠ 1 by omega, show t ≠ 0 by omega],
      show P.fLen + xPhase (t - 1) 0 ⟨t, by omega⟩ = P.fLen + t * D by
        simp [xPhase, show t - 1 + 1 = t by omega],
      torDist_eq_min_abs hJ, Nat.mod_eq_of_lt (by omega : P.fLen + 0 < P.fullPeriod),
      Nat.mod_eq_of_lt htD_lt_full, ite_eq_right (by omega),
      min_eq_right (by have := P.two_mul_intLen; omega),
      show P.fLen + t * D - (P.fLen + 0) = t * D by omega]
    have ⟨htC, hkD⟩ : C + 1 ≤ t ∧ k ≤ D := by dsimp [t, D, k, q]; omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : C < t) (by omega))
      (Nat.mul_le_mul_left t hkD)

end BlockingLowerBound

end Papers.arxiv_2407_17947
