module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.AVDPreprocess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AVD Candidate Lookups and Exact `d_2` Optimality Lemmas (`arXiv:2402.14604`, Section 8)

This module supplies the base-table invariants, compressed-bridge and horizontal-neighbor candidate
lookups, and the two core `d_2` optimality theorems (`d2_le_of_strictDesc_highest` for strict
descendants and `d2_le_of_not_strictDesc` for exterior/bridge points) used by `AVDReps.lean`.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Base-table and refined-tree specification predicates -/

/-- A base compressed quadtree paired with its precomputed `(h_P(ν), hStrict_P(ν))` array aligned
with `T.sortedNodes`. -/
abbrev BaseTable (D : ℕ) :=
  CompressedQuadtree D × Array (Option (DiscPoint D) × Option (DiscPoint D))

/-- Specification invariant on a base forest of `BaseTable D` entries at common root level `M`
for a point set `P : Finset (DiscPoint D)`. -/
def BaseTablesSpec {D : ℕ} (P : Finset (DiscPoint D)) (M : ℤ) (N : ℕ)
    (baseTables : List (BaseTable D)) : Prop :=
  (∀ e ∈ baseTables, e.1.root.level = M) ∧
  (baseTables.map fun e => e.1.root).Nodup ∧
  (∀ p ∈ P, ∃ e ∈ baseTables, e.1.root.IsAncestorOrEq p) ∧
  (∀ e ∈ baseTables, e.1.points = P.filter fun p => DiscPoint.IsAncestorOrEq e.1.root p) ∧
  (∀ e ∈ baseTables, e.1.nodes.card ≤ N) ∧
  (∀ e ∈ baseTables,
    e.2.size = e.1.sortedNodes.size ∧
    ∀ i (hi : i < e.1.sortedNodes.size) (hi' : i < e.2.size),
      IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq (e.1.sortedNodes[i]'hi).pt p)
        (e.2[i]'hi').1 ∧
      IsHighestIn P (fun p => DiscPoint.IsAncestor (e.1.sortedNodes[i]'hi).pt p)
        (e.2[i]'hi').2)

theorem baseTablesSpec_iff {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} :
    BaseTablesSpec P M N baseTables ↔
      (∀ e ∈ baseTables, e.1.root.level = M) ∧
      (baseTables.map fun e => e.1.root).Nodup ∧
      (∀ p ∈ P, ∃ e ∈ baseTables, e.1.root.IsAncestorOrEq p) ∧
      (∀ e ∈ baseTables, e.1.points = P.filter fun p => DiscPoint.IsAncestorOrEq e.1.root p) ∧
      (∀ e ∈ baseTables, e.1.nodes.card ≤ N) ∧
      (∀ e ∈ baseTables,
        e.2.size = e.1.sortedNodes.size ∧
        ∀ i (hi : i < e.1.sortedNodes.size) (hi' : i < e.2.size),
          IsHighestIn P (fun p => DiscPoint.IsAncestorOrEq (e.1.sortedNodes[i]'hi).pt p)
            (e.2[i]'hi').1 ∧
          IsHighestIn P (fun p => DiscPoint.IsAncestor (e.1.sortedNodes[i]'hi).pt p)
            (e.2[i]'hi').2) := by
  rfl

/-- Refinement invariant linking a refined tree `T'` at root level `M` to `baseTables`. -/
def RefinedTreeSpec {D : ℕ} (P : Finset (DiscPoint D)) (M : ℤ)
    (baseTables : List (BaseTable D)) (T' : CompressedQuadtree D) : Prop :=
  T'.root.level = M ∧
  (∀ p ∈ P, T'.root.IsAncestorOrEq p → p ∈ T'.nodes) ∧
  (∀ e ∈ baseTables, ∀ u ∈ e.1.nodes, T'.root.IsAncestorOrEq u → u ∈ T'.nodes) ∧
  (∀ e ∈ baseTables, ∀ u ∈ e.1.nodes, ∀ w ∈ u.horizNeighborFinset,
    T'.root.IsAncestorOrEq w → w ∈ T'.nodes)

theorem refinedTreeSpec_iff {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ}
    {baseTables : List (BaseTable D)} {T' : CompressedQuadtree D} :
    RefinedTreeSpec P M baseTables T' ↔
      T'.root.level = M ∧
      (∀ p ∈ P, T'.root.IsAncestorOrEq p → p ∈ T'.nodes) ∧
      (∀ e ∈ baseTables, ∀ u ∈ e.1.nodes, T'.root.IsAncestorOrEq u → u ∈ T'.nodes) ∧
      (∀ e ∈ baseTables, ∀ u ∈ e.1.nodes, ∀ w ∈ u.horizNeighborFinset,
        T'.root.IsAncestorOrEq w → w ∈ T'.nodes) := by
  rfl

/-- First element of `T.sortedNodes` is always `⟨T.root⟩`. -/
theorem CompressedQuadtree.sortedNodes_zero_eq_root {D : ℕ} (T : CompressedQuadtree D) :
    ∃ h0 : 0 < T.sortedNodes.size, (T.sortedNodes[0]'h0).pt = T.root := by
  have hroot_mem : (⟨T.root⟩ : ZOrderKey D) ∈ T.sortedNodes.toList :=
    (T.sortedNodes_mem ⟨T.root⟩).mpr T.root_mem_nodes
  cases hlist : T.sortedNodes.toList with
  | nil => rw [hlist] at hroot_mem; simp at hroot_mem
  | cons r rest =>
    have h0 : 0 < T.sortedNodes.size := by
      have := congrArg List.length hlist; simp at this; omega
    refine ⟨h0, ?_⟩
    have hsort := T.sortedNodes_strict
    rw [hlist] at hsort
    have hsort' := List.pairwise_cons.mp hsort
    have hroot_le_r : (⟨T.root⟩ : ZOrderKey D) ≤ r :=
      zOrder_le_of_isAncestorOrEq (T.nodes_sub ((T.sortedNodes_mem r).mp
        (by rw [hlist]; exact List.mem_cons_self ..)))
    have hr_eq : r = ⟨T.root⟩ := by
      rw [hlist] at hroot_mem
      rcases List.mem_cons.mp hroot_mem with heq | hmem
      · exact heq.symm
      · exact absurd (hsort'.1 ⟨T.root⟩ hmem) (not_lt_of_ge hroot_le_r)
    have hget : T.sortedNodes[0]'h0 = r := by
      have : (T.sortedNodes.toList)[0]'(by simpa using h0) = r := by simp [hlist]
      simpa using this
    rw [hget, hr_eq]

theorem isInBasePM_of_baseTables {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables) (x : DiscPoint D) :
    (isInBasePM (baseTables.map Prod.fst) x).ret = true ↔ x ∈ P := by
  obtain ⟨-, -, hcov, hpts, -, -⟩ := baseTablesSpec_iff.mp hb
  apply isInBasePM_correct (P := P)
  · intro T hT; rw [List.mem_map] at hT; obtain ⟨e, he, rfl⟩ := hT; exact hpts e he
  · intro p hp
    obtain ⟨e, he, hanc⟩ := hcov p hp
    exact ⟨e.1, List.mem_map_of_mem he, hanc⟩

theorem isInBasePM_time_of_baseTables {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables) (x : DiscPoint D) :
    (isInBasePM (baseTables.map Prod.fst) x).time ≤ baseTables.length + Nat.clog 2 (N + 1) := by
  have hcard : ∀ T ∈ baseTables.map Prod.fst, T.points.card ≤ N := by
    intro T hT; rw [List.mem_map] at hT; obtain ⟨e, he, rfl⟩ := hT
    exact (Finset.card_le_card e.1.points_subset_nodes).trans
      ((baseTablesSpec_iff.mp hb).2.2.2.2.1 e he)
  have h := isInBasePM_time (baseTables.map Prod.fst) x N hcard
  simpa using h

/-! ### Base-table lookup, compressed-bridge candidates, and horizontal-neighbor candidates -/

/-- Finds the unique `BaseTable D` entry whose root is an ancestor-or-equal of `w`, in
`≤ baseTables.length` ticks. -/
def findBaseTableM {D : ℕ} : List (BaseTable D) → DiscPoint D → TimeM ℕ (Option (BaseTable D))
  | [], _ => pure none
  | e :: es, w => do
    TimeM.tick 1
    if DiscPoint.IsAncestorOrEq e.1.root w then pure (some e)
    else findBaseTableM es w

private theorem findBaseTableM_time {D : ℕ} (baseTables : List (BaseTable D)) (w : DiscPoint D) :
    (findBaseTableM baseTables w).time ≤ baseTables.length := by
  induction baseTables with
  | nil => simp [findBaseTableM]
  | cons e es ih =>
    simp only [findBaseTableM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega

private theorem findBaseTableM_some {D : ℕ} {baseTables : List (BaseTable D)} {w : DiscPoint D}
    {e : BaseTable D} (h : (findBaseTableM baseTables w).ret = some e) :
    e ∈ baseTables ∧ DiscPoint.IsAncestorOrEq e.1.root w := by
  induction baseTables with
  | nil => simp [findBaseTableM] at h
  | cons a es ih =>
    simp only [findBaseTableM, TimeM.ret_bind] at h
    split_ifs at h with hanc
    · simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self .., hanc⟩
    · obtain ⟨hmem, ha⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, ha⟩

private theorem findBaseTableM_eq_of_mem {D : ℕ} {M : ℤ} {baseTables : List (BaseTable D)}
    (hlev : ∀ e ∈ baseTables, e.1.root.level = M)
    (hnd : (baseTables.map fun e => e.1.root).Nodup)
    {e : BaseTable D} (he : e ∈ baseTables) {w : DiscPoint D}
    (hanc : DiscPoint.IsAncestorOrEq e.1.root w) :
    (findBaseTableM baseTables w).ret = some e := by
  induction baseTables with
  | nil => simp at he
  | cons a es ih =>
    simp only [findBaseTableM, TimeM.ret_bind]
    have hnd' : a.1.root ∉ es.map (fun e => e.1.root) ∧ (es.map (fun e => e.1.root)).Nodup :=
      List.nodup_cons.mp hnd
    rcases List.mem_cons.mp he with rfl | hes
    · simp [hanc]
    · have hnot : ¬ DiscPoint.IsAncestorOrEq a.1.root w := by
        intro ha
        have h1 := hlev a (List.mem_cons_self ..)
        have h2 := hlev e (List.mem_cons_of_mem _ hes)
        have heq := DiscPoint.IsAncestorOrEq.antisymm
          (isAncestorOrEq_of_common_desc hanc ha (by omega))
          (isAncestorOrEq_of_common_desc ha hanc (by omega))
        exact hnd'.1 (List.mem_map.mpr ⟨e, hes, heq.symm⟩)
      simp only [hnot, ↓reduceIte]
      exact ih (fun x hx => hlev x (List.mem_cons_of_mem _ hx)) hnd'.2 hes

/-- For a single query cell `w`, looks up the unique base tree containing `w`, finds `ν = c^+(w)`,
and returns `hStrict_P(ν)` (which equals `h_P(T.compChild ν)` whenever `T.IsCompressed ν`). -/
def compCandOneM {D : ℕ} (baseTables : List (BaseTable D)) (w : DiscPoint D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let oe ← findBaseTableM baseTables w
  match oe with
  | none => pure none
  | some (T, hArr) => do
    let oν ← T.cellQueryUpperM w
    match oν with
    | none => pure none
    | some ν => do
      let oidx ← binarySearchIndexM T.sortedNodes ⟨ν⟩
      match oidx with
      | none => pure none
      | some idx => pure (if h : idx.1 < hArr.size then (hArr[idx.1]'h).2 else none)

private theorem compCandOneM_time {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables) (w : DiscPoint D) :
    (compCandOneM baseTables w).time ≤ baseTables.length + 3 * Nat.clog 2 (N + 1) + 1 := by
  unfold compCandOneM
  simp only [TimeM.time_bind]
  have h1 := findBaseTableM_time baseTables w
  cases hf : (findBaseTableM baseTables w).ret with
  | none => simp; omega
  | some e =>
    obtain ⟨he_mem, _⟩ := findBaseTableM_some hf
    have hcard : e.1.nodes.card ≤ N := (baseTablesSpec_iff.mp hb).2.2.2.2.1 e he_mem
    have hcl : Nat.clog 2 (e.1.nodes.card + 1) ≤ Nat.clog 2 (N + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h2 : (e.1.cellQueryUpperM w).time ≤ 2 * Nat.clog 2 (N + 1) + 1 := by
      have := e.1.cellQueryUpperM_time w; omega
    dsimp only; simp only [TimeM.time_bind]
    cases hq : (e.1.cellQueryUpperM w).ret with
    | none => simp; omega
    | some ν =>
      have h3 : (binarySearchIndexM e.1.sortedNodes ⟨ν⟩).time ≤ Nat.clog 2 (N + 1) := by
        have hbt := binarySearchIndexM_time e.1.sortedNodes ⟨ν⟩
        have hsz := e.1.sortedNodes_size
        have hcl' : Nat.clog 2 (e.1.sortedNodes.size + 1) ≤ Nat.clog 2 (N + 1) :=
          Nat.clog_mono_right 2 (by omega)
        exact hbt.trans hcl'
      dsimp only; simp only [TimeM.time_bind]
      cases (binarySearchIndexM e.1.sortedNodes ⟨ν⟩).ret with
      | none => simp; omega
      | some idx => simp; omega

private theorem compCandOneM_mem_P {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    {w h : DiscPoint D} (hret : (compCandOneM baseTables w).ret = some h) :
    h ∈ P := by
  unfold compCandOneM at hret
  simp only [TimeM.ret_bind] at hret
  cases hf : (findBaseTableM baseTables w).ret with
  | none => rw [hf] at hret; simp at hret
  | some e =>
    rw [hf] at hret; dsimp only at hret; simp only [TimeM.ret_bind] at hret
    obtain ⟨he_mem, _⟩ := findBaseTableM_some hf
    obtain ⟨hsz, hspec⟩ := (baseTablesSpec_iff.mp hb).2.2.2.2.2 e he_mem
    cases hq : (e.1.cellQueryUpperM w).ret with
    | none => rw [hq] at hret; simp at hret
    | some ν =>
      rw [hq] at hret; dsimp only at hret; simp only [TimeM.ret_bind] at hret
      cases hi : (binarySearchIndexM e.1.sortedNodes ⟨ν⟩).ret with
      | none => rw [hi] at hret; simp at hret
      | some idx =>
        rw [hi] at hret; simp only [TimeM.ret_pure] at hret
        split_ifs at hret with hlt
        have hhi := (hspec idx.1 idx.2 hlt).2
        rw [hret] at hhi
        exact (isHighestIn_some_iff.mp hhi).1

private theorem compCandOneM_of_compressed {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    {e : BaseTable D} (he : e ∈ baseTables) {w ν : DiscPoint D}
    (hw_reg : w ∈ e.1.discRegion ν) (hco : e.1.IsCompressed ν) :
    ∃ h, (compCandOneM baseTables w).ret = some h ∧
      h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
      ∀ p ∈ P, DiscPoint.IsAncestor ν p → p.level ≤ h.level := by
  obtain ⟨hlev, hnd, -, hpts, -, htbl⟩ := baseTablesSpec_iff.mp hb
  obtain ⟨hsz, hspec⟩ := htbl e he
  have hdeep := e.1.mem_discRegion_iff_deepest.mp hw_reg
  have hroot_w : DiscPoint.IsAncestorOrEq e.1.root w := (e.1.nodes_sub hdeep.1).trans hdeep.2.1
  have hf : (findBaseTableM baseTables w).ret = some e :=
    findBaseTableM_eq_of_mem hlev hnd he hroot_w
  have hq : (e.1.cellQueryUpperM w).ret = some ν := by
    obtain ⟨μ, hres, hμ_mem, hμ_reg⟩ := e.1.cellQueryUpperM_correct hroot_w
    obtain ⟨_, _, huniq⟩ := e.1.discRegion_partition hroot_w
    have heq : μ = ν := (huniq μ ⟨hμ_mem, hμ_reg⟩).trans (huniq ν ⟨hdeep.1, hw_reg⟩).symm
    rwa [heq] at hres
  obtain ⟨idx, hidx_eq, hget⟩ := binarySearchIndexM_some_of_mem e.1.sortedNodes
    e.1.sortedNodes_strict ((e.1.sortedNodes_mem ⟨ν⟩).mpr hdeep.1)
  have hν_eq : (e.1.sortedNodes[idx.1]'idx.2).pt = ν := congrArg ZOrderKey.pt hget
  have hlt2 : idx.1 < e.2.size := by omega
  have hhi := (hspec idx.1 idx.2 hlt2).2
  rw [hν_eq] at hhi
  obtain ⟨p₀, hp₀_pts, hν_p₀⟩ := e.1.exists_point_of_isCompressed hco
  have hp₀_P : p₀ ∈ P := by rw [hpts e he, Finset.mem_filter] at hp₀_pts; exact hp₀_pts.1
  cases hval : (e.2[idx.1]'hlt2).2 with
  | none =>
    rw [hval] at hhi
    exact absurd hν_p₀ ((isHighestIn_none_iff.mp hhi) p₀ hp₀_P)
  | some h =>
    rw [hval] at hhi
    obtain ⟨hh_P, hν_h, hh_max⟩ := isHighestIn_some_iff.mp hhi
    refine ⟨h, ?_, hh_P, ?_, hh_max⟩
    · unfold compCandOneM
      simp only [TimeM.ret_bind, hf, hq, hidx_eq, TimeM.ret_pure, hlt2, ↓reduceDIte, hval]
    · have hroot_h : DiscPoint.IsAncestorOrEq e.1.root h :=
        (e.1.nodes_sub hdeep.1).trans
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν_h))
      have hh_nodes : h ∈ e.1.nodes :=
        e.1.points_subset_nodes (by rw [hpts e he, Finset.mem_filter]; exact ⟨hh_P, hroot_h⟩)
      exact (e.1.compChild_spec hco).2.2 h hh_nodes hν_h

/-- Collects compressed-bridge candidates for a list of cells `ws`. -/
def compCandsForListM {D : ℕ} (baseTables : List (BaseTable D)) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | w :: ws => do
    let oh ← compCandOneM baseTables w
    let rest ← compCandsForListM baseTables ws
    pure (oh.toList ++ rest)

theorem compCandsForListM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    (ws : List (DiscPoint D)) :
    (compCandsForListM baseTables ws).ret.length ≤ ws.length ∧
    (compCandsForListM baseTables ws).time ≤
      ws.length * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 1) ∧
    (∀ h ∈ (compCandsForListM baseTables ws).ret, h ∈ P) ∧
    (∀ w ∈ ws, ∀ e ∈ baseTables, ∀ ν,
      w ∈ e.1.discRegion ν → e.1.IsCompressed ν →
      ∃ h ∈ (compCandsForListM baseTables ws).ret,
        h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
        ∀ p ∈ P, DiscPoint.IsAncestor ν p → p.level ≤ h.level) := by
  induction ws with
  | nil => simp [compCandsForListM]
  | cons w ws ih =>
    simp only [compCandsForListM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.length_cons, List.length_append, List.mem_append]
    have htm1 := compCandOneM_time hb w
    have hlen1 : (compCandOneM baseTables w).ret.toList.length ≤ 1 := by
      cases (compCandOneM baseTables w).ret <;> simp
    have hmul : (ws.length + 1) * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 1) =
        (baseTables.length + 3 * Nat.clog 2 (N + 1) + 1) +
        ws.length * (baseTables.length + 3 * Nat.clog 2 (N + 1) + 1) := by ring
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h hh
      rcases hh with h1 | h2
      · cases hres : (compCandOneM baseTables w).ret with
        | none => rw [hres] at h1; simp at h1
        | some x =>
          rw [hres] at h1
          simp only [Option.toList_some, List.mem_singleton] at h1
          subst h1
          exact compCandOneM_mem_P hb hres
      · exact ih.2.2.1 h h2
    · intro u hu e he ν hu_reg hco
      rcases List.mem_cons.mp hu with rfl | hu'
      · obtain ⟨h, hret, hP, hcc, hmax⟩ := compCandOneM_of_compressed hb he hu_reg hco
        exact ⟨h, Or.inl (by simp [hret]), hP, hcc, hmax⟩
      · obtain ⟨h, hmem, hP, hcc, hmax⟩ := ih.2.2.2 u hu' e he ν hu_reg hco
        exact ⟨h, Or.inr hmem, hP, hcc, hmax⟩

/-- For a single cell `w`, queries `c^-(w)` in the unique base tree covering `w` and returns
`h_P(c^-(w))` (`= h_P(w)`), in `≤ baseTables.length + 2 * clog 2 (N + 1)` ticks. -/
def horizLowerOneM {D : ℕ} (baseTables : List (BaseTable D)) (w : DiscPoint D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let oe ← findBaseTableM baseTables w
  match oe with
  | none => pure none
  | some (T, hArr) => do
    let oz ← T.cellQueryLowerM w
    match oz with
    | none => pure none
    | some z => do
      let oidx ← binarySearchIndexM T.sortedNodes ⟨z⟩
      match oidx with
      | none => pure none
      | some idx => pure (if h : idx.1 < hArr.size then (hArr[idx.1]'h).1 else none)

private theorem horizLowerOneM_time {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables) (w : DiscPoint D) :
    (horizLowerOneM baseTables w).time ≤ baseTables.length + 2 * Nat.clog 2 (N + 1) := by
  unfold horizLowerOneM
  simp only [TimeM.time_bind]
  have h1 := findBaseTableM_time baseTables w
  cases hf : (findBaseTableM baseTables w).ret with
  | none => simp; omega
  | some e =>
    obtain ⟨he_mem, _⟩ := findBaseTableM_some hf
    have hcard : e.1.nodes.card ≤ N := (baseTablesSpec_iff.mp hb).2.2.2.2.1 e he_mem
    have hcl : Nat.clog 2 (e.1.nodes.card + 1) ≤ Nat.clog 2 (N + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h2 : (e.1.cellQueryLowerM w).time ≤ Nat.clog 2 (N + 1) :=
      (e.1.cellQueryLowerM_time w).trans hcl
    dsimp only; simp only [TimeM.time_bind]
    cases hq : (e.1.cellQueryLowerM w).ret with
    | none => simp; omega
    | some z =>
      have h3 : (binarySearchIndexM e.1.sortedNodes ⟨z⟩).time ≤ Nat.clog 2 (N + 1) := by
        have hbt := binarySearchIndexM_time e.1.sortedNodes ⟨z⟩
        have hsz := e.1.sortedNodes_size
        have hcl' : Nat.clog 2 (e.1.sortedNodes.size + 1) ≤ Nat.clog 2 (N + 1) :=
          Nat.clog_mono_right 2 (by omega)
        exact hbt.trans hcl'
      dsimp only; simp only [TimeM.time_bind]
      cases (binarySearchIndexM e.1.sortedNodes ⟨z⟩).ret with
      | none => simp; omega
      | some idx => simp; omega

private theorem horizLowerOneM_mem_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    {w h : DiscPoint D} (hret : (horizLowerOneM baseTables w).ret = some h) :
    h ∈ P ∧ DiscPoint.IsAncestorOrEq w h := by
  unfold horizLowerOneM at hret
  simp only [TimeM.ret_bind] at hret
  cases hf : (findBaseTableM baseTables w).ret with
  | none => rw [hf] at hret; simp at hret
  | some e =>
    rw [hf] at hret; dsimp only at hret; simp only [TimeM.ret_bind] at hret
    obtain ⟨he_mem, _⟩ := findBaseTableM_some hf
    obtain ⟨hsz, hspec⟩ := (baseTablesSpec_iff.mp hb).2.2.2.2.2 e he_mem
    have hcor := e.1.cellQueryLowerM_correct w
    cases hq : (e.1.cellQueryLowerM w).ret with
    | none => rw [hq] at hret; simp at hret
    | some z =>
      rw [hq] at hret hcor; dsimp only at hret; simp only [TimeM.ret_bind] at hret
      cases hi : (binarySearchIndexM e.1.sortedNodes ⟨z⟩).ret with
      | none => rw [hi] at hret; simp at hret
      | some idx =>
        rw [hi] at hret; simp only [TimeM.ret_pure] at hret
        have hidx_spec := binarySearchIndexM_spec e.1.sortedNodes e.1.sortedNodes_strict ⟨z⟩
        rw [hi] at hidx_spec
        have hz_eq : (e.1.sortedNodes[idx.1]'idx.2).pt = z := congrArg ZOrderKey.pt hidx_spec
        split_ifs at hret with hlt
        have hhi := (hspec idx.1 idx.2 hlt).1
        rw [hz_eq, hret] at hhi
        obtain ⟨hhP, hzh, -⟩ := isHighestIn_some_iff.mp hhi
        exact ⟨hhP, hcor.2.1.trans hzh⟩

private theorem horizLowerOneM_of_point {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    {w p : DiscPoint D} (hw_lev : w.level ≤ M) (hp : p ∈ P)
    (hwp : DiscPoint.IsAncestorOrEq w p) :
    ∃ h, (horizLowerOneM baseTables w).ret = some h ∧
      h ∈ P ∧ DiscPoint.IsAncestorOrEq w h ∧ p.level ≤ h.level := by
  obtain ⟨hlev, hnd, hcov, hpts, -, htbl⟩ := baseTablesSpec_iff.mp hb
  obtain ⟨e, he, hroot_p⟩ := hcov p hp
  have he_lev : e.1.root.level = M := hlev e he
  have hroot_w : DiscPoint.IsAncestorOrEq e.1.root w :=
    isAncestorOrEq_of_common_desc hwp hroot_p (by omega)
  have hp_nodes : p ∈ e.1.nodes :=
    e.1.points_subset_nodes (by rw [hpts e he, Finset.mem_filter]; exact ⟨hp, hroot_p⟩)
  have hf : (findBaseTableM baseTables w).ret = some e :=
    findBaseTableM_eq_of_mem hlev hnd he hroot_w
  have hcor := e.1.cellQueryLowerM_correct w
  cases hq : (e.1.cellQueryLowerM w).ret with
  | none =>
    rw [hq] at hcor
    exact absurd hwp (hcor p hp_nodes)
  | some z =>
    rw [hq] at hcor
    obtain ⟨hz_nodes, hwz, hz_max⟩ := hcor
    have hzp : DiscPoint.IsAncestorOrEq z p := hz_max p hp_nodes hwp
    obtain ⟨idx, hidx_eq, hget⟩ := binarySearchIndexM_some_of_mem e.1.sortedNodes
      e.1.sortedNodes_strict ((e.1.sortedNodes_mem ⟨z⟩).mpr hz_nodes)
    have hz_eq : (e.1.sortedNodes[idx.1]'idx.2).pt = z := congrArg ZOrderKey.pt hget
    obtain ⟨hsz, hspec⟩ := htbl e he
    have hlt2 : idx.1 < e.2.size := by omega
    have hhi := (hspec idx.1 idx.2 hlt2).1
    rw [hz_eq] at hhi
    cases hval : (e.2[idx.1]'hlt2).1 with
    | none =>
      rw [hval] at hhi
      exact absurd hzp ((isHighestIn_none_iff.mp hhi) p hp)
    | some h =>
      rw [hval] at hhi
      obtain ⟨hhP, hzh, hhmax⟩ := isHighestIn_some_iff.mp hhi
      refine ⟨h, ?_, hhP, hwz.trans hzh, hhmax p hp hzp⟩
      unfold horizLowerOneM
      simp only [TimeM.ret_bind, hf, hq, hidx_eq, TimeM.ret_pure, hlt2, ↓reduceDIte, hval]

/-- Collects highest lower-cell representatives for a list of horizontal neighbors `ws`. -/
def horizLowerCandsM {D : ℕ} (baseTables : List (BaseTable D)) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D))
  | [] => pure []
  | w :: ws => do
    let oh ← horizLowerOneM baseTables w
    let rest ← horizLowerCandsM baseTables ws
    pure (oh.toList ++ rest)

theorem horizLowerCandsM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    (ws : List (DiscPoint D)) :
    (horizLowerCandsM baseTables ws).ret.length ≤ ws.length ∧
    (horizLowerCandsM baseTables ws).time ≤
      ws.length * (baseTables.length + 2 * Nat.clog 2 (N + 1)) ∧
    (∀ h ∈ (horizLowerCandsM baseTables ws).ret, h ∈ P ∧ ∃ w ∈ ws, DiscPoint.IsAncestorOrEq w h) ∧
    (∀ w ∈ ws, w.level ≤ M → ∀ p ∈ P, DiscPoint.IsAncestorOrEq w p →
      ∃ h ∈ (horizLowerCandsM baseTables ws).ret,
        h ∈ P ∧ DiscPoint.IsAncestorOrEq w h ∧ p.level ≤ h.level) := by
  induction ws with
  | nil => simp [horizLowerCandsM]
  | cons w ws ih =>
    simp only [horizLowerCandsM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.length_cons, List.length_append, List.mem_append]
    have htm1 := horizLowerOneM_time hb w
    have hlen1 : (horizLowerOneM baseTables w).ret.toList.length ≤ 1 := by
      cases (horizLowerOneM baseTables w).ret <;> simp
    have hmul : (ws.length + 1) * (baseTables.length + 2 * Nat.clog 2 (N + 1)) =
        (baseTables.length + 2 * Nat.clog 2 (N + 1)) +
        ws.length * (baseTables.length + 2 * Nat.clog 2 (N + 1)) := by ring
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h hh
      rcases hh with h1 | h2
      · cases hres : (horizLowerOneM baseTables w).ret with
        | none => rw [hres] at h1; simp at h1
        | some x =>
          rw [hres] at h1
          simp only [Option.toList_some, List.mem_singleton] at h1
          subst h1
          obtain ⟨hxP, hwx⟩ := horizLowerOneM_mem_spec hb hres
          exact ⟨hxP, w, List.mem_cons_self .., hwx⟩
      · obtain ⟨hP, u, hu, huh⟩ := ih.2.2.1 h h2
        exact ⟨hP, u, List.mem_cons_of_mem _ hu, huh⟩
    · intro u hu hu_lev p hp hup
      rcases List.mem_cons.mp hu with rfl | hu'
      · obtain ⟨h, hret, hP, hwh, hple⟩ := horizLowerOneM_of_point hb hu_lev hp hup
        exact ⟨h, Or.inl (by simp [hret]), hP, hwh, hple⟩
      · obtain ⟨h, hmem, hP, hwh, hple⟩ := ih.2.2.2 u hu' hu_lev p hp hup
        exact ⟨h, Or.inr hmem, hP, hwh, hple⟩

/-! ### Exact `d_2` external optimality predicate and core optimality theorems -/

/-- `nExt` is an exact `d_2`-nearest neighbor of `v` among `P \ strictSubtree(v)`. -/
def IsExtNearest {D : ℕ} (P : Finset (DiscPoint D)) (v : DiscPoint D) :
    Option (DiscPoint D) → Prop
  | none => ∀ p ∈ P, DiscPoint.IsAncestor v p
  | some r => r ∈ P ∧ ¬ DiscPoint.IsAncestor v r ∧
      ∀ p ∈ P, ¬ DiscPoint.IsAncestor v p → d2 v r ≤ d2 v p

theorem isExtNearest_none_iff {D : ℕ} {P : Finset (DiscPoint D)} {v : DiscPoint D} :
    IsExtNearest P v none ↔ ∀ p ∈ P, DiscPoint.IsAncestor v p := by
  rfl

theorem isExtNearest_some_iff {D : ℕ} {P : Finset (DiscPoint D)} {v r : DiscPoint D} :
    IsExtNearest P v (some r) ↔
      r ∈ P ∧ ¬ DiscPoint.IsAncestor v r ∧
      ∀ p ∈ P, ¬ DiscPoint.IsAncestor v p → d2 v r ≤ d2 v p := by
  rfl

theorem isExtNearest_of_pickMinD2M {D : ℕ} {P : Finset (DiscPoint D)} {v : DiscPoint D}
    {cands : List (DiscPoint D)}
    (hcands_sub : ∀ c ∈ cands, c ∈ P ∧ ¬ DiscPoint.IsAncestor v c)
    (hcands_cov : ∀ p ∈ P, ¬ DiscPoint.IsAncestor v p → ∃ c ∈ cands, d2 v c ≤ d2 v p) :
    IsExtNearest P v (pickMinD2M v cands).ret := by
  cases h : (pickMinD2M v cands).ret with
  | none =>
    have hempty := (pickMinD2M_none_iff v cands).mp h
    intro p hp
    by_contra hnot
    obtain ⟨c, hc, _⟩ := hcands_cov p hp hnot
    rw [hempty] at hc; simp at hc
  | some r =>
    obtain ⟨hr_mem, hr_min⟩ := pickMinD2M_some_spec h
    obtain ⟨hrP, hr_not⟩ := hcands_sub r hr_mem
    refine ⟨hrP, hr_not, fun p hp hnot => ?_⟩
    obtain ⟨c, hc, hcp⟩ := hcands_cov p hp hnot
    exact (hr_min c hc).trans hcp

/-- **Case A (`ν'.IsAncestor p`)**: inside any refined tree `T'`, `hStrict_P(ν')` is an exact
`d_2`-nearest neighbor of every `q ∈ T'.discRegion ν'` among all `p ∈ P` strictly below `ν'`. -/
theorem d2_le_of_strictDesc_highest {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} {T' : CompressedQuadtree D}
    (hb : BaseTablesSpec P M N baseTables) (href : RefinedTreeSpec P M baseTables T')
    {ν' q p h : DiscPoint D}
    (hq_reg : q ∈ T'.discRegion ν') (hp : p ∈ P) (hν'p : DiscPoint.IsAncestor ν' p)
    (hh : h ∈ P) (hν'h : DiscPoint.IsAncestor ν' h) (hlev_ph : p.level ≤ h.level) :
    d2 q h ≤ d2 q p := by
  obtain ⟨hlev, -, hcov, hpts, -, -⟩ := baseTablesSpec_iff.mp hb
  obtain ⟨hT'_lev, hP_in_T', -, hsub_nbrs⟩ := refinedTreeSpec_iff.mp href
  have hdeep' := T'.mem_discRegion_iff_deepest.mp hq_reg
  have hν'_mem : ν' ∈ T'.nodes := hdeep'.1
  have hν'q : DiscPoint.IsAncestorOrEq ν' q := hdeep'.2.1
  have hroot_p : DiscPoint.IsAncestorOrEq T'.root p :=
    (T'.nodes_sub hν'_mem).trans
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'p))
  have hp_T' : p ∈ T'.nodes := hP_in_T' p hp hroot_p
  have hroot_h : DiscPoint.IsAncestorOrEq T'.root h :=
    (T'.nodes_sub hν'_mem).trans
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'h))
  have hh_T' : h ∈ T'.nodes := hP_in_T' h hh hroot_h
  rcases T'.node_trichotomy hν'_mem with ⟨hord, _, _⟩ | ⟨_, hco, _⟩ | ⟨_, _, hleaf⟩
  · have hq_eq : q = ν' := eq_of_mem_discRegion_of_isOrdinary hord hq_reg
    rw [hq_eq]
    have hp1 := DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'p)
    have hh1 := DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'h)
    rw [d2_comm ν' h, d2_of_isAncestorOrEq hh1, d2_comm ν' p, d2_of_isAncestorOrEq hp1]
    have := hν'p.level_lt; have := hν'h.level_lt; omega
  · set c := T'.compChild ν'
    have hcc_spec := T'.compChild_spec hco
    have hcp : DiscPoint.IsAncestorOrEq c p := hcc_spec.2.2 p hp_T' hν'p
    have hch : DiscPoint.IsAncestorOrEq c h := hcc_spec.2.2 h hh_T' hν'h
    have hnot_cq : ¬ DiscPoint.IsAncestorOrEq c q :=
      ((T'.mem_discRegion_of_isCompressed hco).mp hq_reg).2
    by_cases hqp : DiscPoint.IsAncestorOrEq q p
    · have hqc : DiscPoint.IsAncestorOrEq q c := by
        have hlt : c.level < q.level := by
          by_contra hle; push Not at hle
          exact hnot_cq (isAncestorOrEq_of_common_desc hqp hcp hle)
        exact isAncestorOrEq_of_common_desc hcp hqp hlt.le
      have hqh : DiscPoint.IsAncestorOrEq q h := hqc.trans hch
      rw [d2_comm q h, d2_of_isAncestorOrEq hqh, d2_comm q p, d2_of_isAncestorOrEq hqp]
      have := (DiscPoint.isAncestorOrEq_iff.mp hqp).1
      have := (DiscPoint.isAncestorOrEq_iff.mp hqh).1
      omega
    · have hpq : ¬ DiscPoint.IsAncestorOrEq p q := fun h1 => hnot_cq (hcp.trans h1)
      set L := bridgeLevel q p
      set r' := bridgeLeft q p
      set r := bridgeRight q p
      have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight hpq hqp
      have hr'_lev : r'.level = L := bridgeLeft_level q p
      have hr_lev : r.level = L := bridgeRight_level q p
      have hr'_q : DiscPoint.IsAncestorOrEq r' q := bridgeLeft_isAncestorOrEq q p
      have hr_p : DiscPoint.IsAncestorOrEq r p := bridgeRight_isAncestorOrEq q p
      rcases le_or_gt c.level L with hle_c | hlt_c
      · have hrc : DiscPoint.IsAncestorOrEq r c :=
          isAncestorOrEq_of_common_desc hcp hr_p (by omega)
        exact d2_le_of_bridge_right_highest hpq hqp (hrc.trans hch) hlev_ph
      · obtain ⟨e, he, hTp_p⟩ := hcov p hp
        have hTp_lev : e.1.root.level = M := hlev e he
        have hTp_root_eq : e.1.root = T'.root := DiscPoint.IsAncestorOrEq.antisymm
          (isAncestorOrEq_of_common_desc hroot_p hTp_p (by omega))
          (isAncestorOrEq_of_common_desc hTp_p hroot_p (by omega))
        have hc_lt_ν' : c.level < ν'.level := hcc_spec.2.1.level_lt
        have hν'_le_M : ν'.level ≤ M := hT'_lev ▸ (DiscPoint.isAncestorOrEq_iff.mp
          (T'.nodes_sub hν'_mem)).1
        have hTp_c : DiscPoint.IsAncestorOrEq e.1.root c :=
          isAncestorOrEq_of_common_desc hcp hTp_p (by omega)
        obtain ⟨μ, ⟨-, hμ_reg⟩, -⟩ := e.1.discRegion_partition hTp_c
        have hμ_deep := e.1.mem_discRegion_iff_deepest.mp hμ_reg
        have hno_node : ∀ z ∈ e.1.nodes, DiscPoint.IsAncestorOrEq c z →
            DiscPoint.IsAncestorOrEq z r → L < z.level → False := by
          intro z hz hcz hzr hLz
          let w' := r'.ancestor (z.level - L).toNat
          have hw'_lev : w'.level = z.level := by simp [w', hr'_lev]; omega
          have hw'_q : DiscPoint.IsAncestorOrEq w' q :=
            (DiscPoint.isAncestorOrEq_of_ancestor r' _).trans hr'_q
          have hz_eq : r.ancestor (z.level - L).toNat = z := by
            have := (DiscPoint.isAncestorOrEq_iff.mp hzr).2; rwa [hr_lev] at this
          have hhd : DiscPoint.horizDist w' z ≤ 1 := by
            rw [← hz_eq]; dsimp only [w']
            exact horizDist_ancestor_le_one_of_horizNeighbor hnbr _
          have hw'_ne_z : w' ≠ z := fun heq => hnot_cq (hcz.trans (heq ▸ hw'_q))
          have hnbr_zw' : DiscPoint.IsHorizNeighbor z w' :=
            (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mpr
              ⟨hw'_lev, le_antisymm hhd (Nat.pos_of_ne_zero fun h0 =>
                hw'_ne_z ((DiscPoint.horizDist_eq_zero_iff hw'_lev).mp h0))⟩).symm
          have hcz_lev : z.level ≤ c.level := (DiscPoint.isAncestorOrEq_iff.mp hcz).1
          have hν'w' : DiscPoint.IsAncestor ν' w' :=
            isAncestor_of_common_desc hw'_q hν'q (by omega)
          have hroot_w' : DiscPoint.IsAncestorOrEq T'.root w' :=
            (T'.nodes_sub hν'_mem).trans
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'w'))
          have hw'_in_T' : w' ∈ T'.nodes :=
            hsub_nbrs e he z hz w' (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr_zw') hroot_w'
          exact hnot_cq ((hcc_spec.2.2 w' hw'_in_T' hν'w').trans hw'_q)
        by_cases hμc : μ = c
        · subst hμc
          have hcr : DiscPoint.IsAncestorOrEq c r :=
            isAncestorOrEq_of_common_desc hr_p hcp (by omega)
          exact False.elim (hno_node c hμ_deep.1
            (DiscPoint.isAncestorOrEq_of_ancestor _ 0) hcr hlt_c)
        · have hμ_strict_c : DiscPoint.IsAncestor μ c :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hμ_deep.2.1).resolve_left hμc
          have hp_Tp : p ∈ e.1.nodes :=
            e.1.points_subset_nodes (by rw [hpts e he, Finset.mem_filter]; exact ⟨hp, hTp_p⟩)
          have hh_Tp : h ∈ e.1.nodes :=
            e.1.points_subset_nodes
              (by rw [hpts e he, Finset.mem_filter]; exact ⟨hh, hTp_root_eq ▸ hroot_h⟩)
          have hμ_p : DiscPoint.IsAncestor μ p :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hμ_strict_c)).trans
                hcp)).resolve_left (fun h1 => by
              have := hμ_strict_c.level_lt; have := (DiscPoint.isAncestorOrEq_iff.mp hcp).1
              rw [← h1] at this; omega)
          have hμ_h : DiscPoint.IsAncestor μ h :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hμ_strict_c)).trans
                hch)).resolve_left (fun h1 => by
              have := hμ_strict_c.level_lt; have := (DiscPoint.isAncestorOrEq_iff.mp hch).1
              rw [← h1] at this; omega)
          rcases e.1.node_trichotomy hμ_deep.1 with ⟨hordμ, _, _⟩ | ⟨_, hcoμ, _⟩ | ⟨_, _, hleafμ⟩
          · exact absurd (eq_of_mem_discRegion_of_isOrdinary hordμ hμ_reg).symm hμc
          · set z := e.1.compChild μ
            have hz_spec := e.1.compChild_spec hcoμ
            have hnot_zc : ¬ DiscPoint.IsAncestorOrEq z c :=
              ((e.1.mem_discRegion_of_isCompressed hcoμ).mp hμ_reg).2
            have hzp : DiscPoint.IsAncestorOrEq z p := hz_spec.2.2 p hp_Tp hμ_p
            have hzh : DiscPoint.IsAncestorOrEq z h := hz_spec.2.2 h hh_Tp hμ_h
            have hcz : DiscPoint.IsAncestorOrEq c z := by
              have hlt : z.level < c.level := by
                by_contra hle; push Not at hle
                exact hnot_zc (isAncestorOrEq_of_common_desc hcp hzp hle)
              exact isAncestorOrEq_of_common_desc hzp hcp hlt.le
            rcases le_or_gt z.level L with hle_z | hlt_z
            · have hrz : DiscPoint.IsAncestorOrEq r z :=
                isAncestorOrEq_of_common_desc hzp hr_p (by omega)
              exact d2_le_of_bridge_right_highest hpq hqp (hrz.trans hzh) hlev_ph
            · have hzr : DiscPoint.IsAncestorOrEq z r :=
                isAncestorOrEq_of_common_desc hr_p hzp (by omega)
              exact False.elim (hno_node z (e.1.skeleton_subset_nodes hz_spec.1) hcz hzr hlt_z)
          · exact False.elim ((e.1.isLeaf_iff_no_descendant_nodes hμ_deep.1).mp hleafμ
              ⟨p, hp_Tp, hμ_p⟩)
  · exact False.elim ((T'.isLeaf_iff_no_descendant_nodes hν'_mem).mp hleaf ⟨p, hp_T', hν'p⟩)

/-- **Case B (`¬ ν'.IsAncestor p`)**: `n_2^ext(ν')` together with `compCands(ν')` achieves exact
`d_2` optimality for every `q ∈ T'.discRegion ν'` against every `p ∈ P` with `¬ ν'.IsAncestor p`,
and the winning representative `r` always satisfies `¬ q.IsAncestor r`. -/
theorem d2_le_of_not_strictDesc {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} {T' : CompressedQuadtree D}
    (hb : BaseTablesSpec P M N baseTables) (href : RefinedTreeSpec P M baseTables T')
    {ν' q p : DiscPoint D} {nExt : Option (DiscPoint D)} {cCands : List (DiscPoint D)}
    (hq_reg : q ∈ T'.discRegion ν') (hp : p ∈ P) (hnot : ¬ DiscPoint.IsAncestor ν' p)
    (hnExt : IsExtNearest P ν' nExt)
    (hcCands_cov : ∀ w ∈ insert ν' ν'.horizNeighborFinset,
      ∀ e ∈ baseTables, ∀ ν, w ∈ e.1.discRegion ν → e.1.IsCompressed ν →
        ∃ h ∈ cCands, h ∈ P ∧ DiscPoint.IsAncestorOrEq (e.1.compChild ν) h ∧
          ∀ x ∈ P, DiscPoint.IsAncestor ν x → x.level ≤ h.level) :
    ∃ r ∈ nExt.toList ++ cCands, d2 q r ≤ d2 q p ∧ ¬ DiscPoint.IsAncestor q r := by
  obtain ⟨hlev, -, hcov, hpts, -, -⟩ := baseTablesSpec_iff.mp hb
  obtain ⟨hT'_lev, -, hsub_nodes, hsub_nbrs⟩ := refinedTreeSpec_iff.mp href
  have hdeep' := T'.mem_discRegion_iff_deepest.mp hq_reg
  have hν'_mem : ν' ∈ T'.nodes := hdeep'.1
  have hν'q : DiscPoint.IsAncestorOrEq ν' q := hdeep'.2.1
  cases hn : nExt with
  | none =>
    rw [hn] at hnExt; exact absurd (hnExt p hp) hnot
  | some rExt =>
    rw [hn] at hnExt
    obtain ⟨hrExt_P, hrExt_not, hrExt_min⟩ := hnExt
    have hnot_qrExt : ¬ DiscPoint.IsAncestor q rExt := fun h => by
      have h1 := hν'q.trans (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h))
      exact hrExt_not ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h1).resolve_left
        (fun heq => by
          have := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
          have := h.level_lt; rw [← heq] at this; omega))
    have hupper : d2 q rExt ≤ (ν'.level - q.level).toNat + d2 ν' p :=
      (d2_le_d1_add_d2_of_not_strictDesc hν'q hrExt_not).trans
        (Nat.add_le_add_left (hrExt_min p hp hnot) _)
    by_cases hpν' : DiscPoint.IsAncestorOrEq p ν'
    · refine ⟨rExt, by simp, hupper.trans ?_, hnot_qrExt⟩
      have hpq : DiscPoint.IsAncestorOrEq p q := hpν'.trans hν'q
      rw [d2_of_isAncestorOrEq hpq, d2_of_isAncestorOrEq hpν']
      have := (DiscPoint.isAncestorOrEq_iff.mp hpν').1
      have := (DiscPoint.isAncestorOrEq_iff.mp hν'q).1
      omega
    · have hqp : ¬ DiscPoint.IsAncestorOrEq q p := fun h1 => by
        rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp (hν'q.trans h1) with rfl | hs
        · exact hpν' (DiscPoint.isAncestorOrEq_of_ancestor _ 0)
        · exact hnot hs
      have hpq : ¬ DiscPoint.IsAncestorOrEq p q := fun h1 => by
        rcases le_total ν'.level p.level with hle | hle
        · exact hpν' (isAncestorOrEq_of_common_desc hν'q h1 hle)
        · rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              (isAncestorOrEq_of_common_desc h1 hν'q hle) with rfl | hs
          · exact hpν' (DiscPoint.isAncestorOrEq_of_ancestor _ 0)
          · exact hnot hs
      rcases le_or_gt ν'.level (bridgeLevel q p) with hge | hlt
      · refine ⟨rExt, by simp, hupper.trans ?_, hnot_qrExt⟩
        rw [← d2_eq_d1_add_d2_of_bridgeLevel_ge hν'q hnot (Or.inr hge)]
      · set r' := bridgeLeft q p
        set r := bridgeRight q p
        have hnbr := bridgeLeft_isHorizNeighbor_bridgeRight hpq hqp
        have hr'_lev : r'.level = bridgeLevel q p := bridgeLeft_level q p
        have hr_lev : r.level = bridgeLevel q p := bridgeRight_level q p
        have hr'_q : DiscPoint.IsAncestorOrEq r' q := bridgeLeft_isAncestorOrEq q p
        have hr_p : DiscPoint.IsAncestorOrEq r p := bridgeRight_isAncestorOrEq q p
        have hν'r' : DiscPoint.IsAncestor ν' r' :=
          isAncestor_of_common_desc hr'_q hν'q (by omega)
        have hr'_reg : r' ∈ T'.discRegion ν' := by
          rw [T'.mem_discRegion_iff_deepest]
          exact ⟨hν'_mem, DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'r'),
            fun μ hμ hμr' => hdeep'.2.2 μ hμ (hμr'.trans hr'_q)⟩
        obtain ⟨e, he, hTp_p⟩ := hcov p hp
        have hTp_lev : e.1.root.level = M := hlev e he
        have hν'_le_M : ν'.level ≤ M := hT'_lev ▸ (DiscPoint.isAncestorOrEq_iff.mp
          (T'.nodes_sub hν'_mem)).1
        have hTp_r : DiscPoint.IsAncestorOrEq e.1.root r :=
          isAncestorOrEq_of_common_desc hr_p hTp_p (by omega)
        obtain ⟨ν, ⟨-, hr_reg⟩, -⟩ := e.1.discRegion_partition hTp_r
        have hr_not_T : r ∉ e.1.nodes := by
          intro hr_in
          have hroot_r' : DiscPoint.IsAncestorOrEq T'.root r' :=
            (T'.nodes_sub hν'_mem).trans
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν'r'))
          have hr'_in_T' : r' ∈ T'.nodes := hsub_nbrs e he r hr_in r'
            (DiscPoint.mem_horizNeighborFinset_iff.mpr hnbr.symm) hroot_r'
          have hle := (DiscPoint.isAncestorOrEq_iff.mp (hdeep'.2.2 r' hr'_in_T' hr'_q)).1
          omega
        have hν_deep := e.1.mem_discRegion_iff_deepest.mp hr_reg
        have hν_strict_r : DiscPoint.IsAncestor ν r :=
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hν_deep.2.1).resolve_left
            (fun h1 => hr_not_T (h1 ▸ hν_deep.1))
        have hp_Tp : p ∈ e.1.nodes :=
          e.1.points_subset_nodes (by rw [hpts e he, Finset.mem_filter]; exact ⟨hp, hTp_p⟩)
        have hν_p : DiscPoint.IsAncestor ν p :=
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
            ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hν_strict_r)).trans
              hr_p)).resolve_left (fun h1 => by
            have := hν_strict_r.level_lt; have := (DiscPoint.isAncestorOrEq_iff.mp hr_p).1
            rw [← h1] at this; omega)
        have hν_co : e.1.IsCompressed ν := by
          rcases e.1.node_trichotomy hν_deep.1 with ⟨hordν, _, _⟩ | ⟨_, hcoν, _⟩ | ⟨_, _, hleafν⟩
          · exact absurd (eq_of_mem_discRegion_of_isOrdinary hordν hr_reg ▸ hν_deep.1) hr_not_T
          · exact hcoν
          · exact False.elim ((e.1.isLeaf_iff_no_descendant_nodes hν_deep.1).mp hleafν
              ⟨p, hp_Tp, hν_p⟩)
        have hcc_p : DiscPoint.IsAncestorOrEq (e.1.compChild ν) p :=
          (e.1.compChild_spec hν_co).2.2 p hp_Tp hν_p
        have hnot_cc_r : ¬ DiscPoint.IsAncestorOrEq (e.1.compChild ν) r :=
          ((e.1.mem_discRegion_of_isCompressed hν_co).mp hr_reg).2
        have hr_cc : DiscPoint.IsAncestorOrEq r (e.1.compChild ν) := by
          have hlt2 : (e.1.compChild ν).level < r.level := by
            by_contra hle; push Not at hle
            exact hnot_cc_r (isAncestorOrEq_of_common_desc hr_p hcc_p hle)
          exact isAncestorOrEq_of_common_desc hcc_p hr_p hlt2.le
        have hbridge := discrete_bridge_compressed_mem_cands (hsub_nodes e he) (hsub_nbrs e he)
          hr'_reg (by omega) hnbr hr_reg hr_not_T
        obtain ⟨h, hh_mem, -, hcc_h, hmax_h⟩ :=
          hcCands_cov _ hbridge.2.1 e he ν hbridge.2.2 hν_co
        have hrh : DiscPoint.IsAncestorOrEq r h := hr_cc.trans hcc_h
        have hnot_qh : ¬ DiscPoint.IsAncestor q h := fun h1 => by
          have hr'h : DiscPoint.IsAncestorOrEq r' h :=
            hr'_q.trans (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1))
          have h2 := isAncestorOrEq_of_common_desc hrh hr'h (by omega)
          have h3 := isAncestorOrEq_of_common_desc hr'h hrh (by omega)
          exact hnbr.2.1 (DiscPoint.IsAncestorOrEq.antisymm h2 h3)
        exact ⟨h, List.mem_append_right _ hh_mem,
          d2_le_of_bridge_right_highest hpq hqp hrh (hmax_h p hp hν_p), hnot_qh⟩

/-! ### Root external candidate list -/

/-- Computes the external candidate list for the root `r` of a refined tree `T'` at level `M`:
`[r]` (if `r ∈ P`) together with `h_P(T.root)` for every `T ∈ baseTables` with `T.root ≠ r`. -/
def rootExtCandsM {D : ℕ} (baseTables : List (BaseTable D)) (r : DiscPoint D) :
    TimeM ℕ (List (DiscPoint D)) := do
  let inP ← isInBasePM (baseTables.map Prod.fst) r
  let others := baseTables.filterMap fun e =>
    if e.1.root ≠ r then
      if h : 0 < e.2.size then (e.2[0]'h).1 else none
    else none
  TimeM.tick baseTables.length
  pure ((if inP then [r] else []) ++ others)

theorem rootExtCandsM_spec {D : ℕ} {P : Finset (DiscPoint D)} {M : ℤ} {N : ℕ}
    {baseTables : List (BaseTable D)} (hb : BaseTablesSpec P M N baseTables)
    {r : DiscPoint D} (hr_lev : r.level = M) :
    (rootExtCandsM baseTables r).ret.length ≤ baseTables.length + 1 ∧
    (rootExtCandsM baseTables r).time ≤ 2 * baseTables.length + Nat.clog 2 (N + 1) ∧
    (∀ c ∈ (rootExtCandsM baseTables r).ret, c ∈ P ∧ ¬ DiscPoint.IsAncestor r c) ∧
    (∀ p ∈ P, ¬ DiscPoint.IsAncestor r p →
      ∃ c ∈ (rootExtCandsM baseTables r).ret, d2 r c ≤ d2 r p) := by
  obtain ⟨hlev, -, hcov, -, -, htbl⟩ := baseTablesSpec_iff.mp hb
  unfold rootExtCandsM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    List.length_append, List.mem_append]
  have htm := isInBasePM_time_of_baseTables hb r
  have hlen_inP : (if (isInBasePM (baseTables.map Prod.fst) r).ret = true then [r] else []).length ≤
      1 := by split_ifs <;> simp
  have hlen_oth : (baseTables.filterMap fun e =>
      if e.1.root ≠ r then if h : 0 < e.2.size then (e.2[0]'h).1 else none else none).length ≤
      baseTables.length := List.length_filterMap_le _ _
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro c hc
    rcases hc with h1 | h2
    · split_ifs at h1 with hinP
      · simp only [List.mem_singleton] at h1; subst h1
        exact ⟨(isInBasePM_of_baseTables hb c).mp hinP, fun h => h.ne rfl⟩
      · simp at h1
    · rw [List.mem_filterMap] at h2
      obtain ⟨e, he, hval⟩ := h2
      split_ifs at hval with hne h0
      obtain ⟨hsz, hspec⟩ := htbl e he
      obtain ⟨h0', hrt⟩ := e.1.sortedNodes_zero_eq_root
      have hhi := (hspec 0 h0' h0).1
      rw [hrt, hval] at hhi
      obtain ⟨hcP, herc, -⟩ := isHighestIn_some_iff.mp hhi
      refine ⟨hcP, fun hanc => ?_⟩
      have hre := hlev e he
      have heq := DiscPoint.IsAncestorOrEq.antisymm
        (isAncestorOrEq_of_common_desc herc
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc)) (by omega))
        (isAncestorOrEq_of_common_desc
          (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc)) herc (by omega))
      exact hne heq.symm
  · intro p hp hnot
    by_cases hpr : p = r
    · subst hpr
      have hinP := (isInBasePM_of_baseTables hb p).mpr hp
      exact ⟨p, Or.inl (by simp [hinP]), le_refl _⟩
    · obtain ⟨e, he, hroot_p⟩ := hcov p hp
      have hne : e.1.root ≠ r := fun heq => by
        rw [heq] at hroot_p
        exact hnot ((DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hroot_p).resolve_left
          (fun h => hpr h.symm))
      obtain ⟨hsz, hspec⟩ := htbl e he
      obtain ⟨h0', hrt⟩ := e.1.sortedNodes_zero_eq_root
      have h0 : 0 < e.2.size := by omega
      have hhi := (hspec 0 h0' h0).1
      rw [hrt] at hhi
      cases hval : (e.2[0]'h0).1 with
      | none =>
        rw [hval] at hhi; exact absurd hroot_p ((isHighestIn_none_iff.mp hhi) p hp)
      | some h =>
        rw [hval] at hhi
        obtain ⟨-, herh, hmax⟩ := isHighestIn_some_iff.mp hhi
        refine ⟨h, Or.inr (List.mem_filterMap.mpr ⟨e, he, by simp [hne, h0, hval]⟩), ?_⟩
        exact d2_le_of_same_level_other_highest (hr_lev.trans (hlev e he).symm) hne.symm
          hroot_p herh (hmax p hp hroot_p)

end Papers.arxiv_2402_14604
