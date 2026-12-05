module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01057.ParameterizedDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Dynamic Programming for Minimal Vertex Cover Knapsack

Formalization of Theorem `\label{fptminimal}` (Section 5, lines 1231–1322) of Dey, Hota, Kolay,
and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`).

Each vertex in the current bag carries one of three states (`BagState`):

* `out`: vertex is outside the cover `U`;
* `done`: vertex is in `U` and already has a private neighbor outside `U` inside `T.subtreeVerts`;
* `need`: vertex is in `U` and still requires a private neighbor outside `U`.

Working with forgotten-vertex weights and values (`U \ T.bag`) yields exact, subtraction-free
transitions at all four nice-tree node types (`leaf`, `introduce`, `forget`, `join`), resolving
all four transition issues in the source proof (`main.tex:1275, 1283, 1292, 1298`) and achieving
`5^{tw + 1} · n · (min{s, d} + 1)^2` operations (strictly within
`8^{O(tw)} · n · (min{s, d} + 1)^2`).

## Main definitions

* `BagState`: three-state bag encoding (`out`, `done`, `need`).
* `IsExactPartialMinimalVC`: exact partial minimal vertex cover invariant over a `NiceTree`.
* `minimalVCKWeightTable`, `minimalVCKValueTable`, `minimalVCKDPSolve`, `minimalVCKDPOps`:
  dual DP tables, solver, and operation count for `\minimalvcknapsack`.

## Main results

* `minimalVCKWeightTable_spec`, `minimalVCKValueTable_spec`: exact DP table specifications.
* `minimalVCKDPSolve_eq_true_iff`, `minimalVCKDPOps_le`, `minimalVCK_treewidth_algorithm`:
  Theorem `\label{fptminimal}`.
-/

public section

namespace Papers.arxiv_2406_01057

open SimpleGraph SimpleGraph.NiceTree

/-! ### Section 1: Three-State Partial Minimal Vertex Cover Invariant -/

/-- Three-state encoding for bag vertices in the `\minimalvcknapsack` DP. -/
inductive BagState where
  /-- Vertex is outside the cover. -/
  | out : BagState
  /-- Vertex is in the cover and already has a private neighbor inside `T.subtreeVerts`. -/
  | done : BagState
  /-- Vertex is in the cover and still requires a private neighbor outside the cover. -/
  | need : BagState
  deriving DecidableEq, Repr

/-- Exact partial minimal vertex cover invariant at a nice-tree node `T` for bag state `f`:
1. `U` is a subgraph vertex cover of `G[T.subtreeVerts]`;
2. `f` agrees with membership in `U` on `T.bag` (`v ∈ U ↔ f v ≠ .out`);
3. every forgotten cover vertex `u ∈ U \ T.bag` already has a private neighbor in `T.subtreeVerts`;
4. for `v ∈ T.bag`, `f v = .done` iff `v ∈ U` and `v` has a private neighbor in `T.subtreeVerts`. -/
@[expose] def IsExactPartialMinimalVC {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (T : NiceTree V) (f : V → BagState) (U : Finset V) : Prop :=
  IsSubgraphVC G T.subtreeVerts U ∧
    (∀ v ∈ T.bag, v ∈ U ↔ f v ≠ .out) ∧
    (∀ u ∈ U \ T.bag, ∃ w ∈ T.subtreeVerts, G.Adj u w ∧ w ∉ U) ∧
    (∀ v ∈ T.bag, f v = .done ↔ v ∈ U ∧ ∃ w ∈ T.subtreeVerts, G.Adj v w ∧ w ∉ U)

private lemma isExactPartialMinimalVC_root_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (N : G.NiceTreeDecomposition) (f : V → BagState) {U : Finset V} :
    IsExactPartialMinimalVC G N.tree f U ↔ IsMinimalVertexCover G (U : Set V) := by
  have hmem : ∀ x : V, x ∈ N.tree.subtreeVerts := N.exists_mem_bag
  rw [IsExactPartialMinimalVC, isSubgraphVC_root_iff N, N.bag_root, Finset.sdiff_empty,
    isMinimalVertexCover_iff_exists_adj_notMem]
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, true_and, and_true,
    hmem, Finset.mem_coe]

/-- Update a bag-state function at a single vertex `v`. -/
@[expose] def setBagState {V : Type*} [DecidableEq V] (f : V → BagState) (v : V) (s : BagState) :
    V → BagState :=
  fun x ↦ if x = v then s else f x

/-- Child state obtained from `f` by demoting the subset `R` of neighbors of `v` from `.done` to
`.need`. -/
@[expose] def demoteNeighbors {V : Type*} [DecidableEq V] (f : V → BagState) (R : Finset V) :
    V → BagState :=
  fun x ↦ if x ∈ R then .need else f x

/-- Left branch state of a join split `(A₁, C)` (`A₁ ⊆ D = {v ∈ B | f v = .done}`, `C ⊆ A₁`). -/
@[expose] def joinLeftState {V : Type*} [DecidableEq V] (f : V → BagState) (A₁ : Finset V) :
    V → BagState :=
  fun x ↦ if x ∈ A₁ then .done else if f x = .done then .need else f x

/-- Right branch state of a join split `(A₁, C)` (`A₁ ⊆ D`, `C ⊆ A₁`). -/
@[expose] def joinRightState {V : Type*} [DecidableEq V] (f : V → BagState) (D A₁ C : Finset V) :
    V → BagState :=
  fun x ↦ if x ∈ (D \ A₁) ∪ C then .done else if f x = .done then .need else f x

/-! ### Section 2: Dual DP Tables for `\minimalvcknapsack` -/

section MinimalDP

variable {V : Type*} [DecidableEq V]

/-- Weight-indexed 3-state DP table for `\minimalvcknapsack`. -/
@[expose] def minimalVCKWeightTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ)
    (s : ℕ) : NiceTree V → (V → BagState) → Fin (s + 1) → Option ℕ
  | .leaf, _, b => if b.1 = 0 then some 0 else none
  | .introduce v child, f, b =>
    let childTbl := minimalVCKWeightTable G w α s child
    match f v with
    | .out =>
      if ∀ u ∈ child.bag, G.Adj v u → f u = .done then
        let Nv := child.bag.filter fun u ↦ G.Adj v u
        Nv.powerset.fold optMax none fun R ↦ childTbl (demoteNeighbors f R) b
      else none
    | .done =>
      if ∃ u ∈ child.bag, G.Adj v u ∧ f u = .out then childTbl f b else none
    | .need =>
      if ∀ u ∈ child.bag, G.Adj v u → f u ≠ .out then childTbl f b else none
  | .forget v child, f, b =>
    let childTbl := minimalVCKWeightTable G w α s child
    let b0 := childTbl (setBagState f v .out) b
    let b1 :=
      if h : w v ≤ b.1 then
        (childTbl (setBagState f v .done) ⟨b.1 - w v, by omega⟩).map (· + α v)
      else none
    optMax b0 b1
  | .join left right, f, b =>
    let tblL := minimalVCKWeightTable G w α s left
    let tblR := minimalVCKWeightTable G w α s right
    let D := left.bag.filter fun v ↦ f v = .done
    D.powerset.fold optMax none fun A₁ ↦
      A₁.powerset.fold optMax none fun C ↦
        let gL := joinLeftState f A₁
        let gR := joinRightState f D A₁ C
        Fin.foldl (b.1 + 1)
          (fun acc (i : Fin (b.1 + 1)) ↦
            optMax acc (optAdd (tblL gL ⟨i.1, by omega⟩) (tblR gR ⟨b.1 - i.1, by omega⟩)))
          none

/-- Value-indexed 3-state DP table for `\minimalvcknapsack`. -/
@[expose] def minimalVCKValueTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ)
    (d : ℕ) : NiceTree V → (V → BagState) → Fin (d + 1) → Option ℕ
  | .leaf, _, c => if c.1 = 0 then some 0 else none
  | .introduce v child, f, c =>
    let childTbl := minimalVCKValueTable G w α d child
    match f v with
    | .out =>
      if ∀ u ∈ child.bag, G.Adj v u → f u = .done then
        let Nv := child.bag.filter fun u ↦ G.Adj v u
        Nv.powerset.fold optMin none fun R ↦ childTbl (demoteNeighbors f R) c
      else none
    | .done =>
      if ∃ u ∈ child.bag, G.Adj v u ∧ f u = .out then childTbl f c else none
    | .need =>
      if ∀ u ∈ child.bag, G.Adj v u → f u ≠ .out then childTbl f c else none
  | .forget v child, f, c =>
    let childTbl := minimalVCKValueTable G w α d child
    let b0 := childTbl (setBagState f v .out) c
    let b1 :=
      if c.1 < d then
        if h : α v ≤ c.1 then
          (childTbl (setBagState f v .done) ⟨c.1 - α v, by omega⟩).map (· + w v)
        else none
      else
        (sufMin d (childTbl (setBagState f v .done)) ⟨d - α v, by omega⟩).map (· + w v)
    optMin b0 b1
  | .join left right, f, c =>
    let tblL := minimalVCKValueTable G w α d left
    let tblR := minimalVCKValueTable G w α d right
    let D := left.bag.filter fun v ↦ f v = .done
    D.powerset.fold optMin none fun A₁ ↦
      A₁.powerset.fold optMin none fun C ↦
        let gL := joinLeftState f A₁
        let gR := joinRightState f D A₁ C
        if c.1 < d then
          Fin.foldl (c.1 + 1)
            (fun acc (i : Fin (c.1 + 1)) ↦
              optMin acc (optAdd (tblL gL ⟨i.1, by omega⟩) (tblR gR ⟨c.1 - i.1, by omega⟩)))
            none
        else
          let sufR := sufMin d (tblR gR)
          Fin.foldl (d + 1)
            (fun acc (i : Fin (d + 1)) ↦
              optMin acc (optAdd (tblL gL i) (sufR ⟨d - i.1, by omega⟩)))
            none

/-! ### Section 3: Exact Transition Equivalence Lemmas -/

private lemma introduce_out_exact {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) (hsep : ∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag)
    {f : V → BagState} (hfv : f v = .out) {U : Finset V} :
    IsExactPartialMinimalVC G (NiceTree.introduce v child) f U ↔
      (∀ u ∈ child.bag, G.Adj v u → f u = .done) ∧
        ∃ R ⊆ child.bag.filter (G.Adj v),
          IsExactPartialMinimalVC G child (demoteNeighbors f R) U := by
  have hsdiff_eq (hvU : v ∉ U) : U \ insert v child.bag = U \ child.bag := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn (Or.inr hxB)⟩,
      fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim (fun hxv ↦ hvU (hxv ▸ hxU)) hxB⟩⟩
  constructor
  · rintro ⟨hvc, hbag, hforg, hdone⟩
    simp only [bag, subtreeVerts] at hvc hbag hforg hdone
    have hvU : v ∉ U := (hbag v (Finset.mem_insert_self v _)).not.mpr (by simp [hfv])
    have hUerase : U.erase v = U := Finset.erase_eq_of_notMem hvU
    rw [isSubgraphVC_introduce_iff hv hsep, hUerase] at hvc
    have hall : ∀ u ∈ child.bag, G.Adj v u → f u = .done := fun u hu hvu ↦
      (hdone u (Finset.mem_insert_of_mem hu)).mpr
        ⟨(hvc.2.resolve_left hvU) u hu hvu, v, Finset.mem_insert_self v _, hvu.symm, hvU⟩
    let R : Finset V := (child.bag.filter (G.Adj v)).filter fun u ↦
      ¬∃ w ∈ child.subtreeVerts, G.Adj u w ∧ w ∉ U
    refine ⟨hall, R, Finset.filter_subset _ _, hvc.1, fun x hx ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩
    · have hfx := hbag x (Finset.mem_insert_of_mem hx)
      dsimp [demoteNeighbors]; split_ifs with hxR
      · have hxd : f x = .done := hall x hx (Finset.mem_filter.mp (Finset.mem_filter.mp hxR).1).2
        simp [hfx, hxd]
      · exact hfx
    · rw [← hsdiff_eq hvU] at hu
      obtain ⟨w, hw, huw, hwU⟩ := hforg u hu
      have hw_ne : w ≠ v := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hu).2
          (Finset.mem_insert_of_mem (hsep u (hvc.1.1 (Finset.mem_sdiff.mp hu).1) huw.symm))
      exact ⟨w, (Finset.mem_insert.mp hw).resolve_left hw_ne, huw, hwU⟩
    · dsimp [demoteNeighbors]; split_ifs with hxR
      · simp only [false_iff, not_and]
        exact fun _ ↦ (Finset.mem_filter.mp hxR).2
      · rw [hdone x (Finset.mem_insert_of_mem hx)]
        constructor
        · rintro ⟨hxU, w, hw, hxw, hwU⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · refine ⟨hxU, ?_⟩
            by_contra hno
            exact hxR (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxw.symm⟩, hno⟩)
          · exact ⟨hxU, w, hw', hxw, hwU⟩
        · rintro ⟨hxU, w, hw, hxw, hwU⟩
          exact ⟨hxU, w, Finset.mem_insert_of_mem hw, hxw, hwU⟩
  · rintro ⟨hall, R, hRsub, hvc', hbag', hforg', hdone'⟩
    have hvU : v ∉ U := fun h ↦ hv (hvc'.1 h)
    have hUerase : U.erase v = U := Finset.erase_eq_of_notMem hvU
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [subtreeVerts]
      rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
      refine ⟨hvc', Or.inr fun u hu hvu ↦ ?_⟩
      have hfu : f u = .done := hall u hu hvu
      exact (hbag' u hu).mpr (by dsimp [demoteNeighbors]; split_ifs <;> simp [hfu])
    · intro x hx
      simp only [bag] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [hvU, hfv]
      · have hfx := hbag' x hx'
        dsimp [demoteNeighbors] at hfx; split_ifs at hfx with hxR
        · have : f x = .done := hall x hx' (Finset.mem_filter.mp (hRsub hxR)).2
          simpa [this] using hfx
        · exact hfx
    · intro u hu
      simp only [bag, subtreeVerts] at hu ⊢
      rw [hsdiff_eq hvU] at hu
      obtain ⟨w, hw, huw, hwU⟩ := hforg' u hu
      exact ⟨w, Finset.mem_insert_of_mem hw, huw, hwU⟩
    · intro x hx
      simp only [bag, subtreeVerts] at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [hvU, hfv]
      · have hdx := hdone' x hx'
        dsimp [demoteNeighbors] at hdx; split_ifs at hdx with hxR
        · have hfx : f x = .done := hall x hx' (Finset.mem_filter.mp (hRsub hxR)).2
          have hvu : G.Adj v x := (Finset.mem_filter.mp (hRsub hxR)).2
          have hxU : x ∈ U := (hbag' x hx').mpr (by dsimp [demoteNeighbors]; simp [hxR])
          simp only [hfx, hxU, true_and, true_iff]
          exact ⟨v, Finset.mem_insert_self v _, hvu.symm, hvU⟩
        · rw [hdx]
          constructor
          · rintro ⟨hxU, w, hw, hxw, hwU⟩
            exact ⟨hxU, w, Finset.mem_insert_of_mem hw, hxw, hwU⟩
          · rintro ⟨hxU, w, hw, hxw, hwU⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hdx.mp (hall x hx' hxw.symm)
            · exact ⟨hxU, w, hw', hxw, hwU⟩

private lemma introduce_in_exact {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) (hsep : ∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag)
    {f : V → BagState} (hfv : f v ≠ .out) {U : Finset V} :
    IsExactPartialMinimalVC G (NiceTree.introduce v child) f U ↔
      v ∈ U ∧
        (f v = .done ↔ ∃ u ∈ child.bag, G.Adj v u ∧ f u = .out) ∧
        IsExactPartialMinimalVC G child f (U.erase v) := by
  have hsub_u (hU : U ⊆ insert v child.subtreeVerts) :
      U \ insert v child.bag = U.erase v \ child.bag := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩,
      fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩⟩
  constructor
  · rintro ⟨hvc, hbag, hforg, hdone⟩
    have hvU : v ∈ U := (hbag v (Finset.mem_insert_self v _)).mpr hfv
    have hvc' := (isSubgraphVC_introduce_iff hv hsep).mp hvc
    have hbag' : ∀ x ∈ child.bag, x ∈ U.erase v ↔ f x ≠ .out := fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hx)
      rw [Finset.mem_erase, and_iff_right hxv]
      exact hbag x (Finset.mem_insert_of_mem hx)
    have hfv_iff : f v = .done ↔ ∃ u ∈ child.bag, G.Adj v u ∧ f u = .out := by
      rw [hdone v (Finset.mem_insert_self v _), and_iff_right hvU]
      constructor
      · rintro ⟨w, hw, hvw, hwU⟩
        have hwv : w ≠ v := hvw.ne.symm
        have hw' : w ∈ child.subtreeVerts := (Finset.mem_insert.mp hw).resolve_left hwv
        have hwb : w ∈ child.bag := hsep w hw' hvw
        refine ⟨w, hwb, hvw, ?_⟩
        by_contra hfw
        exact hwU ((hbag w (Finset.mem_insert_of_mem hwb)).mpr hfw)
      · rintro ⟨u, hu, hvu, hfu⟩
        refine ⟨u, Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts hu), hvu, ?_⟩
        intro huU; exact (hbag u (Finset.mem_insert_of_mem hu)).mp huU hfu
    refine ⟨hvU, hfv_iff, hvc'.1, hbag', fun u hu ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← hsub_u hvc.1] at hu
      obtain ⟨w, hw, huw, hwU⟩ := hforg u hu
      have hwv : w ≠ v := fun h ↦ hwU (h ▸ hvU)
      exact ⟨w, (Finset.mem_insert.mp hw).resolve_left hwv, huw,
        fun h ↦ hwU (Finset.mem_of_mem_erase h)⟩
    · rw [hdone x (Finset.mem_insert_of_mem hx)]
      have hxv : x ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hx)
      constructor
      · rintro ⟨hxU, w, hw, hxw, hwU⟩
        have hwv : w ≠ v := fun h ↦ hwU (h ▸ hvU)
        exact ⟨Finset.mem_erase.mpr ⟨hxv, hxU⟩, w, (Finset.mem_insert.mp hw).resolve_left hwv, hxw,
          fun h ↦ hwU (Finset.mem_of_mem_erase h)⟩
      · rintro ⟨hxU, w, hw, hxw, hwU⟩
        refine ⟨Finset.mem_of_mem_erase hxU, w, Finset.mem_insert_of_mem hw, hxw, fun h ↦ ?_⟩
        have hwv : w ≠ v := fun h' ↦ hv (h' ▸ hw)
        exact hwU (Finset.mem_erase.mpr ⟨hwv, h⟩)
  · rintro ⟨hvU, hfv_iff, hvc', hbag', hforg', hdone'⟩
    have hU : U ⊆ insert v child.subtreeVerts := fun x hx ↦ by
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self x _
      · exact Finset.mem_insert_of_mem (hvc'.1 (Finset.mem_erase.mpr ⟨hxv, hx⟩))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [subtreeVerts]
      exact (isSubgraphVC_introduce_iff hv hsep).mpr ⟨hvc', Or.inl hvU⟩
    · intro x hx
      simp only [bag] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [hvU, hfv]
      · have hxv : x ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hx')
        simpa [Finset.mem_erase, hxv] using hbag' x hx'
    · intro u hu
      simp only [bag, subtreeVerts] at hu ⊢
      rw [hsub_u hU] at hu
      obtain ⟨w, hw, huw, hwU⟩ := hforg' u hu
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      exact ⟨w, Finset.mem_insert_of_mem hw, huw, fun h ↦ hwU (Finset.mem_erase.mpr ⟨hwv, h⟩)⟩
    · intro x hx
      simp only [bag, subtreeVerts] at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [hfv_iff, and_iff_right hvU]
        constructor
        · rintro ⟨u, hu, hvu, hfu⟩
          refine ⟨u, Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts hu), hvu, fun huU ↦ ?_⟩
          have huv : u ≠ x := hvu.ne.symm
          exact (hbag' u hu).mp (Finset.mem_erase.mpr ⟨huv, huU⟩) hfu
        · rintro ⟨w, hw, hvw, hwU⟩
          have hwv : w ≠ x := hvw.ne.symm
          have hw' : w ∈ child.subtreeVerts := (Finset.mem_insert.mp hw).resolve_left hwv
          have hwb : w ∈ child.bag := hsep w hw' hvw
          refine ⟨w, hwb, hvw, ?_⟩
          by_contra hfw
          exact hwU (Finset.mem_of_mem_erase ((hbag' w hwb).mpr hfw))
      · have hxv : x ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hx')
        rw [hdone' x hx']
        constructor
        · rintro ⟨hxU, w, hw, hxw, hwU⟩
          have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
          exact ⟨Finset.mem_of_mem_erase hxU, w, Finset.mem_insert_of_mem hw, hxw,
            fun h ↦ hwU (Finset.mem_erase.mpr ⟨hwv, h⟩)⟩
        · rintro ⟨hxU, w, hw, hxw, hwU⟩
          have hwv : w ≠ v := fun h ↦ hwU (h ▸ hvU)
          exact ⟨Finset.mem_erase.mpr ⟨hxv, hxU⟩, w, (Finset.mem_insert.mp hw).resolve_left hwv,
            hxw, fun h ↦ hwU (Finset.mem_of_mem_erase h)⟩

private lemma forget_exact {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hv : v ∈ child.bag) {f : V → BagState} {U : Finset V} :
    IsExactPartialMinimalVC G (NiceTree.forget v child) f U ↔
      (v ∉ U ∧ IsExactPartialMinimalVC G child (setBagState f v .out) U) ∨
        (v ∈ U ∧ IsExactPartialMinimalVC G child (setBagState f v .done) U) := by
  have hmem (s : BagState) :
      (∀ x ∈ child.bag, x ∈ U ↔ setBagState f v s x ≠ .out) ↔
        ((v ∈ U ↔ s ≠ .out) ∧ ∀ x ∈ child.bag.erase v, x ∈ U ↔ f x ≠ .out) := by
    constructor
    · intro h
      refine ⟨by simpa [setBagState] using h v hv, fun x hx ↦ ?_⟩
      obtain ⟨hxv, hxB⟩ := Finset.mem_erase.mp hx
      simpa [setBagState, hxv] using h x hxB
    · rintro ⟨hv_iff, hrest⟩ x hx
      by_cases hxv : x = v
      · subst hxv; simpa [setBagState] using hv_iff
      · simpa [setBagState, hxv] using hrest x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
  have hdone_split (s : BagState) :
      (∀ x ∈ child.bag, setBagState f v s x = .done ↔
          x ∈ U ∧ ∃ w ∈ child.subtreeVerts, G.Adj x w ∧ w ∉ U) ↔
        ((s = .done ↔ v ∈ U ∧ ∃ w ∈ child.subtreeVerts, G.Adj v w ∧ w ∉ U) ∧
          ∀ x ∈ child.bag.erase v, f x = .done ↔
            x ∈ U ∧ ∃ w ∈ child.subtreeVerts, G.Adj x w ∧ w ∉ U) := by
    constructor
    · intro h
      refine ⟨by simpa [setBagState] using h v hv, fun x hx ↦ ?_⟩
      obtain ⟨hxv, hxB⟩ := Finset.mem_erase.mp hx
      simpa [setBagState, hxv] using h x hxB
    · rintro ⟨hv_iff, hrest⟩ x hx
      by_cases hxv : x = v
      · subst hxv; simpa [setBagState] using hv_iff
      · simpa [setBagState, hxv] using hrest x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
  simp only [IsExactPartialMinimalVC, bag, subtreeVerts, hmem, hdone_split]
  constructor
  · rintro ⟨hvc, hbag, hforg, hdone⟩
    by_cases hvU : v ∈ U
    · right
      have hv_priv : ∃ w ∈ child.subtreeVerts, G.Adj v w ∧ w ∉ U :=
        hforg v (Finset.mem_sdiff.mpr ⟨hvU, by simp⟩)
      refine ⟨hvU, hvc, ⟨by simp [hvU], hbag⟩, fun u hu ↦ hforg u ?_,
        ⟨by simp [hvU, hv_priv], hdone⟩⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
        fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase h)⟩
    · left
      refine ⟨hvU, hvc, ⟨by simp [hvU], hbag⟩, fun u hu ↦ hforg u ?_,
        ⟨by simp [hvU], hdone⟩⟩
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
        fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase h)⟩
  · rintro (⟨hvU, hvc, ⟨_, hbag⟩, hforg, ⟨_, hdone⟩⟩ | ⟨hvU, hvc, ⟨_, hbag⟩, hforg, ⟨hv_done,
    hdone⟩⟩)
    · refine ⟨hvc, hbag, fun u hu ↦ ?_, hdone⟩
      obtain ⟨huU, huB⟩ := Finset.mem_sdiff.mp hu
      have huv : u ≠ v := fun h ↦ hvU (h ▸ huU)
      exact hforg u (Finset.mem_sdiff.mpr ⟨huU, fun h ↦ huB (Finset.mem_erase.mpr ⟨huv, h⟩)⟩)
    · refine ⟨hvc, hbag, fun u hu ↦ ?_, hdone⟩
      obtain ⟨huU, huB⟩ := Finset.mem_sdiff.mp hu
      by_cases huv : u = v
      · subst huv; exact (hv_done.mp (by simp)).2
      · exact hforg u (Finset.mem_sdiff.mpr ⟨huU, fun h ↦ huB (Finset.mem_erase.mpr ⟨huv, h⟩)⟩)

private lemma join_exact {G : SimpleGraph V} {left right : NiceTree V}
    (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    (hno : ∀ u ∈ left.subtreeVerts \ left.bag, ∀ v ∈ right.subtreeVerts \ right.bag, ¬G.Adj u v)
    {f : V → BagState} {U : Finset V} :
    IsExactPartialMinimalVC G (NiceTree.join left right) f U ↔
      ∃ A₁ ∈ (left.bag.filter fun v ↦ f v = .done).powerset,
        ∃ C ∈ A₁.powerset,
          IsExactPartialMinimalVC G left (joinLeftState f A₁) (U ∩ left.subtreeVerts) ∧
          IsExactPartialMinimalVC G right
            (joinRightState f (left.bag.filter fun v ↦ f v = .done) A₁ C)
            (U ∩ right.subtreeVerts) ∧
          U ⊆ left.subtreeVerts ∪ right.subtreeVerts := by
  let D := left.bag.filter fun v ↦ f v = .done
  have hdisjR := disjoint_join_right hbag hdisj
  have hmem_L (A₁ : Finset V) (hA₁ : A₁ ⊆ D) (x : V) :
      joinLeftState f A₁ x ≠ .out ↔ f x ≠ .out := by
    dsimp [joinLeftState]
    cases hfx : f x with
    | out =>
      by_cases hxA : x ∈ A₁
      · exact absurd (Finset.mem_filter.mp (hA₁ hxA)).2 (by simp [hfx])
      · simp [hxA]
    | need => by_cases hxA : x ∈ A₁ <;> simp [hxA]
    | done => by_cases hxA : x ∈ A₁ <;> simp [hxA]
  have hmem_R (A₁ C : Finset V) (hA₁ : A₁ ⊆ D) (hC : C ⊆ A₁) (x : V) :
      joinRightState f D A₁ C x ≠ .out ↔ f x ≠ .out := by
    dsimp [joinRightState]
    cases hfx : f x with
    | out =>
      by_cases hxA : x ∈ (D \ A₁) ∪ C
      · rcases Finset.mem_union.mp hxA with h | h
        · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2 (by simp [hfx])
        · exact absurd (Finset.mem_filter.mp (hA₁ (hC h))).2 (by simp [hfx])
      · simp [hxA]
    | need => by_cases hxA : x ∈ (D \ A₁) ∪ C <;> simp [hxA]
    | done => by_cases hxA : x ∈ (D \ A₁) ∪ C <;> simp [hxA]
  constructor
  · classical
    rintro ⟨hvc, hbagU, hforg, hdone⟩
    let A₁ : Finset V := D.filter fun v ↦
      ∃ w ∈ left.subtreeVerts, G.Adj v w ∧ w ∉ U
    let C : Finset V := A₁.filter fun v ↦
      ∃ w ∈ right.subtreeVerts, G.Adj v w ∧ w ∉ U
    have hA₁D : A₁ ⊆ D := Finset.filter_subset _ _
    have hCA₁ : C ⊆ A₁ := Finset.filter_subset _ _
    obtain ⟨hvcL, hvcR⟩ := isSubgraphVC_join_mp hvc
    refine ⟨A₁, Finset.mem_powerset.mpr hA₁D, C, Finset.mem_powerset.mpr hCA₁,
      ⟨hvcL, fun x hx ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩,
      ⟨hvcR, fun x hx ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩, hvc.1⟩
    · rw [hmem_L A₁ hA₁D x, Finset.mem_inter, and_iff_left (left.bag_subset_subtreeVerts hx)]
      exact hbagU x hx
    · obtain ⟨huU, huB⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨huU', huL⟩ := Finset.mem_inter.mp huU
      obtain ⟨w, hw, huw, hwU⟩ := hforg u (Finset.mem_sdiff.mpr ⟨huU', huB⟩)
      have hwL : w ∈ left.subtreeVerts := by
        rcases Finset.mem_union.mp hw with hwL | hwR
        · exact hwL
        · by_cases hwB : w ∈ right.bag
          · exact left.bag_subset_subtreeVerts (hbag.symm ▸ hwB)
          · exact (hno u (Finset.mem_sdiff.mpr ⟨huL, huB⟩) w
              (Finset.mem_sdiff.mpr ⟨hwR, hwB⟩) huw).elim
      exact ⟨w, hwL, huw, fun h ↦ hwU (Finset.mem_inter.mp h).1⟩
    · have h1 : joinLeftState f A₁ x = .done ↔ x ∈ A₁ := by
        dsimp [joinLeftState]; split_ifs with hxA hfx
        · simp [hxA]
        · exact ⟨fun h ↦ (by simp at h), fun h ↦ (hxA h).elim⟩
        · exact ⟨fun h ↦ (hfx h).elim, fun h ↦ (hxA h).elim⟩
      rw [h1, Finset.mem_inter, and_iff_left (left.bag_subset_subtreeVerts hx)]
      simp only [A₁, D, Finset.mem_filter, hx, true_and]
      constructor
      · rintro ⟨hfx, w, hwL, hxw, hwU⟩
        exact ⟨((hdone x hx).mp hfx).1, w, hwL, hxw, fun h ↦ hwU (Finset.mem_inter.mp h).1⟩
      · rintro ⟨hxU, w, hwL, hxw, hwU⟩
        have hwU' : w ∉ U := fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwL⟩)
        exact ⟨(hdone x hx).mpr ⟨hxU, w, Finset.mem_union_left _ hwL, hxw, hwU'⟩,
          w, hwL, hxw, hwU'⟩
    · rw [hmem_R A₁ C hA₁D hCA₁ x, Finset.mem_inter,
        and_iff_left (right.bag_subset_subtreeVerts hx)]
      exact hbagU x (hbag ▸ hx)
    · obtain ⟨huU, huB⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨huU', huR⟩ := Finset.mem_inter.mp huU
      obtain ⟨w, hw, huw, hwU⟩ := hforg u (Finset.mem_sdiff.mpr ⟨huU', hbag ▸ huB⟩)
      have hwR : w ∈ right.subtreeVerts := by
        rcases Finset.mem_union.mp hw with hwL | hwR
        · by_cases hwB : w ∈ left.bag
          · exact right.bag_subset_subtreeVerts (hbag ▸ hwB)
          · exact (hno w (Finset.mem_sdiff.mpr ⟨hwL, hwB⟩) u
              (Finset.mem_sdiff.mpr ⟨huR, huB⟩) huw.symm).elim
        · exact hwR
      exact ⟨w, hwR, huw, fun h ↦ hwU (Finset.mem_inter.mp h).1⟩
    · have h1 : joinRightState f D A₁ C x = .done ↔ x ∈ (D \ A₁) ∪ C := by
        dsimp [joinRightState]; split_ifs with hxA hfx
        · simp [hxA]
        · exact ⟨fun h ↦ (by simp at h), fun h ↦ (hxA h).elim⟩
        · exact ⟨fun h ↦ (hfx h).elim, fun h ↦ (hxA h).elim⟩
      rw [h1, Finset.mem_inter, and_iff_left (right.bag_subset_subtreeVerts hx)]
      have hxB : x ∈ left.bag := hbag ▸ hx
      constructor
      · intro hxR
        have hfx : f x = .done := by
          rcases Finset.mem_union.mp hxR with h | h
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
          · exact (Finset.mem_filter.mp (hA₁D (hCA₁ h))).2
        have hxU : x ∈ U := ((hdone x hxB).mp hfx).1
        rcases Finset.mem_union.mp hxR with h | h
        · obtain ⟨_, w, hw, hxw, hwU⟩ := (hdone x hxB).mp hfx
          have hwR : w ∈ right.subtreeVerts := by
            rcases Finset.mem_union.mp hw with hwL | hwR
            · exfalso; exact (Finset.mem_sdiff.mp h).2
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxB, hfx⟩, w, hwL, hxw, hwU⟩)
            · exact hwR
          exact ⟨hxU, w, hwR, hxw, fun h' ↦ hwU (Finset.mem_inter.mp h').1⟩
        · obtain ⟨w, hwR, hxw, hwU⟩ := (Finset.mem_filter.mp h).2
          exact ⟨hxU, w, hwR, hxw, fun h' ↦ hwU (Finset.mem_inter.mp h').1⟩
      · rintro ⟨hxU, w, hwR, hxw, hwU⟩
        have hwU' : w ∉ U := fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwR⟩)
        have hfx : f x = .done :=
          (hdone x hxB).mpr ⟨hxU, w, Finset.mem_union_right _ hwR, hxw, hwU'⟩
        by_cases hxA : x ∈ A₁
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, w, hwR, hxw, hwU'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxB, hfx⟩,
          hxA⟩)
  · rintro ⟨A₁, hA₁p, C, hCp, ⟨hvcL, hbagL, hforgL, hdoneL⟩, ⟨hvcR, hbagR, hforgR, hdoneR⟩, hUsub⟩
    have hA₁D : A₁ ⊆ D := Finset.mem_powerset.mp hA₁p
    have hCA₁ : C ⊆ A₁ := Finset.mem_powerset.mp hCp
    have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hUsub]
    refine ⟨hUe ▸ isSubgraphVC_join_union hbag hno hvcL hvcR, fun x hx ↦ ?_, fun u hu ↦ ?_,
        fun x hx ↦ ?_⟩
    · have := hbagL x hx
      rw [Finset.mem_inter, and_iff_left (left.bag_subset_subtreeVerts hx),
        hmem_L A₁ hA₁D x] at this
      exact this
    · obtain ⟨huU, huB⟩ := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (hUsub huU) with huL | huR
      · obtain ⟨w, hwL, huw, hwU⟩ :=
        hforgL u (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨huU, huL⟩, huB⟩)
        exact ⟨w, Finset.mem_union_left _ hwL, huw, fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwL⟩)⟩
      · obtain ⟨w, hwR, huw, hwU⟩ :=
          hforgR u (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨huU, huR⟩, hbag ▸ huB⟩)
        exact ⟨w, Finset.mem_union_right _ hwR, huw, fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwR⟩)⟩
    · constructor
      · intro hfx
        have hxD : x ∈ D := Finset.mem_filter.mpr ⟨hx, hfx⟩
        by_cases hxA : x ∈ A₁
        · have hLdone : joinLeftState f A₁ x = .done := by simp [joinLeftState, hxA]
          obtain ⟨hxU, w, hwL, hxw, hwU⟩ := (hdoneL x hx).mp hLdone
          exact ⟨(Finset.mem_inter.mp hxU).1, w, Finset.mem_union_left _ hwL, hxw,
            fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwL⟩)⟩
        · have hRdone : joinRightState f D A₁ C x = .done := by
            simp [joinRightState, Finset.mem_sdiff.mpr ⟨hxD, hxA⟩]
          obtain ⟨hxU, w, hwR, hxw, hwU⟩ := (hdoneR x (hbag ▸ hx)).mp hRdone
          exact ⟨(Finset.mem_inter.mp hxU).1, w, Finset.mem_union_right _ hwR, hxw,
            fun h ↦ hwU (Finset.mem_inter.mpr ⟨h, hwR⟩)⟩
      · rintro ⟨hxU, w, hw, hxw, hwU⟩
        rcases Finset.mem_union.mp hw with hwL | hwR
        · have hLdone : joinLeftState f A₁ x = .done :=
            (hdoneL x hx).mpr ⟨Finset.mem_inter.mpr ⟨hxU, left.bag_subset_subtreeVerts hx⟩,
              w, hwL, hxw, fun h ↦ hwU (Finset.mem_inter.mp h).1⟩
          dsimp [joinLeftState] at hLdone
          split_ifs at hLdone with hxA hfx
          · exact (Finset.mem_filter.mp (hA₁D hxA)).2
          · exact hLdone
        · have hRdone : joinRightState f D A₁ C x = .done :=
            (hdoneR x (hbag ▸ hx)).mpr ⟨Finset.mem_inter.mpr ⟨hxU,
              right.bag_subset_subtreeVerts (hbag ▸ hx)⟩,
              w, hwR, hxw, fun h ↦ hwU (Finset.mem_inter.mp h).1⟩
          dsimp [joinRightState] at hRdone
          split_ifs at hRdone with hxA hfx
          · rcases Finset.mem_union.mp hxA with h | h
            · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
            · exact (Finset.mem_filter.mp (hA₁D (hCA₁ h))).2
          · exact hRdone

/-! ### Section 4: Exact Specifications, Solver, and `5^{tw+1}` Operation Bound -/

/-- Exact specification of `minimalVCKWeightTable`. -/
theorem minimalVCKWeightTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ (f : V → BagState) (b : Fin (s + 1)),
      IsOptMax (fun val ↦ ∃ U : Finset V, IsExactPartialMinimalVC G T f U ∧
        ∑ u ∈ U \ T.bag, w u = b.1 ∧ ∑ u ∈ U \ T.bag, α u = val)
        (minimalVCKWeightTable G w α s T f b) := by
  induction T with
  | leaf =>
    intro f b
    simp only [minimalVCKWeightTable, bag]
    split_ifs with hb
    · refine (isOptMax_singleton 0).congr fun val ↦ ?_
      constructor
      · rintro rfl
        refine ⟨∅, ?_, by simp [hb], by simp⟩
        simp only [IsExactPartialMinimalVC, bag, subtreeVerts]
        exact ⟨⟨Finset.Subset.rfl, fun _ h ↦ by simp at h⟩,
          fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
      · rintro ⟨U, hU, _, rfl⟩
        simp [Finset.subset_empty.mp hU.1.1]
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU hUw _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1.1
      simp [hU0] at hUw; exact hb hUw.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro f b
    have hsdiff_out (U : Finset V) (hU : U ⊆ child.subtreeVerts) :
        U \ insert v child.bag = U \ child.bag := by
      have hvU : v ∉ U := fun h ↦ hv (hU h)
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn (Or.inr h)⟩,
        fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim (fun hxv ↦ hvU (hxv ▸ hxU)) hxB⟩⟩
    have hsdiff_in (U : Finset V) (hU : U ⊆ insert v child.subtreeVerts) :
        U \ insert v child.bag = U.erase v \ child.bag := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩,
        fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩⟩
    simp only [minimalVCKWeightTable]
    cases hfv : f v with
    | out =>
      dsimp only
      split_ifs with hall
      · refine (isOptMax_finset_fold (child.bag.filter (G.Adj v)).powerset
          (fun R ↦ minimalVCKWeightTable G w α s child (demoteNeighbors f R) b)
          (fun R val ↦ ∃ U, IsExactPartialMinimalVC G child (demoteNeighbors f R) U ∧
            ∑ u ∈ U \ child.bag, w u = b.1 ∧ ∑ u ∈ U \ child.bag, α u = val)
          (fun R _ ↦ ih hchild (demoteNeighbors f R) b)).congr fun val ↦ ?_
        constructor
        · rintro ⟨R, hRp, U, hU, hUw, hUv⟩
          refine ⟨U, (introduce_out_exact hv hsep hfv).mpr ⟨hall, R, Finset.mem_powerset.mp hRp,
            hU⟩,
            ?_, ?_⟩
          · simpa [bag, hsdiff_out U hU.1.1] using hUw
          · simpa [bag, hsdiff_out U hU.1.1] using hUv
        · rintro ⟨U, hU, hUw, hUv⟩
          obtain ⟨_, R, hR, hU'⟩ := (introduce_out_exact hv hsep hfv).mp hU
          refine ⟨R, Finset.mem_powerset.mpr hR, U, hU', ?_, ?_⟩
          · simpa [bag, hsdiff_out U hU'.1.1] using hUw
          · simpa [bag, hsdiff_out U hU'.1.1] using hUv
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _; exact hall ((introduce_out_exact hv hsep hfv).mp hU).1
    | done =>
      dsimp only
      split_ifs with hex
      · refine (ih hchild f b).congr fun val ↦ ?_
        constructor
        · rintro ⟨U', hU', hUw, hUv⟩
          have hvU' : v ∉ U' := fun h ↦ hv (hU'.1.1 h)
          refine ⟨insert v U',
            (introduce_in_exact hv hsep (by simp [hfv])).mpr
              ⟨Finset.mem_insert_self v _, by simp [hfv, hex], by rwa [Finset.erase_insert hvU']⟩,
            ?_, ?_⟩
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUw
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUv
        · rintro ⟨U, hU, hUw, hUv⟩
          obtain ⟨_, _, hU'⟩ := (introduce_in_exact hv hsep (by simp [hfv])).mp hU
          exact ⟨U.erase v, hU', by rw [← hsdiff_in U hU.1.1]; exact hUw,
            by rw [← hsdiff_in U hU.1.1]; exact hUv⟩
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _
        exact hex (((introduce_in_exact hv hsep (by simp [hfv])).mp hU).2.1.mp hfv)
    | need =>
      dsimp only
      split_ifs with hall
      · refine (ih hchild f b).congr fun val ↦ ?_
        constructor
        · rintro ⟨U', hU', hUw, hUv⟩
          have hvU' : v ∉ U' := fun h ↦ hv (hU'.1.1 h)
          have hnot : ¬∃ u ∈ child.bag, G.Adj v u ∧ f u = .out := by
            rintro ⟨u, hu, hvu, hfu⟩; exact hall u hu hvu hfu
          refine ⟨insert v U',
            (introduce_in_exact hv hsep (by simp [hfv])).mpr
              ⟨Finset.mem_insert_self v _, by simp [hfv, hnot], by rwa [Finset.erase_insert hvU']⟩,
            ?_, ?_⟩
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUw
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUv
        · rintro ⟨U, hU, hUw, hUv⟩
          obtain ⟨_, _, hU'⟩ := (introduce_in_exact hv hsep (by simp [hfv])).mp hU
          exact ⟨U.erase v, hU', by rw [← hsdiff_in U hU.1.1]; exact hUw,
            by rw [← hsdiff_in U hU.1.1]; exact hUv⟩
      · refine isOptMax_false.congr fun val ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _
        apply hall; intro u hu hvu hfu
        have := (((introduce_in_exact hv hsep (by simp [hfv])).mp hU).2.1.mpr ⟨u, hu, hvu, hfu⟩)
        rw [hfv] at this; exact BagState.noConfusion this
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro f b
    have h0 := ih hchild (setBagState f v .out) b
    have h1 : IsOptMax
        (fun val ↦ ∃ U, IsExactPartialMinimalVC G child (setBagState f v .done) U ∧
          ∑ u ∈ U \ child.bag, w u + w v = b.1 ∧ ∑ u ∈ U \ child.bag, α u + α v = val)
        (if h : w v ≤ b.1 then
          (minimalVCKWeightTable G w α s child (setBagState f v .done) ⟨b.1 - w v, by omega⟩).map
            (· + α v)
        else none) := by
      split_ifs with hwb
      · refine ((ih hchild (setBagState f v .done) ⟨b.1 - w v, by omega⟩).map_add (α v)).congr
          fun val ↦ ?_
        exact ⟨fun ⟨_, ⟨U, hU, hUw, rfl⟩, hval⟩ ↦ ⟨U, hU, by dsimp only at *; omega, hval.symm⟩,
          fun ⟨U, hU, hUw, hval⟩ ↦ ⟨_, ⟨U, hU, by dsimp only at *; omega, rfl⟩, hval.symm⟩⟩
      · refine isOptMax_false.congr fun _ ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ hUw _; omega
    refine (h0.optMax h1).congr fun val ↦ ?_
    have hsdiff_out (U : Finset V) (hvU : v ∉ U) : U \ child.bag.erase v = U \ child.bag := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn ⟨fun h' ↦ hvU (h' ▸ hxU), h⟩⟩,
        fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
    have hsdiff_in (U : Finset V) (hvU : v ∈ U) :
        U \ child.bag.erase v = insert v (U \ child.bag) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxU, hn⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxU, fun h ↦ hn ⟨hxv, h⟩⟩
      · rintro (rfl | ⟨hxU, hxB⟩)
        · exact ⟨hvU, fun h ↦ h.1 rfl⟩
        · exact ⟨hxU, fun h ↦ hxB h.2⟩
    have hvnot (U : Finset V) : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
    simp only [bag]
    constructor
    · rintro (⟨U, hU, hUw, hUv⟩ | ⟨U, hU, hUw, hUv⟩)
      · have hvU : v ∉ U := (hU.2.1 v hv).not.mpr (by simp [setBagState])
        exact ⟨U, (forget_exact hv).mpr (Or.inl ⟨hvU, hU⟩), by rwa [hsdiff_out U hvU],
          by rwa [hsdiff_out U hvU]⟩
      · have hvU : v ∈ U := (hU.2.1 v hv).mpr (by simp [setBagState])
        refine ⟨U, (forget_exact hv).mpr (Or.inr ⟨hvU, hU⟩), ?_, ?_⟩
        · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)]; omega
        · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)]; omega
    · rintro ⟨U, hU, hUw, hUv⟩
      rcases (forget_exact hv).mp hU with ⟨hvU, hU'⟩ | ⟨hvU, hU'⟩
      · exact Or.inl ⟨U, hU', (hsdiff_out U hvU) ▸ hUw, (hsdiff_out U hvU) ▸ hUv⟩
      · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)] at hUw hUv
        exact Or.inr ⟨U, hU', by omega, by omega⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro f b
    simp only [minimalVCKWeightTable, bag]
    let D := left.bag.filter fun v ↦ f v = .done
    refine (isOptMax_finset_fold D.powerset _ _ fun A₁ _ ↦
      isOptMax_finset_fold A₁.powerset _ _ fun C _ ↦
        isOptMax_foldl_fin (k := b.1 + 1) _ _ fun i ↦
          (ihL hL (joinLeftState f A₁) ⟨i.1, by omega⟩).optAdd
            (ihR hR (joinRightState f D A₁ C) ⟨b.1 - i.1, by omega⟩)).congr fun val ↦ ?_
    constructor
    · rintro ⟨A₁, hA₁, C, hC, i, a₁, a₂, ⟨U₁, hU₁, hU₁w, rfl⟩, ⟨U₂, hU₂, hU₂w, rfl⟩, rfl⟩
      have hagree : U₁ ∩ left.bag = U₂ ∩ right.bag := by
        have hA₁D : A₁ ⊆ D := Finset.mem_powerset.mp hA₁
        have hCA₁ : C ⊆ A₁ := Finset.mem_powerset.mp hC
        ext x; simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hx1, hxB⟩
          have hxR := hbag ▸ hxB
          have hfx := (hU₁.2.1 x hxB).mp hx1
          dsimp [joinLeftState] at hfx
          have hfx' : f x ≠ .out := by
            intro h
            by_cases h1 : x ∈ A₁
            · exact absurd (Finset.mem_filter.mp (hA₁D h1)).2 (by simp [h])
            · simp [h1, h] at hfx
          refine ⟨(hU₂.2.1 x hxR).mpr ?_, hxR⟩
          dsimp [joinRightState]
          cases h : f x with
          | out => exact (hfx' h).elim
          | need => by_cases h2 : x ∈ (D \ A₁) ∪ C <;> simp [h2]
          | done => by_cases h2 : x ∈ (D \ A₁) ∪ C <;> simp [h2]
        · rintro ⟨hx2, hxR⟩
          have hxB := hbag.symm ▸ hxR
          have hfx := (hU₂.2.1 x hxR).mp hx2
          dsimp [joinRightState] at hfx
          have hfx' : f x ≠ .out := by
            intro h
            by_cases h2 : x ∈ (D \ A₁) ∪ C
            · rcases Finset.mem_union.mp h2 with h' | h'
              · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp h').1).2 (by simp [h])
              · exact absurd (Finset.mem_filter.mp (hA₁D (hCA₁ h'))).2 (by simp [h])
            · simp [h2, h] at hfx
          refine ⟨(hU₁.2.1 x hxB).mpr ?_, hxB⟩
          dsimp [joinLeftState]
          cases h : f x with
          | out => exact (hfx' h).elim
          | need => by_cases h1 : x ∈ A₁ <;> simp [h1]
          | done => by_cases h1 : x ∈ A₁ <;> simp [h1]
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1.1 hU₂.1.1 hagree
      have hUL : (U₁ ∪ U₂) ∩ left.subtreeVerts = U₁ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun h ↦ ⟨Or.inl h, hU₁.1.1 h⟩⟩
        rintro ⟨hx1 | hx2, hxL⟩
        · exact hx1
        · by_cases hxB : x ∈ right.bag
          · exact (Finset.mem_inter.mp (hagree.symm ▸ Finset.mem_inter.mpr ⟨hx2, hxB⟩)).1
          · exact (Finset.disjoint_left.mp (disjoint_join_right hbag hdisj)
              (Finset.mem_sdiff.mpr ⟨hU₂.1.1 hx2, hxB⟩) hxL).elim
      have hUR : (U₁ ∪ U₂) ∩ right.subtreeVerts = U₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun h ↦ ⟨Or.inr h, hU₂.1.1 h⟩⟩
        rintro ⟨hx1 | hx2, hxR⟩
        · by_cases hxB : x ∈ left.bag
          · exact (Finset.mem_inter.mp (hagree ▸ Finset.mem_inter.mpr ⟨hx1, hxB⟩)).1
          · exact (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hU₁.1.1 hx1, hxB⟩) hxR).elim
        · exact hx2
      refine ⟨U₁ ∪ U₂, (join_exact hbag hdisj hno).mpr
          ⟨A₁, hA₁, C, hC, hUL.symm ▸ hU₁, hUR.symm ▸ hU₂,
            Finset.union_subset_union hU₁.1.1 hU₂.1.1⟩,
        ?_, ?_⟩
      · rw [hUs, Finset.sum_union hUdisj, hU₁w, hU₂w]; dsimp only; omega
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUw, hUv⟩
      obtain ⟨A₁, hA₁, C, hC, hU₁, hU₂, hUsub⟩ := (join_exact hbag hdisj hno).mp hU
      have hUs : U \ left.bag =
          ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
        have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hUsub]
        conv_lhs => rw [hUe]
        rw [Finset.union_sdiff_distrib, hbag]
      have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
          ((U ∩ right.subtreeVerts) \ right.bag) :=
        (disjoint_sdiff_join hdisj).mono
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      have hsum_w : ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u +
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u = b.1 := by
        rw [← Finset.sum_union hUdisj, ← hUs, hUw]
      refine ⟨A₁, hA₁, C, hC, ⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u, by omega⟩,
        ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u,
        ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u,
        ⟨U ∩ left.subtreeVerts, hU₁, rfl, rfl⟩,
        ⟨U ∩ right.subtreeVerts, hU₂, by dsimp only; omega, rfl⟩, ?_⟩
      rw [← hUv, hUs, Finset.sum_union hUdisj]

/-- Exact specification of `minimalVCKValueTable`. -/
theorem minimalVCKValueTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ (f : V → BagState) (c : Fin (d + 1)),
      IsOptMin (fun wt ↦ ∃ U : Finset V, IsExactPartialMinimalVC G T f U ∧
        min d (∑ u ∈ U \ T.bag, α u) = c.1 ∧ ∑ u ∈ U \ T.bag, w u = wt)
        (minimalVCKValueTable G w α d T f c) := by
  induction T with
  | leaf =>
    intro f c
    simp only [minimalVCKValueTable, bag]
    split_ifs with hc
    · refine (isOptMin_singleton 0).congr fun wt ↦ ?_
      constructor
      · rintro rfl
        refine ⟨∅, ?_, by simp [hc], by simp⟩
        simp only [IsExactPartialMinimalVC, bag, subtreeVerts]
        exact ⟨⟨Finset.Subset.rfl, fun _ h ↦ by simp at h⟩,
          fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
      · rintro ⟨U, hU, _, rfl⟩
        simp [Finset.subset_empty.mp hU.1.1]
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU hUv _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1.1
      simp [hU0] at hUv; exact hc hUv.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro f c
    have hsdiff_out (U : Finset V) (hU : U ⊆ child.subtreeVerts) :
        U \ insert v child.bag = U \ child.bag := by
      have hvU : v ∉ U := fun h ↦ hv (hU h)
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn (Or.inr h)⟩,
        fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim (fun hxv ↦ hvU (hxv ▸ hxU)) hxB⟩⟩
    have hsdiff_in (U : Finset V) (hU : U ⊆ insert v child.subtreeVerts) :
        U \ insert v child.bag = U.erase v \ child.bag := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩,
        fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩⟩
    simp only [minimalVCKValueTable]
    cases hfv : f v with
    | out =>
      dsimp only
      split_ifs with hall
      · refine (isOptMin_finset_fold (child.bag.filter (G.Adj v)).powerset
          (fun R ↦ minimalVCKValueTable G w α d child (demoteNeighbors f R) c)
          (fun R wt ↦ ∃ U, IsExactPartialMinimalVC G child (demoteNeighbors f R) U ∧
            min d (∑ u ∈ U \ child.bag, α u) = c.1 ∧ ∑ u ∈ U \ child.bag, w u = wt)
          (fun R _ ↦ ih hchild (demoteNeighbors f R) c)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨R, hRp, U, hU, hUv, hUw⟩
          exact ⟨U, (introduce_out_exact hv hsep hfv).mpr ⟨hall, R, Finset.mem_powerset.mp hRp, hU⟩,
            by simpa [bag, hsdiff_out U hU.1.1] using hUv,
            by simpa [bag, hsdiff_out U hU.1.1] using hUw⟩
        · rintro ⟨U, hU, hUv, hUw⟩
          obtain ⟨_, R, hR, hU'⟩ := (introduce_out_exact hv hsep hfv).mp hU
          exact ⟨R, Finset.mem_powerset.mpr hR, U, hU',
            by simpa [bag, hsdiff_out U hU'.1.1] using hUv,
            by simpa [bag, hsdiff_out U hU'.1.1] using hUw⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _; exact hall ((introduce_out_exact hv hsep hfv).mp hU).1
    | done =>
      dsimp only
      split_ifs with hex
      · refine (ih hchild f c).congr fun wt ↦ ?_
        constructor
        · rintro ⟨U', hU', hUv, hUw⟩
          have hvU' : v ∉ U' := fun h ↦ hv (hU'.1.1 h)
          refine ⟨insert v U',
            (introduce_in_exact hv hsep (by simp [hfv])).mpr
              ⟨Finset.mem_insert_self v _, by simp [hfv, hex], by rwa [Finset.erase_insert hvU']⟩,
            ?_, ?_⟩
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUv
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUw
        · rintro ⟨U, hU, hUv, hUw⟩
          obtain ⟨_, _, hU'⟩ := (introduce_in_exact hv hsep (by simp [hfv])).mp hU
          exact ⟨U.erase v, hU', by rw [← hsdiff_in U hU.1.1]; exact hUv,
            by rw [← hsdiff_in U hU.1.1]; exact hUw⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _
        exact hex (((introduce_in_exact hv hsep (by simp [hfv])).mp hU).2.1.mp hfv)
    | need =>
      dsimp only
      split_ifs with hall
      · refine (ih hchild f c).congr fun wt ↦ ?_
        constructor
        · rintro ⟨U', hU', hUv, hUw⟩
          have hvU' : v ∉ U' := fun h ↦ hv (hU'.1.1 h)
          have hnot : ¬∃ u ∈ child.bag, G.Adj v u ∧ f u = .out := by
            rintro ⟨u, hu, hvu, hfu⟩; exact hall u hu hvu hfu
          refine ⟨insert v U',
            (introduce_in_exact hv hsep (by simp [hfv])).mpr
              ⟨Finset.mem_insert_self v _, by simp [hfv, hnot], by rwa [Finset.erase_insert hvU']⟩,
            ?_, ?_⟩
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUv
          · rw [bag, hsdiff_in _ (Finset.insert_subset_insert v hU'.1.1),
              Finset.erase_insert hvU']; exact hUw
        · rintro ⟨U, hU, hUv, hUw⟩
          obtain ⟨_, _, hU'⟩ := (introduce_in_exact hv hsep (by simp [hfv])).mp hU
          exact ⟨U.erase v, hU', by rw [← hsdiff_in U hU.1.1]; exact hUv,
            by rw [← hsdiff_in U hU.1.1]; exact hUw⟩
      · refine isOptMin_false.congr fun wt ↦ ?_
        simp only [false_iff, not_exists, not_and]
        intro U hU _ _
        apply hall; intro u hu hvu hfu
        have := (((introduce_in_exact hv hsep (by simp [hfv])).mp hU).2.1.mpr ⟨u, hu, hvu, hfu⟩)
        rw [hfv] at this; exact BagState.noConfusion this
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro f c
    have h0 := ih hchild (setBagState f v .out) c
    have h1 : IsOptMin
        (fun wt ↦ ∃ U, IsExactPartialMinimalVC G child (setBagState f v .done) U ∧
          min d (∑ u ∈ U \ child.bag, α u + α v) = c.1 ∧ ∑ u ∈ U \ child.bag, w u + w v = wt)
        (if c.1 < d then
          if h : α v ≤ c.1 then
            (minimalVCKValueTable G w α d child (setBagState f v .done)
              ⟨c.1 - α v, by omega⟩).map (· + w v)
          else none
        else (sufMin d (minimalVCKValueTable G w α d child (setBagState f v .done))
          ⟨d - α v, by omega⟩).map (· + w v)) := by
      split_ifs with hcd hα
      · refine ((ih hchild (setBagState f v .done) ⟨c.1 - α v, by omega⟩).map_add (w v)).congr
          fun wt ↦ ?_
        exact ⟨fun ⟨_, ⟨U, hU, hUv, rfl⟩, hwt⟩ ↦ ⟨U, hU, by dsimp only at *; omega, hwt.symm⟩,
          fun ⟨U, hU, hUv, hwt⟩ ↦ ⟨_, ⟨U, hU, by dsimp only at *; omega, rfl⟩, hwt.symm⟩⟩
      · refine isOptMin_false.congr fun _ ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ hUv _; omega
      · have hsuf := isOptMin_sufMin (minimalVCKValueTable G w α d child (setBagState f v .done))
          _ (ih hchild (setBagState f v .done)) ⟨d - α v, by omega⟩
        refine (hsuf.map_add (w v)).congr fun wt ↦ ?_
        exact ⟨fun ⟨_, ⟨j, hj, U, hU, hUv, rfl⟩, hwt⟩ ↦
            ⟨U, hU, by dsimp only at *; omega, hwt.symm⟩,
          fun ⟨U, hU, hUv, hwt⟩ ↦ ⟨_, ⟨⟨min d (∑ u ∈ U \ child.bag, α u),
            Nat.lt_succ_of_le (min_le_left _ _)⟩, by dsimp only at *; omega, U, hU, rfl, rfl⟩,
            hwt.symm⟩⟩
    refine (h0.optMin h1).congr fun wt ↦ ?_
    have hsdiff_out (U : Finset V) (hvU : v ∉ U) : U \ child.bag.erase v = U \ child.bag := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn ⟨fun h' ↦ hvU (h' ▸ hxU), h⟩⟩,
        fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩
    have hsdiff_in (U : Finset V) (hvU : v ∈ U) :
        U \ child.bag.erase v = insert v (U \ child.bag) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxU, hn⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxU, fun h ↦ hn ⟨hxv, h⟩⟩
      · rintro (rfl | ⟨hxU, hxB⟩)
        · exact ⟨hvU, fun h ↦ h.1 rfl⟩
        · exact ⟨hxU, fun h ↦ hxB h.2⟩
    have hvnot (U : Finset V) : v ∉ U \ child.bag := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
    simp only [bag]
    constructor
    · rintro (⟨U, hU, hUv, hUw⟩ | ⟨U, hU, hUv, hUw⟩)
      · have hvU : v ∉ U := (hU.2.1 v hv).not.mpr (by simp [setBagState])
        exact ⟨U, (forget_exact hv).mpr (Or.inl ⟨hvU, hU⟩), by rwa [hsdiff_out U hvU],
          by rwa [hsdiff_out U hvU]⟩
      · have hvU : v ∈ U := (hU.2.1 v hv).mpr (by simp [setBagState])
        refine ⟨U, (forget_exact hv).mpr (Or.inr ⟨hvU, hU⟩), ?_, ?_⟩
        · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)]; omega
        · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)]; omega
    · rintro ⟨U, hU, hUv, hUw⟩
      rcases (forget_exact hv).mp hU with ⟨hvU, hU'⟩ | ⟨hvU, hU'⟩
      · exact Or.inl ⟨U, hU', (hsdiff_out U hvU) ▸ hUv, (hsdiff_out U hvU) ▸ hUw⟩
      · rw [hsdiff_in U hvU, Finset.sum_insert (hvnot U)] at hUv hUw
        exact Or.inr ⟨U, hU', by omega, by omega⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro f c
    simp only [minimalVCKValueTable, bag]
    let D := left.bag.filter fun v ↦ f v = .done
    have hinner : ∀ A₁ ∈ D.powerset, ∀ C ∈ A₁.powerset,
        IsOptMin (fun wt ↦ ∃ a₁ a₂,
          (∃ U₁, IsExactPartialMinimalVC G left (joinLeftState f A₁) U₁ ∧
            ∑ u ∈ U₁ \ left.bag, w u = a₁ ∧
            ∃ U₂, IsExactPartialMinimalVC G right (joinRightState f D A₁ C) U₂ ∧
              ∑ u ∈ U₂ \ right.bag, w u = a₂ ∧
              min d (∑ u ∈ U₁ \ left.bag, α u + ∑ u ∈ U₂ \ right.bag, α u) = c.1) ∧
          wt = a₁ + a₂)
          (let gL := joinLeftState f A₁
           let gR := joinRightState f D A₁ C
           if c.1 < d then
             Fin.foldl (c.1 + 1) (fun acc (i : Fin (c.1 + 1)) ↦
               optMin acc (optAdd (minimalVCKValueTable G w α d left gL ⟨i.1, by omega⟩)
                 (minimalVCKValueTable G w α d right gR ⟨c.1 - i.1, by omega⟩))) none
           else
             let sufR := sufMin d (minimalVCKValueTable G w α d right gR)
             Fin.foldl (d + 1) (fun acc (i : Fin (d + 1)) ↦
               optMin acc (optAdd (minimalVCKValueTable G w α d left gL i)
                 (sufR ⟨d - i.1, by omega⟩))) none) := by
      intro A₁ _ C _
      split_ifs with hcd
      · refine (isOptMin_foldl_fin (k := c.1 + 1) _ _ fun i ↦
          (ihL hL (joinLeftState f A₁) ⟨i.1, by omega⟩).optAdd
            (ihR hR (joinRightState f D A₁ C) ⟨c.1 - i.1, by omega⟩)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁v, rfl⟩, ⟨U₂, hU₂, hU₂v, rfl⟩, rfl⟩
          exact ⟨_, _, ⟨U₁, hU₁, rfl, U₂, hU₂, rfl, by dsimp only at *; omega⟩, rfl⟩
        · rintro ⟨a₁, a₂, ⟨U₁, hU₁, rfl, U₂, hU₂, rfl, hsum⟩, rfl⟩
          exact ⟨⟨∑ u ∈ U₁ \ left.bag, α u, by omega⟩, _, _,
            ⟨U₁, hU₁, by dsimp only at *; omega, rfl⟩,
            ⟨U₂, hU₂, by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine (isOptMin_foldl_fin (k := d + 1) _ _ fun i ↦
          (ihL hL (joinLeftState f A₁) i).optAdd
            (isOptMin_sufMin _ _ (ihR hR (joinRightState f D A₁ C)) ⟨d - i.1, by omega⟩)).congr
          fun wt ↦ ?_
        constructor
        · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁v, rfl⟩, ⟨j, hj, U₂, hU₂, hU₂v, rfl⟩, rfl⟩
          exact ⟨_, _, ⟨U₁, hU₁, rfl, U₂, hU₂, rfl, by dsimp only at *; omega⟩, rfl⟩
        · rintro ⟨a₁, a₂, ⟨U₁, hU₁, rfl, U₂, hU₂, rfl, hsum⟩, rfl⟩
          exact ⟨⟨min d (∑ u ∈ U₁ \ left.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩, _, _,
            ⟨U₁, hU₁, rfl, rfl⟩, ⟨⟨min d (∑ u ∈ U₂ \ right.bag, α u),
              Nat.lt_succ_of_le (min_le_left _ _)⟩, by dsimp only at *; omega, U₂, hU₂, rfl, rfl⟩,
            rfl⟩
    refine (isOptMin_finset_fold D.powerset _ _ fun A₁ hA₁ ↦
      isOptMin_finset_fold A₁.powerset _ _ fun C hC ↦ hinner A₁ hA₁ C hC).congr fun wt ↦ ?_
    constructor
    · rintro ⟨A₁, hA₁, C, hC, a₁, a₂, ⟨U₁, hU₁, rfl, U₂, hU₂, rfl, hsum⟩, rfl⟩
      have hagree : U₁ ∩ left.bag = U₂ ∩ right.bag := by
        have hA₁D : A₁ ⊆ D := Finset.mem_powerset.mp hA₁
        have hCA₁ : C ⊆ A₁ := Finset.mem_powerset.mp hC
        ext x; simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hx1, hxB⟩
          have hxR := hbag ▸ hxB
          have hfx := (hU₁.2.1 x hxB).mp hx1
          dsimp [joinLeftState] at hfx
          have hfx' : f x ≠ .out := by
            intro h
            by_cases h1 : x ∈ A₁
            · exact absurd (Finset.mem_filter.mp (hA₁D h1)).2 (by simp [h])
            · simp [h1, h] at hfx
          refine ⟨(hU₂.2.1 x hxR).mpr ?_, hxR⟩
          dsimp [joinRightState]
          cases h : f x with
          | out => exact (hfx' h).elim
          | need => by_cases h2 : x ∈ (D \ A₁) ∪ C <;> simp [h2]
          | done => by_cases h2 : x ∈ (D \ A₁) ∪ C <;> simp [h2]
        · rintro ⟨hx2, hxR⟩
          have hxB := hbag.symm ▸ hxR
          have hfx := (hU₂.2.1 x hxR).mp hx2
          dsimp [joinRightState] at hfx
          have hfx' : f x ≠ .out := by
            intro h
            by_cases h2 : x ∈ (D \ A₁) ∪ C
            · rcases Finset.mem_union.mp h2 with h' | h'
              · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp h').1).2 (by simp [h])
              · exact absurd (Finset.mem_filter.mp (hA₁D (hCA₁ h'))).2 (by simp [h])
            · simp [h2, h] at hfx
          refine ⟨(hU₁.2.1 x hxB).mpr ?_, hxB⟩
          dsimp [joinLeftState]
          cases h : f x with
          | out => exact (hfx' h).elim
          | need => by_cases h1 : x ∈ A₁ <;> simp [h1]
          | done => by_cases h1 : x ∈ A₁ <;> simp [h1]
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1.1 hU₂.1.1 hagree
      have hUL : (U₁ ∪ U₂) ∩ left.subtreeVerts = U₁ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun h ↦ ⟨Or.inl h, hU₁.1.1 h⟩⟩
        rintro ⟨hx1 | hx2, hxL⟩
        · exact hx1
        · by_cases hxB : x ∈ right.bag
          · exact (Finset.mem_inter.mp (hagree.symm ▸ Finset.mem_inter.mpr ⟨hx2, hxB⟩)).1
          · exact (Finset.disjoint_left.mp (disjoint_join_right hbag hdisj)
              (Finset.mem_sdiff.mpr ⟨hU₂.1.1 hx2, hxB⟩) hxL).elim
      have hUR : (U₁ ∪ U₂) ∩ right.subtreeVerts = U₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun h ↦ ⟨Or.inr h, hU₂.1.1 h⟩⟩
        rintro ⟨hx1 | hx2, hxR⟩
        · by_cases hxB : x ∈ left.bag
          · exact (Finset.mem_inter.mp (hagree ▸ Finset.mem_inter.mpr ⟨hx1, hxB⟩)).1
          · exact (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hU₁.1.1 hx1, hxB⟩) hxR).elim
        · exact hx2
      refine ⟨U₁ ∪ U₂, (join_exact hbag hdisj hno).mpr
          ⟨A₁, hA₁, C, hC, hUL.symm ▸ hU₁, hUR.symm ▸ hU₂,
            Finset.union_subset_union hU₁.1.1 hU₂.1.1⟩,
        ?_, ?_⟩
      · rw [hUs, Finset.sum_union hUdisj]; exact hsum
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUv, hUw⟩
      obtain ⟨A₁, hA₁, C, hC, hU₁, hU₂, hUsub⟩ := (join_exact hbag hdisj hno).mp hU
      have hUs : U \ left.bag =
          ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) := by
        have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hUsub]
        conv_lhs => rw [hUe]
        rw [Finset.union_sdiff_distrib, hbag]
      have hUdisj : Disjoint ((U ∩ left.subtreeVerts) \ left.bag)
          ((U ∩ right.subtreeVerts) \ right.bag) :=
        (disjoint_sdiff_join hdisj).mono
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
          (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      rw [hUs, Finset.sum_union hUdisj] at hUv hUw
      exact ⟨A₁, hA₁, C, hC, _, _, ⟨U ∩ left.subtreeVerts, hU₁, rfl,
        U ∩ right.subtreeVerts, hU₂, rfl, hUv⟩, hUw.symm⟩

/-- Combined dual DP solver for `\minimalvcknapsack`. -/
@[expose] def minimalVCKDPSolve (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) : Bool :=
  if s ≤ d then
    (List.finRange (s + 1)).any fun b ↦
      match minimalVCKWeightTable G w α s N.tree (fun _ ↦ .out) b with
      | some val => decide (d ≤ val)
      | none => false
  else
    match minimalVCKValueTable G w α d N.tree (fun _ ↦ .out) ⟨d, Nat.lt_succ_self d⟩ with
    | some wt => decide (wt ≤ s)
    | none => false

/-- Exact soundness and completeness of `minimalVCKDPSolve` (Theorem `\label{fptminimal}`). -/
theorem minimalVCKDPSolve_eq_true_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) :
    minimalVCKDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsMinimalVCKSol G w α s d U := by
  unfold minimalVCKDPSolve
  split_ifs with hsd
  · simp only [List.any_eq_true, List.mem_finRange, true_and]
    have hspec := fun b : Fin (s + 1) ↦
      minimalVCKWeightTable_spec w α s (subtreeValid_of_niceTree N) (fun _ ↦ .out) b
    constructor
    · rintro ⟨b, hb⟩
      cases heq : minimalVCKWeightTable G w α s N.tree (fun _ ↦ .out) b with
      | none => simp [heq] at hb
      | some val =>
        simp only [heq, decide_eq_true_eq] at hb
        have h := hspec b; rw [heq] at h
        obtain ⟨U, hU, hUw, hUv⟩ := h.1
        rw [N.bag_root, Finset.sdiff_empty] at hUw hUv
        exact ⟨U, (isExactPartialMinimalVC_root_iff N _).mp hU,
          hUw.le.trans (Nat.le_of_lt_succ b.2), hUv ▸ hb⟩
    · rintro ⟨U, hU, hUw, hUv⟩
      let b : Fin (s + 1) := ⟨∑ u ∈ U, w u, Nat.lt_succ_of_le hUw⟩
      obtain ⟨val, hval, hdval⟩ := (isOptMax_ge_iff (hspec b) d).mp ⟨∑ u ∈ U, α u,
        ⟨U, (isExactPartialMinimalVC_root_iff N _).mpr hU,
          by simp [N.bag_root, b], by simp [N.bag_root]⟩, hUv⟩
      exact ⟨b, by simp [hval, hdval]⟩
  · have hspec := minimalVCKValueTable_spec w α d (subtreeValid_of_niceTree N) (fun _ ↦ .out)
      ⟨d, Nat.lt_succ_self d⟩
    constructor
    · intro h
      cases heq : minimalVCKValueTable G w α d N.tree (fun _ ↦ .out) ⟨d, Nat.lt_succ_self d⟩ with
      | none => simp [heq] at h
      | some wt =>
        simp only [heq, decide_eq_true_eq] at h
        rw [heq] at hspec
        obtain ⟨U, hU, hUv, hUw⟩ := hspec.1
        rw [N.bag_root, Finset.sdiff_empty] at hUv hUw
        exact ⟨U, (isExactPartialMinimalVC_root_iff N _).mp hU, hUw ▸ h,
          by dsimp only at hUv; omega⟩
    · rintro ⟨U, hU, hUw, hUv⟩
      obtain ⟨wt, hwt, hwts⟩ := (isOptMin_le_iff hspec s).mp ⟨∑ u ∈ U, w u,
        ⟨U, (isExactPartialMinimalVC_root_iff N _).mpr hU,
          by simp [N.bag_root, min_eq_left hUv], by simp [N.bag_root]⟩, hUw⟩
      simp [hwt, hwts]

/-- Bottom-up operation count for the 3-state `\minimalvcknapsack` DP (`5^{|B|}` compatible splits
at join nodes, `3^{|B|}` states at introduce/forget nodes). -/
@[expose] def minimalVCKDPOps (M : ℕ) : NiceTree V → ℕ
  | .leaf => M
  | .introduce v child =>
    minimalVCKDPOps M child + 3 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) * M
  | .forget v child =>
    minimalVCKDPOps M child + 3 ^ (child.bag.erase v).card * (2 * M)
  | .join left right =>
    minimalVCKDPOps M left + minimalVCKDPOps M right + 5 ^ left.bag.card * (2 * M * M)

/-- Exact operation bound `5^{maxBagCard} · (maxBagCard + 2M + 2) · M · size` (and hence within
`8^{tw + 1} · ...`). -/
theorem minimalVCKDPOps_le (M : ℕ) (hM : 1 ≤ M) (T : NiceTree V) :
    minimalVCKDPOps M T ≤ T.size * (5 ^ T.maxBagCard * (T.maxBagCard + 2 * M + 2) * M) := by
  have hmono : ∀ (A : NiceTree V) (k : ℕ), A.maxBagCard ≤ k →
      A.size * (5 ^ A.maxBagCard * (A.maxBagCard + 2 * M + 2) * M) ≤
        A.size * (5 ^ k * (k + 2 * M + 2) * M) := fun A k hk ↦
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk) (by omega)))
  have h35 : ∀ k, 3 ^ k ≤ 5 ^ k := fun k ↦ Nat.pow_le_pow_left (by omega) k
  induction T with
  | leaf =>
    simp only [minimalVCKDPOps, size_leaf, maxBagCard, pow_zero, one_mul]; nlinarith
  | introduce v child ih =>
    have hc1 : (insert v child.bag).card ≤ max (insert v child.bag).card child.maxBagCard :=
      le_max_left _ _
    have hc2 : child.maxBagCard ≤ max (insert v child.bag).card child.maxBagCard :=
      le_max_right _ _
    simp only [minimalVCKDPOps, size_introduce, maxBagCard]
    have h1 := ih.trans (hmono child _ hc2)
    have h2 : 3 ^ (insert v child.bag).card * ((insert v child.bag).card + 1) * M ≤
        5 ^ max (insert v child.bag).card child.maxBagCard *
          (max (insert v child.bag).card child.maxBagCard + 2 * M + 2) * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ((h35 _).trans (Nat.pow_le_pow_right (by omega) hc1))
        (by omega))
    nlinarith
  | forget v child ih =>
    have hc1 : (child.bag.erase v).card ≤ max (child.bag.erase v).card child.maxBagCard :=
      le_max_left _ _
    have hc2 : child.maxBagCard ≤ max (child.bag.erase v).card child.maxBagCard :=
      le_max_right _ _
    simp only [minimalVCKDPOps, size_forget, maxBagCard]
    have h1 := ih.trans (hmono child _ hc2)
    have hp : 3 ^ (child.bag.erase v).card ≤
        5 ^ max (child.bag.erase v).card child.maxBagCard :=
      (h35 _).trans (Nat.pow_le_pow_right (by omega) hc1)
    have h2 : 3 ^ (child.bag.erase v).card * (2 * M) ≤
        5 ^ max (child.bag.erase v).card child.maxBagCard *
          (max (child.bag.erase v).card child.maxBagCard + 2 * M + 2) * M := by
      have hmul := Nat.mul_le_mul_right M
        (Nat.mul_le_mul hp (show 2 ≤ max (child.bag.erase v).card child.maxBagCard + 2 * M + 2 by
          omega))
      calc 3 ^ (child.bag.erase v).card * (2 * M)
          = 3 ^ (child.bag.erase v).card * 2 * M := by ring
        _ ≤ _ := hmul
    linarith
  | join left right ihL ihR =>
    have hB : left.bag.card ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      le_max_left _ _
    have hL : left.maxBagCard ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hR : right.maxBagCard ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      (le_max_right _ _).trans (le_max_right _ _)
    simp only [minimalVCKDPOps, size_join, maxBagCard]
    have h1 := ihL.trans (hmono left _ hL)
    have h2 := ihR.trans (hmono right _ hR)
    have hp : 5 ^ left.bag.card ≤
        5 ^ max left.bag.card (max left.maxBagCard right.maxBagCard) :=
      Nat.pow_le_pow_right (by omega) hB
    have h3 : 5 ^ left.bag.card * (2 * M * M) ≤
        5 ^ max left.bag.card (max left.maxBagCard right.maxBagCard) *
          (max left.bag.card (max left.maxBagCard right.maxBagCard) + 2 * M + 2) * M := by
      have hmul := Nat.mul_le_mul_right M
        (Nat.mul_le_mul hp
          (show 2 * M ≤ max left.bag.card (max left.maxBagCard right.maxBagCard) + 2 * M + 2 by
            omega))
      calc 5 ^ left.bag.card * (2 * M * M)
          = 5 ^ left.bag.card * (2 * M) * M := by ring
        _ ≤ _ := hmul
    linarith

/-- **Theorem**: Every finite graph `G` admits a nice tree decomposition `N`
of width `≤ G.treewidth` on which `minimalVCKDPSolve` decides `\minimalvcknapsack` in
`5^{tw + 1} · (3·tw + 5) · (|V| + 1) · (tw + 2M + 3) · M` operations (`M = min s d + 1`),
strictly within `8^{O(tw)} · (|V| + 1) · (min{s, d} + 1)^2`. -/
theorem minimalVCK_treewidth_algorithm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w α : V → ℕ) (s d : ℕ) :
    ∃ N : G.NiceTreeDecomposition,
      N.width ≤ G.treewidth ∧
      (minimalVCKDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsMinimalVCKSol G w α s d U) ∧
      minimalVCKDPOps (min s d + 1) N.tree ≤
        (3 * G.treewidth + 5) * (Fintype.card V + 1) *
          (8 ^ (G.treewidth + 1) * (G.treewidth + 2 * (min s d + 1) + 3) * (min s d + 1)) := by
  obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  rw [hD] at hNw hNs
  have hmax : N.tree.maxBagCard ≤ G.treewidth + 1 := (N.width_le_iff).mp hNw
  refine ⟨N, hNw, minimalVCKDPSolve_eq_true_iff N w α s d, ?_⟩
  refine (minimalVCKDPOps_le (min s d + 1) (by omega) N.tree).trans ?_
  refine Nat.mul_le_mul hNs ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hmax)) (by omega))

end MinimalDP

end Papers.arxiv_2406_01057

