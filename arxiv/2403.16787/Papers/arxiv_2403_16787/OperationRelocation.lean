module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16787.Defs

/-!
# Operation Removal, Depth-First Reachability, Topological Sort, and Reduced Critical Paths

This module formalizes the operation removal procedure (`RemoveOp`), finite depth-first reachability
search (`DFS`), simultaneous post-order topological sorting and ancestor propagation
(`TopologicalSort+`), and reduced-digraph critical-path dynamic programming from Section 2 of
Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`):

1. **Depth-first reachability and post-order topological sort on finite digraphs (`dfsVisit`,
   `dfsReachable`, `dfsTopoVisit`, `dfsTopoAndReaches`)**: fuel-bounded recursive forward DFS
   computing exact reflexive-transitive reachability on finite digraphs, together with post-order
   DFS computing both a topological ordering and exact target-ancestor reachability on finite
   directed acyclic graphs reachable from a start vertex.
2. **Operation removal (`Schedule.removeQueues`, `Schedule.reducedDigraph`,
   `Schedule.reducedWeight`)**: removing an operation `v` from its assigned machine queue,
   preserving acyclicity of the reduced solution digraph, recalculating post-removal weights, and
   characterizing the ancestor and descendant operation sets `Schedule.reachesOp` and
   `Schedule.reachedFromOp` via `dfsTopoAndReaches` and `dfsReachable`.
3. **Reduced critical-walk weight and last critical machine positions
   (`Schedule.reducedCriticalLength`, `Schedule.lastCriticalPos`)**: reduced critical-walk weight,
   equivalence with tail-weighted topological dynamic programming, and exact characterization of
   the last critical queue position on each machine.

## Main declarations

- `Papers.arxiv_2403_16787.dfsVisit`, `Papers.arxiv_2403_16787.dfsReachable`,
  `Papers.arxiv_2403_16787.mem_dfsReachable_iff`
- `Papers.arxiv_2403_16787.dfsTopoVisit`, `Papers.arxiv_2403_16787.dfsTopoAndReaches`,
  `Papers.arxiv_2403_16787.dfsTopoAndReaches_spec`,
  `Papers.arxiv_2403_16787.isTopologicalOrder_dfsTopoAndReaches`,
  `Papers.arxiv_2403_16787.mem_dfsTopoAndReaches_iff`
- `Papers.arxiv_2403_16787.Schedule.removeQueues`,
  `Papers.arxiv_2403_16787.Schedule.reducedDigraph`,
  `Papers.arxiv_2403_16787.Schedule.isAcyclic_reducedDigraph`,
  `Papers.arxiv_2403_16787.Schedule.reducedWeight`,
  `Papers.arxiv_2403_16787.Schedule.reachesOp`,
  `Papers.arxiv_2403_16787.Schedule.reachedFromOp`,
  `Papers.arxiv_2403_16787.Schedule.mem_dfsReachable_reducedDigraph_iff`,
  `Papers.arxiv_2403_16787.Schedule.isTopologicalOrder_dfsTopoAndReaches_reducedDigraph`,
  `Papers.arxiv_2403_16787.Schedule.mem_dfsTopoAndReaches_reducedDigraph_iff`
- `Papers.arxiv_2403_16787.Schedule.reducedCriticalLength`,
  `Papers.arxiv_2403_16787.Schedule.topoTailLongestDist_sinkNode_eq_reducedCriticalLength`,
  `Papers.arxiv_2403_16787.Schedule.lastCriticalPos`,
  `Papers.arxiv_2403_16787.Schedule.lastCriticalPos_le_iff`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 2, Algorithm 1 (`\label{algo1}`, lines 192, 198–215): `Schedule.removeQueues`,
    `Schedule.reducedDigraph`, `Schedule.isAcyclic_reducedDigraph`, `Schedule.reducedWeight`,
    `Schedule.reachesOp`, `Schedule.reachedFromOp`, `Schedule.reducedCriticalLength`,
    `Schedule.lastCriticalPos`, `Schedule.removeOp_algorithms_spec`.
  - Section 2, Algorithm 2 (`\label{algo2}`, lines 217–236): `dfsTopoVisit`, `dfsTopoAndReaches`,
    `dfsTopoAndReaches_spec`, `isTopologicalOrder_dfsTopoAndReaches`, `mem_dfsTopoAndReaches_iff`,
    `Schedule.isTopologicalOrder_dfsTopoAndReaches_reducedDigraph`,
    `Schedule.mem_dfsTopoAndReaches_reducedDigraph_iff`.
  - Section 2, Algorithm 3 (`\label{algo3}`, lines 238–254): `dfsVisit`, `dfsReachable`,
    `mem_dfsReachable_iff`, `Schedule.mem_dfsReachable_reducedDigraph_iff`.
  - Section 2, Algorithm 4 (`\label{algo4}`, lines 256–288):
    `Schedule.topoTailLongestDist_sinkNode_eq_reducedCriticalLength`, `Schedule.lastCriticalPos`,
    `Schedule.lastCriticalPos_le_iff`, `Schedule.lastCriticalPos_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Private list helpers for 1-based extremal positions and queue erasure -/

section ListHelpers

variable {O : Type u}

private lemma foldr_lastPos_le_length (p : O → Bool) :
    ∀ q : List O,
      q.foldr (fun u acc ↦ if acc = 0 then if p u then 1 else 0 else acc + 1) 0 ≤ q.length
  | [] => le_rfl
  | _ :: qs => by
    have ih := foldr_lastPos_le_length p qs
    simp only [List.foldr_cons, List.length_cons]
    split_ifs <;> omega

private lemma foldr_lastPos_le_iff (p : O → Bool) :
    ∀ (q : List O) (τ' : ℕ),
      q.foldr (fun u acc ↦ if acc = 0 then if p u then 1 else 0 else acc + 1) 0 ≤ τ' ↔
        ∀ (idx : ℕ) (hidx : idx < q.length), τ' < idx + 1 → p q[idx] = false
  | [], τ' => by simp
  | a :: qs, τ' => by
    have ih := foldr_lastPos_le_iff p qs
    simp only [List.foldr_cons, List.length_cons]
    split_ifs with hzero hpa
    · have hqs : ∀ (idx : ℕ) (hidx : idx < qs.length), p qs[idx] = false :=
        fun idx hidx ↦ (ih 0).mp (by omega) idx hidx (by omega)
      refine ⟨fun h1 idx hidx hlt ↦ ?_, fun hall ↦ ?_⟩
      · cases idx with
        | zero => omega
        | succ j => exact hqs j (by omega)
      · by_contra hgt
        have h0 := hall 0 (by omega) (by omega)
        simp [hpa] at h0
    · have hqs : ∀ (idx : ℕ) (hidx : idx < qs.length), p qs[idx] = false :=
        fun idx hidx ↦ (ih 0).mp (by omega) idx hidx (by omega)
      refine ⟨fun _ idx hidx _ ↦ ?_, fun _ ↦ Nat.zero_le _⟩
      cases idx with
      | zero => simpa using hpa
      | succ j => exact hqs j (by omega)
    · cases τ' with
      | zero =>
        refine ⟨fun h ↦ by omega, fun hall ↦ ?_⟩
        exfalso
        have hnot : ¬ qs.foldr (fun u acc ↦
            if acc = 0 then if p u then 1 else 0 else acc + 1) 0 ≤ 0 := by omega
        rw [ih 0] at hnot
        push Not at hnot
        obtain ⟨j, hj, -, hpj⟩ := hnot
        exact hpj (hall (j + 1) (by omega) (by omega))
      | succ m =>
        rw [Nat.succ_le_succ_iff, ih m]
        refine ⟨fun h idx hidx hlt ↦ ?_, fun h j hj hlt ↦ h (j + 1) (by omega) (by omega)⟩
        cases idx with
        | zero => omega
        | succ j => exact h j (by omega) (by omega)

private lemma isConsecutiveIn_erase_of_nodup [DecidableEq O] {q : List O} (hq : q.Nodup)
    {v a b : O} (h : IsConsecutiveIn a b (q.erase v)) :
    IsConsecutiveIn a b q ∨ (IsConsecutiveIn a v q ∧ IsConsecutiveIn v b q) := by
  induction q with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.nodup_cons.mp hq with ⟨_, hxs⟩
    by_cases hxv : x = v
    · subst hxv
      simp only [List.erase_cons_head] at h
      rcases h with ⟨l₁, l₂, rfl⟩
      exact .inl ⟨x :: l₁, l₂, rfl⟩
    · rw [List.erase_cons_tail (by simp [hxv])] at h
      cases xs with
      | nil => simp at h
      | cons y ys =>
        by_cases hyv : y = v
        · subst hyv
          rw [List.erase_cons_head] at h
          cases ys with
          | nil => simp at h
          | cons w ws =>
            rw [isConsecutiveIn_cons_cons] at h
            rcases h with ⟨rfl, rfl⟩ | htail
            · exact .inr ⟨⟨[], b :: ws, rfl⟩, ⟨[a], ws, rfl⟩⟩
            · rcases htail with ⟨l₁, l₂, hws⟩
              exact .inl ⟨x :: y :: l₁, l₂, by simp [hws]⟩
        · have htail' : IsConsecutiveIn a b (x :: y :: ys.erase v) := by
            rwa [List.erase_cons_tail (by simp [hyv])] at h
          rw [isConsecutiveIn_cons_cons] at htail'
          rcases htail' with ⟨rfl, rfl⟩ | htail
          · exact .inl ⟨[], ys, rfl⟩
          · have htail2 : IsConsecutiveIn a b ((y :: ys).erase v) := by
              rwa [List.erase_cons_tail (by simp [hyv])]
            rcases ih hxs htail2 with ⟨l₁, l₂, hxs_eq⟩ | ⟨⟨l₁, l₂, h1⟩, ⟨m₁, m₂, h2⟩⟩
            · exact .inl ⟨x :: l₁, l₂, by simp [hxs_eq]⟩
            · exact .inr ⟨⟨x :: l₁, l₂, by simp [h1]⟩, ⟨x :: m₁, m₂, by simp [h2]⟩⟩

private lemma queuePos_erase_of_nodup [DecidableEq O] {q : List O} (hq : q.Nodup)
    {v i : O} (hv : v ∈ q) (hi : i ∈ q) (hne : i ≠ v) :
    queuePos (q.erase v) i =
      if queuePos q i < queuePos q v then queuePos q i else queuePos q i - 1 := by
  induction q with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.nodup_cons.mp hq with ⟨_, hxs⟩
    by_cases hxv : x = v
    · subst hxv
      have hxi : x ≠ i := hne.symm
      simp [List.erase_cons_head, queuePos_cons, hxi]
    · rw [List.erase_cons_tail (by simp [hxv])]
      have hv_xs : v ∈ xs := by simpa [Ne.symm hxv] using hv
      by_cases hxi : x = i
      · subst hxi
        have hpos_v : 1 ≤ queuePos xs v := one_le_queuePos xs v
        simp only [queuePos_cons, ↓reduceIte, hxv]
        split_ifs <;> omega
      · have hi_xs : i ∈ xs := by simpa [Ne.symm hxi] using hi
        rw [queuePos_cons x (xs.erase v) i, queuePos_cons x xs i, queuePos_cons x xs v]
        simp only [hxi, hxv, ↓reduceIte, ih hxs hv_xs hi_xs]
        have hpos : 1 ≤ queuePos xs i := one_le_queuePos xs i
        split_ifs <;> omega

end ListHelpers

/-! ### Finite depth-first reachability and post-order topological sort -/

section DepthFirstAlgorithms

variable {V : Type u}

/-- Fuel-bounded recursive depth-first search step on a finite digraph `D`: inserts `u` into the
visited set `vis` and folds over all outgoing neighbors of `u`, recursively visiting neighbors not
yet present in the accumulator. -/
noncomputable def dfsVisit [Fintype V] [DecidableEq V] (D : Digraph V) :
    ℕ → V → Finset V → Finset V
  | 0, _, vis => vis
  | fuel + 1, u, vis =>
    (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList.foldl
      (fun acc j ↦ if j ∈ acc then acc else dfsVisit D fuel j acc)
      (insert u vis)

/-- Zero-fuel unfolding of `dfsVisit`. -/
@[simp] theorem dfsVisit_zero [Fintype V] [DecidableEq V] (D : Digraph V) (u : V)
    (vis : Finset V) : dfsVisit D 0 u vis = vis := rfl

/-- Positive-fuel unfolding of `dfsVisit`. -/
theorem dfsVisit_succ [Fintype V] [DecidableEq V] (D : Digraph V) (fuel : ℕ) (u : V)
    (vis : Finset V) :
    dfsVisit D (fuel + 1) u vis =
      (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList.foldl
        (fun acc j ↦ if j ∈ acc then acc else dfsVisit D fuel j acc)
        (insert u vis) := rfl

/-- Depth-first search reachability set from `v` on a finite digraph `D`, initialized with the
empty visited set and fuel `Fintype.card V`. -/
noncomputable def dfsReachable [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) : Finset V :=
  dfsVisit D (Fintype.card V) v ∅

/-- Definitional unfolding of `dfsReachable`. -/
lemma dfsReachable_def [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    dfsReachable D v = dfsVisit D (Fintype.card V) v ∅ := rfl

private lemma subset_foldl_step [DecidableEq V] {f : V → Finset V → Finset V}
    (hf : ∀ (j : V) (acc : Finset V), acc ⊆ f j acc) :
    ∀ (L : List V) (acc : Finset V),
      acc ⊆ L.foldl (fun s j ↦ if j ∈ s then s else f j s) acc
  | [], acc => Finset.Subset.refl acc
  | j :: js, acc => by
    simp only [List.foldl_cons]
    have hstep : acc ⊆ if j ∈ acc then acc else f j acc := by
      split_ifs
      · exact Finset.Subset.refl acc
      · exact hf j acc
    exact hstep.trans (subset_foldl_step hf js _)

private lemma subset_dfsVisit [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∀ (fuel : ℕ) (u : V) (vis : Finset V), vis ⊆ dfsVisit D fuel u vis
  | 0, _, vis => Finset.Subset.refl vis
  | fuel + 1, u, vis =>
    (Finset.subset_insert u vis).trans
      (subset_foldl_step (subset_dfsVisit D fuel) _ (insert u vis))

private lemma dfsVisit_sound [Fintype V] [DecidableEq V] (D : Digraph V) {v : V} :
    ∀ (fuel : ℕ) (u : V) (vis : Finset V),
      ReflTransGen D.Adj v u →
      (∀ x ∈ vis, ReflTransGen D.Adj v x) →
      ∀ x ∈ dfsVisit D fuel u vis, ReflTransGen D.Adj v x
  | 0, _, vis, _, hvis => hvis
  | fuel + 1, u, vis, hvu, hvis => by
    rw [dfsVisit_succ]
    have hinit : ∀ x ∈ insert u vis, ReflTransGen D.Adj v x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hvu
      · exact hvis x hx'
    have hfold : ∀ (L : List V) (acc : Finset V),
        (∀ j ∈ L, D.Adj u j) →
        (∀ x ∈ acc, ReflTransGen D.Adj v x) →
        ∀ x ∈ L.foldl (fun s j ↦ if j ∈ s then s else dfsVisit D fuel j s) acc,
          ReflTransGen D.Adj v x := by
      intro L
      induction L with
      | nil => intro acc _ hacc; exact hacc
      | cons j js ih =>
        intro acc hL hacc
        simp only [List.foldl_cons]
        refine ih _ (fun k hk ↦ hL k (List.mem_cons_of_mem j hk)) ?_
        split_ifs
        · exact hacc
        · exact dfsVisit_sound D fuel j acc (hvu.tail (hL j List.mem_cons_self)) hacc
    exact hfold _ (insert u vis) (fun j hj ↦ by simpa using hj) hinit

private lemma card_lt_of_notMem [Fintype V] {vis : Finset V} {u : V}
    (hu : u ∉ vis) : vis.card < Fintype.card V := by
  classical
  have hcard := Finset.card_le_card (Finset.subset_univ (insert u vis))
  rw [Finset.card_insert_of_notMem hu, Finset.card_univ] at hcard
  omega

private lemma dfsVisit_complete_aux [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∀ (fuel : ℕ) (u : V) (vis : Finset V),
      u ∉ vis →
      Fintype.card V ≤ vis.card + fuel →
      u ∈ dfsVisit D fuel u vis ∧
        ∀ y ∈ dfsVisit D fuel u vis, y ∉ vis → ∀ z : V, D.Adj y z → z ∈ dfsVisit D fuel u vis
  | 0, u, vis, hu, hfuel => by
    have := card_lt_of_notMem hu
    omega
  | fuel + 1, u, vis, hu, hfuel => by
    rw [dfsVisit_succ]
    let vis₀ := insert u vis
    have hcard₀ : vis₀.card = vis.card + 1 := Finset.card_insert_of_notMem hu
    have hstep_sub := subset_dfsVisit D fuel
    have hfold : ∀ (L : List V) (acc : Finset V),
        vis₀ ⊆ acc →
        (∀ y ∈ acc, y ∉ vis₀ → ∀ z : V, D.Adj y z → z ∈ acc) →
        vis₀ ⊆ L.foldl (fun s j ↦ if j ∈ s then s else dfsVisit D fuel j s) acc ∧
          (∀ j ∈ L, j ∈ L.foldl (fun s j ↦ if j ∈ s then s else dfsVisit D fuel j s) acc) ∧
          (∀ y ∈ L.foldl (fun s j ↦ if j ∈ s then s else dfsVisit D fuel j s) acc,
            y ∉ vis₀ → ∀ z : V, D.Adj y z →
              z ∈ L.foldl (fun s j ↦ if j ∈ s then s else dfsVisit D fuel j s) acc) := by
      intro L
      induction L with
      | nil =>
        intro acc hsub hclosed
        exact ⟨hsub, fun _ h ↦ (List.not_mem_nil h).elim, hclosed⟩
      | cons j js ih =>
        intro acc hsub hclosed
        let acc₁ := if j ∈ acc then acc else dfsVisit D fuel j acc
        have hsub₁ : acc ⊆ acc₁ := by
          dsimp only [acc₁]; split_ifs
          · exact Finset.Subset.refl acc
          · exact hstep_sub j acc
        have hj₁ : j ∈ acc₁ := by
          dsimp only [acc₁]; split_ifs with hj
          · exact hj
          · have hle_card : vis₀.card ≤ acc.card := Finset.card_le_card hsub
            exact (dfsVisit_complete_aux D fuel j acc hj (by omega)).1
        have hclosed₁ : ∀ y ∈ acc₁, y ∉ vis₀ → ∀ z : V, D.Adj y z → z ∈ acc₁ := by
          dsimp only [acc₁]; split_ifs with hj
          · exact hclosed
          · have hle_card : vis₀.card ≤ acc.card := Finset.card_le_card hsub
            have hrec := (dfsVisit_complete_aux D fuel j acc hj (by omega)).2
            intro y hy hy₀ z hadj
            by_cases hy_acc : y ∈ acc
            · exact hstep_sub j acc (hclosed y hy_acc hy₀ z hadj)
            · exact hrec y hy hy_acc z hadj
        obtain ⟨hsub_js, hmem_js, hclosed_js⟩ := ih acc₁ (hsub.trans hsub₁) hclosed₁
        refine ⟨hsub_js, fun x hx ↦ ?_, hclosed_js⟩
        rcases List.mem_cons.mp hx with rfl | hx_js
        · exact subset_foldl_step hstep_sub js acc₁ hj₁
        · exact hmem_js x hx_js
    obtain ⟨hsub_out, hmem_out, hclosed_out⟩ :=
      hfold (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList vis₀
        (Finset.Subset.refl vis₀) (fun _ hy hy₀ ↦ (hy₀ hy).elim)
    refine ⟨hsub_out (Finset.mem_insert_self u vis), fun y hy hy_vis z hadj ↦ ?_⟩
    by_cases hyu : y = u
    · subst hyu
      exact hmem_out z (by simp [hadj])
    · exact hclosed_out y hy (by simp [vis₀, hyu, hy_vis]) z hadj

/-- **Exact correctness of depth-first reachability**: a vertex `x` belongs to `dfsReachable D v`
if and only if `x` is reachable from `v` in zero or more directed steps of `D`. -/
theorem mem_dfsReachable_iff [Fintype V] [DecidableEq V] {D : Digraph V} {v x : V} :
    x ∈ dfsReachable D v ↔ ReflTransGen D.Adj v x := by
  rw [dfsReachable_def]
  refine ⟨dfsVisit_sound D (Fintype.card V) v ∅ .refl (fun _ h ↦ (Finset.notMem_empty _ h).elim) x,
    fun hreach ↦ ?_⟩
  obtain ⟨hv_mem, hclosed⟩ :=
    dfsVisit_complete_aux D (Fintype.card V) v ∅ (Finset.notMem_empty v) (by simp)
  induction hreach with
  | refl => exact hv_mem
  | tail _ hadj ih => exact hclosed _ ih (Finset.notMem_empty _) _ hadj

/-- Fuel-bounded post-order depth-first search step on a finite digraph `D`: marks `u` visited,
recursively explores unvisited outgoing neighbors `j`, propagates membership `j ∈ reaches` back to
`u`, and prepends `u` to the topological vertex list. -/
noncomputable def dfsTopoVisit [Fintype V] [DecidableEq V] (D : Digraph V) :
    ℕ → V → List V × Finset V × Finset V → List V × Finset V × Finset V
  | 0, _, st => st
  | fuel + 1, u, (topo, vis, reaches) =>
    let after :=
      (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList.foldl
        (fun st j ↦
          let st' := if j ∈ st.2.1 then st else dfsTopoVisit D fuel j st
          if j ∈ st'.2.2 then (st'.1, st'.2.1, insert u st'.2.2) else st')
        (topo, insert u vis, reaches)
    (u :: after.1, after.2.1, after.2.2)

/-- Zero-fuel unfolding of `dfsTopoVisit`. -/
@[simp] theorem dfsTopoVisit_zero [Fintype V] [DecidableEq V] (D : Digraph V) (u : V)
    (st : List V × Finset V × Finset V) : dfsTopoVisit D 0 u st = st := rfl

/-- Positive-fuel unfolding of `dfsTopoVisit`. -/
theorem dfsTopoVisit_succ [Fintype V] [DecidableEq V] (D : Digraph V) (fuel : ℕ) (u : V)
    (topo : List V) (vis reaches : Finset V) :
    dfsTopoVisit D (fuel + 1) u (topo, vis, reaches) =
      let after :=
        (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList.foldl
          (fun st j ↦
            let st' := if j ∈ st.2.1 then st else dfsTopoVisit D fuel j st
            if j ∈ st'.2.2 then (st'.1, st'.2.1, insert u st'.2.2) else st')
          (topo, insert u vis, reaches)
      (u :: after.1, after.2.1, after.2.2) := rfl

/-- Post-order depth-first search from `start` on a finite digraph `D`, returning a topological
ordering together with the `Finset` of vertices reaching `target`. -/
noncomputable def dfsTopoAndReaches [Fintype V] [DecidableEq V] (D : Digraph V)
    (start target : V) : List V × Finset V :=
  let res := dfsTopoVisit D (Fintype.card V) start ([], ∅, {target})
  (res.1, res.2.2)

/-- Definitional unfolding of `dfsTopoAndReaches`. -/
lemma dfsTopoAndReaches_def [Fintype V] [DecidableEq V] (D : Digraph V) (start target : V) :
    dfsTopoAndReaches D start target =
      let res := dfsTopoVisit D (Fintype.card V) start ([], ∅, {target})
      (res.1, res.2.2) := rfl

private def IsValidTopoState (D : Digraph V) (target : V)
    (st : List V × Finset V × Finset V) : Prop :=
  st.1.Nodup ∧
  (∀ x ∈ st.1, x ∈ st.2.1) ∧
  (∀ x ∈ st.1, ∀ y : V, D.Adj x y → y ∈ st.1) ∧
  (∀ ⦃i j : ℕ⦄ (hi : i < st.1.length) (hj : j < st.1.length),
    D.Adj st.1[i] st.1[j] → i < j) ∧
  target ∈ st.2.2 ∧
  (∀ x ∈ st.2.2, ReflTransGen D.Adj x target) ∧
  (∀ x ∈ st.1, (x ∈ st.2.2 ↔ ReflTransGen D.Adj x target))

private lemma isValidTopoState_cons {D : Digraph V} (hD : D.IsAcyclic)
    {target u : V} {after : List V × Finset V × Finset V}
    (hafter : IsValidTopoState D target after) (hu_not : u ∉ after.1) (hu_vis : u ∈ after.2.1)
    (hmem_out : ∀ y : V, D.Adj u y → y ∈ after.1)
    (hprop_out : ∀ j : V, D.Adj u j → ReflTransGen D.Adj j target → u ∈ after.2.2) :
    IsValidTopoState D target (u :: after.1, after.2.1, after.2.2) := by
  have hclosed : ∀ x ∈ u :: after.1, ∀ y : V, D.Adj x y → y ∈ u :: after.1 := by
    intro x hx y hxy
    rcases List.mem_cons.mp hx with hxu | hx_after
    · subst x; exact List.mem_cons_of_mem u (hmem_out y hxy)
    · exact List.mem_cons_of_mem u (hafter.2.2.1 x hx_after y hxy)
  have hord : ∀ ⦃a b : ℕ⦄ (ha : a < (u :: after.1).length) (hb : b < (u :: after.1).length),
      D.Adj (u :: after.1)[a] (u :: after.1)[b] → a < b := by
    intro a b ha hb hadj_ab
    cases a with
    | zero =>
      cases b with
      | zero => exact (hD u (.single hadj_ab)).elim
      | succ b' => exact Nat.zero_lt_succ b'
    | succ a' =>
      cases b with
      | zero =>
        simp only [List.length_cons] at ha
        exact (hu_not (hafter.2.2.1 _ (List.getElem_mem (by omega)) u hadj_ab)).elim
      | succ b' =>
        simp only [List.length_cons] at ha hb
        exact Nat.succ_lt_succ (hafter.2.2.2.1 (by omega) (by omega) hadj_ab)
  have hcomp : ∀ x ∈ u :: after.1, (x ∈ after.2.2 ↔ ReflTransGen D.Adj x target) := by
    intro x hx
    rcases List.mem_cons.mp hx with hxu | hx_after
    · subst x
      refine ⟨fun hmem ↦ hafter.2.2.2.2.2.1 u hmem, fun hrt ↦ ?_⟩
      rcases hrt.cases_head with rfl | ⟨j, hadj_uj, hjt⟩
      · exact hafter.2.2.2.2.1
      · exact hprop_out j hadj_uj hjt
    · exact hafter.2.2.2.2.2.2 x hx_after
  refine ⟨List.nodup_cons.mpr ⟨hu_not, hafter.1⟩, fun x hx ↦ ?_, hclosed, hord,
    hafter.2.2.2.2.1, hafter.2.2.2.2.2.1, hcomp⟩
  rcases List.mem_cons.mp hx with hxu | hx_after
  · subst x; exact hu_vis
  · exact hafter.2.1 x hx_after

private lemma dfsTopoVisit_spec_aux [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) (target : V) :
    ∀ (fuel : ℕ) (u : V) (st : List V × Finset V × Finset V),
      IsValidTopoState D target st →
      u ∉ st.2.1 →
      Fintype.card V ≤ st.2.1.card + fuel →
      (∀ g : V, g ∈ st.2.1 → g ∉ st.1 → ReflTransGen D.Adj g u) →
      let res := dfsTopoVisit D fuel u st
      IsValidTopoState D target res ∧
      u ∈ res.1 ∧
      st.2.1 ⊆ res.2.1 ∧
      st.2.2 ⊆ res.2.2 ∧
      (∀ x ∈ st.1, x ∈ res.1) ∧
      (∀ g : V, (g ∈ res.2.1 ∧ g ∉ res.1) ↔ (g ∈ st.2.1 ∧ g ∉ st.1))
  | 0, u, st, _, hu, hfuel, _ => by
    have := card_lt_of_notMem hu
    omega
  | fuel + 1, u, ⟨topo, vis, reaches⟩, hst, hu, hfuel, hgray => by
    dsimp only at hu hfuel hgray ⊢
    rw [dfsTopoVisit_succ]
    let vis₀ := insert u vis
    have hcard₀ : vis₀.card = vis.card + 1 := Finset.card_insert_of_notMem hu
    have hu_not_topo : u ∉ topo := fun hmem ↦ hu (hst.2.1 u hmem)
    have hst₀ : IsValidTopoState D target (topo, vis₀, reaches) :=
      ⟨hst.1, fun x hx ↦ Finset.mem_insert_of_mem (hst.2.1 x hx), hst.2.2.1, hst.2.2.2.1,
        hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    let step := fun (s : List V × Finset V × Finset V) (j : V) ↦
      let s' := if j ∈ s.2.1 then s else dfsTopoVisit D fuel j s
      if j ∈ s'.2.2 then (s'.1, s'.2.1, insert u s'.2.2) else s'
    have hfold : ∀ (L : List V) (s : List V × Finset V × Finset V),
        (∀ j ∈ L, D.Adj u j) →
        IsValidTopoState D target s →
        vis₀ ⊆ s.2.1 →
        reaches ⊆ s.2.2 →
        (∀ x ∈ topo, x ∈ s.1) →
        (∀ g : V, (g ∈ s.2.1 ∧ g ∉ s.1) ↔ (g ∈ vis₀ ∧ g ∉ topo)) →
        let out := L.foldl step s
        IsValidTopoState D target out ∧
        vis₀ ⊆ out.2.1 ∧
        s.2.2 ⊆ out.2.2 ∧
        (∀ x ∈ s.1, x ∈ out.1) ∧
        (∀ g : V, (g ∈ out.2.1 ∧ g ∉ out.1) ↔ (g ∈ vis₀ ∧ g ∉ topo)) ∧
        (∀ j ∈ L, j ∈ out.1) ∧
        (∀ j ∈ L, ReflTransGen D.Adj j target → u ∈ out.2.2) := by
      intro L
      induction L with
      | nil =>
        intro s _ hs_val hvis_s hreach_s htopo_s hgray_s
        exact ⟨hs_val, hvis_s, Finset.Subset.refl _, fun _ h ↦ h, hgray_s,
          fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons j js ih =>
        intro s hL hs_val hvis_s hreach_s htopo_s hgray_s
        have hadj_uj : D.Adj u j := hL j List.mem_cons_self
        let s' := if j ∈ s.2.1 then s else dfsTopoVisit D fuel j s
        have hs' : IsValidTopoState D target s' ∧ j ∈ s'.1 ∧ vis₀ ⊆ s'.2.1 ∧
            s.2.2 ⊆ s'.2.2 ∧ (∀ x ∈ s.1, x ∈ s'.1) ∧
            (∀ g : V, (g ∈ s'.2.1 ∧ g ∉ s'.1) ↔ (g ∈ vis₀ ∧ g ∉ topo)) := by
          dsimp only [s']
          split_ifs with hj_vis
          · have hj_s1 : j ∈ s.1 := by
              by_contra hj_not
              have hg := (hgray_s j).mp ⟨hj_vis, hj_not⟩
              rcases Finset.mem_insert.mp hg.1 with rfl | hj_in_vis
              · exact hD j (.single hadj_uj)
              · exact hD j (TransGen.tail' (hgray j hj_in_vis hg.2) hadj_uj)
            exact ⟨hs_val, hj_s1, hvis_s, Finset.Subset.refl _, fun _ h ↦ h, hgray_s⟩
          · have hle_card : vis₀.card ≤ s.2.1.card := Finset.card_le_card hvis_s
            have hgray_j : ∀ g : V, g ∈ s.2.1 → g ∉ s.1 → ReflTransGen D.Adj g j := by
              intro g hg1 hg2
              have hg0 := (hgray_s g).mp ⟨hg1, hg2⟩
              rcases Finset.mem_insert.mp hg0.1 with rfl | hg_vis
              · exact .single hadj_uj
              · exact (hgray g hg_vis hg0.2).tail hadj_uj
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
              dfsTopoVisit_spec_aux hD target fuel j s hs_val hj_vis (by omega) hgray_j
            exact ⟨h1, h2, hvis_s.trans h3, h4, h5, fun g ↦ (h6 g).trans (hgray_s g)⟩
        rcases hs' with ⟨hs'_val, hj_s'1, hvis_s', hreach_s', hs_s'1, hgray_s'⟩
        have hu_not_s'1 : u ∉ s'.1 :=
          ((hgray_s' u).mpr ⟨Finset.mem_insert_self u vis, hu_not_topo⟩).2
        let s'' := if j ∈ s'.2.2 then (s'.1, s'.2.1, insert u s'.2.2) else s'
        have hs''_val : IsValidTopoState D target s'' := by
          dsimp only [s'']
          split_ifs with hj_r
          · have hu_rt : ReflTransGen D.Adj u target :=
              .head hadj_uj (hs'_val.2.2.2.2.2.1 j hj_r)
            refine ⟨hs'_val.1, hs'_val.2.1, hs'_val.2.2.1, hs'_val.2.2.2.1,
              Finset.mem_insert_of_mem hs'_val.2.2.2.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
            · rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu_rt
              · exact hs'_val.2.2.2.2.2.1 x hx'
            · have hxu : x ≠ u := fun heq ↦ hu_not_s'1 (heq ▸ hx)
              simpa [Finset.mem_insert, hxu] using hs'_val.2.2.2.2.2.2 x hx
          · exact hs'_val
        have hs''_1 : s''.1 = s'.1 := by dsimp only [s'']; split_ifs <;> rfl
        have hs''_21 : s''.2.1 = s'.2.1 := by dsimp only [s'']; split_ifs <;> rfl
        have hs''_22 : s'.2.2 ⊆ s''.2.2 := by
          dsimp only [s'']; split_ifs
          · exact Finset.subset_insert u s'.2.2
          · exact Finset.Subset.refl _
        obtain ⟨hout_val, hvis_out, hreach_js, hs''_out1, hgray_out, hmem_js, hprop_js⟩ :=
          ih s'' (fun k hk ↦ hL k (List.mem_cons_of_mem j hk)) hs''_val
            (hs''_21 ▸ hvis_s') (hreach_s.trans (hreach_s'.trans hs''_22))
            (fun x hx ↦ hs''_1 ▸ hs_s'1 x (htopo_s x hx))
            (fun g ↦ by simpa [hs''_1, hs''_21] using hgray_s' g)
        refine ⟨hout_val, hvis_out, hreach_s'.trans (hs''_22.trans hreach_js),
          fun x hx ↦ hs''_out1 x (hs''_1 ▸ hs_s'1 x hx), hgray_out,
          fun k hk ↦ ?_, fun k hk hkt ↦ ?_⟩
        · rcases List.mem_cons.mp hk with hkj | hk_js
          · subst k; exact hs''_out1 j (hs''_1 ▸ hj_s'1)
          · exact hmem_js k hk_js
        · rcases List.mem_cons.mp hk with hkj | hk_js
          · subst k
            have hj_r : j ∈ s'.2.2 := (hs'_val.2.2.2.2.2.2 j hj_s'1).mpr hkt
            have hu_s'' : u ∈ s''.2.2 := by dsimp only [s'']; simp [hj_r]
            exact hreach_js hu_s''
          · exact hprop_js k hk_js hkt
    let L₀ := (@Finset.filter V (D.Adj u) (Classical.decPred _) Finset.univ).toList
    let after := L₀.foldl step (topo, vis₀, reaches)
    have hfold_res : IsValidTopoState D target after ∧ vis₀ ⊆ after.2.1 ∧
        reaches ⊆ after.2.2 ∧ (∀ x ∈ topo, x ∈ after.1) ∧
        (∀ g : V, (g ∈ after.2.1 ∧ g ∉ after.1) ↔ (g ∈ vis₀ ∧ g ∉ topo)) ∧
        (∀ j ∈ L₀, j ∈ after.1) ∧
        (∀ j ∈ L₀, ReflTransGen D.Adj j target → u ∈ after.2.2) :=
      hfold L₀ (topo, vis₀, reaches) (fun j hj ↦ by simpa [L₀] using hj) hst₀
        (Finset.Subset.refl vis₀) (Finset.Subset.refl reaches) (fun _ h ↦ h) (fun _ ↦ Iff.rfl)
    rcases hfold_res with ⟨hafter_val, hvis_after, hreach_after, htopo_after, hgray_after,
      hmem_after, hprop_after⟩
    change IsValidTopoState D target (u :: after.1, after.2.1, after.2.2) ∧
      u ∈ u :: after.1 ∧ vis ⊆ after.2.1 ∧ reaches ⊆ after.2.2 ∧
      (∀ x ∈ topo, x ∈ u :: after.1) ∧
      (∀ g : V, (g ∈ after.2.1 ∧ g ∉ u :: after.1) ↔ (g ∈ vis ∧ g ∉ topo))
    have hu_not_after : u ∉ after.1 :=
      ((hgray_after u).mpr ⟨Finset.mem_insert_self u vis, hu_not_topo⟩).2
    refine ⟨isValidTopoState_cons hD hafter_val hu_not_after
      (hvis_after (Finset.mem_insert_self u vis))
      (fun y hxy ↦ hmem_after y (by simp [L₀, hxy]))
      (fun j hadj_uj hjt ↦ hprop_after j (by simp [L₀, hadj_uj]) hjt),
      List.mem_cons_self, (Finset.subset_insert u vis).trans hvis_after, hreach_after,
      fun x hx ↦ List.mem_cons_of_mem u (htopo_after x hx), fun g ↦ ?_⟩
    by_cases hgu : g = u
    · subst hgu; simp [hu]
    · simp only [List.mem_cons, hgu, false_or]
      exact (hgray_after g).trans (by simp [vis₀, hgu])

/-- **Combined correctness of `TopologicalSort+` (`dfsTopoAndReaches`)**: on any finite acyclic
digraph `D` in which every vertex is reachable from `start`, `dfsTopoAndReaches D start target`
returns both a valid topological ordering of `D` and the exact `Finset` of vertices reaching
`target`. -/
theorem dfsTopoAndReaches_spec [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {start target : V} (hreach : ∀ x : V, ReflTransGen D.Adj start x) :
    D.IsTopologicalOrder (dfsTopoAndReaches D start target).1 ∧
      ∀ x : V, x ∈ (dfsTopoAndReaches D start target).2 ↔ ReflTransGen D.Adj x target := by
  rw [dfsTopoAndReaches_def]
  have hinit : IsValidTopoState D target ([], ∅, {target}) := by
    refine ⟨List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ h ↦ (List.not_mem_nil h).elim, fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      Finset.mem_singleton_self target, fun x hx ↦ ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩
    rw [Finset.mem_singleton.mp hx]
  obtain ⟨hval, hstart_mem, -, -, -, -⟩ :=
    dfsTopoVisit_spec_aux hD target (Fintype.card V) start ([], ∅, {target}) hinit
      (Finset.notMem_empty start) (by simp) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hall_mem : ∀ x : V, x ∈ (dfsTopoVisit D (Fintype.card V) start ([], ∅, {target})).1 := by
    intro x
    have hr := hreach x
    induction hr with
    | refl => exact hstart_mem
    | tail _ hadj ih => exact hval.2.2.1 _ ih _ hadj
  exact ⟨⟨hval.1, hall_mem, hval.2.2.2.1⟩, fun x ↦ hval.2.2.2.2.2.2 x (hall_mem x)⟩

/-- On a finite acyclic digraph `D` whose vertices are all reachable from `start`, the first
projection of `dfsTopoAndReaches D start target` is a topological ordering of `D`. -/
theorem isTopologicalOrder_dfsTopoAndReaches [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {start target : V} (hreach : ∀ x : V, ReflTransGen D.Adj start x) :
    D.IsTopologicalOrder (dfsTopoAndReaches D start target).1 :=
  (dfsTopoAndReaches_spec hD hreach).1

/-- On a finite acyclic digraph `D` whose vertices are all reachable from `start`, membership in
the second projection of `dfsTopoAndReaches D start target` characterizes `ReflTransGen`
reachability to `target`. -/
theorem mem_dfsTopoAndReaches_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {start target : V} (hreach : ∀ x : V, ReflTransGen D.Adj start x)
    (x : V) :
    x ∈ (dfsTopoAndReaches D start target).2 ↔ ReflTransGen D.Adj x target :=
  (dfsTopoAndReaches_spec hD hreach).2 x

end DepthFirstAlgorithms

/-! ### Operation removal (`RemoveOp`), reachability sets, and `lastCriticalPos` -/

section OperationRemoval

variable {O : Type u} {F : Type v}

/-- Machine queues `Q⁻` obtained after removing operation `v` from its assigned machine
`S.assign v`. -/
def Schedule.removeQueues [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (k : F) : List O :=
  if k = S.assign v then (S.queues k).erase v else S.queues k

/-- Definitional unfolding of `Schedule.removeQueues`. -/
lemma Schedule.removeQueues_def [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (k : F) :
    S.removeQueues v k = if k = S.assign v then (S.queues k).erase v else S.queues k := rfl

/-- On any machine `k ≠ S.assign v`, `S.removeQueues v k` equals `S.queues k`. -/
@[simp] theorem Schedule.removeQueues_of_ne [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) {k : F} (hk : k ≠ S.assign v) :
    S.removeQueues v k = S.queues k := by simp [removeQueues_def, hk]

/-- On the assigned machine `S.assign v`, `S.removeQueues v` erases `v` from the queue. -/
@[simp] theorem Schedule.removeQueues_assign [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) :
    S.removeQueues v (S.assign v) = (S.queues (S.assign v)).erase v := by simp [removeQueues_def]

/-- Under `IsQueueConsistent`, every reduced queue `S.removeQueues v k` is duplicate-free. -/
theorem Schedule.IsQueueConsistent.nodup_removeQueues [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (h : S.IsQueueConsistent) (v : O) (k : F) :
    (S.removeQueues v k).Nodup := by
  rw [removeQueues_def]
  split_ifs
  · exact (h.nodup_queues k).erase v
  · exact h.nodup_queues k

/-- Under `IsQueueConsistent`, `v` does not belong to `S.removeQueues v k` for any machine `k`. -/
theorem Schedule.IsQueueConsistent.not_mem_removeQueues_self [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (h : S.IsQueueConsistent) (v : O) (k : F) :
    v ∉ S.removeQueues v k := by
  rw [removeQueues_def]
  split_ifs with hk
  · exact (h.nodup_queues k).not_mem_erase
  · exact fun hmem ↦ hk (h.mem_queues_iff.mp hmem).symm

/-- Under `IsQueueConsistent`, `i ∈ S.removeQueues v k` holds iff `i ≠ v` and `S.assign i = k`. -/
theorem Schedule.IsQueueConsistent.mem_removeQueues_iff [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (h : S.IsQueueConsistent) {v i : O} {k : F} :
    i ∈ S.removeQueues v k ↔ i ≠ v ∧ S.assign i = k := by
  rw [removeQueues_def]
  split_ifs with hk
  · subst hk
    rw [(h.nodup_queues _).mem_erase_iff, h.mem_queues_iff]
  · rw [h.mem_queues_iff]
    exact ⟨fun hi ↦ ⟨fun hiv ↦ hk (hiv ▸ hi).symm, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩

/-- Under `IsQueueConsistent`, removing `v` decreases the queue length on `S.assign v` by `1`. -/
theorem Schedule.IsQueueConsistent.length_removeQueues_assign [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (h : S.IsQueueConsistent) (v : O) :
    (S.removeQueues v (S.assign v)).length + 1 = (S.queues (S.assign v)).length := by
  rw [removeQueues_assign, List.length_erase_of_mem (h.mem_queues_assign v)]
  have hpos : 1 ≤ (S.queues (S.assign v)).length :=
    List.length_pos_of_mem (h.mem_queues_assign v)
  omega

/-- Reduced solution digraph `G⁻_v` after removing operation `v` from its machine queue. -/
def Schedule.reducedDigraph [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) : Digraph (Bool ⊕ O) :=
  solutionDigraph I.prec (S.removeQueues v)

/-- Definitional unfolding of `Schedule.reducedDigraph`. -/
lemma Schedule.reducedDigraph_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) :
    S.reducedDigraph I v = solutionDigraph I.prec (S.removeQueues v) := rfl

/-- Adjacency in `S.reducedDigraph I v` splits into base arcs or reduced machine-queue arcs. -/
@[simp, grind =] theorem Schedule.reducedDigraph_adj [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (x y : Bool ⊕ O) :
    (S.reducedDigraph I v).Adj x y ↔
      (baseDigraph I.prec).Adj x y ∨ (machineDigraph (S.removeQueues v)).Adj x y := .rfl

/-- Every arc of `S.reducedDigraph I v` induces a positive-length walk in `S.digraph I` whenever
`S` is queue-consistent. -/
theorem Schedule.IsQueueConsistent.transGen_digraph_of_reducedDigraph_adj
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    (hcons : S.IsQueueConsistent) {v : O} {x y : Bool ⊕ O}
    (hadj : (S.reducedDigraph I v).Adj x y) :
    TransGen (S.digraph I).Adj x y := by
  rw [reducedDigraph_def, solutionDigraph_adj] at hadj
  rcases hadj with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
  · exact .single (Or.inl hbase)
  · rw [removeQueues_def] at hcon
    split_ifs at hcon with hk
    · rcases isConsecutiveIn_erase_of_nodup (hcons.nodup_queues k) hcon with hab | ⟨hav, hvb⟩
      · exact .single ((S.digraph_adj I _ _).mpr (Or.inr ⟨k, a, b, rfl, rfl, hab⟩))
      · exact (TransGen.single ((S.digraph_adj I _ _).mpr
            (Or.inr ⟨k, a, v, rfl, rfl, hav⟩))).tail
          ((S.digraph_adj I _ _).mpr (Or.inr ⟨k, v, b, rfl, rfl, hvb⟩))
    · exact .single ((S.digraph_adj I _ _).mpr (Or.inr ⟨k, a, b, rfl, rfl, hcon⟩))

/-- Removing an operation `v` from a queue-consistent acyclic schedule preserves acyclicity of the
solution digraph. -/
theorem Schedule.isAcyclic_reducedDigraph [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (hacyc : (S.digraph I).IsAcyclic) (v : O) :
    (S.reducedDigraph I v).IsAcyclic := by
  have hlift : ∀ {x y : Bool ⊕ O},
      TransGen (S.reducedDigraph I v).Adj x y → TransGen (S.digraph I).Adj x y := by
    intro x y ht
    induction ht with
    | single hadj => exact hcons.transGen_digraph_of_reducedDigraph_adj hadj
    | tail _ hadj ih => exact ih.trans (hcons.transGen_digraph_of_reducedDigraph_adj hadj)
  exact fun x hxx ↦ hacyc x (hlift hxx)

/-- On a finite nonempty operation type, every vertex `x : Bool ⊕ O` is reachable from
`sourceNode` in `S.reducedDigraph I v` when `I.prec` is acyclic. -/
theorem Schedule.reflTransGen_sourceNode_all_reducedDigraph [Finite O] [Nonempty O]
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} (hprec : I.prec.IsAcyclic)
    (S : Schedule O F) (v : O) (x : Bool ⊕ O) :
    ReflTransGen (S.reducedDigraph I v).Adj sourceNode x :=
  reflTransGen_sourceNode_all_solutionDigraph hprec (S.removeQueues v) x

/-- Reduced vertex weight `w⁻` on `Bool ⊕ O` after removing operation `v`: `0` at `sourceNode`,
`sinkNode`, and `Sum.inr v`, and recalculated at reduced queue positions for all other operations
`i ≠ v`. -/
noncomputable def Schedule.reducedWeight [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) : (Bool ⊕ O) → ℤ
  | Sum.inl _ => 0
  | Sum.inr i =>
    if i = v then 0
    else learningTime I.learningRate (I.procTime i (S.assign i))
      (queuePos (S.removeQueues v (S.assign i)) i)

/-- Definitional unfolding of `Schedule.reducedWeight`. -/
lemma Schedule.reducedWeight_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (x : Bool ⊕ O) :
    S.reducedWeight I v x =
      match x with
      | Sum.inl _ => 0
      | Sum.inr i =>
        if i = v then 0
        else learningTime I.learningRate (I.procTime i (S.assign i))
          (queuePos (S.removeQueues v (S.assign i)) i) := by
  cases x <;> rfl

/-- Dummy endpoints `Sum.inl b` have zero `reducedWeight`. -/
@[simp] theorem Schedule.reducedWeight_inl [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (b : Bool) : S.reducedWeight I v (Sum.inl b) = 0 := rfl

/-- `sourceNode` has zero `reducedWeight`. -/
@[simp] theorem Schedule.reducedWeight_sourceNode [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) : S.reducedWeight I v sourceNode = 0 := rfl

/-- `sinkNode` has zero `reducedWeight`. -/
@[simp] theorem Schedule.reducedWeight_sinkNode [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) : S.reducedWeight I v sinkNode = 0 := rfl

/-- The removed operation `Sum.inr v` has zero `reducedWeight`. -/
@[simp] theorem Schedule.reducedWeight_self [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) : S.reducedWeight I v (Sum.inr v) = 0 := by simp [reducedWeight_def]

/-- For any operation `i ≠ v`, `S.reducedWeight I v (Sum.inr i)` evaluates `learningTime` at the
1-based position of `i` in `S.removeQueues v (S.assign i)`. -/
theorem Schedule.reducedWeight_inr_of_ne [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) {v i : O} (hi : i ≠ v) :
    S.reducedWeight I v (Sum.inr i) =
      learningTime I.learningRate (I.procTime i (S.assign i))
        (queuePos (S.removeQueues v (S.assign i)) i) := by simp [reducedWeight_def, hi]

/-- Nonnegativity of `S.reducedWeight I v x` when assigned processing times are nonnegative. -/
theorem Schedule.reducedWeight_nonneg [DecidableEq O] [DecidableEq F] {I : FJSInstance O F}
    {S : Schedule O F} (hp : ∀ i : O, 0 ≤ I.procTime i (S.assign i)) (v : O) (x : Bool ⊕ O) :
    0 ≤ S.reducedWeight I v x := by
  cases x with
  | inl _ => exact le_rfl
  | inr i =>
    by_cases hiv : i = v
    · subst hiv; simp
    · rw [reducedWeight_inr_of_ne I S hiv]
      exact learningTime_nonneg (hp i) _

/-- On machines other than `S.assign v`, `S.reducedWeight I v` coincides with `S.opWeight I`. -/
theorem Schedule.reducedWeight_eq_opWeight_of_assign_ne [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) {v i : O} (h : S.assign i ≠ S.assign v) :
    S.reducedWeight I v (Sum.inr i) = S.opWeight I i := by
  have hiv : i ≠ v := fun heq ↦ h (heq ▸ rfl)
  rw [reducedWeight_inr_of_ne I S hiv, removeQueues_of_ne S v h, opWeight_def]

/-- For operations preceding `v` on `S.assign v`, `S.reducedWeight I v` coincides with
`S.opWeight I`. -/
theorem Schedule.IsQueueConsistent.reducedWeight_eq_opWeight_of_queuePos_lt
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    (hcons : S.IsQueueConsistent) {v i : O} (hassign : S.assign i = S.assign v)
    (hlt : queuePos (S.queues (S.assign v)) i < queuePos (S.queues (S.assign v)) v) :
    S.reducedWeight I v (Sum.inr i) = S.opWeight I i := by
  have hiv : i ≠ v := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)
  have hv_mem : v ∈ S.queues (S.assign v) := hcons.mem_queues_assign v
  have hi_mem : i ∈ S.queues (S.assign v) := hcons.mem_queues_iff.mpr hassign
  rw [reducedWeight_inr_of_ne I S hiv, hassign, removeQueues_assign,
    queuePos_erase_of_nodup (hcons.nodup_queues _) hv_mem hi_mem hiv, opWeight_def, hassign]
  simp [hlt]

/-- For operations succeeding `v` on `S.assign v`, `S.reducedWeight I v` evaluates `learningTime`
at position `queuePos (S.queues (S.assign v)) i - 1`. -/
theorem Schedule.IsQueueConsistent.reducedWeight_eq_of_queuePos_gt
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    (hcons : S.IsQueueConsistent) {v i : O} (hassign : S.assign i = S.assign v)
    (hgt : queuePos (S.queues (S.assign v)) v < queuePos (S.queues (S.assign v)) i) :
    S.reducedWeight I v (Sum.inr i) =
      learningTime I.learningRate (I.procTime i (S.assign i))
        (queuePos (S.queues (S.assign v)) i - 1) := by
  have hiv : i ≠ v := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hgt)
  have hv_mem : v ∈ S.queues (S.assign v) := hcons.mem_queues_assign v
  have hi_mem : i ∈ S.queues (S.assign v) := hcons.mem_queues_iff.mpr hassign
  rw [reducedWeight_inr_of_ne I S hiv, hassign, removeQueues_assign,
    queuePos_erase_of_nodup (hcons.nodup_queues _) hv_mem hi_mem hiv]
  simp [Nat.not_lt.mpr hgt.le]

/-- Ancestor operation set `R←_v` of operations reaching `v` in `S.reducedDigraph I v`. -/
def Schedule.reachesOp [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F)
    (v : O) : Set O :=
  {u : O | ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr u) (Sum.inr v)}

/-- Definitional unfolding of `Schedule.reachesOp`. -/
lemma Schedule.reachesOp_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) :
    S.reachesOp I v =
      {u : O | ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr u) (Sum.inr v)} := rfl

/-- Membership characterization of `Schedule.reachesOp`. -/
@[simp, grind =] theorem Schedule.mem_reachesOp_iff [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v u : O} :
    u ∈ S.reachesOp I v ↔
      ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr u) (Sum.inr v) := .rfl

/-- Every operation `v` belongs to `S.reachesOp I v`. -/
theorem Schedule.mem_reachesOp_self [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) : v ∈ S.reachesOp I v := .refl

/-- Descendant operation set `R→_v` of operations reachable from `v` in `S.reducedDigraph I v`. -/
def Schedule.reachedFromOp [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) : Set O :=
  {u : O | ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr v) (Sum.inr u)}

/-- Definitional unfolding of `Schedule.reachedFromOp`. -/
lemma Schedule.reachedFromOp_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) :
    S.reachedFromOp I v =
      {u : O | ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr v) (Sum.inr u)} := rfl

/-- Membership characterization of `Schedule.reachedFromOp`. -/
@[simp, grind =] theorem Schedule.mem_reachedFromOp_iff [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v u : O} :
    u ∈ S.reachedFromOp I v ↔
      ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr v) (Sum.inr u) := .rfl

/-- Every operation `v` belongs to `S.reachedFromOp I v`. -/
theorem Schedule.mem_reachedFromOp_self [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) : v ∈ S.reachedFromOp I v := .refl

/-- Depth-first search `dfsReachable` from `Sum.inr v` on `S.reducedDigraph I v` computes
`S.reachedFromOp I v` exactly on operation vertices. -/
theorem Schedule.mem_dfsReachable_reducedDigraph_iff [Fintype O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v u : O) :
    Sum.inr u ∈ dfsReachable (S.reducedDigraph I v) (Sum.inr v) ↔ u ∈ S.reachedFromOp I v :=
  mem_dfsReachable_iff

/-- On a finite nonempty operation type with acyclic `I.prec` and acyclic `S.reducedDigraph I v`,
the first projection of `dfsTopoAndReaches (S.reducedDigraph I v) sourceNode (Sum.inr v)` is a
topological ordering of `S.reducedDigraph I v`. -/
theorem Schedule.isTopologicalOrder_dfsTopoAndReaches_reducedDigraph
    [Fintype O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic) :
    (S.reducedDigraph I v).IsTopologicalOrder
      (dfsTopoAndReaches (S.reducedDigraph I v) sourceNode (Sum.inr v)).1 :=
  isTopologicalOrder_dfsTopoAndReaches hacyc
    (S.reflTransGen_sourceNode_all_reducedDigraph hprec v)

/-- On a finite nonempty operation type with acyclic `I.prec` and acyclic `S.reducedDigraph I v`,
the second projection of `dfsTopoAndReaches (S.reducedDigraph I v) sourceNode (Sum.inr v)` computes
`S.reachesOp I v` exactly on operation vertices. -/
theorem Schedule.mem_dfsTopoAndReaches_reducedDigraph_iff
    [Fintype O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic) (u : O) :
    Sum.inr u ∈ (dfsTopoAndReaches (S.reducedDigraph I v) sourceNode (Sum.inr v)).2 ↔
      u ∈ S.reachesOp I v :=
  mem_dfsTopoAndReaches_iff hacyc (S.reflTransGen_sourceNode_all_reducedDigraph hprec v)
    (Sum.inr u)

/-- Critical walk weight `ξ` from `sourceNode` to `sinkNode` in the reduced digraph
`S.reducedDigraph I v` under `S.reducedWeight I v`. -/
noncomputable def Schedule.reducedCriticalLength [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (v : O)
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic) : ℤ :=
  (S.reducedDigraph I v).criticalWalkWeight hacyc (S.reducedWeight I v)
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec (S.removeQueues v))

/-- Definitional unfolding of `Schedule.reducedCriticalLength`. -/
lemma Schedule.reducedCriticalLength_def [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (hprec : I.prec.IsAcyclic)
    (hacyc : (S.reducedDigraph I v).IsAcyclic) :
    S.reducedCriticalLength I v hprec hacyc =
      (S.reducedDigraph I v).criticalWalkWeight hacyc (S.reducedWeight I v)
        (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec (S.removeQueues v)) := rfl

/-- Coercing `S.reducedCriticalLength I v hprec hacyc` into `WithBot ℤ` recovers
`longestWalkWeight` on `S.reducedDigraph I v`. -/
@[simp] theorem Schedule.coe_reducedCriticalLength [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F) (v : O)
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic) :
    ((S.reducedCriticalLength I v hprec hacyc : ℤ) : WithBot ℤ) =
      (S.reducedDigraph I v).longestWalkWeight hacyc (S.reducedWeight I v) sourceNode sinkNode :=
  Digraph.coe_criticalWalkWeight (S.reducedDigraph I v) hacyc (S.reducedWeight I v) _

/-- Every `sourceNode`-to-`sinkNode` walk in `S.reducedDigraph I v` has reduced vertex weight at
most `S.reducedCriticalLength I v hprec hacyc`. -/
theorem Schedule.walkVertexWeight_le_reducedCriticalLength [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic)
    (p : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode) :
    (S.reducedDigraph I v).walkVertexWeight (S.reducedWeight I v) p ≤
      S.reducedCriticalLength I v hprec hacyc :=
  Digraph.walkVertexWeight_le_criticalWalkWeight hacyc (S.reducedWeight I v) p _

/-- Every acyclic reduced digraph on a finite nonempty operation set admits a critical walk from
`sourceNode` to `sinkNode`. -/
theorem Schedule.exists_isCriticalWalk_reducedDigraph [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic) :
    ∃ p : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode,
      (S.reducedDigraph I v).IsCriticalWalk (S.reducedWeight I v) p :=
  Digraph.exists_isCriticalWalk hacyc (S.reducedWeight I v)
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec (S.removeQueues v))

/-- Nonnegativity of `S.reducedCriticalLength I v hprec hacyc` when assigned processing times are
nonnegative. -/
theorem Schedule.reducedCriticalLength_nonneg [Finite O] [Nonempty O] [DecidableEq O]
    [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic)
    (hp : ∀ i : O, 0 ≤ I.procTime i (S.assign i)) :
    0 ≤ S.reducedCriticalLength I v hprec hacyc := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    (reflTransGen_sourceNode_sinkNode_solutionDigraph hprec (S.removeQueues v))
  exact ((S.reducedDigraph I v).walkVertexWeight_nonneg p
    fun x _ ↦ S.reducedWeight_nonneg hp v x).trans
    (S.walkVertexWeight_le_reducedCriticalLength hprec hacyc p)

/-- **Topological tail-weighted dynamic-programming characterization of `reducedCriticalLength`**:
along any topological ordering `U` of `S.reducedDigraph I v`, the tail-weighted longest-path
relaxation from `sourceNode` evaluated at `sinkNode` equals
`(S.reducedCriticalLength I v hprec hacyc : WithBot ℤ)`. -/
theorem Schedule.topoTailLongestDist_sinkNode_eq_reducedCriticalLength
    [Finite O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O}
    (hprec : I.prec.IsAcyclic) (hacyc : (S.reducedDigraph I v).IsAcyclic)
    {U : List (Bool ⊕ O)} (hU : (S.reducedDigraph I v).IsTopologicalOrder U) :
    (S.reducedDigraph I v).topoTailLongestDist (S.reducedWeight I v) sourceNode U sinkNode =
      ((S.reducedCriticalLength I v hprec hacyc : ℤ) : WithBot ℤ) := by
  rw [S.coe_reducedCriticalLength I v hprec hacyc]
  exact Digraph.topoTailLongestDist_eq_longestWalkWeight hacyc (S.reducedWeight I v) sourceNode hU
    (S.reducedWeight_sinkNode I v)

/-- **End-to-end algorithmic correctness of `RemoveOp` reachability and critical-length stages**:
for a queue-consistent acyclic schedule `S` on a finite nonempty operation set with acyclic
`I.prec`, running `dfsTopoAndReaches` from `sourceNode` to `Sum.inr v`, `dfsReachable` from
`Sum.inr v`, and `topoTailLongestDist` along the resulting topological order computes
`S.reachesOp I v`, `S.reachedFromOp I v`, and `S.reducedCriticalLength` exactly. -/
theorem Schedule.removeOp_algorithms_spec
    [Fintype O] [Nonempty O] [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hprec : I.prec.IsAcyclic)
    (hcons : S.IsQueueConsistent) (hacyc : (S.digraph I).IsAcyclic) (v : O) :
    let hacyc_red := S.isAcyclic_reducedDigraph hcons hacyc v
    let tr := dfsTopoAndReaches (S.reducedDigraph I v) sourceNode (Sum.inr v)
    (S.reducedDigraph I v).IsTopologicalOrder tr.1 ∧
      (∀ u : O, Sum.inr u ∈ tr.2 ↔ u ∈ S.reachesOp I v) ∧
      (∀ u : O, Sum.inr u ∈ dfsReachable (S.reducedDigraph I v) (Sum.inr v) ↔
        u ∈ S.reachedFromOp I v) ∧
      (S.reducedDigraph I v).topoTailLongestDist (S.reducedWeight I v) sourceNode tr.1 sinkNode =
        ((S.reducedCriticalLength I v hprec hacyc_red : ℤ) : WithBot ℤ) := by
  intro hacyc_red tr
  have hU := S.isTopologicalOrder_dfsTopoAndReaches_reducedDigraph hprec hacyc_red
  exact ⟨hU, S.mem_dfsTopoAndReaches_reducedDigraph_iff hprec hacyc_red,
    S.mem_dfsReachable_reducedDigraph_iff I v,
    S.topoTailLongestDist_sinkNode_eq_reducedCriticalLength hprec hacyc_red hU⟩

/-- Position `τ_k` of the last critical operation on machine `k` in `S.removeQueues v k` with
respect to vertex list `P_ops` (`0` if no operation of `S.removeQueues v k` lies in `P_ops`). -/
def Schedule.lastCriticalPos [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (P_ops : List (Bool ⊕ O)) (k : F) : ℕ :=
  (S.removeQueues v k).foldr
    (fun u acc ↦ if acc = 0 then if decide (Sum.inr u ∈ P_ops) then 1 else 0 else acc + 1) 0

/-- Definitional unfolding of `Schedule.lastCriticalPos`. -/
lemma Schedule.lastCriticalPos_def [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (P_ops : List (Bool ⊕ O)) (k : F) :
    S.lastCriticalPos v P_ops k =
      (S.removeQueues v k).foldr
        (fun u acc ↦ if acc = 0 then if decide (Sum.inr u ∈ P_ops) then 1 else 0 else acc + 1)
        0 := rfl

/-- `S.lastCriticalPos v P_ops k` never exceeds `(S.removeQueues v k).length`. -/
theorem Schedule.lastCriticalPos_le_length [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (P_ops : List (Bool ⊕ O)) (k : F) :
    S.lastCriticalPos v P_ops k ≤ (S.removeQueues v k).length := foldr_lastPos_le_length _ _

/-- Exact minimality characterization of `Schedule.lastCriticalPos`: `lastCriticalPos ≤ τ'` holds
iff every 1-based position `ℓ > τ'` in `S.removeQueues v k` is absent from `P_ops`. -/
theorem Schedule.lastCriticalPos_le_iff [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (P_ops : List (Bool ⊕ O)) (k : F) (τ' : ℕ) :
    S.lastCriticalPos v P_ops k ≤ τ' ↔
      ∀ ℓ : ℕ, τ' < ℓ → ∀ (_ : 1 ≤ ℓ) (hℓ : ℓ - 1 < (S.removeQueues v k).length),
        Sum.inr ((S.removeQueues v k)[ℓ - 1]'hℓ) ∉ P_ops := by
  rw [lastCriticalPos_def, foldr_lastPos_le_iff]
  refine ⟨fun h ℓ hlt _ hℓ ↦ ?_, fun h idx hidx hlt ↦ ?_⟩
  · simpa only [decide_eq_false_iff_not] using h (ℓ - 1) hℓ (by omega)
  · simpa only [decide_eq_false_iff_not, Nat.add_sub_cancel] using
      h (idx + 1) hlt (by omega) (by simpa using hidx)

/-- No operation at a 1-based position `ℓ > S.lastCriticalPos v P_ops k` in `S.removeQueues v k`
belongs to `P_ops`. -/
theorem Schedule.not_mem_of_lastCriticalPos_lt [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (P_ops : List (Bool ⊕ O)) (k : F) {ℓ : ℕ}
    (hlt : S.lastCriticalPos v P_ops k < ℓ) (h1 : 1 ≤ ℓ)
    (hℓ : ℓ - 1 < (S.removeQueues v k).length) :
    Sum.inr ((S.removeQueues v k)[ℓ - 1]'hℓ) ∉ P_ops :=
  (S.lastCriticalPos_le_iff v P_ops k _).mp le_rfl ℓ hlt h1 hℓ

/-- Every operation `u ∈ S.removeQueues v k` with `Sum.inr u ∈ P_ops` has 1-based queue position
at most `S.lastCriticalPos v P_ops k`. -/
theorem Schedule.queuePos_le_lastCriticalPos_of_mem [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) {v u : O} {P_ops : List (Bool ⊕ O)} {k : F}
    (hu : u ∈ S.removeQueues v k) (hcrit : Sum.inr u ∈ P_ops) :
    queuePos (S.removeQueues v k) u ≤ S.lastCriticalPos v P_ops k := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 ≤ queuePos (S.removeQueues v k) u := one_le_queuePos _ _
  have hlen : queuePos (S.removeQueues v k) u - 1 < (S.removeQueues v k).length := by
    have := queuePos_le_length_of_mem hu; omega
  have hnot := S.not_mem_of_lastCriticalPos_lt v P_ops k hgt h1 hlen
  rw [getElem_queuePos_sub_one hu] at hnot
  exact hnot hcrit

/-- `S.lastCriticalPos v P_ops k = 0` holds iff no operation in `S.removeQueues v k` lies in
`P_ops`. -/
theorem Schedule.lastCriticalPos_eq_zero_iff [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (P_ops : List (Bool ⊕ O)) (k : F) :
    S.lastCriticalPos v P_ops k = 0 ↔
      ∀ u ∈ S.removeQueues v k, Sum.inr u ∉ P_ops := by
  rw [← Nat.le_zero, lastCriticalPos_le_iff]
  refine ⟨fun h u hu ↦ ?_, fun h ℓ _ _ hℓ ↦ h _ (List.getElem_mem hℓ)⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
  exact h (idx + 1) (by omega) (by omega) (by simpa using hidx)

end OperationRemoval

end Papers.arxiv_2403_16787
