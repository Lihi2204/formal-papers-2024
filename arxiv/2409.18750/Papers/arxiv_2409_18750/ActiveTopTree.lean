module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LowerSpecs

/-!
# Active Non-Isolated Top Tree and `O(1)` Vertex-Set Layer (Sections 3.2 & 4)

This module defines the dynamic-topology layer shared by Theorems 2–3 and Corollary 1 of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`):

## Main definitions

* `doIf`: branch combinator for `StateTransitionSpec.Client Unit` without join-point bloat.
* `vertexSetSpec`, `vertexSetCharge`, `vertexSetSpace`, `vertexSetImpl`: `O(1)` vertex-set
  specification supporting singleton vertex insertion/deletion (`main.tex:476`).
* `activeVerts`, `nonIsolatedRootedForest`, `nonIsolatedForest`: the non-isolated Top Tree
  maintaining only vertices incident to at least one edge so `|V(F_top)| ≤ 2M`
  (`main.tex:473`, footnote 4).
* `topForestLink`, `topForestCut`: `O(log M)` clients maintaining `nonIsolatedForest` across
  link and cut updates.

## Main results

* `activeVerts_card_le_two_mul_nonRoots`: `|activeVerts F| ≤ 2 · |nonRootVerts F|`.
* `depth_nonIsolatedForest`, `rootOf_nonIsolatedForest`, `lca_nonIsolatedForest`: exact agreement
  of depth, roots, and LCA queries with the full forest `F`.
* `topForestLink_spec`, `topForestCut_spec`: `O(log M)` `CostHoare` specifications.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure

/-! ### Boolean Conditional Client Combinator -/

/-- Run `p` when `b = true`, otherwise `pure ()`, avoiding `do`-block join-point generation. -/
@[expose] def doIf {D : StateTransitionSpec.{0, 0, 0}} (b : Bool) (p : D.Client Unit) :
    D.Client Unit :=
  if b then p else pure ()

/-- Sequential `CostHoare` composition for `Unit`-returning clients with explicit budget. -/
theorem costHoare_seq {D : StateTransitionSpec.{0, 0, 0}} {β : Type}
    {charge : D.State → D.Op → ℕ} {pre mid : D.State → Prop} {post : β → D.State → Prop}
    {p : D.Client Unit} {q : D.Client β} {first next budget : D.State → ℕ}
    (hp : D.CostHoare charge pre p (fun _ s => mid s) first)
    (hq : D.CostHoare charge mid q post next)
    (hb : ∀ s, pre s → ∀ s', mid s' → first s + next s' ≤ budget s) :
    D.CostHoare charge pre (p.bind fun _ => q) post budget :=
  hp.bind (fun _ => hq) (fun s hs _ s' hm => hb s hs s' hm)

/-! ### `O(1)` Vertex-Set Specification for Singleton Insertions/Deletions (`main.tex:476`) -/

/-- Operations on the set of allocated vertices `V(F)`. -/
inductive VertexSetOp (V : Type) where
  | add (u : V)
  | del (u : V)
  | mem (u : V)

/-- Result type for each `VertexSetOp V`. -/
abbrev VertexSetOp.Result {V : Type} : VertexSetOp V → Type
  | .add _ => Unit
  | .del _ => Unit
  | .mem _ => Bool

/-- Concrete `O(1)` transition function for `vertexSetSpec V`. -/
@[expose] def vertexSetExecStep {V : Type} [DecidableEq V] (S : Finset V) (o : VertexSetOp V) :
    StepResult (Finset V) ℕ (VertexSetOp.Result o) :=
  match o with
  | .add u => ⟨insert u S, (), 1⟩
  | .del u => ⟨S.erase u, (), 1⟩
  | .mem u => ⟨S, decide (u ∈ S), 1⟩

/-- Pure transition function for `vertexSetSpec V`. -/
@[expose] def vertexSetStep {V : Type} [DecidableEq V] (S : Finset V) (o : VertexSetOp V) :
    Finset V × VertexSetOp.Result o :=
  let r := vertexSetExecStep S o
  (r.state, r.answer)

/-- Precondition for `vertexSetSpec V`. -/
@[expose] def vertexSetValid {V : Type} (S : Finset V) : VertexSetOp V → Prop
  | .add u => u ∉ S
  | .del u => u ∈ S
  | .mem _ => True

/-- `StateTransitionSpec` for the `O(1)` allocated vertex set `V(F)`. -/
abbrev vertexSetSpec (V : Type) [DecidableEq V] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := Finset V) (Op := VertexSetOp V)
    (Result := VertexSetOp.Result) vertexSetStep vertexSetValid

/-- Constant `O(1)` operation charge for `vertexSetSpec V`. -/
@[expose] def vertexSetCharge {V : Type} (_ : Finset V) (_ : VertexSetOp V) : ℕ :=
  1

/-- Linear space measure `|V(F)| = n` for `vertexSetSpec V`. -/
@[expose] def vertexSetSpace {V : Type} (S : Finset V) : ℕ :=
  S.card

theorem vertexSetSpace_eq_card {V : Type} (S : Finset V) : vertexSetSpace S = S.card := rfl

/-- Concrete `Finset V` realization of `vertexSetSpec V`. -/
def vertexSetImpl (V : Type) [DecidableEq V] :
    StateTransitionImpl (vertexSetSpec V) (Execution.ofStep (vertexSetExecStep (V := V))) :=
  StateTransitionImpl.ofStep (D := vertexSetSpec V) Eq vertexSetExecStep fun {_ _} o hr _ => by
    subst hr; exact ⟨rfl, rfl⟩

theorem vertexSetImpl_rep_iff (V : Type) [DecidableEq V] (s c : Finset V) :
    (vertexSetImpl V).rep s c ↔ s = c :=
  Iff.rfl

theorem vertexSetImpl_bound (V : Type) [DecidableEq V] :
    Bound (vertexSetImpl V) id (vertexSetCharge (V := V)) := by
  intro s c o a c' t hr _ he
  subst hr
  cases o <;> cases he <;> exact le_rfl

/-! ### Non-Isolated Active Top Tree `F_top` (`main.tex:473`, footnote 4) -/

section NonIsolatedForest

variable {V : Type} [DecidableEq V]

/-- Non-isolated vertices of `F`: vertices that either have a parent or have a child. -/
@[expose] def activeVerts (F : RootedForest V) : Finset V :=
  F.verts.filter fun v => F.parent v ≠ none ∨ ∃ c ∈ F.verts, F.parent c = some v

theorem mem_activeVerts_iff (F : RootedForest V) (v : V) :
    v ∈ activeVerts F ↔
      v ∈ F.verts ∧ (F.parent v ≠ none ∨ ∃ c ∈ F.verts, F.parent c = some v) := by
  unfold activeVerts; simp

/-- Non-root vertices of `F`. -/
def nonRootVerts (F : RootedForest V) : Finset V :=
  F.verts.filter fun v => F.parent v ≠ none

theorem mem_nonRootVerts_iff (F : RootedForest V) (v : V) :
    v ∈ nonRootVerts F ↔ v ∈ F.verts ∧ F.parent v ≠ none := by
  unfold nonRootVerts; simp

/-- Equivalence between `WithTop.recTopCoe none some` on the minimum of `{b ∈ S | a < b}` and
`finsetStrictSucc S a`. -/
theorem min_filter_lt_eq_finsetStrictSucc {α : Type*} [LinearOrder α] (S : Finset α) (a : α) :
    WithTop.recTopCoe none some (S.filter (fun b => a < b)).min = finsetStrictSucc S a := by
  cases hmin : (S.filter (fun b => a < b)).min with
  | top =>
    simp only [WithTop.recTopCoe_top]; symm; rw [finsetStrictSucc_eq_none_iff]
    intro y hy; by_contra hlt; push Not at hlt
    exact Finset.notMem_empty y
      (by rw [← Finset.min_eq_top.mp hmin]; exact Finset.mem_filter.mpr ⟨hy, hlt⟩)
  | coe m =>
    simp only [WithTop.recTopCoe_coe]; symm; rw [finsetStrictSucc_eq_some_iff]
    have hm := Finset.mem_filter.mp (Finset.mem_of_min hmin)
    exact ⟨hm.1, hm.2, fun y hy hay => Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hy, hay⟩) hmin⟩

/-- Equivalence between `WithTop.recTopCoe none some` on the minimum of `{b ∈ S | a ≤ b}` and
`finsetSucc S a`. -/
theorem min_filter_le_eq_finsetSucc {α : Type*} [LinearOrder α] (S : Finset α) (a : α) :
    WithTop.recTopCoe none some (S.filter (fun b => a ≤ b)).min = finsetSucc S a := by
  cases hmin : (S.filter (fun b => a ≤ b)).min with
  | top =>
    simp only [WithTop.recTopCoe_top]; symm; rw [finsetSucc_eq_none_iff]
    intro y hy; by_contra hle; push Not at hle
    exact Finset.notMem_empty y
      (by rw [← Finset.min_eq_top.mp hmin]; exact Finset.mem_filter.mpr ⟨hy, hle⟩)
  | coe m =>
    simp only [WithTop.recTopCoe_coe]; symm; rw [finsetSucc_eq_some_iff]
    have hm := Finset.mem_filter.mp (Finset.mem_of_min hmin)
    exact ⟨hm.1, hm.2, fun y hy hay => Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hy, hay⟩) hmin⟩

theorem activeVerts_card_le_two_mul_nonRoots (F : RootedForest V) :
    (activeVerts F).card ≤ 2 * (nonRootVerts F).card := by
  have hsub : activeVerts F ⊆
      nonRootVerts F ∪ (nonRootVerts F).biUnion (fun c => (F.parent c).toFinset) := by
    intro v hv
    rw [mem_activeVerts_iff] at hv
    rw [Finset.mem_union]
    rcases hv.2 with hp | ⟨c, hc, hpc⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv.1, hp⟩)
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨hc, by simp [hpc]⟩
      · simp [hpc]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (nonRootVerts F)
    ((nonRootVerts F).biUnion fun c => (F.parent c).toFinset)
  have h3 : ((nonRootVerts F).biUnion fun c => (F.parent c).toFinset).card ≤
      (nonRootVerts F).card := by
    calc ((nonRootVerts F).biUnion fun c => (F.parent c).toFinset).card
        ≤ (nonRootVerts F).sum (fun c => (F.parent c).toFinset.card) := Finset.card_biUnion_le
      _ ≤ (nonRootVerts F).sum (fun _ => 1) := by
          refine Finset.sum_le_sum fun c _ => ?_
          cases F.parent c <;> simp
      _ = (nonRootVerts F).card := by simp
  omega

/-- Rooted subforest on `activeVerts F`, omitting isolated singletons (`main.tex:473 fn. 4`). -/
@[expose] def nonIsolatedRootedForest (F : RootedForest V) : RootedForest V where
  verts := activeVerts F
  parent := F.parent
  parent_of_notMem v hv := by
    cases hp : F.parent v with
    | none => rfl
    | some p =>
      exact (hv ((mem_activeVerts_iff F v).mpr
        ⟨F.mem_of_parent_some hp, Or.inl (by simp [hp])⟩)).elim
  parent_mem {v p} hp :=
    (mem_activeVerts_iff F p).mpr
      ⟨F.parent_mem hp, Or.inr ⟨v, F.mem_of_parent_some hp, hp⟩⟩
  acyclic := F.acyclic

/-- Unit-weighted Top Tree representation of `nonIsolatedRootedForest F`. -/
@[expose] def nonIsolatedForest (F : RootedForest V) : WeightedRootedForest V where
  forest := nonIsolatedRootedForest F
  weight x := if F.parent x = none then 0 else 1
  weight_root x hx := by
    have hx' : F.parent x = none := hx
    simp [hx']

@[simp] theorem nonIsolatedForest_verts (F : RootedForest V) :
    (nonIsolatedForest F).forest.verts = activeVerts F := rfl

@[simp] theorem nonIsolatedForest_parent (F : RootedForest V) (x : V) :
    (nonIsolatedForest F).forest.parent x = F.parent x := rfl

theorem depth_nonIsolatedForest (F : RootedForest V) (x : V) :
    (nonIsolatedForest F).forest.depth x = F.depth x := by
  induction x using F.acyclic.induction with
  | h v ih =>
    cases hp : F.parent v with
    | none =>
      rw [(nonIsolatedForest F).forest.depth_eq_zero_of_parent_none hp,
        F.depth_eq_zero_of_parent_none hp]
    | some p =>
      rw [(nonIsolatedForest F).forest.depth_eq_succ_of_parent_some hp,
        F.depth_eq_succ_of_parent_some hp, ih p hp]

theorem rootOf_nonIsolatedForest (F : RootedForest V) (x : V) :
    (nonIsolatedForest F).forest.rootOf x = F.rootOf x := by
  induction x using F.acyclic.induction with
  | h v ih =>
    cases hp : F.parent v with
    | none =>
      rw [(nonIsolatedForest F).forest.rootOf_of_parent_none hp,
        F.rootOf_of_parent_none hp]
    | some p =>
      rw [(nonIsolatedForest F).forest.rootOf_of_parent_some hp,
        F.rootOf_of_parent_some hp, ih p hp]

theorem isAncestor_nonIsolatedForest_iff (F : RootedForest V) (u v : V) :
    (nonIsolatedForest F).forest.IsAncestor u v ↔ F.IsAncestor u v := by
  constructor
  · intro h
    induction v using F.acyclic.induction generalizing u with
    | h x ih =>
      by_cases hux : u = x
      · subst hux; exact F.isAncestor_refl _
      · obtain ⟨p, hpx, hup⟩ := (nonIsolatedForest F).forest.parent_some_of_isProperAncestor
          ((nonIsolatedForest F).forest.isProperAncestor_iff.mpr ⟨h, hux⟩)
        exact F.isAncestor_trans (ih p hpx u hup) (F.isAncestor_of_parent_some hpx)
  · intro h
    induction v using F.acyclic.induction generalizing u with
    | h x ih =>
      by_cases hux : u = x
      · subst hux; exact (nonIsolatedForest F).forest.isAncestor_refl _
      · obtain ⟨p, hpx, hup⟩ := F.parent_some_of_isProperAncestor
          (F.isProperAncestor_iff.mpr ⟨h, hux⟩)
        exact (nonIsolatedForest F).forest.isAncestor_trans (ih p hpx u hup)
          ((nonIsolatedForest F).forest.isAncestor_of_parent_some hpx)

theorem lca_nonIsolatedForest (F : RootedForest V) (u v : V) :
    (nonIsolatedForest F).forest.lca u v = F.lca u v := by
  cases hl : F.lca u v with
  | none =>
    rw [F.lca_eq_none_iff] at hl
    rw [(nonIsolatedForest F).forest.lca_eq_none_iff, rootOf_nonIsolatedForest,
      rootOf_nonIsolatedForest]
    exact hl
  | some w =>
    rw [F.lca_eq_some_iff] at hl
    rw [(nonIsolatedForest F).forest.lca_eq_some_iff]
    refine ⟨(isAncestor_nonIsolatedForest_iff F w u).mpr hl.1,
      (isAncestor_nonIsolatedForest_iff F w v).mpr hl.2.1, fun z hzu hzv => ?_⟩
    exact (isAncestor_nonIsolatedForest_iff F z w).mpr
      (hl.2.2 z ((isAncestor_nonIsolatedForest_iff F z u).mp hzu)
        ((isAncestor_nonIsolatedForest_iff F z v).mp hzv))

theorem nonIsolatedForest_addSingleton (F : RootedForest V) (u : V) (hnot : u ∉ F.verts) :
    nonIsolatedForest (F.addSingleton u) = nonIsolatedForest F := by
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · ext x
      simp only [nonIsolatedForest_verts, mem_activeVerts_iff, RootedForest.verts_addSingleton,
        RootedForest.parent_addSingleton, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hcond⟩
        · rcases hcond with hp | ⟨c, hc, hpc⟩
          · exact (hp (F.parent_of_notMem x hnot)).elim
          · exact (hnot (F.parent_mem hpc)).elim
        · refine ⟨hx, ?_⟩
          rcases hcond with hp | ⟨c, rfl | hc, hpc⟩
          · exact Or.inl hp
          · exact (by simp [F.parent_of_notMem c hnot] at hpc)
          · exact Or.inr ⟨c, hc, hpc⟩
      · rintro ⟨hx, hp | ⟨c, hc, hpc⟩⟩
        · exact ⟨Or.inr hx, Or.inl hp⟩
        · exact ⟨Or.inr hx, Or.inr ⟨c, Or.inr hc, hpc⟩⟩
    · funext x; rw [nonIsolatedForest_parent, nonIsolatedForest_parent,
        RootedForest.parent_addSingleton]
  · funext x
    unfold nonIsolatedForest
    simp only [RootedForest.parent_addSingleton]

theorem nonIsolatedForest_delSingleton (F : RootedForest V) (u : V)
    (hroot : F.parent u = none) (hleaf : ∀ x, F.parent x ≠ some u) :
    nonIsolatedForest (F.delSingleton u hleaf) = nonIsolatedForest F := by
  have hpar : ∀ x, (F.delSingleton u hleaf).parent x = F.parent x := by
    intro x; rw [F.parent_delSingleton]; by_cases h : x = u <;> simp [h, hroot]
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · ext x
      simp only [nonIsolatedForest_verts, mem_activeVerts_iff, RootedForest.verts_delSingleton,
        hpar, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, hp | ⟨c, hc, hpc⟩⟩
        · exact ⟨hx, Or.inl hp⟩
        · exact ⟨hx, Or.inr ⟨c, hc.2, hpc⟩⟩
      · rintro ⟨hx, hp | ⟨c, hc, hpc⟩⟩
        · refine ⟨⟨fun h => hp (h ▸ hroot), hx⟩, Or.inl hp⟩
        · refine ⟨⟨fun h => hleaf c (h ▸ hpc), hx⟩,
            Or.inr ⟨c, ⟨(fun h => by rw [h, hroot] at hpc; cases hpc), hc⟩, hpc⟩⟩
    · funext x; exact hpar x
  · funext x; unfold nonIsolatedForest; dsimp only; rw [hpar]

/-- Maintain `nonIsolatedForest` across `link u v`: insert `u` and/or `v` into `F_top` if
currently isolated, then link `u` to `v` with unit weight (`main.tex:473 fn. 4`). -/
noncomputable def topForestLink (u v : V) : (dwfSpec V).Client Unit := do
  let hu ← (dwfSpec V).call (.hasVert u)
  doIf (!hu) ((dwfSpec V).call (.addSingleton u))
  let hv ← (dwfSpec V).call (.hasVert v)
  doIf (!hv) ((dwfSpec V).call (.addSingleton v))
  (dwfSpec V).call (.link u v 1)

theorem topForestLink_spec (F : RootedForest V) {u v : V}
    (hu : u ∈ F.verts) (hv : v ∈ F.verts) (hroot : F.parent u = none)
    (hdiff : F.rootOf u ≠ F.rootOf v) :
    StateTransitionSpec.CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest F)
      (topForestLink u v)
      (fun _ W' => W' = nonIsolatedForest (F.link u v hu hv hroot hdiff))
      (fun _ => 5 * logBound ((activeVerts F).card + 2)) := by
  refine costHoare_of_pointwise fun W₀ hW₀ => ?_
  subst hW₀
  let W0 := nonIsolatedForest F
  let huB := decide (u ∈ activeVerts F)
  let W1 := if !huB then W0.addSingleton u else W0
  let hvB := decide (v ∈ W1.forest.verts)
  let W2 := if !hvB then W1.addSingleton v else W1
  have hW1_verts : W1.forest.verts = insert u (activeVerts F) := by
    dsimp only [W1, huB, W0]
    by_cases h : u ∈ activeVerts F <;> simp [h]
  have hW1_par : ∀ x, W1.forest.parent x = F.parent x := by
    intro x; dsimp only [W1, W0]; split_ifs <;> simp
  have hW1_wt : ∀ x, W1.weight x = W0.weight x := by
    intro x; dsimp only [W1, W0]; split_ifs <;> simp
  have hW2_verts : W2.forest.verts = insert v (insert u (activeVerts F)) := by
    dsimp only [W2, hvB]
    by_cases h : v ∈ W1.forest.verts
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hW1_verts] at h ⊢
      exact (Finset.insert_eq_of_mem h).symm
    · have hhv : v ∉ insert u (activeVerts F) := hW1_verts ▸ h
      simp [hW1_verts, hhv]
  have hW2_par : ∀ x, W2.forest.parent x = F.parent x := by
    intro x; dsimp only [W2]; split_ifs <;> simp [hW1_par]
  have hW2_wt : ∀ x, W2.weight x = W0.weight x := by
    intro x; dsimp only [W2]; split_ifs <;> simp [hW1_wt]
  have hW2_rootOf : ∀ x, W2.forest.rootOf x = F.rootOf x := by
    intro x
    induction x using F.acyclic.induction with
    | h y ih =>
      cases hp : F.parent y with
      | none =>
        rw [W2.forest.rootOf_of_parent_none (by rw [hW2_par, hp]), F.rootOf_of_parent_none hp]
      | some p =>
        rw [W2.forest.rootOf_of_parent_some (by rw [hW2_par, hp]), F.rootOf_of_parent_some hp,
          ih p hp]
  have hcard0 : W0.forest.verts.card ≤ (activeVerts F).card + 2 := by
    dsimp only [W0]; rw [nonIsolatedForest_verts]; omega
  have hcard1 : W1.forest.verts.card ≤ (activeVerts F).card + 2 := by
    rw [hW1_verts]; have := Finset.card_insert_le u (activeVerts F); omega
  have hcard2 : W2.forest.verts.card ≤ (activeVerts F).card + 2 := by
    rw [hW2_verts]
    have := Finset.card_insert_le v (insert u (activeVerts F))
    have := Finset.card_insert_le u (activeVerts F)
    omega
  have hcall : ∀ (op : DynamicWeightedForestOp V) (P : WeightedRootedForest V → Prop)
      (Q : op.Result → WeightedRootedForest V → Prop) (B : WeightedRootedForest V → ℕ),
      (∀ W, P W → dwfValid W op ∧ Q (dwfStep W op).2 (dwfStep W op).1 ∧ dwfCharge W op ≤ B W) →
      StateTransitionSpec.CostHoare (dwfCharge (K := V)) P ((dwfSpec V).call op) Q B :=
    fun op P Q B h =>
      (StateTransitionSpec.CostHoare.call_ofFn (D := dwfSpec V) (charge := dwfCharge (K := V))
        op (fun W hP => ⟨(h W hP).1, (h W hP).2.1⟩)).consequence
        (fun _ hP => hP) (fun _ _ hq => hq) (fun W hP => (h W hP).2.2)
  have hs1 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = W0)
      ((dwfSpec V).call (.hasVert u)) (fun a W => a = huB ∧ W = W0)
      (fun _ => logBound ((activeVerts F).card + 2)) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨trivial, ⟨rfl, rfl⟩, logBound_mono hcard0⟩
  have hs2 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = W0)
      (doIf (!huB) ((dwfSpec V).call (.addSingleton u))) (fun _ W => W = W1)
      (fun _ => logBound ((activeVerts F).card + 2)) := by
    unfold doIf; dsimp only [W1]
    by_cases hb : (!huB) = true
    · simp only [hb, ↓reduceIte]
      have hnot : u ∉ W0.forest.verts := by simpa [huB, W0] using hb
      exact hcall _ _ _ _ fun W hW => by subst hW; exact ⟨hnot, rfl, logBound_mono hcard0⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  have hs3 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = W1)
      ((dwfSpec V).call (.hasVert v)) (fun a W => a = hvB ∧ W = W1)
      (fun _ => logBound ((activeVerts F).card + 2)) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨trivial, ⟨rfl, rfl⟩, logBound_mono hcard1⟩
  have hs4 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = W1)
      (doIf (!hvB) ((dwfSpec V).call (.addSingleton v))) (fun _ W => W = W2)
      (fun _ => logBound ((activeVerts F).card + 2)) := by
    unfold doIf; dsimp only [W2]
    by_cases hb : (!hvB) = true
    · simp only [hb, ↓reduceIte]
      have hnot : v ∉ W1.forest.verts := by simpa [hvB] using hb
      exact hcall _ _ _ _ fun W hW => by subst hW; exact ⟨hnot, rfl, logBound_mono hcard1⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  have hs5 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = W2)
      ((dwfSpec V).call (.link u v 1))
      (fun _ W => W = nonIsolatedForest (F.link u v hu hv hroot hdiff))
      (fun _ => logBound ((activeVerts F).card + 2)) :=
    hcall _ _ _ _ fun W hW => by
      subst hW
      have hu2 : u ∈ W2.forest.verts := by
        rw [hW2_verts]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
      have hv2 : v ∈ W2.forest.verts := by rw [hW2_verts]; exact Finset.mem_insert_self v _
      have hr2 : W2.forest.parent u = none := by rw [hW2_par, hroot]
      have hd2 : W2.forest.rootOf u ≠ W2.forest.rootOf v := by
        rw [hW2_rootOf, hW2_rootOf]; exact hdiff
      obtain ⟨hlv, hlp, hlw⟩ := W2.link_of_valid (w := 1) hu2 hv2 hr2 hd2
      refine ⟨⟨hu2, hv2, hr2, hd2⟩, ?_, logBound_mono hcard2⟩
      simp only [dwfStep_link]
      apply WeightedRootedForest.ext
      · apply RootedForest.ext
        · rw [hlv, hW2_verts, nonIsolatedForest_verts]
          ext x
          simp only [Finset.mem_insert, mem_activeVerts_iff, RootedForest.verts_link,
            RootedForest.parent_link]
          constructor
          · rintro (rfl | rfl | ⟨hx, hcond⟩)
            · exact ⟨hv, Or.inr ⟨u, hu, by simp⟩⟩
            · exact ⟨hu, Or.inl (by simp)⟩
            · refine ⟨hx, ?_⟩
              by_cases hxu : x = u
              · subst hxu; exact Or.inl (by simp)
              · rcases hcond with hp | ⟨c, hc, hpc⟩
                · exact Or.inl (by simp [hxu, hp])
                · have hcu : c ≠ u := fun h => by rw [h, hroot] at hpc; cases hpc
                  exact Or.inr ⟨c, hc, by simp [hcu, hpc]⟩
          · rintro ⟨hx, hp | ⟨c, hc, hpc⟩⟩
            · by_cases hxu : x = u
              · exact Or.inr (Or.inl hxu)
              · exact Or.inr (Or.inr ⟨hx, Or.inl (by simpa [hxu] using hp)⟩)
            · by_cases hcu : c = u
              · subst hcu; simp only [↓reduceIte, Option.some.injEq] at hpc
                exact Or.inl hpc.symm
              · exact Or.inr (Or.inr ⟨hx, Or.inr ⟨c, hc, by simpa [hcu] using hpc⟩⟩)
        · funext x
          rw [hlp x, nonIsolatedForest_parent, RootedForest.parent_link, hW2_par]
      · funext x
        rw [hlw x]
        change (if x = u then 1 else W2.weight x) =
          if (F.link u v hu hv hroot hdiff).parent x = none then 0 else 1
        rw [RootedForest.parent_link, hW2_wt]
        by_cases hxu : x = u <;> simp [hxu, W0, nonIsolatedForest]
  unfold topForestLink
  refine costHoare_bind_val hs1 (next := fun _ => 4 * logBound ((activeVerts F).card + 2))
    ?_ (fun _ _ _ _ => by omega)
  refine costHoare_seq hs2 (next := fun _ => 3 * logBound ((activeVerts F).card + 2))
    ?_ (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs3 (next := fun _ => 2 * logBound ((activeVerts F).card + 2))
    ?_ (fun _ _ _ _ => by omega)
  exact costHoare_seq hs4 hs5 (fun _ _ _ _ => by omega)

/-- Maintain `nonIsolatedForest` across `cut u`: cut `u`, then remove `u` and/or its former
parent `v` from `F_top` if they become isolated singletons (`main.tex:473 fn. 4`). -/
noncomputable def topForestCut (u : V) : (dwfSpec V).Client Unit := do
  let vp ← (dwfSpec V).call (.parent u)
  (dwfSpec V).call (.cut u)
  let lu ← (dwfSpec V).call (.isLeaf u)
  doIf lu ((dwfSpec V).call (.delSingleton u))
  doOpt vp fun v => do
    let pv ← (dwfSpec V).call (.parent v)
    let lv ← (dwfSpec V).call (.isLeaf v)
    doIf (pv.isNone && lv) ((dwfSpec V).call (.delSingleton v))

private noncomputable def tfcW1 (F : RootedForest V) (u : V) : WeightedRootedForest V :=
  (nonIsolatedForest F).cut u

private noncomputable def tfcLuB (F : RootedForest V) (u : V) : Bool :=
  decide (∀ y ∈ (tfcW1 F u).forest.verts, (tfcW1 F u).forest.parent y ≠ some u)

private noncomputable def tfcW2 (F : RootedForest V) (u : V) : WeightedRootedForest V :=
  if tfcLuB F u then (tfcW1 F u).delSingleton u else tfcW1 F u

private noncomputable def tfcPvOpt (F : RootedForest V) (u v : V) : Option V :=
  (tfcW2 F u).forest.parent v

private noncomputable def tfcLvB (F : RootedForest V) (u v : V) : Bool :=
  decide (∀ y ∈ (tfcW2 F u).forest.verts, (tfcW2 F u).forest.parent y ≠ some v)

private noncomputable def tfcW3 (F : RootedForest V) (u v : V) : WeightedRootedForest V :=
  if (tfcPvOpt F u v).isNone && tfcLvB F u v then (tfcW2 F u).delSingleton v else tfcW2 F u

/-- Pure state-transition correctness helper for `topForestCut`. -/
private theorem topForestCut_state_eq (F : RootedForest V) {u v : V} (hp : F.parent u = some v) :
    tfcW3 F u v = nonIsolatedForest (F.cut u) ∧
    (tfcLuB F u = true →
      u ∈ (tfcW1 F u).forest.verts ∧ (tfcW1 F u).forest.parent u = none ∧
        ∀ y, (tfcW1 F u).forest.parent y ≠ some u) ∧
    (((tfcPvOpt F u v).isNone && tfcLvB F u v) = true →
      v ∈ (tfcW2 F u).forest.verts ∧ (tfcW2 F u).forest.parent v = none ∧
        ∀ y, (tfcW2 F u).forest.parent y ≠ some v) ∧
    (tfcW1 F u).forest.verts.card ≤ (activeVerts F).card ∧
    (tfcW2 F u).forest.verts.card ≤ (activeVerts F).card := by
  have huv : u ≠ v := fun h => by
    have := F.depth_lt_of_parent_some hp; rw [h] at this; omega
  have hu_act : u ∈ activeVerts F :=
    (mem_activeVerts_iff F u).mpr ⟨F.mem_of_parent_some hp, Or.inl (by simp [hp])⟩
  have hv_act : v ∈ activeVerts F :=
    (mem_activeVerts_iff F v).mpr ⟨F.parent_mem hp, Or.inr ⟨u, F.mem_of_parent_some hp, hp⟩⟩
  have hW1_verts : (tfcW1 F u).forest.verts = activeVerts F := by simp [tfcW1]
  have hW1_par : ∀ x, (tfcW1 F u).forest.parent x = (F.cut u).parent x := by
    intro x; simp [tfcW1, RootedForest.parent_cut]
  have hW1_wt : ∀ x, (tfcW1 F u).weight x = if (F.cut u).parent x = none then 0 else 1 := by
    intro x; unfold tfcW1
    rw [WeightedRootedForest.cut_weight, RootedForest.parent_cut]
    by_cases hxu : x = u <;> simp [hxu, nonIsolatedForest]
  have hlu_iff : tfcLuB F u = true ↔ ∀ y, (tfcW1 F u).forest.parent y ≠ some u := by
    unfold tfcLuB; simp only [decide_eq_true_eq]
    exact ⟨fun h y hy => h y ((tfcW1 F u).forest.mem_of_parent_some hy) hy, fun h y _ => h y⟩
  have hW2_del_valid : tfcLuB F u = true →
      u ∈ (tfcW1 F u).forest.verts ∧ (tfcW1 F u).forest.parent u = none ∧
        ∀ y, (tfcW1 F u).forest.parent y ≠ some u := fun h =>
    ⟨by rw [hW1_verts]; exact hu_act, by rw [hW1_par]; simp, hlu_iff.mp h⟩
  have hW2_verts : (tfcW2 F u).forest.verts =
      if tfcLuB F u then (activeVerts F).erase u else activeVerts F := by
    unfold tfcW2
    by_cases h : tfcLuB F u = true
    · obtain ⟨_, _, h3⟩ := hW2_del_valid h
      obtain ⟨hdv, _, _⟩ := (tfcW1 F u).delSingleton_of_leaf h3
      simp only [h, ↓reduceIte, hdv, hW1_verts]
    · simp [h, hW1_verts]
  have hW2_par : ∀ x, (tfcW2 F u).forest.parent x = (F.cut u).parent x := by
    intro x; unfold tfcW2
    by_cases h : tfcLuB F u = true
    · obtain ⟨_, _, h3⟩ := hW2_del_valid h
      obtain ⟨_, hdp, _⟩ := (tfcW1 F u).delSingleton_of_leaf h3
      simp only [h, ↓reduceIte, hdp x, hW1_par, RootedForest.parent_cut]
      by_cases hxu : x = u <;> simp [hxu]
    · simp [h, hW1_par]
  have hW2_wt : ∀ x, (tfcW2 F u).weight x = if (F.cut u).parent x = none then 0 else 1 := by
    intro x; unfold tfcW2
    by_cases h : tfcLuB F u = true
    · obtain ⟨_, _, h3⟩ := hW2_del_valid h
      obtain ⟨_, _, hdw⟩ := (tfcW1 F u).delSingleton_of_leaf h3
      simp only [h, ↓reduceIte, hdw x, hW1_wt, RootedForest.parent_cut]
      by_cases hxu : x = u <;> simp [hxu]
    · simp [h, hW1_wt]
  have hv_W2 : v ∈ (tfcW2 F u).forest.verts := by
    rw [hW2_verts]; split_ifs
    · exact Finset.mem_erase.mpr ⟨huv.symm, hv_act⟩
    · exact hv_act
  have hlv_iff : tfcLvB F u v = true ↔ ∀ y, (tfcW2 F u).forest.parent y ≠ some v := by
    unfold tfcLvB; simp only [decide_eq_true_eq]
    exact ⟨fun h y hy => h y ((tfcW2 F u).forest.mem_of_parent_some hy) hy, fun h y _ => h y⟩
  have hW3_del_valid : ((tfcPvOpt F u v).isNone && tfcLvB F u v) = true →
      v ∈ (tfcW2 F u).forest.verts ∧ (tfcW2 F u).forest.parent v = none ∧
        ∀ y, (tfcW2 F u).forest.parent y ≠ some v := by
    intro h
    rw [Bool.and_eq_true] at h
    exact ⟨hv_W2, Option.isNone_iff_eq_none.mp h.1, hlv_iff.mp h.2⟩
  have hcard1 : (tfcW1 F u).forest.verts.card ≤ (activeVerts F).card := by rw [hW1_verts]
  have hcard2 : (tfcW2 F u).forest.verts.card ≤ (activeVerts F).card := by
    rw [hW2_verts]; split_ifs
    · exact Finset.card_erase_le
    · exact le_rfl
  refine ⟨?_, hW2_del_valid, hW3_del_valid, hcard1, hcard2⟩
  have hW3_par : ∀ x, (tfcW3 F u v).forest.parent x = (F.cut u).parent x := by
    intro x; unfold tfcW3
    by_cases h : ((tfcPvOpt F u v).isNone && tfcLvB F u v) = true
    · obtain ⟨_, h2, h3⟩ := hW3_del_valid h
      obtain ⟨_, hdp, _⟩ := (tfcW2 F u).delSingleton_of_leaf h3
      simp only [h, ↓reduceIte, hdp x, hW2_par]
      by_cases hxv : x = v
      · subst hxv; simp only [↓reduceIte]; rw [← hW2_par]; exact h2.symm
      · simp [hxv]
    · simp [h, hW2_par]
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · ext x
      have hW3_verts : x ∈ (tfcW3 F u v).forest.verts ↔
          x ∈ activeVerts F ∧ (x ≠ u ∨ ¬tfcLuB F u = true) ∧
            (x ≠ v ∨ ¬((tfcPvOpt F u v).isNone && tfcLvB F u v) = true) := by
        unfold tfcW3
        by_cases h3 : ((tfcPvOpt F u v).isNone && tfcLvB F u v) = true
        · obtain ⟨_, _, h3v⟩ := hW3_del_valid h3
          obtain ⟨hdv, _, _⟩ := (tfcW2 F u).delSingleton_of_leaf h3v
          simp only [h3, ↓reduceIte, hdv, Finset.mem_erase, hW2_verts, not_true_eq_false,
            or_false]
          by_cases h2u : tfcLuB F u = true
          · simp only [h2u, ↓reduceIte, Finset.mem_erase, not_true_eq_false, or_false]
            exact ⟨fun ⟨hv, hu, ha⟩ => ⟨ha, hu, hv⟩, fun ⟨ha, hu, hv⟩ => ⟨hv, hu, ha⟩⟩
          · simp only [h2u, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, or_true, true_and]
            exact and_comm
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, hW2_verts, not_false_eq_true, or_true,
            and_true]
          by_cases h2u : tfcLuB F u = true
          · simp only [h2u, ↓reduceIte, Finset.mem_erase, not_true_eq_false, or_false]
            exact and_comm
          · simp [h2u]
      rw [hW3_verts, nonIsolatedForest_verts, mem_activeVerts_iff (F.cut u), RootedForest.verts_cut]
      constructor
      · rintro ⟨hx, hxu, hxv⟩
        rw [mem_activeVerts_iff] at hx
        refine ⟨hx.1, ?_⟩
        by_cases hequ : x = u
        · subst x
          have hnotlu : ¬tfcLuB F u = true := hxu.resolve_left (not_not.mpr rfl)
          rw [hlu_iff] at hnotlu; push Not at hnotlu
          rcases hnotlu with ⟨c, hpc⟩
          rw [hW1_par] at hpc
          exact Or.inr ⟨c, RootedForest.verts_cut F u ▸ (F.cut u).mem_of_parent_some hpc, hpc⟩
        · by_cases heqv : x = v
          · subst x
            have hnot3 : ¬((tfcPvOpt F u v).isNone && tfcLvB F u v) = true :=
              hxv.resolve_left (not_not.mpr rfl)
            by_cases hpv : (F.cut u).parent v = none
            · have hpv' : (tfcPvOpt F u v).isNone = true := by
                unfold tfcPvOpt; rw [hW2_par, hpv]; rfl
              have hnotlv : ¬tfcLvB F u v = true := fun hl => hnot3 (by simp [hpv', hl])
              rw [hlv_iff] at hnotlv; push Not at hnotlv
              rcases hnotlv with ⟨c, hpc⟩
              rw [hW2_par] at hpc
              exact Or.inr ⟨c, RootedForest.verts_cut F u ▸ (F.cut u).mem_of_parent_some hpc, hpc⟩
            · exact Or.inl hpv
          · rcases hx.2 with hpx | ⟨c, hc, hpc⟩
            · exact Or.inl (by rw [RootedForest.parent_cut]; simpa [hequ] using hpx)
            · have hcu : c ≠ u := fun h => by
                rw [h, hp, Option.some.injEq] at hpc; exact heqv hpc.symm
              exact Or.inr ⟨c, hc, by rw [RootedForest.parent_cut]; simpa [hcu] using hpc⟩
      · rintro ⟨hx, hpx | ⟨c, hc, hpc⟩⟩
        · have hxu : x ≠ u := fun h => by rw [h, RootedForest.parent_cut] at hpx; simp at hpx
          have hpxF : F.parent x ≠ none := by
            rw [RootedForest.parent_cut] at hpx; simpa [hxu] using hpx
          refine ⟨(mem_activeVerts_iff F x).mpr ⟨hx, Or.inl hpxF⟩, Or.inl hxu, ?_⟩
          by_cases hxv : x = v
          · subst x; right; intro h3
            have hnone := (hW3_del_valid h3).2.1
            rw [hW2_par] at hnone; exact hpx hnone
          · exact Or.inl hxv
        · have hcu : c ≠ u := fun h => by rw [h, RootedForest.parent_cut] at hpc; simp at hpc
          have hpcF : F.parent c = some x := by
            rw [RootedForest.parent_cut] at hpc; simpa [hcu] using hpc
          refine ⟨(mem_activeVerts_iff F x).mpr ⟨hx, Or.inr ⟨c, hc, hpcF⟩⟩, ?_, ?_⟩
          · by_cases hxu : x = u
            · subst x; right; intro hlu
              exact (hlu_iff.mp hlu) c (by rw [hW1_par]; exact hpc)
            · exact Or.inl hxu
          · by_cases hxv : x = v
            · subst x; right; intro h3
              exact (hW3_del_valid h3).2.2 c (by rw [hW2_par]; exact hpc)
            · exact Or.inl hxv
    · funext x; exact hW3_par x
  · funext x
    unfold tfcW3
    by_cases h : ((tfcPvOpt F u v).isNone && tfcLvB F u v) = true
    · obtain ⟨_, h2, h3⟩ := hW3_del_valid h
      obtain ⟨_, _, hdw⟩ := (tfcW2 F u).delSingleton_of_leaf h3
      simp only [h, ↓reduceIte, hdw x]
      change (if x = v then 0 else (tfcW2 F u).weight x) =
        if (F.cut u).parent x = none then 0 else 1
      rw [hW2_wt]
      by_cases hxv : x = v
      · subst x; rw [← hW2_par]; simp [h2]
      · simp [hxv]
    · simp [h, hW2_wt, nonIsolatedForest]

theorem topForestCut_spec (F : RootedForest V) {u v : V} (hp : F.parent u = some v) :
    StateTransitionSpec.CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest F)
      (topForestCut u)
      (fun _ W' => W' = nonIsolatedForest (F.cut u))
      (fun _ => 7 * logBound (activeVerts F).card) := by
  have hu_act : u ∈ activeVerts F :=
    (mem_activeVerts_iff F u).mpr ⟨F.mem_of_parent_some hp, Or.inl (by simp [hp])⟩
  obtain ⟨hW3_eq, hW2_del_valid, hW3_del_valid, hcard1, hcard2⟩ := topForestCut_state_eq F hp
  refine costHoare_of_pointwise fun W₀ hW₀ => ?_
  subst hW₀
  have hcall : ∀ (op : DynamicWeightedForestOp V) (P : WeightedRootedForest V → Prop)
      (Q : op.Result → WeightedRootedForest V → Prop) (B : WeightedRootedForest V → ℕ),
      (∀ W, P W → dwfValid W op ∧ Q (dwfStep W op).2 (dwfStep W op).1 ∧ dwfCharge W op ≤ B W) →
      StateTransitionSpec.CostHoare (dwfCharge (K := V)) P ((dwfSpec V).call op) Q B :=
    fun op P Q B h =>
      (StateTransitionSpec.CostHoare.call_ofFn (D := dwfSpec V) (charge := dwfCharge (K := V))
        op (fun W hP => ⟨(h W hP).1, (h W hP).2.1⟩)).consequence
        (fun _ hP => hP) (fun _ _ hq => hq) (fun W hP => (h W hP).2.2)
  have hs1 : StateTransitionSpec.CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest F)
      ((dwfSpec V).call (.parent u)) (fun a W => a = some v ∧ W = nonIsolatedForest F)
      (fun _ => logBound (activeVerts F).card) :=
    hcall _ _ _ _ fun W hW => by
      subst hW; exact ⟨trivial, ⟨by simpa [dwfStep_parent] using hp, rfl⟩, le_rfl⟩
  have hs2 : StateTransitionSpec.CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest F)
      ((dwfSpec V).call (.cut u)) (fun _ W => W = tfcW1 F u)
      (fun _ => logBound (activeVerts F).card) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨hu_act, rfl, le_rfl⟩
  have hs3 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = tfcW1 F u)
      ((dwfSpec V).call (.isLeaf u)) (fun a W => a = tfcLuB F u ∧ W = tfcW1 F u)
      (fun _ => logBound (activeVerts F).card) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨trivial, ⟨rfl, rfl⟩, logBound_mono hcard1⟩
  have hs4 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = tfcW1 F u)
      (doIf (tfcLuB F u) ((dwfSpec V).call (.delSingleton u))) (fun _ W => W = tfcW2 F u)
      (fun _ => logBound (activeVerts F).card) := by
    unfold doIf tfcW2
    by_cases h : tfcLuB F u = true
    · simp only [h, ↓reduceIte]
      exact hcall _ _ _ _ fun W hW => by
        subst hW; exact ⟨hW2_del_valid h, rfl, logBound_mono hcard1⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  have hs5 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = tfcW2 F u)
      ((dwfSpec V).call (.parent v)) (fun a W => a = tfcPvOpt F u v ∧ W = tfcW2 F u)
      (fun _ => logBound (activeVerts F).card) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨trivial, ⟨rfl, rfl⟩, logBound_mono hcard2⟩
  have hs6 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = tfcW2 F u)
      ((dwfSpec V).call (.isLeaf v)) (fun a W => a = tfcLvB F u v ∧ W = tfcW2 F u)
      (fun _ => logBound (activeVerts F).card) :=
    hcall _ _ _ _ fun W hW => by subst hW; exact ⟨trivial, ⟨rfl, rfl⟩, logBound_mono hcard2⟩
  have hs7 : StateTransitionSpec.CostHoare (dwfCharge (K := V)) (fun W => W = tfcW2 F u)
      (doIf ((tfcPvOpt F u v).isNone && tfcLvB F u v) ((dwfSpec V).call (.delSingleton v)))
      (fun _ W => W = nonIsolatedForest (F.cut u))
      (fun _ => logBound (activeVerts F).card) := by
    unfold doIf; rw [← hW3_eq]; unfold tfcW3
    by_cases h : ((tfcPvOpt F u v).isNone && tfcLvB F u v) = true
    · simp only [h, ↓reduceIte]
      exact hcall _ _ _ _ fun W hW => by
        subst hW; exact ⟨hW3_del_valid h, rfl, logBound_mono hcard2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  unfold topForestCut
  refine costHoare_bind_val hs1 (next := fun _ => 6 * logBound (activeVerts F).card)
    ?_ (fun _ _ _ _ => by omega)
  refine costHoare_seq hs2 (next := fun _ => 5 * logBound (activeVerts F).card)
    ?_ (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs3 (next := fun _ => 4 * logBound (activeVerts F).card)
    ?_ (fun _ _ _ _ => by omega)
  refine costHoare_seq hs4 (next := fun _ => 3 * logBound (activeVerts F).card)
    ?_ (fun _ _ _ _ => by omega)
  rw [doOpt_some]
  refine costHoare_bind_val hs5 (next := fun _ => 2 * logBound (activeVerts F).card)
    ?_ (fun _ _ _ _ => by omega)
  exact costHoare_bind_val hs6 hs7 (fun _ _ _ _ => by omega)

end NonIsolatedForest

end Papers.arxiv_2409_18750
