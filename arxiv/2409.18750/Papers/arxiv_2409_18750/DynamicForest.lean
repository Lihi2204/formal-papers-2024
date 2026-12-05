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

public import Papers.arxiv_2409_18750.DynamicForestUpdates

/-!
# Fully Dynamic Temporal Forest Data Structure (Section 3, Theorem 2)

This module formalizes **Theorem 2 (`\label{thm:fully_dynamic_forest}`, `main.tex:294-296`)** of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`).

A dynamic latency-free temporal forest `F` (satisfying `|λ(e)| ≥ 1` on every edge) is maintained
via an `O(1)` allocated vertex set `V(F)`, the non-isolated Top Tree `F_top` (`|V(F_top)| ≤ 2M`,
`main.tex:473 fn. 4`), and two symmetric single-copy structures for `F` and `-F`.

## Main definitions

* `DynamicForestOp`, `dynamicForestSpec`, `dynamicForestLowerSpec`, `dynamicForestLowerCharge`,
  `dynamicForestUpperCharge`, `dynamicForestSpace`.
* `dynamicForestRefinement`: verified `Cslib.DataStructure.Refinement`.
* `buildDynamicForest`, `buildDynamicForestCost`: explicit construction with linear space
  `O(n + M)` and cost `O(n + M log L + M log B_max) ≤ O(n + M log M)` (`O(n + M log L)` when
  `B_max ≤ L`).

## Main results

* `dynamicForest_chargeBound`: worst-case `O(log M)` updates and reachability queries, and
  `O(log L · log M)` EA and LD queries via `Module.ChargeBound`.
* `buildDynamicForest_spec`: initial representation, linear space, and build-cost verification.
* `thm_fully_dynamic_forest`: full Theorem 2 package
  including realized `Cslib.DataStructure.Bound`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section DynamicForestMain

variable {V : Type} [LinearOrder V]

/-- Operations of the fully dynamic temporal forest specification (`main.tex:294-296`). -/
inductive DynamicForestOp (V : Type) where
  | eaQuery (u v : V) (t : ExtInt)
  | ldQuery (u v : V) (t : ExtInt)
  | reachQuery (u v : V) (t_d t_a : ExtInt)
  | addSingleton (u : V)
  | delSingleton (u : V)
  | addLabel (u : V) (ℓ : ℤ)
  | delLabel (u : V) (ℓ : ℤ)
  | link (u v : V) (ℓ : ℤ)
  | cut (u : V)

/-- Result type for each `DynamicForestOp V`. -/
abbrev DynamicForestOp.Result {V : Type} : DynamicForestOp V → Type
  | .eaQuery _ _ _ => ExtInt
  | .ldQuery _ _ _ => ExtInt
  | .reachQuery _ _ _ _ => Bool
  | .addSingleton _ => Unit
  | .delSingleton _ => Unit
  | .addLabel _ _ => Unit
  | .delLabel _ _ => Unit
  | .link _ _ _ => Unit
  | .cut _ => Unit

/-- Pure abstract transition function for `dynamicForestSpec V`. -/
noncomputable def dynamicForestStep (S : DynamicTemporalForestState V) :
    (o : DynamicForestOp V) → DynamicTemporalForestState V × o.Result
  | .eaQuery u v t => (S, EA S.F u v t)
  | .ldQuery u v t => (S, LD S.F u v t)
  | .reachQuery u v t_d t_a =>
    (S, @decide (TemporalReachable S.F u v t_d t_a) (Classical.propDecidable _))
  | .addSingleton u => (S.addSingleton u, ())
  | .delSingleton u => (S.delSingleton u, ())
  | .addLabel u ℓ => (S.addLabel u ℓ, ())
  | .delLabel u ℓ => (S.delLabel u ℓ, ())
  | .link u v ℓ => (S.link u v ℓ, ())
  | .cut u => (S.cut u, ())

/-- Admissibility precondition for `dynamicForestSpec V` (`main.tex:150-158, 294-296, 478-484`). -/
@[expose] def dynamicForestValid (S : DynamicTemporalForestState V) : DynamicForestOp V → Prop
  | .eaQuery _ _ _ => True
  | .ldQuery _ _ _ => True
  | .reachQuery _ _ _ _ => True
  | .addSingleton u => u ∉ S.F.forest.verts
  | .delSingleton u =>
    u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧ ∀ x, S.F.forest.parent x ≠ some u
  | .addLabel u ℓ => S.F.forest.parent u ≠ none ∧ ℓ ∉ S.F.labels u
  | .delLabel u ℓ =>
    S.F.forest.parent u ≠ none ∧ ℓ ∈ S.F.labels u ∧ ((S.F.labels u).erase ℓ).Nonempty
  | .link u v _ =>
    u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧
      S.F.forest.parent u = none ∧ S.F.forest.rootOf u ≠ S.F.forest.rootOf v
  | .cut u => S.F.forest.parent u ≠ none ∧ (S.F.labels u).card = 1

end DynamicForestMain

/-- Abstract `StateTransitionSpec` for Theorem 2. -/
noncomputable abbrev dynamicForestSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := DynamicTemporalForestState V) (Op := DynamicForestOp V)
    (Result := DynamicForestOp.Result) dynamicForestStep dynamicForestValid

/-- Lower specification: `((V_set, F_top), (copy_F, copy_negF))`. -/
noncomputable abbrev dynamicForestLowerSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  product (product (vertexSetSpec V) (dwfSpec V))
    (product (dynCopyLowerSpec V) (dynCopyLowerSpec V))

/-- Lower charge for the fully dynamic temporal forest data structure. -/
@[expose] noncomputable def dynamicForestLowerCharge (V : Type) [LinearOrder V] :
    (dynamicForestLowerSpec V).State → (dynamicForestLowerSpec V).Op → ℕ :=
  productCharge (productCharge (vertexSetCharge (V := V)) (dwfCharge (K := V)))
    (productCharge (dynCopyCharge V) (dynCopyCharge V))

/-- Concrete lower implementation via `productImpl`. -/
noncomputable def dynamicForestLowerImpl (V : Type) [LinearOrder V] :=
  productImpl (productImpl (vertexSetImpl V) (dwfSemanticImpl V))
    (productImpl (dynCopyImpl V) (dynCopyImpl V))

theorem dynamicForestLowerImpl_bound (V : Type) [LinearOrder V] :
    Bound (dynamicForestLowerImpl V) id (dynamicForestLowerCharge V) :=
  productBound (productBound (vertexSetImpl_bound V) (dwfSemanticImpl_bound V))
    (productBound (dynCopyImpl_bound V) (dynCopyImpl_bound V))

/-- Linear space measure `|V| + |V(F_top)| + space(copy_F) + space(copy_negF) ≤ n + 8 * M`. -/
@[expose] def dynamicForestSpace (V : Type) [LinearOrder V]
    (e : (dynamicForestLowerSpec V).State) : ℕ :=
  vertexSetSpace e.1.1 + dwfSpace e.1.2 + dynCopySpace V e.2.1 + dynCopySpace V e.2.2

section DynamicForestMain

variable {V : Type} [LinearOrder V]

/-- Worst-case upper operation charge for Theorem 2:
- EA and LD queries: `25 * logBound L * logBound M = O(log L · log M)`
- Reachability queries: `15 * logBound M = O(log M)`
- Updates (`addSingleton`, `delSingleton`, `addLabel`, `delLabel`, `link`, `cut`):
  `135 * logBound M = O(log M)`. -/
@[expose] def dynamicForestUpperCharge (S : DynamicTemporalForestState V) :
    DynamicForestOp V → ℕ
  | .eaQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .ldQuery _ _ _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels
  | .reachQuery _ _ _ _ => 15 * logBound S.totalLabels
  | .addSingleton _ => 1
  | .delSingleton _ => 1
  | .addLabel _ _ => 135 * logBound S.totalLabels
  | .delLabel _ _ => 135 * logBound S.totalLabels
  | .link _ _ _ => 135 * logBound S.totalLabels
  | .cut _ => 135 * logBound S.totalLabels

/-! ### Component Lifters & Coupling Invariant -/

private noncomputable def dfLiftV {α : Type} (p : (vertexSetSpec V).Client α) :
    (dynamicForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inl (Sum.inl o)) (fun _ => rfl) p

private noncomputable def dfLiftTop {α : Type} (p : (dwfSpec V).Client α) :
    (dynamicForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inl (Sum.inr o)) (fun _ => rfl) p

private noncomputable def dfLiftC1 {α : Type} (p : (dynCopyLowerSpec V).Client α) :
    (dynamicForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inr (Sum.inl o)) (fun _ => rfl) p

private noncomputable def dfLiftC2 {α : Type} (p : (dynCopyLowerSpec V).Client α) :
    (dynamicForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inr (Sum.inr o)) (fun _ => rfl) p

/-- Abstract state extraction from `((V_set, F_top), (copy_F, copy_negF))`. -/
noncomputable def dynamicForestAbs (e : (dynamicForestLowerSpec V).State) :
    DynamicTemporalForestState V :=
  @dite _ (∀ v p, e.1.2.forest.parent v = some p →
      v ∈ e.1.1 ∧ p ∈ e.1.1 ∧ (e.2.1.2.1.setAt v).Nonempty) (Classical.propDecidable _)
    (fun h =>
      { F :=
          { forest :=
              { verts := e.1.1
                parent := e.1.2.forest.parent
                parent_of_notMem := fun v hv => by
                  cases hp : e.1.2.forest.parent v with
                  | none => rfl
                  | some p => exact (hv (h v p hp).1).elim
                parent_mem := fun hp => (h _ _ hp).2.1
                acyclic := e.1.2.forest.acyclic }
            labels := fun v => if e.1.2.forest.parent v ≠ none then e.2.1.2.1.setAt v else ∅
            labels_empty_of_root := fun v hv => by dsimp only at hv; simp [hv] }
        edges_nonempty := fun v p hp => by dsimp only at hp; simp [hp, (h v p hp).2.2] })
    (fun _ => DynamicTemporalForestState.empty)

/-- Joint coupling invariant for a dynamic temporal forest state `S`. -/
def dynamicForestCoupled (S : DynamicTemporalForestState V)
    (e : (dynamicForestLowerSpec V).State) : Prop :=
  e.1.1 = S.F.forest.verts ∧
  e.1.2 = nonIsolatedForest S.F.forest ∧
  dynCopyInv S.F e.2.1 ∧
  dynCopyInv S.F.neg e.2.2

/-- Lower-state invariant for `dynamicForestRefinement`. -/
def dynamicForestInv (e : (dynamicForestLowerSpec V).State) : Prop :=
  dynamicForestCoupled (dynamicForestAbs e) e

private theorem df_dite_true_eq {α : Sort*} {p : Prop} {inst : Decidable p} {t : p → α} {e : ¬p → α}
    (h : p) : (@dite α p inst t e) = t h := by
  split
  · rfl
  · rename_i hn; exact (hn h).elim

private theorem dynamicForestAbs_of_coupled {S : DynamicTemporalForestState V}
    {e : (dynamicForestLowerSpec V).State} (hc : dynamicForestCoupled S e) :
    dynamicForestAbs e = S := by
  obtain ⟨hV, hTop, hC1, _⟩ := hc
  have hcond : ∀ v p, e.1.2.forest.parent v = some p →
      v ∈ e.1.1 ∧ p ∈ e.1.1 ∧ (e.2.1.2.1.setAt v).Nonempty := by
    intro v p hp
    rw [hTop, nonIsolatedForest_parent] at hp
    rw [hV, hC1.2.1 v]
    exact ⟨S.F.forest.mem_of_parent_some hp, S.F.forest.parent_mem hp, S.edges_nonempty v p hp⟩
  unfold dynamicForestAbs
  classical
  rw [df_dite_true_eq hcond]
  apply DynamicTemporalForestState.ext
  apply TemporalForest.ext
  · apply RootedForest.ext
    · exact hV
    · funext v; dsimp only; rw [hTop, nonIsolatedForest_parent]
  · funext v
    dsimp only
    rw [hTop, nonIsolatedForest_parent, hC1.2.1 v]
    cases hp : S.F.forest.parent v with
    | none => simp [S.F.labels_empty_of_root v hp]
    | some p => simp

private theorem dynamicForestSpace_le_of_coupled {S : DynamicTemporalForestState V}
    {e : (dynamicForestLowerSpec V).State} (hc : dynamicForestCoupled S e) :
    dynamicForestSpace V e ≤ S.F.forest.verts.card + 8 * S.totalLabels := by
  obtain ⟨hV, hTop, hC1, hC2⟩ := hc
  unfold dynamicForestSpace
  rw [vertexSetSpace_eq_card, dwfSpace_eq_card]
  have h1 : e.1.2.forest.verts.card ≤ 2 * S.F.totalLabels := by
    rw [hTop, nonIsolatedForest_verts]; exact S.activeVerts_card_le_two_mul_totalLabels
  have h2 := dynCopySpace_le hC1
  have h3 := dynCopySpace_le hC2
  have hM : S.F.neg.totalLabels = S.F.totalLabels := S.totalLabels_neg
  rw [DynamicTemporalForestState.totalLabels_eq, hV]
  omega

/-! ### Helper Clients for General Queries and Updates -/

/-- General EA query client parameterized over lifted upward-EA and negated upward-LD
procedures (`main.tex:465`), reused for both `eaQuery` and `ldQuery`. -/
private noncomputable def dfComputeEA
    (upEA : V → ℕ → ExtInt → (dynamicForestLowerSpec V).Client ExtInt)
    (upLDNeg : V → ℕ → ExtInt → (dynamicForestLowerSpec V).Client ExtInt)
    (u v : V) (t : ExtInt) : (dynamicForestLowerSpec V).Client ExtInt :=
  if u = v then pure t
  else
    (dfLiftTop ((dwfSpec V).call (.lca u v))).bind fun wOpt =>
      match wOpt with
      | none => pure ⊤
      | some w =>
        (dfLiftTop ((dwfSpec V).call (.depth w))).bind fun dw =>
          (if u = w then pure t
           else do
             let du ← dfLiftTop ((dwfSpec V).call (.depth u))
             upEA u (du - dw - 1) t).bind fun t₁ =>
            if w = v then pure t₁
            else do
              let dv ← dfLiftTop ((dwfSpec V).call (.depth v))
              let ld ← upLDNeg v (dv - dw - 1) (negExtInt t₁)
              pure (negExtInt ld)

/-- General reachability query client (`main.tex:469`, with infinite-endpoint guards). -/
private noncomputable def dfReachQuery (u v : V) (t_d t_a : ExtInt) :
    (dynamicForestLowerSpec V).Client Bool :=
  if u = v then pure (decide (t_d ≤ t_a))
  else
    (dfLiftTop ((dwfSpec V).call (.lca u v))).bind fun wOpt =>
      match wOpt with
      | none => pure false
      | some w =>
        (dfLiftTop ((dwfSpec V).call (.depth w))).bind fun dw =>
          (if u = w then pure t_d
           else do
             let du ← dfLiftTop ((dwfSpec V).call (.depth u))
             dfLiftC1 (dynCopyUpwardEA u (du - dw - 1) t_d)).bind fun ea =>
            (if w = v then pure t_a
             else do
               let dv ← dfLiftTop ((dwfSpec V).call (.depth v))
               let eaNeg ← dfLiftC2 (dynCopyUpwardEA v (dv - dw - 1) (negExtInt t_a))
               pure (negExtInt eaNeg)).bind fun ld =>
              pure (decide (ea ≤ ld ∧ ea ≠ ⊤ ∧ ld ≠ ⊥))

end DynamicForestMain

/-- Methods implementing `dynamicForestSpec V` on `dynamicForestLowerSpec V`. -/
noncomputable def dynamicForestMethods (V : Type) [LinearOrder V] :
    Methods (dynamicForestSpec V) (dynamicForestLowerSpec V)
  | .eaQuery u v t =>
    dfComputeEA (fun a k s => dfLiftC1 (dynCopyUpwardEA a k s))
      (fun a k s => dfLiftC2 (dynCopyUpwardLD a k s)) u v t
  | .ldQuery u v t =>
    (dfComputeEA (fun a k s => dfLiftC2 (dynCopyUpwardEA a k s))
      (fun a k s => dfLiftC1 (dynCopyUpwardLD a k s)) v u (negExtInt t)).bind fun ea =>
      pure (negExtInt ea)
  | .reachQuery u v t_d t_a => dfReachQuery u v t_d t_a
  | .addSingleton u => dfLiftV ((vertexSetSpec V).call (.add u))
  | .delSingleton u => dfLiftV ((vertexSetSpec V).call (.del u))
  | .addLabel u ℓ => do
    let vOpt ← dfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← dfLiftTop ((dwfSpec V).call (.parent v))
      dfLiftC1 (dynCopyInsertNode u v gv ℓ)
      dfLiftC2 (dynCopyInsertNode u v gv (-ℓ))
  | .delLabel u ℓ => do
    let vOpt ← dfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← dfLiftTop ((dwfSpec V).call (.parent v))
      dfLiftC1 (dynCopyRemoveNode u v (some v) gv ℓ)
      dfLiftC2 (dynCopyRemoveNode u v (some v) gv (-ℓ))
  | .link u v ℓ => do
    let gv ← dfLiftTop ((dwfSpec V).call (.parent v))
    dfLiftTop (topForestLink u v)
    dfLiftC1 (dynCopyInsertNode u v gv ℓ)
    dfLiftC2 (dynCopyInsertNode u v gv (-ℓ))
  | .cut u => do
    let vOpt ← dfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← dfLiftTop ((dwfSpec V).call (.parent v))
      dfLiftTop (topForestCut u)
      dfLiftC1 (dynCopyCut u v gv)
      dfLiftC2 (dynCopyCut u v gv)

section DynamicForestMain

variable {V : Type} [LinearOrder V]

/-! ### Lifted `CostHoare` Rules & Mathematical Auxiliaries -/

private theorem dfLift_costHoare {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    {fD : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn fD]
    {cD : D.State → D.Op → ℕ}
    {proj : (dynamicForestLowerSpec V).State → D.State}
    {upd : (dynamicForestLowerSpec V).State → D.State → (dynamicForestLowerSpec V).State}
    {inj : D.Op → (dynamicForestLowerSpec V).Op}
    (hres : ∀ o, (dynamicForestLowerSpec V).Result (inj o) = D.Result o)
    (hstepS : ∀ e o, ((dynamicForestLowerSpec V).stepFn e (inj o)).1 = upd e (fD (proj e) o).1)
    (hstepR : ∀ e o, hres o ▸ ((dynamicForestLowerSpec V).stepFn e (inj o)).2 = (fD (proj e) o).2)
    (hval : ∀ e o, (dynamicForestLowerSpec V).valid e (inj o) ↔ D.valid (proj e) o)
    (hcharge : ∀ e o, dynamicForestLowerCharge V e (inj o) = cD (proj e) o)
    (hproj_upd : ∀ e d, proj (upd e d) = d)
    (hupd_upd : ∀ e d₁ d₂, upd (upd e d₁) d₂ = upd e d₂)
    (hupd_proj : ∀ e, upd e (proj e) = e)
    {pre : D.State → Prop} {post : α → D.State → Prop} {bud : D.State → ℕ} {p : D.Client α}
    (H : D.CostHoare cD pre p post bud)
    (frame : (dynamicForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (upd e d)) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (fun e => pre (proj e) ∧ frame e)
      (liftClient inj hres p)
      (fun a e' => post a (proj e') ∧ frame e')
      (fun e => bud (proj e)) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hcall := fun e hp => liftClient_costHoare (E := dynamicForestLowerSpec V)
    (proj := proj) (upd := upd) (inj := inj) (hres := hres) (cE := dynamicForestLowerCharge V)
    hstepS hstepR hval hcharge hproj_upd hupd_upd hupd_proj H e hp
  refine ⟨fun e ⟨hp, hf⟩ => ?_, fun e ⟨hp, _⟩ => (hcall e hp).2.2.2⟩
  obtain ⟨hv, hpost, hst, _⟩ := hcall e hp
  exact ⟨hv, by rw [hst, hproj_upd]; exact ⟨hpost, hframe e _ hf⟩⟩

private theorem dfLiftV_costHoare {α : Type} {pre : (vertexSetSpec V).State → Prop}
    {post : α → (vertexSetSpec V).State → Prop} {bud : (vertexSetSpec V).State → ℕ}
    {p : (vertexSetSpec V).Client α}
    (H : (vertexSetSpec V).CostHoare (vertexSetCharge (V := V)) pre p post bud)
    (frame : (dynamicForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame ((d, e.1.2), e.2)) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (fun e => pre e.1.1 ∧ frame e)
      (dfLiftV p)
      (fun a e' => post a e'.1.1 ∧ frame e')
      (fun e => bud e.1.1) :=
  dfLift_costHoare (proj := fun e => e.1.1) (upd := fun e d => ((d, e.1.2), e.2))
    (inj := fun o => Sum.inl (Sum.inl o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

private theorem dfLiftTop_costHoare {α : Type} {pre : (dwfSpec V).State → Prop}
    {post : α → (dwfSpec V).State → Prop} {bud : (dwfSpec V).State → ℕ}
    {p : (dwfSpec V).Client α}
    (H : (dwfSpec V).CostHoare (dwfCharge (K := V)) pre p post bud)
    (frame : (dynamicForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame ((e.1.1, d), e.2)) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (fun e => pre e.1.2 ∧ frame e)
      (dfLiftTop p)
      (fun a e' => post a e'.1.2 ∧ frame e')
      (fun e => bud e.1.2) :=
  dfLift_costHoare (proj := fun e => e.1.2) (upd := fun e d => ((e.1.1, d), e.2))
    (inj := fun o => Sum.inl (Sum.inr o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

private theorem dfLiftC1_costHoare {α : Type} {pre : (dynCopyLowerSpec V).State → Prop}
    {post : α → (dynCopyLowerSpec V).State → Prop} {bud : (dynCopyLowerSpec V).State → ℕ}
    {p : (dynCopyLowerSpec V).Client α}
    (H : (dynCopyLowerSpec V).CostHoare (dynCopyCharge V) pre p post bud)
    (frame : (dynamicForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (e.1, (d, e.2.2))) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (fun e => pre e.2.1 ∧ frame e)
      (dfLiftC1 p)
      (fun a e' => post a e'.2.1 ∧ frame e')
      (fun e => bud e.2.1) :=
  dfLift_costHoare (proj := fun e => e.2.1) (upd := fun e d => (e.1, (d, e.2.2)))
    (inj := fun o => Sum.inr (Sum.inl o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

private theorem dfLiftC2_costHoare {α : Type} {pre : (dynCopyLowerSpec V).State → Prop}
    {post : α → (dynCopyLowerSpec V).State → Prop} {bud : (dynCopyLowerSpec V).State → ℕ}
    {p : (dynCopyLowerSpec V).Client α}
    (H : (dynCopyLowerSpec V).CostHoare (dynCopyCharge V) pre p post bud)
    (frame : (dynamicForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (e.1, (e.2.1, d))) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (fun e => pre e.2.2 ∧ frame e)
      (dfLiftC2 p)
      (fun a e' => post a e'.2.2 ∧ frame e')
      (fun e => bud e.2.2) :=
  dfLift_costHoare (proj := fun e => e.2.2) (upd := fun e d => (e.1, (e.2.1, d)))
    (inj := fun o => Sum.inr (Sum.inr o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

private theorem temporalForest_neg_neg (F : TemporalForest V) : F.neg.neg = F := by
  ext v z
  · rfl
  · rfl
  · simp

private theorem EA_eq_top_of_lca_none (F : TemporalForest V) {u v : V} (hne : u ≠ v)
    (hl : F.forest.lca u v = none) (t : ExtInt) : EA F u v t = ⊤ := by
  rw [EA_eq_latEA_toLatency, latEA_eq_top_iff F.toLatency hne t]
  intro π
  have hr : F.forest.rootOf u = F.forest.rootOf v :=
    F.forest.reachable_iff_rootOf_eq.mp ⟨π.walk⟩
  exact ((F.forest.lca_eq_none_iff.mp hl) hr).elim

private theorem logBound_two_mul_add_two_le (n : ℕ) : logBound (2 * n + 2) ≤ 3 * logBound n := by
  have h1 := logBound_two_mul_le (n + 1)
  have h2 := logBound_add_one_le n
  have h3 := one_le_logBound n
  have h4 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [h4]; omega

private theorem dfTop_read_costHoare (S : DynamicTemporalForestState V)
    (op : DynamicWeightedForestOp V)
    (hread : ∀ W, W = nonIsolatedForest S.F.forest → dwfValid W op ∧ (dwfStep W op).1 = W)
    (a₀ : op.Result) (ha : (dwfStep (nonIsolatedForest S.F.forest) op).2 = a₀) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (dynamicForestCoupled S)
      (dfLiftTop ((dwfSpec V).call op))
      (fun a e' => a = a₀ ∧ dynamicForestCoupled S e')
      (fun _ => 2 * logBound S.totalLabels) := by
  have hinner : StateTransitionSpec.CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest S.F.forest)
      ((dwfSpec V).call op)
      (fun a W => a = a₀ ∧ W = nonIsolatedForest S.F.forest)
      (fun _ => 2 * logBound S.totalLabels) :=
    (StateTransitionSpec.CostHoare.call_ofFn (D := dwfSpec V) (charge := dwfCharge (K := V)) op
      fun W hW => by
        subst hW
        exact ⟨(hread _ rfl).1, ha, (hread _ rfl).2⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun W hW => by
        subst hW
        rw [dwfCharge_eq_logBound, nonIsolatedForest_verts]
        have h1 := logBound_mono S.activeVerts_card_le_two_mul_totalLabels
        have h2 := logBound_two_mul_le S.totalLabels
        have h3 := one_le_logBound S.totalLabels
        omega
  refine (dfLiftTop_costHoare hinner
    (fun e => e.1.1 = S.F.forest.verts ∧ dynCopyInv S.F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
    (fun _ _ h => h)).consequence
    (fun e ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
    (fun a e' ⟨⟨ha', h2⟩, h1, h3, h4⟩ => ⟨ha', h1, h2, h3, h4⟩)
    (fun _ _ => le_rfl)

/-- Unified `O(log L · log M)` `CostHoare` proof for `dfComputeEA` on either `S` or `S.neg`. -/
private theorem dfComputeEA_spec (S : DynamicTemporalForestState V) (F : TemporalForest V)
    (hF_for : F.forest = S.F.forest)
    (upEA : V → ℕ → ExtInt → (dynamicForestLowerSpec V).Client ExtInt)
    (upLDNeg : V → ℕ → ExtInt → (dynamicForestLowerSpec V).Client ExtInt)
    (hupEA : ∀ a b t, F.forest.IsProperAncestor b a →
      StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (dynamicForestCoupled S)
        (upEA a (F.forest.depth a - F.forest.depth b - 1) t)
        (fun r e' => r = EA F a b t ∧ dynamicForestCoupled S e')
        (fun _ => 3 * logBound S.totalLabels))
    (hupLD : ∀ a b t, F.forest.IsProperAncestor b a →
      StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (dynamicForestCoupled S)
        (upLDNeg a (F.forest.depth a - F.forest.depth b - 1) t)
        (fun r e' => r = LD F.neg a b t ∧ dynamicForestCoupled S e')
        (fun _ => 12 * logBound S.maxEdgeLabels * logBound S.totalLabels))
    (u v : V) (t : ExtInt) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (dynamicForestCoupled S)
      (dfComputeEA upEA upLDNeg u v t)
      (fun r e' => r = EA F u v t ∧ dynamicForestCoupled S e')
      (fun _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels) := by
  unfold dfComputeEA
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    exact (StateTransitionSpec.CostHoare.pure t fun _ h => ⟨(EA_self F u t).symm, h⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  · simp only [huv, ↓reduceIte]
    let wOpt := F.forest.lca u v
    have hlca_step : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (dynamicForestCoupled S)
        (dfLiftTop ((dwfSpec V).call (.lca u v)))
        (fun r e' => r = wOpt ∧ dynamicForestCoupled S e')
        (fun _ => 2 * logBound S.totalLabels) :=
      dfTop_read_costHoare S (.lca u v) (fun _ _ => ⟨trivial, rfl⟩) wOpt
        (by rw [dwfStep_lca]; dsimp only [wOpt]; rw [lca_nonIsolatedForest, hF_for])
    refine costHoare_bind_val hlca_step
      (next := fun _ => 23 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
      (fun _ _ _ _ => by
        have h1L := one_le_logBound S.maxEdgeLabels
        have hle_M : logBound S.totalLabels ≤ logBound S.maxEdgeLabels * logBound S.totalLabels :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h25 : 25 * logBound S.maxEdgeLabels * logBound S.totalLabels =
            25 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
        have h23 : 23 * logBound S.maxEdgeLabels * logBound S.totalLabels =
            23 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
        omega)
    cases hw : wOpt with
    | none =>
      exact (StateTransitionSpec.CostHoare.pure ⊤ fun _ h =>
        ⟨(EA_eq_top_of_lca_none F huv hw t).symm, h⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some w =>
      obtain ⟨hwu, hwv, _⟩ := F.forest.lca_eq_some_iff.mp hw
      have hr : F.forest.rootOf u = F.forest.rootOf v :=
        (F.forest.rootOf_eq_of_isAncestor hwu).symm.trans (F.forest.rootOf_eq_of_isAncestor hwv)
      have hw_mem : w ∈ (F.forest.pathBetween hr).support :=
        F.forest.lca_mem_pathBetween_support hw hr
      have hsplit : EA F u v t = EA F w v (EA F u w t) := EA_split F hr hw_mem t
      let dwVal := F.forest.depth w
      have hdw : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (dfLiftTop ((dwfSpec V).call (.depth w)))
          (fun r e' => r = dwVal ∧ dynamicForestCoupled S e')
          (fun _ => 2 * logBound S.totalLabels) :=
        dfTop_read_costHoare S (.depth w) (fun _ _ => ⟨trivial, rfl⟩) dwVal
          (by rw [dwfStep_depth]; dsimp only [dwVal]; rw [depth_nonIsolatedForest, hF_for])
      refine costHoare_bind_val hdw
        (next := fun _ => 7 * logBound S.totalLabels +
          12 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_ (fun _ _ _ _ => by
          have h1L := one_le_logBound S.maxEdgeLabels
          have hle_M : logBound S.totalLabels ≤ logBound S.maxEdgeLabels * logBound S.totalLabels :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hmul : 23 * logBound S.maxEdgeLabels * logBound S.totalLabels =
              23 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
          have hmul12 : 12 * logBound S.maxEdgeLabels * logBound S.totalLabels =
              12 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
          omega)
      have ht1 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (if u = w then pure t
           else do
             let du ← dfLiftTop ((dwfSpec V).call (.depth u))
             upEA u (du - dwVal - 1) t)
          (fun r e' => r = EA F u w t ∧ dynamicForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t fun _ h =>
            ⟨(EA_self F u t).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [huw, ↓reduceIte]
          have hanc_uw : F.forest.IsProperAncestor w u :=
            F.forest.isProperAncestor_iff.mpr ⟨hwu, Ne.symm huw⟩
          have hdu : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
              (dynamicForestCoupled S)
              (dfLiftTop ((dwfSpec V).call (.depth u)))
              (fun r e' => r = F.forest.depth u ∧ dynamicForestCoupled S e')
              (fun _ => 2 * logBound S.totalLabels) :=
            dfTop_read_costHoare S (.depth u) (fun _ _ => ⟨trivial, rfl⟩) (F.forest.depth u)
              (by rw [dwfStep_depth]; rw [depth_nonIsolatedForest, hF_for])
          exact costHoare_bind_val hdu (hupEA u w t hanc_uw) (fun _ _ _ _ => by omega)
      refine costHoare_bind_val ht1
        (next := fun _ => 2 * logBound S.totalLabels +
          12 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_ (fun _ _ _ _ => by omega)
      by_cases hwv_eq : w = v
      · subst hwv_eq; simp only [↓reduceIte]
        refine (StateTransitionSpec.CostHoare.pure (EA F u w t) fun _ h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        exact ⟨by rw [hsplit, EA_self], h⟩
      · simp only [hwv_eq, ↓reduceIte]
        have hanc_wv : F.forest.IsProperAncestor w v :=
          F.forest.isProperAncestor_iff.mpr ⟨hwv, hwv_eq⟩
        have hdv : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
            (dynamicForestCoupled S)
            (dfLiftTop ((dwfSpec V).call (.depth v)))
            (fun r e' => r = F.forest.depth v ∧ dynamicForestCoupled S e')
            (fun _ => 2 * logBound S.totalLabels) :=
          dfTop_read_costHoare S (.depth v) (fun _ _ => ⟨trivial, rfl⟩) (F.forest.depth v)
            (by rw [dwfStep_depth]; rw [depth_nonIsolatedForest, hF_for])
        have hneg_eq : negExtInt (LD F.neg v w (negExtInt (EA F u w t))) = EA F u v t := by
          rw [hsplit, lemma_LD_eq_minusEA F.neg v w (negExtInt (EA F u w t)),
            temporalForest_neg_neg, negExtInt_negExtInt, negExtInt_negExtInt]
        refine costHoare_bind_val hdv
          (next := fun _ => 12 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
          (fun _ _ _ _ => by omega)
        refine costHoare_bind_val (hupLD v w (negExtInt (EA F u w t)) hanc_wv)
          (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
        exact StateTransitionSpec.CostHoare.pure _ fun _ h => ⟨hneg_eq, h⟩

private theorem dfReachQuery_spec (S : DynamicTemporalForestState V) (u v : V)
    (t_d t_a : ExtInt) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (dynamicForestCoupled S)
      (dfReachQuery u v t_d t_a)
      (fun r e' =>
        r = @decide (TemporalReachable S.F u v t_d t_a) (Classical.propDecidable _) ∧
        dynamicForestCoupled S e')
      (fun _ => 15 * logBound S.totalLabels) := by
  unfold dfReachQuery
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]
    refine (StateTransitionSpec.CostHoare.pure _ fun _ h => ⟨?_, h⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    exact Bool.eq_iff_iff.mpr (by
      simp [temporalReachable_iff_toLatency, latencyTemporalReachable_iff])
  · simp only [huv, ↓reduceIte]
    let wOpt := S.F.forest.lca u v
    have hlca_step := dfTop_read_costHoare S (.lca u v) (fun _ _ => ⟨trivial, rfl⟩) wOpt
      (by rw [dwfStep_lca]; dsimp only [wOpt]; rw [lca_nonIsolatedForest])
    refine costHoare_bind_val hlca_step (next := fun _ => 13 * logBound S.totalLabels) ?_
      (fun _ _ _ _ => by omega)
    cases hw : wOpt with
    | none =>
      refine (StateTransitionSpec.CostHoare.pure false fun _ h => ⟨?_, h⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      exact Bool.eq_iff_iff.mpr (by
        simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]
        rw [temporalReachable_iff_lca S.F huv]
        rintro ⟨w, hlw, _⟩; dsimp only [wOpt] at hw; rw [hw] at hlw; cases hlw)
    | some w =>
      obtain ⟨hwu, hwv, _⟩ := S.F.forest.lca_eq_some_iff.mp hw
      let dwVal := S.F.forest.depth w
      have hdw := dfTop_read_costHoare S (.depth w) (fun _ _ => ⟨trivial, rfl⟩) dwVal
        (by rw [dwfStep_depth]; dsimp only [dwVal]; rw [depth_nonIsolatedForest])
      refine costHoare_bind_val hdw (next := fun _ => 10 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      have hea : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (if u = w then pure t_d
           else do
             let du ← dfLiftTop ((dwfSpec V).call (.depth u))
             dfLiftC1 (dynCopyUpwardEA u (du - dwVal - 1) t_d))
          (fun r e' => r = EA S.F u w t_d ∧ dynamicForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t_d fun _ h =>
            ⟨(EA_self S.F u t_d).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [huw, ↓reduceIte]
          have hanc_uw : S.F.forest.IsProperAncestor w u :=
            S.F.forest.isProperAncestor_iff.mpr ⟨hwu, Ne.symm huw⟩
          have hdu := dfTop_read_costHoare S (.depth u) (fun _ _ => ⟨trivial, rfl⟩)
            (S.F.forest.depth u) (by rw [dwfStep_depth]; rw [depth_nonIsolatedForest])
          have hup : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
              (dynamicForestCoupled S)
              (dfLiftC1 (dynCopyUpwardEA u (S.F.forest.depth u - dwVal - 1) t_d))
              (fun r e' => r = EA S.F u w t_d ∧ dynamicForestCoupled S e')
              (fun _ => 3 * logBound S.totalLabels) :=
            (dfLiftC1_costHoare (dynCopyUpwardEA_spec S.F hanc_uw t_d)
              (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
                dynCopyInv S.F.neg e.2.2)
              (fun _ _ h => h)).consequence
              (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
              (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ => ⟨hr, h1, h2, h3, h4⟩)
              (fun _ _ => le_rfl)
          exact costHoare_bind_val hdu hup (fun _ _ _ _ => by omega)
      refine costHoare_bind_val hea (next := fun _ => 5 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      have hld : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (if w = v then pure t_a
           else do
             let dv ← dfLiftTop ((dwfSpec V).call (.depth v))
             let eaNeg ← dfLiftC2 (dynCopyUpwardEA v (dv - dwVal - 1) (negExtInt t_a))
             pure (negExtInt eaNeg))
          (fun r e' => r = LD S.F w v t_a ∧ dynamicForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases hwv_eq : w = v
        · subst hwv_eq; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t_a fun _ h =>
            ⟨(LD_self S.F w t_a).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [hwv_eq, ↓reduceIte]
          have hanc_wv : S.F.neg.forest.IsProperAncestor w v :=
            S.F.forest.isProperAncestor_iff.mpr ⟨hwv, hwv_eq⟩
          have hdv := dfTop_read_costHoare S (.depth v) (fun _ _ => ⟨trivial, rfl⟩)
            (S.F.forest.depth v) (by rw [dwfStep_depth]; rw [depth_nonIsolatedForest])
          have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
          have hup : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
              (dynamicForestCoupled S)
              (dfLiftC2 (dynCopyUpwardEA v (S.F.forest.depth v - dwVal - 1) (negExtInt t_a)))
              (fun r e' => r = EA S.F.neg v w (negExtInt t_a) ∧ dynamicForestCoupled S e')
              (fun _ => 3 * logBound S.totalLabels) :=
            (dfLiftC2_costHoare (dynCopyUpwardEA_spec S.F.neg hanc_wv (negExtInt t_a))
              (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
                dynCopyInv S.F e.2.1)
              (fun _ _ h => h)).consequence
              (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
              (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
              (fun _ _ => by rw [hM_neg])
          refine costHoare_bind_val hdv (next := fun _ => 3 * logBound S.totalLabels) ?_
            (fun _ _ _ _ => by omega)
          refine costHoare_bind_val hup (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
          exact StateTransitionSpec.CostHoare.pure _ fun _ h =>
            ⟨(lemma_LD_eq_minusEA S.F w v t_a).symm, h⟩
      refine costHoare_bind_val hld (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
      exact StateTransitionSpec.CostHoare.pure _ fun _ h => by
        refine ⟨Bool.eq_iff_iff.mpr ?_, h⟩
        simp only [decide_eq_true_eq]
        rw [temporalReachable_iff_lca S.F huv]
        constructor
        · intro hcond; exact ⟨w, hw, hcond⟩
        · rintro ⟨w', hw', hcond⟩
          have heq : w' = w := Option.some.inj (hw'.symm.trans hw)
          exact heq ▸ hcond

/-! ### Full Operation Step Verification, Refinement, and Charge Bound -/

private theorem ofAuxForest_eq_of_same {G₁ G₂ : TemporalForest V}
    (hnodes : auxNodes G₁ = auxNodes G₂)
    (hp : ∀ x, G₁.forest.parent x = G₂.forest.parent x)
    (hl : ∀ x, G₁.labels x = G₂.labels x) :
    WeightedRootedForest.ofAuxForest G₁ = WeightedRootedForest.ofAuxForest G₂ ∧
    (∀ y, auxBlock G₁ y = auxBlock G₂ y) := by
  have hblk : ∀ y, auxBlock G₁ y = auxBlock G₂ y := fun y => by
    ext a; simp [mem_auxBlock_iff, hp, hl]
  have hsig : ∀ a, auxSigma G₁ a = auxSigma G₂ a := fun a => by
    by_cases ha : a ∈ auxNodes G₂
    · have ha₁ : a ∈ auxNodes G₁ := hnodes.symm ▸ ha
      cases hpa : G₂.forest.parent a.vertex with
      | none =>
        have hlv := G₂.labels_empty_of_root _ hpa
        have hmem := ((mem_auxNodes_iff G₂).mp ha).2
        rw [hlv] at hmem; exact (Finset.notMem_empty _ hmem).elim
      | some v =>
        have hpa₁ : G₁.forest.parent a.vertex = some v := (hp _).trans hpa
        cases hpv : G₂.forest.parent v with
        | none =>
          rw [auxSigma_of_parent_root G₁ ha₁ hpa₁ ((hp _).trans hpv),
            auxSigma_of_parent_root G₂ ha hpa hpv, hblk v]
        | some w =>
          rw [auxSigma_of_parent_nonroot G₁ ha₁ hpa₁ ((hp _).trans hpv),
            auxSigma_of_parent_nonroot G₂ ha hpa hpv, hblk v, hl v]
    · rw [auxSigma_of_notMem G₁ (by rwa [hnodes]), auxSigma_of_notMem G₂ ha]
  refine ⟨?_, hblk⟩
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · change (auxForest G₁).verts = (auxForest G₂).verts
      rw [auxForest_verts, auxForest_verts, hnodes]
    · funext a; change (auxForest G₁).parent a = (auxForest G₂).parent a
      rw [auxForest_parent, auxForest_parent, hsig]
  · funext a
    change (match auxSigma G₁ a with | none => 0 | some b => auxEdgeWeight G₁ a b) =
      (match auxSigma G₂ a with | none => 0 | some b => auxEdgeWeight G₂ a b)
    rw [hsig]
    cases auxSigma G₂ a with
    | none => rfl
    | some b => simp only [auxEdgeWeight_eq, hp]

private theorem dynamicForest_step_costHoare (S : DynamicTemporalForestState V)
    (o : DynamicForestOp V) (hv : dynamicForestValid S o) :
    StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
      (dynamicForestCoupled S)
      (dynamicForestMethods V o)
      (fun a e' =>
        a = (dynamicForestStep S o).2 ∧ dynamicForestCoupled (dynamicForestStep S o).1 e')
      (fun _ => dynamicForestUpperCharge S o) := by
  have h1M := one_le_logBound S.totalLabels
  have hM1 := logBound_add_one_le S.totalLabels
  have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
  have hL_neg : S.F.neg.maxEdgeLabels = S.maxEdgeLabels := S.maxEdgeLabels_neg
  cases o with
  | eaQuery u v t =>
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    exact dfComputeEA_spec S S.F rfl
      (fun a k s => dfLiftC1 (dynCopyUpwardEA a k s))
      (fun a k s => dfLiftC2 (dynCopyUpwardLD a k s))
      (fun a b s hanc =>
        (dfLiftC1_costHoare (dynCopyUpwardEA_spec S.F hanc s)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ => ⟨hr, h1, h2, h3, h4⟩) (fun _ _ => le_rfl))
      (fun a b s hanc =>
        (dfLiftC2_costHoare (dynCopyUpwardLD_spec S.F.neg hanc s)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
          (fun _ _ => by rw [hM_neg, hL_neg]))
      u v t
  | ldQuery u v t =>
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    have hea_neg := dfComputeEA_spec S S.F.neg rfl
      (fun a k s => dfLiftC2 (dynCopyUpwardEA a k s))
      (fun a k s => dfLiftC1 (dynCopyUpwardLD a k s))
      (fun a b s hanc =>
        (dfLiftC2_costHoare (dynCopyUpwardEA_spec S.F.neg hanc s)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
          (fun _ _ => by rw [hM_neg]))
      (fun a b s hanc =>
        (dfLiftC1_costHoare (dynCopyUpwardLD_spec S.F hanc s)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ =>
            ⟨by rw [temporalForest_neg_neg]; exact hr, h1, h2, h3, h4⟩)
          (fun _ _ => le_rfl))
      v u (negExtInt t)
    refine costHoare_bind_val hea_neg (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
    exact StateTransitionSpec.CostHoare.pure _ fun _ h =>
      ⟨(lemma_LD_eq_minusEA S.F u v t).symm, h⟩
  | reachQuery u v t_d t_a =>
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    exact dfReachQuery_spec S u v t_d t_a
  | addSingleton u =>
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    have hinner : StateTransitionSpec.CostHoare (vertexSetCharge (V := V))
        (fun vs => vs = S.F.forest.verts)
        ((vertexSetSpec V).call (.add u))
        (fun _ vs' => vs' = insert u S.F.forest.verts) (fun _ => 1) :=
      StateTransitionSpec.CostHoare.call_ofFn (D := vertexSetSpec V)
        (charge := vertexSetCharge (V := V)) (.add u)
        fun vs hvs => by subst hvs; exact ⟨hv, rfl⟩
    have hpar_eq : ∀ x, (S.addSingleton u).F.forest.parent x = S.F.forest.parent x := fun x => by
      change (S.F.forest.addSingleton u).parent x = _; exact RootedForest.parent_addSingleton _ _ _
    have hnodes1 : auxNodes (S.addSingleton u).F = auxNodes S.F := by
      ext a; simp only [mem_auxNodes_iff, DynamicTemporalForestState.addSingleton_F_forest,
        DynamicTemporalForestState.addSingleton_F_labels, RootedForest.verts_addSingleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨rfl | ha, hlab⟩
        · rw [S.F.labels_empty_of_root _ (S.F.forest.parent_of_notMem _ hv)] at hlab
          exact (Finset.notMem_empty _ hlab).elim
        · exact ⟨ha, hlab⟩
      · rintro ⟨ha, hlab⟩; exact ⟨Or.inr ha, hlab⟩
    have hnodes2 : auxNodes (S.addSingleton u).F.neg = auxNodes S.F.neg := by
      ext a; simp only [mem_auxNodes_iff, TemporalForest.neg_forest, TemporalForest.neg_labels,
        DynamicTemporalForestState.addSingleton_F_forest,
        DynamicTemporalForestState.addSingleton_F_labels, RootedForest.verts_addSingleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨rfl | ha, hlab⟩
        · rw [S.F.labels_empty_of_root _ (S.F.forest.parent_of_notMem _ hv)] at hlab
          simp at hlab
        · exact ⟨ha, hlab⟩
      · rintro ⟨ha, hlab⟩; exact ⟨Or.inr ha, hlab⟩
    obtain ⟨haux1, hblk1⟩ := ofAuxForest_eq_of_same hnodes1 hpar_eq (fun _ => rfl)
    obtain ⟨haux2, hblk2⟩ := ofAuxForest_eq_of_same hnodes2 hpar_eq (fun _ => rfl)
    refine (dfLiftV_costHoare hinner
      (fun e => e.1.2 = nonIsolatedForest S.F.forest ∧ dynCopyInv S.F e.2.1 ∧
        dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
      (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
      (fun _ e' ⟨h1, h2, h3, h4⟩ => ⟨trivial, ?_, ?_, ?_, ?_⟩) (fun _ _ => le_rfl)
    · rw [h1]; change _ = (S.F.forest.addSingleton u).verts
      exact (RootedForest.verts_addSingleton S.F.forest u).symm
    · rw [h2]; exact (nonIsolatedForest_addSingleton S.F.forest u hv).symm
    · exact ⟨h3.1.trans haux1.symm, h3.2.1, fun v => (h3.2.2 v).trans (hblk1 v).symm⟩
    · exact ⟨h4.1.trans haux2.symm, h4.2.1, fun v => (h4.2.2 v).trans (hblk2 v).symm⟩
  | delSingleton u =>
    obtain ⟨hu_v, hu_r, hu_l⟩ := hv
    have hcond : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
        ∀ x, S.F.forest.parent x ≠ some u := ⟨hu_v, hu_r, hu_l⟩
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    have hinner : StateTransitionSpec.CostHoare (vertexSetCharge (V := V))
        (fun vs => vs = S.F.forest.verts)
        ((vertexSetSpec V).call (.del u))
        (fun _ vs' => vs' = S.F.forest.verts.erase u) (fun _ => 1) :=
      StateTransitionSpec.CostHoare.call_ofFn (D := vertexSetSpec V)
        (charge := vertexSetCharge (V := V)) (.del u)
        fun vs hvs => by subst hvs; exact ⟨hu_v, rfl⟩
    have hfor_del : (S.delSingleton u).F.forest = S.F.forest.delSingleton u hu_l :=
      S.delSingleton_F_forest_of_valid hcond
    have hpar_eq : ∀ x, (S.delSingleton u).F.forest.parent x = S.F.forest.parent x := fun x => by
      rw [hfor_del, RootedForest.parent_delSingleton]; by_cases hxu : x = u <;> simp [hxu, hu_r]
    have hlab_eq : ∀ x, (S.delSingleton u).F.labels x = S.F.labels x := fun x =>
      congrFun (S.delSingleton_F_labels_of_valid hcond) x
    have hverts_eq : (S.delSingleton u).F.forest.verts = S.F.forest.verts.erase u := by
      rw [hfor_del, RootedForest.verts_delSingleton]
    have hnodes1 : auxNodes (S.delSingleton u).F = auxNodes S.F := by
      ext a; rw [mem_auxNodes_iff, mem_auxNodes_iff, hverts_eq, hlab_eq, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, ha⟩, hlab⟩; exact ⟨ha, hlab⟩
      · rintro ⟨ha, hlab⟩
        refine ⟨⟨fun heq => ?_, ha⟩, hlab⟩
        rw [heq, S.F.labels_empty_of_root u hu_r] at hlab; exact Finset.notMem_empty _ hlab
    have hnodes2 : auxNodes (S.delSingleton u).F.neg = auxNodes S.F.neg := by
      ext a
      rw [mem_auxNodes_iff, mem_auxNodes_iff]
      change (a.vertex ∈ (S.delSingleton u).F.forest.verts ∧
        a.time ∈ ((S.delSingleton u).F.labels a.vertex).image (-·)) ↔
        (a.vertex ∈ S.F.forest.verts ∧ a.time ∈ (S.F.labels a.vertex).image (-·))
      rw [hverts_eq, hlab_eq, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, ha⟩, hlab⟩; exact ⟨ha, hlab⟩
      · rintro ⟨ha, hlab⟩
        refine ⟨⟨fun heq => ?_, ha⟩, hlab⟩
        rw [heq, S.F.labels_empty_of_root u hu_r] at hlab; simp at hlab
    obtain ⟨haux1, hblk1⟩ := ofAuxForest_eq_of_same hnodes1 hpar_eq hlab_eq
    obtain ⟨haux2, hblk2⟩ := ofAuxForest_eq_of_same hnodes2 hpar_eq
      (fun x => by simp [hlab_eq x])
    refine (dfLiftV_costHoare hinner
      (fun e => e.1.2 = nonIsolatedForest S.F.forest ∧ dynCopyInv S.F e.2.1 ∧
        dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
      (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
      (fun _ e' ⟨h1, h2, h3, h4⟩ => ⟨trivial, h1.trans hverts_eq.symm, ?_, ?_, ?_⟩)
      (fun _ _ => le_rfl)
    · rw [h2, hfor_del]; exact (nonIsolatedForest_delSingleton S.F.forest u hu_r hu_l).symm
    · exact ⟨h3.1.trans haux1.symm, fun x => (h3.2.1 x).trans (hlab_eq x).symm,
        fun x => (h3.2.2 x).trans (hblk1 x).symm⟩
    · exact ⟨h4.1.trans haux2.symm,
        fun x => (h4.2.1 x).trans (by simp [hlab_eq x]),
        fun x => (h4.2.2 x).trans (hblk2 x).symm⟩
  | addLabel u ℓ =>
    obtain ⟨hne, hnot⟩ := hv
    cases hp : S.F.forest.parent u with
    | none => exact (hne hp).elim
    | some v =>
      let gv := S.F.forest.parent v
      simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
      have hfor : (S.addLabel u ℓ).F.forest = S.F.forest := S.addLabel_F_forest_of_ne ℓ hne
      have hnot_neg : -ℓ ∉ S.neg.F.labels u := by simp [hnot]
      have hs1 := dfTop_read_costHoare S (.parent u) (fun _ _ => ⟨trivial, rfl⟩) (some v)
        (by rw [dwfStep_parent]; rw [nonIsolatedForest_parent, hp])
      have hs2 := dfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩) gv
        (by rw [dwfStep_parent]; dsimp only [gv]; rw [nonIsolatedForest_parent])
      have hs3 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (dfLiftC1 (dynCopyInsertNode u v gv ℓ))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.addLabel u ℓ).F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
          (fun _ => 27 * logBound (S.totalLabels + 1)) :=
        (dfLiftC1_costHoare (dynCopyAddLabel_spec S hp rfl hnot)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs4 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.addLabel u ℓ).F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
          (dfLiftC2 (dynCopyInsertNode u v gv (-ℓ)))
          (fun _ e' => True ∧ dynamicForestCoupled (S.addLabel u ℓ) e')
          (fun _ => 27 * logBound (S.totalLabels + 1)) :=
        (dfLiftC2_costHoare (dynCopyAddLabel_spec S.neg hp rfl hnot_neg)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.addLabel u ℓ).F e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ => by
            rw [← S.neg_addLabel u ℓ] at h4'
            exact ⟨trivial, hfor ▸ h1, hfor ▸ h2, h3, h4'⟩)
          (fun _ _ => by rw [S.totalLabels_neg])
      refine costHoare_bind_val hs1
        (next := fun _ => 2 * logBound S.totalLabels + 54 * logBound (S.totalLabels + 1)) ?_
        (fun _ _ _ _ => by omega)
      rw [doOpt_some]
      refine costHoare_bind_val hs2 (next := fun _ => 54 * logBound (S.totalLabels + 1)) ?_
        (fun _ _ _ _ => by omega)
      exact hs3.bind (fun _ => hs4) (fun _ _ _ _ _ => by omega)
  | delLabel u ℓ =>
    obtain ⟨hne, hmem, hne_e⟩ := hv
    cases hp : S.F.forest.parent u with
    | none => exact (hne hp).elim
    | some v =>
      let gv := S.F.forest.parent v
      simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
      have hfor : (S.delLabel u ℓ).F.forest = S.F.forest :=
        S.delLabel_F_forest_of_valid ⟨hne, hne_e⟩
      have hmem_neg : -ℓ ∈ S.neg.F.labels u := Finset.mem_image.mpr ⟨ℓ, hmem, rfl⟩
      have hne_neg : ((S.neg.F.labels u).erase (-ℓ)).Nonempty := by
        obtain ⟨k, hk⟩ := hne_e
        obtain ⟨hkne, hkm⟩ := Finset.mem_erase.mp hk
        exact ⟨-k, Finset.mem_erase.mpr ⟨fun h => hkne (neg_injective h),
          Finset.mem_image.mpr ⟨k, hkm, rfl⟩⟩⟩
      have hs1 := dfTop_read_costHoare S (.parent u) (fun _ _ => ⟨trivial, rfl⟩) (some v)
        (by rw [dwfStep_parent]; rw [nonIsolatedForest_parent, hp])
      have hs2 := dfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩) gv
        (by rw [dwfStep_parent]; dsimp only [gv]; rw [nonIsolatedForest_parent])
      have hs3 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (dfLiftC1 (dynCopyRemoveNode u v (some v) gv ℓ))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.delLabel u ℓ).F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
          (fun _ => 23 * logBound S.totalLabels) :=
        (dfLiftC1_costHoare (dynCopyDelLabel_spec S hp rfl hmem hne_e)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs4 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.delLabel u ℓ).F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
          (dfLiftC2 (dynCopyRemoveNode u v (some v) gv (-ℓ)))
          (fun _ e' => True ∧ dynamicForestCoupled (S.delLabel u ℓ) e')
          (fun _ => 23 * logBound S.totalLabels) :=
        (dfLiftC2_costHoare (dynCopyDelLabel_spec S.neg hp rfl hmem_neg hne_neg)
          (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
            dynCopyInv (S.delLabel u ℓ).F e.2.1) (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ => by
            rw [← S.neg_delLabel u ℓ] at h4'
            exact ⟨trivial, hfor ▸ h1, hfor ▸ h2, h3, h4'⟩)
          (fun _ _ => by rw [S.totalLabels_neg])
      refine costHoare_bind_val hs1 (next := fun _ => 48 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      rw [doOpt_some]
      refine costHoare_bind_val hs2 (next := fun _ => 46 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      exact hs3.bind (fun _ => hs4) (fun _ _ _ _ _ => by omega)
  | link u v ℓ =>
    obtain ⟨hu, hv_v, hroot, hdiff⟩ := hv
    have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
        S.F.forest.rootOf u ≠ S.F.forest.rootOf v := ⟨hu, hv_v, hroot, hdiff⟩
    let gv := S.F.forest.parent v
    simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
    have hfor : (S.link u v ℓ).F.forest = S.F.forest.link u v hu hv_v hroot hdiff :=
      S.link_F_forest_of_valid ℓ hcond
    have hs1 := dfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩) gv
      (by rw [dwfStep_parent]; dsimp only [gv]; rw [nonIsolatedForest_parent])
    have hs2 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (dynamicForestCoupled S)
        (dfLiftTop (topForestLink u v))
        (fun _ e' => e'.1.1 = S.F.forest.verts ∧
          e'.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧
          dynCopyInv S.F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
        (fun _ => 15 * logBound S.totalLabels) :=
      (dfLiftTop_costHoare (topForestLink_spec S.F.forest hu hv_v hroot hdiff)
        (fun e => e.1.1 = S.F.forest.verts ∧ dynCopyInv S.F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
        (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
        (fun _ _ ⟨h2', h1, h3, h4⟩ => ⟨h1, hfor ▸ h2', h3, h4⟩)
        (fun _ _ => by
          have ha :=
            logBound_mono (Nat.add_le_add_right S.activeVerts_card_le_two_mul_totalLabels 2)
          have hb := logBound_two_mul_add_two_le S.totalLabels
          omega)
    have hs3 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (fun e => e.1.1 = S.F.forest.verts ∧
          e.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧
          dynCopyInv S.F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
        (dfLiftC1 (dynCopyInsertNode u v gv ℓ))
        (fun _ e' => e'.1.1 = S.F.forest.verts ∧
          e'.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧
          dynCopyInv (S.link u v ℓ).F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
        (fun _ => 27 * logBound (S.totalLabels + 1)) :=
      (dfLiftC1_costHoare (dynCopyLink_spec S hu hv_v hroot hdiff rfl)
        (fun e => e.1.1 = S.F.forest.verts ∧
          e.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧ dynCopyInv S.F.neg e.2.2)
        (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
        (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
    have hs4 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
        (fun e => e.1.1 = S.F.forest.verts ∧
          e.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧
          dynCopyInv (S.link u v ℓ).F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
        (dfLiftC2 (dynCopyInsertNode u v gv (-ℓ)))
        (fun _ e' => True ∧ dynamicForestCoupled (S.link u v ℓ) e')
        (fun _ => 27 * logBound (S.totalLabels + 1)) :=
      (dfLiftC2_costHoare (dynCopyLink_spec S.neg hu hv_v hroot hdiff rfl)
        (fun e => e.1.1 = S.F.forest.verts ∧
          e.1.2 = nonIsolatedForest (S.link u v ℓ).F.forest ∧ dynCopyInv (S.link u v ℓ).F e.2.1)
        (fun _ _ h => h)).consequence
        (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
        (fun _ _ ⟨h4', h1, h2, h3⟩ => by
          rw [← S.neg_link u v ℓ] at h4'
          exact ⟨trivial, by rw [hfor, RootedForest.verts_link]; exact h1, h2, h3, h4'⟩)
        (fun _ _ => by rw [S.totalLabels_neg])
    refine costHoare_bind_val hs1
      (next := fun _ => 15 * logBound S.totalLabels + 54 * logBound (S.totalLabels + 1)) ?_
      (fun _ _ _ _ => by omega)
    refine hs2.bind (next := fun _ _ => 54 * logBound (S.totalLabels + 1)) (fun _ => ?_)
      (fun _ _ _ _ _ => by omega)
    exact hs3.bind (fun _ => hs4) (fun _ _ _ _ _ => by omega)
  | cut u =>
    obtain ⟨hne, hcard1⟩ := hv
    cases hp : S.F.forest.parent u with
    | none => exact (hne hp).elim
    | some v =>
      obtain ⟨ℓ, hlab⟩ := Finset.card_eq_one.mp hcard1
      let gv := S.F.forest.parent v
      simp only [dynamicForestMethods, dynamicForestStep, dynamicForestUpperCharge]
      have hfor : (S.cut u).F.forest = S.F.forest.cut u := S.cut_F_forest_of_ne hne
      have hlab_neg : S.neg.F.labels u = {-ℓ} := by simp [hlab]
      have hs1 := dfTop_read_costHoare S (.parent u) (fun _ _ => ⟨trivial, rfl⟩) (some v)
        (by rw [dwfStep_parent]; rw [nonIsolatedForest_parent, hp])
      have hs2 := dfTop_read_costHoare S (.parent v) (fun _ _ => ⟨trivial, rfl⟩) gv
        (by rw [dwfStep_parent]; dsimp only [gv]; rw [nonIsolatedForest_parent])
      have hs3 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (dynamicForestCoupled S)
          (dfLiftTop (topForestCut u))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧
            e'.1.2 = nonIsolatedForest (S.cut u).F.forest ∧
            dynCopyInv S.F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
          (fun _ => 14 * logBound S.totalLabels) :=
        (dfLiftTop_costHoare (topForestCut_spec S.F.forest hp)
          (fun e => e.1.1 = S.F.forest.verts ∧ dynCopyInv S.F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
          (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
          (fun _ _ ⟨h2', h1, h3, h4⟩ => ⟨h1, hfor ▸ h2', h3, h4⟩)
          (fun _ _ => by
            have ha := logBound_mono S.activeVerts_card_le_two_mul_totalLabels
            have hb := logBound_two_mul_le S.totalLabels
            omega)
      have hs4 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧
            e.1.2 = nonIsolatedForest (S.cut u).F.forest ∧
            dynCopyInv S.F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
          (dfLiftC1 (dynCopyCut u v gv))
          (fun _ e' => e'.1.1 = S.F.forest.verts ∧
            e'.1.2 = nonIsolatedForest (S.cut u).F.forest ∧
            dynCopyInv (S.cut u).F e'.2.1 ∧ dynCopyInv S.F.neg e'.2.2)
          (fun _ => 25 * logBound S.totalLabels) :=
        (dfLiftC1_costHoare (dynCopyCut_spec S hp rfl hlab)
          (fun e => e.1.1 = S.F.forest.verts ∧
            e.1.2 = nonIsolatedForest (S.cut u).F.forest ∧ dynCopyInv S.F.neg e.2.2)
          (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
          (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
      have hs5 : StateTransitionSpec.CostHoare (dynamicForestLowerCharge V)
          (fun e => e.1.1 = S.F.forest.verts ∧
            e.1.2 = nonIsolatedForest (S.cut u).F.forest ∧
            dynCopyInv (S.cut u).F e.2.1 ∧ dynCopyInv S.F.neg e.2.2)
          (dfLiftC2 (dynCopyCut u v gv))
          (fun _ e' => True ∧ dynamicForestCoupled (S.cut u) e')
          (fun _ => 25 * logBound S.totalLabels) :=
        (dfLiftC2_costHoare (dynCopyCut_spec S.neg hp rfl hlab_neg)
          (fun e => e.1.1 = S.F.forest.verts ∧
            e.1.2 = nonIsolatedForest (S.cut u).F.forest ∧ dynCopyInv (S.cut u).F e.2.1)
          (fun _ _ h => h)).consequence
          (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
          (fun _ _ ⟨h4', h1, h2, h3⟩ => by
            rw [← S.neg_cut u] at h4'
            exact ⟨trivial, by rw [hfor, RootedForest.verts_cut]; exact h1, h2, h3, h4'⟩)
          (fun _ _ => by rw [S.totalLabels_neg])
      refine costHoare_bind_val hs1 (next := fun _ => 66 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      rw [doOpt_some]
      refine costHoare_bind_val hs2 (next := fun _ => 64 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      refine hs3.bind (next := fun _ _ => 50 * logBound S.totalLabels) (fun _ => ?_)
        (fun _ _ _ _ _ => by omega)
      exact hs4.bind (fun _ => hs5) (fun _ _ _ _ _ => by omega)

private theorem dynamicForest_step_all {e : (dynamicForestLowerSpec V).State}
    (o : DynamicForestOp V) (hi : dynamicForestInv e)
    (hv : (dynamicForestSpec V).valid (dynamicForestAbs e) o) :
    (dynamicForestLowerSpec V).ValidHistory e
      ((dynamicForestLowerSpec V).clientHistory e (dynamicForestMethods V o)) ∧
    (dynamicForestSpec V).stepFn (dynamicForestAbs e) o =
      (dynamicForestAbs ((dynamicForestLowerSpec V).clientState e (dynamicForestMethods V o)),
        (dynamicForestLowerSpec V).clientResult e (dynamicForestMethods V o)) ∧
    dynamicForestInv ((dynamicForestLowerSpec V).clientState e (dynamicForestMethods V o)) ∧
    (dynamicForestLowerSpec V).totalCost (dynamicForestLowerCharge V) e
      ((dynamicForestLowerSpec V).clientHistory e (dynamicForestMethods V o)) ≤
      dynamicForestUpperCharge (dynamicForestAbs e) o := by
  have hch := dynamicForest_step_costHoare (dynamicForestAbs e) o hv
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
  obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi
  have habs' : dynamicForestAbs
      ((dynamicForestLowerSpec V).clientState e (dynamicForestMethods V o)) =
      (dynamicForestStep (dynamicForestAbs e) o).1 :=
    dynamicForestAbs_of_coupled hc'
  refine ⟨hvh, ?_, ?_, hch.2 e hi⟩
  · change dynamicForestStep (dynamicForestAbs e) o = (_, _)
    exact Prod.ext habs'.symm ha.symm
  · unfold dynamicForestInv; rw [habs']; exact hc'

end DynamicForestMain

/-- Verified `Cslib.DataStructure.Refinement` for Theorem 2. -/
noncomputable def dynamicForestRefinement (V : Type) [LinearOrder V] :
    Refinement (dynamicForestSpec V) (dynamicForestLowerSpec V) :=
  Refinement.ofFn (dynamicForestMethods V) dynamicForestInv dynamicForestAbs
    (fun o hi hv => (dynamicForest_step_all o hi hv).1)
    (fun o hi hv => ⟨(dynamicForest_step_all o hi hv).2.1, (dynamicForest_step_all o hi hv).2.2.1⟩)

/-- Worst-case `Module.ChargeBound` for `dynamicForestRefinement V`. -/
theorem dynamicForest_chargeBound (V : Type) [LinearOrder V] :
    (dynamicForestRefinement V).toModule.ChargeBound
      (dynamicForestLowerCharge V) (dynamicForestUpperCharge (V := V)) :=
  (Refinement.Amortized.ofFn (M := dynamicForestRefinement V)
    (lower := dynamicForestLowerCharge V) (upper := dynamicForestUpperCharge (V := V))
    (potential := fun _ => 0) fun o hi hv => by
      dsimp only [dynamicForestRefinement, Refinement.ofFn] at hi hv ⊢
      simpa using (dynamicForest_step_all o hi hv).2.2.2).chargeBound

section DynamicForestMain

variable {V : Type} [LinearOrder V]

/-! ### Explicit Construction (`main.tex:295`) -/

/-- Build `dictD` for `F : TemporalForest V` via `avlOfList`. -/
noncomputable def buildDynDictD (F : TemporalForest V) : AVLDictFamilyState V ℤ where
  keys := F.forest.verts
  trees v := if v ∈ F.forest.verts then avlOfList (F.labels v).toList else .nil
  valid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  empty_of_notMem v hv := by simp [hv]
  cursor := .nil
  cursorValid := valid_nil

/-- Build `dictB` for `F : TemporalForest V` via `avlOfList`. -/
noncomputable def buildDynDictB (F : TemporalForest V) : AVLDictFamilyState V (AuxNode V) where
  keys := F.forest.verts
  trees v := if v ∈ F.forest.verts then avlOfList (auxBlock F v).toList else .nil
  valid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  empty_of_notMem v hv := by simp [hv]
  cursor := .nil
  cursorValid := valid_nil

/-- Construct the full lower state for any `S : DynamicTemporalForestState V`. -/
noncomputable def buildDynamicForest (S : DynamicTemporalForestState V) :
    (dynamicForestLowerSpec V).State :=
  ((S.F.forest.verts, nonIsolatedForest S.F.forest),
   ((WeightedRootedForest.ofAuxForest S.F, (buildDynDictD S.F, buildDynDictB S.F)),
    (WeightedRootedForest.ofAuxForest S.F.neg, (buildDynDictD S.F.neg, buildDynDictB S.F.neg))))

/-- Construction cost for one copy (`|V| + M` forest nodes + AVL build visits for `D_v`, `ℬ_v`). -/
noncomputable def buildDynCopyCost (F : TemporalForest V) : ℕ :=
  F.forest.verts.card + F.totalLabels +
    F.forest.verts.sum (fun v => avlOfListVisits (F.labels v).toList) +
    F.forest.verts.sum (fun v => avlOfListVisits (auxBlock F v).toList)

/-- Total construction cost for `buildDynamicForest S`. -/
noncomputable def buildDynamicForestCost (S : DynamicTemporalForestState V) : ℕ :=
  S.F.forest.verts.card + (activeVerts S.F.forest).card +
    buildDynCopyCost S.F + buildDynCopyCost S.F.neg

theorem buildDynamicForest_spec (S : DynamicTemporalForestState V) :
    dynamicForestInv (buildDynamicForest S) ∧
    dynamicForestAbs (buildDynamicForest S) = S ∧
    dynamicForestSpace V (buildDynamicForest S) ≤ S.F.forest.verts.card + 8 * S.totalLabels ∧
    buildDynamicForestCost S ≤
      3 * S.F.forest.verts.card +
      4 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) := by
  have hcopy_inv : ∀ G : TemporalForest V,
      dynCopyInv G (WeightedRootedForest.ofAuxForest G, (buildDynDictD G, buildDynDictB G)) := by
    intro G
    refine ⟨rfl, fun v => ?_, fun v => ?_⟩
    · rw [AVLDictFamilyState.setAt_eq_elements]; unfold buildDynDictD
      by_cases hv : v ∈ G.forest.verts
      · simp [hv, avlOfList_elements]
      · simp [hv, G.labels_empty_of_root v (G.forest.parent_of_notMem v hv)]
    · rw [AVLDictFamilyState.setAt_eq_elements]; unfold buildDynDictB
      by_cases hv : v ∈ G.forest.verts
      · simp [hv, avlOfList_elements]
      · simp only [hv, ↓reduceIte, elements_nil]
        symm; rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact hv (G.forest.parent_mem ((mem_auxBlock_iff G).mp ha).1)
  have hc : dynamicForestCoupled S (buildDynamicForest S) :=
    ⟨rfl, rfl, hcopy_inv S.F, hcopy_inv S.F.neg⟩
  have habs := dynamicForestAbs_of_coupled hc
  have hinv : dynamicForestInv (buildDynamicForest S) := by
    unfold dynamicForestInv; rw [habs]; exact hc
  have hspace := dynamicForestSpace_le_of_coupled hc
  have hcopy_cost : ∀ Q : DynamicTemporalForestState V,
      buildDynCopyCost Q.F ≤ Q.F.forest.verts.card + Q.totalLabels +
        Q.totalLabels * (2 * Nat.log 2 (Q.maxEdgeLabels + 1)) +
        Q.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) := by
    intro Q
    unfold buildDynCopyCost
    rw [DynamicTemporalForestState.totalLabels_eq, DynamicTemporalForestState.maxEdgeLabels_eq]
    have hD_sum : Q.F.forest.verts.sum (fun v => avlOfListVisits (Q.F.labels v).toList) ≤
        Q.F.totalLabels * (2 * Nat.log 2 (Q.F.maxEdgeLabels + 1)) := by
      rw [TemporalForest.totalLabels_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h1 := avlOfListVisits_le (Q.F.labels v).toList
      rw [Finset.length_toList] at h1
      have hle : (Q.F.labels v).card ≤ Q.F.maxEdgeLabels := by
        rw [TemporalForest.maxEdgeLabels_eq]
        exact Finset.le_sup (f := fun x => (Q.F.labels x).card) hv
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle 1))))
    have hB_total : Q.F.forest.verts.sum (fun v => (auxBlock Q.F v).card) = Q.F.totalLabels := by
      have hdisj : ∀ x ∈ Q.F.forest.verts, ∀ y ∈ Q.F.forest.verts, x ≠ y →
          Disjoint (auxBlock Q.F x) (auxBlock Q.F y) := by
        intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a hax hay
        rw [mem_auxBlock_iff] at hax hay; rw [hax.1] at hay; exact hxy (Option.some.inj hay.1)
      rw [← Finset.card_biUnion hdisj, ← auxNodes_card Q.F]
      congr 1; ext a; simp only [Finset.mem_biUnion, mem_auxBlock_iff, mem_auxNodes_iff]
      constructor
      · rintro ⟨v, _, hp, hl⟩; exact ⟨Q.F.forest.mem_of_parent_some hp, hl⟩
      · rintro ⟨ha, hl⟩
        cases hp : Q.F.forest.parent a.vertex with
        | none => rw [Q.F.labels_empty_of_root _ hp] at hl; exact (Finset.notMem_empty _ hl).elim
        | some v => exact ⟨v, Q.F.forest.parent_mem hp, rfl, hl⟩
    have hB_sum : Q.F.forest.verts.sum (fun v => avlOfListVisits (auxBlock Q.F v).toList) ≤
        Q.F.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) := by
      rw [← hB_total, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h1 := avlOfListVisits_le (auxBlock Q.F v).toList
      rw [Finset.length_toList] at h1
      have hle : (auxBlock Q.F v).card ≤ Q.maxBlockSize := Q.card_auxBlock_le_maxBlockSize hv
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle 1))))
    omega
  have hcost : buildDynamicForestCost S ≤
      3 * S.F.forest.verts.card +
      4 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) := by
    unfold buildDynamicForestCost
    have hact := S.activeVerts_card_le_two_mul_totalLabels
    have h1 := hcopy_cost S
    have h2 : buildDynCopyCost S.F.neg ≤ S.F.forest.verts.card + S.totalLabels +
        S.totalLabels * (2 * Nat.log 2 (S.maxEdgeLabels + 1)) +
        S.totalLabels * (2 * Nat.log 2 (S.maxBlockSize + 1)) := by
      have h2' := hcopy_cost S.neg
      change buildDynCopyCost S.F.neg ≤ S.F.forest.verts.card + S.neg.totalLabels +
        S.neg.totalLabels * (2 * Nat.log 2 (S.neg.maxEdgeLabels + 1)) +
        S.neg.totalLabels * (2 * Nat.log 2 (S.neg.maxBlockSize + 1)) at h2'
      rwa [S.totalLabels_neg, S.maxEdgeLabels_neg, S.maxBlockSize_neg] at h2'
    have hmul : 4 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) =
        2 * (S.totalLabels * (2 * Nat.log 2 (S.maxEdgeLabels + 1))) +
        2 * (S.totalLabels * (2 * Nat.log 2 (S.maxBlockSize + 1))) +
        4 * S.totalLabels := by ring
    omega
  exact ⟨hinv, habs, hspace, hcost⟩

end DynamicForestMain

/-- **Theorem 2 (`\label{thm:fully_dynamic_forest}`, `main.tex:294-296`)**:
For any dynamic latency-free temporal forest on vertex type `V`, `buildDynamicForest` constructs a
linear-space (`≤ n + 8M`) data structure in `O(n + M (log L + log B_max)) ≤ O(n + M log M)` time
(`O(n + M log L)` whenever `B_max ≤ L`), realizing `dynamicForestSpec V` on
`dynamicForestLowerImpl V` with worst-case `O(log M)` time per label addition/deletion, `link`,
`cut`, singleton addition/deletion, and reachability query, and worst-case `O(log L · log M)` time
per EA and LD query. -/
theorem thm_fully_dynamic_forest (V : Type) [LinearOrder V] :
    (∀ S : DynamicTemporalForestState V,
      (dynamicForestRefinement V).toModule.rep S (buildDynamicForest S) ∧
      dynamicForestSpace V (buildDynamicForest S) ≤ S.F.forest.verts.card + 8 * S.totalLabels ∧
      buildDynamicForestCost S ≤
        3 * S.F.forest.verts.card +
        4 * S.totalLabels *
          (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1)) ∧
    (∀ e, dynamicForestInv e →
      dynamicForestSpace V e ≤
        (dynamicForestAbs e).F.forest.verts.card + 8 * (dynamicForestAbs e).totalLabels) ∧
    (dynamicForestRefinement V).toModule.ChargeBound
      (dynamicForestLowerCharge V) (dynamicForestUpperCharge (V := V)) ∧
    Bound ((dynamicForestRefinement V).toModule.realize (dynamicForestLowerImpl V))
      (total id) (dynamicForestUpperCharge (V := V)) := by
  refine ⟨fun S => ?_, fun e hi => dynamicForestSpace_le_of_coupled hi,
    dynamicForest_chargeBound V,
    Cslib.DataStructure.Module.ChargeBound.realize (dynamicForest_chargeBound V)
      (R := dynamicForestLowerImpl V) (dynamicForestLowerImpl_bound V)⟩
  obtain ⟨hinv, habs, hspace, hcost⟩ := buildDynamicForest_spec S
  exact ⟨⟨hinv, habs⟩, hspace, hcost⟩

end Papers.arxiv_2409_18750
