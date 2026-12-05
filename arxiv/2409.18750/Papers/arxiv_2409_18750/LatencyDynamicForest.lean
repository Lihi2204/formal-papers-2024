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

public import Papers.arxiv_2409_18750.LatencyDynamicCut
import Mathlib.Tactic.Ring

/-!
# Dynamic Latency Temporal Forest Architecture, Queries, and Construction (Section 4)

This module defines the shared specification, two-copy lower state
`((V_set, F_top), (copy_F, copy_negF))`, coupling invariant, query/update methods, worst-case
query specifications (`O(log M)` reachability, `O(log L · log M)` EA and LD), and linear-space
explicit construction for **Theorem 3 (`\label{thm:incremental_decremantal_latencies}`,
`main.tex:501-505`)** and **Corollary 1 (`\label{cor:uniform_latencies}`, `main.tex:604-607`)**.

## Main definitions

* `LatencyForestOp`, `latencyForestStep`, `latencyForestIncValid`, `latencyForestDecValid`,
  `latencyForestIncSpec`, `latencyForestDecSpec`.
* `latencyForestLowerSpec`, `latencyForestLowerCharge`, `latencyForestLowerImpl`,
  `latencyForestSpace`, `latencyForestAbs`, `latencyForestCoupled`, `latencyForestInv`.
* `latencyForestMethods`: unified client methods implementing all queries and updates on
  `latencyForestLowerSpec V`.
* `buildLatencyForest`, `buildLatencyForestCost`: explicit construction with linear space
  `≤ n + 12 * M` and cost `O(n + M (log L + log B_max)) ≤ O(n + M log M)`.

## Main results

* `latencyForestLowerImpl_bound`, `latencyForestLowerImpl_rep_eq`: native lower-layer bound and
  functional representation.
* `lfComputeEA_spec`, `lfReachQuery_spec`: worst-case `O(log L · log M)` EA/LD and `O(log M)`
  reachability query verification.
* `buildLatencyForest_spec`: initial representation, linear space, build cost, and initial
  incremental/decremental harmonic potential bounds.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section LatencyForestInfra

variable {V : Type} [LinearOrder V]

/-- Operations of the dynamic temporal forest with edge latencies (`main.tex:494-505`). -/
inductive LatencyForestOp (V : Type) where
  | eaQuery (u v : V) (t : ExtInt)
  | ldQuery (u v : V) (t : ExtInt)
  | reachQuery (u v : V) (t_d t_a : ExtInt)
  | addSingleton (u : V)
  | delSingleton (u : V)
  | addLabel (u : V) (ℓ α : ℤ)
  | delLabel (u : V) (ℓ α : ℤ)
  | link (u v : V) (ℓ α : ℤ)
  | cut (u : V)

/-- Result type for each `LatencyForestOp V`. -/
abbrev LatencyForestOp.Result {V : Type} : LatencyForestOp V → Type
  | .eaQuery _ _ _ => ExtInt
  | .ldQuery _ _ _ => ExtInt
  | .reachQuery _ _ _ _ => Bool
  | .addSingleton _ => Unit
  | .delSingleton _ => Unit
  | .addLabel _ _ _ => Unit
  | .delLabel _ _ _ => Unit
  | .link _ _ _ _ => Unit
  | .cut _ => Unit

/-- Pure abstract transition function on `DynamicLatencyForestState V`. -/
@[expose] noncomputable def latencyForestStep (S : DynamicLatencyForestState V) :
    (o : LatencyForestOp V) → DynamicLatencyForestState V × o.Result
  | .eaQuery u v t => (S, latEA S.F u v t)
  | .ldQuery u v t => (S, latLD S.F u v t)
  | .reachQuery u v t_d t_a =>
    (S, @decide (LatencyTemporalReachable S.F u v t_d t_a) (Classical.propDecidable _))
  | .addSingleton u => (S.addSingleton u, ())
  | .delSingleton u => (S.delSingleton u, ())
  | .addLabel u ℓ α => (S.addLabel u ℓ α, ())
  | .delLabel u ℓ α => (S.delLabel u ℓ α, ())
  | .link u v ℓ α => (S.link u v ℓ α, ())
  | .cut u => (S.cut u, ())

/-- Admissibility precondition for the incremental latency temporal forest (`main.tex:501-505`):
supports all queries, `addSingleton`, `addLabel` (`ℓ ≤ α`), and `link` (`ℓ ≤ α`). -/
@[expose] def latencyForestIncValid (S : DynamicLatencyForestState V) : LatencyForestOp V → Prop
  | .eaQuery _ _ _ => True
  | .ldQuery _ _ _ => True
  | .reachQuery _ _ _ _ => True
  | .addSingleton u => u ∉ S.F.forest.verts
  | .delSingleton _ => False
  | .addLabel u ℓ α => S.F.forest.parent u ≠ none ∧ ℓ ≤ α ∧ (ℓ, α) ∉ S.F.labels u
  | .delLabel _ _ _ => False
  | .link u v ℓ α =>
    u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧
      S.F.forest.parent u = none ∧ S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α
  | .cut _ => False

/-- Admissibility precondition for the decremental latency temporal forest (`main.tex:501-505`):
supports all queries, `delSingleton`, `delLabel` (retaining `≥ 1` label), and `cut`. -/
@[expose] def latencyForestDecValid (S : DynamicLatencyForestState V) : LatencyForestOp V → Prop
  | .eaQuery _ _ _ => True
  | .ldQuery _ _ _ => True
  | .reachQuery _ _ _ _ => True
  | .addSingleton _ => False
  | .delSingleton u =>
    u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧ ∀ x, S.F.forest.parent x ≠ some u
  | .addLabel _ _ _ => False
  | .delLabel u ℓ α =>
    S.F.forest.parent u ≠ none ∧ (ℓ, α) ∈ S.F.labels u ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty
  | .link _ _ _ _ => False
  | .cut u => S.F.forest.parent u ≠ none ∧ (S.F.labels u).card = 1

end LatencyForestInfra

/-- Incremental `StateTransitionSpec` for Theorem 3
(`\\label{thm:incremental_decremantal_latencies}`). -/
noncomputable abbrev latencyForestIncSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := DynamicLatencyForestState V) (Op := LatencyForestOp V)
    (Result := LatencyForestOp.Result) latencyForestStep latencyForestIncValid

/-- Decremental `StateTransitionSpec` for Theorem 3
(`\\label{thm:incremental_decremantal_latencies}`). -/
noncomputable abbrev latencyForestDecSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := DynamicLatencyForestState V) (Op := LatencyForestOp V)
    (Result := LatencyForestOp.Result) latencyForestStep latencyForestDecValid

/-- Lower specification: `((V_set, F_top), (copy_F, copy_negF))`. -/
noncomputable abbrev latencyForestLowerSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  product (product (vertexSetSpec V) (dwfSpec V))
    (product (latCopyLowerSpec V) (latCopyLowerSpec V))

/-- Lower charge for the dynamic latency temporal forest data structure. -/
@[expose] noncomputable def latencyForestLowerCharge (V : Type) [LinearOrder V] :
    (latencyForestLowerSpec V).State → (latencyForestLowerSpec V).Op → ℕ :=
  productCharge (productCharge (vertexSetCharge (V := V)) (dwfCharge (K := V)))
    (productCharge (latCopyCharge V) (latCopyCharge V))

/-- Concrete lower implementation via `productImpl`. -/
noncomputable def latencyForestLowerImpl (V : Type) [LinearOrder V] :=
  productImpl (productImpl (vertexSetImpl V) (dwfSemanticImpl V))
    (productImpl (latCopyImpl V) (latCopyImpl V))

theorem latencyForestLowerImpl_bound (V : Type) [LinearOrder V] :
    Bound (latencyForestLowerImpl V) id (latencyForestLowerCharge V) :=
  productBound (productBound (vertexSetImpl_bound V) (dwfSemanticImpl_bound V))
    (productBound (latCopyImpl_bound V) (latCopyImpl_bound V))

theorem latencyForestLowerImpl_rep_eq (V : Type) [LinearOrder V]
    {e c : (latencyForestLowerSpec V).State}
    (hr : (latencyForestLowerImpl V).rep e c) : e = c := by
  unfold latencyForestLowerImpl at hr
  rw [productImpl_rep_iff, productImpl_rep_iff, productImpl_rep_iff,
    vertexSetImpl_rep_iff, dwfSemanticImpl_rep_iff] at hr
  exact Prod.ext (Prod.ext hr.1.1 hr.1.2)
    (Prod.ext (latCopyImpl_rep_eq V hr.2.1) (latCopyImpl_rep_eq V hr.2.2))

/-- Linear space measure `|V| + |V(F_top)| + space(copy_F) + space(copy_negF) ≤ n + 12 * M`. -/
@[expose] def latencyForestSpace (V : Type) [LinearOrder V]
    (e : (latencyForestLowerSpec V).State) : ℕ :=
  vertexSetSpace e.1.1 + dwfSpace e.1.2 + latCopySpace V e.2.1 + latCopySpace V e.2.2

section LatencyForestInfra

variable {V : Type} [LinearOrder V]

/-! ### Component Lifters & Coupling Invariant -/

/-- Lift a vertex-set client into `latencyForestLowerSpec V`. -/
noncomputable def lfLiftV {α : Type} (p : (vertexSetSpec V).Client α) :
    (latencyForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inl (Sum.inl o)) (fun _ => rfl) p

/-- Lift a Top-Tree (`F_top`) client into `latencyForestLowerSpec V`. -/
noncomputable def lfLiftTop {α : Type} (p : (dwfSpec V).Client α) :
    (latencyForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inl (Sum.inr o)) (fun _ => rfl) p

/-- Lift a forward-copy (`copy_F`) client into `latencyForestLowerSpec V`. -/
noncomputable def lfLiftC1 {α : Type} (p : (latCopyLowerSpec V).Client α) :
    (latencyForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inr (Sum.inl o)) (fun _ => rfl) p

/-- Lift a negated-copy (`copy_negF`) client into `latencyForestLowerSpec V`. -/
noncomputable def lfLiftC2 {α : Type} (p : (latCopyLowerSpec V).Client α) :
    (latencyForestLowerSpec V).Client α :=
  liftClient (fun o => Sum.inr (Sum.inr o)) (fun _ => rfl) p

/-- Abstract state extraction from `((V_set, F_top), (copy_F, copy_negF))`. -/
noncomputable def latencyForestAbs (e : (latencyForestLowerSpec V).State) :
    DynamicLatencyForestState V :=
  @dite _
    (∀ v p, e.1.2.forest.parent v = some p →
      v ∈ e.1.1 ∧ p ∈ e.1.1 ∧ (e.2.1.2.1.setAt v).Nonempty ∧
      ∀ q ∈ e.2.1.2.1.setAt v, q.1 ≤ q.2)
    (Classical.propDecidable _)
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
            labels_empty_of_root := fun v hv => by dsimp only at hv; simp [hv]
            labels_valid := fun v q hq => by
              cases hp : e.1.2.forest.parent v with
              | none => simp [hp] at hq
              | some p =>
                simp only [hp, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte] at hq
                exact (h v p hp).2.2.2 q hq }
        edges_nonempty := fun v p hp => by dsimp only at hp; simp [hp, (h v p hp).2.2.1] })
    (fun _ => DynamicLatencyForestState.empty)

/-- Joint coupling invariant for a dynamic latency temporal forest state `S`. -/
@[expose] def latencyForestCoupled (S : DynamicLatencyForestState V)
    (e : (latencyForestLowerSpec V).State) : Prop :=
  e.1.1 = S.F.forest.verts ∧
  e.1.2 = nonIsolatedForest S.F.forest ∧
  latCopyInv S.F e.2.1 ∧
  latCopyInv S.F.neg e.2.2

/-- Lower-state invariant for the dynamic latency temporal forest refinements. -/
@[expose] def latencyForestInv (e : (latencyForestLowerSpec V).State) : Prop :=
  latencyForestCoupled (latencyForestAbs e) e

theorem latencyForestInv_iff (e : (latencyForestLowerSpec V).State) :
    latencyForestInv e ↔ latencyForestCoupled (latencyForestAbs e) e :=
  Iff.rfl

theorem lf_dite_true_eq {α : Sort*} {p : Prop} {inst : Decidable p} {t : p → α} {e : ¬p → α}
    (h : p) : (@dite α p inst t e) = t h :=
  dite_eq_left_of_eq_true (eq_true h)

theorem latencyForestAbs_of_coupled {S : DynamicLatencyForestState V}
    {e : (latencyForestLowerSpec V).State} (hc : latencyForestCoupled S e) :
    latencyForestAbs e = S := by
  obtain ⟨hV, hTop, hC1, _⟩ := hc
  have hcond : ∀ v p, e.1.2.forest.parent v = some p →
      v ∈ e.1.1 ∧ p ∈ e.1.1 ∧ (e.2.1.2.1.setAt v).Nonempty ∧
      ∀ q ∈ e.2.1.2.1.setAt v, q.1 ≤ q.2 := by
    intro v p hp
    rw [hTop, nonIsolatedForest_parent] at hp
    rw [hV, hC1.2.1 v]
    exact ⟨S.F.forest.mem_of_parent_some hp, S.F.forest.parent_mem hp, S.edges_nonempty v p hp,
      fun q hq => S.F.labels_valid v q hq⟩
  unfold latencyForestAbs
  rw [lf_dite_true_eq hcond]
  apply DynamicLatencyForestState.ext
  apply LatencyTemporalForest.ext
  · apply RootedForest.ext
    · exact hV
    · funext v; dsimp only; rw [hTop, nonIsolatedForest_parent]
  · funext v
    dsimp only
    rw [hTop, nonIsolatedForest_parent, hC1.2.1 v]
    cases hp : S.F.forest.parent v with
    | none => simp [S.F.labels_empty_of_root v hp]
    | some p => simp

theorem latencyForestSpace_le_of_coupled {S : DynamicLatencyForestState V}
    {e : (latencyForestLowerSpec V).State} (hc : latencyForestCoupled S e) :
    latencyForestSpace V e ≤ S.F.forest.verts.card + 12 * S.totalLabels := by
  obtain ⟨hV, hTop, hC1, hC2⟩ := hc
  unfold latencyForestSpace
  rw [vertexSetSpace_eq_card, dwfSpace_eq_card]
  have h1 : e.1.2.forest.verts.card ≤ 2 * S.F.totalLabels := by
    rw [hTop, nonIsolatedForest_verts]; exact S.activeVerts_card_le_two_mul_totalLabels
  have h2 := latCopySpace_le hC1
  have h3 := latCopySpace_le hC2
  have hM : S.F.neg.totalLabels = S.F.totalLabels := S.totalLabels_neg
  rw [DynamicLatencyForestState.totalLabels_eq]
  rw [hV]
  omega

/-! ### Query Clients & Unified Operation Methods -/

/-- General EA query client parameterized over lifted upward-EA and negated upward-LD
procedures (`main.tex:465, 546`). -/
noncomputable def lfComputeEA
    (upEA : V → ℕ → ExtInt → (latencyForestLowerSpec V).Client ExtInt)
    (upLDNeg : V → ℕ → ExtInt → (latencyForestLowerSpec V).Client ExtInt)
    (u v : V) (t : ExtInt) : (latencyForestLowerSpec V).Client ExtInt :=
  if u = v then pure t
  else
    (lfLiftTop ((dwfSpec V).call (.lca u v))).bind fun wOpt =>
      match wOpt with
      | none => pure ⊤
      | some w =>
        (lfLiftTop ((dwfSpec V).call (.depth w))).bind fun dw =>
          (if u = w then pure t
           else do
             let du ← lfLiftTop ((dwfSpec V).call (.depth u))
             upEA u (du - dw - 1) t).bind fun t₁ =>
            if w = v then pure t₁
            else do
              let dv ← lfLiftTop ((dwfSpec V).call (.depth v))
              let ld ← upLDNeg v (dv - dw - 1) (negExtInt t₁)
              pure (negExtInt ld)

/-- General reachability query client (`main.tex:469, 546`, with infinite-endpoint guards). -/
noncomputable def lfReachQuery (u v : V) (t_d t_a : ExtInt) :
    (latencyForestLowerSpec V).Client Bool :=
  if u = v then pure (decide (t_d ≤ t_a))
  else
    (lfLiftTop ((dwfSpec V).call (.lca u v))).bind fun wOpt =>
      match wOpt with
      | none => pure false
      | some w =>
        (lfLiftTop ((dwfSpec V).call (.depth w))).bind fun dw =>
          (if u = w then pure t_d
           else do
             let du ← lfLiftTop ((dwfSpec V).call (.depth u))
             lfLiftC1 (latCopyUpwardEA u (du - dw - 1) t_d)).bind fun ea =>
            (if w = v then pure t_a
             else do
               let dv ← lfLiftTop ((dwfSpec V).call (.depth v))
               let eaNeg ← lfLiftC2 (latCopyUpwardEA v (dv - dw - 1) (negExtInt t_a))
               pure (negExtInt eaNeg)).bind fun ld =>
              pure (decide (ea ≤ ld ∧ ea ≠ ⊤ ∧ ld ≠ ⊥))

end LatencyForestInfra

/-- Unified client program implementing any `LatencyForestOp V` on `latencyForestLowerSpec V`,
shared by incremental, decremental, and uniform-latency refinements. -/
@[expose] noncomputable def latencyForestOpClient (V : Type) [LinearOrder V] :
    (o : LatencyForestOp V) → (latencyForestLowerSpec V).Client o.Result
  | .eaQuery u v t =>
    lfComputeEA (fun a k s => lfLiftC1 (latCopyUpwardEA a k s))
      (fun a k s => lfLiftC2 (latCopyUpwardLD a k s)) u v t
  | .ldQuery u v t =>
    (lfComputeEA (fun a k s => lfLiftC2 (latCopyUpwardEA a k s))
      (fun a k s => lfLiftC1 (latCopyUpwardLD a k s)) v u (negExtInt t)).bind fun ea =>
      pure (negExtInt ea)
  | .reachQuery u v t_d t_a => lfReachQuery u v t_d t_a
  | .addSingleton u => lfLiftV ((vertexSetSpec V).call (.add u))
  | .delSingleton u => lfLiftV ((vertexSetSpec V).call (.del u))
  | .addLabel u ℓ α => do
    let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
      lfLiftC1 (latCopyInsertNode u v gv ℓ α)
      lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ))
  | .delLabel u ℓ α => do
    let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
      lfLiftC1 (latCopyRemoveNode u v gv ℓ α)
      lfLiftC2 (latCopyRemoveNode u v gv (-α) (-ℓ))
  | .link u v ℓ α => do
    let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
    lfLiftTop (topForestLink u v)
    lfLiftC1 (latCopyInsertNode u v gv ℓ α)
    lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ))
  | .cut u => do
    let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
    doOpt vOpt fun v => do
      let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
      lfLiftTop (topForestCut u)
      lfLiftC1 (latCopyCut u v gv)
      lfLiftC2 (latCopyCut u v gv)

section LatencyForestInfra

variable {V : Type} [LinearOrder V]

@[simp] theorem latencyForestOpClient_eaQuery (u v : V) (t : ExtInt) :
    latencyForestOpClient V (.eaQuery u v t) =
      lfComputeEA (fun a k s => lfLiftC1 (latCopyUpwardEA a k s))
        (fun a k s => lfLiftC2 (latCopyUpwardLD a k s)) u v t := rfl

@[simp] theorem latencyForestOpClient_ldQuery (u v : V) (t : ExtInt) :
    latencyForestOpClient V (.ldQuery u v t) =
      (lfComputeEA (fun a k s => lfLiftC2 (latCopyUpwardEA a k s))
        (fun a k s => lfLiftC1 (latCopyUpwardLD a k s)) v u (negExtInt t)).bind fun ea =>
        pure (negExtInt ea) := rfl

@[simp] theorem latencyForestOpClient_reachQuery (u v : V) (t_d t_a : ExtInt) :
    latencyForestOpClient V (.reachQuery u v t_d t_a) = lfReachQuery u v t_d t_a := rfl

@[simp] theorem latencyForestOpClient_addSingleton (u : V) :
    latencyForestOpClient V (.addSingleton u) = lfLiftV ((vertexSetSpec V).call (.add u)) := rfl

@[simp] theorem latencyForestOpClient_delSingleton (u : V) :
    latencyForestOpClient V (.delSingleton u) = lfLiftV ((vertexSetSpec V).call (.del u)) := rfl

@[simp] theorem latencyForestOpClient_addLabel (u : V) (ℓ α : ℤ) :
    latencyForestOpClient V (.addLabel u ℓ α) = (do
      let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
      doOpt vOpt fun v => do
        let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
        lfLiftC1 (latCopyInsertNode u v gv ℓ α)
        lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ))) := rfl

@[simp] theorem latencyForestOpClient_delLabel (u : V) (ℓ α : ℤ) :
    latencyForestOpClient V (.delLabel u ℓ α) = (do
      let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
      doOpt vOpt fun v => do
        let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
        lfLiftC1 (latCopyRemoveNode u v gv ℓ α)
        lfLiftC2 (latCopyRemoveNode u v gv (-α) (-ℓ))) := rfl

@[simp] theorem latencyForestOpClient_link (u v : V) (ℓ α : ℤ) :
    latencyForestOpClient V (.link u v ℓ α) = (do
      let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
      lfLiftTop (topForestLink u v)
      lfLiftC1 (latCopyInsertNode u v gv ℓ α)
      lfLiftC2 (latCopyInsertNode u v gv (-α) (-ℓ))) := rfl

@[simp] theorem latencyForestOpClient_cut (u : V) :
    latencyForestOpClient V (.cut u) = (do
      let vOpt ← lfLiftTop ((dwfSpec V).call (.parent u))
      doOpt vOpt fun v => do
        let gv ← lfLiftTop ((dwfSpec V).call (.parent v))
        lfLiftTop (topForestCut u)
        lfLiftC1 (latCopyCut u v gv)
        lfLiftC2 (latCopyCut u v gv)) := rfl

/-! ### Lifted `CostHoare` Rules & Query Verification -/

private theorem lfLift_costHoare {D : StateTransitionSpec.{0, 0, 0}} {α : Type}
    {fD : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn fD]
    {cD : D.State → D.Op → ℕ}
    {proj : (latencyForestLowerSpec V).State → D.State}
    {upd : (latencyForestLowerSpec V).State → D.State → (latencyForestLowerSpec V).State}
    {inj : D.Op → (latencyForestLowerSpec V).Op}
    (hres : ∀ o, (latencyForestLowerSpec V).Result (inj o) = D.Result o)
    (hstepS : ∀ e o, ((latencyForestLowerSpec V).stepFn e (inj o)).1 = upd e (fD (proj e) o).1)
    (hstepR : ∀ e o, hres o ▸ ((latencyForestLowerSpec V).stepFn e (inj o)).2 = (fD (proj e) o).2)
    (hval : ∀ e o, (latencyForestLowerSpec V).valid e (inj o) ↔ D.valid (proj e) o)
    (hcharge : ∀ e o, latencyForestLowerCharge V e (inj o) = cD (proj e) o)
    (hproj_upd : ∀ e d, proj (upd e d) = d)
    (hupd_upd : ∀ e d₁ d₂, upd (upd e d₁) d₂ = upd e d₂)
    (hupd_proj : ∀ e, upd e (proj e) = e)
    {pre : D.State → Prop} {post : α → D.State → Prop} {bud : D.State → ℕ} {p : D.Client α}
    (H : D.CostHoare cD pre p post bud)
    (frame : (latencyForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (upd e d)) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (fun e => pre (proj e) ∧ frame e)
      (liftClient inj hres p)
      (fun a e' => post a (proj e') ∧ frame e')
      (fun e => bud (proj e)) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hcall := fun e hp => liftClient_costHoare (E := latencyForestLowerSpec V)
    (proj := proj) (upd := upd) (inj := inj) (hres := hres) (cE := latencyForestLowerCharge V)
    hstepS hstepR hval hcharge hproj_upd hupd_upd hupd_proj H e hp
  refine ⟨fun e ⟨hp, hf⟩ => ?_, fun e ⟨hp, _⟩ => (hcall e hp).2.2.2⟩
  obtain ⟨hv, hpost, hst, _⟩ := hcall e hp
  exact ⟨hv, by rw [hst, hproj_upd]; exact ⟨hpost, hframe e _ hf⟩⟩

theorem lfLiftV_costHoare {α : Type} {pre : (vertexSetSpec V).State → Prop}
    {post : α → (vertexSetSpec V).State → Prop} {bud : (vertexSetSpec V).State → ℕ}
    {p : (vertexSetSpec V).Client α}
    (H : (vertexSetSpec V).CostHoare (vertexSetCharge (V := V)) pre p post bud)
    (frame : (latencyForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame ((d, e.1.2), e.2)) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (fun e => pre e.1.1 ∧ frame e)
      (lfLiftV p)
      (fun a e' => post a e'.1.1 ∧ frame e')
      (fun e => bud e.1.1) :=
  lfLift_costHoare (proj := fun e => e.1.1) (upd := fun e d => ((d, e.1.2), e.2))
    (inj := fun o => Sum.inl (Sum.inl o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

theorem lfLiftTop_costHoare {α : Type} {pre : (dwfSpec V).State → Prop}
    {post : α → (dwfSpec V).State → Prop} {bud : (dwfSpec V).State → ℕ}
    {p : (dwfSpec V).Client α}
    (H : (dwfSpec V).CostHoare (dwfCharge (K := V)) pre p post bud)
    (frame : (latencyForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame ((e.1.1, d), e.2)) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (fun e => pre e.1.2 ∧ frame e)
      (lfLiftTop p)
      (fun a e' => post a e'.1.2 ∧ frame e')
      (fun e => bud e.1.2) :=
  lfLift_costHoare (proj := fun e => e.1.2) (upd := fun e d => ((e.1.1, d), e.2))
    (inj := fun o => Sum.inl (Sum.inr o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

theorem lfLiftC1_costHoare {α : Type} {pre : (latCopyLowerSpec V).State → Prop}
    {post : α → (latCopyLowerSpec V).State → Prop} {bud : (latCopyLowerSpec V).State → ℕ}
    {p : (latCopyLowerSpec V).Client α}
    (H : (latCopyLowerSpec V).CostHoare (latCopyCharge V) pre p post bud)
    (frame : (latencyForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (e.1, (d, e.2.2))) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (fun e => pre e.2.1 ∧ frame e)
      (lfLiftC1 p)
      (fun a e' => post a e'.2.1 ∧ frame e')
      (fun e => bud e.2.1) :=
  lfLift_costHoare (proj := fun e => e.2.1) (upd := fun e d => (e.1, (d, e.2.2)))
    (inj := fun o => Sum.inr (Sum.inl o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

theorem lfLiftC2_costHoare {α : Type} {pre : (latCopyLowerSpec V).State → Prop}
    {post : α → (latCopyLowerSpec V).State → Prop} {bud : (latCopyLowerSpec V).State → ℕ}
    {p : (latCopyLowerSpec V).Client α}
    (H : (latCopyLowerSpec V).CostHoare (latCopyCharge V) pre p post bud)
    (frame : (latencyForestLowerSpec V).State → Prop)
    (hframe : ∀ e d, frame e → frame (e.1, (e.2.1, d))) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (fun e => pre e.2.2 ∧ frame e)
      (lfLiftC2 p)
      (fun a e' => post a e'.2.2 ∧ frame e')
      (fun e => bud e.2.2) :=
  lfLift_costHoare (proj := fun e => e.2.2) (upd := fun e d => (e.1, (e.2.1, d)))
    (inj := fun o => Sum.inr (Sum.inr o)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    H frame hframe

theorem lfTop_read_costHoare (S : DynamicLatencyForestState V) (o : DynamicWeightedForestOp V)
    (hread : ∀ W, W = nonIsolatedForest S.F.forest → dwfValid W o ∧ (dwfStep W o).1 = W)
    (val : o.Result) (hval : (dwfStep (nonIsolatedForest S.F.forest) o).2 = val) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (latencyForestCoupled S)
      (lfLiftTop ((dwfSpec V).call o))
      (fun r e' => r = val ∧ latencyForestCoupled S e')
      (fun _ => 2 * logBound S.totalLabels) := by
  have hinner : (dwfSpec V).CostHoare (dwfCharge (K := V))
      (fun W => W = nonIsolatedForest S.F.forest)
      ((dwfSpec V).call o)
      (fun r W' => r = val ∧ W' = nonIsolatedForest S.F.forest)
      (fun _ => 2 * logBound S.totalLabels) :=
    (StateTransitionSpec.CostHoare.call_ofFn (D := dwfSpec V) (charge := dwfCharge (K := V)) o
      fun W hW => by
        subst hW
        exact ⟨(hread _ rfl).1, hval, (hread _ rfl).2⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun W hW => by
        subst hW
        rw [dwfCharge_eq_logBound, nonIsolatedForest_verts]
        have h1 := logBound_mono S.activeVerts_card_le_two_mul_totalLabels
        have h2 := logBound_two_mul_le S.totalLabels
        have h3 := one_le_logBound S.totalLabels
        omega
  exact (lfLiftTop_costHoare hinner
    (fun e => e.1.1 = S.F.forest.verts ∧ latCopyInv S.F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
    (fun _ _ h => h)).consequence
    (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩)
    (fun _ _ ⟨⟨hr, h2⟩, h1, h3, h4⟩ => ⟨hr, h1, h2, h3, h4⟩)
    (fun _ _ => le_rfl)

theorem lfComputeEA_spec (S : DynamicLatencyForestState V) (G : LatencyTemporalForest V)
    (hfor : G.forest = S.F.forest)
    (upEA : V → ℕ → ExtInt → (latencyForestLowerSpec V).Client ExtInt)
    (upLDNeg : V → ℕ → ExtInt → (latencyForestLowerSpec V).Client ExtInt)
    (hEA : ∀ a b s, G.forest.IsProperAncestor b a →
      StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
        (upEA a (G.forest.depth a - G.forest.depth b - 1) s)
        (fun r e' => r = latEA G a b s ∧ latencyForestCoupled S e')
        (fun _ => 3 * logBound S.totalLabels))
    (hLD : ∀ a b s, G.forest.IsProperAncestor b a →
      StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
        (upLDNeg a (G.forest.depth a - G.forest.depth b - 1) s)
        (fun r e' => r = latLD G.neg a b s ∧ latencyForestCoupled S e')
        (fun _ => 12 * logBound S.maxEdgeLabels * logBound S.totalLabels))
    (u v : V) (t : ExtInt) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (latencyForestCoupled S)
      (lfComputeEA upEA upLDNeg u v t)
      (fun r e' => r = latEA G u v t ∧ latencyForestCoupled S e')
      (fun _ => 25 * logBound S.maxEdgeLabels * logBound S.totalLabels) := by
  have h1L := one_le_logBound S.maxEdgeLabels
  have h1M := one_le_logBound S.totalLabels
  have hM_le : logBound S.totalLabels ≤ logBound S.maxEdgeLabels * logBound S.totalLabels :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h25 : 25 * logBound S.maxEdgeLabels * logBound S.totalLabels =
      25 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
  have h23 : 23 * logBound S.maxEdgeLabels * logBound S.totalLabels =
      23 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
  have h21 : 21 * logBound S.maxEdgeLabels * logBound S.totalLabels =
      21 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
  have h16 : 16 * logBound S.maxEdgeLabels * logBound S.totalLabels =
      16 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
  have h12 : 12 * logBound S.maxEdgeLabels * logBound S.totalLabels =
      12 * (logBound S.maxEdgeLabels * logBound S.totalLabels) := by ring
  unfold lfComputeEA
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]
    exact (StateTransitionSpec.CostHoare.pure t fun _ h => ⟨(latEA_self G u t).symm, h⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  · simp only [huv, ↓reduceIte]
    have hlca := lfTop_read_costHoare S (.lca u v) (fun _ _ => ⟨trivial, rfl⟩)
      (S.F.forest.lca u v) (by rw [dwfStep_lca, lca_nonIsolatedForest _])
    refine costHoare_bind_val hlca
      (next := fun _ => 23 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
      (fun _ _ _ _ => by omega)
    cases hw : S.F.forest.lca u v with
    | none =>
      have hnr : G.forest.rootOf u ≠ G.forest.rootOf v :=
        hfor ▸ S.F.forest.lca_eq_none_iff.mp hw
      have htop : latEA G u v t = ⊤ :=
        (latEA_eq_top_iff G huv t).mpr fun π =>
          (hnr (G.forest.reachable_iff_rootOf_eq.mp ⟨π.walk⟩)).elim
      exact (StateTransitionSpec.CostHoare.pure ⊤ fun _ h => ⟨htop.symm, h⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some w =>
      have hwG : G.forest.lca u v = some w := hfor ▸ hw
      have hroot : G.forest.rootOf u = G.forest.rootOf v := by
        by_contra hne
        have hnone := G.forest.lca_eq_none_iff.mpr hne; rw [hwG] at hnone; cases hnone
      have hw_mem : w ∈ (G.forest.pathBetween hroot).support :=
        G.forest.lca_mem_pathBetween_support hwG hroot
      have hsplit : latEA G u v t = latEA G w v (latEA G u w t) := latEA_split G hroot hw_mem t
      have hwu : G.forest.IsAncestor w u := (G.forest.lca_eq_some_iff.mp hwG).1
      have hwv : G.forest.IsAncestor w v := (G.forest.lca_eq_some_iff.mp hwG).2.1
      let dwVal := S.F.forest.depth w
      have hdw := lfTop_read_costHoare S (.depth w) (fun _ _ => ⟨trivial, rfl⟩) dwVal
        (by rw [dwfStep_depth, depth_nonIsolatedForest])
      refine costHoare_bind_val hdw
        (next := fun _ => 21 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      have hpart1 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (if u = w then pure t
           else do
             let du ← lfLiftTop ((dwfSpec V).call (.depth u))
             upEA u (du - dwVal - 1) t)
          (fun r e' => r = latEA G u w t ∧ latencyForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t fun _ h =>
            ⟨(latEA_self G u t).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [huw, ↓reduceIte]
          have hanc_wu : G.forest.IsProperAncestor w u :=
            G.forest.isProperAncestor_iff.mpr ⟨hwu, Ne.symm huw⟩
          have hdu := lfTop_read_costHoare S (.depth u) (fun _ _ => ⟨trivial, rfl⟩)
            (S.F.forest.depth u) (by rw [dwfStep_depth, depth_nonIsolatedForest])
          refine costHoare_bind_val hdu (next := fun _ => 3 * logBound S.totalLabels) ?_
            (fun _ _ _ _ => by omega)
          have hdep_eq :
              S.F.forest.depth u - dwVal - 1 = G.forest.depth u - G.forest.depth w - 1 := by
            dsimp only [dwVal]; rw [hfor]
          rw [hdep_eq]
          exact hEA u w t hanc_wu
      refine costHoare_bind_val hpart1
        (next := fun _ => 16 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      by_cases hwv_eq : w = v
      · subst hwv_eq; simp only [↓reduceIte]
        exact (StateTransitionSpec.CostHoare.pure _ fun _ h =>
          ⟨by rw [hsplit, latEA_self], h⟩).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      · simp only [hwv_eq, ↓reduceIte]
        have hanc_wv : G.forest.IsProperAncestor w v :=
          G.forest.isProperAncestor_iff.mpr ⟨hwv, hwv_eq⟩
        have hdv := lfTop_read_costHoare S (.depth v) (fun _ _ => ⟨trivial, rfl⟩)
          (S.F.forest.depth v) (by rw [dwfStep_depth, depth_nonIsolatedForest])
        refine costHoare_bind_val hdv
          (next := fun _ => 12 * logBound S.maxEdgeLabels * logBound S.totalLabels) ?_
          (fun _ _ _ _ => by omega)
        have hdep_eq :
            S.F.forest.depth v - dwVal - 1 = G.forest.depth v - G.forest.depth w - 1 := by
          dsimp only [dwVal]; rw [hfor]
        rw [hdep_eq]
        refine costHoare_bind_val (hLD v w (negExtInt (latEA G u w t)) hanc_wv)
          (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
        exact StateTransitionSpec.CostHoare.pure _ fun _ h => by
          refine ⟨?_, h⟩
          rw [hsplit, lat_lemma_LD_eq_minusEA G.neg v w (negExtInt (latEA G u w t)),
            G.neg_neg, negExtInt_negExtInt, negExtInt_negExtInt]

theorem lfReachQuery_spec (S : DynamicLatencyForestState V) (u v : V) (t_d t_a : ExtInt) :
    StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
      (latencyForestCoupled S)
      (lfReachQuery u v t_d t_a)
      (fun r e' =>
        r = @decide (LatencyTemporalReachable S.F u v t_d t_a) (Classical.propDecidable _) ∧
        latencyForestCoupled S e')
      (fun _ => 15 * logBound S.totalLabels) := by
  unfold lfReachQuery
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]
    exact (StateTransitionSpec.CostHoare.pure _ fun _ h => by
      refine ⟨Bool.eq_iff_iff.mpr ?_, h⟩
      simp only [decide_eq_true_eq, latencyTemporalReachable_iff, ↓reduceIte]).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  · simp only [huv, ↓reduceIte]
    have hlca := lfTop_read_costHoare S (.lca u v) (fun _ _ => ⟨trivial, rfl⟩)
      (S.F.forest.lca u v) (by rw [dwfStep_lca, lca_nonIsolatedForest _])
    refine costHoare_bind_val hlca (next := fun _ => 13 * logBound S.totalLabels) ?_
      (fun _ _ _ _ => by omega)
    cases hw : S.F.forest.lca u v with
    | none =>
      refine (StateTransitionSpec.CostHoare.pure false fun _ h => by
        refine ⟨Bool.eq_iff_iff.mpr ?_, h⟩
        simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]
        rw [latTemporalReachable_iff_lca S.F huv]
        rintro ⟨w, hw', _⟩; rw [hw] at hw'; cases hw').consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some w =>
      have hwu : S.F.forest.IsAncestor w u := (S.F.forest.lca_eq_some_iff.mp hw).1
      have hwv : S.F.forest.IsAncestor w v := (S.F.forest.lca_eq_some_iff.mp hw).2.1
      let dwVal := S.F.forest.depth w
      have hdw := lfTop_read_costHoare S (.depth w) (fun _ _ => ⟨trivial, rfl⟩) dwVal
        (by rw [dwfStep_depth, depth_nonIsolatedForest])
      refine costHoare_bind_val hdw (next := fun _ => 11 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      have hea : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (if u = w then pure t_d
           else do
             let du ← lfLiftTop ((dwfSpec V).call (.depth u))
             lfLiftC1 (latCopyUpwardEA u (du - dwVal - 1) t_d))
          (fun r e' => r = latEA S.F u w t_d ∧ latencyForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t_d fun _ h =>
            ⟨(latEA_self S.F u t_d).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [huw, ↓reduceIte]
          have hanc_wu : S.F.forest.IsProperAncestor w u :=
            S.F.forest.isProperAncestor_iff.mpr ⟨hwu, Ne.symm huw⟩
          have hdu := lfTop_read_costHoare S (.depth u) (fun _ _ => ⟨trivial, rfl⟩)
            (S.F.forest.depth u) (by rw [dwfStep_depth, depth_nonIsolatedForest])
          refine costHoare_bind_val hdu (next := fun _ => 3 * logBound S.totalLabels) ?_
            (fun _ _ _ _ => by omega)
          exact (lfLiftC1_costHoare (latCopyUpwardEA_spec S.F hanc_wu t_d)
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv S.F.neg e.2.2)
            (fun _ _ h => h)).consequence
            (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
            (fun _ _ ⟨⟨hr, h3⟩, h1, h2, h4⟩ => ⟨hr, h1, h2, h3, h4⟩) (fun _ _ => le_rfl)
      refine costHoare_bind_val hea (next := fun _ => 5 * logBound S.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      have hld : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
          (latencyForestCoupled S)
          (if w = v then pure t_a
           else do
             let dv ← lfLiftTop ((dwfSpec V).call (.depth v))
             let eaNeg ← lfLiftC2 (latCopyUpwardEA v (dv - dwVal - 1) (negExtInt t_a))
             pure (negExtInt eaNeg))
          (fun r e' => r = latLD S.F w v t_a ∧ latencyForestCoupled S e')
          (fun _ => 5 * logBound S.totalLabels) := by
        by_cases hwv_eq : w = v
        · subst hwv_eq; simp only [↓reduceIte]
          exact (StateTransitionSpec.CostHoare.pure t_a fun _ h =>
            ⟨(latLD_self S.F w t_a).symm, h⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · simp only [hwv_eq, ↓reduceIte]
          have hanc_wv : S.F.neg.forest.IsProperAncestor w v :=
            S.F.forest.isProperAncestor_iff.mpr ⟨hwv, hwv_eq⟩
          have hdv := lfTop_read_costHoare S (.depth v) (fun _ _ => ⟨trivial, rfl⟩)
            (S.F.forest.depth v) (by rw [dwfStep_depth, depth_nonIsolatedForest])
          have hM_neg : S.F.neg.totalLabels = S.totalLabels := S.totalLabels_neg
          have hup : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
              (latencyForestCoupled S)
              (lfLiftC2 (latCopyUpwardEA v (S.F.forest.depth v - dwVal - 1) (negExtInt t_a)))
              (fun r e' => r = latEA S.F.neg v w (negExtInt t_a) ∧ latencyForestCoupled S e')
              (fun _ => 3 * logBound S.totalLabels) :=
            (lfLiftC2_costHoare (latCopyUpwardEA_spec S.F.neg hanc_wv (negExtInt t_a))
              (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
                latCopyInv S.F e.2.1)
              (fun _ _ h => h)).consequence
              (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
              (fun _ _ ⟨⟨hr, h4⟩, h1, h2, h3⟩ => ⟨hr, h1, h2, h3, h4⟩)
              (fun _ _ => by rw [hM_neg])
          refine costHoare_bind_val hdv (next := fun _ => 3 * logBound S.totalLabels) ?_
            (fun _ _ _ _ => by omega)
          refine costHoare_bind_val hup (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
          exact StateTransitionSpec.CostHoare.pure _ fun _ h =>
            ⟨(lat_lemma_LD_eq_minusEA S.F w v t_a).symm, h⟩
      refine costHoare_bind_val hld (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
      exact StateTransitionSpec.CostHoare.pure _ fun _ h => by
        refine ⟨Bool.eq_iff_iff.mpr ?_, h⟩
        simp only [decide_eq_true_eq]
        rw [latTemporalReachable_iff_lca S.F huv]
        constructor
        · intro hcond; exact ⟨w, hw, hcond⟩
        · rintro ⟨w', hw', hcond⟩
          have heq : w' = w := Option.some.inj (hw'.symm.trans hw)
          exact heq ▸ hcond

/-! ### Auxiliary-Forest Equality under Isolated Vertex Operations -/

theorem ofLatAuxForest_eq_of_same {G₁ G₂ : LatencyTemporalForest V}
    (hnodes : latAuxNodes G₁ = latAuxNodes G₂)
    (hp : ∀ x, G₁.forest.parent x = G₂.forest.parent x)
    (hl : ∀ x, G₁.labels x = G₂.labels x) :
    WeightedRootedForest.ofLatAuxForest G₁ = WeightedRootedForest.ofLatAuxForest G₂ ∧
    (∀ y, latAuxBlock G₁ y = latAuxBlock G₂ y) ∧
    (∀ y, latHeads G₁ y = latHeads G₂ y) ∧
    latAllHeads G₁ = latAllHeads G₂ ∧
    latAllRedOrRoot G₁ = latAllRedOrRoot G₂ := by
  have hblk : ∀ y, latAuxBlock G₁ y = latAuxBlock G₂ y := fun y => by
    ext a; simp [mem_latAuxBlock_iff, hp, hl]
  have hsig : ∀ a, latSigma G₁ a = latSigma G₂ a := fun a => by
    by_cases ha : a ∈ latAuxNodes G₂
    · have ha₁ : a ∈ latAuxNodes G₁ := hnodes.symm ▸ ha
      cases hpa : G₂.forest.parent a.vertex with
      | none =>
        have hlv := G₂.labels_empty_of_root _ hpa
        have hmem := ((mem_latAuxNodes_iff G₂).mp ha).2
        rw [hlv] at hmem; exact (Finset.notMem_empty _ hmem).elim
      | some v =>
        have hpa₁ : G₁.forest.parent a.vertex = some v := (hp _).trans hpa
        cases hpv : G₂.forest.parent v with
        | none =>
          rw [latSigma_of_parent_root G₁ ha₁ hpa₁ ((hp _).trans hpv),
            latSigma_of_parent_root G₂ ha hpa hpv, hblk v]
        | some w =>
          rw [latSigma_of_parent_nonroot G₁ ha₁ hpa₁ ((hp _).trans hpv),
            latSigma_of_parent_nonroot G₂ ha hpa hpv, hblk v, hl v]
    · rw [latSigma_of_notMem G₁ (by rwa [hnodes]), latSigma_of_notMem G₂ ha]
  have hhead_iff : ∀ a, latIsHead G₁ a ↔ latIsHead G₂ a := fun a => by
    rw [latIsHead_iff, latIsHead_iff, hnodes]
    constructor <;> rintro ⟨ha, hw⟩ <;> refine ⟨ha, fun b hb => ?_⟩
    · have := hw b ((hsig a).trans hb); rwa [latEdgeWeight_eq, hp, hp, ← latEdgeWeight_eq] at this
    · have := hw b ((hsig a).symm.trans hb)
      rwa [latEdgeWeight_eq, ← hp, ← hp, ← latEdgeWeight_eq] at this
  refine ⟨?_, hblk, fun y => ?_, ?_, ?_⟩
  · apply WeightedRootedForest.ext
    · apply RootedForest.ext
      · change (latAuxForest G₁).verts = (latAuxForest G₂).verts
        rw [latAuxForest_verts, latAuxForest_verts, hnodes]
      · funext a; change (latAuxForest G₁).parent a = (latAuxForest G₂).parent a
        rw [latAuxForest_parent, latAuxForest_parent, hsig]
    · funext a
      change (match latSigma G₁ a with | none => 0 | some b => latEdgeWeight G₁ a b) =
        (match latSigma G₂ a with | none => 0 | some b => latEdgeWeight G₂ a b)
      rw [hsig]
      cases latSigma G₂ a with
      | none => rfl
      | some b => simp only [latEdgeWeight_eq, hp]
  · ext a; simp [mem_latHeads_iff, hblk y, hhead_iff a]
  · ext a; simp [mem_latAllHeads_iff, hnodes, hhead_iff a]
  · ext a; simp only [mem_latAllRedOrRoot_iff, hnodes, hsig, latEdgeWeight_eq, hp]

/-! ### Explicit Construction (`main.tex:501-505, 585, 604-607`) -/

/-- Build `dictD` (dual departure/arrival AVL trees per vertex) for `F : LatencyTemporalForest V`.
-/
noncomputable def buildLatDictD (F : LatencyTemporalForest V) : LatencyDictFamilyState V where
  keys := F.forest.verts
  depTrees v :=
    if v ∈ F.forest.verts then avlOfList ((F.labels v).toList.map toLex) else .nil
  arrTrees v :=
    if v ∈ F.forest.verts then
      avlOfList ((F.labels v).toList.map (fun p => toLex (p.2, p.1)))
    else .nil
  depValid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  arrValid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  synced v := by
    by_cases hv : v ∈ F.forest.verts
    · simp only [hv, ↓reduceIte, avlOfList_elements]
      ext p; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨toLex (q.2, q.1), ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨toLex q, ⟨q, hq, rfl⟩, rfl⟩
    · simp [hv]
  empty_of_notMem v hv := by simp [hv]
  cursor := .nil
  cursorValid := valid_nil

/-- Build `dictB` (`ℬ_v`) for `F : LatencyTemporalForest V`. -/
noncomputable def buildLatDictB (F : LatencyTemporalForest V) :
    AVLDictFamilyState V (LatNode V) where
  keys := F.forest.verts
  trees v := if v ∈ F.forest.verts then avlOfList (latAuxBlock F v).toList else .nil
  valid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  empty_of_notMem v hv := by simp [hv]
  cursor := .nil
  cursorValid := valid_nil

/-- Build `dictH` (`ℋ_v`) for `F : LatencyTemporalForest V`. -/
noncomputable def buildLatDictH (F : LatencyTemporalForest V) :
    AVLDictFamilyState V (LatNode V) where
  keys := F.forest.verts
  trees v := if v ∈ F.forest.verts then avlOfList (latHeads F v).toList else .nil
  valid v := by split_ifs <;> [exact avlOfList_valid _; exact valid_nil]
  empty_of_notMem v hv := by simp [hv]
  cursor := .nil
  cursorValid := valid_nil

/-- Construct the full lower state for any `S : DynamicLatencyForestState V`. -/
noncomputable def buildLatencyForest (S : DynamicLatencyForestState V) :
    (latencyForestLowerSpec V).State :=
  ((S.F.forest.verts, nonIsolatedForest S.F.forest),
   ((WeightedRootedForest.ofLatAuxForest S.F,
      (buildLatDictD S.F, (buildLatDictB S.F, buildLatDictH S.F))),
    (WeightedRootedForest.ofLatAuxForest S.F.neg,
      (buildLatDictD S.F.neg, (buildLatDictB S.F.neg, buildLatDictH S.F.neg)))))

/-- Construction cost for one latency copy (`|V| + M` forest nodes + AVL build visits for
`D_v` (dep + arr), `ℬ_v`, and `ℋ_v`). -/
noncomputable def buildLatCopyCost (F : LatencyTemporalForest V) : ℕ :=
  F.forest.verts.card + F.totalLabels +
    F.forest.verts.sum (fun v => avlOfListVisits ((F.labels v).toList.map toLex)) +
    F.forest.verts.sum
      (fun v => avlOfListVisits ((F.labels v).toList.map (fun p => toLex (p.2, p.1)))) +
    F.forest.verts.sum (fun v => avlOfListVisits (latAuxBlock F v).toList) +
    F.forest.verts.sum (fun v => avlOfListVisits (latHeads F v).toList)

/-- Total construction cost for `buildLatencyForest S`. -/
noncomputable def buildLatencyForestCost (S : DynamicLatencyForestState V) : ℕ :=
  S.F.forest.verts.card + (activeVerts S.F.forest).card +
    buildLatCopyCost S.F + buildLatCopyCost S.F.neg

theorem buildLatencyForest_spec (S : DynamicLatencyForestState V) :
    latencyForestInv (buildLatencyForest S) ∧
    latencyForestAbs (buildLatencyForest S) = S ∧
    latencyForestSpace V (buildLatencyForest S) ≤ S.F.forest.verts.card + 12 * S.totalLabels ∧
    buildLatencyForestCost S ≤
      3 * S.F.forest.verts.card +
      8 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) ∧
    incPotential 52 S.F + incPotential 52 S.F.neg ≤
      104 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) ∧
    decPotential 72 S.F + decPotential 72 S.F.neg ≤
      144 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) := by
  have hcopy_inv : ∀ G : LatencyTemporalForest V,
      latCopyInv G (WeightedRootedForest.ofLatAuxForest G,
        (buildLatDictD G, (buildLatDictB G, buildLatDictH G))) := by
    intro G
    refine ⟨rfl, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · rw [LatencyDictFamilyState.setAt_eq_image]; unfold buildLatDictD; dsimp only
      by_cases hv : v ∈ G.forest.verts
      · simp only [hv, ↓reduceIte, avlOfList_elements]
        ext p; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hq
        · intro hp; exact ⟨toLex p, ⟨p, hp, rfl⟩, rfl⟩
      · simp [hv, G.labels_empty_of_root v (G.forest.parent_of_notMem v hv)]
    · rw [AVLDictFamilyState.setAt_eq_elements]; unfold buildLatDictB; dsimp only
      by_cases hv : v ∈ G.forest.verts
      · simp [hv, avlOfList_elements]
      · simp only [hv, ↓reduceIte, elements_nil]
        symm; rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact hv (G.forest.parent_mem ((mem_latAuxBlock_iff G).mp ha).1)
    · rw [AVLDictFamilyState.setAt_eq_elements]; unfold buildLatDictH; dsimp only
      by_cases hv : v ∈ G.forest.verts
      · simp [hv, avlOfList_elements]
      · simp only [hv, ↓reduceIte, elements_nil]
        symm; rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        exact hv
          (G.forest.parent_mem ((mem_latAuxBlock_iff G).mp ((mem_latHeads_iff G v a).mp ha).1).1)
  have hc : latencyForestCoupled S (buildLatencyForest S) :=
    ⟨rfl, rfl, hcopy_inv S.F, hcopy_inv S.F.neg⟩
  have habs := latencyForestAbs_of_coupled hc
  have hinv : latencyForestInv (buildLatencyForest S) := by
    unfold latencyForestInv; rw [habs]; exact hc
  have hspace := latencyForestSpace_le_of_coupled hc
  have hcopy_cost : ∀ Q : DynamicLatencyForestState V,
      buildLatCopyCost Q.F ≤ Q.F.forest.verts.card + Q.totalLabels +
        Q.totalLabels * (4 * Nat.log 2 (Q.maxEdgeLabels + 1)) +
        Q.totalLabels * (4 * Nat.log 2 (Q.maxBlockSize + 1)) := by
    intro Q
    unfold buildLatCopyCost
    rw [DynamicLatencyForestState.totalLabels_eq, DynamicLatencyForestState.maxEdgeLabels_eq]
    have hD_map : ∀ (f : ℤ × ℤ → ℤ ×ₗ ℤ),
        Q.F.forest.verts.sum (fun v => avlOfListVisits ((Q.F.labels v).toList.map f)) ≤
        Q.F.totalLabels * (2 * Nat.log 2 (Q.F.maxEdgeLabels + 1)) := by
      intro f
      rw [LatencyTemporalForest.totalLabels_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h1 := avlOfListVisits_le ((Q.F.labels v).toList.map f)
      rw [List.length_map, Finset.length_toList] at h1
      have hle : (Q.F.labels v).card ≤ Q.F.maxEdgeLabels := by
        rw [LatencyTemporalForest.maxEdgeLabels_eq]
        exact Finset.le_sup (f := fun x => (Q.F.labels x).card) hv
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle 1))))
    have hD1 := hD_map toLex
    have hD2 := hD_map (fun p => toLex (p.2, p.1))
    have hB_total : Q.F.forest.verts.sum (fun v => (latAuxBlock Q.F v).card) = Q.F.totalLabels := by
      have hdisj : ∀ x ∈ Q.F.forest.verts, ∀ y ∈ Q.F.forest.verts, x ≠ y →
          Disjoint (latAuxBlock Q.F x) (latAuxBlock Q.F y) := by
        intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a hax hay
        rw [mem_latAuxBlock_iff] at hax hay; rw [hax.1] at hay; exact hxy (Option.some.inj hay.1)
      rw [← Finset.card_biUnion hdisj, ← latAuxNodes_card Q.F]
      congr 1; ext a; simp only [Finset.mem_biUnion, mem_latAuxBlock_iff, mem_latAuxNodes_iff]
      constructor
      · rintro ⟨v, _, hp, hl⟩; exact ⟨Q.F.forest.mem_of_parent_some hp, hl⟩
      · rintro ⟨ha, hl⟩
        cases hp : Q.F.forest.parent a.vertex with
        | none => rw [Q.F.labels_empty_of_root _ hp] at hl; exact (Finset.notMem_empty _ hl).elim
        | some v => exact ⟨v, Q.F.forest.parent_mem hp, rfl, hl⟩
    have hB_sum : Q.F.forest.verts.sum (fun v => avlOfListVisits (latAuxBlock Q.F v).toList) ≤
        Q.F.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) := by
      rw [← hB_total, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h1 := avlOfListVisits_le (latAuxBlock Q.F v).toList
      rw [Finset.length_toList] at h1
      have hle : (latAuxBlock Q.F v).card ≤ Q.maxBlockSize := Q.card_latAuxBlock_le_maxBlockSize hv
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle 1))))
    have hH_sum : Q.F.forest.verts.sum (fun v => avlOfListVisits (latHeads Q.F v).toList) ≤
        Q.F.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) := by
      rw [← hB_total, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h1 := avlOfListVisits_le (latHeads Q.F v).toList
      rw [Finset.length_toList] at h1
      have hsub : (latHeads Q.F v).card ≤ (latAuxBlock Q.F v).card :=
        Finset.card_le_card (latHeads_subset_latAuxBlock Q.F v)
      have hle : (latHeads Q.F v).card ≤ Q.maxBlockSize :=
        hsub.trans (Q.card_latAuxBlock_le_maxBlockSize hv)
      calc avlOfListVisits (latHeads Q.F v).toList
          ≤ (latHeads Q.F v).card * (2 * Nat.log 2 ((latHeads Q.F v).card + 1)) := h1
        _ ≤ (latAuxBlock Q.F v).card * (2 * Nat.log 2 (Q.maxBlockSize + 1)) :=
            Nat.mul_le_mul hsub (Nat.mul_le_mul_left _
              (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle 1)))
    have hmulL : Q.F.totalLabels * (4 * Nat.log 2 (Q.F.maxEdgeLabels + 1)) =
        Q.F.totalLabels * (2 * Nat.log 2 (Q.F.maxEdgeLabels + 1)) +
        Q.F.totalLabels * (2 * Nat.log 2 (Q.F.maxEdgeLabels + 1)) := by ring
    have hmulB : Q.F.totalLabels * (4 * Nat.log 2 (Q.maxBlockSize + 1)) =
        Q.F.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) +
        Q.F.totalLabels * (2 * Nat.log 2 (Q.maxBlockSize + 1)) := by ring
    omega
  have hcost : buildLatencyForestCost S ≤
      3 * S.F.forest.verts.card +
      8 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) := by
    unfold buildLatencyForestCost
    have hact := S.activeVerts_card_le_two_mul_totalLabels
    have h1 := hcopy_cost S
    have h2 : buildLatCopyCost S.F.neg ≤ S.F.forest.verts.card + S.totalLabels +
        S.totalLabels * (4 * Nat.log 2 (S.maxEdgeLabels + 1)) +
        S.totalLabels * (4 * Nat.log 2 (S.maxBlockSize + 1)) := by
      have h2' := hcopy_cost S.neg
      change buildLatCopyCost S.F.neg ≤ S.F.forest.verts.card + S.neg.totalLabels +
        S.neg.totalLabels * (4 * Nat.log 2 (S.neg.maxEdgeLabels + 1)) +
        S.neg.totalLabels * (4 * Nat.log 2 (S.neg.maxBlockSize + 1)) at h2'
      rwa [S.totalLabels_neg, S.maxEdgeLabels_neg, S.maxBlockSize_neg] at h2'
    have hmul : 8 * S.totalLabels *
        (Nat.log 2 (S.maxEdgeLabels + 1) + Nat.log 2 (S.maxBlockSize + 1) + 1) =
        2 * (S.totalLabels * (4 * Nat.log 2 (S.maxEdgeLabels + 1))) +
        2 * (S.totalLabels * (4 * Nat.log 2 (S.maxBlockSize + 1))) +
        8 * S.totalLabels := by ring
    omega
  have hinc_pot : incPotential 52 S.F + incPotential 52 S.F.neg ≤
      104 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) := by
    have h1 := incPotential_le_mul_log 52 S.F
    have h2 := incPotential_le_mul_log 52 S.F.neg
    rw [show S.F.neg.totalLabels = S.totalLabels from S.totalLabels_neg] at h2
    have hmul : 104 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) =
        52 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) +
        52 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) := by ring
    rw [DynamicLatencyForestState.totalLabels_eq] at h2 hmul ⊢
    omega
  have hdec_pot : decPotential 72 S.F + decPotential 72 S.F.neg ≤
      144 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) := by
    have h1 := decPotential_le_mul_log 72 S.F
    have h2 := decPotential_le_mul_log 72 S.F.neg
    rw [show S.F.neg.totalLabels = S.totalLabels from S.totalLabels_neg] at h2
    have hmul : 144 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) =
        72 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) +
        72 * S.totalLabels * (Nat.log 2 (S.totalLabels + 1) + 1) := by ring
    rw [DynamicLatencyForestState.totalLabels_eq] at h2 hmul ⊢
    omega
  exact ⟨hinv, habs, hspace, hcost, hinc_pot, hdec_pot⟩

end LatencyForestInfra

end Papers.arxiv_2409_18750
