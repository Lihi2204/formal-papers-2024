module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.NodeRoutes

import Mathlib.Tactic.FinCases

/-!
# Route Blocks, Maximal Bridges, and LIFO-Preserving VNS Neighborhood Operators

Formalization of route blocks, bridges and maximal bridges, and the LIFO-preserving Variable
Neighborhood Search (VNS) operators (`relocate-block`, `block-exchange`, `relocate-bridge`)
together with multiset conservation laws from Markó Horváth, Tamás Kis, and Péter Györgyi,
*A cost function approximation method for dynamic vehicle routing with docking and LIFO
constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Blocks & bridges**: `Papers.arxiv_2405_01915.IsRouteBlock`,
  `Papers.arxiv_2405_01915.IsRouteBlock.mid_and_block_balanced`,
  `Papers.arxiv_2405_01915.IsRouteBridge`, `Papers.arxiv_2405_01915.IsMaximalRouteBridge`,
  `Papers.arxiv_2405_01915.figExBlock`, `Papers.arxiv_2405_01915.figExBlock_isLifo`,
  `Papers.arxiv_2405_01915.figExBlock_blocks`, `Papers.arxiv_2405_01915.figExBridge`,
  `Papers.arxiv_2405_01915.figExBridge_isMaximal`.
- **VNS neighborhood operators**: `Papers.arxiv_2405_01915.FleetRoutes`,
  `Papers.arxiv_2405_01915.FleetLifoFeasible`, `Papers.arxiv_2405_01915.relocateBlockFleet`,
  `Papers.arxiv_2405_01915.relocateBlockFleet_preserves_lifo`,
  `Papers.arxiv_2405_01915.relocateBlockFleet_perm`,
  `Papers.arxiv_2405_01915.relocateBlockFleet_events_perm`,
  `Papers.arxiv_2405_01915.swapDisjointSlices`, `Papers.arxiv_2405_01915.blockExchangeFleet`,
  `Papers.arxiv_2405_01915.blockExchangeFleet_preserves_lifo`,
  `Papers.arxiv_2405_01915.relocateBridgeFleet`,
  `Papers.arxiv_2405_01915.relocateBridgeFleet_preserves_lifo`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 4.2.2 (`\label{sec:vns}`, lines 958–1295): blocks (`\label{fig:ex:block}`,
  `IsRouteBlock`, `figExBlock_blocks`), bridges & maximal bridges (`\label{fig:ex:bridge}`,
  `IsRouteBridge`, `IsMaximalRouteBridge`, `figExBridge_isMaximal`), and LIFO-preserving VNS
  operators (`\label{fig:ex:ops}`, `relocateBlockFleet`, `blockExchangeFleet`,
  `relocateBridgeFleet`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section BlocksAndBridges
/-- A block in a signed event list: a slice `[i, j]` (`i < j < events.length`) starting at
`.pickup o` and ending at `.delivery o` for the same order `o`. -/
def IsRouteBlock {O : Type*} (events : List (SignedOrder O)) (o : O) (i j : ℕ) : Prop :=
  i < j ∧ j < events.length ∧ events[i]? = some (.pickup o) ∧ events[j]? = some (.delivery o)
/-- Definitional unfolding of `IsRouteBlock`. -/
theorem isRouteBlock_def {O : Type*} (events : List (SignedOrder O)) (o : O) (i j : ℕ) :
    IsRouteBlock events o i j = (i < j ∧ j < events.length ∧
      events[i]? = some (.pickup o) ∧ events[j]? = some (.delivery o)) := rfl
@[simp, grind =] theorem isRouteBlock_iff {O : Type*} (events : List (SignedOrder O)) (o : O)
    (i j : ℕ) : IsRouteBlock events o i j ↔ (i < j ∧ j < events.length ∧
      events[i]? = some (.pickup o) ∧ events[j]? = some (.delivery o)) := Iff.rfl
private lemma slice_block_eq {α : Type*} {l : List α} {i j : ℕ} {a b : α}
    (hij : i < j) (hj : j < l.length) (ha : l[i]? = some a) (hb : l[j]? = some b) :
    (l.drop i).take (j + 1 - i) = a :: (l.drop (i + 1)).take (j - (i + 1)) ++ [b] := by
  have hi : i < l.length := lt_trans hij hj
  have hget : l[i] = a := by simpa [List.getElem?_eq_getElem hi] using ha
  have hdrop : l.drop i = a :: l.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, hget]
  have hm_get : (l.drop (i + 1))[j - (i + 1)]? = some b := by
    rw [List.getElem?_drop]; simpa [show i + 1 + (j - (i + 1)) = j by omega] using hb
  rw [hdrop, show j + 1 - i = (j - i) + 1 by omega, List.take_succ_cons,
    show j - i = (j - (i + 1)) + 1 by omega, List.take_add_one, hm_get, Option.toList_some,
    List.cons_append]
/-- Under a well-formed LIFO-accepted trace, every route block `(i, j)` has balanced interior and
balanced full slice, and removing the block preserves well-formedness and stack acceptance. -/
theorem IsRouteBlock.mid_and_block_balanced {O : Type*} [DecidableEq O]
    {carried : List O} {events : List (SignedOrder O)} {o : O} {i j : ℕ}
    (hblk : IsRouteBlock events o i j) (hWF : IsWellFormedSignedTrace carried events)
    (hRun : runLifoStack carried.reverse events = some []) :
    IsBalancedSignedSeq ((events.drop (i + 1)).take (j - (i + 1))) ∧
      IsBalancedSignedSeq ((events.drop i).take (j + 1 - i)) ∧
      IsWellFormedSignedTrace carried (removeSlice i (j + 1 - i) events) ∧
      runLifoStack carried.reverse (removeSlice i (j + 1 - i) events) = some [] := by
  rcases hblk with ⟨hij, hj, ha, hb⟩
  have hslice := slice_block_eq hij hj ha hb
  have hsplit : events =
      events.take i ++ (.pickup o :: (events.drop (i + 1)).take (j - (i + 1)) ++ [.delivery o]) ++
        events.drop (j + 1) := by
    have h1 := eq_take_append_slice_append_drop i (j + 1 - i) events
    rwa [hslice, show i + (j + 1 - i) = j + 1 by omega] at h1
  have hrem : events.take i ++ events.drop (j + 1) = removeSlice i (j + 1 - i) events := by
    rw [removeSlice_def, show i + (j + 1 - i) = j + 1 by omega]
  rw [hsplit] at hWF hRun
  obtain ⟨hmid, hfull, hWF_rem, hRun_rem⟩ := extract_block_isBalanced carried (events.take i)
    ((events.drop (i + 1)).take (j - (i + 1))) (events.drop (j + 1)) o hWF hRun
  exact ⟨hmid, hslice ▸ hfull, hrem ▸ hWF_rem, hrem ▸ hRun_rem⟩
/-- A bridge `(lStart, len, rStart)` in a node sequence `nodes`: a nonempty contiguous pickup leg
`[lStart, lStart + len)` at one factory `fL` paired in reverse LIFO order with a contiguous
delivery leg `[rStart, rStart + len)` at one factory `fR`. -/
def IsRouteBridge {F O : Type*} (nodes : List (RouteNode F O)) (lStart len rStart : ℕ) : Prop :=
  1 ≤ len ∧ lStart + len ≤ rStart ∧ rStart + len ≤ nodes.length ∧
    (∃ fL : F, ∀ k, k < len → ∃ o : O, nodes[lStart + k]? = some ⟨.pickup o, fL⟩) ∧
    (∃ fR : F, ∀ k, k < len → ∃ o : O, nodes[rStart + k]? = some ⟨.delivery o, fR⟩) ∧
    ∀ k, k < len → (nodes[rStart + (len - 1 - k)]?).map RouteNode.event =
      (nodes[lStart + k]?).map (fun n ↦ n.event.flip)
/-- Definitional unfolding of `IsRouteBridge`. -/
theorem isRouteBridge_def {F O : Type*} (nodes : List (RouteNode F O)) (lStart len rStart : ℕ) :
    IsRouteBridge nodes lStart len rStart = (1 ≤ len ∧ lStart + len ≤ rStart ∧
      rStart + len ≤ nodes.length ∧
      (∃ fL : F, ∀ k, k < len → ∃ o : O, nodes[lStart + k]? = some ⟨.pickup o, fL⟩) ∧
      (∃ fR : F, ∀ k, k < len → ∃ o : O, nodes[rStart + k]? = some ⟨.delivery o, fR⟩) ∧
      ∀ k, k < len → (nodes[rStart + (len - 1 - k)]?).map RouteNode.event =
        (nodes[lStart + k]?).map (fun n ↦ n.event.flip)) := rfl
@[simp, grind =] theorem isRouteBridge_iff {F O : Type*} (nodes : List (RouteNode F O))
    (lStart len rStart : ℕ) : IsRouteBridge nodes lStart len rStart ↔
      (1 ≤ len ∧ lStart + len ≤ rStart ∧ rStart + len ≤ nodes.length ∧
        (∃ fL : F, ∀ k, k < len → ∃ o : O, nodes[lStart + k]? = some ⟨.pickup o, fL⟩) ∧
        (∃ fR : F, ∀ k, k < len → ∃ o : O, nodes[rStart + k]? = some ⟨.delivery o, fR⟩) ∧
        ∀ k, k < len → (nodes[rStart + (len - 1 - k)]?).map RouteNode.event =
          (nodes[lStart + k]?).map (fun n ↦ n.event.flip)) := Iff.rfl
/-- A bridge `(lStart, len, rStart)` is maximal when neither outward extension by
`(pred(ℓ₁), succ(r₁))` nor inward extension by `(succ(ℓₖ), pred(rₖ))` forms a bridge. -/
def IsMaximalRouteBridge {F O : Type*} (nodes : List (RouteNode F O))
    (lStart len rStart : ℕ) : Prop :=
  IsRouteBridge nodes lStart len rStart ∧
    (0 < lStart → ¬ IsRouteBridge nodes (lStart - 1) (len + 1) rStart) ∧
    (0 < rStart → ¬ IsRouteBridge nodes lStart (len + 1) (rStart - 1))
/-- Definitional unfolding of `IsMaximalRouteBridge`. -/
theorem isMaximalRouteBridge_def {F O : Type*} (nodes : List (RouteNode F O))
    (lStart len rStart : ℕ) : IsMaximalRouteBridge nodes lStart len rStart =
      (IsRouteBridge nodes lStart len rStart ∧
        (0 < lStart → ¬ IsRouteBridge nodes (lStart - 1) (len + 1) rStart) ∧
        (0 < rStart → ¬ IsRouteBridge nodes lStart (len + 1) (rStart - 1))) := rfl
@[simp, grind =] theorem isMaximalRouteBridge_iff {F O : Type*} (nodes : List (RouteNode F O))
    (lStart len rStart : ℕ) : IsMaximalRouteBridge nodes lStart len rStart ↔
      (IsRouteBridge nodes lStart len rStart ∧
        (0 < lStart → ¬ IsRouteBridge nodes (lStart - 1) (len + 1) rStart) ∧
        (0 < rStart → ¬ IsRouteBridge nodes lStart (len + 1) (rStart - 1))) := Iff.rfl
/-- Route from Figure 4, carrying `[o₁, o₂]` and executing
`o₂⁻, o₃⁺, o₄⁺, o₅⁺, o₅⁻, o₆⁺, o₆⁻, o₄⁻, o₃⁻, o₁⁻`. -/
def figExBlock : NodeRoute (Fin 5) (Fin 7) :=
  ⟨[1, 2], ([.delivery 2, .pickup 3, .pickup 4, .pickup 5, .delivery 5, .pickup 6,
      .delivery 6, .delivery 4, .delivery 3, .delivery 1] : List (SignedOrder (Fin 7))).map
    fun ev ↦ ⟨ev, 0⟩⟩
/-- Definitional unfolding of `figExBlock`. -/
theorem figExBlock_def : figExBlock = ⟨[1, 2], ([.delivery 2, .pickup 3, .pickup 4, .pickup 5,
    .delivery 5, .pickup 6, .delivery 6, .delivery 4, .delivery 3, .delivery 1] :
      List (SignedOrder (Fin 7))).map fun ev ↦ ⟨ev, 0⟩⟩ := rfl
/-- The Figure 4 route satisfies `NodeRoute.IsLifoFeasible`. -/
theorem figExBlock_isLifo : figExBlock.IsLifoFeasible := by
  rw [NodeRoute.isLifoFeasible_iff_runLifoStack, figExBlock_def, NodeRoute.events_mk, List.map_map]
  have hev : (List.map (RouteNode.event ∘ fun ev : SignedOrder (Fin 7) ↦ ⟨ev, (0 : Fin 5)⟩)
      [.delivery 2, .pickup 3, .pickup 4, .pickup 5, .delivery 5, .pickup 6, .delivery 6,
       .delivery 4, .delivery 3, .delivery 1]) =
      [.delivery 2, .pickup 3, .pickup 4, .pickup 5, .delivery 5, .pickup 6, .delivery 6,
       .delivery 4, .delivery 3, .delivery 1] := by simp [Function.comp]
  rw [hev]; refine ⟨?_, by decide⟩
  rw [isWellFormedSignedTrace_iff]; refine ⟨by decide, by decide, ?_⟩
  intro o ho; fin_cases o <;> simp_all [fullSignedTrace_def]
/-- The Figure 4 route contains the four nested blocks `(o₅, 3, 4)`, `(o₆, 5, 6)`, `(o₄, 2, 7)`,
`(o₃, 1, 8)`, and no blocks for the already-carried orders `o₁` and `o₂`. -/
theorem figExBlock_blocks :
    IsRouteBlock figExBlock.events 5 3 4 ∧ IsRouteBlock figExBlock.events 6 5 6 ∧
      IsRouteBlock figExBlock.events 4 2 7 ∧ IsRouteBlock figExBlock.events 3 1 8 ∧
      (∀ i j, ¬ IsRouteBlock figExBlock.events 1 i j) ∧
      (∀ i j, ¬ IsRouteBlock figExBlock.events 2 i j) := by
  refine ⟨by rw [isRouteBlock_iff]; decide, by rw [isRouteBlock_iff]; decide,
    by rw [isRouteBlock_iff]; decide, by rw [isRouteBlock_iff]; decide, ?_, ?_⟩
  · intro i j hb
    exact absurd (List.mem_of_getElem? ((isRouteBlock_iff _ _ _ _).mp hb).2.2.1) (by decide)
  · intro i j hb
    exact absurd (List.mem_of_getElem? ((isRouteBlock_iff _ _ _ _).mp hb).2.2.1) (by decide)
/-- Route from Figure 5, pairing the Figure 4 event trace with
factories `f₁, f₁, f₁, f₁, f₂, f₂, f₁, f₃, f₃, f₄`. -/
def figExBridge : NodeRoute (Fin 5) (Fin 7) :=
  ⟨[1, 2], [⟨.delivery 2, 1⟩, ⟨.pickup 3, 1⟩, ⟨.pickup 4, 1⟩, ⟨.pickup 5, 1⟩, ⟨.delivery 5, 2⟩,
    ⟨.pickup 6, 2⟩, ⟨.delivery 6, 1⟩, ⟨.delivery 4, 3⟩, ⟨.delivery 3, 3⟩, ⟨.delivery 1, 4⟩]⟩
/-- Definitional unfolding of `figExBridge`. -/
theorem figExBridge_def : figExBridge =
    ⟨[1, 2], [⟨.delivery 2, 1⟩, ⟨.pickup 3, 1⟩, ⟨.pickup 4, 1⟩, ⟨.pickup 5, 1⟩, ⟨.delivery 5, 2⟩,
      ⟨.pickup 6, 2⟩, ⟨.delivery 6, 1⟩, ⟨.delivery 4, 3⟩, ⟨.delivery 3, 3⟩, ⟨.delivery 1, 4⟩]⟩ :=
  rfl
/-- The Figure 5 route is LIFO-feasible and `(lStart = 1, len = 2, rStart = 7)` (`(o₃⁺, o₄⁺)` at
`f₁`, `(o₄⁻, o₃⁻)` at `f₃`) is a maximal bridge. -/
theorem figExBridge_isMaximal :
    figExBridge.IsLifoFeasible ∧ IsMaximalRouteBridge figExBridge.nodes 1 2 7 := by
  have hev : figExBridge.events = figExBlock.events := by decide
  refine ⟨?_, ?_⟩
  · rw [NodeRoute.isLifoFeasible_iff, show figExBridge.carried = figExBlock.carried from rfl, hev]
    exact figExBlock_isLifo
  · rw [isMaximalRouteBridge_iff, isRouteBridge_iff]
    refine ⟨⟨by decide, by decide, by decide, ⟨1, fun k hk ↦ ?_⟩, ⟨3, fun k hk ↦ ?_⟩,
        fun k hk ↦ ?_⟩, fun _ hout ↦ ?_, fun _ hin ↦ ?_⟩
    · rcases k with _ | _ | k <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; omega]
    · rcases k with _ | _ | k <;> [exact ⟨4, rfl⟩; exact ⟨3, rfl⟩; omega]
    · rcases k with _ | _ | k <;> [decide; decide; omega]
    · rcases ((isRouteBridge_iff _ _ _ _).mp hout).2.2.2.1 with ⟨fL, hfL⟩
      rcases hfL 0 (by decide) with ⟨o, ho⟩; simp [figExBridge_def] at ho
    · rcases ((isRouteBridge_iff _ _ _ _).mp hin).2.2.2.2.1 with ⟨fR, hfR⟩
      rcases hfR 0 (by decide) with ⟨o0, ho0⟩; rcases hfR 1 (by decide) with ⟨o1, ho1⟩
      rw [figExBridge_def] at ho0 ho1; cases ho0; cases ho1
end BlocksAndBridges
section VnsNeighborhoodOperators
/-- Fleet route assignment mapping each vehicle `v : V` to its `NodeRoute`. -/
abbrev FleetRoutes (F O V : Type*) : Type _ := V → NodeRoute F O
/-- Definitional unfolding of `FleetRoutes`. -/
theorem fleetRoutes_def (F O V : Type*) : FleetRoutes F O V = (V → NodeRoute F O) := rfl
/-- Predicate asserting that every vehicle route in the fleet is LIFO-feasible. -/
def FleetLifoFeasible {F O V : Type*} [DecidableEq O] (R : FleetRoutes F O V) : Prop :=
  ∀ v, (R v).IsLifoFeasible
/-- Definitional unfolding of `FleetLifoFeasible`. -/
theorem fleetLifoFeasible_def {F O V : Type*} [DecidableEq O] (R : FleetRoutes F O V) :
    FleetLifoFeasible R = ∀ v, (R v).IsLifoFeasible := rfl
@[simp, grind =] theorem fleetLifoFeasible_iff {F O V : Type*} [DecidableEq O]
    (R : FleetRoutes F O V) : FleetLifoFeasible R ↔ ∀ v, (R v).IsLifoFeasible := Iff.rfl

private lemma disjoint_of_isWellFormed_mid {O : Type*} [DecidableEq O] {carried : List O}
    {a seg b : List (SignedOrder O)} (hWF : IsWellFormedSignedTrace carried (a ++ seg ++ b))
    (hseg : IsBalancedSignedSeq seg) :
    List.Disjoint (seg.map SignedOrder.orderOf) (fullUnsignedTrace carried (a ++ b)) := by
  intro x hx hmem
  have hx_p : SignedOrder.pickup x ∈ seg := by
    have h1 : x ∈ fullUnsignedTrace [] seg := by
      rw [fullUnsignedTrace_eq_append, List.nil_append]; exact hx
    simpa [fullSignedTrace_nil] using (hseg.1.mem_fullUnsignedTrace_iff x).mp h1
  have hx_d : SignedOrder.delivery x ∈ seg :=
    (hseg.1.pickup_mem_iff_delivery_mem x).mp (by rwa [fullSignedTrace_nil])
  have hnd1 := List.nodup_append.mp hWF.events_nodup; have hnd2 := List.nodup_append.mp hnd1.1
  rw [fullUnsignedTrace_eq_append, List.mem_append, List.mem_map] at hmem
  rcases hmem with hc | ⟨ev, hev, rfl⟩
  · exact hWF.pickup_notMem_events hc (List.mem_append_left _ (List.mem_append_right _ hx_p))
  · rcases List.mem_append.mp hev with ha | hb
    · cases ev <;> [exact hnd2.2.2 _ ha _ hx_p rfl; exact hnd2.2.2 _ ha _ hx_d rfl]
    · cases ev <;> [exact hnd1.2.2 _ (List.mem_append_right _ hx_p) _ hb rfl;
        exact hnd1.2.2 _ (List.mem_append_right _ hx_d) _ hb rfl]

private lemma mem_fullUnsignedTrace_sub {O : Type*} {carried : List O}
    {e₁ e₂ : List (SignedOrder O)} (hsub : ∀ ev ∈ e₁, ev ∈ e₂) {x : O}
    (hx : x ∈ fullUnsignedTrace carried e₁) : x ∈ fullUnsignedTrace carried e₂ := by
  rw [fullUnsignedTrace_eq_append, List.mem_append, List.mem_map] at hx ⊢
  exact hx.imp id fun ⟨ev, hev, heq⟩ ↦ ⟨ev, hsub ev hev, heq⟩
private lemma insertSegAt_isLifoFeasible {F O : Type*} [DecidableEq O] {r : NodeRoute F O}
    (hr : r.IsLifoFeasible) {seg : List (RouteNode F O)} (p : ℕ)
    (hbal : IsBalancedSignedSeq (seg.map RouteNode.event))
    (hdisj : List.Disjoint ((seg.map RouteNode.event).map SignedOrder.orderOf)
      (fullUnsignedTrace r.carried r.events)) :
    (NodeRoute.mk r.carried (insertSegAt p seg r.nodes)).IsLifoFeasible := by
  rw [NodeRoute.isLifoFeasible_iff] at hr
  have htake : r.events.take p ++ r.events.drop p = r.events := List.take_append_drop p r.events
  have hWF : IsWellFormedSignedTrace r.carried (r.events.take p ++ r.events.drop p) :=
    htake.symm ▸ hr.1
  have hlifo : IsLifoPosition (fullUnsignedTrace r.carried (r.events.take p ++ r.events.drop p))
      (fullUnsignedTrace r.carried (r.events.take p ++ r.events.drop p)).toFinset :=
    htake.symm ▸ hr.2
  rw [NodeRoute.isLifoFeasible_iff, NodeRoute.events_mk, map_insertSegAt, insertSegAt_def]
  exact ⟨insert_balanced_isWellFormedSignedTrace r.carried (r.events.take p)
      (seg.map RouteNode.event) (r.events.drop p) hWF hbal (htake.symm ▸ hdisj),
    insert_balanced_isLifoPosition r.carried (r.events.take p)
      (seg.map RouteNode.event) (r.events.drop p) hWF hlifo hbal (htake.symm ▸ hdisj)⟩
private lemma slice_order_mem_fullUnsignedTrace {F O : Type*} {r : NodeRoute F O}
    {i k : ℕ} {x : O}
    (hx : x ∈ (((r.nodes.drop i).take k).map RouteNode.event).map SignedOrder.orderOf) :
    x ∈ fullUnsignedTrace r.carried r.events := by
  rw [fullUnsignedTrace_eq_append, List.mem_append]; right
  rcases List.mem_map.mp hx with ⟨ev, hev, rfl⟩
  rcases List.mem_map.mp hev with ⟨nd, hnd, rfl⟩
  exact List.mem_map_of_mem (List.mem_map_of_mem
    (((List.take_sublist _ _).trans (List.drop_sublist _ _)).mem hnd))
private lemma removeSlice_order_mem_fullUnsignedTrace {F O : Type*} {r : NodeRoute F O}
    {i k : ℕ} {x : O}
    (hx : x ∈ fullUnsignedTrace r.carried ((removeSlice i k r.nodes).map RouteNode.event)) :
    x ∈ fullUnsignedTrace r.carried r.events := by
  refine mem_fullUnsignedTrace_sub (fun ev hev ↦ ?_) hx
  rw [map_removeSlice, removeSlice_def, ← NodeRoute.events_def] at hev
  exact (List.mem_append.mp hev).elim List.mem_of_mem_take List.mem_of_mem_drop
/-- Neighborhood operator `relocate-block`: extracts block slice `[i, j]` from vehicle `v₁`
and inserts it at position `p` into vehicle `v₂` (intra-route if `v₁ = v₂`, inter-route if
`v₁ ≠ v₂`). -/
def relocateBlockFleet {F O V : Type*} [DecidableEq V] (v₁ v₂ : V) (i j p : ℕ)
    (R : FleetRoutes F O V) : FleetRoutes F O V :=
  let blk := ((R v₁).nodes.drop i).take (j + 1 - i)
  fun v ↦ if v₁ = v₂ then (if v = v₁ then
      ⟨(R v₁).carried, insertSegAt p blk (removeSlice i (j + 1 - i) (R v₁).nodes)⟩ else R v)
    else (if v = v₁ then ⟨(R v₁).carried, removeSlice i (j + 1 - i) (R v₁).nodes⟩
      else if v = v₂ then ⟨(R v₂).carried, insertSegAt p blk (R v₂).nodes⟩ else R v)
/-- Definitional unfolding of `relocateBlockFleet`. -/
theorem relocateBlockFleet_def {F O V : Type*} [DecidableEq V] (v₁ v₂ : V) (i j p : ℕ)
    (R : FleetRoutes F O V) (v : V) : relocateBlockFleet v₁ v₂ i j p R v =
      (let blk := ((R v₁).nodes.drop i).take (j + 1 - i)
      if v₁ = v₂ then (if v = v₁ then
          ⟨(R v₁).carried, insertSegAt p blk (removeSlice i (j + 1 - i) (R v₁).nodes)⟩ else R v)
      else (if v = v₁ then ⟨(R v₁).carried, removeSlice i (j + 1 - i) (R v₁).nodes⟩
        else if v = v₂ then ⟨(R v₂).carried, insertSegAt p blk (R v₂).nodes⟩ else R v)) := rfl

private lemma block_split_extract {F O : Type*} [DecidableEq O] {r : NodeRoute F O}
    {o : O} {i j : ℕ} (hr : r.IsLifoFeasible) (hblk : IsRouteBlock r.events o i j) :
    let blk := (r.nodes.drop i).take (j + 1 - i)
    let rem := removeSlice i (j + 1 - i) r.nodes
    IsBalancedSignedSeq (blk.map RouteNode.event) ∧
      (NodeRoute.mk r.carried rem).IsLifoFeasible ∧
      List.Disjoint ((blk.map RouteNode.event).map SignedOrder.orderOf)
        (fullUnsignedTrace r.carried (rem.map RouteNode.event)) := by
  have hr1 := (NodeRoute.isLifoFeasible_iff_runLifoStack r).mp hr
  obtain ⟨_, hbal_blk, hWF_rem, hRun_rem⟩ := hblk.mid_and_block_balanced hr1.1 hr1.2
  have hbal' : IsBalancedSignedSeq (((r.nodes.drop i).take (j + 1 - i)).map RouteNode.event) := by
    rwa [List.map_take, List.map_drop, ← NodeRoute.events_def]
  have hrem_ev : (removeSlice i (j + 1 - i) r.nodes).map RouteNode.event =
      removeSlice i (j + 1 - i) r.events := by rw [map_removeSlice, ← NodeRoute.events_def]
  have hrem_lifo : (NodeRoute.mk r.carried (removeSlice i (j + 1 - i) r.nodes)).IsLifoFeasible := by
    rw [NodeRoute.isLifoFeasible_iff_runLifoStack, NodeRoute.events_mk, hrem_ev]
    exact ⟨hWF_rem, hRun_rem⟩
  have hij : i < j := ((isRouteBlock_iff _ _ _ _).mp hblk).1
  have hsplit : r.events =
      r.events.take i ++ ((r.events.drop i).take (j + 1 - i)) ++ r.events.drop (j + 1) := by
    have h1 := eq_take_append_slice_append_drop i (j + 1 - i) r.events
    rwa [show i + (j + 1 - i) = j + 1 by omega] at h1
  have hdisj : List.Disjoint (((r.nodes.drop i).take (j + 1 - i)).map RouteNode.event |>.map
      SignedOrder.orderOf) (fullUnsignedTrace r.carried
        ((removeSlice i (j + 1 - i) r.nodes).map RouteNode.event)) := by
    have hd := disjoint_of_isWellFormed_mid (hsplit ▸ hr1.1) hbal_blk
    rw [hrem_ev, removeSlice_def, show i + (j + 1 - i) = j + 1 by omega]
    rwa [List.map_take, List.map_drop, ← NodeRoute.events_def]
  exact ⟨hbal', hrem_lifo, hdisj⟩
private lemma twoRouteReloc_preserves_lifo {F O V : Type*} [DecidableEq V] [DecidableEq O]
    {v₁ v₂ : V} {p : ℕ} {R : FleetRoutes F O V} {seg reduced : List (RouteNode F O)}
    (hfeas : FleetLifoFeasible R) (hbal : IsBalancedSignedSeq (seg.map RouteNode.event))
    (hred : (NodeRoute.mk (R v₁).carried reduced).IsLifoFeasible)
    (hdisj_red : List.Disjoint ((seg.map RouteNode.event).map SignedOrder.orderOf)
      (fullUnsignedTrace (R v₁).carried (reduced.map RouteNode.event)))
    (hdisj2 : v₁ ≠ v₂ → List.Disjoint ((seg.map RouteNode.event).map SignedOrder.orderOf)
      (fullUnsignedTrace (R v₂).carried (R v₂).events)) :
    FleetLifoFeasible (fun v ↦
      if v₁ = v₂ then (if v = v₁ then ⟨(R v₁).carried, insertSegAt p seg reduced⟩ else R v)
      else (if v = v₁ then ⟨(R v₁).carried, reduced⟩
        else if v = v₂ then ⟨(R v₂).carried, insertSegAt p seg (R v₂).nodes⟩ else R v)) := by
  rw [fleetLifoFeasible_iff]; intro v
  by_cases hv12 : v₁ = v₂ <;> by_cases hv1 : v = v₁
  · subst hv12 hv1; simp only [ite_true]; exact insertSegAt_isLifoFeasible hred p hbal hdisj_red
  · simp only [ite_eq_left hv12, ite_eq_right hv1]; exact hfeas v
  · subst hv1; simp only [ite_eq_right hv12, ite_true]; exact hred
  · by_cases hv2 : v = v₂
    · subst hv2; simp only [ite_eq_right hv12, ite_eq_right hv1, ite_true]
      exact insertSegAt_isLifoFeasible (hfeas v) p hbal (hdisj2 hv12)
    · simp only [ite_eq_right hv12, ite_eq_right hv1, ite_eq_right hv2]; exact hfeas v
/-- `relocateBlockFleet` preserves `FleetLifoFeasible` whenever `(i, j)` is a route block on
`v₁` and (in the inter-route case `v₁ ≠ v₂`) vehicles `v₁` and `v₂` serve disjoint orders. -/
theorem relocateBlockFleet_preserves_lifo {F O V : Type*} [DecidableEq V] [DecidableEq O]
    {v₁ v₂ : V} {i j p : ℕ} {o : O} {R : FleetRoutes F O V}
    (hfeas : FleetLifoFeasible R) (hblk : IsRouteBlock (R v₁).events o i j)
    (hdisj : v₁ ≠ v₂ → List.Disjoint (fullUnsignedTrace (R v₁).carried (R v₁).events)
      (fullUnsignedTrace (R v₂).carried (R v₂).events)) :
    FleetLifoFeasible (relocateBlockFleet v₁ v₂ i j p R) := by
  obtain ⟨hbal_blk, hrem_lifo, hdisj_rem⟩ := block_split_extract (hfeas v₁) hblk
  exact twoRouteReloc_preserves_lifo hfeas hbal_blk hrem_lifo hdisj_rem
    fun hne x hx hmem ↦ hdisj hne (slice_order_mem_fullUnsignedTrace hx) hmem
/-- Order-node multiset conservation for `relocateBlockFleet`: intra-route relocation preserves the
node multiset of `v₁`, and inter-route relocation preserves the combined node multiset of `v₁` and
`v₂`, while leaving all carried lists and all other vehicles unchanged. -/
theorem relocateBlockFleet_perm {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (i j p : ℕ) (R : FleetRoutes F O V) :
    (∀ v, (relocateBlockFleet v₁ v₂ i j p R v).carried = (R v).carried) ∧
      (∀ v, v ≠ v₁ → v ≠ v₂ → relocateBlockFleet v₁ v₂ i j p R v = R v) ∧
      (v₁ = v₂ → ((relocateBlockFleet v₁ v₂ i j p R v₁).nodes).Perm (R v₁).nodes) ∧
      (v₁ ≠ v₂ → ((relocateBlockFleet v₁ v₂ i j p R v₁).nodes ++
        (relocateBlockFleet v₁ v₂ i j p R v₂).nodes).Perm ((R v₁).nodes ++ (R v₂).nodes)) := by
  refine ⟨fun v ↦ ?_, fun v hv1 hv2 ↦ ?_, fun heq ↦ ?_, fun hne ↦ ?_⟩
  · rw [relocateBlockFleet_def]; dsimp only
    by_cases hv12 : v₁ = v₂ <;> by_cases hv1 : v = v₁
    · subst hv12 hv1; simp
    · subst hv12; simp [hv1]
    · subst hv1; simp [hv12]
    · by_cases hv2 : v = v₂ <;> [subst hv2; skip] <;> simp [*]
  · rw [relocateBlockFleet_def]; dsimp only
    by_cases hv12 : v₁ = v₂ <;> [subst hv12; skip] <;> simp [*]
  · subst heq; rw [relocateBlockFleet_def]; dsimp only; simp only [ite_true]
    exact perm_insertSegAt_removeSlice i (j + 1 - i) p (R v₁).nodes
  · rw [relocateBlockFleet_def, relocateBlockFleet_def]; dsimp only
    simp only [ite_eq_right hne, ite_eq_right (Ne.symm hne), ite_true]
    have h1 := perm_insertSegAt p (((R v₁).nodes.drop i).take (j + 1 - i)) (R v₂).nodes
    have h2 : (removeSlice i (j + 1 - i) (R v₁).nodes ++
        (((R v₁).nodes.drop i).take (j + 1 - i) ++ (R v₂).nodes)).Perm
        ((R v₁).nodes ++ (R v₂).nodes) := by
      rw [← List.append_assoc]; refine List.Perm.append_right (R v₂).nodes ?_
      have hs := eq_take_append_slice_append_drop i (j + 1 - i) (R v₁).nodes
      rw [removeSlice_def, List.append_assoc]; conv_rhs => rw [hs, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    exact ((List.Perm.refl _).append h1).trans h2
/-- Order-event multiset conservation for `relocateBlockFleet`: intra-route relocation preserves
the signed event multiset of `v₁`, and inter-route relocation preserves the combined event multiset
of `v₁` and `v₂`. -/
theorem relocateBlockFleet_events_perm {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (i j p : ℕ) (R : FleetRoutes F O V) :
    (v₁ = v₂ → ((relocateBlockFleet v₁ v₂ i j p R v₁).events).Perm (R v₁).events) ∧
      (v₁ ≠ v₂ → ((relocateBlockFleet v₁ v₂ i j p R v₁).events ++
        (relocateBlockFleet v₁ v₂ i j p R v₂).events).Perm ((R v₁).events ++ (R v₂).events)) := by
  have hp := relocateBlockFleet_perm v₁ v₂ i j p R
  refine ⟨fun h ↦ by simpa [NodeRoute.events_def] using (hp.2.2.1 h).map RouteNode.event,
    fun h ↦ by simpa [NodeRoute.events_def, List.map_append] using (hp.2.2.2 h).map RouteNode.event⟩
/-- Swaps two disjoint slices `[i₁, j₁]` and `[i₂, j₂]` inside a single list `xs` when
`j₁ < i₂` or `j₂ < i₁`. -/
def swapDisjointSlices {α : Type*} (i₁ j₁ i₂ j₂ : ℕ) (xs : List α) : List α :=
  if j₁ < i₂ then xs.take i₁ ++ (xs.drop i₂).take (j₂ + 1 - i₂) ++
    (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1)) ++ (xs.drop i₁).take (j₁ + 1 - i₁) ++ xs.drop (j₂ + 1)
  else if j₂ < i₁ then xs.take i₂ ++ (xs.drop i₁).take (j₁ + 1 - i₁) ++
    (xs.drop (j₂ + 1)).take (i₁ - (j₂ + 1)) ++ (xs.drop i₂).take (j₂ + 1 - i₂) ++ xs.drop (j₁ + 1)
  else xs
/-- Definitional unfolding of `swapDisjointSlices`. -/
theorem swapDisjointSlices_def {α : Type*} (i₁ j₁ i₂ j₂ : ℕ) (xs : List α) :
    swapDisjointSlices i₁ j₁ i₂ j₂ xs = if j₁ < i₂ then xs.take i₁ ++
      (xs.drop i₂).take (j₂ + 1 - i₂) ++ (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1)) ++
      (xs.drop i₁).take (j₁ + 1 - i₁) ++ xs.drop (j₂ + 1)
    else if j₂ < i₁ then xs.take i₂ ++ (xs.drop i₁).take (j₁ + 1 - i₁) ++
      (xs.drop (j₂ + 1)).take (i₁ - (j₂ + 1)) ++ (xs.drop i₂).take (j₂ + 1 - i₂) ++ xs.drop (j₁ + 1)
    else xs := rfl
@[simp, grind =] theorem map_swapDisjointSlices {α β : Type*} (f : α → β)
    (i₁ j₁ i₂ j₂ : ℕ) (xs : List α) :
    (swapDisjointSlices i₁ j₁ i₂ j₂ xs).map f = swapDisjointSlices i₁ j₁ i₂ j₂ (xs.map f) := by
  rw [swapDisjointSlices_def, swapDisjointSlices_def]
  split_ifs <;> simp [List.map_take, List.map_drop]
/-- Neighborhood operator `block-exchange`: swaps block `[i₁, j₁]` of `v₁` with disjoint block
`[i₂, j₂]` of `v₂`. -/
def blockExchangeFleet {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (i₁ j₁ i₂ j₂ : ℕ) (R : FleetRoutes F O V) : FleetRoutes F O V :=
  let blk₁ := ((R v₁).nodes.drop i₁).take (j₁ + 1 - i₁)
  let blk₂ := ((R v₂).nodes.drop i₂).take (j₂ + 1 - i₂)
  fun v ↦ if v₁ = v₂ then
      if v = v₁ then ⟨(R v₁).carried, swapDisjointSlices i₁ j₁ i₂ j₂ (R v₁).nodes⟩ else R v
    else if v = v₁ then
      ⟨(R v₁).carried, insertSegAt i₁ blk₂ (removeSlice i₁ (j₁ + 1 - i₁) (R v₁).nodes)⟩
    else if v = v₂ then
      ⟨(R v₂).carried, insertSegAt i₂ blk₁ (removeSlice i₂ (j₂ + 1 - i₂) (R v₂).nodes)⟩
    else R v
/-- Definitional unfolding of `blockExchangeFleet`. -/
theorem blockExchangeFleet_def {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (i₁ j₁ i₂ j₂ : ℕ) (R : FleetRoutes F O V) (v : V) :
    blockExchangeFleet v₁ v₂ i₁ j₁ i₂ j₂ R v =
      (if v₁ = v₂ then
        if v = v₁ then ⟨(R v₁).carried, swapDisjointSlices i₁ j₁ i₂ j₂ (R v₁).nodes⟩ else R v
      else
        if v = v₁ then ⟨(R v₁).carried, insertSegAt i₁
          (((R v₂).nodes.drop i₂).take (j₂ + 1 - i₂)) (removeSlice i₁ (j₁ + 1 - i₁) (R v₁).nodes)⟩
        else if v = v₂ then ⟨(R v₂).carried, insertSegAt i₂
          (((R v₁).nodes.drop i₁).take (j₁ + 1 - i₁)) (removeSlice i₂ (j₂ + 1 - i₂) (R v₂).nodes)⟩
        else R v) := rfl
private lemma take_split_two_disjoint {α : Type*} {xs : List α} {i₁ j₁ i₂ : ℕ}
    (h₁ : i₁ < j₁) (hgap : j₁ < i₂) :
    xs.take i₂ = xs.take i₁ ++ (xs.drop i₁).take (j₁ + 1 - i₁) ++
      (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1)) := by
  have hB := eq_take_append_slice_append_drop i₁ (j₁ + 1 - i₁) (xs.take i₂)
  have hB1 : (xs.take i₂).take i₁ = xs.take i₁ := List.take_take.trans (by congr 1; omega)
  have hB2 : ((xs.take i₂).drop i₁).take (j₁ + 1 - i₁) = (xs.drop i₁).take (j₁ + 1 - i₁) := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  have hB3 : (xs.take i₂).drop (i₁ + (j₁ + 1 - i₁)) =
      (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1)) := by
    rw [show i₁ + (j₁ + 1 - i₁) = j₁ + 1 by omega, List.drop_take]
  rwa [hB1, hB2, hB3] at hB
private lemma swapDisjointSlices_isLifo_ordered {O : Type*} [DecidableEq O]
    {carried : List O} {xs : List (SignedOrder O)} {o₁ o₂ : O} {i₁ j₁ i₂ j₂ : ℕ}
    (hWF : IsWellFormedSignedTrace carried xs) (hRun : runLifoStack carried.reverse xs = some [])
    (hblk₁ : IsRouteBlock xs o₁ i₁ j₁) (hblk₂ : IsRouteBlock xs o₂ i₂ j₂) (hgap : j₁ < i₂) :
    let xs' := xs.take i₁ ++ (xs.drop i₂).take (j₂ + 1 - i₂) ++
      (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1)) ++
      (xs.drop i₁).take (j₁ + 1 - i₁) ++ xs.drop (j₂ + 1)
    IsWellFormedSignedTrace carried xs' ∧
      IsLifoPosition (fullUnsignedTrace carried xs') (fullUnsignedTrace carried xs').toFinset := by
  let pre := xs.take i₁; let b₁ := (xs.drop i₁).take (j₁ + 1 - i₁)
  let mid := (xs.drop (j₁ + 1)).take (i₂ - (j₁ + 1))
  let b₂ := (xs.drop i₂).take (j₂ + 1 - i₂); let suf := xs.drop (j₂ + 1)
  have h1 := (isRouteBlock_iff _ _ _ _).mp hblk₁; have h2 := (isRouteBlock_iff _ _ _ _).mp hblk₂
  have htake : xs.take i₂ = pre ++ b₁ ++ mid := take_split_two_disjoint h1.1 hgap
  have hxs : xs = pre ++ b₁ ++ mid ++ b₂ ++ suf := by
    have hA := eq_take_append_slice_append_drop i₂ (j₂ + 1 - i₂) xs
    have := h2.1; rw [show i₂ + (j₂ + 1 - i₂) = j₂ + 1 by omega] at hA; conv_lhs => rw [hA, htake]
  obtain ⟨_, hbal₁, _, _⟩ := hblk₁.mid_and_block_balanced hWF hRun
  obtain ⟨_, hbal₂, hWF_no2, hRun_no2⟩ := hblk₂.mid_and_block_balanced hWF hRun
  have hno2_eq : removeSlice i₂ (j₂ + 1 - i₂) xs = pre ++ b₁ ++ mid ++ suf := by
    have := h2.1; rw [removeSlice_def, show i₂ + (j₂ + 1 - i₂) = j₂ + 1 by omega, htake]
  have hb₁_slice :
      b₁ = .pickup o₁ :: ((xs.drop (i₁ + 1)).take (j₁ - (i₁ + 1))) ++ [.delivery o₁] :=
    slice_block_eq h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have hno2_assoc : pre ++ b₁ ++ mid ++ suf = pre ++ (.pickup o₁ ::
      ((xs.drop (i₁ + 1)).take (j₁ - (i₁ + 1))) ++ [.delivery o₁]) ++ (mid ++ suf) := by
    rw [← hb₁_slice]; simp only [List.append_assoc]
  rw [hno2_eq, hno2_assoc] at hWF_no2 hRun_no2
  obtain ⟨_, _, hWF_core, hRun_core⟩ := extract_block_isBalanced carried pre _ (mid ++ suf) o₁
    hWF_no2 hRun_no2
  have hdisj2 : List.Disjoint (b₂.map SignedOrder.orderOf)
      (fullUnsignedTrace carried (pre ++ (mid ++ suf))) := fun x hx hmem ↦
    disjoint_of_isWellFormed_mid (hxs ▸ hWF) hbal₂ hx (mem_fullUnsignedTrace_sub (fun ev hev ↦ by
      simp only [List.mem_append] at hev ⊢
      exact hev.elim (fun h ↦ Or.inl (Or.inl (Or.inl h))) (fun h ↦ h.elim
        (fun h ↦ Or.inl (Or.inr h)) Or.inr)) hmem)
  have hWF_ins2 := insert_balanced_isWellFormedSignedTrace carried pre b₂ (mid ++ suf)
    hWF_core hbal₂ hdisj2
  have hRun_ins2 := insert_balanced_runLifoStack carried pre b₂ (mid ++ suf) hRun_core hbal₂.2
  have hWF_b1 : IsWellFormedSignedTrace carried (pre ++ b₁ ++ (mid ++ b₂ ++ suf)) :=
    (by rw [hxs]; simp only [List.append_assoc] : pre ++ b₁ ++ (mid ++ b₂ ++ suf) = xs) ▸ hWF
  have hdisj1 : List.Disjoint (b₁.map SignedOrder.orderOf)
      (fullUnsignedTrace carried ((pre ++ b₂ ++ mid) ++ suf)) := fun x hx hmem ↦
    disjoint_of_isWellFormed_mid hWF_b1 hbal₁ hx (mem_fullUnsignedTrace_sub (fun ev hev ↦ by
      simp only [List.mem_append] at hev ⊢
      rcases hev with ((hp | hb2) | hm) | hs
      · exact Or.inl hp
      · exact Or.inr (Or.inl (Or.inr hb2))
      · exact Or.inr (Or.inl (Or.inl hm))
      · exact Or.inr (Or.inr hs)) hmem)
  have hWF_ins1 := insert_balanced_isWellFormedSignedTrace carried (pre ++ b₂ ++ mid) b₁ suf
    (by simpa only [List.append_assoc] using hWF_ins2) hbal₁ hdisj1
  have hRun_ins1 := insert_balanced_runLifoStack carried (pre ++ b₂ ++ mid) b₁ suf
    (by simpa only [List.append_assoc] using hRun_ins2) hbal₁.2
  exact ⟨hWF_ins1, (isLifoPosition_iff_runLifoStack carried _ hWF_ins1).mpr hRun_ins1⟩
/-- `blockExchangeFleet` preserves `FleetLifoFeasible` for disjoint blocks on the same vehicle
(`j₁ < i₂ ∨ j₂ < i₁`) or on distinct order-disjoint vehicles. -/
theorem blockExchangeFleet_preserves_lifo {F O V : Type*} [DecidableEq V] [DecidableEq O]
    {v₁ v₂ : V} {i₁ j₁ i₂ j₂ : ℕ} {o₁ o₂ : O} {R : FleetRoutes F O V}
    (hfeas : FleetLifoFeasible R) (hblk₁ : IsRouteBlock (R v₁).events o₁ i₁ j₁)
    (hblk₂ : IsRouteBlock (R v₂).events o₂ i₂ j₂) (hgap : v₁ = v₂ → j₁ < i₂ ∨ j₂ < i₁)
    (hdisj : v₁ ≠ v₂ → List.Disjoint (fullUnsignedTrace (R v₁).carried (R v₁).events)
      (fullUnsignedTrace (R v₂).carried (R v₂).events)) :
    FleetLifoFeasible (blockExchangeFleet v₁ v₂ i₁ j₁ i₂ j₂ R) := by
  obtain ⟨hbal₁, hrem₁, _⟩ := block_split_extract (hfeas v₁) hblk₁
  obtain ⟨hbal₂, hrem₂, _⟩ := block_split_extract (hfeas v₂) hblk₂
  rw [fleetLifoFeasible_iff]; intro v
  by_cases hv12 : v₁ = v₂ <;> by_cases hv1 : v = v₁
  · subst hv12 hv1; rw [blockExchangeFleet_def]; simp only [ite_true]
    have h1 := (NodeRoute.isLifoFeasible_iff_runLifoStack (R v)).mp (hfeas v)
    change (NodeRoute.mk (R v).carried (swapDisjointSlices i₁ j₁ i₂ j₂ (R v).nodes)).IsLifoFeasible
    rw [NodeRoute.isLifoFeasible_iff, NodeRoute.carried_mk, NodeRoute.events_mk,
      map_swapDisjointSlices, swapDisjointSlices_def, ← NodeRoute.events_def]
    rcases hgap rfl with hlt | hgt
    · rw [ite_eq_left hlt]; exact swapDisjointSlices_isLifo_ordered h1.1 h1.2 hblk₁ hblk₂ hlt
    · have hnot : ¬ j₁ < i₂ := by
        have := ((isRouteBlock_iff _ _ _ _).mp hblk₁).1
        have := ((isRouteBlock_iff _ _ _ _).mp hblk₂).1; omega
      rw [ite_eq_right hnot, ite_eq_left hgt]
      exact swapDisjointSlices_isLifo_ordered h1.1 h1.2 hblk₂ hblk₁ hgt
  · rw [blockExchangeFleet_def]; simp only [ite_eq_left hv12, ite_eq_right hv1]; exact hfeas v
  · subst hv1; rw [blockExchangeFleet_def]; simp only [ite_eq_right hv12, ite_true]
    exact insertSegAt_isLifoFeasible hrem₁ i₁ hbal₂ fun x hx hmem ↦ (hdisj hv12).symm
      (slice_order_mem_fullUnsignedTrace hx) (removeSlice_order_mem_fullUnsignedTrace hmem)
  · by_cases hv2 : v = v₂
    · subst hv2; rw [blockExchangeFleet_def]
      simp only [ite_eq_right hv12, ite_eq_right hv1, ite_true]
      exact insertSegAt_isLifoFeasible hrem₂ i₂ hbal₁ fun x hx hmem ↦ hdisj hv12
        (slice_order_mem_fullUnsignedTrace hx) (removeSlice_order_mem_fullUnsignedTrace hmem)
    · rw [blockExchangeFleet_def]
      simp only [ite_eq_right hv12, ite_eq_right hv1, ite_eq_right hv2]; exact hfeas v
/-- Neighborhood operator `relocate-bridge`: extracts the two legs of bridge
`(lStart, len, rStart)` from vehicle `v₁` and inserts them as a single collapsed adjacent
segment `leftLeg ++ rightLeg` at position `p` in vehicle `v₂`. -/
def relocateBridgeFleet {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (lStart len rStart p : ℕ) (R : FleetRoutes F O V) : FleetRoutes F O V :=
  let collapsed := ((R v₁).nodes.drop lStart).take len ++ ((R v₁).nodes.drop rStart).take len
  let reduced := removeSlice lStart len (removeSlice rStart len (R v₁).nodes)
  fun v ↦ if v₁ = v₂ then (if v = v₁ then ⟨(R v₁).carried, insertSegAt p collapsed reduced⟩
      else R v)
    else (if v = v₁ then ⟨(R v₁).carried, reduced⟩
      else if v = v₂ then ⟨(R v₂).carried, insertSegAt p collapsed (R v₂).nodes⟩ else R v)
/-- Definitional unfolding of `relocateBridgeFleet`. -/
theorem relocateBridgeFleet_def {F O V : Type*} [DecidableEq V]
    (v₁ v₂ : V) (lStart len rStart p : ℕ) (R : FleetRoutes F O V) (v : V) :
    relocateBridgeFleet v₁ v₂ lStart len rStart p R v =
      (let collapsed := ((R v₁).nodes.drop lStart).take len ++ ((R v₁).nodes.drop rStart).take len
      let reduced := removeSlice lStart len (removeSlice rStart len (R v₁).nodes)
      if v₁ = v₂ then (if v = v₁ then ⟨(R v₁).carried, insertSegAt p collapsed reduced⟩ else R v)
      else (if v = v₁ then ⟨(R v₁).carried, reduced⟩
        else if v = v₂ then ⟨(R v₂).carried, insertSegAt p collapsed (R v₂).nodes⟩ else R v)) := rfl
private lemma reduced_bridge_nodes_eq {α : Type*} {xs : List α} {lStart len rStart : ℕ}
    (hlr : lStart + len ≤ rStart) (hrn : rStart + len ≤ xs.length) :
    removeSlice lStart len (removeSlice rStart len xs) = xs.take lStart ++
      (xs.drop (lStart + len)).take (rStart - (lStart + len)) ++ xs.drop (rStart + len) := by
  have hl_len : lStart + len ≤ (xs.take rStart).length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]; exact hlr
  rw [removeSlice_def, removeSlice_def, List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length hl_len, List.take_take, Nat.min_eq_left (by omega),
    List.drop_take, List.append_assoc]
private lemma bridge_split_extract {F O : Type*} [DecidableEq O] {r : NodeRoute F O}
    {lStart len rStart : ℕ} (hr : r.IsLifoFeasible)
    (hbr : IsRouteBridge r.nodes lStart len rStart) :
    let collapsed := (r.nodes.drop lStart).take len ++ (r.nodes.drop rStart).take len
    let reduced := removeSlice lStart len (removeSlice rStart len r.nodes)
    IsBalancedSignedSeq (collapsed.map RouteNode.event) ∧
      (NodeRoute.mk r.carried reduced).IsLifoFeasible ∧
      List.Disjoint ((collapsed.map RouteNode.event).map SignedOrder.orderOf)
        (fullUnsignedTrace r.carried (reduced.map RouteNode.event)) := by
  rcases (isRouteBridge_iff _ _ _ _).mp hbr with ⟨hlen, hlr, hrn, ⟨fL, hfL⟩, ⟨_, _⟩, hpair⟩
  let leftLeg := (r.nodes.drop lStart).take len
  let midSeg := (r.nodes.drop (lStart + len)).take (rStart - (lStart + len))
  let rightLeg := (r.nodes.drop rStart).take len; let ls := leftLeg.map fun n ↦ n.event.orderOf
  have hleft_len : leftLeg.length = len := by simp [leftLeg, List.length_take]; omega
  have hright_len : rightLeg.length = len := by simp [rightLeg, List.length_take]; omega
  have hls_len : ls.length = len := by simp [ls, hleft_len]
  have hls_ne : ls ≠ [] := fun h ↦ by have h0 := congrArg List.length h; simp [hls_len] at h0; omega
  have hleft_ev : leftLeg.map RouteNode.event = ls.map SignedOrder.pickup := by
    refine List.ext_getElem (by simp [ls]) fun k hk1 _ ↦ ?_
    have hk : k < len := by simpa [hleft_len] using hk1
    obtain ⟨o, ho⟩ := hfL k hk
    have hnd : leftLeg[k]? = some ⟨.pickup o, fL⟩ := by
      simpa [leftLeg, List.getElem?_take, List.getElem?_drop, hk] using ho
    have hget : leftLeg[k]'(by omega) = ⟨.pickup o, fL⟩ := by
      simpa [List.getElem?_eq_getElem (by omega : k < leftLeg.length)] using hnd
    simp [ls, hget]
  have hright_ev : rightLeg.map RouteNode.event = ls.reverse.map SignedOrder.delivery := by
    refine List.ext_getElem (by simp [hls_len, hright_len]) fun k hk1 _ ↦ ?_
    have hk : k < len := by simpa [hright_len] using hk1
    let k' := len - 1 - k; have hk' : k' < len := by omega
    have hp := hpair k' hk'; rw [show len - 1 - k' = k by omega] at hp; obtain ⟨o, ho⟩ := hfL k' hk'
    have hndL : leftLeg[k']? = some ⟨.pickup o, fL⟩ := by
      simpa [leftLeg, List.getElem?_take, List.getElem?_drop, hk'] using ho
    have hgetL : leftLeg[k']'(by omega) = ⟨.pickup o, fL⟩ := by
      simpa [List.getElem?_eq_getElem (by omega : k' < leftLeg.length)] using hndL
    have hR_ev : (rightLeg[k]'(by omega)).event = .delivery o := by
      have hndR : rightLeg[k]? = r.nodes[rStart + k]? := by simp [rightLeg, List.getElem?_drop, hk]
      have h1 : (r.nodes[rStart + k]?).map RouteNode.event = some (.delivery o) := by
        simpa [ho] using hp
      rw [← hndR, List.getElem?_eq_getElem (by omega : k < rightLeg.length)] at h1
      exact Option.some.inj h1
    have hls_rev : ls.reverse[k]'(by simp [hls_len]; omega) =
        ls[k']'(by simp [hls_len]; omega) := by rw [List.getElem_reverse]; congr 1; omega
    simp only [List.getElem_map, hR_ev, hls_rev]; simp [ls, hgetL]
  have hr_nodes : r.nodes =
      r.nodes.take lStart ++ (leftLeg ++ midSeg ++ rightLeg) ++ r.nodes.drop (rStart + len) := by
    have hA := eq_take_append_slice_append_drop rStart len r.nodes
    have hB := eq_take_append_slice_append_drop lStart len (r.nodes.take rStart)
    have hB1 : (r.nodes.take rStart).take lStart = r.nodes.take lStart :=
      List.take_take.trans (by congr 1; omega)
    have hB2 : ((r.nodes.take rStart).drop lStart).take len = leftLeg := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    have hB3 : (r.nodes.take rStart).drop (lStart + len) = midSeg := by rw [List.drop_take]
    rw [hB1, hB2, hB3] at hB; conv_lhs => rw [hA, hB]
    simp [leftLeg, midSeg, rightLeg, List.append_assoc]
  have hr1 := (NodeRoute.isLifoFeasible_iff_runLifoStack r).mp hr
  have hev_split : r.events = (r.nodes.take lStart).map RouteNode.event ++
      (ls.map SignedOrder.pickup ++ midSeg.map RouteNode.event ++
        ls.reverse.map SignedOrder.delivery) ++
      (r.nodes.drop (rStart + len)).map RouteNode.event := by
    rw [NodeRoute.events_def]; conv_lhs => rw [hr_nodes]
    simp only [List.map_append, hleft_ev, hright_ev]
  rw [hev_split] at hr1
  obtain ⟨hmid_bal, hfull_bal, hcoll_bal, hWF_e12, hRun_e12⟩ :=
    extract_bridge_isBalanced r.carried _ _ _ ls hls_ne hr1.1 hr1.2
  have hred_eq : removeSlice lStart len (removeSlice rStart len r.nodes) =
      r.nodes.take lStart ++ midSeg ++ r.nodes.drop (rStart + len) :=
    reduced_bridge_nodes_eq hlr hrn
  have hWF_mid : IsWellFormedSignedTrace r.carried
      (((r.nodes.take lStart).map RouteNode.event ++ ls.map SignedOrder.pickup) ++
        midSeg.map RouteNode.event ++ (ls.reverse.map SignedOrder.delivery ++
          (r.nodes.drop (rStart + len)).map RouteNode.event)) :=
    (by simp only [List.append_assoc] : ((r.nodes.take lStart).map RouteNode.event ++
      ls.map SignedOrder.pickup) ++ midSeg.map RouteNode.event ++
      (ls.reverse.map SignedOrder.delivery ++ (r.nodes.drop (rStart + len)).map RouteNode.event) =
      (r.nodes.take lStart).map RouteNode.event ++ (ls.map SignedOrder.pickup ++
        midSeg.map RouteNode.event ++ ls.reverse.map SignedOrder.delivery) ++
        (r.nodes.drop (rStart + len)).map RouteNode.event) ▸ hr1.1
  have hdisj_mid : List.Disjoint ((midSeg.map RouteNode.event).map SignedOrder.orderOf)
      (fullUnsignedTrace r.carried ((r.nodes.take lStart).map RouteNode.event ++
        (r.nodes.drop (rStart + len)).map RouteNode.event)) := fun x hx hmem ↦
    disjoint_of_isWellFormed_mid hWF_mid hmid_bal hx (mem_fullUnsignedTrace_sub (fun ev hev ↦ by
      simp only [List.mem_append] at hev ⊢
      exact hev.elim (fun h1 ↦ Or.inl (Or.inl h1)) (fun h2 ↦ Or.inr (Or.inr h2))) hmem)
  have hred_lifo : (NodeRoute.mk r.carried
      (removeSlice lStart len (removeSlice rStart len r.nodes))).IsLifoFeasible := by
    rw [NodeRoute.isLifoFeasible_iff_runLifoStack, NodeRoute.events_mk, hred_eq,
      List.map_append, List.map_append]
    exact ⟨insert_balanced_isWellFormedSignedTrace r.carried _ _ _ hWF_e12 hmid_bal hdisj_mid,
      insert_balanced_runLifoStack r.carried _ _ _ hRun_e12 hmid_bal.2⟩
  have hcoll_ev : (leftLeg ++ rightLeg).map RouteNode.event =
      ls.map SignedOrder.pickup ++ ls.reverse.map SignedOrder.delivery := by
    rw [List.map_append, hleft_ev, hright_ev]
  have hdisj_coll : List.Disjoint (((leftLeg ++ rightLeg).map RouteNode.event).map
      SignedOrder.orderOf) (fullUnsignedTrace r.carried
        ((removeSlice lStart len (removeSlice rStart len r.nodes)).map RouteNode.event)) := by
    have hd_ext := disjoint_of_isWellFormed_mid hr1.1 hfull_bal
    have hd_mid := disjoint_of_isWellFormed_mid hfull_bal.1 hmid_bal
    rw [hcoll_ev, hred_eq]; intro x hx hmem
    have hP : SignedOrder.orderOf ∘ (@SignedOrder.pickup O) = id := funext fun _ ↦ rfl
    have hD : SignedOrder.orderOf ∘ (@SignedOrder.delivery O) = id := funext fun _ ↦ rfl
    have hxls : x ∈ ls := by
      simp only [List.map_append, List.map_map, hP, hD, List.map_id, List.mem_append] at hx
      exact hx.elim id List.mem_reverse.mp
    have hx_br : x ∈ (ls.map SignedOrder.pickup ++ midSeg.map RouteNode.event ++
        ls.reverse.map SignedOrder.delivery).map SignedOrder.orderOf := by
      simp only [List.map_append, List.map_map, hP, hD, List.map_id, List.mem_append]
      exact Or.inl (Or.inl hxls)
    rw [fullUnsignedTrace_eq_append, List.mem_append] at hmem
    rcases hmem with hc | hrest
    · exact hd_ext hx_br (by rw [fullUnsignedTrace_eq_append, List.mem_append]; exact Or.inl hc)
    · simp only [List.map_append, List.mem_append] at hrest
      rcases hrest with (h1 | hm) | h2
      · refine hd_ext hx_br ?_; rw [fullUnsignedTrace_eq_append, List.mem_append, List.map_append,
          List.mem_append]; exact Or.inr (Or.inl h1)
      · refine hd_mid hm ?_; rw [fullUnsignedTrace_eq_append, List.nil_append, List.map_append,
          List.mem_append]; exact Or.inl (by simp only [List.map_map, hP, List.map_id]; exact hxls)
      · refine hd_ext hx_br ?_; rw [fullUnsignedTrace_eq_append, List.mem_append, List.map_append,
          List.mem_append]; exact Or.inr (Or.inr h2)
  exact ⟨hcoll_ev ▸ hcoll_bal, hred_lifo, hdisj_coll⟩
/-- `relocateBridgeFleet` preserves `FleetLifoFeasible` whenever `(lStart, len, rStart)` is a
bridge on `v₁` and (in the inter-route case `v₁ ≠ v₂`) vehicles `v₁` and `v₂` serve disjoint
orders. -/
theorem relocateBridgeFleet_preserves_lifo {F O V : Type*} [DecidableEq V] [DecidableEq O]
    {v₁ v₂ : V} {lStart len rStart p : ℕ} {R : FleetRoutes F O V}
    (hfeas : FleetLifoFeasible R) (hbr : IsRouteBridge (R v₁).nodes lStart len rStart)
    (hdisj : v₁ ≠ v₂ → List.Disjoint (fullUnsignedTrace (R v₁).carried (R v₁).events)
      (fullUnsignedTrace (R v₂).carried (R v₂).events)) :
    FleetLifoFeasible (relocateBridgeFleet v₁ v₂ lStart len rStart p R) := by
  obtain ⟨hbal_coll, hred_lifo, hdisj_red⟩ := bridge_split_extract (hfeas v₁) hbr
  exact twoRouteReloc_preserves_lifo hfeas hbal_coll hred_lifo hdisj_red fun hne x hx hmem ↦ by
    apply hdisj hne _ hmem
    simp only [List.map_append, List.mem_append] at hx
    exact hx.elim slice_order_mem_fullUnsignedTrace slice_order_mem_fullUnsignedTrace
end VnsNeighborhoodOperators
end Papers.arxiv_2405_01915
