module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhang Lu, "Note about network
   decomposition by maximum flow", arXiv:2410.15718, https://arxiv.org/abs/2410.15718. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15718.ResidualSCC
import Mathlib.Data.Fin.Basic
import TauCeti.Combinatorics.Network.CycleAdjustment

/-!
# Network Decomposition by Maximum Flow, Removable Sets, and Terminal Constraints

This module formalizes the remaining main results of Section 3 of Tianhang Lu, "Note about
network decomposition by maximum flow" (`arXiv:2410.15718v1`):

* **Theorem 3.3**: Characterization of the essential edges `A`, dummy I
  edges `C`, and dummy II edges `R` in terms of any maximum `s`–`t` flow `f` and the canonical
  residual strongly connected component family `maxFlowSCCFamily` ($\mathcal{B}$):
  - `C = {e ∈ E | ∃ B ∈ ℬ, α(e) ⊆ B}` (`mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily`)
  - `A = {e ∈ E | f(e) > 0 ∧ ∀ B ∈ ℬ, α(e) \ B ≠ ∅}`
    (`mem_essentialEdges_iff_pos_and_forall_mem_maxFlowSCCFamily`)
  - `R = {e ∈ E | f(e) = 0 ∧ ∀ B ∈ ℬ, α(e) \ B ≠ ∅}`
    (`mem_dummyIIEdges_iff_zero_and_forall_mem_maxFlowSCCFamily`)
* **Proposition 3.6**: For `B ∈ ℬ`, if `B` is a removable vertex set, then
  every maximum flow `f` vanishes on all edges entering or leaving `B` and restricts to a
  circulation on `D[B]` (`isRemovableVertexSet_implies_zero_boundary_and_circulation`). We also
  prove the exact bidirectional equivalence when boundary flow vanishes
  (`isRemovableVertexSet_iff_zero_boundary`) and give a 3-vertex path witness showing that
  internal circulation on `D[B]` alone does not imply removability
  (`README.md#formalization-notes`).
* **Proposition 3.7**: Under the standing assumption
  `DummyIILiesOnStPath` (line 313 of the source) that every dummy II edge lies on some directed
  `s`–`t` path in `D`, dummy II edges neither leave the start vertex set nor enter the end
  vertex set (`not_mem_start_and_not_mem_end_of_isDummyIIEdge`), and unconditionally under positive
  capacities, essential edges neither enter the start vertex set nor leave the end vertex set
  (`not_mem_start_and_not_mem_end_of_isEssentialEdge`).

## Main declarations

* `Papers.arxiv_2410_15718.isDummyIEdge_iff_exists_mem_maxFlowSCCFamily`
* `Papers.arxiv_2410_15718.mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily`
* `Papers.arxiv_2410_15718.mem_essentialEdges_iff_pos_and_forall_mem_maxFlowSCCFamily`
* `Papers.arxiv_2410_15718.mem_dummyIIEdges_iff_zero_and_forall_mem_maxFlowSCCFamily`
* `Papers.arxiv_2410_15718.IsInducedCirculation`
* `Papers.arxiv_2410_15718.isRemovableVertexSet_implies_zero_boundary_and_circulation`
* `Papers.arxiv_2410_15718.isRemovableVertexSet_iff_zero_boundary`
* `Papers.arxiv_2410_15718.not_isRemovableVertexSet_of_isInducedCirculation_witness`
* `Papers.arxiv_2410_15718.DummyIILiesOnStPath`
* `Papers.arxiv_2410_15718.not_mem_start_and_not_mem_end_of_isDummyIIEdge`
* `Papers.arxiv_2410_15718.not_mem_start_and_not_mem_end_of_isEssentialEdge`

## Source correspondence

Tianhang Lu, "Note about network decomposition by maximum flow", `arXiv:2410.15718v1`:
* Theorem `\ref{Thm:net-dec}` (lines 237–244):
  `mem_essentialEdges_iff_pos_and_forall_mem_maxFlowSCCFamily`,
  `mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily`,
  `mem_dummyIIEdges_iff_zero_and_forall_mem_maxFlowSCCFamily`.
* Proposition `\ref{Prop:remove}` (lines 298–304): `IsInducedCirculation`,
  `isRemovableVertexSet_implies_zero_boundary_and_circulation`,
  `isRemovableVertexSet_iff_zero_boundary`,
  `not_isRemovableVertexSet_of_isInducedCirculation_witness`.
* Standing assumption (line 313) & Proposition `\ref{Prop:start-end}` (lines 316–323):
  `DummyIILiesOnStPath`, `not_mem_start_and_not_mem_end_of_isDummyIIEdge`,
  `not_mem_start_and_not_mem_end_of_isEssentialEdge`.

## Formalization Notes

* In Proposition `\ref{Prop:remove}` (lines 298–304), removability implies that `f|_{D[B]}` is a
  circulation on `D[B]` (and that `f` vanishes on `\delta^-(B) \cup \delta^+(B)`), whereas the
  converse fails if `D[B]` has no internal edges: on a 3-vertex path `s → u → t` with unit
  capacities, `B = {u} ∈ ℬ` has `f|_{D[B]} = 0` (trivially a circulation), yet `B` is a direct
  vertex set rather than removable (`not_isRemovableVertexSet_of_isInducedCirculation_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2410_15718

open Finset TauCeti

universe u v w

/-! ### Cycle Augmentation Helpers -/

section CycleHelpers

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Augmenting an `s`–`t` flow along a positive-capacity residual closed walk produces another
`s`–`t` flow with the same value. -/
private noncomputable def augmentClosedWalk
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {x : V} (c : ArrowWalk (ResidualHom Q) x x) (hc : c.arrows.Nodup)
    {q : K} (hq : 0 ≤ q) (hle : ∀ a ∈ c.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2) :
    Flow cap s t where
  toFun := residualUpdate f.toFun (walkAssignment c q)
  mem_Icc := residualUpdate_walkAssignment_mem_Icc f.mem_Icc hc hq hle
  conserve v hvs hvt := by
    rw [excessAt_residualUpdate_walkAssignment_self]
    exact f.conserve v hvs hvt
  excessAt_sink_nonneg := by
    rw [excessAt_residualUpdate_walkAssignment_self]
    exact f.excessAt_sink_nonneg

private theorem isMaximum_augmentClosedWalk
    {cap : Assignment Q K} {s t : V} {f : Flow cap s t} (hf : f.IsMaximum)
    {x : V} (c : ArrowWalk (ResidualHom Q) x x) (hc : c.arrows.Nodup)
    {q : K} (hq : 0 ≤ q) (hle : ∀ a ∈ c.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2) :
    (augmentClosedWalk f c hc hq hle).IsMaximum := by
  rw [Flow.isMaximum_iff] at hf ⊢
  intro g
  have hval : (augmentClosedWalk f c hc hq hle).val = f.val := by
    rw [BoundedFlow.val_def, augmentClosedWalk,
      excessAt_residualUpdate_walkAssignment_self, ← BoundedFlow.val_def]
  rw [hval]
  exact hf g

private theorem exists_mid_flow_of_pos_reverse_reach
    {cap : Assignment Q K} {s t : V} {f : Flow cap s t} (hf : f.IsMaximum)
    {u v : V} (e : Q u v) (hlt : f.toFun e < cap e)
    (hvu : PositiveReachable (residualCapacity 0 cap f.toFun) v u) :
    IsDummyIEdge cap s t e := by
  obtain ⟨p, hp, hpos⟩ := positiveReachable_iff_exists_isPath.1 hvu
  by_cases hrev : ⟨v, u, (Sum.inr e : ResidualHom Q v u)⟩ ∈ p.arrows
  · have hpos_e : 0 < f.toFun e := by
      have := hpos ⟨v, u, Sum.inr e⟩ hrev
      simpa [residualCapacity_inr] using this
    exact ⟨f, hf, hpos_e, hlt⟩
  · let c : ArrowWalk (ResidualHom Q) v v := p.cons (Sum.inl e)
    have hc : c.IsCycle := hp.isCycle_cons (Sum.inl e)
    have hbot_pos : 0 < c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil := by
      rw [ArrowWalk.lt_bottleneck_iff]
      intro a ha
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hpos a ha
      · simpa [residualCapacity_inl] using sub_pos.2 hlt
    have h2 : (0 : K) < (2 : K)⁻¹ := inv_pos.2 zero_lt_two
    let q : K := (2 : K)⁻¹ * c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil
    have hq_pos : 0 < q := mul_pos h2 hbot_pos
    have hq_le : ∀ a ∈ c.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := by
      intro a ha
      have h1 : q ≤ c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil := by
        calc q = (2 : K)⁻¹ * c.bottleneck _ hc.arrows_ne_nil := rfl
          _ ≤ 1 * c.bottleneck _ hc.arrows_ne_nil :=
              mul_le_mul_of_nonneg_right (by norm_num) hbot_pos.le
          _ = c.bottleneck _ hc.arrows_ne_nil := one_mul _
      exact h1.trans (c.bottleneck_le ha)
    let f' : Flow cap s t := augmentClosedWalk f c hc.nodup_arrows hq_pos.le hq_le
    have hin_mem : ⟨u, v, (Sum.inl e : ResidualHom Q u v)⟩ ∈ c.arrows := by
      simp [c, ArrowWalk.arrows_cons]
    have hout_notMem : ⟨v, u, (Sum.inr e : ResidualHom Q v u)⟩ ∉ c.arrows := by
      simp only [c, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, hrev, false_or]
      intro h
      cases h
    have hfe' : f'.toFun e = f.toFun e + q := by
      rw [show f'.toFun = residualUpdate f.toFun (walkAssignment c q) from rfl,
        residualUpdate_apply,
        walkAssignment_eq_of_mem hc.nodup_arrows q hin_mem,
        walkAssignment_eq_zero_of_notMem c q hout_notMem, sub_zero]
    have hq_lt_cap : q < cap e - f.toFun e := by
      have hle' : c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil ≤
          residualCapacity 0 cap f.toFun (Sum.inl e) := c.bottleneck_le hin_mem
      have hle_cap : c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil ≤
          cap e - f.toFun e := by
        simpa [residualCapacity_inl] using hle'
      calc q = (2 : K)⁻¹ * c.bottleneck _ hc.arrows_ne_nil := rfl
        _ < 1 * c.bottleneck _ hc.arrows_ne_nil :=
            mul_lt_mul_of_pos_right (by norm_num) hbot_pos
        _ = c.bottleneck _ hc.arrows_ne_nil := one_mul _
        _ ≤ cap e - f.toFun e := hle_cap
    refine ⟨f', isMaximum_augmentClosedWalk hf c hc.nodup_arrows hq_pos.le hq_le, ?_, ?_⟩
    · rw [hfe']; exact add_pos_of_nonneg_of_pos (f.nonneg e) hq_pos
    · rw [hfe']; linarith

private theorem exists_mid_flow_of_pos_forward_reach
    {cap : Assignment Q K} {s t : V} {f : Flow cap s t} (hf : f.IsMaximum)
    {u v : V} (e : Q u v) (hpos : 0 < f.toFun e)
    (huv : PositiveReachable (residualCapacity 0 cap f.toFun) u v) :
    IsDummyIEdge cap s t e := by
  obtain ⟨p, hp, hpos_p⟩ := positiveReachable_iff_exists_isPath.1 huv
  by_cases hfwd : ⟨u, v, (Sum.inl e : ResidualHom Q u v)⟩ ∈ p.arrows
  · have hlt_e : f.toFun e < cap e := by
      have := hpos_p ⟨u, v, Sum.inl e⟩ hfwd
      simpa [residualCapacity_inl] using this
    exact ⟨f, hf, hpos, hlt_e⟩
  · let c : ArrowWalk (ResidualHom Q) u u := p.cons (Sum.inr e)
    have hc : c.IsCycle := hp.isCycle_cons (Sum.inr e)
    have hbot_pos : 0 < c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil := by
      rw [ArrowWalk.lt_bottleneck_iff]
      intro a ha
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hpos_p a ha
      · simpa [residualCapacity_inr] using hpos
    have h2 : (0 : K) < (2 : K)⁻¹ := inv_pos.2 zero_lt_two
    let q : K := (2 : K)⁻¹ * c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil
    have hq_pos : 0 < q := mul_pos h2 hbot_pos
    have hq_le : ∀ a ∈ c.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := by
      intro a ha
      have h1 : q ≤ c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil := by
        calc q = (2 : K)⁻¹ * c.bottleneck _ hc.arrows_ne_nil := rfl
          _ ≤ 1 * c.bottleneck _ hc.arrows_ne_nil :=
              mul_le_mul_of_nonneg_right (by norm_num) hbot_pos.le
          _ = c.bottleneck _ hc.arrows_ne_nil := one_mul _
      exact h1.trans (c.bottleneck_le ha)
    let f' : Flow cap s t := augmentClosedWalk f c hc.nodup_arrows hq_pos.le hq_le
    have hrev_mem : ⟨v, u, (Sum.inr e : ResidualHom Q v u)⟩ ∈ c.arrows := by
      simp [c, ArrowWalk.arrows_cons]
    have hfwd_notMem : ⟨u, v, (Sum.inl e : ResidualHom Q u v)⟩ ∉ c.arrows := by
      simp only [c, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, hfwd, false_or]
      intro h
      cases h
    have hfe' : f'.toFun e = f.toFun e - q := by
      rw [show f'.toFun = residualUpdate f.toFun (walkAssignment c q) from rfl,
        residualUpdate_apply,
        walkAssignment_eq_of_mem hc.nodup_arrows q hrev_mem,
        walkAssignment_eq_zero_of_notMem c q hfwd_notMem, add_zero]
    have hq_lt_fe : q < f.toFun e := by
      have hle' : c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil ≤
          residualCapacity 0 cap f.toFun (Sum.inr e) := c.bottleneck_le hrev_mem
      have hle_fe : c.bottleneck (residualCapacity 0 cap f.toFun) hc.arrows_ne_nil ≤ f.toFun e := by
        simpa [residualCapacity_inr] using hle'
      calc q = (2 : K)⁻¹ * c.bottleneck _ hc.arrows_ne_nil := rfl
        _ < 1 * c.bottleneck _ hc.arrows_ne_nil :=
            mul_lt_mul_of_pos_right (by norm_num) hbot_pos
        _ = c.bottleneck _ hc.arrows_ne_nil := one_mul _
        _ ≤ f.toFun e := hle_fe
    refine ⟨f', isMaximum_augmentClosedWalk hf c hc.nodup_arrows hq_pos.le hq_le, ?_, ?_⟩
    · rw [hfe']; exact sub_pos.2 hq_lt_fe
    · rw [hfe']; linarith [f.le_upper e]

end CycleHelpers

/-! ### Theorem 3.3: Network Decomposition by Maximum Flow -/

section TheoremNetDec

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Theorem 3.3(2), pointwise form.** Under positive capacities, an edge
`e` is dummy I if and only if its endpoints lie in a common component `B ∈ maxFlowSCCFamily`. -/
theorem isDummyIEdge_iff_exists_mem_maxFlowSCCFamily
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) (s t : V)
    {u v : V} (e : Q u v) :
    IsDummyIEdge cap s t e ↔
      ∃ B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t,
        edgeEndpoints (⟨u, v, e⟩ : Σ x y : V, Q x y) ⊆ B := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  constructor
  · rintro ⟨f', hf', hpos, hlt⟩
    obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f' u
    refine ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf').2 hB, ?_⟩
    rw [edgeEndpoints_subset_iff]
    refine ⟨huB, (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨?_, ?_⟩⟩
    · exact .single (.inl e) (by simpa [residualCapacity_inl] using sub_pos.2 hlt)
    · exact .single (.inr e) (by simpa [residualCapacity_inr] using hpos)
  · rintro ⟨B, hB, hsub⟩
    obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
    have hBf : B ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hB
    rw [edgeEndpoints_subset_iff] at hsub
    obtain ⟨huv, hvu⟩ := (mem_and_mem_iff_of_mem_residualSCCFamily hBf hsub.1).1 hsub.2
    rcases lt_or_eq_of_le (f.le_upper e) with hlt | heq
    · exact exists_mid_flow_of_pos_reverse_reach hf e hlt hvu
    · exact exists_mid_flow_of_pos_forward_reach hf e (heq ▸ hcap e) huv

/-- **Theorem 3.3(2).** Under positive capacities, the dummy I edge set
`C` consists of all edges whose endpoints lie inside a common residual SCC `B ∈ ℬ`. -/
theorem mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) (s t : V)
    (e : Σ u v : V, Q u v) :
    e ∈ dummyIEdges cap s t ↔
      ∃ B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t, edgeEndpoints e ⊆ B := by
  rcases e with ⟨u, v, e⟩
  exact isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e

/-- **Theorem 3.3(1).** Given any maximum `s`–`t` flow `f` under positive
capacities, `e` is an essential edge if and only if `f(e) > 0` and the endpoints of `e` do not lie
in any common component `B ∈ ℬ`. -/
theorem mem_essentialEdges_iff_pos_and_forall_mem_maxFlowSCCFamily
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) (e : Σ u v : V, Q u v) :
    e ∈ essentialEdges cap s t ↔
      0 < f.toFun e.2.2 ∧
        ∀ B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t,
          (edgeEndpoints e \ B).Nonempty := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  have hnotC : (¬ ∃ B ∈ maxFlowSCCFamily cap hcap0 s t, edgeEndpoints e ⊆ B) ↔
      ∀ B ∈ maxFlowSCCFamily cap hcap0 s t, (edgeEndpoints e \ B).Nonempty := by
    simp only [not_exists, not_and, Set.sdiff_nonempty]
  rw [← hnotC, ← mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily hcap s t e, mem_dummyIEdges_iff,
    mem_essentialEdges_iff]
  constructor
  · intro hA
    exact ⟨(hA f hf).symm ▸ hcap e.2.2, hA.not_isDummyIEdge⟩
  · rintro ⟨hpos, hnotC'⟩
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e.2.2 with hA | hC | hR
    · exact hA
    · exact (hnotC' hC).elim
    · exact (hpos.ne' (hR f hf)).elim

/-- **Theorem 3.3(3).** Given any maximum `s`–`t` flow `f` under positive
capacities, `e` is a dummy II edge if and only if `f(e) = 0` and the endpoints of `e` do not lie
in any common component `B ∈ ℬ`. -/
theorem mem_dummyIIEdges_iff_zero_and_forall_mem_maxFlowSCCFamily
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) (e : Σ u v : V, Q u v) :
    e ∈ dummyIIEdges cap s t ↔
      f.toFun e.2.2 = 0 ∧
        ∀ B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t,
          (edgeEndpoints e \ B).Nonempty := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  have hnotC : (¬ ∃ B ∈ maxFlowSCCFamily cap hcap0 s t, edgeEndpoints e ⊆ B) ↔
      ∀ B ∈ maxFlowSCCFamily cap hcap0 s t, (edgeEndpoints e \ B).Nonempty := by
    simp only [not_exists, not_and, Set.sdiff_nonempty]
  rw [← hnotC, ← mem_dummyIEdges_iff_exists_mem_maxFlowSCCFamily hcap s t e, mem_dummyIEdges_iff,
    mem_dummyIIEdges_iff]
  constructor
  · intro hR
    exact ⟨hR f hf, fun hC ↦ hC.not_isDummyIIEdge hR⟩
  · rintro ⟨hzero, hnotC'⟩
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e.2.2 with hA | hC | hR
    · exact ((hcap e.2.2).ne' ((hA f hf).symm.trans hzero)).elim
    · exact (hnotC' hC).elim
    · exact hR

end TheoremNetDec

/-! ### Proposition 3.6: Removable Vertex Sets and Internal Circulations -/

section RemovableSets

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The restriction of an assignment `f` to edges with both endpoints in `B : Set V` is a
circulation on `B` if flow conservation inside `B` holds at every vertex `v ∈ B`. -/
def IsInducedCirculation [AddCommMonoid K] (f : Assignment Q K) (B : Set V) : Prop := by
  classical
  exact ∀ v ∈ B,
    (∑ u ∈ Finset.univ.filter (· ∈ B), ∑ e : Q u v, f e) =
      (∑ w ∈ Finset.univ.filter (· ∈ B), ∑ e : Q v w, f e)

section RemovableProofs

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Proposition 3.6, forward direction.** If `B ∈ maxFlowSCCFamily` is
a removable vertex set, then for every maximum `s`–`t` flow `f`, all edges entering or leaving `B`
carry zero flow and the restriction of `f` to `D[B]` is a circulation on `B`. -/
theorem isRemovableVertexSet_implies_zero_boundary_and_circulation
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {B : Set V} (hB : B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    (hrem : IsRemovableVertexSet cap s t B) {f : Flow cap s t} (hf : f.IsMaximum) :
    (∀ ⦃u v : V⦄ (e : Q u v), u ∉ B → v ∈ B → f.toFun e = 0) ∧
    (∀ ⦃u v : V⦄ (e : Q u v), u ∈ B → v ∉ B → f.toFun e = 0) ∧
    IsInducedCirculation f.toFun B := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨hsB, htB, hnoA⟩ := isRemovableVertexSet_iff_forall_notMem_essentialEdges.1 hrem
  have hin_zero : ∀ ⦃u v : V⦄ (e : Q u v), u ∉ B → v ∈ B → f.toFun e = 0 := by
    intro u v e hu hv
    rcases isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap0 s t e with hA | hC | hR
    · exact (hnoA e hu hv hA).elim
    · obtain ⟨B', hB', hsub⟩ :=
        (isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).1 hC
      rw [edgeEndpoints_mk, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
      have hBB' : B = B' := by
        by_contra hne
        exact Set.disjoint_left.1
          (pairwise_disjoint_maxFlowSCCFamily cap hcap0 s t hB hB' hne) hv hsub.2
      exact (hu (hBB' ▸ hsub.1)).elim
    · exact hR f hf
  let Bfin : Finset V := Finset.univ.filter (· ∈ B)
  have hsum_excess : ∑ v ∈ Bfin, excessAt f.toFun v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvB : v ∈ B := (Finset.mem_filter.1 hv).2
    exact f.conserve v (fun h ↦ hsB (h ▸ hvB)) (fun h ↦ htB (h ▸ hvB))
  have hin_sum : arrowSum f.toFun Bfinᶜ Bfin = 0 := by
    rw [arrowSum_def]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    have huB : u ∉ B := by simpa [Bfin] using hu
    have hvB : v ∈ B := (Finset.mem_filter.1 hv).2
    exact hin_zero e huB hvB
  have hout_sum : arrowSum f.toFun Bfin Bfinᶜ = 0 := by
    have h1 : (∑ v ∈ Bfin, ∑ u : V, ∑ e : Q u v, f.toFun e) =
        (∑ u ∈ Bfin, ∑ v ∈ Bfin, ∑ e : Q u v, f.toFun e) +
        (∑ u ∈ Bfinᶜ, ∑ v ∈ Bfin, ∑ e : Q u v, f.toFun e) := by
      rw [Finset.sum_comm, ← Finset.union_compl Bfin, Finset.sum_union disjoint_compl_right,
        add_comm]
    have h2 : (∑ u ∈ Bfin, ∑ v : V, ∑ e : Q u v, f.toFun e) =
        (∑ u ∈ Bfin, ∑ v ∈ Bfin, ∑ e : Q u v, f.toFun e) +
        (∑ u ∈ Bfin, ∑ v ∈ Bfinᶜ, ∑ e : Q u v, f.toFun e) := by
      have hpart : ∀ u ∈ Bfin, (∑ v : V, ∑ e : Q u v, f.toFun e) =
          (∑ v ∈ Bfin, ∑ e : Q u v, f.toFun e) +
            (∑ v ∈ Bfinᶜ, ∑ e : Q u v, f.toFun e) := fun u _ ↦ by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    have hsplit : ∑ v ∈ Bfin, excessAt f.toFun v =
        arrowSum f.toFun Bfinᶜ Bfin - arrowSum f.toFun Bfin Bfinᶜ := by
      simp only [excessAt_def, arrowSum_def, Finset.sum_sub_distrib, h1, h2]
      abel
    rw [hsum_excess, hin_sum, zero_sub, eq_comm, neg_eq_zero] at hsplit
    exact hsplit
  have hout_zero : ∀ ⦃u v : V⦄ (e : Q u v), u ∈ B → v ∉ B → f.toFun e = 0 := by
    intro u v e hu hv
    have hu_mem : u ∈ Bfin := Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩
    have hv_mem : v ∈ Bfinᶜ := by simpa [Bfin] using hv
    rw [arrowSum_def] at hout_sum
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 hout_sum u hu_mem
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 h1 v hv_mem
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ f.nonneg e').1 h2 e (Finset.mem_univ e)
  refine ⟨hin_zero, hout_zero, fun v hvB ↦ ?_⟩
  have hcon := f.conserve v (fun h ↦ hsB (h ▸ hvB)) (fun h ↦ htB (h ▸ hvB))
  rw [excessAt_def, sub_eq_zero] at hcon
  have hin_all : (∑ u : V, ∑ e : Q u v, f.toFun e) =
      (∑ u ∈ Bfin, ∑ e : Q u v, f.toFun e) + (∑ u ∈ Bfinᶜ, ∑ e : Q u v, f.toFun e) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hout_all : (∑ w : V, ∑ e : Q v w, f.toFun e) =
      (∑ w ∈ Bfin, ∑ e : Q v w, f.toFun e) + (∑ w ∈ Bfinᶜ, ∑ e : Q v w, f.toFun e) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hin_c : (∑ u ∈ Bfinᶜ, ∑ e : Q u v, f.toFun e) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun e _ ↦
      hin_zero e (by simpa [Bfin] using hu) hvB
  have hout_c : (∑ w ∈ Bfinᶜ, ∑ e : Q v w, f.toFun e) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun e _ ↦
      hout_zero e hvB (by simpa [Bfin] using hw)
  rw [hin_all, hout_all, hin_c, hout_c, add_zero, add_zero] at hcon
  exact hcon

/-- **Proposition 3.6, bidirectional characterization with zero boundary
flow.** Under positive capacities, `B ∈ maxFlowSCCFamily` is removable if and only if `s, t ∉ B`
and every maximum `s`–`t` flow vanishes on all edges entering or leaving `B`. -/
theorem isRemovableVertexSet_iff_zero_boundary
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {B : Set V} (hB : B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t) :
    IsRemovableVertexSet cap s t B ↔
      s ∉ B ∧ t ∉ B ∧ ∀ f : Flow cap s t, f.IsMaximum →
        (∀ ⦃u v : V⦄ (e : Q u v), u ∉ B → v ∈ B → f.toFun e = 0) ∧
        (∀ ⦃u v : V⦄ (e : Q u v), u ∈ B → v ∉ B → f.toFun e = 0) := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  constructor
  · intro hrem
    refine ⟨hrem.1, hrem.2.1, fun f hf ↦ ?_⟩
    obtain ⟨hin, hout, _⟩ :=
      isRemovableVertexSet_implies_zero_boundary_and_circulation hcap hB hrem hf
    exact ⟨hin, hout⟩
  · rintro ⟨hsB, htB, hzero⟩
    rw [isRemovableVertexSet_iff_forall_notMem_essentialEdges]
    refine ⟨hsB, htB, fun u v e hu hv hA ↦ ?_⟩
    obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
    have h1 := (hzero f hf).1 e hu hv
    have h2 := hA f hf
    exact (hcap e).ne' (h2.symm.trans h1)

end RemovableProofs

/-- **Counterexample witness to the converse of Proposition 3.6.** On the
3-vertex directed path `0 → 1 → 2` (`s = 0`, `t = 2`) with unit capacities, `B = {1}` belongs to
`maxFlowSCCFamily` and satisfies `IsInducedCirculation f.toFun B` for every maximum flow `f`
(since `D[B]` has no internal edges), yet `B` is a direct vertex set and not removable. -/
theorem not_isRemovableVertexSet_of_isInducedCirculation_witness :
    ∃ (cap : Assignment (fun u v : Fin 3 ↦ PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))) ℝ)
      (hcap : ∀ ⦃u v : Fin 3⦄ (e : PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))), 0 < cap e),
      let B : Set (Fin 3) := {1}
      B ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) 0 2 ∧
      (∀ f : Flow cap 0 2, f.IsMaximum → IsInducedCirculation f.toFun B) ∧
      ¬ IsRemovableVertexSet cap 0 2 B := by
  let Q : Fin 3 → Fin 3 → Type := fun u v ↦ PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
  let cap : Assignment Q ℝ := fun _ _ _ ↦ 1
  have hcap : ∀ ⦃u v : Fin 3⦄ (e : Q u v), 0 < cap e := fun _ _ _ ↦ zero_lt_one
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  let e01 : Q 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e12 : Q 1 2 := ⟨Or.inr ⟨rfl, rfl⟩⟩
  have hsum_f : ∀ (g : Assignment Q ℝ) (a b : Fin 3),
      (∑ e : Q a b, g e) =
        if h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then g ⟨h⟩ else 0 := by
    intro g a b
    split_ifs with h
    · exact Finset.sum_eq_single_of_mem (⟨h⟩ : Q a b) (Finset.mem_univ _)
        fun b' _ hb ↦ absurd (Subsingleton.elim b' _) hb
    · exact Finset.sum_eq_zero fun e _ ↦ (h e.down).elim
  let g₀ : Assignment Q ℝ := fun _ _ _ ↦ 1
  let f₀ : Flow cap 0 2 := {
    toFun := g₀
    mem_Icc := ⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl⟩
    conserve := fun v hv0 hv2 ↦ by
      fin_cases v
      · exact (hv0 rfl).elim
      · simp only [excessAt_def, Fin.sum_univ_three, hsum_f]; simp [g₀]
      · exact (hv2 rfl).elim
    excessAt_sink_nonneg := by
      simp only [excessAt_def, Fin.sum_univ_three, hsum_f]; simp [g₀]
  }
  have hf₀_val : f₀.val = 1 := by
    rw [← flow_val_eq_arrowSum_source f₀]
    simp only [arrowSum_def, Fin.sum_univ_three, hsum_f]; simp [f₀, g₀]
  have hf_eq_one : ∀ f : Flow cap 0 2, f.toFun e01 = f.val ∧ f.toFun e12 = f.val := by
    intro f
    have hsrc : f.val = f.toFun e01 := by
      rw [← flow_val_eq_arrowSum_source f]
      simp [arrowSum_def, Fin.sum_univ_three, hsum_f, e01]
    have hmid : excessAt f.toFun 1 = 0 := f.conserve 1 (by decide) (by decide)
    have heq12 : f.toFun e01 = f.toFun e12 := by
      simpa [excessAt_def, hsum_f, sub_eq_zero] using hmid
    exact ⟨hsrc.symm, heq12.symm.trans hsrc.symm⟩
  have hf₀_max : f₀.IsMaximum := by
    rw [Flow.isMaximum_iff]
    intro f
    rw [hf₀_val, ← (hf_eq_one f).1]
    exact f.le_upper e01
  have hA01 : IsEssentialEdge cap 0 2 e01 := by
    intro f hf
    rw [(hf_eq_one f).1, isMaximum_flow_val_eq hf hf₀_max, hf₀_val]
  let B : Set (Fin 3) := {1}
  refine ⟨cap, hcap, ?_, ?_, ?_⟩
  · rw [mem_maxFlowSCCFamily_iff hcap0 hf₀_max, mem_residualSCCFamily_iff]
    refine ⟨1, ?_⟩
    ext w
    fin_cases w
    · refine ⟨fun h ↦ by simp at h, fun h ↦ ?_⟩
      obtain ⟨hreach, _⟩ := BoundedFlow.residualComponent_eq_residualComponent.1 h
      have hnot : ¬ PositiveReachable (residualCapacity 0 cap f₀.toFun) 0 1 := by
        intro hr
        have hmem := PositiveReachable.mem_of_mem hr (C := ({0} : Set (Fin 3)))
          (by simp) (fun a b e' ha hpos ↦ ?_)
        · simp at hmem
        · fin_cases a <;> fin_cases b <;> rcases e' with ⟨⟨he⟩⟩ | ⟨⟨he⟩⟩ <;>
            simp [Q, residualCapacity_inl, f₀, g₀, cap] at ha he hpos
      exact (hnot hreach).elim
    · simp
    · refine ⟨fun h ↦ by simp at h, fun h ↦ ?_⟩
      obtain ⟨_, hreach⟩ := BoundedFlow.residualComponent_eq_residualComponent.1 h
      have hnot : ¬ PositiveReachable (residualCapacity 0 cap f₀.toFun) 1 2 := by
        intro hr
        have hmem := PositiveReachable.mem_of_mem hr (C := ({0, 1} : Set (Fin 3)))
          (by simp) (fun a b e' ha hpos ↦ ?_)
        · simp at hmem
        · fin_cases a <;> fin_cases b <;> rcases e' with ⟨⟨he⟩⟩ | ⟨⟨he⟩⟩ <;>
            simp [Q, residualCapacity_inl, residualCapacity_inr, f₀, g₀, cap] at ha he hpos ⊢
      exact (hnot hreach).elim
  · intro f _ v hvB
    have hv1 : v = 1 := hvB
    subst hv1
    dsimp [IsInducedCirculation]
    simp only [Set.mem_singleton_iff]
    rfl
  · rw [isRemovableVertexSet_iff_forall_notMem_essentialEdges]
    rintro ⟨_, _, hno⟩
    exact hno e01 (by simp) (by simp) hA01

end RemovableSets

/-! ### Proposition 3.7: Start and End Vertex Set Constraints -/

section StartEndConstraints

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

section WalkHelpers

private def reverseInrWalk {a : V} :
    ∀ {b : V}, ArrowWalk Q a b → ArrowWalk (ResidualHom Q) b a
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil a
  | _, @Quiver.Path.cons _ .(_) _ _ b p e =>
      ((ArrowWalk.nil b).cons (Sum.inr e)).comp (reverseInrWalk p)

private theorem mem_arrows_reverseInrWalk {a b x y : V}
    {p : ArrowWalk Q a b} {d : ResidualHom Q x y}
    (hd : ⟨x, y, d⟩ ∈ (reverseInrWalk p).arrows) :
    ∃ e : Q y x, d = Sum.inr e ∧ ⟨y, x, e⟩ ∈ p.arrows := by
  induction p with
  | nil => simp [reverseInrWalk] at hd
  | @cons w z p e ih =>
    change ArrowWalk Q a w at p
    change Q w z at e
    have hcomp : (reverseInrWalk (p.cons e)).arrows =
        [⟨z, w, (Sum.inr e : ResidualHom Q z w)⟩] ++ (reverseInrWalk p).arrows := by
      simp [reverseInrWalk]
    rw [hcomp, List.mem_append, List.mem_singleton] at hd
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rcases hd with hd | hd
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
      obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hd)
      obtain rfl := eq_of_heq hd
      exact ⟨e, rfl, Or.inr rfl⟩
    · obtain ⟨e', rfl, hm⟩ := ih hd
      exact ⟨e', rfl, Or.inl hm⟩

private theorem positiveReachable_of_pos_cycle [AddCommGroup K] [LinearOrder K]
    {cap f : Assignment Q K}
    {x : V} {c : ArrowWalk Q x x} (hc : ∀ a ∈ c.arrows, 0 < f a.2.2)
    {u v : V} (e : Q u v) (he : ⟨u, v, e⟩ ∈ c.arrows) :
    PositiveReachable (residualCapacity 0 cap f) u v := by
  obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  have hp_pos : ∀ a ∈ (p₂.comp p₁).arrows, 0 < f a.2.2 := by
    intro a ha
    apply hc a
    rw [hp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]
    rw [ArrowWalk.arrows_comp, List.mem_append] at ha
    rcases ha with hm | hm <;> simp [hm]
  refine positiveReachable_def.2 ⟨reverseInrWalk (p₂.comp p₁), fun b hb ↦ ?_⟩
  rcases b with ⟨y, z, d⟩
  obtain ⟨e', rfl, hd⟩ := mem_arrows_reverseInrWalk hb
  simpa [residualCapacity_inr] using hp_pos ⟨z, y, e'⟩ hd

end WalkHelpers

variable [Fintype V] [∀ u v, Fintype (Q u v)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Standing assumption on dummy II edges (`\label{Sec:net-dec}`, line 313).** Every dummy II
edge `(u, v)` lies on at least one directed `s`–`t` walk in `D`. -/
def DummyIILiesOnStPath (cap : Assignment Q K) (s t : V) : Prop :=
  ∀ ⦃u v : V⦄ (e : Q u v), IsDummyIIEdge cap s t e →
    Nonempty (ArrowWalk Q s u) ∧ Nonempty (ArrowWalk Q v t)

private theorem exists_cycle_pos_of_isCirculation
    {f : Assignment Q K} (hcirc : IsCirculation f) (hf : 0 ≤ f)
    {u v : V} (e : Q u v) (hpos : 0 < f e) :
    ∃ (x : V) (c : ArrowWalk Q x x),
      c.IsCycle ∧ ⟨u, v, e⟩ ∈ c.arrows ∧ ∀ a ∈ c.arrows, 0 < f a.2.2 := by
  classical
  obtain ⟨D, -⟩ := exists_pathCycleDecomposition ⊤ hf (fun _ _ _ ↦ AddSubgroup.mem_top _)
  have hpaths := D.paths_eq_nil hcirc
  have hsum : (D.cycles.map WeightedClosedWalk.assignment).sum e = f e := by
    have h1 := congrFun (congrFun (congrFun D.pathAssignment_add_cycleAssignment u) v) e
    rw [D.pathAssignment_def, hpaths, List.map_nil, List.sum_nil, D.cycleAssignment_def,
      zero_add] at h1
    exact h1
  have hex : ∃ c ∈ D.cycles, 0 < c.assignment e := by
    by_contra hno
    push Not at hno
    have hle : (D.cycles.map WeightedClosedWalk.assignment).sum e ≤ 0 := by
      have haux : ∀ l : List (WeightedClosedWalk Q K),
          (∀ c ∈ l, c.assignment e ≤ 0) → (l.map WeightedClosedWalk.assignment).sum e ≤ 0 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons c tl ih =>
          intro hl
          rw [List.map_cons, List.sum_cons]
          exact add_nonpos (hl c (List.mem_cons_self ..))
            (ih fun c' hc' ↦ hl c' (List.mem_cons_of_mem _ hc'))
      exact haux D.cycles hno
    exact hpos.not_ge (hsum ▸ hle)
  obtain ⟨c, hc, hce⟩ := hex
  have hmem : ⟨u, v, e⟩ ∈ c.walk.arrows := by
    by_contra hnm
    rw [WeightedClosedWalk.assignment_def,
      walkAssignment_eq_zero_of_notMem c.walk c.weight hnm] at hce
    exact lt_irrefl 0 hce
  exact ⟨c.base, c.walk, D.isCycle_walk c hc, hmem,
    fun a ha ↦ D.pos_of_mem_arrows_of_mem_cycles hc ha⟩

private theorem zero_crossing_of_closed_inflow [DecidableEq V]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    (W : Finset V) (hsW : s ∉ W) (htW : t ∉ W)
    (hin : ∀ ⦃x y : V⦄ (e : Q x y), x ∉ W → y ∈ W → f.toFun e = 0) :
    (∀ ⦃x y : V⦄ (e : Q x y), x ∈ W → y ∉ W → f.toFun e = 0) ∧
    IsCirculation (Q := Q) (fun x y e ↦ if x ∈ W ∧ y ∈ W then f.toFun e else 0) := by
  have hsum_excess : ∑ v ∈ W, excessAt f.toFun v = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      f.conserve v (fun h ↦ hsW (h ▸ hv)) (fun h ↦ htW (h ▸ hv))
  have hin_sum : arrowSum f.toFun Wᶜ W = 0 := by
    rw [arrowSum_def]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    exact hin e (by simpa using hx) hy
  have hout_sum : arrowSum f.toFun W Wᶜ = 0 := by
    have h1 : (∑ v ∈ W, ∑ x : V, ∑ e : Q x v, f.toFun e) =
        (∑ x ∈ W, ∑ v ∈ W, ∑ e : Q x v, f.toFun e) +
        (∑ x ∈ Wᶜ, ∑ v ∈ W, ∑ e : Q x v, f.toFun e) := by
      rw [Finset.sum_comm, ← Finset.union_compl W, Finset.sum_union disjoint_compl_right,
        add_comm]
    have h2 : (∑ x ∈ W, ∑ y : V, ∑ e : Q x y, f.toFun e) =
        (∑ x ∈ W, ∑ y ∈ W, ∑ e : Q x y, f.toFun e) +
        (∑ x ∈ W, ∑ y ∈ Wᶜ, ∑ e : Q x y, f.toFun e) := by
      have hpart : ∀ x ∈ W, (∑ y : V, ∑ e : Q x y, f.toFun e) =
          (∑ y ∈ W, ∑ e : Q x y, f.toFun e) + (∑ y ∈ Wᶜ, ∑ e : Q x y, f.toFun e) := fun x _ ↦ by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    have hsplit : ∑ v ∈ W, excessAt f.toFun v =
        arrowSum f.toFun Wᶜ W - arrowSum f.toFun W Wᶜ := by
      simp only [excessAt_def, arrowSum_def, Finset.sum_sub_distrib, h1, h2]
      abel
    rw [hsum_excess, hin_sum, zero_sub, eq_comm, neg_eq_zero] at hsplit
    exact hsplit
  have hout : ∀ ⦃x y : V⦄ (e : Q x y), x ∈ W → y ∉ W → f.toFun e = 0 := by
    intro x y e hx hy
    have hyc : y ∈ Wᶜ := Finset.mem_compl.2 hy
    rw [arrowSum_def] at hout_sum
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 hout_sum x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 h1 y hyc
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ f.nonneg e').1 h2 e (Finset.mem_univ e)
  refine ⟨hout, (isCirculation_iff _).2 fun v ↦ ?_⟩
  by_cases hv : v ∈ W
  · have hcon := f.conserve v (fun h ↦ hsW (h ▸ hv)) (fun h ↦ htW (h ▸ hv))
    have hin_v : (∑ x : V, ∑ e : Q x v, if x ∈ W ∧ v ∈ W then f.toFun e else 0) =
        ∑ x : V, ∑ e : Q x v, f.toFun e := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hx : x ∈ W
      · simp [hx, hv]
      · simp [hx, hin e hx hv]
    have hout_v : (∑ y : V, ∑ e : Q v y, if v ∈ W ∧ y ∈ W then f.toFun e else 0) =
        ∑ y : V, ∑ e : Q v y, f.toFun e := by
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hy : y ∈ W
      · simp [hv, hy]
      · simp [hy, hout e hv hy]
    rw [excessAt_def, hin_v, hout_v]
    simpa [excessAt_def] using hcon
  · simp [excessAt_def, hv]

private theorem zero_crossing_of_closed_outflow [DecidableEq V]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    (W : Finset V) (hsW : s ∉ W) (htW : t ∉ W)
    (hout : ∀ ⦃x y : V⦄ (e : Q x y), x ∈ W → y ∉ W → f.toFun e = 0) :
    (∀ ⦃x y : V⦄ (e : Q x y), x ∉ W → y ∈ W → f.toFun e = 0) ∧
    IsCirculation (Q := Q) (fun x y e ↦ if x ∈ W ∧ y ∈ W then f.toFun e else 0) := by
  have hsum_excess : ∑ v ∈ W, excessAt f.toFun v = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      f.conserve v (fun h ↦ hsW (h ▸ hv)) (fun h ↦ htW (h ▸ hv))
  have hout_sum : arrowSum f.toFun W Wᶜ = 0 := by
    rw [arrowSum_def]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    exact hout e hx (by simpa using hy)
  have hin_sum : arrowSum f.toFun Wᶜ W = 0 := by
    have h1 : (∑ v ∈ W, ∑ x : V, ∑ e : Q x v, f.toFun e) =
        (∑ x ∈ W, ∑ v ∈ W, ∑ e : Q x v, f.toFun e) +
        (∑ x ∈ Wᶜ, ∑ v ∈ W, ∑ e : Q x v, f.toFun e) := by
      rw [Finset.sum_comm, ← Finset.union_compl W, Finset.sum_union disjoint_compl_right,
        add_comm]
    have h2 : (∑ x ∈ W, ∑ y : V, ∑ e : Q x y, f.toFun e) =
        (∑ x ∈ W, ∑ y ∈ W, ∑ e : Q x y, f.toFun e) +
        (∑ x ∈ W, ∑ y ∈ Wᶜ, ∑ e : Q x y, f.toFun e) := by
      have hpart : ∀ x ∈ W, (∑ y : V, ∑ e : Q x y, f.toFun e) =
          (∑ y ∈ W, ∑ e : Q x y, f.toFun e) + (∑ y ∈ Wᶜ, ∑ e : Q x y, f.toFun e) := fun x _ ↦ by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    have hsplit : ∑ v ∈ W, excessAt f.toFun v =
        arrowSum f.toFun Wᶜ W - arrowSum f.toFun W Wᶜ := by
      simp only [excessAt_def, arrowSum_def, Finset.sum_sub_distrib, h1, h2]
      abel
    rw [hsum_excess, hout_sum, sub_zero] at hsplit
    exact hsplit.symm
  have hin : ∀ ⦃x y : V⦄ (e : Q x y), x ∉ W → y ∈ W → f.toFun e = 0 := by
    intro x y e hx hy
    have hxc : x ∈ Wᶜ := Finset.mem_compl.2 hx
    rw [arrowSum_def] at hin_sum
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 hin_sum x hxc
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun e' _ ↦ f.nonneg e').1 h1 y hy
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ f.nonneg e').1 h2 e (Finset.mem_univ e)
  refine ⟨hin, (isCirculation_iff _).2 fun v ↦ ?_⟩
  by_cases hv : v ∈ W
  · have hcon := f.conserve v (fun h ↦ hsW (h ▸ hv)) (fun h ↦ htW (h ▸ hv))
    have hin_v : (∑ x : V, ∑ e : Q x v, if x ∈ W ∧ v ∈ W then f.toFun e else 0) =
        ∑ x : V, ∑ e : Q x v, f.toFun e := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hx : x ∈ W
      · simp [hx, hv]
      · simp [hx, hin e hx hv]
    have hout_v : (∑ y : V, ∑ e : Q v y, if v ∈ W ∧ y ∈ W then f.toFun e else 0) =
        ∑ y : V, ∑ e : Q v y, f.toFun e := by
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hy : y ∈ W
      · simp [hv, hy]
      · simp [hy, hout e hv hy]
    rw [excessAt_def, hin_v, hout_v]
    simpa [excessAt_def] using hcon
  · simp [excessAt_def, hv]

private theorem not_isEssentialEdge_of_closed_circulation [DecidableEq V]
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) (W : Finset V)
    (hcirc : IsCirculation (Q := Q) (fun x y d ↦ if x ∈ W ∧ y ∈ W then f.toFun d else 0))
    {u v : V} (e : Q u v) (huW : u ∈ W) (hvW : v ∈ W) (hfe_pos : 0 < f.toFun e) :
    ¬ IsEssentialEdge cap s t e := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  let fin : Assignment Q K := fun x y d ↦ if x ∈ W ∧ y ∈ W then f.toFun d else 0
  have hfin_nonneg : 0 ≤ fin := fun x y d ↦ by
    dsimp [fin]; split_ifs <;> [exact f.nonneg d; exact le_rfl]
  have hfin_pos : 0 < fin e := by simpa [fin, huW, hvW] using hfe_pos
  obtain ⟨_, c, _, hmem_c, hc_pos⟩ := exists_cycle_pos_of_isCirculation hcirc hfin_nonneg e hfin_pos
  have hc_f_pos : ∀ a ∈ c.arrows, 0 < f.toFun a.2.2 := fun a ha ↦ by
    have ha' := hc_pos a ha
    change 0 < (if a.1 ∈ W ∧ a.2.1 ∈ W then f.toFun a.2.2 else 0) at ha'
    split_ifs at ha' with h
    · exact ha'
    · exact (lt_irrefl 0 ha').elim
  have huv := positiveReachable_of_pos_cycle (cap := cap) hc_f_pos e hmem_c
  have hvu : PositiveReachable (residualCapacity 0 cap f.toFun) v u :=
    .single (.inr e) (by simpa [residualCapacity_inr] using hfe_pos)
  obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
  have hvB : v ∈ B := (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨huv, hvu⟩
  exact fun hA ↦ hA.not_isDummyIEdge ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
    ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
      (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩)

/-- Under positive capacities, an essential edge `e : Q u v` prevents `v` from being positively
reachable from `s` and prevents `t` from being positively reachable from `u` in the residual
network of any maximum `s`–`t` flow. -/
theorem not_positiveReachable_of_isEssentialEdge
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {f : Flow cap s t} (hf : f.IsMaximum) {u v : V} (e : Q u v)
    (hA : IsEssentialEdge cap s t e) :
    ¬ PositiveReachable (residualCapacity 0 cap f.toFun) s v ∧
    ¬ PositiveReachable (residualCapacity 0 cap f.toFun) u t := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  have hfe_pos : 0 < f.toFun e := (hA f hf).symm ▸ hcap e
  have hvu : PositiveReachable (residualCapacity 0 cap f.toFun) v u :=
    .single (.inr e) (by simpa [residualCapacity_inr] using hfe_pos)
  refine ⟨fun hsv ↦ ?_, fun hut ↦ ?_⟩
  · have hsu : PositiveReachable (residualCapacity 0 cap f.toFun) s u := hsv.trans hvu
    let W : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) s w ∧
      ¬ PositiveReachable (residualCapacity 0 cap f.toFun) w s
    have hsW : s ∉ W := by simp [W, PositiveReachable.refl]
    have htW : t ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hst'
      exact False.elim ((Flow.isMaximum_iff_not_positiveReachable hst f).1 hf hst')
    have hin : ∀ ⦃x y : V⦄ (d : Q x y), x ∉ W → y ∈ W → f.toFun d = 0 := by
      intro x y d hx hy
      by_contra hne
      have hpos : 0 < f.toFun d := lt_of_le_of_ne (f.nonneg d) (Ne.symm hne)
      have hyx : PositiveReachable (residualCapacity 0 cap f.toFun) y x :=
        .single (.inr d) (by simpa [residualCapacity_inr] using hpos)
      obtain ⟨hsy, hys_not⟩ := (Finset.mem_filter.1 hy).2
      have hxs : PositiveReachable (residualCapacity 0 cap f.toFun) x s := by
        by_contra hxs_not
        exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, hsy.trans hyx, hxs_not⟩)
      exact hys_not (hyx.trans hxs)
    obtain ⟨hout, hcirc⟩ := zero_crossing_of_closed_inflow f W hsW htW hin
    have huW : u ∈ W := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ u, hsu, fun hus ↦ ?_⟩
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
      have hvB : v ∈ B :=
        (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨hus.trans hsv, hvu⟩
      exact hA.not_isDummyIEdge ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
        ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
          (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩)
    have hvW : v ∈ W := by
      by_contra hv_not
      exact hfe_pos.ne' (hout e huW hv_not)
    exact not_isEssentialEdge_of_closed_circulation hcap hf W hcirc e huW hvW hfe_pos hA
  · have hvt : PositiveReachable (residualCapacity 0 cap f.toFun) v t := hvu.trans hut
    let W' : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) w t ∧
      ¬ PositiveReachable (residualCapacity 0 cap f.toFun) t w
    have hsW' : s ∉ W' := by
      simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hst'
      exact False.elim ((Flow.isMaximum_iff_not_positiveReachable hst f).1 hf hst')
    have htW' : t ∉ W' := by simp [W', PositiveReachable.refl]
    have hout : ∀ ⦃x y : V⦄ (d : Q x y), x ∈ W' → y ∉ W' → f.toFun d = 0 := by
      intro x y d hx hy
      by_contra hne
      have hpos : 0 < f.toFun d := lt_of_le_of_ne (f.nonneg d) (Ne.symm hne)
      have hyx : PositiveReachable (residualCapacity 0 cap f.toFun) y x :=
        .single (.inr d) (by simpa [residualCapacity_inr] using hpos)
      obtain ⟨hxt, htx_not⟩ := (Finset.mem_filter.1 hx).2
      have hty : PositiveReachable (residualCapacity 0 cap f.toFun) t y := by
        by_contra hty_not
        exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, hyx.trans hxt, hty_not⟩)
      exact htx_not (hty.trans hyx)
    obtain ⟨hin, hcirc⟩ := zero_crossing_of_closed_outflow f W' hsW' htW' hout
    have hvW' : v ∈ W' := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ v, hvt, fun htv ↦ ?_⟩
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
      have hvB : v ∈ B :=
        (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨hut.trans htv, hvu⟩
      exact hA.not_isDummyIEdge ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
        ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
          (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩)
    have huW' : u ∈ W' := by
      by_contra hu_not
      exact hfe_pos.ne' (hin e hu_not hvW')
    exact not_isEssentialEdge_of_closed_circulation hcap hf W' hcirc e huW' hvW' hfe_pos hA

/-- **Proposition 3.7(2).** Under positive capacities and `s ≠ t`, if
`e = (u, v)` is an essential edge, then `v` does not belong to the start vertex set and `u` does
not belong to the end vertex set. -/
theorem not_mem_start_and_not_mem_end_of_isEssentialEdge
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    {Bs Bt : Set V}
    (hBs : Bs ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    (hstart : IsStartVertexSet s Bs)
    (hBt : Bt ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    (hend : IsEndVertexSet t Bt)
    {u v : V} (e : Q u v) (hA : IsEssentialEdge cap s t e) :
    v ∉ Bs ∧ u ∉ Bt := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  have hBsf : Bs ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hBs
  have hBtf : Bt ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hBt
  obtain ⟨hnot_sv, hnot_ut⟩ := not_positiveReachable_of_isEssentialEdge hcap hst hf e hA
  refine ⟨fun hvBs ↦ ?_, fun huBt ↦ ?_⟩
  · exact hnot_sv ((mem_and_mem_iff_of_mem_residualSCCFamily hBsf hstart).1 hvBs).1
  · exact hnot_ut ((mem_and_mem_iff_of_mem_residualSCCFamily hBtf hend).1 huBt).2

/-- Under positive capacities, `s ≠ t`, and the standing assumption `DummyIILiesOnStPath`, a
dummy II edge `e : Q u v` prevents `u` from being positively reachable from `s` and prevents `t`
from being positively reachable from `v` in the residual network of any maximum `s`–`t` flow. -/
theorem not_positiveReachable_of_isDummyIIEdge
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t) {f : Flow cap s t} (hf : f.IsMaximum)
    {u v : V} (e : Q u v) (hR : IsDummyIIEdge cap s t e) :
    ¬ PositiveReachable (residualCapacity 0 cap f.toFun) s u ∧
    ¬ PositiveReachable (residualCapacity 0 cap f.toFun) v t := by
  classical
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  have huv_res : PositiveReachable (residualCapacity 0 cap f.toFun) u v :=
    .single (.inl e) (by simpa [residualCapacity_inl, hR f hf] using hcap e)
  obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := hpath e hR
  refine ⟨fun hsu ↦ ?_, fun hvt ↦ ?_⟩
  · have hsv : PositiveReachable (residualCapacity 0 cap f.toFun) s v := hsu.trans huv_res
    let W : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) s w ∧
      ¬ PositiveReachable (residualCapacity 0 cap f.toFun) w s
    have hsW : s ∉ W := by simp [W, PositiveReachable.refl]
    have htW : t ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hst'
      exact False.elim ((Flow.isMaximum_iff_not_positiveReachable hst f).1 hf hst')
    have hin : ∀ ⦃x y : V⦄ (d : Q x y), x ∉ W → y ∈ W → f.toFun d = 0 := by
      intro x y d hx hy
      by_contra hne
      have hpos : 0 < f.toFun d := lt_of_le_of_ne (f.nonneg d) (Ne.symm hne)
      have hyx : PositiveReachable (residualCapacity 0 cap f.toFun) y x :=
        .single (.inr d) (by simpa [residualCapacity_inr] using hpos)
      obtain ⟨hsy, hys_not⟩ := (Finset.mem_filter.1 hy).2
      have hxs : PositiveReachable (residualCapacity 0 cap f.toFun) x s := by
        by_contra hxs_not
        exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, hsy.trans hyx, hxs_not⟩)
      exact hys_not (hyx.trans hxs)
    obtain ⟨hout, _⟩ := zero_crossing_of_closed_inflow f W hsW htW hin
    have hvW : v ∈ W := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ v, hsv, fun hvs ↦ ?_⟩
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
      have hvB : v ∈ B :=
        (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨huv_res, hvs.trans hsu⟩
      exact IsDummyIEdge.not_isDummyIIEdge
        ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
          ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
            (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩) hR
    obtain ⟨a, b, d, _, haW, hbW⟩ :=
      p₂.exists_mem_arrows_source_mem_target_notMem (C := (W : Set V)) hvW htW
    have haW' : a ∈ W := haW
    have hbW' : b ∉ W := hbW
    obtain ⟨hsa, has_not⟩ := (Finset.mem_filter.1 haW').2
    have hnot_ab : ¬ PositiveReachable (residualCapacity 0 cap f.toFun) a b := by
      intro hab
      apply hbW'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ b, hsa.trans hab, fun hbs ↦ ?_⟩
      exact has_not (hab.trans hbs)
    have hfd_eq : f.toFun d = cap d := by
      by_contra hne
      have hlt : f.toFun d < cap d := lt_of_le_of_ne (f.le_upper d) hne
      exact hnot_ab (.single (.inl d) (by simpa [residualCapacity_inl] using sub_pos.2 hlt))
    exact (hcap d).ne' (hfd_eq.symm.trans (hout d haW' hbW'))
  · have hut : PositiveReachable (residualCapacity 0 cap f.toFun) u t := huv_res.trans hvt
    let W' : Finset V := Finset.univ.filter fun w ↦
      PositiveReachable (residualCapacity 0 cap f.toFun) w t ∧
      ¬ PositiveReachable (residualCapacity 0 cap f.toFun) t w
    have hsW' : s ∉ W' := by
      simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hst'
      exact False.elim ((Flow.isMaximum_iff_not_positiveReachable hst f).1 hf hst')
    have htW' : t ∉ W' := by simp [W', PositiveReachable.refl]
    have hout : ∀ ⦃x y : V⦄ (d : Q x y), x ∈ W' → y ∉ W' → f.toFun d = 0 := by
      intro x y d hx hy
      by_contra hne
      have hpos : 0 < f.toFun d := lt_of_le_of_ne (f.nonneg d) (Ne.symm hne)
      have hyx : PositiveReachable (residualCapacity 0 cap f.toFun) y x :=
        .single (.inr d) (by simpa [residualCapacity_inr] using hpos)
      obtain ⟨hxt, htx_not⟩ := (Finset.mem_filter.1 hx).2
      have hty : PositiveReachable (residualCapacity 0 cap f.toFun) t y := by
        by_contra hty_not
        exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, hyx.trans hxt, hty_not⟩)
      exact htx_not (hty.trans hyx)
    obtain ⟨hin, _⟩ := zero_crossing_of_closed_outflow f W' hsW' htW' hout
    have huW' : u ∈ W' := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ u, hut, fun htu ↦ ?_⟩
      obtain ⟨B, ⟨hB, huB⟩, _⟩ := existsUnique_mem_residualSCCFamily f u
      have hvB : v ∈ B :=
        (mem_and_mem_iff_of_mem_residualSCCFamily hB huB).2 ⟨huv_res, hvt.trans htu⟩
      exact IsDummyIEdge.not_isDummyIIEdge
        ((isDummyIEdge_iff_exists_mem_maxFlowSCCFamily hcap s t e).2
          ⟨B, (mem_maxFlowSCCFamily_iff hcap0 hf).2 hB,
            (edgeEndpoints_subset_iff _ B).2 ⟨huB, hvB⟩⟩) hR
    obtain ⟨a, b, d, _, haW', hbW'⟩ :=
      p₁.exists_mem_arrows_source_mem_target_notMem (C := (W' : Set V)ᶜ) hsW' (by simp [huW'])
    have ha_not : a ∉ W' := by simpa using haW'
    have hb_in : b ∈ W' := by simpa using hbW'
    obtain ⟨hbt, htb_not⟩ := (Finset.mem_filter.1 hb_in).2
    have hnot_ab : ¬ PositiveReachable (residualCapacity 0 cap f.toFun) a b := by
      intro hab
      apply ha_not
      refine Finset.mem_filter.2 ⟨Finset.mem_univ a, hab.trans hbt, fun hta ↦ ?_⟩
      exact htb_not (hta.trans hab)
    have hfd_eq : f.toFun d = cap d := by
      by_contra hne
      have hlt : f.toFun d < cap d := lt_of_le_of_ne (f.le_upper d) hne
      exact hnot_ab (.single (.inl d) (by simpa [residualCapacity_inl] using sub_pos.2 hlt))
    exact (hcap d).ne' (hfd_eq.symm.trans (hin d ha_not hb_in))

/-- **Proposition 3.7(1).** Under positive capacities, `s ≠ t`, and the
standing assumption `DummyIILiesOnStPath` that every dummy II edge lies on an `s`–`t` walk, if
`e = (u, v)` is a dummy II edge, then `u` does not belong to the start vertex set and `v` does
not belong to the end vertex set. -/
theorem not_mem_start_and_not_mem_end_of_isDummyIIEdge
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) {s t : V} (hst : s ≠ t)
    (hpath : DummyIILiesOnStPath cap s t)
    {Bs Bt : Set V}
    (hBs : Bs ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    (hstart : IsStartVertexSet s Bs)
    (hBt : Bt ∈ maxFlowSCCFamily cap (fun _ _ e' ↦ (hcap e').le) s t)
    (hend : IsEndVertexSet t Bt)
    {u v : V} (e : Q u v) (hR : IsDummyIIEdge cap s t e) :
    u ∉ Bs ∧ v ∉ Bt := by
  have hcap0 : 0 ≤ cap := fun _ _ e' ↦ (hcap e').le
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap0
  have hBsf : Bs ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hBs
  have hBtf : Bt ∈ residualSCCFamily f := (mem_maxFlowSCCFamily_iff hcap0 hf).1 hBt
  obtain ⟨hnot_su, hnot_vt⟩ := not_positiveReachable_of_isDummyIIEdge hcap hst hpath hf e hR
  refine ⟨fun huBs ↦ ?_, fun hvBt ↦ ?_⟩
  · exact hnot_su ((mem_and_mem_iff_of_mem_residualSCCFamily hBsf hstart).1 huBs).1
  · exact hnot_vt ((mem_and_mem_iff_of_mem_residualSCCFamily hBtf hend).1 hvBt).2

end StartEndConstraints

end Papers.arxiv_2410_15718
