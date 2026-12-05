module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.TrapezoidalMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Trapezoidal Map Refinement

Constructs one incremental refinement step of a forward-indexed planar search DAG (`FwdDAG`) with
exact leaf sharing, adding at most `2 * |Old| + |New|` nodes and increasing generic query depth by
`0` on surviving trapezoids and at most `3` on destroyed trapezoids.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 2: Subcell Contained in a Single Refined Trapezoid -/

/-- Any open nonempty subcell `V ⊆ trapRegion segs K` that does not cross the endpoint verticals or
the line of `e` lies entirely inside a single trapezoid of `𝒯(insert e S)`. -/
theorem subset_trapRegion_of_subcell {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {e : Fin M} (he : e ∉ S)
    {K : TrapKey M} (hK : K ∈ trapKeys segs S)
    {V : Set (ℝ × ℝ)} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ trapRegion segs K)
    (hlo_side : ∀ l, (segs e).lo = some l → (∀ q ∈ V, q.1 < l) ∨ (∀ q ∈ V, l < q.1))
    (hhi_side : ∀ r, (segs e).hi = some r → (∀ q ∈ V, q.1 < r) ∨ (∀ q ∈ V, r < q.1))
    (hy_side : (∀ q ∈ V, ¬ (segs e).inDom q.1) ∨
      (∀ q ∈ V, q.2 < (segs e).eval q.1) ∨ (∀ q ∈ V, (segs e).eval q.1 < q.2)) :
    ∃ K' ∈ trapKeys segs (insert e S), V ⊆ trapRegion segs K' := by
  let S' := insert e S
  obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp hK
  obtain ⟨p₀, hp₀V, hp₀_gen⟩ := exists_generic_in_open segs S' hVopen hVne
  have hp₀_genS := hp₀_gen.mono (Finset.subset_insert e S)
  have hK_eq : trapKey segs S p₀ = trapKey segs S p :=
    trapKey_eq_of_mem_trapRegion hnc hp hp₀_genS (hVsub hp₀V)
  have hbot_eq : belowSeg segs S p₀ = belowSeg segs S p := congrArg TrapKey.bot hK_eq
  have htop_eq : aboveSeg segs S p₀ = aboveSeg segs S p := congrArg TrapKey.top hK_eq
  refine ⟨trapKey segs S' p₀, mem_trapKeys_iff.mpr ⟨p₀, hp₀_gen, rfl⟩, fun q hqV ↦ ?_⟩
  have hqK := hVsub hqV
  have hbot_sub : ∀ ib, belowSeg segs S' p₀ = some ib → (segs ib).eval q.1 < q.2 := by
    intro ib hib
    rcases Finset.mem_insert.mp (belowSeg_spec hib).1 with hibe | hibS
    · subst hibe
      have hdom := (belowSeg_spec hib).2.1
      have hlt := (belowSeg_spec hib).2.2.1
      rcases hy_side with hnd | hlt' | hgt'
      · exact absurd hdom (hnd p₀ hp₀V)
      · linarith [hlt' p₀ hp₀V]
      · exact hgt' q hqV
    · have hbi := belowSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS hib hibS
      exact hqK.2.2.1 ib (by rw [trapKey_bot, ← hbot_eq, hbi])
  have htop_sub : ∀ it, aboveSeg segs S' p₀ = some it → q.2 < (segs it).eval q.1 := by
    intro it hit
    rcases Finset.mem_insert.mp (aboveSeg_spec hit).1 with hite | hitS
    · subst hite
      have hdom := (aboveSeg_spec hit).2.1
      have hlt := (aboveSeg_spec hit).2.2.1
      rcases hy_side with hnd | hlt' | hgt'
      · exact absurd hdom (hnd p₀ hp₀V)
      · exact hlt' q hqV
      · linarith [hgt' p₀ hp₀V]
    · have hti := aboveSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS hit hitS
      exact hqK.2.2.2 it (by rw [trapKey_top, ← htop_eq, hti])
  have he_dom_between : ∀ x', ((q.1 ≤ x' ∧ x' ≤ p₀.1) ∨ (p₀.1 ≤ x' ∧ x' ≤ q.1)) →
      (segs e).inDom p₀.1 → (segs e).inDom x' := by
    intro x' hmid hdom
    constructor
    · intro l hl
      have hlp0 : l < p₀.1 := lt_of_le_of_ne (hdom.1 l hl) fun heq ↦
        hp₀_gen.1 (heq ▸ mem_segXCoords_of_lo segs (Finset.mem_insert_self e S) hl)
      rcases hlo_side l hl with hall | hall
      · linarith [hall p₀ hp₀V]
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV]
    · intro r hr
      have hp0r : p₀.1 < r := lt_of_le_of_ne (hdom.2 r hr) fun heq ↦
        hp₀_gen.1 (heq.symm ▸ mem_segXCoords_of_hi segs (Finset.mem_insert_self e S) hr)
      rcases hhi_side r hr with hall | hall
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV]
      · linarith [hall p₀ hp₀V]
  have hno_mid_obs : ∀ x', ((q.1 ≤ x' ∧ x' < p₀.1) ∨ (p₀.1 < x' ∧ x' ≤ q.1)) →
      ¬ ((∃ ib, belowSeg segs S' p₀ = some ib ∧
          ((segs ib).lo = some x' ∨ (segs ib).hi = some x')) ∨
        (∃ it, aboveSeg segs S' p₀ = some it ∧
          ((segs it).lo = some x' ∨ (segs it).hi = some x')) ∨
        (∃ k ∈ S', ((segs k).lo = some x' ∨ (segs k).hi = some x') ∧
          (∀ ib, belowSeg segs S' p₀ = some ib → (segs ib).eval x' < (segs k).eval x') ∧
          (∀ it, aboveSeg segs S' p₀ = some it → (segs k).eval x' < (segs it).eval x'))) := by
    intro x' hmid hobs
    have hnot_elo : (segs e).lo ≠ some x' := fun hlo ↦ by
      rcases hlo_side x' hlo with hall | hall
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV, hall p₀ hp₀V]
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV, hall p₀ hp₀V]
    have hnot_ehi : (segs e).hi ≠ some x' := fun hhi ↦ by
      rcases hhi_side x' hhi with hall | hall
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV, hall p₀ hp₀V]
      · rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hall q hqV, hall p₀ hp₀V]
    have hxl' : ∀ l, leftBound segs S p = some l → l < x' := fun l hl ↦ by
      have h1 := hqK.1 l hl; have h2 := (hVsub hp₀V).1 l hl
      rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hxr' : ∀ r, rightBound segs S p = some r → x' < r := fun r hr ↦ by
      have h1 := hqK.2.1 r hr; have h2 := (hVsub hp₀V).2.1 r hr
      rcases hmid with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hvert := trapRegion_vertical_nonempty hnc hp hxl' hxr'
    rcases hobs with ⟨ib, hib, hend⟩ | ⟨it, hit, hend⟩ | ⟨k, hkS', hend, hkb, hkt⟩
    · have hne : ib ≠ e := fun h ↦ by subst h; rcases hend with hlo | hhi <;> contradiction
      have hibS : ib ∈ S := (Finset.mem_insert.mp (belowSeg_spec hib).1).resolve_left hne
      have hibp : belowSeg segs S p = some ib :=
        hbot_eq ▸ belowSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS hib hibS
      rcases hend with hlo | hhi
      · exact ((hvert.1 ib hibp).1 x' hlo).ne rfl
      · exact ((hvert.1 ib hibp).2 x' hhi).ne rfl
    · have hne : it ≠ e := fun h ↦ by subst h; rcases hend with hlo | hhi <;> contradiction
      have hitS : it ∈ S := (Finset.mem_insert.mp (aboveSeg_spec hit).1).resolve_left hne
      have hitp : aboveSeg segs S p = some it :=
        htop_eq ▸ aboveSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS hit hitS
      rcases hend with hlo | hhi
      · exact ((hvert.2.1 it hitp).1 x' hlo).ne rfl
      · exact ((hvert.2.1 it hitp).2 x' hhi).ne rfl
    · have hne : k ≠ e := fun h ↦ by subst h; rcases hend with hlo | hhi <;> contradiction
      have hkS : k ∈ S := (Finset.mem_insert.mp hkS').resolve_left hne
      have hkdom : (segs k).inDom x' := by
        rcases hend with hlo | hhi
        · exact ⟨fun l' hl' ↦ by rw [hlo] at hl'; injection hl' with h; exact h.symm.le,
            fun r' hr' ↦ ((segs k).lo_lt_hi x' r' hlo hr').le⟩
        · exact ⟨fun l' hl' ↦ ((segs k).lo_lt_hi l' x' hl' hhi).le,
            fun r' hr' ↦ by rw [hhi] at hr'; injection hr' with h; exact h.le⟩
      have hmid_le : (q.1 ≤ x' ∧ x' ≤ p₀.1) ∨ (p₀.1 ≤ x' ∧ x' ≤ q.1) := by
        rcases hmid with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a, b.le⟩
        · exact Or.inr ⟨a.le, b⟩
      have hkin : (x', (segs k).eval x') ∈ trapRegion segs (trapKey segs S p) := by
        refine ⟨hxl', hxr', fun ib₀ hib₀ ↦ ?_, fun it₀ hit₀ ↦ ?_⟩
        · have hib0_p0 : belowSeg segs S p₀ = some ib₀ := hbot_eq.trans hib₀
          have hib0S := (belowSeg_spec hib0_p0).1
          cases hb' : belowSeg segs S' p₀ with
          | none =>
            linarith [belowSeg_eq_none_iff.mp hb' ib₀ (Finset.mem_insert_of_mem hib0S)
              (belowSeg_spec hib0_p0).2.1, (belowSeg_spec hib0_p0).2.2.1]
          | some ib' =>
            by_cases heq : ib' = ib₀
            · subst heq; exact hkb ib' hb'
            · have hib'_e : ib' = e := by
                rcases Finset.mem_insert.mp (belowSeg_spec hb').1 with h | hS
                · exact h
                · have h1 :=
                    belowSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS hb' hS
                  rw [hib0_p0] at h1; injection h1 with h; exact absurd h.symm heq
              subst ib'
              have hne_be : ib₀ ≠ e := fun h ↦ he (h ▸ hib0S)
              have hle_p0 := (belowSeg_spec hb').2.2.2 ib₀ (Finset.mem_insert_of_mem hib0S)
                (belowSeg_spec hib0_p0).2.1 (belowSeg_spec hib0_p0).2.2.1
              have hlt_p0 := lt_of_le_of_ne hle_p0 (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
                (Finset.mem_insert_of_mem hib0S) (belowSeg_spec hb').1 hne_be hp₀_gen.1
                (belowSeg_spec hib0_p0).2.1 (belowSeg_spec hb').2.1)
              have hbi0 : (segs ib₀).inDom x' :=
                ⟨fun l hl ↦ ((hvert.1 ib₀ hib₀).1 l hl).le,
                 fun r hr ↦ ((hvert.1 ib₀ hib₀).2 r hr).le⟩
              have hed : (segs e).inDom x' := he_dom_between x' hmid_le (belowSeg_spec hb').2.1
              exact lt_of_le_of_lt (eval_lt_of_nonCrossing_interval hnc hne_be
                (belowSeg_spec hib0_p0).2.1 hbi0 (belowSeg_spec hb').2.1 hed hlt_p0) (hkb e hb')
        · have hit0_p0 : aboveSeg segs S p₀ = some it₀ := htop_eq.trans hit₀
          have hit0S := (aboveSeg_spec hit0_p0).1
          cases ht' : aboveSeg segs S' p₀ with
          | none =>
            linarith [aboveSeg_eq_none_iff.mp ht' it₀ (Finset.mem_insert_of_mem hit0S)
              (aboveSeg_spec hit0_p0).2.1, (aboveSeg_spec hit0_p0).2.2.1]
          | some it' =>
            by_cases heq : it' = it₀
            · subst heq; exact hkt it' ht'
            · have hit'_e : it' = e := by
                rcases Finset.mem_insert.mp (aboveSeg_spec ht').1 with h | hS
                · exact h
                · have h1 :=
                    aboveSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hp₀_genS ht' hS
                  rw [hit0_p0] at h1; injection h1 with h; exact absurd h.symm heq
              subst it'
              have hne_et : e ≠ it₀ := fun h ↦ he (h.symm ▸ hit0S)
              have hle_p0 := (aboveSeg_spec ht').2.2.2 it₀ (Finset.mem_insert_of_mem hit0S)
                (aboveSeg_spec hit0_p0).2.1 (aboveSeg_spec hit0_p0).2.2.1
              have hlt_p0 := lt_of_le_of_ne hle_p0 (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
                (aboveSeg_spec ht').1 (Finset.mem_insert_of_mem hit0S) hne_et hp₀_gen.1
                (aboveSeg_spec ht').2.1 (aboveSeg_spec hit0_p0).2.1)
              have hti0 : (segs it₀).inDom x' :=
                ⟨fun l hl ↦ ((hvert.2.1 it₀ hit₀).1 l hl).le,
                 fun r hr ↦ ((hvert.2.1 it₀ hit₀).2 r hr).le⟩
              have hed : (segs e).inDom x' := he_dom_between x' hmid_le (aboveSeg_spec ht').2.1
              exact lt_of_lt_of_le (hkt e ht') (eval_lt_of_nonCrossing_interval hnc hne_et
                (aboveSeg_spec ht').2.1 hed (aboveSeg_spec hit0_p0).2.1 hti0 hlt_p0)
      exact disjoint_trapRegion_pointSet hnc hp hkin hkS ⟨hkdom, rfl⟩
  refine ⟨fun l' hl' ↦ ?_, fun r' hr' ↦ ?_, hbot_sub, htop_sub⟩
  · by_contra hle; push Not at hle
    obtain ⟨-, hl'p, hobs⟩ := leftBound_spec hl'
    rcases hobs.2 with ⟨ib, hib, hlo⟩ | ⟨it, hit, hlo⟩ | h3
    · exact hno_mid_obs l' (Or.inl ⟨hle, hl'p⟩) (Or.inl ⟨ib, hib, Or.inl hlo⟩)
    · exact hno_mid_obs l' (Or.inl ⟨hle, hl'p⟩) (Or.inr (Or.inl ⟨it, hit, Or.inl hlo⟩))
    · exact hno_mid_obs l' (Or.inl ⟨hle, hl'p⟩) (Or.inr (Or.inr h3))
  · by_contra hle; push Not at hle
    obtain ⟨-, hpr', hobs⟩ := rightBound_spec hr'
    rcases hobs.2 with ⟨ib, hib, hhi⟩ | ⟨it, hit, hhi⟩ | h3
    · exact hno_mid_obs r' (Or.inr ⟨hpr', hle⟩) (Or.inl ⟨ib, hib, Or.inr hhi⟩)
    · exact hno_mid_obs r' (Or.inr ⟨hpr', hle⟩) (Or.inr (Or.inl ⟨it, hit, Or.inr hhi⟩))
    · exact hno_mid_obs r' (Or.inr ⟨hpr', hle⟩) (Or.inr (Or.inr h3))

/-! ### Section 3: Forward-Indexed Planar Search DAG and Incremental Refinement Step -/

/-- Forward-acyclic condition: children have strictly larger index than their parent. -/
@[expose] def DAGNode.IsFwdAcyclicAt {N : ℕ} {α : Type*} (idx : Fin N) : DAGNode N α → Prop
  | .leaf _ => True
  | .xNode _ lo hi => idx.val < lo.val ∧ idx.val < hi.val
  | .yNode _ _ lo hi => idx.val < lo.val ∧ idx.val < hi.val

/-- Forward-acyclicity characterization at an `xNode`. -/
theorem DAGNode.isFwdAcyclicAt_xNode {N : ℕ} {α : Type*} (idx : Fin N) (x₀ : ℝ) (lo hi : Fin N) :
    (DAGNode.xNode (α := α) x₀ lo hi).IsFwdAcyclicAt idx ↔
      idx.val < lo.val ∧ idx.val < hi.val := Iff.rfl

/-- Forward-acyclicity characterization at a `yNode`. -/
theorem DAGNode.isFwdAcyclicAt_yNode {N : ℕ} {α : Type*} (idx : Fin N) (a b : ℝ) (lo hi : Fin N) :
    (DAGNode.yNode (α := α) a b lo hi).IsFwdAcyclicAt idx ↔
      idx.val < lo.val ∧ idx.val < hi.val := Iff.rfl

/-- Forward-indexed planar search DAG operating directly on `ℝ × ℝ`. -/
structure FwdDAG (α : Type*) where
  /-- Total number of nodes in the DAG. -/
  numNodes : ℕ
  /-- Node array indexed by `Fin numNodes`. -/
  nodes : Fin numNodes → DAGNode numNodes α
  /-- Entry (root) node index. -/
  root : Fin numNodes
  acyclic : ∀ i : Fin numNodes, (nodes i).IsFwdAcyclicAt i

/-- Evaluate a `FwdDAG` starting at `idx`, returning `(value, comparisons)`. -/
noncomputable def FwdDAG.evalAt {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ)
    (idx : Fin D.numNodes) : α × ℕ :=
  match h : D.nodes idx with
  | .leaf v => (v, 0)
  | .xNode x₀ lo hi =>
      have hac : (D.nodes idx).IsFwdAcyclicAt idx := D.acyclic idx
      have hlo : D.numNodes - lo.val < D.numNodes - idx.val := by
        rw [h] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac; have := lo.isLt; omega
      have hhi : D.numNodes - hi.val < D.numNodes - idx.val := by
        rw [h] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac; have := hi.isLt; omega
      let res := if q.1 ≤ x₀ then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1)
  | .yNode a b lo hi =>
      have hac : (D.nodes idx).IsFwdAcyclicAt idx := D.acyclic idx
      have hlo : D.numNodes - lo.val < D.numNodes - idx.val := by
        rw [h] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac; have := lo.isLt; omega
      have hhi : D.numNodes - hi.val < D.numNodes - idx.val := by
        rw [h] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac; have := hi.isLt; omega
      let res := if q.2 ≤ a * q.1 + b then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1)
termination_by D.numNodes - idx.val

/-- Leaf value returned by querying a `FwdDAG` at `q`. -/
@[expose] noncomputable def FwdDAG.eval {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ) : α :=
  (D.evalAt q D.root).1

/-- Number of coordinate/line comparisons performed when querying a `FwdDAG` at `q`. -/
@[expose] noncomputable def FwdDAG.steps {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ) : ℕ :=
  (D.evalAt q D.root).2

theorem FwdDAG.evalAt_leaf {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ) {idx : Fin D.numNodes}
    {v : α} (h : D.nodes idx = .leaf v) : D.evalAt q idx = (v, 0) := by
  rw [FwdDAG.evalAt]; split <;> simp_all

theorem FwdDAG.evalAt_xNode {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ) {idx : Fin D.numNodes}
    {x₀ : ℝ} {lo hi : Fin D.numNodes} (h : D.nodes idx = .xNode x₀ lo hi) :
    D.evalAt q idx =
      let res := if q.1 ≤ x₀ then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1) := by
  rw [FwdDAG.evalAt]; split <;> simp_all

theorem FwdDAG.evalAt_yNode {α : Type*} (D : FwdDAG α) (q : ℝ × ℝ) {idx : Fin D.numNodes}
    {a b : ℝ} {lo hi : Fin D.numNodes} (h : D.nodes idx = .yNode a b lo hi) :
    D.evalAt q idx =
      let res := if q.2 ≤ a * q.1 + b then D.evalAt q lo else D.evalAt q hi
      (res.1, res.2 + 1) := by
  rw [FwdDAG.evalAt]; split <;> simp_all

/-- Every internal split of `D` comes from the x-coordinates or lines of `segs`. -/
@[expose] def FwdDAG.ValidSplits {M : ℕ} {α : Type*} (segs : Fin M → PlanarSeg)
    (D : FwdDAG α) : Prop :=
  ∀ i : Fin D.numNodes,
    match D.nodes i with
    | .leaf _ => True
    | .xNode x₀ _ _ => x₀ ∈ segXCoords segs Finset.univ
    | .yNode a b _ _ => ∃ k : Fin M, a = (segs k).a ∧ b = (segs k).b

/-- Invariant satisfied by the incremental trapezoidal map DAG for subset `S`. -/
structure IsMapDAG {M : ℕ} (segs : Fin M → PlanarSeg) (S : Finset (Fin M))
    (D : FwdDAG (TrapKey M)) : Prop where
  validSplits : D.ValidSplits segs
  leafIdx : ∃ f : TrapKey M → Fin D.numNodes,
    (∀ K ∈ trapKeys segs S, D.nodes (f K) = .leaf K) ∧
    (∀ i : Fin D.numNodes, ∀ K, D.nodes i = .leaf K → K ∈ trapKeys segs S ∧ f K = i)
  eval_generic : ∀ q : ℝ × ℝ, IsGenericFor segs Finset.univ q → D.eval q = trapKey segs S q

/-- Initial single-leaf DAG for `S = ∅`. -/
@[expose] def initMapDAG (M : ℕ) : FwdDAG (TrapKey M) where
  numNodes := 1
  nodes := fun _ ↦ .leaf ⟨none, none, none, none⟩
  root := ⟨0, Nat.zero_lt_one⟩
  acyclic := fun _ ↦ trivial

@[simp]
theorem initMapDAG_numNodes (M : ℕ) : (initMapDAG M).numNodes = 1 := rfl

@[simp]
theorem initMapDAG_steps (M : ℕ) (q : ℝ × ℝ) : (initMapDAG M).steps q = 0 := by
  rw [FwdDAG.steps, FwdDAG.evalAt_leaf (v := ⟨none, none, none, none⟩) _ _ rfl]

theorem isMapDAG_init {M : ℕ} (segs : Fin M → PlanarSeg) :
    IsMapDAG segs ∅ (initMapDAG M) := by
  have hempty : ∀ p : ℝ × ℝ, trapKey segs ∅ p = ⟨none, none, none, none⟩ := fun p ↦ by
    have hb : belowSeg segs ∅ p = none := belowSeg_eq_none_iff.mpr fun _ h ↦ by simp at h
    have ht : aboveSeg segs ∅ p = none := aboveSeg_eq_none_iff.mpr fun _ h ↦ by simp at h
    have hl : leftBound segs ∅ p = none := by
      cases h : leftBound segs ∅ p with
      | none => rfl
      | some l => exact absurd (leftBound_spec h).1 (by simp [segXCoords_empty])
    have hr : rightBound segs ∅ p = none := by
      cases h : rightBound segs ∅ p with
      | none => rfl
      | some r => exact absurd (rightBound_spec h).1 (by simp [segXCoords_empty])
    exact TrapKey.ext hl hr hb ht
  have hmem0 : (⟨none, none, none, none⟩ : TrapKey M) ∈ trapKeys segs ∅ :=
    mem_trapKeys_iff.mpr
      ⟨(0, 0), ⟨by simp [segXCoords_empty], fun _ h ↦ by simp at h⟩, hempty (0, 0)⟩
  refine ⟨fun _ ↦ trivial, ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun K hK ↦ ?_, fun i K hi ↦ ?_⟩, ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_trapKeys_iff.mp hK
    rw [hempty p]; rfl
  · simp only [initMapDAG, DAGNode.leaf.injEq] at hi
    exact ⟨hi ▸ hmem0, Fin.ext (by change (0 : ℕ) = i.val; have hlt : i.val < 1 := i.isLt; omega)⟩
  · intro q _
    rw [FwdDAG.eval, FwdDAG.evalAt_leaf (v := ⟨none, none, none, none⟩) _ _ rfl, hempty q]

/-- One incremental refinement step inserting `e ∉ S` into `D`:
adds exactly `2 * |Old| + |New|` nodes, preserves `IsMapDAG` for `insert e S`, keeps `steps q`
unchanged when `trapKey segs S q ∉ Old`, and adds `3` steps when `trapKey segs S q ∈ Old`. -/
theorem exists_refineStep {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) {S : Finset (Fin M)} {e : Fin M} (he : e ∉ S)
    {D : FwdDAG (TrapKey M)} (hD : IsMapDAG segs S D) :
    ∃ D' : FwdDAG (TrapKey M),
      IsMapDAG segs (insert e S) D' ∧
      D'.numNodes = D.numNodes +
        2 * ((trapKeys segs S : Set (TrapKey M)) \
          (trapKeys segs (insert e S) : Set (TrapKey M))).ncard +
        ((trapKeys segs (insert e S) : Set (TrapKey M)) \
          (trapKeys segs S : Set (TrapKey M))).ncard ∧
      ∀ q : ℝ × ℝ, IsGenericFor segs Finset.univ q →
        (trapKey segs S q ∈ trapKeys segs (insert e S) → D'.steps q ≤ D.steps q) ∧
        (trapKey segs S q ∉ trapKeys segs (insert e S) → D'.steps q ≤ D.steps q + 3) := by
  classical
  simp only [← Finset.coe_sdiff, Set.ncard_coe_finset]
  let S' := insert e S
  let Old := trapKeys segs S \ trapKeys segs S'
  let New := trapKeys segs S' \ trapKeys segs S
  let oldList := Old.toList
  let newList := New.toList
  have hOldLen : oldList.length = Old.card := Finset.length_toList Old
  have hNewLen : newList.length = New.card := Finset.length_toList New
  have hOldNodup : oldList.Nodup := Finset.nodup_toList Old
  have hNewNodup : newList.Nodup := Finset.nodup_toList New
  obtain ⟨leafIdx, hleaf_eq, hleaf_uniq⟩ := hD.leafIdx
  -- Helper: any generic point of `S'` inside an `Old` trapezoid lands in `New`.
  have hnew_of_old : ∀ {K : TrapKey M} {q : ℝ × ℝ}, K ∈ Old → IsGenericFor segs S' q →
      q ∈ trapRegion segs K → trapKey segs S' q ∈ New := by
    intro K q hK hq_gen hq_reg
    obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp (Finset.mem_sdiff.mp hK).1
    have hq_genS := hq_gen.mono (Finset.subset_insert e S)
    have hKq := trapKey_eq_of_mem_trapRegion hnc hp hq_genS hq_reg
    refine Finset.mem_sdiff.mpr ⟨mem_trapKeys_iff.mpr ⟨q, hq_gen, rfl⟩, fun hmemS ↦ ?_⟩
    obtain ⟨r, hr, hr_eq⟩ := mem_trapKeys_iff.mp hmemS
    have heq : trapKey segs S p = trapKey segs S' q := by
      rw [← hKq, trapKey_eq_of_mem_trapRegion hnc hr hq_genS (hr_eq ▸ mem_trapRegion_self), hr_eq]
    exact (Finset.mem_sdiff.mp hK).2 (heq ▸ mem_trapKeys_iff.mpr ⟨q, hq_gen, rfl⟩)
  -- New node count `N' = N + 2 * |Old| + |New|`.
  let N := D.numNodes
  let N1 := N + 2 * Old.card
  let N' := N1 + New.card
  have hN1_eq : N1 = N + 2 * Old.card := rfl
  have hN'_eq : N' = N1 + New.card := rfl
  -- Index of any `K' ∈ New` in `[N1, N')`.
  have hnew_pos : ∀ K' ∈ New, ∃ m : Fin New.card, newList[m.val]'(by omega) = K' := by
    intro K' hK'
    have hmem : K' ∈ newList := Finset.mem_toList.mpr hK'
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨m, hNewLen ▸ hm⟩, hget⟩
  let newLeafIdx (K' : TrapKey M) : Fin N' :=
    if hK' : K' ∈ New then
      let m := Classical.choose (hnew_pos K' hK')
      ⟨N1 + m.val, by omega⟩
    else ⟨0, by have := D.root.isLt; omega⟩
  -- For any open nonempty subcell `V ⊆ trapRegion K` (`K ∈ Old`), pick its unique `K' ∈ New`.
  let keyOf (V : Set (ℝ × ℝ)) : TrapKey M :=
    if h : ∃ p ∈ V, IsGenericFor segs S' p then trapKey segs S' (Classical.choose h)
    else ⟨none, none, none, none⟩
  have hkeyOf_spec : ∀ {K : TrapKey M} {V : Set (ℝ × ℝ)}, K ∈ Old → IsOpen V → V.Nonempty →
      V ⊆ trapRegion segs K →
      (∀ l, (segs e).lo = some l → (∀ q ∈ V, q.1 < l) ∨ (∀ q ∈ V, l < q.1)) →
      (∀ r, (segs e).hi = some r → (∀ q ∈ V, q.1 < r) ∨ (∀ q ∈ V, r < q.1)) →
      ((∀ q ∈ V, ¬ (segs e).inDom q.1) ∨ (∀ q ∈ V, q.2 < (segs e).eval q.1) ∨
        (∀ q ∈ V, (segs e).eval q.1 < q.2)) →
      keyOf V ∈ New ∧ V ⊆ trapRegion segs (keyOf V) := by
    intro K V hK hVo hVne hVsub hlo hhi hy
    obtain ⟨p₀, hp₀V, hp₀g⟩ := exists_generic_in_open segs S' hVo hVne
    have hex : ∃ p ∈ V, IsGenericFor segs S' p := ⟨p₀, hp₀V, hp₀g⟩
    have hkey : keyOf V = trapKey segs S' (Classical.choose hex) := by
      simp only [keyOf, hex, ↓reduceDIte]
    obtain ⟨hpV, hpg⟩ := Classical.choose_spec hex
    rw [hkey]
    refine ⟨hnew_of_old hK hpg (hVsub hpV), ?_⟩
    obtain ⟨K', hK', hsub'⟩ :=
      subset_trapRegion_of_subcell hnc he (Finset.mem_sdiff.mp hK).1 hVo hVne hVsub hlo hhi hy
    obtain ⟨r, hr, rfl⟩ := mem_trapKeys_iff.mp hK'
    rwa [trapKey_eq_of_mem_trapRegion hnc hr hpg (hsub' hpV)]
  -- Helper sets for each `K ∈ Old`: `U0 → U1 → U2`.
  let U0 (K : TrapKey M) : Set (ℝ × ℝ) := trapRegion segs K
  let splitLo (K : TrapKey M) : Prop :=
    ∃ x₁, (segs e).lo = some x₁ ∧
      (U0 K ∩ { q | q.1 < x₁ }).Nonempty ∧ (U0 K ∩ { q | x₁ < q.1 }).Nonempty
  let U1 (K : TrapKey M) : Set (ℝ × ℝ) :=
    match (segs e).lo with
    | some x₁ => if (U0 K ∩ { q | q.1 < x₁ }).Nonempty ∧ (U0 K ∩ { q | x₁ < q.1 }).Nonempty
        then U0 K ∩ { q | x₁ < q.1 } else U0 K
    | none => U0 K
  let U2 (K : TrapKey M) : Set (ℝ × ℝ) :=
    match (segs e).hi with
    | some x₂ => if (U1 K ∩ { q | q.1 < x₂ }).Nonempty ∧ (U1 K ∩ { q | x₂ < q.1 }).Nonempty
        then U1 K ∩ { q | q.1 < x₂ } else U1 K
    | none => U1 K
  -- Slot 0 node (for `j : Fin Old.card`, `K = oldList[j]`):
  let slot0Node (j : Fin Old.card) : DAGNode N' (TrapKey M) :=
    let K := oldList[j.val]'(by omega)
    let h1 : Fin N' := ⟨N + 2 * j.val, by omega⟩
    match (segs e).lo with
    | some x₁ =>
      if (U0 K ∩ { q | q.1 < x₁ }).Nonempty ∧ (U0 K ∩ { q | x₁ < q.1 }).Nonempty then
        .xNode x₁ (newLeafIdx (keyOf (U0 K ∩ { q | q.1 < x₁ }))) h1
      else .yNode (segs e).a (segs e).b h1 h1
    | none => .yNode (segs e).a (segs e).b h1 h1
  -- Slot 1 node (`N + 2 * j`):
  let slot1Node (j : Fin Old.card) : DAGNode N' (TrapKey M) :=
    let K := oldList[j.val]'(by omega)
    let h2 : Fin N' := ⟨N + 2 * j.val + 1, by omega⟩
    match (segs e).hi with
    | some x₂ =>
      if (U1 K ∩ { q | q.1 < x₂ }).Nonempty ∧ (U1 K ∩ { q | x₂ < q.1 }).Nonempty then
        .xNode x₂ h2 (newLeafIdx (keyOf (U1 K ∩ { q | x₂ < q.1 })))
      else .yNode (segs e).a (segs e).b h2 h2
    | none => .yNode (segs e).a (segs e).b h2 h2
  -- Slot 2 node (`N + 2 * j + 1`):
  let slot2Node (j : Fin Old.card) : DAGNode N' (TrapKey M) :=
    let K := oldList[j.val]'(by omega)
    let Vb := U2 K ∩ { q | q.2 < (segs e).eval q.1 }
    let Va := U2 K ∩ { q | (segs e).eval q.1 < q.2 }
    if (∀ q ∈ U2 K, (segs e).inDom q.1) ∧ Vb.Nonempty ∧ Va.Nonempty then
      .yNode (segs e).a (segs e).b (newLeafIdx (keyOf Vb)) (newLeafIdx (keyOf Va))
    else
      .yNode (segs e).a (segs e).b (newLeafIdx (keyOf (U2 K))) (newLeafIdx (keyOf (U2 K)))
  -- Lift an existing node of `D` to `Fin N'`.
  let liftNode : DAGNode N (TrapKey M) → DAGNode N' (TrapKey M)
    | .leaf K => .leaf K
    | .xNode x₀ lo hi => .xNode x₀ ⟨lo.val, by omega⟩ ⟨hi.val, by omega⟩
    | .yNode a b lo hi => .yNode a b ⟨lo.val, by omega⟩ ⟨hi.val, by omega⟩
  -- For `i < N`, check whether `D.nodes i = .leaf K` with `K ∈ Old` (finding unique `j`).
  have hold_pos : ∀ K ∈ Old, ∃ j : Fin Old.card, oldList[j.val]'(by omega) = K := by
    intro K hK
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hK)
    exact ⟨⟨j, hOldLen ▸ hj⟩, hget⟩
  let nodes' (i : Fin N') : DAGNode N' (TrapKey M) :=
    if hi : i.val < N then
      match D.nodes ⟨i.val, hi⟩ with
      | .leaf K =>
        if hK : K ∈ Old then slot0Node (Classical.choose (hold_pos K hK))
        else .leaf K
      | nd => liftNode nd
    else if hi1 : i.val < N1 then
      let off := i.val - N
      let j : Fin Old.card := ⟨off / 2, by omega⟩
      if off % 2 = 0 then slot1Node j else slot2Node j
    else
      .leaf (newList[i.val - N1]'(by omega))
  -- Prove basic properties of `U0, U1, U2` for `K ∈ Old` and verify `newLeafIdx` bounds!
  have hnewLeaf_ge : ∀ K' ∈ New, N1 ≤ (newLeafIdx K').val := fun K' hK' ↦ by
    simp only [newLeafIdx, hK', ↓reduceDIte]; omega
  have hU_props : ∀ K ∈ Old,
      IsOpen (U0 K) ∧ (U0 K).Nonempty ∧
      IsOpen (U1 K) ∧ (U1 K).Nonempty ∧ U1 K ⊆ U0 K ∧
      (∀ l, (segs e).lo = some l → (∀ q ∈ U1 K, q.1 < l) ∨ (∀ q ∈ U1 K, l < q.1)) ∧
      IsOpen (U2 K) ∧ (U2 K).Nonempty ∧ U2 K ⊆ U1 K ∧
      (∀ l, (segs e).lo = some l → (∀ q ∈ U2 K, q.1 < l) ∨ (∀ q ∈ U2 K, l < q.1)) ∧
      (∀ r, (segs e).hi = some r → (∀ q ∈ U2 K, q.1 < r) ∨ (∀ q ∈ U2 K, r < q.1)) ∧
      ((∀ q ∈ U2 K, ¬ (segs e).inDom q.1) ∨ (∀ q ∈ U2 K, (segs e).inDom q.1)) := by
    intro K hK
    obtain ⟨p, _, rfl⟩ := mem_trapKeys_iff.mp (Finset.mem_sdiff.mp hK).1
    have hU0o : IsOpen (U0 (trapKey segs S p)) := isOpen_trapRegion segs _
    have hU0ne : (U0 (trapKey segs S p)).Nonempty := ⟨p, mem_trapRegion_self⟩
    have hU1 : IsOpen (U1 (trapKey segs S p)) ∧ (U1 (trapKey segs S p)).Nonempty ∧
        U1 (trapKey segs S p) ⊆ U0 (trapKey segs S p) ∧
        (∀ l, (segs e).lo = some l →
          (∀ q ∈ U1 (trapKey segs S p), q.1 < l) ∨ (∀ q ∈ U1 (trapKey segs S p), l < q.1)) := by
      dsimp only [U1]
      cases hlo : (segs e).lo with
      | none => exact ⟨hU0o, hU0ne, Set.Subset.rfl, fun _ h ↦ by simp at h⟩
      | some x₁ =>
        dsimp only
        split_ifs with hs
        · refine ⟨hU0o.inter (isOpen_lt continuous_const continuous_fst), hs.2,
            Set.inter_subset_left, fun l hl ↦ ?_⟩
          injection hl with hx; subst hx
          exact Or.inr fun q hq ↦ hq.2
        · refine ⟨hU0o, hU0ne, Set.Subset.rfl, fun l hl ↦ ?_⟩
          injection hl with hx; subst hx
          rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hs
          rcases hs with hemp | hemp
          · right; intro q hq
            have hle : x₁ ≤ q.1 := by
              by_contra hlt; push Not at hlt
              exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU0o q hq
            have hq' : (q.1 - δ / 2, q.2) ∈ U0 (trapKey segs S p) := by
              apply hball
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
                by rw [Real.dist_eq]; simp [hδ]⟩
            have hmem : (q.1 - δ / 2, q.2) ∈ U0 (trapKey segs S p) ∩ { q | q.1 < x₁ } :=
              ⟨hq', by change q.1 - δ / 2 < x₁; linarith⟩
            rw [hemp] at hmem; exact hmem
          · left; intro q hq
            have hle : q.1 ≤ x₁ := by
              by_contra hlt; push Not at hlt
              exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU0o q hq
            have hq' : (q.1 + δ / 2, q.2) ∈ U0 (trapKey segs S p) := by
              apply hball
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
                by rw [Real.dist_eq]; simp [hδ]⟩
            have hmem : (q.1 + δ / 2, q.2) ∈ U0 (trapKey segs S p) ∩ { q | x₁ < q.1 } :=
              ⟨hq', by change x₁ < q.1 + δ / 2; linarith⟩
            rw [hemp] at hmem; exact hmem
    obtain ⟨hU1o, hU1ne, hU1sub, hU1lo⟩ := hU1
    have hU2 : IsOpen (U2 (trapKey segs S p)) ∧ (U2 (trapKey segs S p)).Nonempty ∧
        U2 (trapKey segs S p) ⊆ U1 (trapKey segs S p) ∧
        (∀ r, (segs e).hi = some r →
          (∀ q ∈ U2 (trapKey segs S p), q.1 < r) ∨ (∀ q ∈ U2 (trapKey segs S p), r < q.1)) := by
      dsimp only [U2]
      cases hhi : (segs e).hi with
      | none => exact ⟨hU1o, hU1ne, Set.Subset.rfl, fun _ h ↦ by simp at h⟩
      | some x₂ =>
        dsimp only
        split_ifs with hs
        · refine ⟨hU1o.inter (isOpen_lt continuous_fst continuous_const), hs.1,
            Set.inter_subset_left, fun r hr ↦ ?_⟩
          injection hr with hx; subst hx
          exact Or.inl fun q hq ↦ hq.2
        · refine ⟨hU1o, hU1ne, Set.Subset.rfl, fun r hr ↦ ?_⟩
          injection hr with hx; subst hx
          rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hs
          rcases hs with hemp | hemp
          · right; intro q hq
            have hle : x₂ ≤ q.1 := by
              by_contra hlt; push Not at hlt
              exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU1o q hq
            have hq' : (q.1 - δ / 2, q.2) ∈ U1 (trapKey segs S p) := by
              apply hball
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
                by rw [Real.dist_eq]; simp [hδ]⟩
            have hmem : (q.1 - δ / 2, q.2) ∈ U1 (trapKey segs S p) ∩ { q | q.1 < x₂ } :=
              ⟨hq', by change q.1 - δ / 2 < x₂; linarith⟩
            rw [hemp] at hmem; exact hmem
          · left; intro q hq
            have hle : q.1 ≤ x₂ := by
              by_contra hlt; push Not at hlt
              exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU1o q hq
            have hq' : (q.1 + δ / 2, q.2) ∈ U1 (trapKey segs S p) := by
              apply hball
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
                by rw [Real.dist_eq]; simp [hδ]⟩
            have hmem : (q.1 + δ / 2, q.2) ∈ U1 (trapKey segs S p) ∩ { q | x₂ < q.1 } :=
              ⟨hq', by change x₂ < q.1 + δ / 2; linarith⟩
            rw [hemp] at hmem; exact hmem
    obtain ⟨hU2o, hU2ne, hU2sub, hU2hi⟩ := hU2
    have hU2lo : ∀ l, (segs e).lo = some l →
        (∀ q ∈ U2 (trapKey segs S p), q.1 < l) ∨ (∀ q ∈ U2 (trapKey segs S p), l < q.1) :=
      fun l hl ↦ (hU1lo l hl).imp (fun h q hq ↦ h q (hU2sub hq)) (fun h q hq ↦ h q (hU2sub hq))
    have hdom_all : (∀ q ∈ U2 (trapKey segs S p), ¬ (segs e).inDom q.1) ∨
        (∀ q ∈ U2 (trapKey segs S p), (segs e).inDom q.1) := by
      have hlo_c : (∃ l, (segs e).lo = some l ∧ ∀ q ∈ U2 (trapKey segs S p), q.1 < l) ∨
          (∀ q ∈ U2 (trapKey segs S p), ∀ l, (segs e).lo = some l → l ≤ q.1) := by
        cases hlo : (segs e).lo with
        | none => exact Or.inr fun _ _ _ h ↦ by simp at h
        | some l =>
          rcases hU2lo l hlo with h | h
          · exact Or.inl ⟨l, rfl, h⟩
          · exact Or.inr fun q hq l' hl' ↦ by
              injection hl' with hx; subst hx; exact (h q hq).le
      have hhi_c : (∃ r, (segs e).hi = some r ∧ ∀ q ∈ U2 (trapKey segs S p), r < q.1) ∨
          (∀ q ∈ U2 (trapKey segs S p), ∀ r, (segs e).hi = some r → q.1 ≤ r) := by
        cases hhi : (segs e).hi with
        | none => exact Or.inr fun _ _ _ h ↦ by simp at h
        | some r =>
          rcases hU2hi r hhi with h | h
          · exact Or.inr fun q hq r' hr' ↦ by
              injection hr' with hx; subst hx; exact (h q hq).le
          · exact Or.inl ⟨r, rfl, h⟩
      rcases hlo_c with ⟨l, hl, hlt⟩ | hlo_ok
      · exact Or.inl fun q hq hd ↦ by linarith [hd.1 l hl, hlt q hq]
      · rcases hhi_c with ⟨r, hr, hgt⟩ | hhi_ok
        · exact Or.inl fun q hq hd ↦ by linarith [hd.2 r hr, hgt q hq]
        · exact Or.inr fun q hq ↦ ⟨hlo_ok q hq, hhi_ok q hq⟩
    exact ⟨hU0o, hU0ne, hU1o, hU1ne, hU1sub, hU1lo, hU2o, hU2ne, hU2sub, hU2lo, hU2hi, hdom_all⟩
  -- Key memberships for every leaf created in `slot0Node`, `slot1Node`, `slot2Node`.
  have hslot0_key : ∀ (j : Fin Old.card) (x₁ : ℝ), (segs e).lo = some x₁ →
      (U0 (oldList[j.val]'(by omega)) ∩ { q | q.1 < x₁ }).Nonempty →
      (U0 (oldList[j.val]'(by omega)) ∩ { q | x₁ < q.1 }).Nonempty →
      keyOf (U0 (oldList[j.val]'(by omega)) ∩ { q | q.1 < x₁ }) ∈ New ∧
        U0 (oldList[j.val]'(by omega)) ∩ { q | q.1 < x₁ } ⊆
          trapRegion segs (keyOf (U0 (oldList[j.val]'(by omega)) ∩ { q | q.1 < x₁ })) := by
    intro j x₁ hlo hne1 _
    have hK : oldList[j.val]'(by omega) ∈ Old := Finset.mem_toList.mp (List.getElem_mem _)
    have hp := hU_props _ hK
    refine hkeyOf_spec hK (hp.1.inter (isOpen_lt continuous_fst continuous_const)) hne1
      Set.inter_subset_left
      (fun l hl ↦ Or.inl fun q hq ↦ by rw [hlo] at hl; injection hl with h; exact h ▸ hq.2)
      (fun r hr ↦ Or.inl fun q hq ↦ lt_trans hq.2 ((segs e).lo_lt_hi x₁ r hlo hr))
      (Or.inl fun q hq hd ↦ by have hqx : q.1 < x₁ := hq.2; linarith [hd.1 x₁ hlo])
  have hslot1_key : ∀ (j : Fin Old.card) (x₂ : ℝ), (segs e).hi = some x₂ →
      (U1 (oldList[j.val]'(by omega)) ∩ { q | q.1 < x₂ }).Nonempty →
      (U1 (oldList[j.val]'(by omega)) ∩ { q | x₂ < q.1 }).Nonempty →
      keyOf (U1 (oldList[j.val]'(by omega)) ∩ { q | x₂ < q.1 }) ∈ New ∧
        U1 (oldList[j.val]'(by omega)) ∩ { q | x₂ < q.1 } ⊆
          trapRegion segs (keyOf (U1 (oldList[j.val]'(by omega)) ∩ { q | x₂ < q.1 })) := by
    intro j x₂ hhi _ hne2
    have hK : oldList[j.val]'(by omega) ∈ Old := Finset.mem_toList.mp (List.getElem_mem _)
    have hp := hU_props _ hK
    refine hkeyOf_spec hK (hp.2.2.1.inter (isOpen_lt continuous_const continuous_fst)) hne2
      (Set.inter_subset_left.trans hp.2.2.2.2.1)
      (fun l hl ↦ Or.inr fun q hq ↦ lt_trans ((segs e).lo_lt_hi l x₂ hl hhi) hq.2)
      (fun r hr ↦ Or.inr fun q hq ↦ by rw [hhi] at hr; injection hr with h; exact h ▸ hq.2)
      (Or.inl fun q hq hd ↦ by have hqx : x₂ < q.1 := hq.2; linarith [hd.2 x₂ hhi])
  have hslot2_keys : ∀ (j : Fin Old.card),
      let K := oldList[j.val]'(by omega)
      let Vb := U2 K ∩ { q | q.2 < (segs e).eval q.1 }
      let Va := U2 K ∩ { q | (segs e).eval q.1 < q.2 }
      ((∀ q ∈ U2 K, (segs e).inDom q.1) ∧ Vb.Nonempty ∧ Va.Nonempty →
        keyOf Vb ∈ New ∧ Vb ⊆ trapRegion segs (keyOf Vb) ∧
        keyOf Va ∈ New ∧ Va ⊆ trapRegion segs (keyOf Va)) ∧
      (¬ ((∀ q ∈ U2 K, (segs e).inDom q.1) ∧ Vb.Nonempty ∧ Va.Nonempty) →
        keyOf (U2 K) ∈ New ∧ U2 K ⊆ trapRegion segs (keyOf (U2 K))) := by
    intro j
    dsimp only
    set K := oldList[j.val]'(by omega)
    have hK : K ∈ Old := Finset.mem_toList.mp (List.getElem_mem _)
    obtain ⟨_, _, _, _, hU1sub, _, hU2o, hU2ne, hU2sub, hU2lo, hU2hi, hdom_all⟩ := hU_props K hK
    have hc : Continuous (fun q : ℝ × ℝ ↦ (segs e).a * q.1 + (segs e).b) := by fun_prop
    have hbo : IsOpen { q : ℝ × ℝ | q.2 < (segs e).eval q.1 } := by
      simpa [PlanarSeg.eval_eq] using isOpen_lt continuous_snd hc
    have hao : IsOpen { q : ℝ × ℝ | (segs e).eval q.1 < q.2 } := by
      simpa [PlanarSeg.eval_eq] using isOpen_lt hc continuous_snd
    constructor
    · rintro ⟨_, hVbne, hVane⟩
      have hb := hkeyOf_spec hK (hU2o.inter hbo) hVbne
        (Set.inter_subset_left.trans (hU2sub.trans hU1sub))
        (fun l hl ↦ (hU2lo l hl).imp (fun h q hq ↦ h q hq.1) (fun h q hq ↦ h q hq.1))
        (fun r hr ↦ (hU2hi r hr).imp (fun h q hq ↦ h q hq.1) (fun h q hq ↦ h q hq.1))
        (Or.inr (Or.inl fun _ hq ↦ hq.2))
      have ha := hkeyOf_spec hK (hU2o.inter hao) hVane
        (Set.inter_subset_left.trans (hU2sub.trans hU1sub))
        (fun l hl ↦ (hU2lo l hl).imp (fun h q hq ↦ h q hq.1) (fun h q hq ↦ h q hq.1))
        (fun r hr ↦ (hU2hi r hr).imp (fun h q hq ↦ h q hq.1) (fun h q hq ↦ h q hq.1))
        (Or.inr (Or.inr fun _ hq ↦ hq.2))
      exact ⟨hb.1, hb.2, ha.1, ha.2⟩
    · intro hnot
      have hy_side : (∀ q ∈ U2 K, ¬ (segs e).inDom q.1) ∨
          (∀ q ∈ U2 K, q.2 < (segs e).eval q.1) ∨ (∀ q ∈ U2 K, (segs e).eval q.1 < q.2) := by
        rcases hdom_all with hnd | hdom
        · exact Or.inl hnd
        · right
          have hnot2 : ¬ ((U2 K ∩ { q | q.2 < (segs e).eval q.1 }).Nonempty ∧
              (U2 K ∩ { q | (segs e).eval q.1 < q.2 }).Nonempty) :=
            fun h ↦ hnot ⟨hdom, h⟩
          rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hnot2
          rcases hnot2 with hemp | hemp
          · right; intro q hq
            have hle : (segs e).eval q.1 ≤ q.2 := by
              by_contra hlt; push Not at hlt; exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU2o q hq
            have hq' : (q.1, q.2 - δ / 2) ∈ U2 K := by
              apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq]; simp [hδ],
                by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
            have hmem : (q.1, q.2 - δ / 2) ∈ U2 K ∩ { q | q.2 < (segs e).eval q.1 } :=
              ⟨hq', by change q.2 - δ / 2 < (segs e).eval q.1; linarith⟩
            rw [hemp] at hmem; exact hmem
          · left; intro q hq
            have hle : q.2 ≤ (segs e).eval q.1 := by
              by_contra hlt; push Not at hlt; exact Set.notMem_empty q (hemp ▸ ⟨hq, hlt⟩)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU2o q hq
            have hq' : (q.1, q.2 + δ / 2) ∈ U2 K := by
              apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by rw [Real.dist_eq]; simp [hδ],
                by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
            have hmem : (q.1, q.2 + δ / 2) ∈ U2 K ∩ { q | (segs e).eval q.1 < q.2 } :=
              ⟨hq', by change (segs e).eval q.1 < q.2 + δ / 2; linarith⟩
            rw [hemp] at hmem; exact hmem
      exact hkeyOf_spec hK hU2o hU2ne (hU2sub.trans hU1sub) hU2lo hU2hi hy_side
  -- Acyclicity of `nodes'`.
  have hacyc' : ∀ i : Fin N', (nodes' i).IsFwdAcyclicAt i := by
    intro i
    dsimp only [nodes']
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      have hac := D.acyclic ⟨i.val, hi⟩
      cases hnd : D.nodes ⟨i.val, hi⟩ with
      | leaf K =>
        dsimp only
        by_cases hK : K ∈ Old
        · simp only [hK, ↓reduceDIte]
          set j := Classical.choose (hold_pos K hK)
          dsimp only [slot0Node]
          cases hlo : (segs e).lo with
          | none =>
            dsimp [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
          | some x₁ =>
            dsimp only
            split_ifs with hs
            · have hk := (hslot0_key j x₁ hlo hs.1 hs.2).1
              have hge := hnewLeaf_ge _ hk
              dsimp [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
            · dsimp [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
        · simp only [hK, ↓reduceDIte]; trivial
      | xNode x₀ lo hi_c =>
        rw [hnd] at hac; exact hac
      | yNode a b lo hi_c =>
        rw [hnd] at hac; exact hac
    · simp only [hi, ↓reduceDIte]
      by_cases hi1 : i.val < N1
      · simp only [hi1, ↓reduceDIte]
        by_cases hmod : (i.val - N) % 2 = 0
        · simp only [hmod, ↓reduceIte]
          set j : Fin Old.card := ⟨(i.val - N) / 2, by omega⟩
          have hj_val : j.val = (i.val - N) / 2 := rfl
          dsimp only [slot1Node]
          cases hhi : (segs e).hi with
          | none =>
            dsimp only [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
          | some x₂ =>
            dsimp only
            split_ifs with hs
            · have hk := (hslot1_key j x₂ hhi hs.1 hs.2).1
              have hge := hnewLeaf_ge _ hk
              dsimp only [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
            · dsimp only [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
        · simp only [hmod, ↓reduceIte]
          set j : Fin Old.card := ⟨(i.val - N) / 2, by omega⟩
          dsimp only [slot2Node]
          split_ifs with hs
          · have hk := (hslot2_keys j).1 hs
            have hge1 := hnewLeaf_ge _ hk.1
            have hge2 := hnewLeaf_ge _ hk.2.2.1
            dsimp [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
          · have hk := (hslot2_keys j).2 hs
            have hge := hnewLeaf_ge _ hk.1
            dsimp [DAGNode.IsFwdAcyclicAt]; exact ⟨by omega, by omega⟩
      · simp only [hi1, ↓reduceDIte]; trivial
  let D' : FwdDAG (TrapKey M) := ⟨N', nodes', ⟨D.root.val, by have := D.root.isLt; omega⟩, hacyc'⟩
  have hD'_num : D'.numNodes = N' := rfl
  -- ValidSplits of `D'`.
  have hvalid' : D'.ValidSplits segs := by
    intro i
    dsimp only [D', nodes']
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      have hv := hD.validSplits ⟨i.val, hi⟩
      cases hnd : D.nodes ⟨i.val, hi⟩ with
      | leaf K =>
        dsimp only
        by_cases hK : K ∈ Old
        · simp only [hK, ↓reduceDIte]
          have hlo_c : (segs e).lo = none ∨ ∃ x₁, (segs e).lo = some x₁ := by
            cases (segs e).lo <;> simp
          rcases hlo_c with hlo | ⟨x₁, hlo⟩
          · simp only [slot0Node, hlo]; exact ⟨e, rfl, rfl⟩
          · simp only [slot0Node, hlo]
            split_ifs
            · exact mem_segXCoords_of_lo segs (Finset.mem_univ e) hlo
            · exact ⟨e, rfl, rfl⟩
        · simp only [hK, ↓reduceDIte]
      | xNode x₀ lo hi_c => rw [hnd] at hv; exact hv
      | yNode a b lo hi_c => rw [hnd] at hv; exact hv
    · simp only [hi, ↓reduceDIte]
      by_cases hi1 : i.val < N1
      · simp only [hi1, ↓reduceDIte]
        split_ifs
        · have hhi_c : (segs e).hi = none ∨ ∃ x₂, (segs e).hi = some x₂ := by
            cases (segs e).hi <;> simp
          rcases hhi_c with hhi | ⟨x₂, hhi⟩
          · simp only [slot1Node, hhi]; exact ⟨e, rfl, rfl⟩
          · simp only [slot1Node, hhi]
            split_ifs
            · exact mem_segXCoords_of_hi segs (Finset.mem_univ e) hhi
            · exact ⟨e, rfl, rfl⟩
        · dsimp only [slot2Node]
          split_ifs <;> exact ⟨e, rfl, rfl⟩
      · simp only [hi1, ↓reduceDIte]
  -- Leaf uniqueness of `D'`.
  let leafIdx' (K : TrapKey M) : Fin N' :=
    if K ∈ New then newLeafIdx K
    else ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩
  have hleaf_slot0_not_leaf : ∀ j K, slot0Node j ≠ .leaf K := by
    intro j K; dsimp only [slot0Node]
    cases (segs e).lo <;> dsimp only <;> (try split_ifs) <;> simp
  have hleaf_slot1_not_leaf : ∀ j K, slot1Node j ≠ .leaf K := by
    intro j K; dsimp only [slot1Node]
    cases (segs e).hi <;> dsimp only <;> (try split_ifs) <;> simp
  have hleaf_slot2_not_leaf : ∀ j K, slot2Node j ≠ .leaf K := by
    intro j K; dsimp only [slot2Node]; split_ifs <;> simp
  have hleaf' : (∀ K ∈ trapKeys segs S', D'.nodes (leafIdx' K) = .leaf K) ∧
      (∀ i : Fin N', ∀ K, D'.nodes i = .leaf K → K ∈ trapKeys segs S' ∧ leafIdx' K = i) := by
    constructor
    · intro K hK'
      by_cases hKnew : K ∈ New
      · have hpos := Classical.choose_spec (hnew_pos K hKnew)
        dsimp only [D', nodes', leafIdx', newLeafIdx]
        simp only [hKnew, ↓reduceDIte, ↓reduceIte]
        have h1 : ¬ (N1 + (Classical.choose (hnew_pos K hKnew)).val < N) := by omega
        have h2 : ¬ (N1 + (Classical.choose (hnew_pos K hKnew)).val < N1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hsub : N1 + (Classical.choose (hnew_pos K hKnew)).val - N1 =
            (Classical.choose (hnew_pos K hKnew)).val := by omega
        simp only [hsub, hpos]
      · have hKS : K ∈ trapKeys segs S := by
          by_contra hnot; exact hKnew (Finset.mem_sdiff.mpr ⟨hK', hnot⟩)
        have hnotOld : K ∉ Old := fun h ↦ (Finset.mem_sdiff.mp h).2 hK'
        have hlt : (leafIdx K).val < N := (leafIdx K).isLt
        dsimp only [D', nodes', leafIdx']
        simp only [hKnew, ↓reduceIte, hlt, ↓reduceDIte, Fin.eta, hleaf_eq K hKS, hnotOld]
    · intro i K hi_leaf
      dsimp only [D', nodes'] at hi_leaf
      by_cases hi : i.val < N
      · simp only [hi, ↓reduceDIte] at hi_leaf
        cases hnd : D.nodes ⟨i.val, hi⟩ with
        | leaf K0 =>
          rw [hnd] at hi_leaf; dsimp only at hi_leaf
          by_cases hK0 : K0 ∈ Old
          · simp only [hK0, ↓reduceDIte] at hi_leaf
            exact absurd hi_leaf (hleaf_slot0_not_leaf _ _)
          · simp only [hK0, ↓reduceDIte] at hi_leaf
            injection hi_leaf with heq; subst heq
            obtain ⟨hK0S, hfK0⟩ := hleaf_uniq ⟨i.val, hi⟩ K0 hnd
            have hK0S' : K0 ∈ trapKeys segs S' := by
              by_contra hnot; exact hK0 (Finset.mem_sdiff.mpr ⟨hK0S, hnot⟩)
            have hnotNew : K0 ∉ New := fun h ↦ (Finset.mem_sdiff.mp h).2 hK0S
            refine ⟨hK0S', ?_⟩
            simp only [leafIdx', hnotNew, ↓reduceIte]
            exact Fin.ext (by simpa using congrArg Fin.val hfK0)
        | xNode _ _ _ => rw [hnd] at hi_leaf; simp [liftNode] at hi_leaf
        | yNode _ _ _ _ => rw [hnd] at hi_leaf; simp [liftNode] at hi_leaf
      · simp only [hi, ↓reduceDIte] at hi_leaf
        by_cases hi1 : i.val < N1
        · simp only [hi1, ↓reduceDIte] at hi_leaf
          split_ifs at hi_leaf
          · exact absurd hi_leaf (hleaf_slot1_not_leaf _ _)
          · exact absurd hi_leaf (hleaf_slot2_not_leaf _ _)
        · simp only [hi1, ↓reduceDIte] at hi_leaf
          injection hi_leaf with hget
          have hKnew : K ∈ New := Finset.mem_toList.mp (hget ▸ List.getElem_mem _)
          refine ⟨(Finset.mem_sdiff.mp hKnew).1, ?_⟩
          simp only [leafIdx', newLeafIdx, hKnew, ↓reduceIte, ↓reduceDIte]
          have hpos := Classical.choose_spec (hnew_pos K hKnew)
          set m := Classical.choose (hnew_pos K hKnew)
          have hidx_eq : m.val = i.val - N1 := by
            have := (List.Nodup.getElem_inj_iff hNewNodup).mp (hpos.trans hget.symm)
            exact this
          exact Fin.ext (by change N1 + m.val = i.val; omega)
  -- Trace evaluation of a destroyed leaf `slot0Node j` on any generic `q ∈ trapRegion K`!
  have heval_old : ∀ (j : Fin Old.card) (q : ℝ × ℝ), IsGenericFor segs Finset.univ q →
      q ∈ trapRegion segs (oldList[j.val]'(by omega)) →
      let K := oldList[j.val]'(by omega)
      (D'.evalAt q ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩).1 =
        trapKey segs S' q ∧
      (D'.evalAt q ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩).2 ≤ 3 := by
    intro j q hqg hqK
    dsimp only
    set K := oldList[j.val]'(by omega)
    have hKOld : K ∈ Old := Finset.mem_toList.mp (List.getElem_mem _)
    have hKS : K ∈ trapKeys segs S := (Finset.mem_sdiff.mp hKOld).1
    have hqS' : IsGenericFor segs S' q := hqg.mono (Finset.subset_univ S')
    have hkey_eq_of : ∀ {K' : TrapKey M}, K' ∈ New → q ∈ trapRegion segs K' →
        D'.evalAt q (newLeafIdx K') = (trapKey segs S' q, 0) := by
      intro K' hK' hq'
      have hleafK' : D'.nodes (newLeafIdx K') = .leaf K' := by
        have := hleaf'.1 K' (Finset.mem_sdiff.mp hK').1
        simpa [leafIdx', hK'] using this
      rw [FwdDAG.evalAt_leaf D' q hleafK']
      obtain ⟨r, hr, rfl⟩ := mem_trapKeys_iff.mp (Finset.mem_sdiff.mp hK').1
      rw [trapKey_eq_of_mem_trapRegion hnc hr hqS' hq']
    -- Step 2 evaluation at `h2 = N + 2*j + 1`:
    have heval_h2 : q ∈ U2 K →
        (D'.evalAt q ⟨N + 2 * j.val + 1, by omega⟩).1 = trapKey segs S' q ∧
        (D'.evalAt q ⟨N + 2 * j.val + 1, by omega⟩).2 ≤ 1 := by
      intro hqU2
      have hnd2 : D'.nodes ⟨N + 2 * j.val + 1, by omega⟩ = slot2Node j := by
        have h1 : ¬ (N + 2 * j.val + 1 < N) := by omega
        have h2 : N + 2 * j.val + 1 < N1 := by omega
        have hmod : ¬ ((N + 2 * j.val + 1 - N) % 2 = 0) := by omega
        have hdiv : (⟨(N + 2 * j.val + 1 - N) / 2, by omega⟩ : Fin Old.card) = j :=
          Fin.ext (by change (N + 2 * j.val + 1 - N) / 2 = j.val; omega)
        simp only [D', nodes', h1, h2, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      by_cases hs : (∀ w ∈ U2 K, (segs e).inDom w.1) ∧
          (U2 K ∩ { w | w.2 < (segs e).eval w.1 }).Nonempty ∧
          (U2 K ∩ { w | (segs e).eval w.1 < w.2 }).Nonempty
      · have hnd : D'.nodes ⟨N + 2 * j.val + 1, by omega⟩ =
            .yNode (segs e).a (segs e).b
              (newLeafIdx (keyOf (U2 K ∩ { w | w.2 < (segs e).eval w.1 })))
              (newLeafIdx (keyOf (U2 K ∩ { w | (segs e).eval w.1 < w.2 }))) := by
          rw [hnd2]; dsimp only [slot2Node]
          split_ifs with hc
          · rfl
          · exact absurd (by simpa [K] using hs) hc
        rw [FwdDAG.evalAt_yNode D' q hnd]
        have hne_y : q.2 ≠ (segs e).eval q.1 := fun heq ↦
          hqg.2 e (Finset.mem_univ e) ⟨hs.1 q hqU2, heq⟩
        have hk := (hslot2_keys j).1 hs
        by_cases hle : q.2 ≤ (segs e).a * q.1 + (segs e).b
        · have hlt : q.2 < (segs e).eval q.1 := lt_of_le_of_ne hle hne_y
          have hsub : D'.evalAt q (newLeafIdx (keyOf (U2 K ∩ { w | w.2 < (segs e).eval w.1 }))) =
              (trapKey segs S' q, 0) := hkey_eq_of hk.1 (hk.2.1 ⟨hqU2, hlt⟩)
          simp only [hle, ↓reduceIte, hsub]; exact ⟨trivial, le_rfl⟩
        · have hgt : (segs e).eval q.1 < q.2 := lt_of_not_ge hle
          have hsub : D'.evalAt q (newLeafIdx (keyOf (U2 K ∩ { w | (segs e).eval w.1 < w.2 }))) =
              (trapKey segs S' q, 0) := hkey_eq_of hk.2.2.1 (hk.2.2.2 ⟨hqU2, hgt⟩)
          simp only [hle, ↓reduceIte, hsub]; exact ⟨trivial, le_rfl⟩
      · have hnd : D'.nodes ⟨N + 2 * j.val + 1, by omega⟩ =
            .yNode (segs e).a (segs e).b
              (newLeafIdx (keyOf (U2 K))) (newLeafIdx (keyOf (U2 K))) := by
          rw [hnd2]; dsimp only [slot2Node]
          split_ifs with hc
          · exact absurd (by simpa [K] using hc) hs
          · rfl
        rw [FwdDAG.evalAt_yNode D' q hnd]
        have hk := (hslot2_keys j).2 hs
        have hsub : D'.evalAt q (newLeafIdx (keyOf (U2 K))) = (trapKey segs S' q, 0) :=
          hkey_eq_of hk.1 (hk.2 hqU2)
        split_ifs <;> simp only [hsub] <;> exact ⟨trivial, le_rfl⟩
    -- Step 1 evaluation at `h1 = N + 2*j`:
    have heval_h1 : q ∈ U1 K →
        (D'.evalAt q ⟨N + 2 * j.val, by omega⟩).1 = trapKey segs S' q ∧
        (D'.evalAt q ⟨N + 2 * j.val, by omega⟩).2 ≤ 2 := by
      intro hqU1
      have hnd1 : D'.nodes ⟨N + 2 * j.val, by omega⟩ = slot1Node j := by
        have h1 : ¬ (N + 2 * j.val < N) := by omega
        have h2 : N + 2 * j.val < N1 := by omega
        have hmod : (N + 2 * j.val - N) % 2 = 0 := by omega
        have hdiv : (⟨(N + 2 * j.val - N) / 2, by omega⟩ : Fin Old.card) = j :=
          Fin.ext (by change (N + 2 * j.val - N) / 2 = j.val; omega)
        simp only [D', nodes', h1, h2, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      cases hhi : (segs e).hi with
      | none =>
        have hnd : D'.nodes ⟨N + 2 * j.val, by omega⟩ =
            .yNode (segs e).a (segs e).b ⟨N + 2 * j.val + 1, by omega⟩
              ⟨N + 2 * j.val + 1, by omega⟩ := by
          rw [hnd1]; simp [slot1Node, hhi]
        have hqU2 : q ∈ U2 K := by simp [U2, hhi, hqU1]
        obtain ⟨hv2, hs2⟩ := heval_h2 hqU2
        rw [FwdDAG.evalAt_yNode D' q hnd]; dsimp only
        split_ifs <;> exact ⟨hv2, by omega⟩
      | some x₂ =>
        by_cases hs : (U1 K ∩ { w | w.1 < x₂ }).Nonempty ∧ (U1 K ∩ { w | x₂ < w.1 }).Nonempty
        · have hnd : D'.nodes ⟨N + 2 * j.val, by omega⟩ =
              .xNode x₂ ⟨N + 2 * j.val + 1, by omega⟩
                (newLeafIdx (keyOf (U1 K ∩ { w | x₂ < w.1 }))) := by
            rw [hnd1]; dsimp only [slot1Node]; simp only [hhi]
            split_ifs with hc
            · rfl
            · exact absurd (by simpa [K] using hs) hc
          rw [FwdDAG.evalAt_xNode D' q hnd]
          have hne_x : q.1 ≠ x₂ := fun heq ↦
            hqg.1 (heq ▸ mem_segXCoords_of_hi segs (Finset.mem_univ e) hhi)
          by_cases hle : q.1 ≤ x₂
          · have hlt : q.1 < x₂ := lt_of_le_of_ne hle hne_x
            have hqU2 : q ∈ U2 K := by simp [U2, hhi, hs, hqU1, hlt]
            obtain ⟨hv2, hs2⟩ := heval_h2 hqU2
            simp only [hle, ↓reduceIte]; exact ⟨hv2, by omega⟩
          · have hgt : x₂ < q.1 := lt_of_not_ge hle
            have hk := hslot1_key j x₂ hhi hs.1 hs.2
            have hsub : D'.evalAt q (newLeafIdx (keyOf (U1 K ∩ { w | x₂ < w.1 }))) =
                (trapKey segs S' q, 0) := hkey_eq_of hk.1 (hk.2 ⟨hqU1, hgt⟩)
            simp only [hle, ↓reduceIte, hsub]
            exact ⟨trivial, by omega⟩
        · have hnd : D'.nodes ⟨N + 2 * j.val, by omega⟩ =
              .yNode (segs e).a (segs e).b ⟨N + 2 * j.val + 1, by omega⟩
                ⟨N + 2 * j.val + 1, by omega⟩ := by
            rw [hnd1]; dsimp only [slot1Node]; simp only [hhi]
            split_ifs with hc
            · exact absurd (by simpa [K] using hc) hs
            · rfl
          have hqU2 : q ∈ U2 K := by simp [U2, hhi, hs, hqU1]
          obtain ⟨hv2, hs2⟩ := heval_h2 hqU2
          rw [FwdDAG.evalAt_yNode D' q hnd]; dsimp only
          split_ifs <;> exact ⟨hv2, by omega⟩
    -- Step 0 evaluation at `leafIdx K`:
    have hj_eq : Classical.choose (hold_pos K hKOld) = j := by
      have h1 := Classical.choose_spec (hold_pos K hKOld)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hOldNodup).mp h1)
    have hnd0 : D'.nodes ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩ = slot0Node j := by
      have hlt : (leafIdx K).val < N := (leafIdx K).isLt
      simp only [D', nodes', hlt, ↓reduceDIte, Fin.eta, hleaf_eq K hKS, hKOld, hj_eq]
    cases hlo : (segs e).lo with
    | none =>
      have hnd : D'.nodes ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩ =
          .yNode (segs e).a (segs e).b ⟨N + 2 * j.val, by omega⟩
            ⟨N + 2 * j.val, by omega⟩ := by
        rw [hnd0]; simp [slot0Node, hlo]
      have hqU1 : q ∈ U1 K := by simp [U1, hlo, U0, hqK]
      obtain ⟨hv1, hs1⟩ := heval_h1 hqU1
      rw [FwdDAG.evalAt_yNode D' q hnd]; dsimp only
      split_ifs <;> exact ⟨hv1, by omega⟩
    | some x₁ =>
      by_cases hs : (U0 K ∩ { w | w.1 < x₁ }).Nonempty ∧ (U0 K ∩ { w | x₁ < w.1 }).Nonempty
      · have hnd : D'.nodes ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩ =
            .xNode x₁ (newLeafIdx (keyOf (U0 K ∩ { w | w.1 < x₁ })))
              ⟨N + 2 * j.val, by omega⟩ := by
          rw [hnd0]; dsimp only [slot0Node]; simp only [hlo]
          split_ifs with hc
          · rfl
          · exact absurd (by simpa [K] using hs) hc
        rw [FwdDAG.evalAt_xNode D' q hnd]
        have hne_x : q.1 ≠ x₁ := fun heq ↦
          hqg.1 (heq ▸ mem_segXCoords_of_lo segs (Finset.mem_univ e) hlo)
        by_cases hle : q.1 ≤ x₁
        · have hlt : q.1 < x₁ := lt_of_le_of_ne hle hne_x
          have hk := hslot0_key j x₁ hlo hs.1 hs.2
          have hsub : D'.evalAt q (newLeafIdx (keyOf (U0 K ∩ { w | w.1 < x₁ }))) =
              (trapKey segs S' q, 0) := hkey_eq_of hk.1 (hk.2 ⟨hqK, hlt⟩)
          simp only [hle, ↓reduceIte, hsub]
          exact ⟨trivial, by omega⟩
        · have hgt : x₁ < q.1 := lt_of_not_ge hle
          have hqU1 : q ∈ U1 K := by simp [U1, hlo, hs, U0, hqK, hgt]
          obtain ⟨hv1, hs1⟩ := heval_h1 hqU1
          simp only [hle, ↓reduceIte]; exact ⟨hv1, by omega⟩
      · have hnd : D'.nodes ⟨(leafIdx K).val, by have := (leafIdx K).isLt; omega⟩ =
            .yNode (segs e).a (segs e).b ⟨N + 2 * j.val, by omega⟩
              ⟨N + 2 * j.val, by omega⟩ := by
          rw [hnd0]; dsimp only [slot0Node]; simp only [hlo]
          split_ifs with hc
          · exact absurd (by simpa [K] using hc) hs
          · rfl
        have hqU1 : q ∈ U1 K := by simp [U1, hlo, hs, U0, hqK]
        obtain ⟨hv1, hs1⟩ := heval_h1 hqU1
        rw [FwdDAG.evalAt_yNode D' q hnd]; dsimp only
        split_ifs <;> exact ⟨hv1, by omega⟩
  -- Strong induction on `N - idx.val` comparing `D'.evalAt q ⟨idx.val, _⟩` with `D.evalAt q idx`.
  have heval_ind : ∀ (q : ℝ × ℝ), IsGenericFor segs Finset.univ q →
      ∀ (d : ℕ) (idx : Fin N), N - idx.val ≤ d →
        (D.evalAt q idx).1 = trapKey segs S q →
        (D'.evalAt q ⟨idx.val, by omega⟩).1 = trapKey segs S' q ∧
        (D'.evalAt q ⟨idx.val, by omega⟩).2 ≤ (D.evalAt q idx).2 +
          if trapKey segs S q ∈ trapKeys segs S' then 0 else 3 := by
    intro q hqg d
    induction d with
    | zero =>
      intro idx hd _; have := idx.isLt; omega
    | succ d ih =>
      intro idx hd hev
      have hqS : IsGenericFor segs S q := hqg.mono (Finset.subset_univ S)
      have hqS' : IsGenericFor segs S' q := hqg.mono (Finset.subset_univ S')
      cases hnd : D.nodes idx with
      | leaf K =>
        rw [FwdDAG.evalAt_leaf D q hnd] at hev ⊢
        dsimp only at hev
        have hKS : K ∈ trapKeys segs S := (hleaf_uniq idx K hnd).1
        have hidx_eq : leafIdx K = idx := (hleaf_uniq idx K hnd).2
        by_cases hK' : K ∈ trapKeys segs S'
        · have hnotOld : K ∉ Old := fun h ↦ (Finset.mem_sdiff.mp h).2 hK'
          have hnd' : D'.nodes ⟨idx.val, by omega⟩ = .leaf K := by
            have hlt : idx.val < N := idx.isLt
            simp only [D', nodes', hlt, ↓reduceDIte, Fin.eta, hnd, hnotOld]
          rw [FwdDAG.evalAt_leaf D' q hnd']
          obtain ⟨r, hr, rfl⟩ := mem_trapKeys_iff.mp hK'
          have hq_in : q ∈ trapRegion segs (trapKey segs S' r) := by
            rw [hev]; exact mem_trapRegion_self
          have hq_eq : trapKey segs S' q = trapKey segs S' r :=
            trapKey_eq_of_mem_trapRegion hnc hr hqS' hq_in
          simp only [← hev, hK', ↓reduceIte, hq_eq]
          exact ⟨trivial, le_rfl⟩
        · have hKOld : K ∈ Old := Finset.mem_sdiff.mpr ⟨hKS, hK'⟩
          set j := Classical.choose (hold_pos K hKOld)
          have hjget : oldList[j.val]'(by omega) = K := Classical.choose_spec (hold_pos K hKOld)
          have hqK : q ∈ trapRegion segs (oldList[j.val]'(by omega)) := by
            rw [hjget, hev]; exact mem_trapRegion_self
          have hres := heval_old j q hqg hqK
          simp only [hjget, hidx_eq] at hres
          simp only [← hev, hK', ↓reduceIte]
          exact ⟨hres.1, by omega⟩
      | xNode x₀ lo hi =>
        have hac := D.acyclic idx; rw [hnd] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac
        have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
        have hnd' : D'.nodes ⟨idx.val, by omega⟩ =
            .xNode x₀ ⟨lo.val, by omega⟩ ⟨hi.val, by omega⟩ := by
          have hlt : idx.val < N := idx.isLt
          simp only [D', nodes', hlt, ↓reduceDIte, Fin.eta, hnd, liftNode]
        rw [FwdDAG.evalAt_xNode D q hnd] at hev ⊢
        rw [FwdDAG.evalAt_xNode D' q hnd']
        by_cases hle : q.1 ≤ x₀
        · simp only [hle, ↓reduceIte] at hev ⊢
          obtain ⟨hv, hs⟩ := ih lo (by omega) hev
          exact ⟨hv, by omega⟩
        · simp only [hle, ↓reduceIte] at hev ⊢
          obtain ⟨hv, hs⟩ := ih hi (by omega) hev
          exact ⟨hv, by omega⟩
      | yNode a b lo hi =>
        have hac := D.acyclic idx; rw [hnd] at hac; dsimp [DAGNode.IsFwdAcyclicAt] at hac
        have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
        have hnd' : D'.nodes ⟨idx.val, by omega⟩ =
            .yNode a b ⟨lo.val, by omega⟩ ⟨hi.val, by omega⟩ := by
          have hlt : idx.val < N := idx.isLt
          simp only [D', nodes', hlt, ↓reduceDIte, Fin.eta, hnd, liftNode]
        rw [FwdDAG.evalAt_yNode D q hnd] at hev ⊢
        rw [FwdDAG.evalAt_yNode D' q hnd']
        by_cases hle : q.2 ≤ a * q.1 + b
        · simp only [hle, ↓reduceIte] at hev ⊢
          obtain ⟨hv, hs⟩ := ih lo (by omega) hev
          exact ⟨hv, by omega⟩
        · simp only [hle, ↓reduceIte] at hev ⊢
          obtain ⟨hv, hs⟩ := ih hi (by omega) hev
          exact ⟨hv, by omega⟩
  refine ⟨D', ⟨hvalid', ⟨leafIdx', hleaf'⟩, fun q hqg ↦ ?_⟩, rfl, fun q hqg ↦ ?_⟩
  · exact (heval_ind q hqg N D.root (by omega) (hD.eval_generic q hqg)).1
  · have hs : D'.steps q ≤ D.steps q + if trapKey segs S q ∈ trapKeys segs S' then 0 else 3 :=
      (heval_ind q hqg N D.root (by omega) (hD.eval_generic q hqg)).2
    exact ⟨fun hm ↦ by simpa [S', hm] using hs, fun hm ↦ by simpa [S', hm] using hs⟩

end Papers.arxiv_2404_04065
