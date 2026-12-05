module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Eulerian
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multigraph Binary Cycle Space, Fundamental Bases, Edge Charge, and Basis Number

This module formalizes the multigraph (`Graph α β`) binary cycle space and basis-number
foundations for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Sections 1–2) under
standard Lean axioms:

* **Multigraph binary cycle space**: `multigraphBoundary`, `multigraphCycleSpace`, equivalence
  with Eulerian spanning subgraphs (`mem_multigraphCycleSpace_iff_isEven_restrict`) and Veblen
  edge-disjoint simple-cycle decompositions (`mem_multigraphCycleSpace_iff_exists_cycle_sum`).
* **Spanning-forest fundamental cycle bases**: `multigraphFundamentalCycle`,
  `multigraphFundamentalBasis`, `finrank_multigraphCycleSpace`, and
  `multigraphFundamentalCycleFinset` (`ml1p.tex` Lemma 2.1).
* **Edge charge, `k`-bases, generating-set extraction, and basis number**:
  `multigraphCharge`, `IsMultigraphCycleBasis`, `IsMultigraphKBasis`,
  `exists_isMultigraphKBasis_subset`, and `multigraphBasisNumber`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Sections 1–2).
-/

@[expose] public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

/-! ### 1. Multigraph Binary Cycle Space, Eulerian Subgraphs, and Fundamental Cycle Bases -/

section MultigraphCycleSpace

variable {α β : Type*}

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmodTwo_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;> simp

private lemma zmodTwo_natCast_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- The $\mathbb{F}_2$ nonloop incidence boundary map on a multigraph `G` with finitely many actual
edges, sending an edge chain `c : E(G) → ZMod 2` to the vertex parity function counting nonloop
incident edges `e` with `c e = 1` (loops contribute `0` mod `2` to vertex degrees). -/
noncomputable def multigraphBoundary (G : Graph α β) [Finite E(G)] :
    (E(G) → ZMod 2) →ₗ[ZMod 2] (V(G) → ZMod 2) := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  exact
    { toFun := fun c v ↦ ∑ e : E(G), if G.IsNonloopAt e.1 v.1 then c e else 0
      map_add' := fun c₁ c₂ ↦ by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      map_smul' := fun r c ↦ by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp }

/-- Explicit evaluation of `multigraphBoundary`. -/
theorem multigraphBoundary_apply (G : Graph α β) [Fintype E(G)]
    (c : E(G) → ZMod 2) (v : V(G))
    [DecidablePred fun e : E(G) ↦ G.IsNonloopAt e.1 v.1] :
    multigraphBoundary G c v =
      ∑ e : E(G), if G.IsNonloopAt e.1 v.1 then c e else 0 := by
  classical
  simp only [multigraphBoundary, LinearMap.coe_mk, AddHom.coe_mk]
  have hf : Fintype.ofFinite E(G) = ‹Fintype E(G)› := Subsingleton.elim _ _
  rw [hf]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl

/-- The binary ($\mathbb{F}_2$) cycle space $\mathcal{C}(G) \le \mathbb{F}_2^{E(G)}$ of a
multigraph `G` with finitely many edges, defined as the kernel of `multigraphBoundary G`. -/
noncomputable def multigraphCycleSpace (G : Graph α β) [Finite E(G)] :
    Submodule (ZMod 2) (E(G) → ZMod 2) :=
  LinearMap.ker (multigraphBoundary G)

/-- Definitional unfolding of `multigraphCycleSpace`. -/
theorem multigraphCycleSpace_def (G : Graph α β) [Finite E(G)] :
    multigraphCycleSpace G = LinearMap.ker (multigraphBoundary G) := rfl

/-- Membership in `multigraphCycleSpace G` holds iff `multigraphBoundary G c = 0`. -/
@[simp, grind =]
theorem mem_multigraphCycleSpace_iff (G : Graph α β) [Finite E(G)] (c : E(G) → ZMod 2) :
    c ∈ multigraphCycleSpace G ↔ multigraphBoundary G c = 0 :=
  LinearMap.mem_ker

/-- The support edge set `{e ∈ E(G) | c ⟨e, he⟩ ≠ 0} ⊆ β` of a chain `c : E(G) → ZMod 2`. -/
def multigraphSupportSet {G : Graph α β} (c : E(G) → ZMod 2) : Set β :=
  {e | ∃ he : e ∈ E(G), c ⟨e, he⟩ ≠ 0}

/-- Membership in `multigraphSupportSet c`. -/
@[simp, grind =]
theorem mem_multigraphSupportSet_iff {G : Graph α β} {c : E(G) → ZMod 2} {e : β} :
    e ∈ multigraphSupportSet c ↔ ∃ he : e ∈ E(G), c ⟨e, he⟩ ≠ 0 := Iff.rfl

theorem multigraphSupportSet_subset {G : Graph α β} (c : E(G) → ZMod 2) :
    multigraphSupportSet c ⊆ E(G) := fun _ ⟨he, _⟩ ↦ he

/-- An edge chain `c : E(G) → ZMod 2` belongs to `multigraphCycleSpace G` if and only if the
spanning subgraph `G.restrict (multigraphSupportSet c)` is an Eulerian (even-degree) subgraph. -/
theorem mem_multigraphCycleSpace_iff_isEven_restrict (G : Graph α β) [Finite E(G)]
    (c : E(G) → ZMod 2) :
    c ∈ multigraphCycleSpace G ↔ (G.restrict (multigraphSupportSet c)).IsEven := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let S := multigraphSupportSet c
  let H := G.restrict S
  have _ : Finite E(H) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
  rw [mem_multigraphCycleSpace_iff, funext_iff, H.isEven_iff_forall_even_degree]
  have hdeg_even : ∀ v : V(G),
      (multigraphBoundary G c v = 0 ↔ Even (H.degree v.1)) := by
    intro v
    have hdeg : H.degree v.1 = H.nonloopIncidenceCount v.1 + 2 * (H.loopSet v.1).ncard :=
      H.degree_eq_nonloopIncidenceCount_add_two_mul (H.finite_incidenceSet v.1)
    have heven_iff : Even (H.degree v.1) ↔ Even (H.nonloopIncidenceCount v.1) := by
      rw [hdeg, Nat.even_add]
      exact ⟨fun h ↦ h.mpr (even_two_mul _), fun h ↦ ⟨fun _ ↦ even_two_mul _, fun _ ↦ h⟩⟩
    rw [heven_iff, ← zmodTwo_natCast_eq_zero_iff_even]
    have hnl_eq : H.incidenceSet v.1 \ H.loopSet v.1 =
        Subtype.val '' ((Finset.univ.filter fun e : E(G) ↦
          G.IsNonloopAt e.1 v.1 ∧ c e = 1) : Set E(G)) := by
      ext e
      simp only [mem_sdiff, Graph.mem_incidenceSet, Graph.mem_loopSet,
        ← Graph.isNonloopAt_iff_inc_not_isLoopAt, mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hnlH
        have heH : e ∈ E(H) := hnlH.edge_mem
        rw [Graph.edgeSet_restrict] at heH
        obtain ⟨heG, _, hc_ne⟩ := heH
        exact ⟨⟨e, heG⟩,
          ⟨hnlH.mono Graph.restrict_le, (zmodTwo_ne_zero_iff_eq_one _).mp hc_ne⟩, rfl⟩
      · rintro ⟨⟨e, heG⟩, ⟨hnlG, hc1⟩, rfl⟩
        have heH : e ∈ E(H) := by
          rw [Graph.edgeSet_restrict]
          exact ⟨heG, heG, by simp [hc1]⟩
        exact (Graph.restrict_le.isNonloopAt_congr heH).mpr hnlG
    have hcard : H.nonloopIncidenceCount v.1 =
        (Finset.univ.filter fun e : E(G) ↦ G.IsNonloopAt e.1 v.1 ∧ c e = 1).card := by
      rw [Graph.nonloopIncidenceCount_def, hnl_eq,
        Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have hbnd : multigraphBoundary G c v =
        ((Finset.univ.filter fun e : E(G) ↦ G.IsNonloopAt e.1 v.1 ∧ c e = 1).card : ZMod 2) := by
      change (∑ e : E(G), if G.IsNonloopAt e.1 v.1 then c e else 0) = _
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases zmodTwo_eq_zero_or_one (c e) with h0 | h1
      · simp [h0]
      · by_cases hnl : G.IsNonloopAt e.1 v.1 <;> simp [hnl, h1]
    rw [hcard, hbnd]
  constructor
  · intro hall x hx
    rw [Graph.vertexSet_restrict] at hx
    exact (hdeg_even ⟨x, hx⟩).mp (hall ⟨x, hx⟩)
  · intro hall v
    exact (hdeg_even v).mpr (hall v.1 (by simp [H]))

/-- Evaluating `multigraphBoundary G` at a single edge indicator `Pi.single e 1`. -/
private lemma multigraphBoundary_single (G : Graph α β) [Finite E(G)] [DecidableEq α]
    [DecidableEq E(G)] {e : E(G)} {u w : α} (hlink : G.IsLink e.1 u w) (v : V(G)) :
    multigraphBoundary G (Pi.single e 1) v =
      (if v.1 = u then (1 : ZMod 2) else 0) + (if v.1 = w then 1 else 0) := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hbnd : multigraphBoundary G (Pi.single e 1) v =
      if G.IsNonloopAt e.1 v.1 then (1 : ZMod 2) else 0 := by
    rw [multigraphBoundary_apply]
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe
      rw [Pi.single_eq_of_ne hfe]
      split_ifs <;> rfl
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  rw [hbnd]
  by_cases huw : u = w
  · subst huw
    have hloop : G.IsLoopAt e.1 u := Graph.isLink_self_iff.mp hlink
    by_cases hvu : v.1 = u
    · simp [hvu, hloop.not_isNonloopAt u, CharTwo.add_self_eq_zero (1 : ZMod 2)]
    · simp [hvu, hloop.not_isNonloopAt v.1]
  · by_cases hvu : v.1 = u
    · have hnl : G.IsNonloopAt e.1 u := ⟨w, Ne.symm huw, hlink⟩
      simp [hvu, huw, hnl]
    · by_cases hvw : v.1 = w
      · have hnl : G.IsNonloopAt e.1 w := ⟨u, huw, hlink.symm⟩
        have hwu : w ≠ u := Ne.symm huw
        simp [hvw, hwu, hnl]
      · have hnot_inc : ¬ G.Inc e.1 v.1 := fun hinc ↦
          (hinc.eq_or_eq_of_isLink hlink).elim hvu hvw
        have hnot_nl : ¬ G.IsNonloopAt e.1 v.1 := fun hnl ↦ hnot_inc hnl.inc
        simp [hnot_nl, hvu, hvw]

/-- Edge-parity indicator chain of a multigraph walk `p : G.Walk u w`. -/
noncomputable def multigraphWalkChain {G : Graph α β} :
    ∀ {u w : α}, G.Walk u w → (E(G) → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons e _ q => by
      classical
      exact (fun f : E(G) ↦ if f.1 = e then (1 : ZMod 2) else 0) + multigraphWalkChain q

private lemma multigraphWalkChain_cons {G : Graph α β} [DecidableEq β]
    {u y w : α} (e : β) (h : G.IsLink e u y) (q : G.Walk y w) :
    multigraphWalkChain (Graph.Walk.cons e h q) =
      (fun f : E(G) ↦ if f.1 = e then (1 : ZMod 2) else 0) + multigraphWalkChain q := by
  ext f
  simp only [multigraphWalkChain, Pi.add_apply]
  split_ifs <;> rfl

private lemma multigraphWalkChain_apply_eq_count {G : Graph α β} [DecidableEq β] :
    ∀ {u w : α} (p : G.Walk u w) (e : E(G)),
      multigraphWalkChain p e = ((p.edges.count e.1 : ℕ) : ZMod 2)
  | _, _, .nil, _ => by simp [multigraphWalkChain]
  | _, _, .cons f h q, e => by
      simp only [multigraphWalkChain_cons f h q, Pi.add_apply,
        multigraphWalkChain_apply_eq_count q e, Graph.Walk.edges_cons, List.count_cons,
        Nat.cast_add]
      by_cases hfe : e.1 = f
      · subst hfe; simp [add_comm]
      · have hfe' : f ≠ e.1 := Ne.symm hfe
        simp [hfe, hfe']

private lemma multigraphBoundary_walkChain {G : Graph α β} [Finite E(G)] [DecidableEq α] :
    ∀ {u w : α} (p : G.Walk u w) (v : V(G)),
      multigraphBoundary G (multigraphWalkChain p) v =
        (if v.1 = u then (1 : ZMod 2) else 0) + (if v.1 = w then 1 else 0)
  | u, _, .nil, v => by
      simp only [multigraphWalkChain, map_zero, Pi.zero_apply]
      by_cases hvu : v.1 = u
      · simp [hvu, CharTwo.add_self_eq_zero (1 : ZMod 2)]
      · simp [hvu]
  | u, w, .cons (y := y) e h q, v => by
      classical
      have hsingle_eq :
          (fun f : E(G) ↦ if f.1 = e then (1 : ZMod 2) else 0) =
          Pi.single ⟨e, h.edge_mem⟩ 1 := by
        ext f
        by_cases hfe : f.1 = e
        · have hf : f = ⟨e, h.edge_mem⟩ := Subtype.ext hfe
          subst hf; simp
        · have hf : f ≠ ⟨e, h.edge_mem⟩ := fun heq ↦ hfe (congrArg Subtype.val heq)
          simp [hfe, Pi.single_eq_of_ne hf]
      rw [multigraphWalkChain_cons e h q, hsingle_eq, map_add, Pi.add_apply,
        multigraphBoundary_single G h v, multigraphBoundary_walkChain q v]
      by_cases hvy : v.1 = y
      · simp only [hvy, ↓reduceIte]
        rw [add_assoc (if y = u then (1 : ZMod 2) else 0) 1 _,
          ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
      · simp [hvy]

/-- For any closed walk `p : G.Walk u u`, its edge-parity chain belongs to
`multigraphCycleSpace G`. -/
theorem multigraphWalkChain_mem_cycleSpace {G : Graph α β} [Finite E(G)] {u : α}
    (p : G.Walk u u) : multigraphWalkChain p ∈ multigraphCycleSpace G := by
  classical
  rw [mem_multigraphCycleSpace_iff]
  ext v
  rw [multigraphBoundary_walkChain p v, Pi.zero_apply, CharTwo.add_self_eq_zero]

/-- Canonical element of `multigraphCycleSpace G` associated to a closed walk `p : G.Walk u u`. -/
noncomputable def multigraphClosedWalkCycle {G : Graph α β} [Finite E(G)] {u : α}
    (p : G.Walk u u) : multigraphCycleSpace G :=
  ⟨multigraphWalkChain p, multigraphWalkChain_mem_cycleSpace p⟩

/-- On a trail `p`, `multigraphWalkChain p e = 1` if `e.1 ∈ p.edges` and `0` otherwise. -/
theorem multigraphWalkChain_apply_of_isTrail {G : Graph α β} [DecidableEq β]
    {u w : α} {p : G.Walk u w} (hp : p.IsTrail) (e : E(G)) :
    multigraphWalkChain p e = if e.1 ∈ p.edges then 1 else 0 := by
  rw [multigraphWalkChain_apply_eq_count p e]
  have hnd : p.edges.Nodup := Graph.Walk.isTrail_def p |>.mp hp
  by_cases he : e.1 ∈ p.edges
  · rw [List.count_eq_one_of_mem hnd he]; simp [he]
  · rw [List.count_eq_zero_of_not_mem he]; simp [he]

/-- No nonzero element of `multigraphCycleSpace G` is supported inside a forest edge subset. -/
theorem eq_zero_of_mem_multigraphCycleSpace_of_isForest {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {F : Set β} (hF : (G.restrict F).IsForest) {c : multigraphCycleSpace G}
    (hsupp : ∀ e : E(G), c.1 e ≠ 0 → e.1 ∈ F) : c = 0 := by
  ext e
  by_contra hne
  let S := multigraphSupportSet c.1
  have hSF : S ⊆ F := fun f ⟨hfG, hfc⟩ ↦ hsupp ⟨f, hfG⟩ hfc
  have hEven : (G.restrict S).IsEven :=
    (mem_multigraphCycleSpace_iff_isEven_restrict G c.1).mp c.2
  have _ : Finite V(G.restrict S) := by rw [Graph.vertexSet_restrict]; infer_instance
  have _ : Finite E(G.restrict S) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
  have heS : e.1 ∈ E(G.restrict S) := by
    rw [Graph.edgeSet_restrict]
    exact ⟨e.2, e.2, hne⟩
  obtain ⟨u, _, p, hp⟩ := hEven.exists_isCycle_of_nonempty ⟨e.1, heS⟩
  have hle : G.restrict S ≤ G.restrict F := G.restrict_mono_right hSF
  exact Graph.isForest_def.mp hF (p.mapLe hle) ((Graph.Walk.isCycle_mapLe hle p).mpr hp)

/-- Two elements of `multigraphCycleSpace G` that agree on all co-forest edges `e.1 ∉ E(F)` for a
forest subgraph `F ≤ G` are equal. -/
theorem multigraphCycleSpace_ext_of_isForest {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Graph α β} (hle : F ≤ G) (hF : F.IsForest) {c₁ c₂ : multigraphCycleSpace G}
    (h : ∀ e : E(G), e.1 ∉ E(F) → c₁.1 e = c₂.1 e) : c₁ = c₂ := by
  have hF' : (G.restrict E(F)).IsForest := by
    refine Graph.isForest_def.mpr fun u p hp ↦ ?_
    have hpF : ∀ e, e ∈ p.edges → e ∈ E(F) := fun e he ↦
      ((Graph.edgeSet_restrict G E(F)) ▸ p.edges_subset_edgeSet he).2
    have hle' : F ≤ G.restrict E(F) := by
      refine ⟨hle.vertexSet_mono, fun e x y he ↦ ?_⟩
      rw [Graph.restrict_isLink]
      exact ⟨he.edge_mem, he.mono hle⟩
    exact Graph.isForest_def.mp hF (p.transfer hle' hpF)
      ((Graph.Walk.isCycle_transfer hle' p hpF).mpr hp)
  have hdiff : c₁ - c₂ = 0 := by
    refine eq_zero_of_mem_multigraphCycleSpace_of_isForest hF' fun e hne ↦ ?_
    by_contra heF
    exact hne (by simp [h e heF])
  exact sub_eq_zero.mp hdiff

/-- **Fundamental cycle of a chord** `e : ↥(E(G) \ E(F))` with respect to a spanning forest `F` of
`G`: the unique cycle in `F + e` formed by `e` together with the unique path in `F` between its
endpoints (or the loop `e` alone when `e` is a loop). -/
noncomputable def multigraphFundamentalCycle {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) (e : ↥(E(G) \ E(F))) :
    multigraphCycleSpace G := by
  classical
  have hex := G.exists_isLink_of_mem_edgeSet e.2.1
  let u := hex.choose
  let w := hex.choose_spec.choose
  have hlink : G.IsLink e.1 u w := hex.choose_spec.choose_spec
  have hreachF : F.Reachable w u := hSF.reachable_iff.mpr hlink.symm.reachable
  let p : F.Walk w u := hreachF.exists_isPath.choose
  exact multigraphClosedWalkCycle (Graph.Walk.cons e.1 hlink (p.mapLe hSF.le))

/-- Fundamental cycles have unit coordinates on chords `E(G) \ E(F)`:
`(multigraphFundamentalCycle hSF e).1 f = 1` for `f = e` and `0` for all other chords `f ≠ e`. -/
@[simp]
theorem multigraphFundamentalCycle_apply_chord {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) (e f : ↥(E(G) \ E(F)))
    [DecidableEq ↥(E(G) \ E(F))] :
    (multigraphFundamentalCycle hSF e).1 ⟨f.1, f.2.1⟩ =
      if f = e then 1 else 0 := by
  classical
  unfold multigraphFundamentalCycle
  set hex := G.exists_isLink_of_mem_edgeSet e.2.1
  set u := hex.choose
  set w := hex.choose_spec.choose
  set hlink : G.IsLink e.1 u w := hex.choose_spec.choose_spec
  set hreachF : F.Reachable w u := hSF.reachable_iff.mpr hlink.symm.reachable
  set p : F.Walk w u := hreachF.exists_isPath.choose
  have hp_path : p.IsPath := hreachF.exists_isPath.choose_spec
  have hf_not_p : f.1 ∉ p.edges := fun hmem ↦ f.2.2 (p.edges_subset_edgeSet hmem)
  change multigraphWalkChain (Graph.Walk.cons e.1 hlink (p.mapLe hSF.le)) ⟨f.1, f.2.1⟩ = _
  rw [multigraphWalkChain_cons e.1 hlink (p.mapLe hSF.le), Pi.add_apply,
    multigraphWalkChain_apply_of_isTrail ((hp_path.mapLe hSF.le).isTrail),
    Graph.Walk.edges_mapLe_eq_edges]
  by_cases hfe : f = e
  · subst hfe
    simp [hf_not_p]
  · have hval : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
    simp [hf_not_p, hfe, hval]

/-- Every fundamental cycle with respect to a spanning forest is nonzero. -/
theorem multigraphFundamentalCycle_ne_zero {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) (e : ↥(E(G) \ E(F))) :
    multigraphFundamentalCycle hSF e ≠ 0 := by
  classical
  intro h0
  have h1 := multigraphFundamentalCycle_apply_chord hSF e e
  rw [h0] at h1
  simp at h1

/-- Distinct chords produce distinct fundamental cycles. -/
theorem multigraphFundamentalCycle_injective {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) :
    Injective (multigraphFundamentalCycle hSF) := by
  classical
  intro e₁ e₂ hEq
  by_contra hne
  have h1 := congrFun (congrArg Subtype.val hEq) ⟨e₁.1, e₁.2.1⟩
  rw [multigraphFundamentalCycle_apply_chord hSF e₁ e₁,
    multigraphFundamentalCycle_apply_chord hSF e₂ e₁] at h1
  simp [hne] at h1

/-- Linear independence of the fundamental cycles indexed by `↥(E(G) \ E(F))`. -/
theorem linearIndependent_multigraphFundamentalCycle {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) :
    LinearIndependent (ZMod 2) (multigraphFundamentalCycle hSF) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum e he
  have hval := congrFun (congrArg Subtype.val hsum) ⟨e.1, e.2.1⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, multigraphFundamentalCycle_apply_chord, Submodule.coe_zero, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single e] at hval
  · simpa using hval
  · intro f _ hfe
    simp [Ne.symm hfe]
  · intro hnot; exact absurd he hnot

/-- The fundamental cycles indexed by `↥(E(G) \ E(F))` span `multigraphCycleSpace G`. -/
theorem span_multigraphFundamentalCycle_eq_top {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) :
    Submodule.span (ZMod 2) (range (multigraphFundamentalCycle hSF)) = ⊤ := by
  classical
  let _ : Fintype ↥(E(G) \ E(F)) := Fintype.ofFinite _
  rw [eq_top_iff]
  intro c _
  have hceq : c = ∑ e : ↥(E(G) \ E(F)), c.1 ⟨e.1, e.2.1⟩ • multigraphFundamentalCycle hSF e := by
    refine multigraphCycleSpace_ext_of_isForest hSF.le hSF.isForest fun d hdF ↦ ?_
    let d' : ↥(E(G) \ E(F)) := ⟨d.1, d.2, hdF⟩
    change c.1 ⟨d'.1, d'.2.1⟩ =
      (∑ e : ↥(E(G) \ E(F)),
        c.1 ⟨e.1, e.2.1⟩ • multigraphFundamentalCycle hSF e).1 ⟨d'.1, d'.2.1⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, multigraphFundamentalCycle_apply_chord]
    rw [Finset.sum_eq_single d']
    · simp
    · intro e _ hed; simp [Ne.symm hed]
    · intro hnot; exact absurd (Finset.mem_univ d') hnot
  rw [hceq]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self e))

/-- **Spanning-forest fundamental cycle basis** (`Module.Basis`) of `multigraphCycleSpace G`,
indexed by the co-forest chords `↥(E(G) \ E(F))`. -/
noncomputable def multigraphFundamentalBasis {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) :
    Module.Basis ↥(E(G) \ E(F)) (ZMod 2) (multigraphCycleSpace G) :=
  Module.Basis.mk (linearIndependent_multigraphFundamentalCycle hSF)
    (span_multigraphFundamentalCycle_eq_top hSF).ge

@[simp]
theorem multigraphFundamentalBasis_apply {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) (e : ↥(E(G) \ E(F))) :
    multigraphFundamentalBasis hSF e = multigraphFundamentalCycle hSF e :=
  Module.Basis.mk_apply _ _ e

/-- **Dimension (Betti Number) of the Multigraph Cycle Space**: for any finite multigraph `G`,
`Module.finrank (ZMod 2) (multigraphCycleSpace G) = G.cyclomaticNumber`. -/
theorem finrank_multigraphCycleSpace (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Module.finrank (ZMod 2) (multigraphCycleSpace G) = G.cyclomaticNumber := by
  obtain ⟨F, hSF⟩ := G.exists_isSpanningForest
  rw [Module.finrank_eq_nat_card_basis (multigraphFundamentalBasis hSF),
    Nat.card_coe_set_eq, hSF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]

/-- Additive Betti identity avoiding truncated subtraction:
`E(G).ncard + G.componentCount = V(G).ncard + Module.finrank (ZMod 2) (multigraphCycleSpace G)`. -/
theorem ncard_edgeSet_add_componentCount_eq_ncard_vertexSet_add_finrank
    (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    E(G).ncard + G.componentCount =
      V(G).ncard + Module.finrank (ZMod 2) (multigraphCycleSpace G) := by
  rw [finrank_multigraphCycleSpace, G.ncard_vertexSet_add_cyclomaticNumber]

/-- **Veblen's Cycle Generation of `multigraphCycleSpace G`**: every element of
`multigraphCycleSpace G` is a sum of edge-disjoint simple cycles of `G`. -/
theorem mem_multigraphCycleSpace_iff_exists_cycle_sum (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (c : E(G) → ZMod 2) :
    c ∈ multigraphCycleSpace G ↔
      ∃ (m : ℕ) (u : Fin m → α) (p : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (p i).IsCycle) ∧
        Pairwise (fun i j ↦ Disjoint {e | e ∈ (p i).edges} {e | e ∈ (p j).edges}) ∧
        c = ∑ i : Fin m, multigraphWalkChain (p i) := by
  classical
  constructor
  · intro hc
    have hEven : (G.restrict (multigraphSupportSet c)).IsEven :=
      (mem_multigraphCycleSpace_iff_isEven_restrict G c).mp hc
    let H := G.restrict (multigraphSupportSet c)
    have _ : Finite V(H) := by rw [Graph.vertexSet_restrict]; infer_instance
    have _ : Finite E(H) := (Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono
    obtain ⟨m, C, hdisj, hcov, hcyc⟩ := H.isEven_iff_exists_cycle_decomposition.mp hEven
    choose u _ p hp hpeq using hcyc
    refine ⟨m, u, fun i ↦ (p i).mapLe Graph.restrict_le,
      fun i ↦ (Graph.Walk.isCycle_mapLe Graph.restrict_le (p i)).mpr (hp i), ?_, ?_⟩
    · intro i j hij
      simp only [Graph.Walk.edges_mapLe_eq_edges, hpeq]
      exact hdisj hij
    · ext e
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin m,
          multigraphWalkChain ((p i).mapLe Graph.restrict_le) e =
            if e.1 ∈ C i then (1 : ZMod 2) else 0 := fun i ↦ by
        rw [multigraphWalkChain_apply_of_isTrail
          (((Graph.Walk.isCycle_mapLe Graph.restrict_le (p i)).mpr (hp i)).isTrail),
          Graph.Walk.edges_mapLe_eq_edges]
        have hmem : e.1 ∈ (p i).edges ↔ e.1 ∈ C i := by
          simpa only [mem_ofPred_eq] using Set.ext_iff.mp (hpeq i) e.1
        simp [hmem]
      simp_rw [hterm]
      by_cases hec : c e = 0
      · have hnot : ∀ i : Fin m, e.1 ∉ C i := fun i hi ↦ by
          have heH : e.1 ∈ E(H) := hcov ▸ mem_iUnion.mpr ⟨i, hi⟩
          rw [Graph.edgeSet_restrict] at heH
          exact heH.2.2 hec
        simp [hec, hnot]
      · have hc1 : c e = 1 := (zmodTwo_ne_zero_iff_eq_one _).mp hec
        have heH : e.1 ∈ E(H) := by
          rw [Graph.edgeSet_restrict]
          exact ⟨e.2, e.2, hec⟩
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov.symm ▸ heH)
        rw [Finset.sum_eq_single i₀]
        · simp [hc1, hi₀]
        · intro j _ hji
          have hnotj : e.1 ∉ C j := disjoint_left.mp (hdisj hji.symm) hi₀
          simp [hnotj]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rintro ⟨m, u, p, _, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ multigraphWalkChain_mem_cycleSpace (p i)

end MultigraphCycleSpace

/-! ### 2. Edge Charge, `k`-Bases, Generating-Set Extraction, and Basis Numbers -/

section ChargeAndBasisNumber

variable {α β : Type*}

theorem exists_finset_basis_subset {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] {S : Finset M} (hspan : Submodule.span K (S : Set M) = ⊤) :
    ∃ B : Finset M, B ⊆ S ∧ LinearIndependent K ((↑) : B → M) ∧
      Submodule.span K (B : Set M) = ⊤ ∧ B.card = Module.finrank K M := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (S : Set M)
  have hb_fin : b.Finite := S.finite_toSet.subset hb_sub
  let B : Finset M := hb_fin.toFinset
  have hB_coe : (B : Set M) = b := hb_fin.coe_toFinset
  have hB_sub : B ⊆ S := Finset.coe_subset.mp (hB_coe ▸ hb_sub)
  have hB_span : Submodule.span K (B : Set M) = ⊤ := by rw [hB_coe, hb_span, hspan]
  let eqv : ↥B ≃ ↥b :=
    { toFun := fun x ↦ ⟨x.1, hb_fin.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hb_fin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB_li : LinearIndependent K ((↑) : B → M) := hb_li.comp eqv eqv.injective
  let bas : Module.Basis B K M := Module.Basis.mk hB_li (by rw [Subtype.range_coe, hB_span])
  exact ⟨B, hB_sub, hB_li, hB_span, by rw [Module.finrank_eq_card_basis bas, Fintype.card_coe]⟩

theorem span_image_linearEquiv_eq_top {K M N : Type*} [Semiring K]
    [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
    (L : M ≃ₗ[K] N) (s : Set M) :
    Submodule.span K (L '' s) = ⊤ ↔ Submodule.span K s = ⊤ := by
  change Submodule.span K ((L : M →ₗ[K] N) '' s) = ⊤ ↔ _
  rw [← Submodule.map_span]
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    have hx : L x ∈ Submodule.map (L : M →ₗ[K] N) (Submodule.span K s) := h ▸ trivial
    rcases Submodule.mem_map.mp hx with ⟨x', hx', hEq⟩
    rwa [← L.injective hEq]
  · intro h
    rw [h, eq_top_iff]
    intro y _
    exact Submodule.mem_map.mpr ⟨L.symm y, trivial, L.apply_symm_apply y⟩

theorem finset_isBasis_tfae {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (B : Finset M) :
    List.TFAE
      [LinearIndependent K ((↑) : B → M) ∧ Submodule.span K (B : Set M) = ⊤,
       Submodule.span K (B : Set M) = ⊤ ∧
         ∀ B' : Finset M, B' ⊂ B → Submodule.span K (B' : Set M) ≠ ⊤,
       Submodule.span K (B : Set M) = ⊤ ∧ B.card = Module.finrank K M,
       LinearIndependent K ((↑) : B → M) ∧ B.card = Module.finrank K M] := by
  classical
  tfae_have 1 → 3 := fun ⟨hli, hsp⟩ ↦ by
    let bas : Module.Basis B K M := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
    exact ⟨hsp, by rw [Module.finrank_eq_card_basis bas, Fintype.card_coe]⟩
  tfae_have 3 → 1 := fun ⟨hsp, hcard⟩ ↦
    ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (R := K) (b := ((↑) : B → M))
      (by rw [Subtype.range_coe, hsp]) (by rw [Fintype.card_coe, hcard]), hsp⟩
  tfae_have 3 → 4 := fun h ↦ ⟨((tfae_3_to_1) h).1, h.2⟩
  tfae_have 4 → 1 := fun ⟨hli, hcard⟩ ↦ by
    have htop := Submodule.eq_top_of_finrank_eq (S := Submodule.span K (Set.range ((↑) : B → M)))
      (by rw [finrank_span_eq_card hli, Fintype.card_coe, hcard])
    rw [Subtype.range_coe] at htop
    exact ⟨hli, htop⟩
  tfae_have 3 → 2 := fun ⟨hsp, hcard⟩ ↦ ⟨hsp, fun B' hss hsp' ↦ by
    obtain ⟨B₀, hB₀_sub, _, _, hB₀_card⟩ := exists_finset_basis_subset hsp'
    have := (Finset.card_le_card hB₀_sub).trans_lt (Finset.card_lt_card hss)
    omega⟩
  tfae_have 2 → 3 := fun ⟨hsp, hmin⟩ ↦ by
    obtain ⟨B₀, hB₀_sub, _, hB₀_sp, hB₀_card⟩ := exists_finset_basis_subset hsp
    exact if hEq : B₀ = B then ⟨hsp, hEq ▸ hB₀_card⟩
      else (hmin B₀ (Finset.ssubset_iff_subset_ne.mpr ⟨hB₀_sub, hEq⟩) hB₀_sp).elim
  tfae_finish

/-- **Multigraph edge charge** `multigraphCharge B e`: number of members of `B` containing `e`. -/
noncomputable def multigraphCharge {G : Graph α β} [Finite E(G)]
    (B : Finset (multigraphCycleSpace G)) (e : E(G)) : ℕ := by
  classical exact (B.filter fun c ↦ c.1 e ≠ 0).card

theorem multigraphCharge_def {G : Graph α β} [Finite E(G)]
    (B : Finset (multigraphCycleSpace G)) (e : E(G))
    [DecidablePred fun c : multigraphCycleSpace G ↦ c.1 e ≠ 0] :
    multigraphCharge B e = (B.filter fun c ↦ c.1 e ≠ 0).card := by
  simp only [multigraphCharge]
  congr 1
  ext c
  simp

theorem multigraphCharge_mono {G : Graph α β} [Finite E(G)]
    {B₁ B₂ : Finset (multigraphCycleSpace G)} (h : B₁ ⊆ B₂) (e : E(G)) :
    multigraphCharge B₁ e ≤ multigraphCharge B₂ e := by
  classical exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A finite collection `B : Finset (multigraphCycleSpace G)` is a **cycle basis** of `G` if it is
linearly independent over `ZMod 2` and spans `multigraphCycleSpace G`. -/
def IsMultigraphCycleBasis (G : Graph α β) [Finite E(G)]
    (B : Finset (multigraphCycleSpace G)) : Prop :=
  LinearIndependent (ZMod 2) ((↑) : B → multigraphCycleSpace G) ∧
    Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace G)) = ⊤

theorem isMultigraphCycleBasis_iff_minimal_span (G : Graph α β) [Finite E(G)]
    (B : Finset (multigraphCycleSpace G)) :
    IsMultigraphCycleBasis G B ↔
      Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace G)) = ⊤ ∧
        ∀ B' : Finset (multigraphCycleSpace G), B' ⊂ B →
          Submodule.span (ZMod 2) (B' : Set (multigraphCycleSpace G)) ≠ ⊤ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  unfold IsMultigraphCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 2

theorem isMultigraphCycleBasis_iff_span_and_card (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (B : Finset (multigraphCycleSpace G)) :
    IsMultigraphCycleBasis G B ↔
      Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace G)) = ⊤ ∧
        B.card = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [← finrank_multigraphCycleSpace G]
  unfold IsMultigraphCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 3

theorem isMultigraphCycleBasis_iff_linearIndependent_and_card (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (B : Finset (multigraphCycleSpace G)) :
    IsMultigraphCycleBasis G B ↔
      LinearIndependent (ZMod 2) ((↑) : B → multigraphCycleSpace G) ∧
        B.card = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [← finrank_multigraphCycleSpace G]
  unfold IsMultigraphCycleBasis
  exact (finset_isBasis_tfae (K := ZMod 2) B).out 1 4

theorem IsMultigraphCycleBasis.card_eq {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {B : Finset (multigraphCycleSpace G)} (hB : IsMultigraphCycleBasis G B) :
    B.card = G.cyclomaticNumber :=
  ((isMultigraphCycleBasis_iff_span_and_card G B).mp hB).2

theorem IsMultigraphCycleBasis.notMem_zero {G : Graph α β} [Finite E(G)]
    {B : Finset (multigraphCycleSpace G)} (hB : IsMultigraphCycleBasis G B) :
    (0 : multigraphCycleSpace G) ∉ B :=
  fun h0 ↦ hB.1.ne_zero ⟨0, h0⟩ rfl

/-- A finite collection `B : Finset (multigraphCycleSpace G)` is a **`k`-basis** of `G` if it is a
cycle basis of `G` and every edge `e : E(G)` has charge at most `k`. -/
def IsMultigraphKBasis (G : Graph α β) [Finite E(G)] (k : ℕ)
    (B : Finset (multigraphCycleSpace G)) : Prop :=
  IsMultigraphCycleBasis G B ∧ ∀ e : E(G), multigraphCharge B e ≤ k

theorem IsMultigraphKBasis.mono {G : Graph α β} [Finite E(G)] {k₁ k₂ : ℕ}
    {B : Finset (multigraphCycleSpace G)} (h : IsMultigraphKBasis G k₁ B) (hle : k₁ ≤ k₂) :
    IsMultigraphKBasis G k₂ B :=
  ⟨h.1, fun e ↦ (h.2 e).trans hle⟩

/-- **Generating-set extraction for multigraphs**: any finite generating set with max charge `≤ k`
contains a `k`-basis subset. -/
theorem exists_isMultigraphKBasis_subset {G : Graph α β} [Finite E(G)]
    {S : Finset (multigraphCycleSpace G)} {k : ℕ}
    (hspan : Submodule.span (ZMod 2) (S : Set (multigraphCycleSpace G)) = ⊤)
    (hch : ∀ e : E(G), multigraphCharge S e ≤ k) :
    ∃ B : Finset (multigraphCycleSpace G), B ⊆ S ∧ IsMultigraphKBasis G k B := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨B, hBS, hli, hsp, _⟩ := exists_finset_basis_subset (K := ZMod 2) hspan
  exact ⟨B, hBS, ⟨hli, hsp⟩, fun e ↦ (multigraphCharge_mono hBS e).trans (hch e)⟩

/-- Spanning-forest fundamental cycle `Finset` basis of a finite multigraph `G`. -/
noncomputable def multigraphFundamentalCycleFinset {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) : Finset (multigraphCycleSpace G) := by
  classical
  let _ : Fintype ↥(E(G) \ E(F)) := Fintype.ofFinite _
  exact Finset.univ.image (multigraphFundamentalCycle hSF)

theorem isMultigraphCycleBasis_fundamentalCycleFinset {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) :
    IsMultigraphCycleBasis G (multigraphFundamentalCycleFinset hSF) := by
  classical
  let _ : Fintype ↥(E(G) \ E(F)) := Fintype.ofFinite _
  rw [isMultigraphCycleBasis_iff_span_and_card]
  have hcoe : (multigraphFundamentalCycleFinset hSF : Set (multigraphCycleSpace G)) =
      range (multigraphFundamentalCycle hSF) := by simp [multigraphFundamentalCycleFinset]
  refine ⟨by rw [hcoe]; exact span_multigraphFundamentalCycle_eq_top hSF, ?_⟩
  simp only [multigraphFundamentalCycleFinset]
  rw [Finset.card_image_of_injective _ (multigraphFundamentalCycle_injective hSF),
    Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    hSF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]

theorem mem_multigraphFundamentalCycleFinset_iff {G : Graph α β} [Finite E(G)]
    {F : Graph α β} (hSF : F.IsSpanningForest G) (d : multigraphCycleSpace G) :
    d ∈ multigraphFundamentalCycleFinset hSF ↔
      ∃ e : ↥(E(G) \ E(F)), multigraphFundamentalCycle hSF e = d := by
  classical
  unfold multigraphFundamentalCycleFinset
  simp

theorem exists_isMultigraphKBasis_cyclomaticNumber (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ∃ B : Finset (multigraphCycleSpace G), IsMultigraphKBasis G G.cyclomaticNumber B := by
  obtain ⟨F, hSF⟩ := G.exists_isSpanningForest
  have hB := isMultigraphCycleBasis_fundamentalCycleFinset hSF
  exact ⟨_, hB, fun _ ↦ (Finset.card_filter_le _ _).trans hB.card_eq.le⟩

/-- The **basis number** `multigraphBasisNumber G` of a finite multigraph `G`. -/
noncomputable def multigraphBasisNumber (G : Graph α β) [Finite E(G)] : ℕ :=
  sInf {k : ℕ | ∃ B : Finset (multigraphCycleSpace G), IsMultigraphKBasis G k B}

theorem multigraphBasisNumber_def (G : Graph α β) [Finite E(G)] :
    multigraphBasisNumber G =
      sInf {k : ℕ | ∃ B : Finset (multigraphCycleSpace G), IsMultigraphKBasis G k B} := rfl

theorem exists_isMultigraphKBasis_multigraphBasisNumber (G : Graph α β) [Finite V(G)]
    [Finite E(G)] :
    ∃ B : Finset (multigraphCycleSpace G),
      IsMultigraphKBasis G (multigraphBasisNumber G) B := by
  have hne : {k : ℕ | ∃ B, IsMultigraphKBasis G k B}.Nonempty :=
    ⟨G.cyclomaticNumber, exists_isMultigraphKBasis_cyclomaticNumber G⟩
  exact Nat.sInf_mem hne

theorem multigraphBasisNumber_le_of_isMultigraphKBasis {G : Graph α β} [Finite E(G)]
    {k : ℕ} {B : Finset (multigraphCycleSpace G)} (hB : IsMultigraphKBasis G k B) :
    multigraphBasisNumber G ≤ k :=
  Nat.sInf_le ⟨B, hB⟩

@[simp]
theorem multigraphBasisNumber_le_iff_exists_kBasis {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {k : ℕ} :
    multigraphBasisNumber G ≤ k ↔
      ∃ B : Finset (multigraphCycleSpace G), IsMultigraphKBasis G k B :=
  ⟨fun hle ↦ let ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G; ⟨B, hB.mono hle⟩,
    fun ⟨_, hB⟩ ↦ multigraphBasisNumber_le_of_isMultigraphKBasis hB⟩

theorem multigraphBasisNumber_eq_zero_iff_isForest {G : Graph α β} [Finite V(G)] [Finite E(G)] :
    multigraphBasisNumber G = 0 ↔ G.IsForest := by
  rw [← Nat.le_zero, multigraphBasisNumber_le_iff_exists_kBasis]
  constructor
  · rintro ⟨B, hB, hch⟩
    have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hcB ↦ by
      have hc0 : c = 0 := by
        ext e
        have h0 : multigraphCharge B e = 0 := Nat.eq_zero_of_le_zero (hch e)
        rw [multigraphCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        by_contra hne; exact h0 hcB hne
      exact hB.notMem_zero (hc0 ▸ hcB)
    exact G.cyclomaticNumber_eq_zero_iff_isForest.mp
      (by have := hB.card_eq; rwa [hB_empty, Finset.card_empty, eq_comm] at this)
  · intro hF
    refine ⟨∅, (isMultigraphCycleBasis_iff_linearIndependent_and_card G ∅).mpr
      ⟨linearIndependent_empty_type, by simp [G.cyclomaticNumber_eq_zero_iff_isForest.mpr hF]⟩,
      fun _ ↦ by simp [multigraphCharge]⟩

end ChargeAndBasisNumber

end Papers.arxiv_2412_18595
