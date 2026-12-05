module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.ForestMCMGrowB

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: Non-Trivial Merge Core Infrastructure

Proves invariant preservation, approximate dual feasibility, and the `lem:rounding2` non-trivial
merge condition for repaired Algorithm 4 (`stepNonTrivialMerge`, `main.tex:674-765`) of
Jiang–Zhang (`arXiv:2410.21727`), covering:
* the no-matching merge lemma (`main.tex:680-687`) and **Lemma `lem:mergenomatch`**
  (`main.tex:689-695`),
* the positive-matching merge lemma (`main.tex:744-757`) and **Lemma `lem:merging_adf`**
  (`main.tex:759-765`), and
* the rounding merge bound `x(u, v) ≤ (1 - x_after(u)) (1 - x_after(v))` (`main.tex:881-915`).

## Main definitions

* `Papers.arxiv_2410_21727.MergeBaseSpec`: unified pre-merge invariant interface shared across
  all four branches of `stepNonTrivialMerge` (both with and without `makeSafeIfUnsafe`).

## Main results

* `Papers.arxiv_2410_21727.nonTrivialMerge_core`: shared invariant-preservation kernel for all
  four branches of repaired Algorithm 4.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMMergeCore

variable {V : Type*}

/-! ### Graph & Representative Helpers for Non-Trivial Merging -/

theorem isIsolatedEdge_append_merge {L : List (Sym2 V)} {u v : V}
    (hu_act : u ∈ activeVerts L) (hv_act : v ∈ activeVerts L)
    (hu_ni : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀)
    (hv_ni : ¬ ∃ e₀, v ∈ e₀ ∧ IsIsolatedEdge L e₀)
    (hnotL : s(u, v) ∉ L) (e : Sym2 V) :
    IsIsolatedEdge (L ++ [s(u, v)]) e ↔ IsIsolatedEdge L e := by
  constructor
  · intro hi
    rcases List.mem_append.mp hi.mem with heL | heS
    · exact ⟨heL, fun e' he' hne w hwe ↦
        hi.disjoint_other e' (List.mem_append_left _ he') hne w hwe⟩
    · exfalso
      rw [List.mem_singleton.mp heS] at hi
      obtain ⟨e₀, he₀, hue₀⟩ := mem_activeVerts_iff.mp hu_act
      have hne : e₀ ≠ s(u, v) := fun h ↦ hnotL (h ▸ he₀)
      exact hi.disjoint_other e₀ (List.mem_append_left _ he₀) hne u (by simp) hue₀
  · intro hi
    have hu_not : u ∉ e := fun hue ↦ hu_ni ⟨e, hue, hi⟩
    have hv_not : v ∉ e := fun hve ↦ hv_ni ⟨e, hve, hi⟩
    refine ⟨List.mem_append_left _ hi.mem, fun e' he' hne w hwe hwe' ↦ ?_⟩
    rcases List.mem_append.mp he' with he'L | he'S
    · exact hi.disjoint_other e' he'L hne w hwe hwe'
    · rw [List.mem_singleton.mp he'S, Sym2.mem_iff] at hwe'
      rcases hwe' with rfl | rfl
      · exact hu_not hwe
      · exact hv_not hwe

theorem reachable_append_merge {L : List (Sym2 V)} {u v : V} (huv : u ≠ v) (x y : V) :
    (graphOfEdges (L ++ [s(u, v)])).Reachable x y ↔
      (graphOfEdges L).Reachable x y ∨
      ((graphOfEdges L).Reachable x u ∧ (graphOfEdges L).Reachable v y) ∨
      ((graphOfEdges L).Reachable x v ∧ (graphOfEdges L).Reachable u y) := by
  have hmono : ∀ {a b}, (graphOfEdges L).Reachable a b →
      (graphOfEdges (L ++ [s(u, v)])).Reachable a b :=
    SimpleGraph.Reachable.mono (graphOfEdges_mono fun e he ↦ List.mem_append_left _ he)
  have hadj_uv : (graphOfEdges (L ++ [s(u, v)])).Reachable u v :=
    (graphOfEdges_adj.mpr ⟨huv, by simp⟩).reachable
  constructor
  · intro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a c b hadj rest ih =>
      rw [graphOfEdges_adj] at hadj
      rcases List.mem_append.mp hadj.2 with hacL | hacS
      · have hac : (graphOfEdges L).Reachable a c :=
          (graphOfEdges_adj.mpr ⟨hadj.1, hacL⟩).reachable
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hac.trans h)
        · exact Or.inr (Or.inl ⟨hac.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hac.trans h1, h2⟩)
      · have hsym := List.mem_singleton.mp hacS
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono h
    · exact (hmono h1).trans (hadj_uv.trans (hmono h2))
    · exact (hmono h1).trans (hadj_uv.symm.trans (hmono h2))

/-! ### Unified Pre-Merge Interface `MergeBaseSpec` and Core Lemma -/

/-- Unified pre-merge state specification covering both direct `ForestMCMInvExcept` states
(Branches 1 and 2 of Algorithm 4) and post-`makeSafeIfUnsafe` states (Branches 3 and 4). -/
structure MergeBaseSpec [DecidableEq V] (S : Finset V) (L : List (Sym2 V))
    (st₂ st₃ : ForestMCMState V) : Prop where
  inv2 : ForestMCMInvExcept S L st₂
  edges_eq : st₃.edges = L
  α_eq : st₃.α = st₂.α
  vtype_eq : st₃.vtype = st₂.vtype
  parent_eq : st₃.parent = st₂.parent
  isRoot_eq : st₃.isRoot = st₂.isRoot
  isGrowing_eq : st₃.isGrowing = st₂.isGrowing
  reps_eq : st₃.nonTrivReps = st₂.nonTrivReps
  x_le : ∀ e, st₃.x e ≤ st₂.x e
  feasible : IsFractionalMatching L st₃.x
  x_grid : ∀ e, IsEighthGrid (st₃.x e)
  β_zero_notMem : ∀ e, e ∉ L → st₃.β e = 0
  iso_edge_x : ∀ e, IsIsolatedEdge L e → st₃.x e = 1 ∧ st₃.β e = 0 ∧ st₃.isGrowing e = false
  merging_edge_props : ∀ e ∈ L, st₃.isGrowing e = false → ¬ IsIsolatedEdge L e →
    ∃ x y, e = s(x, y) ∧
      (st₃.vtype x = .typeA ∨ st₃.vtype x = .typeB) ∧
      (st₃.vtype y = .typeA ∨ st₃.vtype y = .typeB) ∧
      (0 < st₃.x e → st₃.vtype x = .typeB ∧ st₃.vtype y = .typeB)
  typeA_no_pos_merging : ∀ w, st₃.vtype w = .typeA →
    ∀ e ∈ L, w ∈ e → st₃.isGrowing e = false → st₃.x e = 0
  childSum_eq : ∀ w, st₃.childSum w = st₂.childSum w
  unstable_spec : ∀ c p, st₃.parent c = some p → 4 / 8 ≤ st₃.x s(p, c) →
    st₃.vtype c = .leaf ∧ st₃.vtype p = .typeA ∧
    ((st₃.isRoot p = true ∧ st₃.x s(p, c) = 4 / 8 ∧
        ∃ c', c' ≠ c ∧ st₃.parent c' = some p ∧
          (∀ d, st₃.parent d = some p → d = c ∨ d = c') ∧
          ((st₃.vtype c' = .leaf ∧ st₃.x s(p, c') = 4 / 8) ∨
           ((st₃.vtype c' ≠ .leaf ∨ c' ∈ S) ∧ st₃.x s(p, c') = 3 / 8))) ∨
     (st₃.isRoot p = false ∧
        ((∀ d, st₃.parent d = some p → d = c) ∨
         3 / 8 ≤ st₃.childSum p - st₃.x s(p, c))))
  typeB_inv : ∀ w, st₃.vtype w = .typeB →
    2 / 8 ≤ st₃.α w ∧
    (∀ e ∈ L, w ∈ e → st₃.isGrowing e = true → st₃.x e ≤ 3 / 8) ∧
    ((∃ c, st₃.parent c = some w) → 5 / 8 ≤ st₃.α w)
  β_spec : ∀ e ∈ L, st₃.β e = 0 ∨
    (st₃.β e = 1 / 8 ∧ st₃.isGrowing e = false ∧ ¬ IsIsolatedEdge L e ∧ st₃.x e = 3 / 8 ∧
      ∃ x y, e = s(x, y) ∧ st₃.vtype x = .typeB ∧ st₃.vtype y = .typeB)
  β_disjoint : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → st₃.β e₁ = 1 / 8 → st₃.β e₂ = 1 / 8 →
    ∀ w, w ∈ e₁ → w ∉ e₂
  unsafe_spec : ∀ w, st₃.vtype w = .typeB →
    5 / 8 ≤ st₃.α w + 1 - incidentSum L st₃.x w ∨
    (st₃.α w = 2 / 8 ∧ incidentSum L st₃.x w = 6 / 8 ∧ ∃ e ∈ L, w ∈ e ∧ st₃.β e = 1 / 8)
  surplus : (∑ v ∈ activeVertsFinset L, st₃.α v) + (∑ e ∈ L.toFinset, st₃.β e) +
      ((isolatedEdgesFinset L).card : ℝ) + (2 / 8 : ℝ) * (st₃.nonTrivReps.card : ℝ) ≤
      fracCard L st₃.x

theorem MergeBaseSpec.refl [DecidableEq V] {S : Finset V} {L : List (Sym2 V)}
    {st : ForestMCMState V} (hinv : ForestMCMInvExcept S L st) :
    MergeBaseSpec S L st st where
  inv2 := hinv
  edges_eq := hinv.edges_eq
  α_eq := rfl
  vtype_eq := rfl
  parent_eq := rfl
  isRoot_eq := rfl
  isGrowing_eq := rfl
  reps_eq := rfl
  x_le := fun _ ↦ le_rfl
  feasible := hinv.feasible
  x_grid := hinv.x_grid
  β_zero_notMem := hinv.β_zero_notMem
  iso_edge_x := hinv.iso_edge_x
  merging_edge_props := hinv.merging_edge_props
  typeA_no_pos_merging := hinv.typeA_no_pos_merging
  childSum_eq := fun _ ↦ rfl
  unstable_spec := hinv.unstable_spec
  typeB_inv := hinv.typeB_inv
  β_spec := hinv.β_spec
  β_disjoint := hinv.β_disjoint
  unsafe_spec := hinv.unsafe_spec
  surplus := hinv.surplus

theorem MakeSafeSpec.toMergeBase [DecidableEq V] {S : Finset V} {z : V} {L : List (Sym2 V)}
    {st₂ st₃ : ForestMCMState V} (hinv : ForestMCMInvExcept S L st₂)
    (hms : MakeSafeSpec S z L st₂ st₃) :
    MergeBaseSpec S L st₂ st₃ where
  inv2 := hinv
  edges_eq := hms.edges_eq
  α_eq := hms.α_eq
  vtype_eq := hms.vtype_eq
  parent_eq := hms.parent_eq
  isRoot_eq := hms.isRoot_eq
  isGrowing_eq := hms.isGrowing_eq
  reps_eq := hms.reps_eq
  x_le := hms.x_le
  feasible := hms.feasible
  x_grid := hms.x_grid
  β_zero_notMem := hms.β_zero_notMem
  iso_edge_x := hms.iso_edge_x
  merging_edge_props := hms.merging_edge_props
  typeA_no_pos_merging := hms.typeA_no_pos_merging
  childSum_eq := hms.childSum_eq
  unstable_spec := hms.unstable_spec
  typeB_inv := hms.typeB_inv
  β_spec := hms.β_spec
  β_disjoint := hms.β_disjoint
  unsafe_spec := hms.unsafe_spec
  surplus := hms.surplus

/-- Core preservation theorem shared by all four branches of repaired Algorithm 4
(`stepNonTrivialMerge`). -/
theorem nonTrivialMerge_core [DecidableEq V] {S : Finset V} {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st₂ st₃ : ForestMCMState V}
    (hbase : MergeBaseSpec S L st₂ st₃)
    (hu_act : u ∈ activeVerts L) (hv_act : v ∈ activeVerts L)
    (hu_ni : st₂.vtype u ≠ .isolated) (hv_ni : st₂.vtype v ≠ .isolated)
    (hS_sub : ∀ w ∈ S, w = u ∨ w = v)
    (hS_leaf : ∀ w ∈ S, st₂.vtype w = .leaf)
    (hleaf_u : st₂.vtype u = .leaf → u ∈ S ∧ incidentSum L st₃.x u ≤ 3 / 8)
    (hleaf_v : st₂.vtype v = .leaf → v ∈ S ∧ incidentSum L st₃.x v ≤ 3 / 8)
    {x_uv β_uv αu αv : ℝ} {tu tv : ForestVType} {r_v : V}
    (hrv_mem : r_v ∈ st₂.nonTrivReps) (hrv_reach : (graphOfEdges L).Reachable v r_v)
    (hxuv_nn : 0 ≤ x_uv) (hxuv_grid : IsEighthGrid x_uv)
    (hinc_u_le1 : incidentSum L st₃.x u + x_uv ≤ 1)
    (hinc_v_le1 : incidentSum L st₃.x v + x_uv ≤ 1)
    (hαu_grid : IsEighthGrid αu) (hαv_grid : IsEighthGrid αv)
    (hαu_ge : st₃.α u ≤ αu) (hαv_ge : st₃.α v ≤ αv)
    (htu_def : tu = if st₂.vtype u = .leaf then .typeB else st₂.vtype u)
    (htv_def : tv = if st₂.vtype v = .leaf then .typeB else st₂.vtype v)
    (hpos_B : 0 < x_uv → tu = .typeB ∧ tv = .typeB)
    (hA_unch_u : st₂.vtype u = .typeA → αu = st₃.α u)
    (hA_unch_v : st₂.vtype v = .typeA → αv = st₃.α v)
    (hB_lb_u : tu = .typeB → 2 / 8 ≤ αu)
    (hB_lb_v : tv = .typeB → 2 / 8 ≤ αv)
    (hβ_cases : β_uv = 0 ∨ (β_uv = 1 / 8 ∧ x_uv = 3 / 8 ∧ tu = .typeB ∧ tv = .typeB ∧
      st₂.vtype u = .leaf ∧ st₂.vtype v = .leaf))
    (hunsafe_u : tu = .typeB →
      5 / 8 ≤ αu + 1 - (incidentSum L st₃.x u + x_uv) ∨
      (αu = 2 / 8 ∧ incidentSum L st₃.x u + x_uv = 6 / 8 ∧ β_uv = 1 / 8))
    (hunsafe_v : tv = .typeB →
      5 / 8 ≤ αv + 1 - (incidentSum L st₃.x v + x_uv) ∨
      (αv = 2 / 8 ∧ incidentSum L st₃.x v + x_uv = 6 / 8 ∧ β_uv = 1 / 8))
    (hsurp_step : (αu - st₃.α u) + (αv - st₃.α v) + β_uv ≤ x_uv + 2 / 8)
    (hdual_uv : 5 / 8 ≤ αu + αv + β_uv)
    (hdual_old : ∀ e ∈ L, ¬ IsIsolatedEdge L e → ∀ x y, e = s(x, y) → x ∉ S → y ∉ S →
      5 / 8 ≤ Function.update (Function.update st₃.α u αu) v αv x +
        Function.update (Function.update st₃.α u αu) v αv y + st₃.β e) :
    let st_new : ForestMCMState V :=
      { st₃ with
        edges := L ++ [s(u, v)]
        x := Function.update st₃.x s(u, v) x_uv
        α := Function.update (Function.update st₃.α u αu) v αv
        β := Function.update st₃.β s(u, v) β_uv
        vtype := Function.update (Function.update st₃.vtype u tu) v tv
        isGrowing := Function.update st₃.isGrowing s(u, v) false
        nonTrivReps := st₃.nonTrivReps.erase r_v }
    ForestMCMInv (L ++ [s(u, v)]) st_new ∧ ∀ e ∈ L, st_new.x e ≤ st₃.x e := by
  classical
  have hnr := hL.not_reachable_of_append_singleton
  have huv : u ≠ v := hnr.1
  have he_notL : s(u, v) ∉ L := hnr.2.1
  have hnot_reach : ¬ (graphOfEdges L).Reachable u v := hnr.2.2
  have hinv2 := hbase.inv2
  have hu_niso : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀ := fun h ↦
    hu_ni ((hinv2.vtype_isolated u).mpr h)
  have hv_niso : ¬ ∃ e₀, v ∈ e₀ ∧ IsIsolatedEdge L e₀ := fun h ↦
    hv_ni ((hinv2.vtype_isolated v).mpr h)
  have hu_nina : st₂.vtype u ≠ .inactive := fun h ↦ (hinv2.vtype_inactive u).mp h hu_act
  have hv_nina : st₂.vtype v ≠ .inactive := fun h ↦ (hinv2.vtype_inactive v).mp h hv_act
  have htu_AB : tu = .typeA ∨ tu = .typeB := by
    rw [htu_def]; cases h : st₂.vtype u <;> simp_all
  have htv_AB : tv = .typeA ∨ tv = .typeB := by
    rw [htv_def]; cases h : st₂.vtype v <;> simp_all
  have htu_nl : tu ≠ .leaf := by rcases htu_AB with h | h <;> rw [h] <;> simp
  have htv_nl : tv ≠ .leaf := by rcases htv_AB with h | h <;> rw [h] <;> simp
  have hact_new : ∀ w, w ∈ activeVerts (L ++ [s(u, v)]) ↔ w ∈ activeVerts L := by
    intro w; simp only [mem_activeVerts_iff]
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases List.mem_append.mp he with heL | heS
      · exact ⟨e, heL, hwe⟩
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact mem_activeVerts_iff.mp hu_act
        · exact mem_activeVerts_iff.mp hv_act
    · rintro ⟨e, heL, hwe⟩; exact ⟨e, List.mem_append_left _ heL, hwe⟩
  have hactF_eq : activeVertsFinset (L ++ [s(u, v)]) = activeVertsFinset L := by
    ext w; simp [mem_activeVertsFinset_iff, hact_new]
  have htoF : (L ++ [s(u, v)]).toFinset = insert s(u, v) L.toFinset := by
    ext e; simp [or_comm]
  have hiso_iff : ∀ e, IsIsolatedEdge (L ++ [s(u, v)]) e ↔ IsIsolatedEdge L e :=
    isIsolatedEdge_append_merge hu_act hv_act hu_niso hv_niso he_notL
  have hisoF_eq : isolatedEdgesFinset (L ++ [s(u, v)]) = isolatedEdgesFinset L := by
    ext e; simp [mem_isolatedEdgesFinset, hiso_iff]
  have hinc_new : ∀ w, incidentSum (L ++ [s(u, v)]) (Function.update st₃.x s(u, v) x_uv) w =
      if w = u then incidentSum L st₃.x u + x_uv
      else if w = v then incidentSum L st₃.x v + x_uv else incidentSum L st₃.x w := by
    intro w
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert]
    have hnot : s(u, v) ∉ L.toFinset.filter (w ∈ ·) := fun hm ↦
      he_notL (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    have hcongr : ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update st₃.x s(u, v) x_uv e =
        incidentSum L st₃.x w := by
      rw [incidentSum_eq_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(u, v) := fun h ↦
        he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
      exact Function.update_of_ne hne x_uv st₃.x
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self,
        hcongr]; ring
    · rw [ite_eq_right hwu]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self,
          hcongr]; ring
      · have hnot_uv : w ∉ s(u, v) := by simp [Sym2.mem_iff, hwu, hwv]
        rw [ite_eq_right hnot_uv, ite_eq_right hwv, hcongr]
  set st_new : ForestMCMState V :=
    { st₃ with
      edges := L ++ [s(u, v)]
      x := Function.update st₃.x s(u, v) x_uv
      α := Function.update (Function.update st₃.α u αu) v αv
      β := Function.update st₃.β s(u, v) β_uv
      vtype := Function.update (Function.update st₃.vtype u tu) v tv
      isGrowing := Function.update st₃.isGrowing s(u, v) false
      nonTrivReps := st₃.nonTrivReps.erase r_v }
  have hcs_eq : ∀ w, st_new.childSum w = st₃.childSum w := by
    intro w
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq]
    dsimp only [st_new]
    rw [hactF_eq, hbase.edges_eq]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcw : st₂.parent c = some w := by rw [← hbase.parent_eq]; exact (Finset.mem_filter.mp hc).2
    have hne : s(w, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv2.parent_spec c w hcw).2.1)
    exact Function.update_of_ne hne x_uv st₃.x
  have hα_ge : ∀ w, st₃.α w ≤ Function.update (Function.update st₃.α u αu) v αv w := fun w ↦ by
    by_cases hwv : w = v
    · rw [hwv, Function.update_self]; exact hαv_ge
    · rw [Function.update_of_ne hwv]
      by_cases hwu : w = u
      · rw [hwu, Function.update_self]; exact hαu_ge
      · rw [Function.update_of_ne hwu]
  have hS_leaf_parent : ∀ w ∈ S, st₂.vtype w = .leaf →
      ∃ p, st₂.parent w = some p ∧ 3 / 8 ≤ st₃.α p ∧
        ∀ e ∈ L, w ∈ e → e = s(p, w) := by
    intro w _ hwl
    obtain ⟨_, _, p, hpw, _, _, huniq⟩ := hinv2.leaf_props w hwl
    refine ⟨p, hpw, ?_, huniq⟩
    rw [hbase.α_eq]
    rcases (hinv2.parent_spec w p hpw).2.2.2.1 with hpA | hpB
    · exact (hinv2.typeA_inv p hpA).1
    · linarith [(hinv2.typeB_inv p hpB).2.2 ⟨w, hpw⟩]
  refine ⟨?_, fun e heL ↦ ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only [st_new]
    · -- feasible
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h : e = s(u, v)
        · rw [h, Function.update_self]; exact hxuv_nn
        · rw [Function.update_of_ne h]; exact hbase.feasible.nonneg e
      · have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        rw [Function.update_of_ne hne]
        exact hbase.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact hinc_u_le1
        · exact hinc_v_le1
        · exact hbase.feasible.incident_le_one w
    · -- x_grid
      intro e; by_cases h : e = s(u, v)
      · rw [h, Function.update_self]; exact hxuv_grid
      · rw [Function.update_of_ne h]; exact hbase.x_grid e
    · -- α_grid
      intro w; by_cases hwv : w = v
      · rw [hwv, Function.update_self]; exact hαv_grid
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · rw [hwu, Function.update_self]; exact hαu_grid
        · rw [Function.update_of_ne hwu, hbase.α_eq]; exact hinv2.α_grid w
    · -- α_zero_inactive
      intro w hw; rw [hact_new] at hw
      have hwv : w ≠ v := fun h ↦ hw (h ▸ hv_act)
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu_act)
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu, hbase.α_eq]
      exact hinv2.α_zero_inactive w hw
    · -- β_zero_notMem
      intro e he
      have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
      rw [Function.update_of_ne hne]
      exact hbase.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · -- vtype_inactive
      intro w; rw [hact_new]
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self]
        exact ⟨fun h ↦ by rcases htv_AB with h' | h' <;> rw [h'] at h <;> simp at h,
          fun h ↦ absurd hv_act h⟩
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu
          simp only [Function.update_self]
          exact ⟨fun h ↦ by rcases htu_AB with h' | h' <;> rw [h'] at h <;> simp at h,
            fun h ↦ absurd hu_act h⟩
        · rw [Function.update_of_ne hwu, hbase.vtype_eq]; exact hinv2.vtype_inactive w
    · -- vtype_isolated
      intro w
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self]
        exact ⟨fun h ↦ by rcases htv_AB with h' | h' <;> rw [h'] at h <;> simp at h,
          fun ⟨e, hwe, hi⟩ ↦ absurd ⟨e, hwe, (hiso_iff e).mp hi⟩ hv_niso⟩
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu
          simp only [Function.update_self]
          exact ⟨fun h ↦ by rcases htu_AB with h' | h' <;> rw [h'] at h <;> simp at h,
            fun ⟨e, hwe, hi⟩ ↦ absurd ⟨e, hwe, (hiso_iff e).mp hi⟩ hu_niso⟩
        · rw [Function.update_of_ne hwu, hbase.vtype_eq, hinv2.vtype_isolated w]
          exact ⟨fun ⟨e, hwe, hi⟩ ↦ ⟨e, hwe, (hiso_iff e).mpr hi⟩,
            fun ⟨e, hwe, hi⟩ ↦ ⟨e, hwe, (hiso_iff e).mp hi⟩⟩
    · -- iso_edge_x
      intro e hi
      have hiL := (hiso_iff e).mp hi
      have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
      rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
      exact hbase.iso_edge_x e hiL
    · -- iso_vert_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by
        subst h; rw [Function.update_self] at hw
        rcases htv_AB with h' | h' <;> rw [h'] at hw <;> simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_self] at hw
        rcases htu_AB with h' | h' <;> rw [h'] at hw <;> simp at hw
      rw [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu, hbase.α_eq, hbase.parent_eq,
        hbase.isRoot_eq]
      exact hinv2.iso_vert_props w hw
    · -- leaf_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; rw [Function.update_self] at hw; exact htv_nl hw
      rw [Function.update_of_ne hwv] at hw
      have hwu : w ≠ u := fun h ↦ by subst h; rw [Function.update_self] at hw; exact htu_nl hw
      rw [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      obtain ⟨h1, h2, p, hp1, hp2, hp3, hp4⟩ := hinv2.leaf_props w hw
      have hne : s(p, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hp2)
      refine ⟨by rw [Function.update_of_ne hwv, Function.update_of_ne hwu, hbase.α_eq]; exact h1,
        by rw [hbase.isRoot_eq]; exact h2, p, by rw [hbase.parent_eq]; exact hp1,
        List.mem_append_left _ hp2,
        by rw [Function.update_of_ne hne, hbase.isGrowing_eq]; exact hp3, fun e he hwe ↦ ?_⟩
      rcases List.mem_append.mp he with heL | heS
      · exact hp4 e heL hwe
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · -- root_props
      intro r hr; rw [hbase.isRoot_eq] at hr
      obtain ⟨h1, h2⟩ := hinv2.root_props r hr
      refine ⟨?_, by rw [hbase.parent_eq]; exact h2⟩
      by_cases hrv : r = v
      · subst hrv; rw [Function.update_self, htv_def]; simp [h1]
      · rw [Function.update_of_ne hrv]
        by_cases hru : r = u
        · subst hru; rw [Function.update_self, htu_def]; simp [h1]
        · rw [Function.update_of_ne hru, hbase.vtype_eq]; exact h1
    · -- parent_spec
      intro c p hcp; rw [hbase.parent_eq] at hcp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv2.parent_spec c p hcp
      have hne : s(p, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
      refine ⟨h1, List.mem_append_left _ h2,
        by rw [Function.update_of_ne hne, hbase.isGrowing_eq]; exact h3, ?_, ?_, ?_⟩
      · by_cases hpv : p = v
        · subst hpv; rw [Function.update_self]; exact htv_AB
        · rw [Function.update_of_ne hpv]
          by_cases hpu : p = u
          · subst hpu; rw [Function.update_self]; exact htu_AB
          · rw [Function.update_of_ne hpu, hbase.vtype_eq]; exact h4
      · by_cases hcv : c = v
        · subst hcv; rw [Function.update_self]; rcases htv_AB with h | h <;> rw [h] <;> simp
        · rw [Function.update_of_ne hcv]
          by_cases hcu : c = u
          · subst hcu; rw [Function.update_self]; rcases htu_AB with h | h <;> rw [h] <;> simp
          · rw [Function.update_of_ne hcu, hbase.vtype_eq]; exact h5
      · by_cases hcv : c = v
        · subst hcv; rw [Function.update_self]; rcases htv_AB with h | h <;> rw [h] <;> simp
        · rw [Function.update_of_ne hcv]
          by_cases hcu : c = u
          · subst hcu; rw [Function.update_self]; rcases htu_AB with h | h <;> rw [h] <;> simp
          · rw [Function.update_of_ne hcu, hbase.vtype_eq]; exact h6
    · -- parent_asymm
      intro a b hab hba; rw [hbase.parent_eq] at hab hba; exact hinv2.parent_asymm a b hab hba
    · -- growing_edge_oriented
      intro e he hg
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne, hbase.isGrowing_eq] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      obtain ⟨par, ch, rfl, hpc⟩ := hinv2.growing_edge_oriented e heL hg
      exact ⟨par, ch, rfl, by rw [hbase.parent_eq]; exact hpc⟩
    · -- merging_edge_props
      intro e he hg hni
      by_cases h1 : e = s(u, v)
      · subst h1
        refine ⟨u, v, rfl, ?_, ?_, fun hp ↦ ?_⟩
        · rw [Function.update_of_ne huv, Function.update_self]; exact htu_AB
        · rw [Function.update_self]; exact htv_AB
        · rw [Function.update_self] at hp
          rw [Function.update_of_ne huv, Function.update_self, Function.update_self]
          exact hpos_B hp
      · rw [Function.update_of_ne h1] at hg
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦ hni ((hiso_iff e).mpr hi)
        obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hbase.merging_edge_props e heL hg hniL
        have lift_AB : ∀ z, (st₃.vtype z = .typeA ∨ st₃.vtype z = .typeB) →
            Function.update (Function.update st₃.vtype u tu) v tv z = .typeA ∨
            Function.update (Function.update st₃.vtype u tu) v tv z = .typeB := by
          intro z hz
          by_cases hzv : z = v
          · subst hzv; rw [Function.update_self]; exact htv_AB
          · rw [Function.update_of_ne hzv]
            by_cases hzu : z = u
            · subst hzu; rw [Function.update_self]; exact htu_AB
            · rw [Function.update_of_ne hzu]; exact hz
        have lift_B : ∀ z, st₃.vtype z = .typeB →
            Function.update (Function.update st₃.vtype u tu) v tv z = .typeB := by
          intro z hz
          by_cases hzv : z = v
          · subst hzv; rw [Function.update_self, htv_def]; rw [hbase.vtype_eq] at hz; simp [hz]
          · rw [Function.update_of_ne hzv]
            by_cases hzu : z = u
            · subst hzu; rw [Function.update_self, htu_def]; rw [hbase.vtype_eq] at hz; simp [hz]
            · rw [Function.update_of_ne hzu]; exact hz
        rw [Function.update_of_ne h1]
        exact ⟨x, y, rfl, lift_AB x hx, lift_AB y hy,
          fun hp ↦ ⟨lift_B x (hpos hp).1, lift_B y (hpos hp).2⟩⟩
    · -- nonroot_typeA_has_parent
      intro w hw hnr; rw [hbase.isRoot_eq] at hnr; rw [hbase.parent_eq]
      have hwA : st₂.vtype w = .typeA := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, htv_def] at hw
          split_ifs at hw; exact hw
        · rw [Function.update_of_ne hwv] at hw
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, htu_def] at hw
            split_ifs at hw; exact hw
          · rwa [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      exact hinv2.nonroot_typeA_has_parent w hwA hnr
    · -- typeA_no_pos_merging
      intro w hw e he hwe hg
      have hwA : st₂.vtype w = .typeA := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, htv_def] at hw
          split_ifs at hw; exact hw
        · rw [Function.update_of_ne hwv] at hw
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, htu_def] at hw
            split_ifs at hw; exact hw
          · rwa [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      by_cases h1 : e = s(u, v)
      · subst h1; rw [Function.update_self]
        by_contra hnz
        have hpos : 0 < x_uv := lt_of_le_of_ne hxuv_nn (Ne.symm hnz)
        obtain ⟨htuB, htvB⟩ := hpos_B hpos
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · rw [Function.update_of_ne huv, Function.update_self, htuB] at hw; simp at hw
        · rw [Function.update_self, htvB] at hw; simp at hw
      · rw [Function.update_of_ne h1] at hg ⊢
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        exact hbase.typeA_no_pos_merging w (by rw [hbase.vtype_eq]; exact hwA) e heL hwe hg
    · -- typeA_parent_only
      intro w hw
      have hwA : st₂.vtype w = .typeA := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, htv_def] at hw
          split_ifs at hw; exact hw
        · rw [Function.update_of_ne hwv] at hw
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, htu_def] at hw
            split_ifs at hw; exact hw
          · rwa [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      have hcs := hcs_eq w; dsimp only [st_new] at hcs
      have hα_w : Function.update (Function.update st₃.α u αu) v αv w = st₂.α w := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, hA_unch_v hwA, hbase.α_eq]
        · rw [Function.update_of_ne hwv]
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, hA_unch_u hwA, hbase.α_eq]
          · rw [Function.update_of_ne hwu, hbase.α_eq]
      rw [hα_w, hcs, hbase.childSum_eq w, hbase.isRoot_eq]
      exact hinv2.typeA_parent_only w hwA
    · -- typeA_inv
      intro w hw
      have hwA : st₂.vtype w = .typeA := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, htv_def] at hw
          split_ifs at hw; exact hw
        · rw [Function.update_of_ne hwv] at hw
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, htu_def] at hw
            split_ifs at hw; exact hw
          · rwa [Function.update_of_ne hwu, hbase.vtype_eq] at hw
      have hα_w : Function.update (Function.update st₃.α u αu) v αv w = st₂.α w := by
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, hA_unch_v hwA, hbase.α_eq]
        · rw [Function.update_of_ne hwv]
          by_cases hwu : w = u
          · subst hwu; rw [Function.update_self, hA_unch_u hwA, hbase.α_eq]
          · rw [Function.update_of_ne hwu, hbase.α_eq]
      rw [hα_w]
      refine ⟨(hinv2.typeA_inv w hwA).1, fun ⟨c, hcw, hcl⟩ ↦ ?_⟩
      have hcv : c ≠ v := fun h ↦ by subst h; rw [Function.update_self] at hcl; exact htv_nl hcl
      have hcu : c ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hcl; exact htu_nl hcl
      rw [Function.update_of_ne hcv, Function.update_of_ne hcu, hbase.vtype_eq] at hcl
      rw [hbase.parent_eq] at hcw
      have hcnotS : c ∉ S := fun hm ↦ (hS_sub c hm).elim hcu hcv
      exact (hinv2.typeA_inv w hwA).2 ⟨c, hcnotS, hcw, hcl⟩
    · -- unstable_spec
      intro c p hcp hxc
      have hne : s(p, c) ≠ s(u, v) := fun h ↦
        he_notL (h ▸ (hinv2.parent_spec c p (by rwa [← hbase.parent_eq])).2.1)
      rw [Function.update_of_ne hne] at hxc
      obtain ⟨hcl, hpA, hdisj⟩ := hbase.unstable_spec c p hcp hxc
      have hcl2 : st₂.vtype c = .leaf := by rwa [hbase.vtype_eq] at hcl
      have hpA2 : st₂.vtype p = .typeA := by rwa [hbase.vtype_eq] at hpA
      have hcu : c ≠ u := fun h ↦ by
        subst h
        have h3 := (hleaf_u hcl2).2
        have heq := hinv2.incidentSum_leaf_eq hcl2 (by rwa [← hbase.parent_eq])
        have hinc3 : incidentSum L st₃.x c = st₃.x s(p, c) := by
          obtain ⟨_, _, q, hq1, hq2, _, hq4⟩ := hinv2.leaf_props c hcl2
          rw [hbase.parent_eq] at hcp; rw [hcp] at hq1; injection hq1 with hEq; subst hEq
          rw [incidentSum_eq_sum]
          have hf : L.toFinset.filter (c ∈ ·) = {s(p, c)} := by
            ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            exact ⟨fun ⟨heL, hce⟩ ↦ hq4 e heL hce, fun h ↦ by subst h; exact ⟨hq2, by simp⟩⟩
          rw [hf, Finset.sum_singleton]
        linarith
      have hcv : c ≠ v := fun h ↦ by
        subst h
        have h3 := (hleaf_v hcl2).2
        have hinc3 : incidentSum L st₃.x c = st₃.x s(p, c) := by
          obtain ⟨_, _, q, hq1, hq2, _, hq4⟩ := hinv2.leaf_props c hcl2
          rw [hbase.parent_eq] at hcp; rw [hcp] at hq1; injection hq1 with hEq; subst hEq
          rw [incidentSum_eq_sum]
          have hf : L.toFinset.filter (c ∈ ·) = {s(p, c)} := by
            ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            exact ⟨fun ⟨heL, hce⟩ ↦ hq4 e heL hce, fun h ↦ by subst h; exact ⟨hq2, by simp⟩⟩
          rw [hf, Finset.sum_singleton]
        linarith
      have hpA_new : Function.update (Function.update st₃.vtype u tu) v tv p = .typeA := by
        by_cases hpv : p = v
        · subst hpv; rw [Function.update_self, htv_def]; simp [hpA2]
        · rw [Function.update_of_ne hpv]
          by_cases hpu : p = u
          · subst hpu; rw [Function.update_self, htu_def]; simp [hpA2]
          · rw [Function.update_of_ne hpu]; exact hpA
      refine ⟨by rw [Function.update_of_ne hcv, Function.update_of_ne hcu]; exact hcl, hpA_new, ?_⟩
      rcases hdisj with ⟨hr, hx4, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
      · left
        have hne'e : s(p, c') ≠ s(u, v) := fun h ↦
          he_notL (h ▸ (hinv2.parent_spec c' p (by rwa [← hbase.parent_eq])).2.1)
        refine ⟨hr, by rw [Function.update_of_ne hne]; exact hx4, c', hne', hc'p, hall, ?_⟩
        rw [Function.update_of_ne hne'e]
        rcases hc'case with ⟨hc'l, hc'4⟩ | ⟨hnl, hc'3⟩
        · have hc'l2 : st₂.vtype c' = .leaf := by rwa [hbase.vtype_eq] at hc'l
          have hc'u : c' ≠ u := fun h ↦ by
            subst h
            have h3 := (hleaf_u hc'l2).2
            obtain ⟨_, _, q, hq1, hq2, _, hq4⟩ := hinv2.leaf_props c' hc'l2
            rw [hbase.parent_eq] at hc'p; rw [hc'p] at hq1; injection hq1 with hEq; subst hEq
            have hinc3 : incidentSum L st₃.x c' = st₃.x s(p, c') := by
              rw [incidentSum_eq_sum]
              have hf : L.toFinset.filter (c' ∈ ·) = {s(p, c')} := by
                ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
                exact ⟨fun ⟨heL, hce⟩ ↦ hq4 e heL hce, fun h ↦ by subst h; exact ⟨hq2, by simp⟩⟩
              rw [hf, Finset.sum_singleton]
            linarith
          have hc'v : c' ≠ v := fun h ↦ by
            subst h
            have h3 := (hleaf_v hc'l2).2
            obtain ⟨_, _, q, hq1, hq2, _, hq4⟩ := hinv2.leaf_props c' hc'l2
            rw [hbase.parent_eq] at hc'p; rw [hc'p] at hq1; injection hq1 with hEq; subst hEq
            have hinc3 : incidentSum L st₃.x c' = st₃.x s(p, c') := by
              rw [incidentSum_eq_sum]
              have hf : L.toFinset.filter (c' ∈ ·) = {s(p, c')} := by
                ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
                exact ⟨fun ⟨heL, hce⟩ ↦ hq4 e heL hce, fun h ↦ by subst h; exact ⟨hq2, by simp⟩⟩
              rw [hf, Finset.sum_singleton]
            linarith
          exact Or.inl ⟨by rw [Function.update_of_ne hc'v, Function.update_of_ne hc'u]; exact hc'l,
            hc'4⟩
        · right; refine ⟨?_, hc'3⟩
          rcases hnl with hnl | hc'S
          · by_cases hc'v : c' = v
            · subst hc'v; rw [Function.update_self]; exact htv_nl
            · rw [Function.update_of_ne hc'v]
              by_cases hc'u : c' = u
              · subst hc'u; rw [Function.update_self]; exact htu_nl
              · rw [Function.update_of_ne hc'u]; exact hnl
          · rcases hS_sub c' hc'S with rfl | rfl
            · rw [Function.update_of_ne huv, Function.update_self]; exact htu_nl
            · rw [Function.update_self]; exact htv_nl
      · right
        have hcs := hcs_eq p; dsimp only [st_new] at hcs
        rw [hcs, Function.update_of_ne hne]; exact ⟨hnr, hcase⟩
    · -- typeB_inv
      intro w hw
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self] at hw ⊢
        refine ⟨hB_lb_v hw, fun e he hwe hg ↦ ?_, fun ⟨c, hcw⟩ ↦ ?_⟩
        · have hne : e ≠ s(u, w) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
          rw [Function.update_of_ne hne] at hg ⊢
          have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
          by_cases hvl : st₂.vtype w = .leaf
          · obtain ⟨_, _, p, hpw, _, _, huniq⟩ := hinv2.leaf_props w hvl
            have heq := huniq e heL hwe
            have h3 := (hleaf_v hvl).2
            have hinc3 : incidentSum L st₃.x w = st₃.x s(p, w) := by
              rw [incidentSum_eq_sum]
              have hf : L.toFinset.filter (w ∈ ·) = {s(p, w)} := by
                ext e'; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ ↦ huniq e' h1 h2,
                  fun h ↦ by subst h; exact ⟨(hinv2.parent_spec w p hpw).2.1, by simp⟩⟩
              rw [hf, Finset.sum_singleton]
            rw [heq]; linarith
          · have hvB : st₃.vtype w = .typeB := by
              rw [hbase.vtype_eq]; rw [htv_def, ite_eq_right hvl] at hw; exact hw
            exact (hbase.typeB_inv w hvB).2.1 e heL hwe hg
        · by_cases hvl : st₂.vtype w = .leaf
          · exfalso
            rw [hbase.parent_eq] at hcw
            rcases (hinv2.parent_spec c w hcw).2.2.2.1 with h4 | h4 <;>
              rw [hvl] at h4 <;> simp at h4
          · have hvB : st₃.vtype w = .typeB := by
              rw [hbase.vtype_eq]; rw [htv_def, ite_eq_right hvl] at hw; exact hw
            linarith [(hbase.typeB_inv w hvB).2.2 ⟨c, hcw⟩]
      · rw [Function.update_of_ne hwv] at hw ⊢
        by_cases hwu : w = u
        · subst hwu; rw [Function.update_self] at hw ⊢
          refine ⟨hB_lb_u hw, fun e he hwe hg ↦ ?_, fun ⟨c, hcw⟩ ↦ ?_⟩
          · have hne : e ≠ s(w, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
            rw [Function.update_of_ne hne] at hg ⊢
            have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
            by_cases hul : st₂.vtype w = .leaf
            · obtain ⟨_, _, p, hpw, _, _, huniq⟩ := hinv2.leaf_props w hul
              have heq := huniq e heL hwe
              have h3 := (hleaf_u hul).2
              have hinc3 : incidentSum L st₃.x w = st₃.x s(p, w) := by
                rw [incidentSum_eq_sum]
                have hf : L.toFinset.filter (w ∈ ·) = {s(p, w)} := by
                  ext e'; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
                  exact ⟨fun ⟨h1, h2⟩ ↦ huniq e' h1 h2,
                    fun h ↦ by subst h; exact ⟨(hinv2.parent_spec w p hpw).2.1, by simp⟩⟩
                rw [hf, Finset.sum_singleton]
              rw [heq]; linarith
            · have huB : st₃.vtype w = .typeB := by
                rw [hbase.vtype_eq]; rw [htu_def, ite_eq_right hul] at hw; exact hw
              exact (hbase.typeB_inv w huB).2.1 e heL hwe hg
          · by_cases hul : st₂.vtype w = .leaf
            · exfalso
              rw [hbase.parent_eq] at hcw
              rcases (hinv2.parent_spec c w hcw).2.2.2.1 with h4 | h4 <;>
                rw [hul] at h4 <;> simp at h4
            · have huB : st₃.vtype w = .typeB := by
                rw [hbase.vtype_eq]; rw [htu_def, ite_eq_right hul] at hw; exact hw
              linarith [(hbase.typeB_inv w huB).2.2 ⟨c, hcw⟩]
        · rw [Function.update_of_ne hwu] at hw ⊢
          obtain ⟨h1, h2, h3⟩ := hbase.typeB_inv w hw
          refine ⟨h1, fun e he hwe hg ↦ ?_, h3⟩
          have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
          rw [Function.update_of_ne hne] at hg ⊢
          have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
          exact h2 e heL hwe hg
    · -- β_spec
      intro e he
      by_cases h1 : e = s(u, v)
      · subst h1; rw [Function.update_self, Function.update_self, Function.update_self]
        rcases hβ_cases with h0 | ⟨hb, hx38, htuB, htvB, _, _⟩
        · exact Or.inl h0
        · right
          have hni_uv : ¬ IsIsolatedEdge (L ++ [s(u, v)]) s(u, v) := fun hi ↦
            he_notL ((hiso_iff s(u, v)).mp hi).mem
          refine ⟨hb, rfl, hni_uv, hx38, u, v, rfl,
            by rw [Function.update_of_ne huv, Function.update_self]; exact htuB,
            by rw [Function.update_self]; exact htvB⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h1]
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        rcases hbase.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have lift_B : ∀ z, st₃.vtype z = .typeB →
              Function.update (Function.update st₃.vtype u tu) v tv z = .typeB := by
            intro z hz
            by_cases hzv : z = v
            · subst hzv; rw [Function.update_self, htv_def]; rw [hbase.vtype_eq] at hz; simp [hz]
            · rw [Function.update_of_ne hzv]
              by_cases hzu : z = u
              · subst hzu; rw [Function.update_self, htu_def]; rw [hbase.vtype_eq] at hz; simp [hz]
              · rw [Function.update_of_ne hzu]; exact hz
          exact ⟨hb, hg, fun hi ↦ hni ((hiso_iff _).mp hi), hx, x, y, rfl,
            lift_B x hxB, lift_B y hyB⟩
    · -- β_disjoint
      intro e₁ h1 e₂ h2 hne hb1 hb2 w hw1 hw2
      by_cases h1uv : e₁ = s(u, v)
      · subst h1uv
        rw [Function.update_self] at hb1
        rw [Function.update_of_ne hne.symm] at hb2
        have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right (by simpa using hne.symm)
        rcases hβ_cases with h0 | ⟨_, _, _, _, hul, hvl⟩
        · rw [h0] at hb1; norm_num at hb1
        · rcases (hbase.β_spec e₂ h2L).resolve_left (by rw [hb2]; norm_num) with
            ⟨_, _, _, _, x, y, he2, hxB, hyB⟩
          rw [he2, Sym2.mem_iff] at hw2
          have hwB : st₂.vtype w = .typeB := by
            rcases hw2 with rfl | rfl
            · rw [hbase.vtype_eq] at hxB; exact hxB
            · rw [hbase.vtype_eq] at hyB; exact hyB
          rcases Sym2.mem_iff.mp hw1 with rfl | rfl
          · rw [hul] at hwB; simp at hwB
          · rw [hvl] at hwB; simp at hwB
      · by_cases h2uv : e₂ = s(u, v)
        · subst h2uv
          rw [Function.update_of_ne h1uv] at hb1
          rw [Function.update_self] at hb2
          have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right (by simpa using h1uv)
          rcases hβ_cases with h0 | ⟨_, _, _, _, hul, hvl⟩
          · rw [h0] at hb2; norm_num at hb2
          · rcases (hbase.β_spec e₁ h1L).resolve_left (by rw [hb1]; norm_num) with
              ⟨_, _, _, _, x, y, he1, hxB, hyB⟩
            rw [he1, Sym2.mem_iff] at hw1
            have hwB : st₂.vtype w = .typeB := by
              rcases hw1 with rfl | rfl
              · rw [hbase.vtype_eq] at hxB; exact hxB
              · rw [hbase.vtype_eq] at hyB; exact hyB
            rcases Sym2.mem_iff.mp hw2 with rfl | rfl
            · rw [hul] at hwB; simp at hwB
            · rw [hvl] at hwB; simp at hwB
        · rw [Function.update_of_ne h1uv] at hb1
          rw [Function.update_of_ne h2uv] at hb2
          have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right (by simpa using h1uv)
          have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right (by simpa using h2uv)
          exact hbase.β_disjoint e₁ h1L e₂ h2L hne hb1 hb2 w hw1 hw2
    · -- unsafe_spec
      intro w hw
      rw [hinc_new w]
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self] at hw ⊢
        rw [ite_eq_right huv.symm, ite_eq_left rfl]
        rcases hunsafe_v hw with hs | ⟨hα, hinc, hb⟩
        · exact Or.inl hs
        · exact Or.inr ⟨hα, hinc, s(u, w), by simp, by simp, by rw [Function.update_self]; exact hb⟩
      · rw [Function.update_of_ne hwv] at hw ⊢
        by_cases hwu : w = u
        · subst hwu
          rw [Function.update_self] at hw ⊢
          rw [ite_eq_left rfl]
          rcases hunsafe_u hw with hs | ⟨hα, hinc, hb⟩
          · exact Or.inl hs
          · exact Or.inr ⟨hα, hinc, s(w, v), by simp, by simp,
              by rw [Function.update_self]; exact hb⟩
        · rw [Function.update_of_ne hwu] at hw ⊢
          rw [ite_eq_right hwu, ite_eq_right hwv]
          rcases hbase.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
          · exact Or.inl hs
          · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
            exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe,
              by rw [Function.update_of_ne hne]; exact hb⟩
    · -- reps_valid
      intro r hr
      have hr_old : r ∈ st₂.nonTrivReps := by
        rw [← hbase.reps_eq]; exact Finset.mem_of_mem_erase hr
      obtain ⟨hrA, hrNI⟩ := hinv2.reps_valid r hr_old
      refine ⟨(hact_new r).mpr hrA, ?_⟩
      by_cases hrv : r = v
      · subst hrv; rw [Function.update_self]; rcases htv_AB with h | h <;> rw [h] <;> simp
      · rw [Function.update_of_ne hrv]
        by_cases hru : r = u
        · subst hru; rw [Function.update_self]; rcases htu_AB with h | h <;> rw [h] <;> simp
        · rw [Function.update_of_ne hru, hbase.vtype_eq]; exact hrNI
    · -- reps_disj
      intro r₁ h1 r₂ h2 hne hreach
      have h1_ne : r₁ ≠ r_v := (Finset.mem_erase.mp h1).1
      have h2_ne : r₂ ≠ r_v := (Finset.mem_erase.mp h2).1
      have h1_old : r₁ ∈ st₂.nonTrivReps := by
        rw [← hbase.reps_eq]; exact Finset.mem_of_mem_erase h1
      have h2_old : r₂ ∈ st₂.nonTrivReps := by
        rw [← hbase.reps_eq]; exact Finset.mem_of_mem_erase h2
      rcases (reachable_append_merge huv r₁ r₂).mp hreach with h | ⟨_, h2v⟩ | ⟨h1v, _⟩
      · exact hinv2.reps_disj r₁ h1_old r₂ h2_old hne h
      · exact hinv2.reps_disj r₂ h2_old r_v hrv_mem h2_ne (h2v.symm.trans hrv_reach)
      · exact hinv2.reps_disj r₁ h1_old r_v hrv_mem h1_ne (h1v.trans hrv_reach)
    · -- reps_cover
      intro w hw hni
      have hwL : w ∈ activeVerts L := (hact_new w).mp hw
      have hni2 : st₂.vtype w ≠ .isolated := by
        by_cases hwv : w = v
        · subst hwv; exact hv_ni
        · by_cases hwu : w = u
          · subst hwu; exact hu_ni
          · rwa [Function.update_of_ne hwv, Function.update_of_ne hwu, hbase.vtype_eq] at hni
      obtain ⟨r, hr, hwr⟩ := hinv2.reps_cover w hwL hni2
      by_cases hrrv : r = r_v
      · subst hrrv
        obtain ⟨r_u, hru_mem, huru⟩ := hinv2.reps_cover u hu_act hu_ni
        have hru_ne : r_u ≠ r := fun h ↦ by
          subst h; exact hnot_reach (huru.trans hrv_reach.symm)
        refine ⟨r_u, Finset.mem_erase.mpr ⟨hru_ne, by rw [hbase.reps_eq]; exact hru_mem⟩, ?_⟩
        exact (reachable_append_merge huv w r_u).mpr
          (Or.inr (Or.inr ⟨hwr.trans hrv_reach.symm, huru⟩))
      · refine ⟨r, Finset.mem_erase.mpr ⟨hrrv, by rw [hbase.reps_eq]; exact hr⟩, ?_⟩
        exact (reachable_append_merge huv w r).mpr (Or.inl hwr)
    · -- surplus
      have hu_in : u ∈ activeVertsFinset L := mem_activeVertsFinset_iff.mpr hu_act
      have hv_in : v ∈ activeVertsFinset L := mem_activeVertsFinset_iff.mpr hv_act
      have hu_in_ev : u ∈ (activeVertsFinset L).erase v := Finset.mem_erase.mpr ⟨huv, hu_in⟩
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]),
          Function.update (Function.update st₃.α u αu) v αv w =
          (∑ w ∈ activeVertsFinset L, st₃.α w) + (αu - st₃.α u) + (αv - st₃.α v) := by
        rw [hactF_eq]
        rw [← Finset.add_sum_erase _ _ hv_in, Function.update_self,
          ← Finset.add_sum_erase _ st₃.α hv_in]
        rw [← Finset.add_sum_erase _ _ hu_in_ev, Function.update_of_ne huv, Function.update_self,
          ← Finset.add_sum_erase _ st₃.α hu_in_ev]
        have hcongr : ∑ w ∈ ((activeVertsFinset L).erase v).erase u,
            Function.update (Function.update st₃.α u αu) v αv w =
            ∑ w ∈ ((activeVertsFinset L).erase v).erase u, st₃.α w :=
          Finset.sum_congr rfl fun w hw ↦ by
            have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
            have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
            rw [Function.update_of_ne hwv, Function.update_of_ne hwu]
        rw [hcongr]; ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, Function.update st₃.β s(u, v) β_uv e =
          (∑ e ∈ L.toFinset, st₃.β e) + β_uv := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), Function.update_self]
        have hcongr : ∑ e ∈ L.toFinset, Function.update st₃.β s(u, v) β_uv e =
            ∑ e ∈ L.toFinset, st₃.β e :=
          Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne
              (fun h ↦ he_notL (by rw [← h]; exact List.mem_toFinset.mp he)) _ _
        rw [hcongr]; ring
      have hrv_mem3 : r_v ∈ st₃.nonTrivReps := by rw [hbase.reps_eq]; exact hrv_mem
      have hrep_card : ((st₃.nonTrivReps.erase r_v).card : ℝ) = (st₃.nonTrivReps.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hrv_mem3]
        have hpos : 1 ≤ st₃.nonTrivReps.card := Finset.card_pos.mpr ⟨r_v, hrv_mem3⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have hfc : fracCard (L ++ [s(u, v)]) (Function.update st₃.x s(u, v) x_uv) =
          fracCard L st₃.x + x_uv := by
        rw [fracCard_eq_sum, fracCard_eq_sum, htoF, Finset.sum_insert (by simp [he_notL]),
          Function.update_self]
        have hcongr : ∑ e ∈ L.toFinset, Function.update st₃.x s(u, v) x_uv e =
            ∑ e ∈ L.toFinset, st₃.x e :=
          Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne
              (fun h ↦ he_notL (by rw [← h]; exact List.mem_toFinset.mp he)) _ _
        rw [hcongr]; ring
      rw [hsum_α, hsum_β, hisoF_eq, hrep_card, hfc]; linarith [hbase.surplus]
    · -- dual_feas
      intro e he hni x y heq
      by_cases h1 : e = s(u, v)
      · have hsym : s(x, y) = s(u, v) := heq.symm.trans h1
        rw [h1, Function.update_self]
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Function.update_of_ne huv, Function.update_self, Function.update_self]; exact hdual_uv
        · rw [Function.update_self, Function.update_of_ne huv, Function.update_self]; linarith
      · rw [Function.update_of_ne h1]
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦ hni ((hiso_iff e).mpr hi)
        have hβnn : 0 ≤ st₃.β e := by
          rcases hbase.β_spec e heL with h | h
          · linarith
          · linarith [h.1]
        have hS_dual : ∀ a b, e = s(a, b) → a ∈ S →
            5 / 8 ≤ Function.update (Function.update st₃.α u αu) v αv a +
              Function.update (Function.update st₃.α u αu) v αv b + st₃.β e := by
          intro a b hab haS
          have hal : st₂.vtype a = .leaf := hS_leaf a haS
          obtain ⟨p, hpa, hαp3, huniq⟩ := hS_leaf_parent a haS hal
          have hae : e = s(p, a) := huniq e heL (hab ▸ by simp)
          have hbp : b = p := by
            rcases Sym2.eq_iff.mp (hab.symm.trans hae) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (hinv2.parent_spec a p hpa).1
            · exact h
          subst hbp
          have hαa2 : 2 / 8 ≤ Function.update (Function.update st₃.α u αu) v αv a := by
            rcases hS_sub a haS with rfl | rfl
            · rw [Function.update_of_ne huv, Function.update_self]
              exact hB_lb_u (by rw [htu_def, ite_eq_left hal])
            · rw [Function.update_self]
              exact hB_lb_v (by rw [htv_def, ite_eq_left hal])
          linarith [hα_ge b]
        by_cases hxS : x ∈ S
        · exact hS_dual x y heq hxS
        · by_cases hyS : y ∈ S
          · have := hS_dual y x (heq.trans Sym2.eq_swap) hyS; linarith
          · exact hdual_old e heL hniL x y heq hxS hyS
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
    dsimp only [st_new]; rw [Function.update_of_ne hne]


end ForestMCMMergeCore

end Papers.arxiv_2410_21727

end
