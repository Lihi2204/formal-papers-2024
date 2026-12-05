module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.Electrostatics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deterministic Tree Gluing and the Quadratic Recursion

Formalizes Section 5 (`randomtree.tex:287–347`) of C. D. Sinclair, "Electrostatics on branching
processes" (`arXiv:2407.06433`): deterministic tree gluing $\mathcal{U} = \mathcal{T} \sqcup
\mathcal{P}$, the modified ultrametric $\Delta_{\mathcal{U}}$, Boltzmann factorization and
`thm: quadratic recursion` (`gluedCanonicalPartition_eq`, `expectedNumInP_mul_partition_eq`,
`quadratic_recursion`), and Erratum 4 witnesses (`gluedDelta_ne_treeDist_regular2`,
`errata343_344_mismatch_regular2`) for the normalization discrepancy in `randomtree.tex:343–344`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Deterministic tree gluing $\mathcal{U} = \mathcal{T} \sqcup \mathcal{P}$ -/
section GluedTree
variable {VT VP : Type*} (T : SimpleGraph VT) (P : SimpleGraph VP) (v₀ : VT) (w₀ : VP)

/-- Graph obtained by gluing `T` and `P` via a single bridge edge between `v₀` and `w₀`. -/
@[expose] def gluedGraph : SimpleGraph (VT ⊕ VP) where
  Adj := fun
    | .inl v₁, .inl v₂ => T.Adj v₁ v₂ | .inr w₁, .inr w₂ => P.Adj w₁ w₂
    | .inl v, .inr w => v = v₀ ∧ w = w₀ | .inr w, .inl v => w = w₀ ∧ v = v₀
  symm := ⟨by rintro (v₁ | w₁) (v₂ | w₂) h <;> first
    | exact T.adj_symm h | exact P.adj_symm h | exact ⟨h.2, h.1⟩⟩
  loopless := ⟨by rintro (v | w) h <;> first
    | exact T.loopless.irrefl v h | exact P.loopless.irrefl w h⟩

/-- Root vertex `Sum.inl v₀` of `gluedGraph T P v₀ w₀`. -/
@[expose] def gluedRoot {VP : Type*} (v₀ : VT) : VT ⊕ VP := Sum.inl v₀
theorem gluedRoot_eq {VP : Type*} (v₀ : VT) : (gluedRoot (VP := VP) v₀) = Sum.inl v₀ := rfl
@[simp] theorem gluedGraph_adj_inl_inl (v₁ v₂ : VT) :
    (gluedGraph T P v₀ w₀).Adj (.inl v₁) (.inl v₂) ↔ T.Adj v₁ v₂ := Iff.rfl
@[simp] theorem gluedGraph_adj_inr_inr (w₁ w₂ : VP) :
    (gluedGraph T P v₀ w₀).Adj (.inr w₁) (.inr w₂) ↔ P.Adj w₁ w₂ := Iff.rfl
@[simp] theorem gluedGraph_adj_inl_inr (v : VT) (w : VP) :
    (gluedGraph T P v₀ w₀).Adj (.inl v) (.inr w) ↔ v = v₀ ∧ w = w₀ := Iff.rfl
@[simp] theorem gluedGraph_adj_inr_inl (w : VP) (v : VT) :
    (gluedGraph T P v₀ w₀).Adj (.inr w) (.inl v) ↔ w = w₀ ∧ v = v₀ := Iff.rfl
private abbrev inlHom : T →g gluedGraph T P v₀ w₀ := ⟨.inl, fun h ↦ h⟩
private abbrev inrHom : P →g gluedGraph T P v₀ w₀ := ⟨.inr, fun h ↦ h⟩

private lemma even_count_bridge_iff_isLeft [DecidableEq VT] [DecidableEq VP] {x y : VT ⊕ VP}
    (p : (gluedGraph T P v₀ w₀).Walk x y) :
    Even (p.edges.count s(Sum.inl v₀, Sum.inr w₀)) ↔ x.isLeft = y.isLeft := by
  induction p with | nil => simp | @cons x y z h _ ih =>
    rw [Walk.edges_cons, List.count_cons]; rcases x with _ | _ <;> rcases y with _ | _
    · simp [ih]
    · obtain ⟨rfl, rfl⟩ := h; rcases z with _ | _ <;> simp [Nat.even_add_one, ih]
    · obtain ⟨rfl, rfl⟩ := h; rcases z with _ | _ <;> simp [Sym2.eq_swap, Nat.even_add_one, ih]
    · simp [ih]

private lemma walk_lift {x y : VT ⊕ VP} (p : (gluedGraph T P v₀ w₀).Walk x y)
    (he : s(Sum.inl v₀, Sum.inr w₀) ∉ p.edges) : match x, y with
    | .inl vx, .inl vy => ∃ q : T.Walk vx vy, q.map (inlHom T P v₀ w₀) = p
    | .inr wx, .inr wy => ∃ q : P.Walk wx wy, q.map (inrHom T P v₀ w₀) = p | _, _ => False := by
  induction p with | @nil u => rcases u with v | w <;> exact ⟨.nil, rfl⟩ | @cons x y z h _ ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    rcases x with _ | _ <;> rcases y with _ | _ <;> rcases z with _ | _ <;> first
      | exact ih he.2 | (obtain ⟨q, rfl⟩ := ih he.2; exact ⟨.cons h q, rfl⟩)
      | exact (he.1 (by simp [h.1, h.2])).elim

/-- Gluing two trees by a single edge between their roots yields a tree. -/
theorem isTree_gluedGraph {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) : (gluedGraph T P v₀ w₀).IsTree := by
  classical
  have : Nonempty (VT ⊕ VP) := ⟨.inl v₀⟩
  have hreach : ∀ x : VT ⊕ VP, (gluedGraph T P v₀ w₀).Reachable (.inl v₀) x
    | .inl v => ⟨(hT.uniquePath v₀ v).map (inlHom T P v₀ w₀)⟩
    | .inr w => ⟨.cons (v := .inr w₀) (by simp) ((hP.uniquePath w₀ w).map (inrHom T P v₀ w₀))⟩
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩, fun u c hc ↦ ?_⟩
  have hev := (even_count_bridge_iff_isLeft T P v₀ w₀ c).mpr rfl
  have hnot : s(Sum.inl v₀, Sum.inr w₀) ∉ c.edges := fun hm ↦ by
    rw [List.count_eq_one_of_mem hc.edges_nodup hm] at hev; rcases hev with ⟨r, hr⟩; omega
  rcases u with vx | wx <;> · obtain ⟨q, rfl⟩ := walk_lift T P v₀ w₀ c hnot; first
    | exact hT.isAcyclic q hc.of_map | exact hP.isAcyclic q hc.of_map

instance instLocallyFiniteGluedGraph [T.LocallyFinite] [P.LocallyFinite] :
    (gluedGraph T P v₀ w₀).LocallyFinite := fun
  | .inl v => Set.Finite.fintype <| (((Set.toFinite (T.neighborSet v)).image Sum.inl).insert
      (.inr w₀)).subset (Sum.casesOn · (fun u h ↦ Set.mem_insert_of_mem _ ⟨u, h, rfl⟩)
      (fun _ h ↦ h.2 ▸ Set.mem_insert _ _))
  | .inr w => Set.Finite.fintype <| (((Set.toFinite (P.neighborSet w)).image Sum.inr).insert
      (.inl v₀)).subset (Sum.casesOn · (fun _ h ↦ h.2 ▸ Set.mem_insert _ _)
      (fun w' h ↦ Set.mem_insert_of_mem _ ⟨w', h, rfl⟩))

variable {T P}
private abbrev gU {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) := isTree_gluedGraph hT hP v₀ w₀
private abbrev gChain {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) :=
  DescendantChain (gU hT hP v₀ w₀) (gluedRoot v₀)

private lemma gluedGraph_uniquePath_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    (gU hT hP v₀ w₀).uniquePath (.inl v₀) (.inl v) =
      (hT.uniquePath v₀ v).map (inlHom T P v₀ w₀) :=
  ((gU hT hP v₀ w₀).uniquePath_eq_of_isPath
    ((hT.uniquePath_isPath v₀ v).map (f := inlHom T P v₀ w₀) Sum.inl_injective)).symm
private lemma gluedGraph_uniquePath_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    (gU hT hP v₀ w₀).uniquePath (.inl v₀) (.inr w) =
      Walk.cons (v := .inr w₀) (by simp) ((hP.uniquePath w₀ w).map (inrHom T P v₀ w₀)) := by
  refine ((gU hT hP v₀ w₀).uniquePath_eq_of_isPath ?_).symm
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  exact ⟨fun h ↦ by
    rw [Walk.support_map] at h
    obtain ⟨_, _, h2⟩ := List.mem_map.mp h
    exact Sum.inr_ne_inl h2, ((hP.uniquePath_isPath w₀ w).map (f := inrHom T P v₀ w₀)
    Sum.inr_injective).support_nodup⟩
private lemma gluedGraph_vertexLength_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    (gluedGraph T P v₀ w₀).vertexLength (gluedRoot v₀) (.inl v) = T.vertexLength v₀ v := by
  rw [gluedRoot_eq, vertexLength_def, vertexLength_def, ← hT.uniquePath_length_eq_dist,
    ← (gU hT hP v₀ w₀).uniquePath_length_eq_dist, gluedGraph_uniquePath_inl hT hP, Walk.length_map]
private lemma gluedGraph_vertexLength_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    (gluedGraph T P v₀ w₀).vertexLength (gluedRoot v₀) (.inr w) = P.vertexLength w₀ w + 1 := by
  rw [gluedRoot_eq, vertexLength_def, vertexLength_def, ← hP.uniquePath_length_eq_dist,
    ← (gU hT hP v₀ w₀).uniquePath_length_eq_dist, gluedGraph_uniquePath_inr hT hP,
    Walk.length_cons, Walk.length_map]
private lemma gluedGraph_isAncestor_inl_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (u v : VT) :
    (gU hT hP v₀ w₀).IsAncestor (gluedRoot v₀) (.inl u) (.inl v) ↔ hT.IsAncestor v₀ u v := by
  rw [gluedRoot_eq, IsTree.isAncestor_def, gluedGraph_uniquePath_inl hT hP, Walk.support_map]
  change Sum.inl u ∈ List.map Sum.inl _ ↔ _; simp [IsTree.isAncestor_def]
private lemma gluedGraph_isAncestor_inr_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (u : VP)
    (v : VT) : ¬ (gU hT hP v₀ w₀).IsAncestor (gluedRoot v₀) (.inr u) (.inl v) := by
  rw [gluedRoot_eq, IsTree.isAncestor_def, gluedGraph_uniquePath_inl hT hP, Walk.support_map]
  change Sum.inr u ∉ List.map Sum.inl _; simp
private lemma gluedGraph_isAncestor_inl_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (u : VT)
    (w : VP) : (gU hT hP v₀ w₀).IsAncestor (gluedRoot v₀) (.inl u) (.inr w) ↔ u = v₀ := by
  rw [gluedRoot_eq, IsTree.isAncestor_def, gluedGraph_uniquePath_inr hT hP, Walk.support_cons,
    Walk.support_map]; change Sum.inl u ∈ Sum.inl v₀ :: List.map Sum.inr _ ↔ _; simp
private lemma gluedGraph_isAncestor_inr_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (u w : VP) :
    (gU hT hP v₀ w₀).IsAncestor (gluedRoot v₀) (.inr u) (.inr w) ↔ hP.IsAncestor w₀ u w := by
  rw [gluedRoot_eq, IsTree.isAncestor_def, gluedGraph_uniquePath_inr hT hP, Walk.support_cons,
    Walk.support_map]; change Sum.inr u ∈ Sum.inl v₀ :: List.map Sum.inr _ ↔ _
  simp [IsTree.isAncestor_def]

@[simp] theorem gluedGraph_isChild_inl_inl (hT : T.IsTree) (hP : P.IsTree) (v₁ v₂ : VT) :
    (isTree_gluedGraph hT hP v₀ w₀).IsChild (gluedRoot v₀) (.inl v₁) (.inl v₂) ↔
      hT.IsChild v₀ v₁ v₂ := by simp [IsTree.isChild_def, gluedGraph_isAncestor_inl_inl hT hP]
@[simp] theorem gluedGraph_isChild_inr_inr (hT : T.IsTree) (hP : P.IsTree) (w₁ w₂ : VP) :
    (isTree_gluedGraph hT hP v₀ w₀).IsChild (gluedRoot v₀) (.inr w₁) (.inr w₂) ↔
      hP.IsChild w₀ w₁ w₂ := by simp [IsTree.isChild_def, gluedGraph_isAncestor_inr_inr hT hP]
@[simp] theorem gluedGraph_isChild_inl_inr (hT : T.IsTree) (hP : P.IsTree) (v : VT) (w : VP) :
    (isTree_gluedGraph hT hP v₀ w₀).IsChild (gluedRoot v₀) (.inl v) (.inr w) ↔
      v = v₀ ∧ w = w₀ := by
  rw [IsTree.isChild_def, gluedGraph_adj_inl_inr, gluedGraph_isAncestor_inl_inr hT hP]
  exact and_iff_left_of_imp And.left
@[simp] theorem gluedGraph_isChild_inr_inl (hT : T.IsTree) (hP : P.IsTree) (w : VP) (v : VT) :
    ¬ (isTree_gluedGraph hT hP v₀ w₀).IsChild (gluedRoot v₀) (.inr w) (.inl v) := by
  rw [IsTree.isChild_def, not_and]; exact fun _ ↦ gluedGraph_isAncestor_inr_inl hT hP w v

/-- Every vertex in `gluedGraph T P v₀ w₀` has a child when `T` and `P` are leafless. -/
theorem gluedChildren_nonempty (hT : T.IsTree) (hP : P.IsTree)
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)
    (x : VT ⊕ VP) : ((isTree_gluedGraph hT hP v₀ w₀).children (gluedRoot v₀) x).Nonempty := by
  rcases x with v | w
  · exact let ⟨v', h⟩ := hneT v; ⟨.inl v', (gluedGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mpr h⟩
  · exact let ⟨w', h⟩ := hneP w; ⟨.inr w', (gluedGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mpr h⟩

/-- The glued root `Sum.inl v₀` has `q + 1` children in `U`. -/
theorem gluedChildrenFinset_root_card (hT : T.IsTree) (hP : P.IsTree)
    [T.LocallyFinite] [P.LocallyFinite] :
    ((isTree_gluedGraph hT hP v₀ w₀).childrenFinset (gluedRoot v₀) (gluedRoot v₀)).card =
      (hT.childrenFinset v₀ v₀).card + 1 := by
  classical
  have hset : (gU hT hP v₀ w₀).childrenFinset (gluedRoot v₀) (.inl v₀) =
      insert (.inr w₀) ((hT.childrenFinset v₀ v₀).image Sum.inl) := by
    ext (v | w) <;> simp [IsTree.mem_childrenFinset_iff, gluedGraph_isChild_inl_inl v₀ w₀ hT hP,
      gluedGraph_isChild_inl_inr v₀ w₀ hT hP]
  nth_rw 2 [gluedRoot_eq]; rw [hset, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective]

private lemma strictAncestorFinset_glued_inl {v₀ w₀} [DecidableEq VT] [DecidableEq VP]
    (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    strictAncestorFinset (gU hT hP v₀ w₀) (gluedRoot v₀) (.inl v) =
      (strictAncestorFinset hT v₀ v).image Sum.inl := by
  ext (u | w) <;> simp [mem_strictAncestorFinset_iff, gluedGraph_isAncestor_inl_inl hT hP,
    gluedGraph_isAncestor_inr_inl hT hP]
private lemma strictAncestorFinset_glued_inr {v₀ w₀} [DecidableEq VT] [DecidableEq VP]
    (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    strictAncestorFinset (gU hT hP v₀ w₀) (gluedRoot v₀) (.inr w) =
      insert (.inl v₀) ((strictAncestorFinset hP w₀ w).image Sum.inr) := by
  ext (u | u) <;> simp [mem_strictAncestorFinset_iff, gluedGraph_isAncestor_inl_inr hT hP,
    gluedGraph_isAncestor_inr_inr hT hP]

/-- Canonical embedding of `DescendantChain hT v₀` into `DescendantChain` of `gluedGraph`. -/
def gluedInlEmb (hT : T.IsTree) (hP : P.IsTree) (c : DescendantChain hT v₀) :
    DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀) :=
  ⟨fun n ↦ .inl (c.vert n), by rw [c.vert_zero, gluedRoot_eq],
    fun n ↦ (gluedGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mpr (c.isChild_succ n)⟩
/-- Canonical embedding of `DescendantChain hP w₀` into `DescendantChain` of `gluedGraph`. -/
def gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) (c : DescendantChain hP w₀) :
    DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀) :=
  ⟨fun | 0 => .inl v₀ | n + 1 => .inr (c.vert n), rfl, fun
    | 0 => by rw [gluedGraph_isChild_inl_inr v₀ w₀ hT hP, c.vert_zero]; exact ⟨rfl, rfl⟩
    | n + 1 => (gluedGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mpr (c.isChild_succ n)⟩
@[simp] theorem gluedInlEmb_vert (hT : T.IsTree) (hP : P.IsTree) (c : DescendantChain hT v₀)
    (n : ℕ) : (gluedInlEmb v₀ w₀ hT hP c).vert n = Sum.inl (c.vert n) := by rfl
@[simp] theorem gluedInrEmb_vert_zero (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hP w₀) : (gluedInrEmb v₀ w₀ hT hP c).vert 0 = Sum.inl v₀ := by rfl
@[simp] theorem gluedInrEmb_vert_succ (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hP w₀) (n : ℕ) :
    (gluedInrEmb v₀ w₀ hT hP c).vert (n + 1) = Sum.inr (c.vert n) := by rfl
theorem gluedInlEmb_injective (hT : T.IsTree) (hP : P.IsTree) :
    Function.Injective (gluedInlEmb v₀ w₀ hT hP) := fun _ _ h ↦
  DescendantChain.ext (funext fun n ↦ Sum.inl.inj (congrArg (·.vert n) h))
theorem gluedInrEmb_injective (hT : T.IsTree) (hP : P.IsTree) :
    Function.Injective (gluedInrEmb v₀ w₀ hT hP) := fun _ _ h ↦
  DescendantChain.ext (funext fun n ↦ Sum.inr.inj (congrArg (·.vert (n + 1)) h))

theorem range_gluedInrEmb_eq_sectorCylinder (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (gluedInrEmb v₀ w₀ hT hP) =
      sectorCylinder (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀) (.inr w₀) := by
  ext c; rw [Set.mem_range, mem_sectorCylinder_iff_vert,
    gluedGraph_vertexLength_inr hT hP w₀, vertexLength_self, Nat.zero_add]
  refine ⟨by rintro ⟨c', rfl⟩; simp [c'.vert_zero], fun hc1 ↦ ?_⟩
  have hw (n : ℕ) : ∃ w, c.vert (n + 1) = .inr w := by
    induction n with | zero => exact ⟨w₀, hc1⟩ | succ n ih =>
      obtain ⟨w, hw⟩ := ih; rcases h : c.vert (n + 2) with v' | w'
      · exact (gluedGraph_isChild_inr_inl v₀ w₀ hT hP w v' (hw ▸ h ▸ c.isChild_succ (n + 1))).elim
      · exact ⟨w', rfl⟩
  refine ⟨⟨fun n ↦ (hw n).choose, Sum.inr.inj ((hw 0).choose_spec.symm.trans hc1), fun n ↦
    (gluedGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mp
      ((hw n).choose_spec ▸ (hw (n + 1)).choose_spec ▸ c.isChild_succ (n + 1))⟩,
    DescendantChain.ext (funext fun | 0 => c.vert_zero.symm | n + 1 => (hw n).choose_spec.symm)⟩

theorem disjoint_range_gluedInlEmb_gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Disjoint (Set.range (gluedInlEmb v₀ w₀ hT hP)) (Set.range (gluedInrEmb v₀ w₀ hT hP)) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    have h := congrArg (·.vert 1) (h1.trans h2.symm); simp at h

theorem range_gluedInlEmb_union_range_gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (gluedInlEmb v₀ w₀ hT hP) ∪ Set.range (gluedInrEmb v₀ w₀ hT hP) = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro c; rcases h1 : c.vert 1 with v₁ | w₁
  · have hv (n : ℕ) : ∃ v, c.vert (n + 1) = .inl v := by
      induction n with | zero => exact ⟨v₁, h1⟩ | succ n ih =>
        obtain ⟨v, hv⟩ := ih; rcases h : c.vert (n + 2) with v' | w'
        · exact ⟨v', rfl⟩
        · have hlen := c.vertexLength_vert (n + 1)
          rw [hv, ((gluedGraph_isChild_inl_inr v₀ w₀ hT hP v w').mp
            (hv ▸ h ▸ c.isChild_succ (n + 1))).1, ← gluedRoot_eq (VP := VP) v₀,
            vertexLength_self] at hlen; omega
    let f : ℕ → VT := fun | 0 => v₀ | n + 1 => (hv n).choose
    have hf : ∀ n, c.vert n = .inl (f n) := fun | 0 => c.vert_zero | n + 1 => (hv n).choose_spec
    exact Or.inl ⟨⟨f, rfl, fun n ↦ (gluedGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mp
      (hf n ▸ hf (n + 1) ▸ c.isChild_succ n)⟩, DescendantChain.ext (funext fun n ↦ (hf n).symm)⟩
  · right; rw [range_gluedInrEmb_eq_sectorCylinder, mem_sectorCylinder_iff_vert,
      gluedGraph_vertexLength_inr hT hP w₀, vertexLength_self, Nat.zero_add]
    have hch := c.isChild_succ 0; rw [c.vert_zero, h1, gluedRoot_eq] at hch
    simpa [h1] using (gluedGraph_isChild_inl_inr v₀ w₀ hT hP v₀ w₁).mp hch

theorem range_gluedInlEmb_eq_compl (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (gluedInlEmb v₀ w₀ hT hP) = (Set.range (gluedInrEmb v₀ w₀ hT hP))ᶜ := by
  ext c; exact ⟨fun h ↦ Set.disjoint_left.mp (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP)
    h, (Set.eq_univ_iff_forall.mp (range_gluedInlEmb_union_range_gluedInrEmb v₀ w₀ hT hP)
    c).resolve_right⟩
theorem measurableSet_range_gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    MeasurableSet (Set.range (gluedInrEmb v₀ w₀ hT hP)) :=
  range_gluedInrEmb_eq_sectorCylinder v₀ w₀ hT hP ▸ measurableSet_sectorCylinder _ _ _
theorem measurableSet_range_gluedInlEmb (hT : T.IsTree) (hP : P.IsTree) :
    MeasurableSet (Set.range (gluedInlEmb v₀ w₀ hT hP)) :=
  range_gluedInlEmb_eq_compl v₀ w₀ hT hP ▸ (measurableSet_range_gluedInrEmb v₀ w₀ hT hP).compl

private lemma gluedInlEmb_preimage_sectorCylinder_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (v : VT) : gluedInlEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (gU hT hP v₀ w₀) (gluedRoot v₀)
      (.inl v) = sectorCylinder hT v₀ v := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    gluedGraph_vertexLength_inl hT hP, gluedInlEmb_vert, Sum.inl.injEq]
private lemma gluedInlEmb_preimage_sectorCylinder_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (w : VP) : gluedInlEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (gU hT hP v₀ w₀) (gluedRoot v₀)
      (.inr w) = ∅ := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    gluedGraph_vertexLength_inr hT hP, gluedInlEmb_vert, Set.mem_empty_iff_false, reduceCtorEq]
private lemma gluedInrEmb_preimage_sectorCylinder_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (w : VP) : gluedInrEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (gU hT hP v₀ w₀) (gluedRoot v₀)
      (.inr w) = sectorCylinder hP w₀ w := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    gluedGraph_vertexLength_inr hT hP, gluedInrEmb_vert_succ, Sum.inr.injEq]
private lemma gluedInrEmb_preimage_sectorCylinder_inl_ne {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    {v : VT} (hv : v ≠ v₀) : gluedInrEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (gU hT hP v₀ w₀)
      (gluedRoot v₀) (.inl v) = ∅ := by
  ext c; rw [Set.mem_preimage, mem_sectorCylinder_iff_vert, gluedGraph_vertexLength_inl hT hP]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hT.vertexLength_pos_of_ne hv).ne'; simp [hk]

theorem continuous_gluedInlEmb (hT : T.IsTree) (hP : P.IsTree) :
    Continuous (gluedInlEmb v₀ w₀ hT hP) := by
  refine continuous_generateFrom_iff.mpr ?_; rintro s ⟨v | w, rfl⟩
  · rw [gluedInlEmb_preimage_sectorCylinder_inl]; exact isOpen_sectorCylinder hT v₀ v
  · rw [gluedInlEmb_preimage_sectorCylinder_inr]; exact isOpen_empty
theorem continuous_gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Continuous (gluedInrEmb v₀ w₀ hT hP) := by
  classical
  refine continuous_generateFrom_iff.mpr ?_; rintro s ⟨v | w, rfl⟩
  · by_cases hv : v = v₀
    · subst hv; rw [show gluedInrEmb v w₀ hT hP ⁻¹' sectorCylinder (gU hT hP v w₀) (gluedRoot v)
        (.inl v) = Set.univ by ext c; rw [Set.mem_preimage, mem_sectorCylinder_iff_vert,
        gluedGraph_vertexLength_inl hT hP, vertexLength_self]; simp]; exact isOpen_univ
    · rw [gluedInrEmb_preimage_sectorCylinder_inl_ne hT hP hv]; exact isOpen_empty
  · rw [gluedInrEmb_preimage_sectorCylinder_inr]; exact isOpen_sectorCylinder hP w₀ w
theorem measurable_gluedInlEmb (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] : Measurable (gluedInlEmb v₀ w₀ hT hP) :=
  (continuous_gluedInlEmb v₀ w₀ hT hP).measurable
theorem measurable_gluedInrEmb (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] : Measurable (gluedInrEmb v₀ w₀ hT hP) :=
  (continuous_gluedInrEmb v₀ w₀ hT hP).measurable

/-- Canonical homeomorphism `DescendantChain hT v₀ ⊕ DescendantChain hP w₀ ≃ₜ DescendantChain U`.
-/
def gluedSumEquiv (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite] [P.LocallyFinite] :
    DescendantChain hT v₀ ⊕ DescendantChain hP w₀ ≃ₜ
      DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀) :=
  ((continuous_gluedInlEmb v₀ w₀ hT hP).sumElim
    (continuous_gluedInrEmb v₀ w₀ hT hP)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun
      | .inl _, .inl _, h => congrArg Sum.inl (gluedInlEmb_injective v₀ w₀ hT hP h)
      | .inl x, .inr y, h => (Set.disjoint_left.mp
          (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP) ⟨x, rfl⟩ ⟨y, h.symm⟩).elim
      | .inr x, .inl y, h => (Set.disjoint_left.mp
          (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP) ⟨y, rfl⟩ ⟨x, h⟩).elim
      | .inr _, .inr _, h => congrArg Sum.inr (gluedInrEmb_injective v₀ w₀ hT hP h), fun c ↦ by
      rcases Set.eq_univ_iff_forall.mp (range_gluedInlEmb_union_range_gluedInrEmb v₀ w₀ hT hP) c
        with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> [exact ⟨.inl x, rfl⟩; exact ⟨.inr y, rfl⟩]⟩)
@[simp] theorem gluedSumEquiv_inl (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (x : DescendantChain hT v₀) :
    gluedSumEquiv v₀ w₀ hT hP (.inl x) = gluedInlEmb v₀ w₀ hT hP x := by rfl
@[simp] theorem gluedSumEquiv_inr (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (y : DescendantChain hP w₀) :
    gluedSumEquiv v₀ w₀ hT hP (.inr y) = gluedInrEmb v₀ w₀ hT hP y := by rfl
@[simp] theorem gluedSumEquiv_symm_inl (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (x : DescendantChain hT v₀) :
    (gluedSumEquiv v₀ w₀ hT hP).symm (gluedInlEmb v₀ w₀ hT hP x) = .inl x := by
  rw [← gluedSumEquiv_inl v₀ w₀ hT hP x, Homeomorph.symm_apply_apply]
@[simp] theorem gluedSumEquiv_symm_inr (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (y : DescendantChain hP w₀) :
    (gluedSumEquiv v₀ w₀ hT hP).symm (gluedInrEmb v₀ w₀ hT hP y) = .inr y := by
  rw [← gluedSumEquiv_inr v₀ w₀ hT hP y, Homeomorph.symm_apply_apply]

section GluedMeasure
variable (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
  (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

private abbrev gMeas {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty) :=
  inheritanceMeasure (gU hT hP v₀ w₀) (gluedRoot v₀)
    (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)

private lemma glued_measure_eq_sum :
    gMeas hT hP v₀ w₀ hneT hneP = (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) /
        (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)) •
        (inheritanceMeasure hT v₀ hneT).map (gluedInlEmb v₀ w₀ hT hP) +
      (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)⁻¹ •
        (inheritanceMeasure hP w₀ hneP).map (gluedInrEmb v₀ w₀ hT hP) := by
  classical
  let q : ℝ≥0∞ := (hT.childrenFinset v₀ v₀).card
  let ν : Measure (gChain hT hP v₀ w₀) := (q / (q + 1)) • (inheritanceMeasure hT v₀ hneT).map
    (gluedInlEmb v₀ w₀ hT hP) + (q + 1)⁻¹ • (inheritanceMeasure hP w₀ hneP).map
    (gluedInrEmb v₀ w₀ hT hP)
  have hsum : q / (q + 1) + (q + 1)⁻¹ = 1 := by rw [← one_div, ← ENNReal.add_div,
    ENNReal.div_self (by simp) (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, by simp⟩)]
  have huniv : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.map_apply
    (measurable_gluedInlEmb v₀ w₀ hT hP) .univ, Measure.map_apply
    (measurable_gluedInrEmb v₀ w₀ hT hP) .univ, hsum]⟩
  refine (inheritanceMeasure_eq_of_cylinder (gU hT hP v₀ w₀) (gluedRoot v₀)
    (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP) ν fun u ↦ ?_).symm
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_gluedInlEmb v₀ w₀ hT hP)
      (measurableSet_sectorCylinder (gU hT hP v₀ w₀) _ u),
    Measure.map_apply (measurable_gluedInrEmb v₀ w₀ hT hP)
      (measurableSet_sectorCylinder (gU hT hP v₀ w₀) _ u)]
  rcases u with v | w
  · by_cases hv : v = v₀
    · subst hv; rw [← gluedRoot_eq (VP := VP) v, sectorCylinder_root]; simp [hsum]
    · have hv0 : v₀ ∈ strictAncestorFinset hT v₀ v :=
        (mem_strictAncestorFinset_iff hT v₀).mpr ⟨hT.isAncestor_root v₀ v, Ne.symm hv⟩
      have hq0 : q ≠ 0 := let ⟨c₀, hc₀⟩ := hneT v₀; Nat.cast_ne_zero.mpr
        (Finset.card_ne_zero.mpr ⟨c₀, hT.mem_childrenFinset_iff.mpr hc₀⟩)
      have hroot : (((gU hT hP v₀ w₀).childrenFinset (gluedRoot v₀) (.inl v₀)).card : ℝ≥0∞) =
          q + 1 := by
        simpa [q, gluedRoot_eq] using
          congrArg (Nat.cast : ℕ → ℝ≥0∞) (gluedChildrenFinset_root_card v₀ w₀ hT hP)
      rw [gluedInlEmb_preimage_sectorCylinder_inl hT hP,
        gluedInrEmb_preimage_sectorCylinder_inl_ne hT hP hv, measure_empty, mul_zero, add_zero,
        inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder,
        strictAncestorFinset_glued_inl hT hP,
        ← Finset.mul_prod_erase _ _ (Finset.mem_image_of_mem Sum.inl hv0),
        ← Finset.mul_prod_erase _ _ hv0, hroot,
        show ((strictAncestorFinset hT v₀ v).image (Sum.inl : VT → VT ⊕ VP)).erase (.inl v₀) =
          ((strictAncestorFinset hT v₀ v).erase v₀).image Sum.inl by
          ext (a | b) <;> simp [and_comm],
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h), show (q + 1)⁻¹ = (q / (q + 1)) * q⁻¹
          by rw [div_eq_mul_inv, mul_comm q _, mul_assoc, ENNReal.mul_inv_cancel hq0
            (ENNReal.natCast_ne_top _), mul_one], mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [show (gU hT hP v₀ w₀).childrenFinset (gluedRoot v₀) (.inl a) =
          (hT.childrenFinset v₀ a).image Sum.inl by ext (v' | w') <;> simp
          [IsTree.mem_childrenFinset_iff, gluedGraph_isChild_inl_inl v₀ w₀ hT hP,
          gluedGraph_isChild_inl_inr v₀ w₀ hT hP, (Finset.mem_erase.mp ha).1],
        Finset.card_image_of_injective _ Sum.inl_injective]
  · rw [gluedInlEmb_preimage_sectorCylinder_inr hT hP,
      gluedInrEmb_preimage_sectorCylinder_inr hT hP, measure_empty, mul_zero, zero_add,
      inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder,
      strictAncestorFinset_glued_inr hT hP, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h), ← gluedRoot_eq (VP := VP) v₀,
      gluedChildrenFinset_root_card v₀ w₀ hT hP]
    exact congrArg₂ (· * ·) (by simp [q]) (Finset.prod_congr rfl fun a _ ↦ by
      rw [show (gU hT hP v₀ w₀).childrenFinset (gluedRoot v₀) (.inr a) =
          (hP.childrenFinset w₀ a).image Sum.inr by ext (v' | w') <;> simp
          [IsTree.mem_childrenFinset_iff, gluedGraph_isChild_inr_inl v₀ w₀ hT hP,
          gluedGraph_isChild_inr_inr v₀ w₀ hT hP],
        Finset.card_image_of_injective _ Sum.inr_injective])

private lemma restrict_add_smul_map_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) {f₁ : α → γ} {f₂ : β → γ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hm : MeasurableSet (Set.range f₁))
    (hd : Disjoint (Set.range f₁) (Set.range f₂)) (c₁ c₂ : ℝ≥0∞) :
    (c₁ • μ₁.map f₁ + c₂ • μ₂.map f₂).restrict (Set.range f₁) = c₁ • μ₁.map f₁ :=
  Measure.ext fun s hs ↦ by
    have hpre : f₂ ⁻¹' (s ∩ Set.range f₁) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hb ↦ Set.disjoint_left.mp hd hb.2 ⟨_, rfl⟩
    simp [Measure.restrict_apply hs, Measure.map_apply hf₁, Measure.map_apply hf₂,
      hs.inter hm, hs, hpre]

theorem inheritanceMeasure_glued_restrict_inl :
    (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
        (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (gluedInlEmb v₀ w₀ hT hP)) =
      (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) /
        (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)) •
        (inheritanceMeasure hT v₀ hneT).map (gluedInlEmb v₀ w₀ hT hP) := by
  change (gMeas hT hP v₀ w₀ hneT hneP).restrict _ = _; rw [glued_measure_eq_sum]
  exact restrict_add_smul_map_left _ _ (measurable_gluedInlEmb v₀ w₀ hT hP)
    (measurable_gluedInrEmb v₀ w₀ hT hP) (measurableSet_range_gluedInlEmb v₀ w₀ hT hP)
    (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP) _ _
theorem inheritanceMeasure_glued_restrict_inr :
    (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
        (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (gluedInrEmb v₀ w₀ hT hP)) =
      (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)⁻¹ •
        (inheritanceMeasure hP w₀ hneP).map (gluedInrEmb v₀ w₀ hT hP) := by
  change (gMeas hT hP v₀ w₀ hneT hneP).restrict _ = _; rw [glued_measure_eq_sum, add_comm]
  exact restrict_add_smul_map_left _ _ (measurable_gluedInrEmb v₀ w₀ hT hP)
    (measurable_gluedInlEmb v₀ w₀ hT hP) (measurableSet_range_gluedInrEmb v₀ w₀ hT hP)
    (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP).symm _ _
theorem inheritanceMeasure_glued_range_inr :
    inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
        (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP) (Set.range (gluedInrEmb v₀ w₀ hT hP)) =
      (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)⁻¹ := by
  rw [← Measure.restrict_apply_univ, inheritanceMeasure_glued_restrict_inr v₀ w₀ hT hP hneT hneP,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_gluedInrEmb v₀ w₀ hT hP) .univ]; simp
theorem inheritanceMeasure_glued_range_inl :
    inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
        (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP) (Set.range (gluedInlEmb v₀ w₀ hT hP)) =
      ((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) /
        (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1) := by
  rw [← Measure.restrict_apply_univ, inheritanceMeasure_glued_restrict_inl v₀ w₀ hT hP hneT hneP,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_gluedInlEmb v₀ w₀ hT hP) .univ]; simp
theorem inheritanceMeasure_glued_child_root {u : VT ⊕ VP}
    (hu : (isTree_gluedGraph hT hP v₀ w₀).IsChild (gluedRoot v₀) (gluedRoot v₀) u) :
    inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
        (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)
        (sectorCylinder (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀) u) =
      (((hT.childrenFinset v₀ v₀).card : ℝ≥0∞) + 1)⁻¹ := by
  classical
  rw [inheritanceMeasure_sectorCylinder, strictAncestorFinset_of_isChild _ _ hu,
    strictAncestorFinset_root, Finset.prod_insert (by simp), Finset.prod_empty, mul_one,
    gluedChildrenFinset_root_card v₀ w₀ hT hP]; simp
end GluedMeasure
end GluedTree

/-! ### 2. Modified ultrametric $\Delta_{\mathcal{U}}$ and Boltzmann statistics -/

private lemma root_childrenFinset_pos {VT : Type*} {T : SimpleGraph VT} (hT : T.IsTree) (v₀ : VT)
    [T.LocallyFinite] (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty) :
    0 < (hT.childrenFinset v₀ v₀).card :=
  let ⟨c₀, hc₀⟩ := hneT v₀; Finset.card_pos.mpr ⟨c₀, hT.mem_childrenFinset_iff.mpr hc₀⟩

section GluedDeltaAndBoltzmann
variable {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
variable (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP)

/-- Number of particle coordinates $N_{\mathcal{P}}(\vec{\mathbf{x}})$ in $\mathcal{P}$. -/
def numInP {N : ℕ} (v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    ℕ := ∑ i : Fin N, (Set.range (gluedInrEmb v₀ w₀ hT hP)).indicator (fun _ ↦ 1) (v i)
theorem numInP_def {N : ℕ}
    (v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    numInP hT hP v₀ w₀ v =
      ∑ i : Fin N, (Set.range (gluedInrEmb v₀ w₀ hT hP)).indicator (fun _ ↦ 1) (v i) := by rfl
theorem numInP_eq_card_filter {N : ℕ}
    [DecidablePred (· ∈ Set.range (gluedInrEmb v₀ w₀ hT hP))]
    (v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    numInP hT hP v₀ w₀ v =
      (Finset.univ.filter fun i ↦ v i ∈ Set.range (gluedInrEmb v₀ w₀ hT hP)).card := by
  classical
  rw [numInP_def, Finset.card_filter]; simp only [Set.indicator_apply]
private lemma numInP_le {N : ℕ} (v : Fin N → gChain hT hP v₀ w₀) : numInP hT hP v₀ w₀ v ≤ N := by
  classical
  simpa [numInP_eq_card_filter] using (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

variable [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
variable (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

/-- Modified ultrametric $\Delta_{\mathcal{U}}$ (`randomtree.tex:310–313`). -/
def gluedDelta (x y : DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) : ℝ :=
  Sum.elim (fun x' ↦ Sum.elim (fun y' ↦ treeDist hT v₀ hneT x' y') (fun _ ↦ 1)
    ((gluedSumEquiv v₀ w₀ hT hP).symm y))
    (fun x' ↦ Sum.elim (fun _ ↦ 1) (fun y' ↦ ((hT.childrenFinset v₀ v₀).card : ℝ)⁻¹ *
      treeDist hP w₀ hneP x' y') ((gluedSumEquiv v₀ w₀ hT hP).symm y))
    ((gluedSumEquiv v₀ w₀ hT hP).symm x)

@[simp] theorem gluedDelta_inl_inl (x' y' : DescendantChain hT v₀) :
    gluedDelta hT hP v₀ w₀ hneT hneP (gluedInlEmb v₀ w₀ hT hP x') (gluedInlEmb v₀ w₀ hT hP y') =
      treeDist hT v₀ hneT x' y' := by simp [gluedDelta]
@[simp] theorem gluedDelta_inr_inr (x' y' : DescendantChain hP w₀) :
    gluedDelta hT hP v₀ w₀ hneT hneP (gluedInrEmb v₀ w₀ hT hP x') (gluedInrEmb v₀ w₀ hT hP y') =
      ((hT.childrenFinset v₀ v₀).card : ℝ)⁻¹ * treeDist hP w₀ hneP x' y' := by simp [gluedDelta]
@[simp] theorem gluedDelta_inl_inr (x' : DescendantChain hT v₀) (y' : DescendantChain hP w₀) :
    gluedDelta hT hP v₀ w₀ hneT hneP (gluedInlEmb v₀ w₀ hT hP x') (gluedInrEmb v₀ w₀ hT hP y') =
      1 := by simp [gluedDelta]
@[simp] theorem gluedDelta_inr_inl (x' : DescendantChain hP w₀) (y' : DescendantChain hT v₀) :
    gluedDelta hT hP v₀ w₀ hneT hneP (gluedInrEmb v₀ w₀ hT hP x') (gluedInlEmb v₀ w₀ hT hP y') =
      1 := by simp [gluedDelta]

theorem gluedDelta_nonneg (x y : DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    0 ≤ gluedDelta hT hP v₀ w₀ hneT hneP x y := by
  cases hx : (gluedSumEquiv v₀ w₀ hT hP).symm x <;> cases hy : (gluedSumEquiv v₀ w₀ hT hP).symm y
    <;> simp [gluedDelta, hx, hy, treeDist_nonneg, mul_nonneg]
theorem gluedDelta_le_one (x y : DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    gluedDelta hT hP v₀ w₀ hneT hneP x y ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ ((hT.childrenFinset v₀ v₀).card : ℝ) := by
    exact_mod_cast root_childrenFinset_pos hT v₀ hneT
  cases hx : (gluedSumEquiv v₀ w₀ hT hP).symm x <;> cases hy : (gluedSumEquiv v₀ w₀ hT hP).symm y
    <;> simp only [gluedDelta, hx, hy, Sum.elim_inl, Sum.elim_inr] <;> first
    | exact treeDist_le_one hT v₀ hneT _ _ | exact le_rfl
    | simpa using mul_le_mul (inv_le_one_of_one_le₀ hq1) (treeDist_le_one hP w₀ hneP _ _)
        (treeDist_nonneg hP w₀ hneP _ _) zero_le_one
theorem gluedDelta_symm (x y : DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    gluedDelta hT hP v₀ w₀ hneT hneP x y = gluedDelta hT hP v₀ w₀ hneT hneP y x := by
  cases hx : (gluedSumEquiv v₀ w₀ hT hP).symm x <;> cases hy : (gluedSumEquiv v₀ w₀ hT hP).symm y
    <;> simp [gluedDelta, hx, hy, treeDist_symm]
theorem gluedDelta_triangle_max
    (x y z : DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :
    gluedDelta hT hP v₀ w₀ hneT hneP x z ≤
      max (gluedDelta hT hP v₀ w₀ hneT hneP x y) (gluedDelta hT hP v₀ w₀ hneT hneP y z) := by
  have hle := gluedDelta_le_one hT hP v₀ w₀ hneT hneP x z
  have hq : 0 ≤ ((hT.childrenFinset v₀ v₀).card : ℝ)⁻¹ := by positivity
  cases hx : (gluedSumEquiv v₀ w₀ hT hP).symm x <;> cases hy : (gluedSumEquiv v₀ w₀ hT hP).symm y
    <;> cases hz : (gluedSumEquiv v₀ w₀ hT hP).symm z <;>
    simp only [gluedDelta, hx, hy, hz, Sum.elim_inl, Sum.elim_inr] at hle ⊢ <;> first
    | exact treeDist_triangle_max hT v₀ hneT _ _ _ | exact le_max_left _ _
    | exact le_max_right _ _ | exact hle.trans (le_max_left _ _)
    | exact (mul_max_of_nonneg _ _ hq).symm ▸
        mul_le_mul_of_nonneg_left (treeDist_triangle_max hP w₀ hneP _ _ _) hq

theorem continuous_gluedDelta :
    Continuous (Function.uncurry (gluedDelta hT hP v₀ w₀ hneT hneP)) := by
  let e := ((gluedSumEquiv v₀ w₀ hT hP).prodCongr (gluedSumEquiv v₀ w₀ hT hP)).symm.trans
    ((Homeomorph.sumProdDistrib (X := DescendantChain hT v₀) (Y := DescendantChain hP w₀)
      (Z := DescendantChain hT v₀ ⊕ DescendantChain hP w₀)).trans
      (Homeomorph.prodSumDistrib.sumCongr Homeomorph.prodSumDistrib))
  rw [show Function.uncurry (gluedDelta hT hP v₀ w₀ hneT hneP) =
      (Sum.elim (Sum.elim (fun p ↦ treeDist hT v₀ hneT p.1 p.2) (fun _ ↦ 1))
        (Sum.elim (fun _ ↦ 1) (fun p ↦ ((hT.childrenFinset v₀ v₀).card : ℝ)⁻¹ *
          treeDist hP w₀ hneP p.1 p.2))) ∘ e by
    ext ⟨x, y⟩; dsimp [e]; cases hx : (gluedSumEquiv v₀ w₀ hT hP).symm x <;>
      cases hy : (gluedSumEquiv v₀ w₀ hT hP).symm y <;>
      simp only [gluedDelta, hx, hy, Sum.elim_inl, Sum.elim_inr] <;> rfl]
  exact (((continuous_treeDist hT v₀ hneT).sumElim continuous_const).sumElim
    (continuous_const.sumElim (continuous_const.mul (continuous_treeDist hP w₀ hneP)))).comp
    e.continuous
theorem measurable_gluedDelta :
    Measurable (Function.uncurry (gluedDelta hT hP v₀ w₀ hneT hneP)) :=
  (continuous_gluedDelta hT hP v₀ w₀ hneT hneP).measurable

/-- Canonical partition function $Z_{N, \mathcal{U}}(\beta)$ (`randomtree.tex:321`). -/
def gluedCanonicalPartition (N : ℕ) (β : ℝ) : ℝ :=
  (N ! : ℝ)⁻¹ * ∫ v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀),
    boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β v
    ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
      (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP))
theorem gluedCanonicalPartition_def (N : ℕ) (β : ℝ) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β = (N ! : ℝ)⁻¹ *
      ∫ v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀),
        boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
          (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)) := by rfl

/-- Canonical Boltzmann probability measure on $\mathcal{U}^N$ (`randomtree.tex:317`). -/
def gluedBoltzmannMeasure (N : ℕ) (β : ℝ) :
    Measure (Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)) :=
  ((N ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β))⁻¹) •
    ((Measure.pi fun _ ↦ inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
      (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).withDensity fun v ↦
      ENNReal.ofReal (boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β v))
theorem gluedBoltzmannMeasure_def (N : ℕ) (β : ℝ) :
    gluedBoltzmannMeasure hT hP v₀ w₀ hneT hneP N β =
      ((N ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β))⁻¹) •
        ((Measure.pi fun _ ↦ inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
          (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).withDensity fun v ↦
          ENNReal.ofReal (boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β v)) := by rfl

/-- Expected particle count $\mathbb{E}[N_{\mathcal{P}}]$ in $\mathcal{P}$
(`randomtree.tex:324`). -/
def expectedNumInP (N : ℕ) (β : ℝ) : ℝ :=
  ∫ v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀),
    (numInP hT hP v₀ w₀ v : ℝ) ∂(gluedBoltzmannMeasure hT hP v₀ w₀ hneT hneP N β)
theorem expectedNumInP_def (N : ℕ) (β : ℝ) :
    expectedNumInP hT hP v₀ w₀ hneT hneP N β =
      ∫ v : Fin N → DescendantChain (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀),
        (numInP hT hP v₀ w₀ v : ℝ) ∂(gluedBoltzmannMeasure hT hP v₀ w₀ hneT hneP N β) := by rfl
end GluedDeltaAndBoltzmann

/-! ### 3. Exact factorization and `thm: quadratic recursion` -/
section FactorizationAndQuadratic
variable {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
variable (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
variable (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

private abbrev gDelta {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty) := gluedDelta hT hP v₀ w₀ hneT hneP

private lemma boltzmannKernel_eq_prod_subset {N : ℕ} {X : Type*} (S_P S_T : Set X) (d : X → X → ℝ)
    (β : ℝ) (hd_one : ∀ x ∈ S_P, ∀ y ∈ S_T, d x y = 1 ∧ d y x = 1) (A : Finset (Fin N))
    (hB : Aᶜ.card = N - A.card) {v : Fin N → X} (hvP : ∀ i ∈ A, v i ∈ S_P)
    (hvT : ∀ i ∉ A, v i ∈ S_T) :
    boltzmannKernel d β v =
      boltzmannKernel d β (fun i : Fin A.card ↦ v (A.orderIsoOfFin rfl i).1) *
        boltzmannKernel d β (fun j : Fin (N - A.card) ↦ v (Aᶜ.orderIsoOfFin hB j).1) := by
  classical
  have hS {k : ℕ} (S : Finset (Fin N)) (e : Fin k ≃o S) :
      ∏ p ∈ (finPairs N).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S), (d (v p.2) (v p.1)) ^ β =
        boltzmannKernel d β (fun i ↦ v (e i).1) :=
    (Finset.prod_bij (fun p _ ↦ ((e p.1).1, (e p.2).1)) (fun p hp ↦ Finset.mem_filter.mpr
      ⟨mem_finPairs.mpr (e.lt_iff_lt.mpr (mem_finPairs.mp hp)), (e p.1).2, (e p.2).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (e.toEquiv.injective (Subtype.ext (Prod.mk.inj h).1))
        (e.toEquiv.injective (Subtype.ext (Prod.mk.inj h).2))) (fun q hq ↦ by
      obtain ⟨hlt, h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(e.symm ⟨q.1, h1⟩, e.symm ⟨q.2, h2⟩), mem_finPairs.mpr (e.symm.lt_iff_lt.mpr
        (mem_finPairs.mp hlt)), by simp⟩) (fun _ _ ↦ rfl)).symm
  change ∏ p ∈ finPairs N, (d (v p.2) (v p.1)) ^ β = _
  rw [← Finset.prod_filter_mul_prod_filter_not (finPairs N) (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A),
    hS A (A.orderIsoOfFin rfl), ← Finset.prod_filter_mul_prod_filter_not
      ((finPairs N).filter fun p ↦ ¬(p.1 ∈ A ∧ p.2 ∈ A)) (fun p ↦ p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ),
    show ((finPairs N).filter fun p ↦ ¬(p.1 ∈ A ∧ p.2 ∈ A)).filter (fun p ↦ p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ)
      = (finPairs N).filter (fun p ↦ p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ) by ext p; simp; tauto,
    hS Aᶜ (Aᶜ.orderIsoOfFin hB), Finset.prod_eq_one fun p hp ↦ ?_, mul_one]
  simp only [Finset.mem_filter, Finset.mem_compl] at hp
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> first
    | exact (hp.1.2 ⟨h1, h2⟩).elim | exact (hp.2 ⟨h1, h2⟩).elim
    | rw [(hd_one _ (hvP _ h1) _ (hvT _ h2)).2, Real.one_rpow]
    | rw [(hd_one _ (hvP _ h2) _ (hvT _ h1)).1, Real.one_rpow]

private lemma twoSector_weighted_integral_eq {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S_P S_T : Set X) (hP_meas : MeasurableSet S_P)
    (hT_meas : MeasurableSet S_T) (hdisj : Disjoint S_P S_T) (hcover : S_P ∪ S_T = Set.univ)
    (d : X → X → ℝ) (β : ℝ) (hd_one : ∀ x ∈ S_P, ∀ y ∈ S_T, d x y = 1 ∧ d y x = 1) (w : ℕ → ℝ)
    (h_int : Integrable (fun v : Fin N → X ↦
      w (∑ i : Fin N, S_P.indicator (fun _ ↦ 1) (v i)) * boltzmannKernel d β v)
      (Measure.pi fun _ ↦ μ)) :
    (N ! : ℝ)⁻¹ * ∫ v : Fin N → X, w (∑ i : Fin N, S_P.indicator (fun _ ↦ 1) (v i)) *
        boltzmannKernel d β v ∂(Measure.pi fun _ ↦ μ) =
      ∑ n ∈ Finset.range (N + 1), w n * ((n ! : ℝ)⁻¹ * ∫ y : Fin n → X, boltzmannKernel d β y
        ∂(Measure.pi fun _ ↦ μ.restrict S_P)) * (((N - n)! : ℝ)⁻¹ * ∫ z : Fin (N - n) → X,
        boltzmannKernel d β z ∂(Measure.pi fun _ ↦ μ.restrict S_T)) := by
  classical
  let E (A : Finset (Fin N)) : Set (Fin N → X) := Set.univ.pi fun i ↦ if i ∈ A then S_P else S_T
  have hE_disj : (↑(Finset.univ : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Pairwise
      (Function.onFun Disjoint E) := fun A₁ _ A₂ _ hne ↦ Set.disjoint_left.mpr fun v h1 h2 ↦ by
    obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr hne
    have hv1 := h1 i trivial; have hv2 := h2 i trivial; dsimp only [E] at hv1 hv2
    rcases Finset.mem_symmDiff.mp hi with ⟨a, b⟩ | ⟨a, b⟩
    · exact Set.disjoint_left.mp hdisj (by simpa [a] using hv1) (by simpa [b] using hv2)
    · exact Set.disjoint_left.mp hdisj (by simpa [a] using hv2) (by simpa [b] using hv1)
  have hE_cover : (⋃ A ∈ (Finset.univ : Finset (Finset (Fin N))), E A) = Set.univ := by
    ext v; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true, E,
      Set.mem_pi]; refine ⟨Finset.univ.filter (v · ∈ S_P), fun i _ ↦ ?_⟩
    split_ifs with h
    · exact (Finset.mem_filter.mp h).2
    · exact (hcover ▸ Set.mem_univ (v i) : v i ∈ S_P ∪ S_T).resolve_left fun hp ↦
        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hterm (A : Finset (Fin N)) :
      ∫ v in E A, w (∑ i : Fin N, S_P.indicator (fun _ ↦ 1) (v i)) * boltzmannKernel d β v
        ∂(Measure.pi fun _ ↦ μ) = w A.card * (∫ y : Fin A.card → X, boltzmannKernel d β y
          ∂(Measure.pi fun _ ↦ μ.restrict S_P)) * (∫ z : Fin (N - A.card) → X,
          boltzmannKernel d β z ∂(Measure.pi fun _ ↦ μ.restrict S_T)) := by
    let S_i : Fin N → Set X := fun i ↦ if i ∈ A then S_P else S_T; let ν i := μ.restrict (S_i i)
    rw [show E A = Set.univ.pi S_i from rfl, Measure.restrict_pi_pi]
    have hB : Aᶜ.card = N - A.card := by simpa using Finset.card_compl A
    let eA : Fin A.card ⊕ Fin (N - A.card) ≃ Fin N :=
      (Equiv.sumCongr (A.orderIsoOfFin rfl).toEquiv ((Aᶜ.orderIsoOfFin hB).toEquiv.trans
        (Equiv.subtypeEquivRight fun i ↦ by simp))).trans (Equiv.Set.sumCompl (A : Set (Fin N)))
    let Φ : (Fin A.card → X) × (Fin (N - A.card) → X) ≃ᵐ (Fin N → X) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ X)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ X) eA)
    have hmp : MeasurePreserving Φ ((Measure.pi fun _ ↦ μ.restrict S_P).prod
        (Measure.pi fun _ ↦ μ.restrict S_T)) (Measure.pi ν) := by
      rw [show (fun _ ↦ μ.restrict S_P) = fun i ↦ ν (eA (.inl i)) from funext fun i ↦ by
          have hi : eA (.inl i) ∈ A := (A.orderIsoOfFin rfl i).2; simp [ν, S_i, hi],
        show (fun _ ↦ μ.restrict S_T) = fun j ↦ ν (eA (.inr j)) from funext fun j ↦ by
          have hj : eA (.inr j) ∉ A := Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hB j).2
          simp [ν, S_i, hj]]
      exact (measurePreserving_piCongrLeft ν eA).comp
        (measurePreserving_sumPiEquivProdPi fun k ↦ ν (eA k)).symm
    have hall (i : Fin N) : ∀ᵐ v : Fin N → X ∂(Measure.pi ν), v i ∈ S_i i := by
      have hSi : MeasurableSet (S_i i) := by dsimp [S_i]; split_ifs <;> assumption
      rw [ae_iff, show {v : Fin N → X | ¬ v i ∈ S_i i} = Set.univ.pi (Function.update
          (fun _ ↦ Set.univ) i (S_i i)ᶜ) by ext v; simp [Function.update_apply], Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ν, hSi.compl])
    have hae_fn : ∀ᵐ v : Fin N → X ∂(Measure.pi ν), w (∑ i : Fin N, S_P.indicator (fun _ ↦ 1)
        (v i)) * boltzmannKernel d β v = w A.card * (boltzmannKernel d β (fun i : Fin A.card ↦
        v (A.orderIsoOfFin rfl i).1) * boltzmannKernel d β (fun j : Fin (N - A.card) ↦
        v (Aᶜ.orderIsoOfFin hB j).1)) := by
      filter_upwards [ae_all_iff.mpr hall] with v hv
      have hvP : ∀ i ∈ A, v i ∈ S_P := fun i hi ↦ by simpa [S_i, hi] using hv i
      have hvT : ∀ i ∉ A, v i ∈ S_T := fun i hi ↦ by simpa [S_i, hi] using hv i
      have hite i : S_P.indicator (fun _ ↦ (1 : ℕ)) (v i) = if i ∈ A then 1 else 0 := by
        by_cases hi : i ∈ A <;> simp [hi, hvP, hvT, Set.disjoint_left.mp hdisj.symm]
      rw [show (∑ i : Fin N, S_P.indicator (fun _ ↦ (1 : ℕ)) (v i)) = A.card by simp [hite]]
      exact congrArg (w A.card * ·)
        (boltzmannKernel_eq_prod_subset S_P S_T d β hd_one A hB hvP hvT)
    have hΦ p k : (Φ p) (eA k) = Sum.elim p.1 p.2 k := by
      dsimp only [Φ]; rw [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply]; rfl
    rw [integral_congr_ae hae_fn, ← hmp.integral_comp']
    simp_rw [show ∀ p i, (Φ p) (A.orderIsoOfFin rfl i).1 = p.1 i from fun p i ↦ hΦ p (.inl i),
      show ∀ p j, (Φ p) (Aᶜ.orderIsoOfFin hB j).1 = p.2 j from fun p j ↦ hΦ p (.inr j),
      ← mul_assoc, integral_prod_mul (f := fun y : Fin A.card → X ↦ w A.card *
      boltzmannKernel d β y) (g := fun z : Fin (N - A.card) → X ↦ boltzmannKernel d β z),
      integral_const_mul]
  rw [← setIntegral_univ, ← hE_cover, integral_biUnion_finset Finset.univ
    (fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> assumption) hE_disj
    (fun _ _ ↦ h_int.integrableOn), Finset.sum_congr rfl fun A _ ↦ hterm A,
    ← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hmul : (N.choose n : ℝ) * (n ! : ℝ) * ((N - n)! : ℝ) = (N ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rw [Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2], Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc ((N ! : ℝ)⁻¹), show (N ! : ℝ)⁻¹ * (N.choose n : ℝ) =
      (n ! : ℝ)⁻¹ * ((N - n)! : ℝ)⁻¹ by field_simp; linarith]; ring

private lemma boltzmannKernel_gluedDelta_inl {n : ℕ} (β : ℝ) (y : Fin n → DescendantChain hT v₀) :
    boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β (fun i ↦ gluedInlEmb v₀ w₀ hT hP (y i)) =
      boltzmannKernel (treeDist hT v₀ hneT) β y :=
  Finset.prod_congr rfl fun _ _ ↦ by dsimp only [gDelta]; rw [gluedDelta_inl_inl]

private lemma boltzmannKernel_gluedDelta_inr {n : ℕ} (β : ℝ) (y : Fin n → DescendantChain hP w₀) :
    boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β (fun i ↦ gluedInrEmb v₀ w₀ hT hP (y i)) =
      ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ)) *
        boltzmannKernel (treeDist hP w₀ hneP) β y := by
  have hq : 0 ≤ ((hT.childrenFinset v₀ v₀).card : ℝ) := by positivity
  change ∏ p ∈ finPairs n, _ = _ * ∏ p ∈ finPairs n, _
  simp_rw [gDelta, gluedDelta_inr_inr, Real.mul_rpow (inv_nonneg.mpr hq)
    (treeDist_nonneg hP w₀ hneP _ _), Real.inv_rpow hq, ← Real.rpow_neg hq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_finPairs, ← Real.rpow_natCast,
    ← Real.rpow_mul hq]

private lemma pi_restrict_map_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) [IsFiniteMeasure μA] (emb : α → β) (h_emb : Measurable emb) (c : ℝ≥0∞)
    (ν : Measure β) [IsFiniteMeasure ν] (h_eq : ν = c • μA.map emb) (n : ℕ)
    (f : (Fin n → β) → ℝ) (hf : Measurable f) :
    ∫ y : Fin n → β, f y ∂(Measure.pi fun _ ↦ ν) =
      c.toReal ^ n * ∫ x : Fin n → α, f (fun i ↦ emb (x i)) ∂(Measure.pi fun _ ↦ μA) := by
  have hpi : (Measure.pi fun _ : Fin n ↦ ν) = (c ^ n) • (Measure.pi fun _ : Fin n ↦ μA.map emb) :=
    Measure.pi_eq fun s _ ↦ by simp [h_eq, Measure.pi_pi, Finset.prod_mul_distrib]
  have hm : Measurable fun x : Fin n → α ↦ fun i ↦ emb (x i) :=
    Measurable.of_eval fun i ↦ h_emb.comp (measurable_pi_apply i)
  rw [hpi, integral_smul_measure, ← Measure.pi_map_pi fun _ ↦ h_emb.aemeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable, smul_eq_mul, ENNReal.toReal_pow]

private lemma glued_inr_sector_eq (n : ℕ) (β : ℝ) :
    (n ! : ℝ)⁻¹ * ∫ y : Fin n → gChain hT hP v₀ w₀,
        boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β y ∂(Measure.pi fun _ ↦
          (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInrEmb v₀ w₀ hT hP))) =
      (((hT.childrenFinset v₀ v₀).card : ℝ) + 1) ^ (-(n : ℝ)) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ)) *
        canonicalPartition hP w₀ hneP n β := by
  rw [pi_restrict_map_integral (inheritanceMeasure hP w₀ hneP) (gluedInrEmb v₀ w₀ hT hP)
    (measurable_gluedInrEmb v₀ w₀ hT hP) _ _ (inheritanceMeasure_glued_restrict_inr v₀ w₀ hT hP
    hneT hneP) n _ (measurable_boltzmannKernel (measurable_gluedDelta hT hP v₀ w₀ hneT hneP) β)]
  simp_rw [boltzmannKernel_gluedDelta_inr, integral_const_mul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, ← Real.rpow_natCast _ n,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), canonicalPartition_def]; ring

private lemma glued_inl_sector_eq (n : ℕ) (β : ℝ) :
    (n ! : ℝ)⁻¹ * ∫ z : Fin n → gChain hT hP v₀ w₀,
        boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β z ∂(Measure.pi fun _ ↦
          (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInlEmb v₀ w₀ hT hP))) =
      (((hT.childrenFinset v₀ v₀).card : ℝ) / (((hT.childrenFinset v₀ v₀).card : ℝ) + 1)) ^
          (n : ℝ) * canonicalPartition hT v₀ hneT n β := by
  rw [pi_restrict_map_integral (inheritanceMeasure hT v₀ hneT) (gluedInlEmb v₀ w₀ hT hP)
    (measurable_gluedInlEmb v₀ w₀ hT hP) _ _ (inheritanceMeasure_glued_restrict_inl v₀ w₀ hT hP
    hneT hneP) n _ (measurable_boltzmannKernel (measurable_gluedDelta hT hP v₀ w₀ hneT hneP) β)]
  simp_rw [boltzmannKernel_gluedDelta_inl]
  rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, Real.rpow_natCast, canonicalPartition_def]; ring

private lemma glued_term_simplify {N n : ℕ} (hn : n ≤ N) (β : ℝ) :
    (((hT.childrenFinset v₀ v₀).card : ℝ) + 1) ^ (-(n : ℝ)) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ)) *
        canonicalPartition hP w₀ hneP n β *
      ((((hT.childrenFinset v₀ v₀).card : ℝ) / (((hT.childrenFinset v₀ v₀).card : ℝ) + 1)) ^
          ((N - n : ℕ) : ℝ) * canonicalPartition hT v₀ hneT (N - n) β) =
      (((hT.childrenFinset v₀ v₀).card : ℝ) + 1) ^ (-(N : ℝ)) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (N : ℝ) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β := by
  let q : ℝ := (hT.childrenFinset v₀ v₀).card
  let ZP := canonicalPartition hP w₀ hneP n β; let ZT := canonicalPartition hT v₀ hneT (N - n) β
  have hq : 0 < q := Nat.cast_pos.mpr (root_childrenFinset_pos hT v₀ hneT)
  have hq1 : 0 < q + 1 := by linarith
  change (q + 1) ^ (-(n : ℝ)) * q ^ (-β * (n.choose 2 : ℝ)) * ZP *
      ((q / (q + 1)) ^ ((N - n : ℕ) : ℝ) * ZT) =
    (q + 1) ^ (-(N : ℝ)) * q ^ (N : ℝ) * q ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) * ZP * ZT
  rw [div_eq_mul_inv, Real.mul_rpow hq.le (by positivity), Real.inv_rpow hq1.le,
    ← Real.rpow_neg hq1.le, Nat.cast_sub hn]
  calc _ = ((q + 1) ^ (-(n : ℝ)) * (q + 1) ^ (-((N : ℝ) - (n : ℝ)))) *
        (q ^ (-β * (n.choose 2 : ℝ)) * q ^ ((N : ℝ) - (n : ℝ))) * ZP * ZT := by ring
    _ = (q + 1) ^ (-(N : ℝ)) * q ^ ((N : ℝ) + (-β * (n.choose 2 : ℝ) - (n : ℝ))) * ZP * ZT := by
      rw [← Real.rpow_add hq1, ← Real.rpow_add hq]; congr 4 <;> ring
    _ = _ := by rw [Real.rpow_add hq]; ring

private lemma glued_weighted_integral_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (w : ℕ → ℝ)
    {C : ℝ} (hC : ∀ k ≤ N, |w k| ≤ C) :
    (N ! : ℝ)⁻¹ * ∫ v : Fin N → gChain hT hP v₀ w₀,
        w (numInP hT hP v₀ w₀ v) * boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β v
        ∂(Measure.pi fun _ ↦ gMeas hT hP v₀ w₀ hneT hneP) =
      ∑ n ∈ Finset.range (N + 1), w n * ((n ! : ℝ)⁻¹ * ∫ y : Fin n → gChain hT hP v₀ w₀,
          boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β y ∂(Measure.pi fun _ ↦
            (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
          (((N - n)! : ℝ)⁻¹ * ∫ z : Fin (N - n) → gChain hT hP v₀ w₀,
            boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β z ∂(Measure.pi fun _ ↦
              (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInlEmb v₀ w₀ hT hP)))) := by
  have hm_w : Measurable fun v : Fin N → gChain hT hP v₀ w₀ ↦ w (numInP hT hP v₀ w₀ v) :=
    measurable_from_top.comp <| by
      rw [funext (numInP_def hT hP v₀ w₀ (N := N))]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_const.indicator
        (measurableSet_range_gluedInrEmb v₀ w₀ hT hP)).comp (measurable_pi_apply i)
  have h_int : Integrable (fun v : Fin N → gChain hT hP v₀ w₀ ↦
      w (numInP hT hP v₀ w₀ v) * boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β v)
      (Measure.pi fun _ ↦ gMeas hT hP v₀ w₀ hneT hneP) :=
    Integrable.of_bound (hm_w.mul (measurable_boltzmannKernel
      (measurable_gluedDelta hT hP v₀ w₀ hneT hneP) β)).aestronglyMeasurable C
      (ae_of_all _ fun v ↦ by
        have hk0 := boltzmannKernel_nonneg (gluedDelta_nonneg hT hP v₀ w₀ hneT hneP) β v
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
        exact (mul_le_mul (hC _ (numInP_le hT hP v₀ w₀ v))
          (boltzmannKernel_le_one (gluedDelta_nonneg hT hP v₀ w₀ hneT hneP)
            (gluedDelta_le_one hT hP v₀ w₀ hneT hneP) hβ v) hk0
          ((abs_nonneg (w 0)).trans (hC 0 (Nat.zero_le N)))).trans (by simp))
  simpa only [numInP_def] using twoSector_weighted_integral_eq (N := N)
    (gMeas hT hP v₀ w₀ hneT hneP) (Set.range (gluedInrEmb v₀ w₀ hT hP))
    (Set.range (gluedInlEmb v₀ w₀ hT hP)) (measurableSet_range_gluedInrEmb v₀ w₀ hT hP)
    (measurableSet_range_gluedInlEmb v₀ w₀ hT hP)
    (disjoint_range_gluedInlEmb_gluedInrEmb v₀ w₀ hT hP).symm
    (Set.union_comm _ _ ▸ range_gluedInlEmb_union_range_gluedInrEmb v₀ w₀ hT hP)
    (gDelta hT hP v₀ w₀ hneT hneP) β
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨gluedDelta_inr_inl .., gluedDelta_inl_inr ..⟩) w
    (by simpa only [numInP_def] using h_int)

/-- Intermediate integral factorization of $Z_{N, \mathcal{U}}(\beta)$ (`randomtree.tex:339`). -/
theorem gluedCanonicalPartition_integral_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β =
      ∑ n ∈ Finset.range (N + 1),
        ((n ! : ℝ)⁻¹ * ∫ y : Fin n → DescendantChain (isTree_gluedGraph hT hP v₀ w₀)
            (gluedRoot v₀), boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β y
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
            (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
            (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
        (((N - n)! : ℝ)⁻¹ * ∫ z : Fin (N - n) → DescendantChain (isTree_gluedGraph hT hP v₀ w₀)
            (gluedRoot v₀), boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β z
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
            (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
            (Set.range (gluedInlEmb v₀ w₀ hT hP)))) := by
  rw [gluedCanonicalPartition_def]
  simpa using glued_weighted_integral_eq hT hP v₀ w₀ hneT hneP N hβ (fun _ ↦ 1) (C := 1)
    fun _ _ ↦ by norm_num

/-- Exact factorization of $Z_{N, \mathcal{U}}(\beta)$ via $Z_{\mathcal{P}, n}$ and
$Z_{\mathcal{T}, N-n}$. -/
theorem gluedCanonicalPartition_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β =
      ∑ n ∈ Finset.range (N + 1), (((hT.childrenFinset v₀ v₀).card : ℝ) + 1) ^ (-(N : ℝ)) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (N : ℝ) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β := by
  rw [gluedCanonicalPartition_integral_eq hT hP v₀ w₀ hneT hneP N hβ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [glued_inr_sector_eq, glued_inl_sector_eq]
  exact glued_term_simplify hT hP v₀ w₀ hneT hneP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) β

theorem gluedCanonicalPartition_pos (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β := by
  rw [gluedCanonicalPartition_eq hT hP v₀ w₀ hneT hneP N hβ]
  refine Finset.sum_pos (fun n _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have := Nat.cast_pos (α := ℝ) |>.mpr (root_childrenFinset_pos hT v₀ hneT)
  have := canonicalPartition_pos hP w₀ hneP n hβ
  have := canonicalPartition_pos hT v₀ hneT (N - n) hβ; positivity

theorem gluedBoltzmannMeasure_univ {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    gluedBoltzmannMeasure hT hP v₀ w₀ hneT hneP N β Set.univ = 1 := by
  let μU := gMeas hT hP v₀ w₀ hneT hneP
  rw [gluedBoltzmannMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_boltzmannKernel (N := N) (μ := μU)
    (measurable_gluedDelta hT hP v₀ w₀ hneT hneP)
    (gluedDelta_nonneg hT hP v₀ w₀ hneT hneP) (gluedDelta_le_one hT hP v₀ w₀ hneT hneP) hβ
  have hz : ENNReal.ofReal (gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β) = (N ! : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (∫ v, boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) (N := N) β v
        ∂(Measure.pi fun _ ↦ μU)) := by
    rw [gluedCanonicalPartition_def, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)), ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v ↦
      boltzmannKernel_nonneg (gluedDelta_nonneg hT hP v₀ w₀ hneT hneP) β v),
    mul_comm (N ! : ℝ≥0∞)⁻¹ _, mul_assoc, ← hz, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (gluedCanonicalPartition_pos hT hP v₀ w₀ hneT hneP N hβ)).ne'
      ENNReal.ofReal_ne_top]

theorem isProbabilityMeasure_gluedBoltzmannMeasure (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (gluedBoltzmannMeasure hT hP v₀ w₀ hneT hneP N β) :=
  ⟨gluedBoltzmannMeasure_univ hT hP v₀ w₀ hneT hneP hβ⟩

private lemma expectedNumInP_mul_partition_range_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β * expectedNumInP hT hP v₀ w₀ hneT hneP N β =
      ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ((n ! : ℝ)⁻¹ * ∫ y : Fin n → gChain hT hP v₀ w₀,
          boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β y ∂(Measure.pi fun _ ↦
            (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
          (((N - n)! : ℝ)⁻¹ * ∫ z : Fin (N - n) → gChain hT hP v₀ w₀,
            boltzmannKernel (gDelta hT hP v₀ w₀ hneT hneP) β z ∂(Measure.pi fun _ ↦
              (gMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (gluedInlEmb v₀ w₀ hT hP)))) := by
  let Z := gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β
  have hZpos : 0 < Z := gluedCanonicalPartition_pos hT hP v₀ w₀ hneT hneP N hβ
  rw [expectedNumInP_def, gluedBoltzmannMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul ((measurable_boltzmannKernel
      (measurable_gluedDelta hT hP v₀ w₀ hneT hneP) β).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (boltzmannKernel_nonneg (gluedDelta_nonneg hT hP v₀ w₀ hneT hneP)
    β _), smul_eq_mul, mul_comm _ (numInP .. : ℝ)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hZpos.le, ← mul_assoc, ← mul_assoc, mul_comm Z (N ! : ℝ)⁻¹,
    mul_assoc (N ! : ℝ)⁻¹ Z Z⁻¹, mul_inv_cancel₀ hZpos.ne', mul_one]
  exact glued_weighted_integral_eq hT hP v₀ w₀ hneT hneP N hβ (fun k ↦ (k : ℝ))
    (C := (N : ℝ)) fun k hk ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hk

/-- Intermediate integral expansion of $Z_{N, \mathcal{U}}(\beta) \cdot
\mathbb{E}[N_{\mathcal{P}}]$ (`randomtree.tex:335`). -/
theorem expectedNumInP_mul_partition_integral_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β * expectedNumInP hT hP v₀ w₀ hneT hneP N β =
      ∑ n ∈ Finset.Icc 1 N,
        (((n - 1)! : ℝ)⁻¹ * ∫ y : Fin n → DescendantChain (isTree_gluedGraph hT hP v₀ w₀)
            (gluedRoot v₀), boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β y
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
            (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
            (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
        (((N - n)! : ℝ)⁻¹ * ∫ z : Fin (N - n) → DescendantChain (isTree_gluedGraph hT hP v₀ w₀)
            (gluedRoot v₀), boltzmannKernel (gluedDelta hT hP v₀ w₀ hneT hneP) β z
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_gluedGraph hT hP v₀ w₀) (gluedRoot v₀)
            (gluedChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
            (Set.range (gluedInlEmb v₀ w₀ hT hP)))) := by
  rw [expectedNumInP_mul_partition_range_eq hT hP v₀ w₀ hneT hneP N hβ,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]; field_simp

/-- Exact expansion of $Z_{N, \mathcal{U}}(\beta) \cdot \mathbb{E}[N_{\mathcal{P}}]$. -/
theorem expectedNumInP_mul_partition_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β * expectedNumInP hT hP v₀ w₀ hneT hneP N β =
      ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ((((hT.childrenFinset v₀ v₀).card : ℝ) + 1) ^
        (-(N : ℝ)) * ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (N : ℝ) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β) := by
  rw [expectedNumInP_mul_partition_range_eq hT hP v₀ w₀ hneT hneP N hβ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mul_assoc (n : ℝ), glued_inr_sector_eq, glued_inl_sector_eq,
    glued_term_simplify hT hP v₀ w₀ hneT hneP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) β]

/-- **Theorem (`thm: quadratic recursion`, `randomtree.tex:327–332`)**: for `N : ℕ`, `0 ≤ β`,
$\sum_{n=0}^N (\mathbb{E}[N_{\mathcal{P}}] - n)\, q^{-\beta \binom{n}{2} - n}\,
Z_{\mathcal{P}, n}(\beta)\, Z_{\mathcal{T}, N - n}(\beta) = 0$. -/
theorem quadratic_recursion (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ n ∈ Finset.range (N + 1),
      (expectedNumInP hT hP v₀ w₀ hneT hneP N β - (n : ℝ)) *
        ((hT.childrenFinset v₀ v₀).card : ℝ) ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β = 0 := by
  let q : ℝ := (hT.childrenFinset v₀ v₀).card; let E := expectedNumInP hT hP v₀ w₀ hneT hneP N β
  have hq : 0 < q := Nat.cast_pos.mpr (root_childrenFinset_pos hT v₀ hneT)
  have h0 : E * gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β -
      gluedCanonicalPartition hT hP v₀ w₀ hneT hneP N β * E = 0 := mul_comm E _ ▸ sub_self _
  rw [congrArg (E * ·) (gluedCanonicalPartition_eq hT hP v₀ w₀ hneT hneP N hβ),
    expectedNumInP_mul_partition_eq hT hP v₀ w₀ hneT hneP N hβ,
    Finset.mul_sum, ← Finset.sum_sub_distrib] at h0
  have hsub : ((q + 1) ^ (-(N : ℝ)) * q ^ (N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
      (E - (n : ℝ)) * q ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) *
        canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β = 0 := by
    rw [← h0, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [q]; ring
  exact (mul_eq_zero.mp hsub).resolve_left (by positivity)

end FactorizationAndQuadratic

/-! ### 4. Erratum 4 witness (`randomtree.tex:343–344`) -/
section Erratum4Witness
section LiteralIntermediateLines
variable {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
variable (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
  (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

/-- Intermediate proof expression on line 343 of `randomtree.tex`. -/
def intermediateLine343Sum (N : ℕ) (β : ℝ) : ℝ :=
  let hU := isTree_gluedGraph hT hP v₀ w₀
  let hneU := gluedChildren_nonempty v₀ w₀ hT hP hneT hneP
  let μU := inheritanceMeasure hU (gluedRoot v₀) hneU; let δU := treeDist hU (gluedRoot v₀) hneU
  let q : ℝ := (hT.childrenFinset v₀ v₀).card
  ∑ n ∈ Finset.range (N + 1), (expectedNumInP hT hP v₀ w₀ hneT hneP N β - (n : ℝ)) *
    (((q + 1) ^ (-(n : ℝ)) / (n ! : ℝ)) * ∫ w : Fin n → DescendantChain hU (gluedRoot v₀),
      boltzmannKernel δU β w
        ∂(Measure.pi fun _ ↦ μU.restrict (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
    (((q + 1) ^ ((n : ℝ) - (N : ℝ)) / ((N - n)! : ℝ)) *
      ∫ x : Fin (N - n) → DescendantChain hU (gluedRoot v₀), boltzmannKernel δU β x
        ∂(Measure.pi fun _ ↦ μU.restrict (Set.range (gluedInlEmb v₀ w₀ hT hP))))
theorem intermediateLine343Sum_def (N : ℕ) (β : ℝ) :
    intermediateLine343Sum hT hP v₀ w₀ hneT hneP N β =
      let hU := isTree_gluedGraph hT hP v₀ w₀
      let hneU := gluedChildren_nonempty v₀ w₀ hT hP hneT hneP
      let μU := inheritanceMeasure hU (gluedRoot v₀) hneU
      let δU := treeDist hU (gluedRoot v₀) hneU; let q : ℝ := (hT.childrenFinset v₀ v₀).card
      ∑ n ∈ Finset.range (N + 1), (expectedNumInP hT hP v₀ w₀ hneT hneP N β - (n : ℝ)) *
        (((q + 1) ^ (-(n : ℝ)) / (n ! : ℝ)) * ∫ w : Fin n → DescendantChain hU (gluedRoot v₀),
          boltzmannKernel δU β w
            ∂(Measure.pi fun _ ↦ μU.restrict (Set.range (gluedInrEmb v₀ w₀ hT hP)))) *
        (((q + 1) ^ ((n : ℝ) - (N : ℝ)) / ((N - n)! : ℝ)) *
          ∫ x : Fin (N - n) → DescendantChain hU (gluedRoot v₀), boltzmannKernel δU β x
            ∂(Measure.pi fun _ ↦ μU.restrict (Set.range (gluedInlEmb v₀ w₀ hT hP)))) := by rfl
/-- Intermediate proof expression on line 344 of `randomtree.tex`. -/
def intermediateLine344Sum (N : ℕ) (β : ℝ) : ℝ :=
  let μP := inheritanceMeasure hP w₀ hneP; let μT := inheritanceMeasure hT v₀ hneT
  let q : ℝ := (hT.childrenFinset v₀ v₀).card
  ∑ n ∈ Finset.range (N + 1), (expectedNumInP hT hP v₀ w₀ hneT hneP N β - (n : ℝ)) *
    ((q ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) / (n ! : ℝ)) * ∫ w : Fin n → DescendantChain hP w₀,
      boltzmannKernel (treeDist hP w₀ hneP) β w ∂(Measure.pi fun _ ↦ μP)) *
    ∫ x : Fin (N - n) → DescendantChain hT v₀,
      boltzmannKernel (treeDist hT v₀ hneT) β x ∂(Measure.pi fun _ ↦ μT)
theorem intermediateLine344Sum_def (N : ℕ) (β : ℝ) :
    intermediateLine344Sum hT hP v₀ w₀ hneT hneP N β =
      let μP := inheritanceMeasure hP w₀ hneP; let μT := inheritanceMeasure hT v₀ hneT
      let q : ℝ := (hT.childrenFinset v₀ v₀).card
      ∑ n ∈ Finset.range (N + 1), (expectedNumInP hT hP v₀ w₀ hneT hneP N β - (n : ℝ)) *
        ((q ^ (-β * (n.choose 2 : ℝ) - (n : ℝ)) / (n ! : ℝ)) *
          ∫ w : Fin n → DescendantChain hP w₀,
            boltzmannKernel (treeDist hP w₀ hneP) β w ∂(Measure.pi fun _ ↦ μP)) *
        ∫ x : Fin (N - n) → DescendantChain hT v₀,
          boltzmannKernel (treeDist hT v₀ hneT) β x ∂(Measure.pi fun _ ↦ μT) := by rfl
end LiteralIntermediateLines

/-- Concrete witness on the binary regular tree showing `gluedDelta ≠ treeDist`: in the
`[0]`-sector of $\mathcal{T}$, $\Delta_{\mathcal{U}} = 1/2$ whereas $\delta_{\mathcal{U}} = 1/3$.
-/
theorem gluedDelta_ne_treeDist_regular2 :
    let hG := isTree_aliveTreeGraph (regularTreeConfig 2)
    let o := aliveRoot (regularTreeConfig 2)
    let hne := regularChildren_nonempty 2 (by omega)
    let hU := isTree_gluedGraph hG hG o o
    let hneU := gluedChildren_nonempty o o hG hG hne hne
    ∃ x y : DescendantChain hU (gluedRoot o),
      gluedDelta hG hG o o hne hne x y = 1 / 2 ∧ treeDist hU (gluedRoot o) hneU x y = 1 / 3 ∧
        gluedDelta hG hG o o hne hne x y ≠ treeDist hU (gluedRoot o) hneU x y := by
  classical
  let hG := isTree_aliveTreeGraph (regularTreeConfig 2); let o := aliveRoot (regularTreeConfig 2)
  let hne := regularChildren_nonempty 2 (by omega); let hU := isTree_gluedGraph hG hG o o
  let hneU := gluedChildren_nonempty o o hG hG hne hne
  let v₁ : ulamHarrisAliveSet (regularTreeConfig 2) :=
    ⟨[0], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, Nat.zero_lt_two⟩⟩
  let w₁ : ulamHarrisAliveSet (regularTreeConfig 2) :=
    ⟨[0, 0], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨v₁.2, Nat.zero_lt_two⟩⟩
  let w₂ : ulamHarrisAliveSet (regularTreeConfig 2) :=
    ⟨[0, 1], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨v₁.2, Nat.one_lt_two⟩⟩
  let ch (v : ulamHarrisAliveSet (regularTreeConfig 2)) := subtreeChainEmb hG o v
    (canonicalDescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
      (subtreeChildren_nonempty hG o v hne))
  have hc v : ch v ∈ sectorCylinder hG o v := range_subtreeChainEmb hG o v ▸ Set.mem_range_self _
  have hw₁ : hG.IsChild o v₁ w₁ := (ulamHarris_isChild_iff _ _ _).mpr ⟨0, Nat.zero_lt_two, rfl⟩
  have hw₂ : hG.IsChild o v₁ w₂ := (ulamHarris_isChild_iff _ _ _).mpr ⟨1, Nat.one_lt_two, rfl⟩
  have hΔ : gluedDelta hG hG o o hne hne (gluedInlEmb o o hG hG (ch w₁))
      (gluedInlEmb o o hG hG (ch w₂)) = 1 / 2 := by
    rw [gluedDelta_inl_inl, treeDist_eq_measureReal_of_child_ne hG o hne hw₁ hw₂
      (by simp [w₁, w₂]) (hc _) (hc _),
      regular_inheritanceMeasure_real_sectorCylinder 2 (by omega) v₁]; norm_num [v₁]
  have hδ : treeDist hU (gluedRoot o) hneU (gluedInlEmb o o hG hG (ch w₁))
      (gluedInlEmb o o hG hG (ch w₂)) = 1 / 3 := by
    have hv1 : hG.IsChild o o v₁ := (ulamHarris_isChild_iff _ o v₁).mpr ⟨0, Nat.zero_lt_two, rfl⟩
    rw [treeDist_eq_measureReal_of_child_ne hU (gluedRoot o) hneU
      ((gluedGraph_isChild_inl_inl o o hG hG v₁ w₁).mpr hw₁)
      ((gluedGraph_isChild_inl_inl o o hG hG v₁ w₂).mpr hw₂) (by simp [w₁, w₂])
      (Set.mem_preimage.mp ((gluedInlEmb_preimage_sectorCylinder_inl hG hG w₁).symm ▸ hc _))
      (Set.mem_preimage.mp ((gluedInlEmb_preimage_sectorCylinder_inl hG hG w₂).symm ▸ hc _)),
      inheritanceMeasure_real_sectorCylinder, strictAncestorFinset_glued_inl hG hG v₁,
      strictAncestorFinset_of_isChild hG o hv1, strictAncestorFinset_root, Finset.image_insert,
      Finset.image_empty, Finset.prod_insert (by simp), Finset.prod_empty, mul_one,
      ← gluedRoot_eq (VP := _) o, gluedChildrenFinset_root_card o o hG hG,
      regularChildrenFinset_card 2 o]; norm_num
  exact ⟨_, _, hΔ, hδ, by rw [hΔ, hδ]; norm_num⟩

/-- Witness on the binary regular tree ($q = 2, N = 2, \beta = 0$) showing `quadratic_recursion`
gives $\mathbb{E}[N_{\mathcal{P}}] = 2/3$ and line 343 vanishes while line 344 is $1/3 \neq 0$. -/
theorem errata343_344_mismatch_regular2 :
    let hG := isTree_aliveTreeGraph (regularTreeConfig 2)
    let o := aliveRoot (regularTreeConfig 2)
    let hne := regularChildren_nonempty 2 (by omega)
    expectedNumInP hG hG o o hne hne 2 0 = 2 / 3 ∧
      intermediateLine343Sum hG hG o o hne hne 2 0 = 0 ∧
      intermediateLine344Sum hG hG o o hne hne 2 0 = 1 / 3 ∧
      intermediateLine343Sum hG hG o o hne hne 2 0 ≠
        intermediateLine344Sum hG hG o o hne hne 2 0 ∧
      intermediateLine344Sum hG hG o o hne hne 2 0 ≠ 0 := by
  let hG := isTree_aliveTreeGraph (regularTreeConfig 2); let o := aliveRoot (regularTreeConfig 2)
  let hne := regularChildren_nonempty 2 (by omega)
  have hq : ((hG.childrenFinset o o).card : ℝ) = 2 := by
    rw [regularChildrenFinset_card 2 o]; norm_num
  have hrec := quadratic_recursion hG hG o o hne hne 2 (le_refl 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  simp only [canonicalPartition_beta_zero, hq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.choose_self, Nat.reduceSub, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    zero_mul, sub_zero, zero_sub, neg_zero, Real.rpow_zero,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, Real.rpow_two] at hrec
  have hE : expectedNumInP hG hG o o hne hne 2 0 = 2 / 3 := by linarith
  have hμR : (gMeas hG hG o o hne hne (Set.range (gluedInrEmb o o hG hG))).toReal = 1 / 3 := by
    rw [inheritanceMeasure_glued_range_inr o o hG hG hne hne, regularChildrenFinset_card 2 o]
    norm_num
  have hμL : (gMeas hG hG o o hne hne (Set.range (gluedInlEmb o o hG hG))).toReal = 2 / 3 := by
    rw [inheritanceMeasure_glued_range_inl o o hG hG hne hne, regularChildrenFinset_card 2 o,
      ENNReal.toReal_div]; norm_num
  have h343 : intermediateLine343Sum hG hG o o hne hne 2 0 = 0 := by
    rw [intermediateLine343Sum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; simp_rw [boltzmannKernel_beta_zero, integral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.pi_univ, Finset.prod_const, Finset.card_fin,
      Measure.restrict_apply_univ, ENNReal.toReal_pow]
    rw [hE, hq, hμR, hμL]; norm_num [Real.rpow_neg]
  have h344 : intermediateLine344Sum hG hG o o hne hne 2 0 = 1 / 3 := by
    rw [intermediateLine344Sum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; simp_rw [boltzmannKernel_beta_zero, integral_const, smul_eq_mul,
      mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hE, hq]; norm_num [Real.rpow_neg]
  exact ⟨hE, h343, h344, by rw [h343, h344]; norm_num, by rw [h344]; norm_num⟩
end Erratum4Witness
end Papers.arxiv_2407_06433
