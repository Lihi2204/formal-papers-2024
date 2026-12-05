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

public import Papers.arxiv_2407_06433.CanonicalEnsemble
public import Papers.arxiv_2407_06433.DeterministicQuadratic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadratic Recurrences for Mean Partition Functions (Two-Child Gluing Setup)

Formalizes the deterministic two-child gluing machinery for Section 5.1 (`randomtree.tex:362–379`)
of C. D. Sinclair, "Electrostatics on branching processes" (`arXiv:2407.06433`):
1. Two-child tree gluing $\mathcal{U} = \{u_0\} \sqcup \mathcal{T} \sqcup \mathcal{P}$
   (`twoChildGraph`, `isTree_twoChildGraph`, `twoChildSumEquiv`,
   `inheritanceMeasure_twoChild_restrict_inl`, `inheritanceMeasure_twoChild_restrict_inr`),
   the modified ultrametric `twoChildDelta`, and exact deterministic factorization
   (`twoChildCanonicalPartition_eq`, `twoChildNumInPWeighted_eq`). Note on
   `randomtree.tex:375`: the displayed energy formula writes
   $-E_n - \sum_{j<k}^n \log \Delta_{\mathcal{U}}(\mathbf{u}_j, \mathbf{u}_k)$ for an
   $N$-particle state, whereas `randomtree.tex:373, 379` use $+E_n$ (Boltzmann factor
   $e^{-\beta E_n}$) and sum over all $N$ particles $j < k \le N$.

The random two-child ensemble expectations, repaired $2^{-N}$ formulas, Theorem
`thm:random quadratic recurrence`, and Section 5.1 examples (`randomtree.tex:377–412`) are
formalized in `MeanQuadraticRecurrences.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Two-child gluing $\mathcal{U} = \{u_0\} \sqcup \mathcal{T} \sqcup \mathcal{P}$ -/

section TwoChildTree
variable {VT VP : Type*} (T : SimpleGraph VT) (P : SimpleGraph VP) (v₀ : VT) (w₀ : VP)

/-- Graph obtained by attaching the roots `v₀` of `T` and `w₀` of `P` to a new root `none`. -/
@[expose] def twoChildGraph : SimpleGraph (Option (VT ⊕ VP)) where
  Adj := fun
    | none, some (.inl v) => v = v₀ | none, some (.inr w) => w = w₀
    | some (.inl v), none => v = v₀ | some (.inr w), none => w = w₀
    | some (.inl v₁), some (.inl v₂) => T.Adj v₁ v₂
    | some (.inr w₁), some (.inr w₂) => P.Adj w₁ w₂ | _, _ => False
  symm := ⟨by rintro (_ | (v₁ | w₁)) (_ | (v₂ | w₂)) h <;> first
    | exact T.adj_symm h | exact P.adj_symm h | exact h⟩
  loopless := ⟨by rintro (_ | (v | w)) h <;> first
    | exact T.loopless.irrefl v h | exact P.loopless.irrefl w h | exact h⟩

/-- Root vertex `none` of `twoChildGraph T P v₀ w₀`. -/
@[expose] def twoChildRoot {VT VP : Type*} : Option (VT ⊕ VP) := none
theorem twoChildRoot_eq {VT VP : Type*} : (twoChildRoot (VT := VT) (VP := VP)) = none := rfl
@[simp] theorem twoChildGraph_adj_none_inl (v : VT) :
    (twoChildGraph T P v₀ w₀).Adj none (some (.inl v)) ↔ v = v₀ := Iff.rfl
@[simp] theorem twoChildGraph_adj_none_inr (w : VP) :
    (twoChildGraph T P v₀ w₀).Adj none (some (.inr w)) ↔ w = w₀ := Iff.rfl
@[simp] theorem twoChildGraph_adj_inl_none (v : VT) :
    (twoChildGraph T P v₀ w₀).Adj (some (.inl v)) none ↔ v = v₀ := Iff.rfl
@[simp] theorem twoChildGraph_adj_inr_none (w : VP) :
    (twoChildGraph T P v₀ w₀).Adj (some (.inr w)) none ↔ w = w₀ := Iff.rfl
@[simp] theorem twoChildGraph_adj_inl_inl (v₁ v₂ : VT) :
    (twoChildGraph T P v₀ w₀).Adj (some (.inl v₁)) (some (.inl v₂)) ↔ T.Adj v₁ v₂ := Iff.rfl
@[simp] theorem twoChildGraph_adj_inr_inr (w₁ w₂ : VP) :
    (twoChildGraph T P v₀ w₀).Adj (some (.inr w₁)) (some (.inr w₂)) ↔ P.Adj w₁ w₂ := Iff.rfl
@[simp] theorem twoChildGraph_adj_inl_inr (v : VT) (w : VP) :
    ¬ (twoChildGraph T P v₀ w₀).Adj (some (.inl v)) (some (.inr w)) := fun h ↦ h
@[simp] theorem twoChildGraph_adj_inr_inl (w : VP) (v : VT) :
    ¬ (twoChildGraph T P v₀ w₀).Adj (some (.inr w)) (some (.inl v)) := fun h ↦ h

private abbrev tcInlHom : T →g twoChildGraph T P v₀ w₀ := ⟨fun v ↦ some (.inl v), fun h ↦ h⟩
private abbrev tcInrHom : P →g twoChildGraph T P v₀ w₀ := ⟨fun w ↦ some (.inr w), fun h ↦ h⟩
private def tcInLeft : Option (VT ⊕ VP) → Bool | some (.inl _) => true | _ => false
private def tcInRight : Option (VT ⊕ VP) → Bool | some (.inr _) => true | _ => false

private lemma even_count_inl_bridge [DecidableEq VT] [DecidableEq VP] {x y : Option (VT ⊕ VP)}
    (p : (twoChildGraph T P v₀ w₀).Walk x y) :
    Even (p.edges.count s(none, some (.inl v₀))) ↔ tcInLeft x = tcInLeft y := by
  induction p with | nil => simp | @cons x y z h _ ih =>
    rw [Walk.edges_cons, List.count_cons]
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
    · exact h.elim
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInLeft, Nat.even_add_one, ih]
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInLeft, ih]
    · obtain rfl := h; rcases z with _ | (_ | _) <;>
        simp [tcInLeft, Sym2.eq_swap, Nat.even_add_one, ih]
    · rcases z with _ | (_ | _) <;> simp [tcInLeft, ih]
    · exact h.elim
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInLeft, ih]
    · exact h.elim
    · rcases z with _ | (_ | _) <;> simp [tcInLeft, ih]

private lemma even_count_inr_bridge [DecidableEq VT] [DecidableEq VP] {x y : Option (VT ⊕ VP)}
    (p : (twoChildGraph T P v₀ w₀).Walk x y) :
    Even (p.edges.count s(none, some (.inr w₀))) ↔ tcInRight x = tcInRight y := by
  induction p with | nil => simp | @cons x y z h _ ih =>
    rw [Walk.edges_cons, List.count_cons]
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
    · exact h.elim
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInRight, ih]
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInRight, Nat.even_add_one, ih]
    · obtain rfl := h; rcases z with _ | (_ | _) <;> simp [tcInRight, ih]
    · rcases z with _ | (_ | _) <;> simp [tcInRight, ih]
    · exact h.elim
    · obtain rfl := h; rcases z with _ | (_ | _) <;>
        simp [tcInRight, Sym2.eq_swap, Nat.even_add_one, ih]
    · exact h.elim
    · rcases z with _ | (_ | _) <;> simp [tcInRight, ih]

private lemma twoChild_walk_none_eq_nil (p : (twoChildGraph T P v₀ w₀).Walk none none)
    (hl : s(none, some (.inl v₀)) ∉ p.edges) (hr : s(none, some (.inr w₀)) ∉ p.edges) :
    p = .nil := by
  cases p with | nil => rfl | @cons _ z _ h _ =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hl hr
    rcases z with _ | (v | w)
    · exact h.elim
    · obtain rfl := h; exact (hl.1 (by simp)).elim
    · obtain rfl := h; exact (hr.1 (by simp)).elim

private lemma twoChild_walk_inl_lift {x y : Option (VT ⊕ VP)}
    (p : (twoChildGraph T P v₀ w₀).Walk x y) (hl : s(none, some (.inl v₀)) ∉ p.edges) :
    ∀ {vx : VT} (hx : x = some (.inl vx)), ∃ (vy : VT) (hy : y = some (.inl vy))
      (q : T.Walk vx vy), q.map (tcInlHom T P v₀ w₀) = p.copy hx hy := by
  induction p with
  | nil => rintro vx rfl; exact ⟨vx, rfl, .nil, rfl⟩
  | @cons x z y h q ih =>
    rintro vx rfl; rw [Walk.edges_cons, List.mem_cons, not_or] at hl
    rcases z with _ | (vz | wz)
    · obtain rfl := h; exact (hl.1 (by simp [Sym2.eq_swap])).elim
    · obtain ⟨vy, rfl, q', hq'⟩ := ih hl.2 rfl
      exact ⟨vy, rfl, .cons (show T.Adj vx vz from h) q', by rw [Walk.map_cons, hq']; rfl⟩
    · exact h.elim

private lemma twoChild_walk_inr_lift {x y : Option (VT ⊕ VP)}
    (p : (twoChildGraph T P v₀ w₀).Walk x y) (hr : s(none, some (.inr w₀)) ∉ p.edges) :
    ∀ {wx : VP} (hx : x = some (.inr wx)), ∃ (wy : VP) (hy : y = some (.inr wy))
      (q : P.Walk wx wy), q.map (tcInrHom T P v₀ w₀) = p.copy hx hy := by
  induction p with
  | nil => rintro wx rfl; exact ⟨wx, rfl, .nil, rfl⟩
  | @cons x z y h q ih =>
    rintro wx rfl; rw [Walk.edges_cons, List.mem_cons, not_or] at hr
    rcases z with _ | (vz | wz)
    · obtain rfl := h; exact (hr.1 (by simp [Sym2.eq_swap])).elim
    · exact h.elim
    · obtain ⟨wy, rfl, q', hq'⟩ := ih hr.2 rfl
      exact ⟨wy, rfl, .cons (show P.Adj wx wz from h) q', by rw [Walk.map_cons, hq']; rfl⟩

/-- Connecting the roots of two trees `T` and `P` to a new root `none` yields a tree. -/
theorem isTree_twoChildGraph {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) :
    (twoChildGraph T P v₀ w₀).IsTree := by
  classical
  have : Nonempty (Option (VT ⊕ VP)) := ⟨none⟩
  have hreach : ∀ x : Option (VT ⊕ VP), (twoChildGraph T P v₀ w₀).Reachable none x
    | none => ⟨.nil⟩
    | some (.inl v) =>
        ⟨.cons (v := some (.inl v₀)) (by simp) ((hT.uniquePath v₀ v).map (tcInlHom T P v₀ w₀))⟩
    | some (.inr w) =>
        ⟨.cons (v := some (.inr w₀)) (by simp) ((hP.uniquePath w₀ w).map (tcInrHom T P v₀ w₀))⟩
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩, fun u c hc ↦ ?_⟩
  have hevl := (even_count_inl_bridge T P v₀ w₀ c).mpr rfl
  have hevr := (even_count_inr_bridge T P v₀ w₀ c).mpr rfl
  have hnl : s(none, some (.inl v₀)) ∉ c.edges := fun hm ↦ by
    rw [List.count_eq_one_of_mem hc.edges_nodup hm] at hevl; rcases hevl with ⟨r, hr⟩; omega
  have hnr : s(none, some (.inr w₀)) ∉ c.edges := fun hm ↦ by
    rw [List.count_eq_one_of_mem hc.edges_nodup hm] at hevr; rcases hevr with ⟨r, hr⟩; omega
  rcases u with _ | (vx | wx)
  · exact hc.ne_nil (twoChild_walk_none_eq_nil T P v₀ w₀ c hnl hnr)
  · obtain ⟨vy, hy, q, hq⟩ := twoChild_walk_inl_lift T P v₀ w₀ c hnl rfl
    obtain rfl := Sum.inl.inj (Option.some.inj hy.symm)
    exact hT.isAcyclic q ((by simpa using hq : q.map (tcInlHom T P v₀ w₀) = c) ▸ hc).of_map
  · obtain ⟨wy, hy, q, hq⟩ := twoChild_walk_inr_lift T P v₀ w₀ c hnr rfl
    obtain rfl := Sum.inr.inj (Option.some.inj hy.symm)
    exact hP.isAcyclic q ((by simpa using hq : q.map (tcInrHom T P v₀ w₀) = c) ▸ hc).of_map

instance instLocallyFiniteTwoChildGraph [T.LocallyFinite] [P.LocallyFinite] :
    (twoChildGraph T P v₀ w₀).LocallyFinite := fun
  | none => Set.Finite.fintype <|
      ({some (.inl v₀), some (.inr w₀)} : Set (Option (VT ⊕ VP))).toFinite.subset (by
        rintro (_ | (v | w)) h
        · exact h.elim
        · obtain rfl : v = v₀ := h; exact Set.mem_insert _ _
        · obtain rfl : w = w₀ := h; exact Set.mem_insert_of_mem _ rfl)
  | some (.inl v) => Set.Finite.fintype <|
      (((Set.toFinite (T.neighborSet v)).image (fun u ↦ some (.inl u))).insert none).subset (by
        rintro (_ | (u | w)) h
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨u, h, rfl⟩
        · exact h.elim)
  | some (.inr w) => Set.Finite.fintype <|
      (((Set.toFinite (P.neighborSet w)).image (fun u ↦ some (.inr u))).insert none).subset (by
        rintro (_ | (v | u)) h
        · exact Set.mem_insert _ _
        · exact h.elim
        · exact Set.mem_insert_of_mem _ ⟨u, h, rfl⟩)

variable {T P}
private abbrev tcU {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) := isTree_twoChildGraph hT hP v₀ w₀
private abbrev tcChain {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) :=
  DescendantChain (tcU hT hP v₀ w₀) (twoChildRoot (VT := VT) (VP := VP))

private lemma twoChildGraph_uniquePath_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    (tcU hT hP v₀ w₀).uniquePath none (some (.inl v)) =
      Walk.cons (v := some (.inl v₀)) (by simp)
        ((hT.uniquePath v₀ v).map (tcInlHom T P v₀ w₀)) := by
  refine ((tcU hT hP v₀ w₀).uniquePath_eq_of_isPath ?_).symm
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  refine ⟨fun h ↦ ?_, ((hT.uniquePath_isPath v₀ v).map (f := tcInlHom T P v₀ w₀)
    (fun _ _ he ↦ Sum.inl.inj (Option.some.inj he))).support_nodup⟩
  rw [Walk.support_map] at h; obtain ⟨_, _, h2⟩ := List.mem_map.mp h
  simp [tcInlHom] at h2

private lemma twoChildGraph_uniquePath_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    (tcU hT hP v₀ w₀).uniquePath none (some (.inr w)) =
      Walk.cons (v := some (.inr w₀)) (by simp)
        ((hP.uniquePath w₀ w).map (tcInrHom T P v₀ w₀)) := by
  refine ((tcU hT hP v₀ w₀).uniquePath_eq_of_isPath ?_).symm
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  refine ⟨fun h ↦ ?_, ((hP.uniquePath_isPath w₀ w).map (f := tcInrHom T P v₀ w₀)
    (fun _ _ he ↦ Sum.inr.inj (Option.some.inj he))).support_nodup⟩
  rw [Walk.support_map] at h; obtain ⟨_, _, h2⟩ := List.mem_map.mp h
  simp [tcInrHom] at h2

private lemma twoChildGraph_vertexLength_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    (twoChildGraph T P v₀ w₀).vertexLength twoChildRoot (some (.inl v)) =
      T.vertexLength v₀ v + 1 := by
  rw [twoChildRoot_eq, vertexLength_def, vertexLength_def, ← hT.uniquePath_length_eq_dist,
    ← (tcU hT hP v₀ w₀).uniquePath_length_eq_dist, twoChildGraph_uniquePath_inl hT hP,
    Walk.length_cons, Walk.length_map]

private lemma twoChildGraph_vertexLength_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    (twoChildGraph T P v₀ w₀).vertexLength twoChildRoot (some (.inr w)) =
      P.vertexLength w₀ w + 1 := by
  rw [twoChildRoot_eq, vertexLength_def, vertexLength_def, ← hP.uniquePath_length_eq_dist,
    ← (tcU hT hP v₀ w₀).uniquePath_length_eq_dist, twoChildGraph_uniquePath_inr hT hP,
    Walk.length_cons, Walk.length_map]

private lemma twoChildGraph_isAncestor_inl_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (u v : VT) :
    (tcU hT hP v₀ w₀).IsAncestor twoChildRoot (some (.inl u)) (some (.inl v)) ↔
      hT.IsAncestor v₀ u v := by
  rw [twoChildRoot_eq, IsTree.isAncestor_def, twoChildGraph_uniquePath_inl hT hP,
    Walk.support_cons, Walk.support_map]
  change some (.inl u) ∈ none :: List.map (fun x ↦ some (Sum.inl x)) _ ↔ _
  simp [IsTree.isAncestor_def]

private lemma twoChildGraph_isAncestor_inr_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (u w : VP) :
    (tcU hT hP v₀ w₀).IsAncestor twoChildRoot (some (.inr u)) (some (.inr w)) ↔
      hP.IsAncestor w₀ u w := by
  rw [twoChildRoot_eq, IsTree.isAncestor_def, twoChildGraph_uniquePath_inr hT hP,
    Walk.support_cons, Walk.support_map]
  change some (.inr u) ∈ none :: List.map (fun x ↦ some (Sum.inr x)) _ ↔ _
  simp [IsTree.isAncestor_def]

private lemma twoChildGraph_isAncestor_inl_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (u : VT) (w : VP) :
    ¬ (tcU hT hP v₀ w₀).IsAncestor twoChildRoot (some (.inl u)) (some (.inr w)) := by
  rw [twoChildRoot_eq, IsTree.isAncestor_def, twoChildGraph_uniquePath_inr hT hP,
    Walk.support_cons, Walk.support_map]
  change some (.inl u) ∉ none :: List.map (fun x ↦ some (Sum.inr x)) _; simp

private lemma twoChildGraph_isAncestor_inr_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (u : VP) (v : VT) :
    ¬ (tcU hT hP v₀ w₀).IsAncestor twoChildRoot (some (.inr u)) (some (.inl v)) := by
  rw [twoChildRoot_eq, IsTree.isAncestor_def, twoChildGraph_uniquePath_inl hT hP,
    Walk.support_cons, Walk.support_map]
  change some (.inr u) ∉ none :: List.map (fun x ↦ some (Sum.inl x)) _; simp

private lemma twoChildGraph_isAncestor_some_none {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree)
    (x : VT ⊕ VP) :
    ¬ (tcU hT hP v₀ w₀).IsAncestor twoChildRoot (some x) none := by
  rw [twoChildRoot_eq, IsTree.isAncestor_root_iff]; simp

@[simp] theorem twoChildGraph_isChild_none_inl (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot none (some (.inl v)) ↔ v = v₀ := by
  rw [IsTree.isChild_def, twoChildRoot_eq, twoChildGraph_adj_none_inl]
  exact and_iff_left ((isTree_twoChildGraph hT hP v₀ w₀).isAncestor_root _ _)
@[simp] theorem twoChildGraph_isChild_none_inr (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot none (some (.inr w)) ↔ w = w₀ := by
  rw [IsTree.isChild_def, twoChildRoot_eq, twoChildGraph_adj_none_inr]
  exact and_iff_left ((isTree_twoChildGraph hT hP v₀ w₀).isAncestor_root _ _)
@[simp] theorem twoChildGraph_isChild_inl_inl (hT : T.IsTree) (hP : P.IsTree) (v₁ v₂ : VT) :
    (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot (some (.inl v₁)) (some (.inl v₂)) ↔
      hT.IsChild v₀ v₁ v₂ := by
  simp [IsTree.isChild_def, twoChildGraph_isAncestor_inl_inl hT hP]
@[simp] theorem twoChildGraph_isChild_inr_inr (hT : T.IsTree) (hP : P.IsTree) (w₁ w₂ : VP) :
    (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot (some (.inr w₁)) (some (.inr w₂)) ↔
      hP.IsChild w₀ w₁ w₂ := by
  simp [IsTree.isChild_def, twoChildGraph_isAncestor_inr_inr hT hP]
@[simp] theorem twoChildGraph_isChild_some_none (hT : T.IsTree) (hP : P.IsTree) (x : VT ⊕ VP) :
    ¬ (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot (some x) none := by
  rw [IsTree.isChild_def, not_and]; exact fun _ ↦ twoChildGraph_isAncestor_some_none hT hP x
@[simp] theorem twoChildGraph_isChild_inl_inr (hT : T.IsTree) (hP : P.IsTree) (v : VT)
    (w : VP) :
    ¬ (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot (some (.inl v))
      (some (.inr w)) := by
  rw [IsTree.isChild_def, not_and]; exact fun _ ↦ twoChildGraph_isAncestor_inl_inr hT hP v w
@[simp] theorem twoChildGraph_isChild_inr_inl (hT : T.IsTree) (hP : P.IsTree) (w : VP)
    (v : VT) :
    ¬ (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot (some (.inr w))
      (some (.inl v)) := by
  rw [IsTree.isChild_def, not_and]; exact fun _ ↦ twoChildGraph_isAncestor_inr_inl hT hP w v

/-- Every vertex in `twoChildGraph T P v₀ w₀` has a child when `T` and `P` are leafless. -/
theorem twoChildChildren_nonempty (hT : T.IsTree) (hP : P.IsTree)
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty) (x : Option (VT ⊕ VP)) :
    ((isTree_twoChildGraph hT hP v₀ w₀).children twoChildRoot x).Nonempty := by
  rcases x with _ | (v | w)
  · exact ⟨some (.inl v₀), (twoChildGraph_isChild_none_inl v₀ w₀ hT hP v₀).mpr rfl⟩
  · exact let ⟨v', h⟩ := hneT v; ⟨some (.inl v'),
      (twoChildGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mpr h⟩
  · exact let ⟨w', h⟩ := hneP w; ⟨some (.inr w'),
      (twoChildGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mpr h⟩

/-- The root `twoChildRoot` has exactly two children: `some (.inl v₀)` and `some (.inr w₀)`. -/
theorem twoChildChildrenFinset_root_card (hT : T.IsTree) (hP : P.IsTree)
    [T.LocallyFinite] [P.LocallyFinite] :
    ((isTree_twoChildGraph hT hP v₀ w₀).childrenFinset twoChildRoot twoChildRoot).card = 2 := by
  classical
  have hset : (tcU hT hP v₀ w₀).childrenFinset twoChildRoot twoChildRoot =
      {some (.inl v₀), some (.inr w₀)} := by
    ext (_ | (v | w)) <;> simp [twoChildRoot_eq, IsTree.mem_childrenFinset_iff,
      IsTree.isChild_def, IsTree.isAncestor_root]
  rw [hset, Finset.card_pair (by simp)]

private lemma strictAncestorFinset_twoChild_inl {v₀ w₀} [DecidableEq VT] [DecidableEq VP]
    (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    strictAncestorFinset (tcU hT hP v₀ w₀) twoChildRoot (some (.inl v)) =
      insert none ((strictAncestorFinset hT v₀ v).image (fun u ↦ some (.inl u))) := by
  ext (_ | (u | w))
  · simp [twoChildRoot_eq, mem_strictAncestorFinset_iff, IsTree.isAncestor_root]
  · simp only [mem_strictAncestorFinset_iff, twoChildGraph_isAncestor_inl_inl hT hP,
      Finset.mem_insert, Finset.mem_image, Option.some.injEq, Sum.inl.injEq, reduceCtorEq,
      exists_eq_right, false_or]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun h ↦ Sum.inl.inj (Option.some.inj h), fun h ↦ by rw [h]⟩
  · simp [mem_strictAncestorFinset_iff, twoChildGraph_isAncestor_inr_inl hT hP]

private lemma strictAncestorFinset_twoChild_inr {v₀ w₀} [DecidableEq VT] [DecidableEq VP]
    (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    strictAncestorFinset (tcU hT hP v₀ w₀) twoChildRoot (some (.inr w)) =
      insert none ((strictAncestorFinset hP w₀ w).image (fun u ↦ some (.inr u))) := by
  ext (_ | (v | u))
  · simp [twoChildRoot_eq, mem_strictAncestorFinset_iff, IsTree.isAncestor_root]
  · simp [mem_strictAncestorFinset_iff, twoChildGraph_isAncestor_inl_inr hT hP]
  · simp only [mem_strictAncestorFinset_iff, twoChildGraph_isAncestor_inr_inr hT hP,
      Finset.mem_insert, Finset.mem_image, Option.some.injEq, Sum.inr.injEq, reduceCtorEq,
      exists_eq_right, false_or]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun h ↦ Sum.inr.inj (Option.some.inj h), fun h ↦ by rw [h]⟩

/-- Canonical embedding of `DescendantChain hT v₀` into `DescendantChain` of `twoChildGraph`. -/
def twoChildInlEmb (hT : T.IsTree) (hP : P.IsTree) (c : DescendantChain hT v₀) :
    DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot :=
  ⟨fun | 0 => none | n + 1 => some (.inl (c.vert n)), rfl, fun
    | 0 => by rw [twoChildGraph_isChild_none_inl v₀ w₀ hT hP, c.vert_zero]
    | n + 1 => (twoChildGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mpr (c.isChild_succ n)⟩

/-- Canonical embedding of `DescendantChain hP w₀` into `DescendantChain` of `twoChildGraph`. -/
def twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) (c : DescendantChain hP w₀) :
    DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot :=
  ⟨fun | 0 => none | n + 1 => some (.inr (c.vert n)), rfl, fun
    | 0 => by rw [twoChildGraph_isChild_none_inr v₀ w₀ hT hP, c.vert_zero]
    | n + 1 => (twoChildGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mpr (c.isChild_succ n)⟩

@[simp] theorem twoChildInlEmb_vert_zero (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hT v₀) : (twoChildInlEmb v₀ w₀ hT hP c).vert 0 = none := by rfl
@[simp] theorem twoChildInlEmb_vert_succ (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hT v₀) (n : ℕ) :
    (twoChildInlEmb v₀ w₀ hT hP c).vert (n + 1) = some (.inl (c.vert n)) := by rfl
@[simp] theorem twoChildInrEmb_vert_zero (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hP w₀) : (twoChildInrEmb v₀ w₀ hT hP c).vert 0 = none := by rfl
@[simp] theorem twoChildInrEmb_vert_succ (hT : T.IsTree) (hP : P.IsTree)
    (c : DescendantChain hP w₀) (n : ℕ) :
    (twoChildInrEmb v₀ w₀ hT hP c).vert (n + 1) = some (.inr (c.vert n)) := by rfl

theorem twoChildInlEmb_injective (hT : T.IsTree) (hP : P.IsTree) :
    Function.Injective (twoChildInlEmb v₀ w₀ hT hP) := fun _ _ h ↦
  DescendantChain.ext (funext fun n ↦ Sum.inl.inj (Option.some.inj (congrArg (·.vert (n + 1)) h)))
theorem twoChildInrEmb_injective (hT : T.IsTree) (hP : P.IsTree) :
    Function.Injective (twoChildInrEmb v₀ w₀ hT hP) := fun _ _ h ↦
  DescendantChain.ext (funext fun n ↦ Sum.inr.inj (Option.some.inj (congrArg (·.vert (n + 1)) h)))

theorem range_twoChildInlEmb_eq_sectorCylinder (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (twoChildInlEmb v₀ w₀ hT hP) =
      sectorCylinder (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot (some (.inl v₀)) := by
  ext c
  rw [Set.mem_range, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inl hT hP v₀, vertexLength_self, Nat.zero_add]
  refine ⟨by rintro ⟨c', rfl⟩; simp [c'.vert_zero], fun hc1 ↦ ?_⟩
  have hv (n : ℕ) : ∃ v, c.vert (n + 1) = some (.inl v) := by
    induction n with | zero => exact ⟨v₀, hc1⟩ | succ n ih =>
      obtain ⟨v, hv⟩ := ih; rcases h : c.vert (n + 2) with _ | (v' | w')
      · exact (twoChildGraph_isChild_some_none v₀ w₀ hT hP _
          (by have hs := c.isChild_succ (n + 1); rw [hv, h] at hs; exact hs)).elim
      · exact ⟨v', rfl⟩
      · exact (twoChildGraph_isChild_inl_inr v₀ w₀ hT hP v w'
          (by have hs := c.isChild_succ (n + 1); rw [hv, h] at hs; exact hs)).elim
  refine ⟨⟨fun n ↦ (hv n).choose, Sum.inl.inj (Option.some.inj
    ((hv 0).choose_spec.symm.trans hc1)), fun n ↦ (twoChildGraph_isChild_inl_inl v₀ w₀ hT hP _ _).mp
      ((hv n).choose_spec ▸ (hv (n + 1)).choose_spec ▸ c.isChild_succ (n + 1))⟩,
    DescendantChain.ext (funext fun | 0 => c.vert_zero.symm | n + 1 => (hv n).choose_spec.symm)⟩

theorem range_twoChildInrEmb_eq_sectorCylinder (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (twoChildInrEmb v₀ w₀ hT hP) =
      sectorCylinder (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot (some (.inr w₀)) := by
  ext c
  rw [Set.mem_range, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inr hT hP w₀, vertexLength_self, Nat.zero_add]
  refine ⟨by rintro ⟨c', rfl⟩; simp [c'.vert_zero], fun hc1 ↦ ?_⟩
  have hw (n : ℕ) : ∃ w, c.vert (n + 1) = some (.inr w) := by
    induction n with | zero => exact ⟨w₀, hc1⟩ | succ n ih =>
      obtain ⟨w, hw⟩ := ih; rcases h : c.vert (n + 2) with _ | (v' | w')
      · exact (twoChildGraph_isChild_some_none v₀ w₀ hT hP _
          (by have hs := c.isChild_succ (n + 1); rw [hw, h] at hs; exact hs)).elim
      · exact (twoChildGraph_isChild_inr_inl v₀ w₀ hT hP w v'
          (by have hs := c.isChild_succ (n + 1); rw [hw, h] at hs; exact hs)).elim
      · exact ⟨w', rfl⟩
  refine ⟨⟨fun n ↦ (hw n).choose, Sum.inr.inj (Option.some.inj
    ((hw 0).choose_spec.symm.trans hc1)), fun n ↦ (twoChildGraph_isChild_inr_inr v₀ w₀ hT hP _ _).mp
      ((hw n).choose_spec ▸ (hw (n + 1)).choose_spec ▸ c.isChild_succ (n + 1))⟩,
    DescendantChain.ext (funext fun | 0 => c.vert_zero.symm | n + 1 => (hw n).choose_spec.symm)⟩

theorem disjoint_range_twoChildInlEmb_twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Disjoint (Set.range (twoChildInlEmb v₀ w₀ hT hP)) (Set.range (twoChildInrEmb v₀ w₀ hT hP)) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    have h := congrArg (·.vert 1) (h1.trans h2.symm); simp at h

theorem range_twoChildInlEmb_union_range_twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (twoChildInlEmb v₀ w₀ hT hP) ∪ Set.range (twoChildInrEmb v₀ w₀ hT hP) =
      Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro c
  have hch := c.isChild_succ 0; rw [c.vert_zero] at hch
  change (isTree_twoChildGraph hT hP v₀ w₀).IsChild twoChildRoot none (c.vert 1) at hch
  rcases h1 : c.vert 1 with _ | (v₁ | w₁)
  · rw [h1] at hch; exact hch.adj.elim
  · left; rw [range_twoChildInlEmb_eq_sectorCylinder, mem_sectorCylinder_iff_vert,
      twoChildGraph_vertexLength_inl hT hP v₀, vertexLength_self, Nat.zero_add]
    rw [h1, twoChildGraph_isChild_none_inl v₀ w₀ hT hP] at hch; simpa [h1] using hch
  · right; rw [range_twoChildInrEmb_eq_sectorCylinder, mem_sectorCylinder_iff_vert,
      twoChildGraph_vertexLength_inr hT hP w₀, vertexLength_self, Nat.zero_add]
    rw [h1, twoChildGraph_isChild_none_inr v₀ w₀ hT hP] at hch; simpa [h1] using hch

theorem range_twoChildInlEmb_eq_compl (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (twoChildInlEmb v₀ w₀ hT hP) = (Set.range (twoChildInrEmb v₀ w₀ hT hP))ᶜ := by
  ext c
  exact ⟨fun h ↦ Set.disjoint_left.mp (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP) h,
    (Set.eq_univ_iff_forall.mp
      (range_twoChildInlEmb_union_range_twoChildInrEmb v₀ w₀ hT hP) c).resolve_right⟩
theorem range_twoChildInrEmb_eq_compl (hT : T.IsTree) (hP : P.IsTree) :
    Set.range (twoChildInrEmb v₀ w₀ hT hP) = (Set.range (twoChildInlEmb v₀ w₀ hT hP))ᶜ := by
  rw [range_twoChildInlEmb_eq_compl, compl_compl]
theorem measurableSet_range_twoChildInlEmb (hT : T.IsTree) (hP : P.IsTree) :
    MeasurableSet (Set.range (twoChildInlEmb v₀ w₀ hT hP)) :=
  range_twoChildInlEmb_eq_sectorCylinder v₀ w₀ hT hP ▸ measurableSet_sectorCylinder _ _ _
theorem measurableSet_range_twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    MeasurableSet (Set.range (twoChildInrEmb v₀ w₀ hT hP)) :=
  range_twoChildInrEmb_eq_sectorCylinder v₀ w₀ hT hP ▸ measurableSet_sectorCylinder _ _ _

private lemma twoChildInlEmb_preimage_none {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) :
    twoChildInlEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot none =
      Set.univ := by
  rw [← twoChildRoot_eq (VT := VT) (VP := VP), sectorCylinder_root, Set.preimage_univ]
private lemma twoChildInlEmb_preimage_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    twoChildInlEmb v₀ w₀ hT hP ⁻¹'
        sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot (some (.inl v)) =
      sectorCylinder hT v₀ v := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inl hT hP, twoChildInlEmb_vert_succ, Option.some.injEq,
    Sum.inl.injEq]
private lemma twoChildInlEmb_preimage_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    twoChildInlEmb v₀ w₀ hT hP ⁻¹'
        sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot (some (.inr w)) = ∅ := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inr hT hP, twoChildInlEmb_vert_succ, Option.some.injEq,
    Set.mem_empty_iff_false, reduceCtorEq]
private lemma twoChildInrEmb_preimage_none {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) :
    twoChildInrEmb v₀ w₀ hT hP ⁻¹' sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot none =
      Set.univ := by
  rw [← twoChildRoot_eq (VT := VT) (VP := VP), sectorCylinder_root, Set.preimage_univ]
private lemma twoChildInrEmb_preimage_inl {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (v : VT) :
    twoChildInrEmb v₀ w₀ hT hP ⁻¹'
        sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot (some (.inl v)) = ∅ := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inl hT hP, twoChildInrEmb_vert_succ, Option.some.injEq,
    Set.mem_empty_iff_false, reduceCtorEq]
private lemma twoChildInrEmb_preimage_inr {v₀ w₀} (hT : T.IsTree) (hP : P.IsTree) (w : VP) :
    twoChildInrEmb v₀ w₀ hT hP ⁻¹'
        sectorCylinder (tcU hT hP v₀ w₀) twoChildRoot (some (.inr w)) =
      sectorCylinder hP w₀ w := by
  ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff_vert,
    twoChildGraph_vertexLength_inr hT hP, twoChildInrEmb_vert_succ, Option.some.injEq,
    Sum.inr.injEq]

theorem continuous_twoChildInlEmb (hT : T.IsTree) (hP : P.IsTree) :
    Continuous (twoChildInlEmb v₀ w₀ hT hP) := by
  refine continuous_generateFrom_iff.mpr ?_; rintro s ⟨_ | (v | w), rfl⟩
  · rw [twoChildInlEmb_preimage_none hT hP]; exact isOpen_univ
  · rw [twoChildInlEmb_preimage_inl hT hP]; exact isOpen_sectorCylinder hT v₀ v
  · rw [twoChildInlEmb_preimage_inr hT hP]; exact isOpen_empty
theorem continuous_twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) :
    Continuous (twoChildInrEmb v₀ w₀ hT hP) := by
  refine continuous_generateFrom_iff.mpr ?_; rintro s ⟨_ | (v | w), rfl⟩
  · rw [twoChildInrEmb_preimage_none hT hP]; exact isOpen_univ
  · rw [twoChildInrEmb_preimage_inl hT hP]; exact isOpen_empty
  · rw [twoChildInrEmb_preimage_inr hT hP]; exact isOpen_sectorCylinder hP w₀ w
theorem measurable_twoChildInlEmb (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] : Measurable (twoChildInlEmb v₀ w₀ hT hP) :=
  (continuous_twoChildInlEmb v₀ w₀ hT hP).measurable
theorem measurable_twoChildInrEmb (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] : Measurable (twoChildInrEmb v₀ w₀ hT hP) :=
  (continuous_twoChildInrEmb v₀ w₀ hT hP).measurable

/-- Canonical homeomorphism `DescendantChain hT v₀ ⊕ DescendantChain hP w₀ ≃ₜ DescendantChain U`.
-/
def twoChildSumEquiv (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite] [P.LocallyFinite] :
    DescendantChain hT v₀ ⊕ DescendantChain hP w₀ ≃ₜ
      DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot :=
  ((continuous_twoChildInlEmb v₀ w₀ hT hP).sumElim
    (continuous_twoChildInrEmb v₀ w₀ hT hP)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun
      | .inl _, .inl _, h => congrArg Sum.inl (twoChildInlEmb_injective v₀ w₀ hT hP h)
      | .inl x, .inr y, h => (Set.disjoint_left.mp
          (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP) ⟨x, rfl⟩ ⟨y, h.symm⟩).elim
      | .inr x, .inl y, h => (Set.disjoint_left.mp
          (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP) ⟨y, rfl⟩ ⟨x, h⟩).elim
      | .inr _, .inr _, h => congrArg Sum.inr (twoChildInrEmb_injective v₀ w₀ hT hP h), fun c ↦ by
      rcases Set.eq_univ_iff_forall.mp
          (range_twoChildInlEmb_union_range_twoChildInrEmb v₀ w₀ hT hP) c
        with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> [exact ⟨.inl x, rfl⟩; exact ⟨.inr y, rfl⟩]⟩)

@[simp] theorem twoChildSumEquiv_inl (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (x : DescendantChain hT v₀) :
    twoChildSumEquiv v₀ w₀ hT hP (.inl x) = twoChildInlEmb v₀ w₀ hT hP x := by rfl
@[simp] theorem twoChildSumEquiv_inr (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (y : DescendantChain hP w₀) :
    twoChildSumEquiv v₀ w₀ hT hP (.inr y) = twoChildInrEmb v₀ w₀ hT hP y := by rfl
@[simp] theorem twoChildSumEquiv_symm_inl (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (x : DescendantChain hT v₀) :
    (twoChildSumEquiv v₀ w₀ hT hP).symm (twoChildInlEmb v₀ w₀ hT hP x) = .inl x := by
  rw [← twoChildSumEquiv_inl v₀ w₀ hT hP x, Homeomorph.symm_apply_apply]
@[simp] theorem twoChildSumEquiv_symm_inr (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite]
    [P.LocallyFinite] (y : DescendantChain hP w₀) :
    (twoChildSumEquiv v₀ w₀ hT hP).symm (twoChildInrEmb v₀ w₀ hT hP y) = .inr y := by
  rw [← twoChildSumEquiv_inr v₀ w₀ hT hP y, Homeomorph.symm_apply_apply]

section TwoChildMeasure
variable (hT : T.IsTree) (hP : P.IsTree) [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
  (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

private abbrev tcMeas {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty) :=
  inheritanceMeasure (tcU hT hP v₀ w₀) twoChildRoot
    (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)

private lemma twoChild_measure_eq_sum :
    tcMeas hT hP v₀ w₀ hneT hneP =
      (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hT v₀ hneT).map (twoChildInlEmb v₀ w₀ hT hP) +
        (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hP w₀ hneP).map (twoChildInrEmb v₀ w₀ hT hP) := by
  classical
  let ν : Measure (tcChain hT hP v₀ w₀) :=
    (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hT v₀ hneT).map (twoChildInlEmb v₀ w₀ hT hP) +
      (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hP w₀ hneP).map (twoChildInrEmb v₀ w₀ hT hP)
  have hsum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have huniv : IsProbabilityMeasure ν := ⟨by
    simp [ν, Measure.map_apply (measurable_twoChildInlEmb v₀ w₀ hT hP) .univ,
      Measure.map_apply (measurable_twoChildInrEmb v₀ w₀ hT hP) .univ, hsum]⟩
  refine (inheritanceMeasure_eq_of_cylinder (tcU hT hP v₀ w₀) twoChildRoot
    (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP) ν fun u ↦ ?_).symm
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_twoChildInlEmb v₀ w₀ hT hP)
      (measurableSet_sectorCylinder (tcU hT hP v₀ w₀) _ u),
    Measure.map_apply (measurable_twoChildInrEmb v₀ w₀ hT hP)
      (measurableSet_sectorCylinder (tcU hT hP v₀ w₀) _ u)]
  have hroot : (((tcU hT hP v₀ w₀).childrenFinset twoChildRoot none).card : ℝ≥0∞) = 2 := by
    simpa [twoChildRoot_eq] using
      congrArg (Nat.cast : ℕ → ℝ≥0∞) (twoChildChildrenFinset_root_card v₀ w₀ hT hP)
  rcases u with _ | (v | w)
  · rw [twoChildInlEmb_preimage_none hT hP, twoChildInrEmb_preimage_none hT hP,
      ← twoChildRoot_eq (VT := VT) (VP := VP), sectorCylinder_root]; simp [hsum]
  · rw [twoChildInlEmb_preimage_inl hT hP, twoChildInrEmb_preimage_inl hT hP, measure_empty,
      mul_zero, add_zero, inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder,
      strictAncestorFinset_twoChild_inl hT hP, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj (Option.some.inj h)), hroot, one_div]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun a _ ↦ ?_)
    rw [show (tcU hT hP v₀ w₀).childrenFinset twoChildRoot (some (.inl a)) =
        (hT.childrenFinset v₀ a).image (fun u ↦ some (.inl u)) by
        ext (_ | (v' | w')) <;> simp [IsTree.mem_childrenFinset_iff,
          twoChildGraph_isChild_inl_inl v₀ w₀ hT hP, twoChildGraph_isChild_some_none v₀ w₀ hT hP,
          twoChildGraph_isChild_inl_inr v₀ w₀ hT hP],
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h))]
  · rw [twoChildInlEmb_preimage_inr hT hP, twoChildInrEmb_preimage_inr hT hP, measure_empty,
      mul_zero, zero_add, inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder,
      strictAncestorFinset_twoChild_inr hT hP, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj (Option.some.inj h)), hroot, one_div]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun a _ ↦ ?_)
    rw [show (tcU hT hP v₀ w₀).childrenFinset twoChildRoot (some (.inr a)) =
        (hP.childrenFinset w₀ a).image (fun u ↦ some (.inr u)) by
        ext (_ | (v' | w')) <;> simp [IsTree.mem_childrenFinset_iff,
          twoChildGraph_isChild_inr_inr v₀ w₀ hT hP, twoChildGraph_isChild_some_none v₀ w₀ hT hP,
          twoChildGraph_isChild_inr_inl v₀ w₀ hT hP],
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h))]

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

theorem inheritanceMeasure_twoChild_restrict_inl :
    (inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (twoChildInlEmb v₀ w₀ hT hP)) =
      (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hT v₀ hneT).map (twoChildInlEmb v₀ w₀ hT hP) := by
  change (tcMeas hT hP v₀ w₀ hneT hneP).restrict _ = _; rw [twoChild_measure_eq_sum]
  exact restrict_add_smul_map_left _ _ (measurable_twoChildInlEmb v₀ w₀ hT hP)
    (measurable_twoChildInrEmb v₀ w₀ hT hP) (measurableSet_range_twoChildInlEmb v₀ w₀ hT hP)
    (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP) _ _

theorem inheritanceMeasure_twoChild_restrict_inr :
    (inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (twoChildInrEmb v₀ w₀ hT hP)) =
      (1 / 2 : ℝ≥0∞) • (inheritanceMeasure hP w₀ hneP).map (twoChildInrEmb v₀ w₀ hT hP) := by
  change (tcMeas hT hP v₀ w₀ hneT hneP).restrict _ = _; rw [twoChild_measure_eq_sum, add_comm]
  exact restrict_add_smul_map_left _ _ (measurable_twoChildInrEmb v₀ w₀ hT hP)
    (measurable_twoChildInlEmb v₀ w₀ hT hP) (measurableSet_range_twoChildInrEmb v₀ w₀ hT hP)
    (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP).symm _ _

theorem inheritanceMeasure_twoChild_range_inl :
    inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)
        (Set.range (twoChildInlEmb v₀ w₀ hT hP)) = (1 / 2 : ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ,
    inheritanceMeasure_twoChild_restrict_inl v₀ w₀ hT hP hneT hneP, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_twoChildInlEmb v₀ w₀ hT hP) .univ]; simp

theorem inheritanceMeasure_twoChild_range_inr :
    inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)
        (Set.range (twoChildInrEmb v₀ w₀ hT hP)) = (1 / 2 : ℝ≥0∞) := by
  rw [← Measure.restrict_apply_univ,
    inheritanceMeasure_twoChild_restrict_inr v₀ w₀ hT hP hneT hneP, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_twoChildInrEmb v₀ w₀ hT hP) .univ]; simp

theorem two_mul_inheritanceMeasure_twoChild_range_inl :
    2 * inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)
        (Set.range (twoChildInlEmb v₀ w₀ hT hP)) = 1 := by
  rw [inheritanceMeasure_twoChild_range_inl v₀ w₀ hT hP hneT hneP, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem two_mul_inheritanceMeasure_twoChild_range_inr :
    2 * inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)
        (Set.range (twoChildInrEmb v₀ w₀ hT hP)) = 1 := by
  rw [inheritanceMeasure_twoChild_range_inr v₀ w₀ hT hP hneT hneP, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem two_smul_inheritanceMeasure_twoChild_restrict_inl :
    (2 : ℝ≥0∞) • ((inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (twoChildInlEmb v₀ w₀ hT hP))) =
      (inheritanceMeasure hT v₀ hneT).map (twoChildInlEmb v₀ w₀ hT hP) := by
  rw [inheritanceMeasure_twoChild_restrict_inl v₀ w₀ hT hP hneT hneP, smul_smul, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

theorem two_smul_inheritanceMeasure_twoChild_restrict_inr :
    (2 : ℝ≥0∞) • ((inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)).restrict
        (Set.range (twoChildInrEmb v₀ w₀ hT hP))) =
      (inheritanceMeasure hP w₀ hneP).map (twoChildInrEmb v₀ w₀ hT hP) := by
  rw [inheritanceMeasure_twoChild_restrict_inr v₀ w₀ hT hP hneT hneP, smul_smul, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

end TwoChildMeasure
end TwoChildTree

section TwoChildDeltaAndBoltzmann
variable {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
variable (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP)

/-- Number of particle coordinates $N_{\mathcal{P}}(\vec{\mathbf{u}})$ in $\mathcal{P}$. -/
def twoChildNumInP {N : ℕ}
    (v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) : ℕ :=
  ∑ i : Fin N, (Set.range (twoChildInrEmb v₀ w₀ hT hP)).indicator (fun _ ↦ 1) (v i)
theorem twoChildNumInP_def {N : ℕ}
    (v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    twoChildNumInP hT hP v₀ w₀ v =
      ∑ i : Fin N, (Set.range (twoChildInrEmb v₀ w₀ hT hP)).indicator (fun _ ↦ 1) (v i) := by
  rfl
theorem twoChildNumInP_eq_card_filter {N : ℕ}
    [DecidablePred (· ∈ Set.range (twoChildInrEmb v₀ w₀ hT hP))]
    (v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    twoChildNumInP hT hP v₀ w₀ v =
      (Finset.univ.filter fun i ↦ v i ∈ Set.range (twoChildInrEmb v₀ w₀ hT hP)).card := by
  rw [twoChildNumInP_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : v i ∈ Set.range (twoChildInrEmb v₀ w₀ hT hP) <;> simp [hi]
private lemma twoChildNumInP_le {N : ℕ} (v : Fin N → tcChain hT hP v₀ w₀) :
    twoChildNumInP hT hP v₀ w₀ v ≤ N := by
  classical
  simpa [twoChildNumInP_eq_card_filter] using (Finset.card_filter_le Finset.univ _).trans_eq (by
    simp)

variable [T.LocallyFinite] [P.LocallyFinite]
variable (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
variable (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty)

/-- Modified ultrametric $\Delta_{\mathcal{U}}$ for the symmetric two-child gluing
(`randomtree.tex:369–372`). -/
def twoChildDelta
    (x y : DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) : ℝ :=
  Sum.elim
    (fun x' ↦ Sum.elim (fun y' ↦ treeDist hT v₀ hneT x' y') (fun _ ↦ 1)
      ((twoChildSumEquiv v₀ w₀ hT hP).symm y))
    (fun x' ↦ Sum.elim (fun _ ↦ 1) (fun y' ↦ treeDist hP w₀ hneP x' y')
      ((twoChildSumEquiv v₀ w₀ hT hP).symm y))
    ((twoChildSumEquiv v₀ w₀ hT hP).symm x)

@[simp] theorem twoChildDelta_inl_inl (x' y' : DescendantChain hT v₀) :
    twoChildDelta hT hP v₀ w₀ hneT hneP
      (twoChildInlEmb v₀ w₀ hT hP x') (twoChildInlEmb v₀ w₀ hT hP y') =
      treeDist hT v₀ hneT x' y' := by simp [twoChildDelta]
@[simp] theorem twoChildDelta_inr_inr (x' y' : DescendantChain hP w₀) :
    twoChildDelta hT hP v₀ w₀ hneT hneP
      (twoChildInrEmb v₀ w₀ hT hP x') (twoChildInrEmb v₀ w₀ hT hP y') =
      treeDist hP w₀ hneP x' y' := by simp [twoChildDelta]
@[simp] theorem twoChildDelta_inl_inr (x' : DescendantChain hT v₀) (y' : DescendantChain hP w₀) :
    twoChildDelta hT hP v₀ w₀ hneT hneP
      (twoChildInlEmb v₀ w₀ hT hP x') (twoChildInrEmb v₀ w₀ hT hP y') = 1 := by
  simp [twoChildDelta]
@[simp] theorem twoChildDelta_inr_inl (x' : DescendantChain hP w₀) (y' : DescendantChain hT v₀) :
    twoChildDelta hT hP v₀ w₀ hneT hneP
      (twoChildInrEmb v₀ w₀ hT hP x') (twoChildInlEmb v₀ w₀ hT hP y') = 1 := by
  simp [twoChildDelta]

theorem twoChildDelta_nonneg
    (x y : DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    0 ≤ twoChildDelta hT hP v₀ w₀ hneT hneP x y := by
  cases hx : (twoChildSumEquiv v₀ w₀ hT hP).symm x <;>
    cases hy : (twoChildSumEquiv v₀ w₀ hT hP).symm y <;>
    simp [twoChildDelta, hx, hy, treeDist_nonneg]
theorem twoChildDelta_le_one
    (x y : DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    twoChildDelta hT hP v₀ w₀ hneT hneP x y ≤ 1 := by
  cases hx : (twoChildSumEquiv v₀ w₀ hT hP).symm x <;>
    cases hy : (twoChildSumEquiv v₀ w₀ hT hP).symm y <;>
    simp only [twoChildDelta, hx, hy, Sum.elim_inl, Sum.elim_inr] <;>
    first | exact treeDist_le_one hT v₀ hneT _ _ | exact treeDist_le_one hP w₀ hneP _ _
          | exact le_rfl
theorem twoChildDelta_symm
    (x y : DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    twoChildDelta hT hP v₀ w₀ hneT hneP x y = twoChildDelta hT hP v₀ w₀ hneT hneP y x := by
  cases hx : (twoChildSumEquiv v₀ w₀ hT hP).symm x <;>
    cases hy : (twoChildSumEquiv v₀ w₀ hT hP).symm y <;>
    simp [twoChildDelta, hx, hy, treeDist_symm]
theorem twoChildDelta_triangle_max
    (x y z : DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot) :
    twoChildDelta hT hP v₀ w₀ hneT hneP x z ≤
      max (twoChildDelta hT hP v₀ w₀ hneT hneP x y)
        (twoChildDelta hT hP v₀ w₀ hneT hneP y z) := by
  have hle := twoChildDelta_le_one hT hP v₀ w₀ hneT hneP x z
  cases hx : (twoChildSumEquiv v₀ w₀ hT hP).symm x <;>
    cases hy : (twoChildSumEquiv v₀ w₀ hT hP).symm y <;>
    cases hz : (twoChildSumEquiv v₀ w₀ hT hP).symm z <;>
    simp only [twoChildDelta, hx, hy, hz, Sum.elim_inl, Sum.elim_inr] at hle ⊢ <;> first
      | exact treeDist_triangle_max hT v₀ hneT _ _ _
      | exact treeDist_triangle_max hP w₀ hneP _ _ _
      | exact le_max_left _ _ | exact le_max_right _ _ | exact hle.trans (le_max_left _ _)

theorem continuous_twoChildDelta :
    Continuous (Function.uncurry (twoChildDelta hT hP v₀ w₀ hneT hneP)) := by
  let e := ((twoChildSumEquiv v₀ w₀ hT hP).prodCongr (twoChildSumEquiv v₀ w₀ hT hP)).symm.trans
    ((Homeomorph.sumProdDistrib (X := DescendantChain hT v₀) (Y := DescendantChain hP w₀)
      (Z := DescendantChain hT v₀ ⊕ DescendantChain hP w₀)).trans
      (Homeomorph.prodSumDistrib.sumCongr Homeomorph.prodSumDistrib))
  rw [show Function.uncurry (twoChildDelta hT hP v₀ w₀ hneT hneP) =
      (Sum.elim (Sum.elim (fun p ↦ treeDist hT v₀ hneT p.1 p.2) (fun _ ↦ 1))
        (Sum.elim (fun _ ↦ 1) (fun p ↦ treeDist hP w₀ hneP p.1 p.2))) ∘ e by
    ext ⟨x, y⟩; dsimp [e]
    cases hx : (twoChildSumEquiv v₀ w₀ hT hP).symm x <;>
      cases hy : (twoChildSumEquiv v₀ w₀ hT hP).symm y <;>
      simp only [twoChildDelta, hx, hy, Sum.elim_inl, Sum.elim_inr] <;> rfl]
  exact (((continuous_treeDist hT v₀ hneT).sumElim continuous_const).sumElim
    (continuous_const.sumElim (continuous_treeDist hP w₀ hneP))).comp e.continuous

theorem measurable_twoChildDelta :
    Measurable (Function.uncurry (twoChildDelta hT hP v₀ w₀ hneT hneP)) :=
  (continuous_twoChildDelta hT hP v₀ w₀ hneT hneP).measurable

/-- Energy-cost-weighted canonical partition function $Z_{N, \mathcal{U}}(\beta)$ on the
two-child glued tree (`randomtree.tex:373–379`). -/
def twoChildCanonicalPartition (E : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  (N ! : ℝ)⁻¹ *
    ∫ v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot,
      Real.exp (-β * E (twoChildNumInP hT hP v₀ w₀ v)) *
        boltzmannKernel (twoChildDelta hT hP v₀ w₀ hneT hneP) β v
      ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP))
theorem twoChildCanonicalPartition_def (E : ℕ → ℝ) (N : ℕ) (β : ℝ) :
    twoChildCanonicalPartition hT hP v₀ w₀ hneT hneP E N β = (N ! : ℝ)⁻¹ *
      ∫ v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot,
        Real.exp (-β * E (twoChildNumInP hT hP v₀ w₀ v)) *
          boltzmannKernel (twoChildDelta hT hP v₀ w₀ hneT hneP) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
          (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)) := by rfl

/-- Unnormalized $N_{\mathcal{P}}$-weighted integral on the two-child glued tree. -/
def twoChildNumInPWeighted (E : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  (N ! : ℝ)⁻¹ *
    ∫ v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot,
      (twoChildNumInP hT hP v₀ w₀ v : ℝ) *
        Real.exp (-β * E (twoChildNumInP hT hP v₀ w₀ v)) *
        boltzmannKernel (twoChildDelta hT hP v₀ w₀ hneT hneP) β v
      ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
        (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP))
theorem twoChildNumInPWeighted_def (E : ℕ → ℝ) (N : ℕ) (β : ℝ) :
    twoChildNumInPWeighted hT hP v₀ w₀ hneT hneP E N β = (N ! : ℝ)⁻¹ *
      ∫ v : Fin N → DescendantChain (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot,
        (twoChildNumInP hT hP v₀ w₀ v : ℝ) *
          Real.exp (-β * E (twoChildNumInP hT hP v₀ w₀ v)) *
          boltzmannKernel (twoChildDelta hT hP v₀ w₀ hneT hneP) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_twoChildGraph hT hP v₀ w₀) twoChildRoot
          (twoChildChildren_nonempty v₀ w₀ hT hP hneT hneP)) := by rfl

private abbrev tcDelta {VT VP : Type*} {T : SimpleGraph VT} {P : SimpleGraph VP}
    (hT : T.IsTree) (hP : P.IsTree) (v₀ : VT) (w₀ : VP) [T.LocallyFinite] [P.LocallyFinite]
    (hneT : ∀ v : VT, (hT.children v₀ v).Nonempty)
    (hneP : ∀ w : VP, (hP.children w₀ w).Nonempty) :=
  twoChildDelta hT hP v₀ w₀ hneT hneP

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

private lemma boltzmannKernel_twoChildDelta_inl {n : ℕ} (β : ℝ)
    (y : Fin n → DescendantChain hT v₀) :
    boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β
        (fun i ↦ twoChildInlEmb v₀ w₀ hT hP (y i)) =
      boltzmannKernel (treeDist hT v₀ hneT) β y :=
  Finset.prod_congr rfl fun _ _ ↦ by dsimp only [tcDelta]; rw [twoChildDelta_inl_inl]

private lemma boltzmannKernel_twoChildDelta_inr {n : ℕ} (β : ℝ)
    (y : Fin n → DescendantChain hP w₀) :
    boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β
        (fun i ↦ twoChildInrEmb v₀ w₀ hT hP (y i)) =
      boltzmannKernel (treeDist hP w₀ hneP) β y :=
  Finset.prod_congr rfl fun _ _ ↦ by dsimp only [tcDelta]; rw [twoChildDelta_inr_inr]

private lemma twoChild_inr_sector_eq (n : ℕ) (β : ℝ) :
    (n ! : ℝ)⁻¹ * ∫ y : Fin n → tcChain hT hP v₀ w₀,
        boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β y ∂(Measure.pi fun _ ↦
          (tcMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (twoChildInrEmb v₀ w₀ hT hP))) =
      (2 : ℝ) ^ (-(n : ℝ)) * canonicalPartition hP w₀ hneP n β := by
  rw [pi_restrict_map_integral (inheritanceMeasure hP w₀ hneP) (twoChildInrEmb v₀ w₀ hT hP)
    (measurable_twoChildInrEmb v₀ w₀ hT hP) _ _
    (inheritanceMeasure_twoChild_restrict_inr v₀ w₀ hT hP hneT hneP) n _
    (measurable_boltzmannKernel (measurable_twoChildDelta hT hP v₀ w₀ hneT hneP) β)]
  simp_rw [boltzmannKernel_twoChildDelta_inr]
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div, inv_pow,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num), canonicalPartition_def]; ring

private lemma twoChild_inl_sector_eq (n : ℕ) (β : ℝ) :
    (n ! : ℝ)⁻¹ * ∫ z : Fin n → tcChain hT hP v₀ w₀,
        boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β z ∂(Measure.pi fun _ ↦
          (tcMeas hT hP v₀ w₀ hneT hneP).restrict (Set.range (twoChildInlEmb v₀ w₀ hT hP))) =
      (2 : ℝ) ^ (-(n : ℝ)) * canonicalPartition hT v₀ hneT n β := by
  rw [pi_restrict_map_integral (inheritanceMeasure hT v₀ hneT) (twoChildInlEmb v₀ w₀ hT hP)
    (measurable_twoChildInlEmb v₀ w₀ hT hP) _ _
    (inheritanceMeasure_twoChild_restrict_inl v₀ w₀ hT hP hneT hneP) n _
    (measurable_boltzmannKernel (measurable_twoChildDelta hT hP v₀ w₀ hneT hneP) β)]
  simp_rw [boltzmannKernel_twoChildDelta_inl]
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div, inv_pow,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num), canonicalPartition_def]; ring

private lemma twoChild_weighted_integral_eq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (w : ℕ → ℝ) :
    (N ! : ℝ)⁻¹ * ∫ v : Fin N → tcChain hT hP v₀ w₀,
        w (twoChildNumInP hT hP v₀ w₀ v) *
          boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β v
        ∂(Measure.pi fun _ ↦ tcMeas hT hP v₀ w₀ hneT hneP) =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        w n * canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β := by
  let C : ℝ := ∑ k ∈ Finset.range (N + 1), |w k|
  have hC : ∀ k ≤ N, |w k| ≤ C := fun k hk ↦
    Finset.single_le_sum (f := fun j ↦ |w j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm_w : Measurable fun v : Fin N → tcChain hT hP v₀ w₀ ↦
      w (twoChildNumInP hT hP v₀ w₀ v) :=
    measurable_from_top.comp <| by
      rw [funext (twoChildNumInP_def hT hP v₀ w₀ (N := N))]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_const.indicator
        (measurableSet_range_twoChildInrEmb v₀ w₀ hT hP)).comp (measurable_pi_apply i)
  have h_int : Integrable (fun v : Fin N → tcChain hT hP v₀ w₀ ↦
      w (twoChildNumInP hT hP v₀ w₀ v) * boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β v)
      (Measure.pi fun _ ↦ tcMeas hT hP v₀ w₀ hneT hneP) :=
    Integrable.of_bound (hm_w.mul (measurable_boltzmannKernel
      (measurable_twoChildDelta hT hP v₀ w₀ hneT hneP) β)).aestronglyMeasurable C
      (ae_of_all _ fun v ↦ by
        have hk0 := boltzmannKernel_nonneg (twoChildDelta_nonneg hT hP v₀ w₀ hneT hneP) β v
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
        exact (mul_le_mul (hC _ (twoChildNumInP_le hT hP v₀ w₀ v))
          (boltzmannKernel_le_one (twoChildDelta_nonneg hT hP v₀ w₀ hneT hneP)
            (twoChildDelta_le_one hT hP v₀ w₀ hneT hneP) hβ v) hk0
          ((abs_nonneg (w 0)).trans (hC 0 (Nat.zero_le N)))).trans (by simp))
  have hsplit := twoSector_weighted_integral_eq (N := N)
    (tcMeas hT hP v₀ w₀ hneT hneP) (Set.range (twoChildInrEmb v₀ w₀ hT hP))
    (Set.range (twoChildInlEmb v₀ w₀ hT hP)) (measurableSet_range_twoChildInrEmb v₀ w₀ hT hP)
    (measurableSet_range_twoChildInlEmb v₀ w₀ hT hP)
    (disjoint_range_twoChildInlEmb_twoChildInrEmb v₀ w₀ hT hP).symm
    (Set.union_comm _ _ ▸ range_twoChildInlEmb_union_range_twoChildInrEmb v₀ w₀ hT hP)
    (tcDelta hT hP v₀ w₀ hneT hneP) β
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨twoChildDelta_inr_inl .., twoChildDelta_inl_inr ..⟩) w
    (by simpa only [twoChildNumInP_def] using h_int)
  rw [show (fun v : Fin N → tcChain hT hP v₀ w₀ ↦ w (twoChildNumInP hT hP v₀ w₀ v) *
      boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β v) =
      fun v ↦ w (∑ i, (Set.range (twoChildInrEmb v₀ w₀ hT hP)).indicator (fun _ ↦ 1) (v i)) *
        boltzmannKernel (tcDelta hT hP v₀ w₀ hneT hneP) β v from rfl, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [twoChild_inr_sector_eq, twoChild_inl_sector_eq]
  have hpow : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-((N - n : ℕ) : ℝ)) = (2 : ℝ) ^ (-(N : ℝ)) := by
    rw [← Real.rpow_add (by norm_num), Nat.cast_sub hle]; congr 1; ring
  calc w n * ((2 : ℝ) ^ (-(n : ℝ)) * canonicalPartition hP w₀ hneP n β) *
        ((2 : ℝ) ^ (-((N - n : ℕ) : ℝ)) * canonicalPartition hT v₀ hneT (N - n) β)
      = ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-((N - n : ℕ) : ℝ))) *
          (w n * canonicalPartition hP w₀ hneP n β * canonicalPartition hT v₀ hneT (N - n) β) := by
        ring
    _ = _ := by rw [hpow]

/-- Exact deterministic factorization of `twoChildCanonicalPartition` (`2^(-N)` factor). -/
theorem twoChildCanonicalPartition_eq (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    twoChildCanonicalPartition hT hP v₀ w₀ hneT hneP E N β =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        Real.exp (-β * E n) * canonicalPartition hP w₀ hneP n β *
          canonicalPartition hT v₀ hneT (N - n) β := by
  rw [twoChildCanonicalPartition_def]
  exact twoChild_weighted_integral_eq hT hP v₀ w₀ hneT hneP N hβ (fun n ↦ Real.exp (-β * E n))

/-- Exact deterministic factorization of `twoChildNumInPWeighted` (`2^(-N)` factor). -/
theorem twoChildNumInPWeighted_eq (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    twoChildNumInPWeighted hT hP v₀ w₀ hneT hneP E N β =
      (2 : ℝ) ^ (-(N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * Real.exp (-β * E n) * canonicalPartition hP w₀ hneP n β *
          canonicalPartition hT v₀ hneT (N - n) β := by
  rw [twoChildNumInPWeighted_def]
  simpa only [mul_assoc] using
    twoChild_weighted_integral_eq hT hP v₀ w₀ hneT hneP N hβ (fun n ↦ (n : ℝ) * Real.exp (-β * E n))

theorem twoChildCanonicalPartition_pos (E : ℕ → ℝ) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < twoChildCanonicalPartition hT hP v₀ w₀ hneT hneP E N β := by
  rw [twoChildCanonicalPartition_eq hT hP v₀ w₀ hneT hneP E N hβ]
  refine mul_pos (by positivity) (Finset.sum_pos (fun n _ ↦ ?_)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩)
  have := canonicalPartition_pos hP w₀ hneP n hβ
  have := canonicalPartition_pos hT v₀ hneT (N - n) hβ; positivity

end TwoChildDeltaAndBoltzmann

end Papers.arxiv_2407_06433
