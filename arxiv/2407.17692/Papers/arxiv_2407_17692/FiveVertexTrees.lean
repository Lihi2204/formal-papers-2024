module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.SpanningArborescence

import Mathlib.Data.Finset.Sort

/-!
# Rooted-Tree Faithfulness, Five-Vertex Families, and Spectrum Leaf Bounds

This module formalizes faithfulness $\Lambda(T_1) = \Lambda(T_2) \iff T_1 \cong T_2$, the
classification of the nine $5$-vertex rooted-tree families, principal spectrum downsets, and the
leaf-count lower bound on spectrum antichain width in Section 7
(`\label{AllTheFinitePrimeSets}`, lines 923–1008) of Carles Cardó, *Arithmetic and
$k$-maximality of the
cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.rootedTreeFamily_eq_iff_nonempty_rootedTreeIso`
- `Papers.arxiv_2407_17692.FreeAddMagma.fiveVertexTree`,
  `FreeAddMagma.existsUnique_rootedTreeIso_fiveVertexTree`,
  `FreeAddMagma.ncard_setOf_rootedTreeFamily_card_five`,
  `FreeAddMagma.rootedTreeFamily_fiveVertexTree_three`
- `Papers.arxiv_2407_17692.FreeAddMagma.primePrincipalDownset`,
  `FreeAddMagma.encard_leaves_le_antichainWidthENat_addPrimeSpectrum`,
  `FreeAddMagma.starGraph_fin_three_width_lt_leaves`,
  `FreeAddMagma.starGraph_fin_three_leaf_not_maximal`

## Source correspondence

- `\label{AllTheFinitePrimeSets}`: `FreeAddMagma.rootedTreeFamily_eq_iff_nonempty_rootedTreeIso`,
  `FreeAddMagma.fiveVertexTree`, `FreeAddMagma.existsUnique_rootedTreeIso_fiveVertexTree`,
  `FreeAddMagma.ncard_setOf_rootedTreeFamily_card_five`,
  `FreeAddMagma.rootedTreeFamily_fiveVertexTree_three`.
- `\label{NumberLeaves}`: `FreeAddMagma.primePrincipalDownset`,
  `FreeAddMagma.encard_leaves_le_antichainWidthENat_addPrimeSpectrum`,
  `FreeAddMagma.starGraph_fin_three_width_lt_leaves`,
  `FreeAddMagma.starGraph_fin_three_leaf_not_maximal`.

## Formalization Notes

- **Cardinality hypothesis $|\mathfrak{p}| = |T|$ in `\label{NumberLeaves}` (lines 996–1008,
  `arXiv:2407.17692v1`)**: Without $|\mathfrak{p}| = |T|$, non-injective substitutions violate
  the leaf-count lower bound (`starGraph_fin_three_width_lt_leaves`), and even when
  $|\mathfrak{p}| = |T|$ leaf images need not be $\le$-maximal
  (`starGraph_fin_three_leaf_not_maximal`); leaf-pruning complements prove the sharp bound under
  `p.ncard = Nat.card V` (`encard_leaves_le_antichainWidthENat_addPrimeSpectrum`).
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 1: Rooted-tree family faithfulness -/

namespace FreeAddMagma
open _root_.FreeAddMagma
section FamilyFaithfulness

private noncomputable def dyadicTreeEval {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ι : V → ℕ) (v : V) : FreeAddMagma Unit :=
  evalPmTerm (fun k ↦ (two : FreeAddMagma Unit) ^ (k + 1)) (fun _ _ ↦ true)
    (treeLabelization hT r ι v)
private theorem dyadicTreeEval_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ι : V → ℕ) : dyadicTreeEval hT r ι r = 1 := by simp [dyadicTreeEval]
private theorem dyadicTreeEval_of_ne_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ι : V → ℕ) {y : V} (hy : y ≠ r) : dyadicTreeEval hT r ι y =
      (two : FreeAddMagma Unit) ^ (ι y + 1) + dyadicTreeEval hT r ι (hT.treeParent r y) := by
  simp [dyadicTreeEval, treeLabelization_of_ne_root hT r ι hy]
private theorem dyadicTreeEval_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ι : V → ℕ) {x y : V} (hxy : hT.IsChild r x y) :
    dyadicTreeEval hT r ι y = (two : FreeAddMagma Unit) ^ (ι y + 1) + dyadicTreeEval hT r ι x := by
  rw [dyadicTreeEval_of_ne_root hT r ι hxy.ne_root, hT.isAncestor_treeParent_of_isChild hxy]

private theorem length_dyadicTreeEval_mod_two {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (ι : V → ℕ) (v : V) : (dyadicTreeEval hT r ι v).length % 2 = 1 := by
  suffices ∀ (n : ℕ) (w : V), T.vertexLength r w = n → (dyadicTreeEval hT r ι w).length % 2 = 1
    from this (T.vertexLength r v) v rfl
  intro n; induction n with
  | zero => intro w hw; rw [hT.vertexLength_eq_zero_iff.mp hw, dyadicTreeEval_root, length_one]
  | succ m ih =>
    intro w hw; have hw_ne : w ≠ r := by rintro rfl; rw [SimpleGraph.vertexLength_self] at hw; omega
    have hpar : T.vertexLength r (hT.treeParent r w) = m := by
      have := hT.vertexLength_treeParent_add_one hw_ne; omega
    have hih := ih (hT.treeParent r w) hpar
    rw [dyadicTreeEval_of_ne_root hT r ι hw_ne, length_add, length_pow, length_two, Nat.pow_succ]
    omega
private theorem dyadicTreeEval_injective {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ι : V → ℕ} (hι : Function.Injective ι) : Function.Injective (dyadicTreeEval hT r ι) := by
  intro u v huv; by_cases hu : u = r <;> by_cases hv : v = r
  · exact hu.trans hv.symm
  · subst hu; rw [dyadicTreeEval_root, dyadicTreeEval_of_ne_root hT u ι hv] at huv
    exact (one_ne_add _ _ huv).elim
  · subst hv; rw [dyadicTreeEval_of_ne_root hT v ι hu, dyadicTreeEval_root] at huv
    exact (add_ne_one _ _ huv).elim
  · rw [dyadicTreeEval_of_ne_root hT r ι hu, dyadicTreeEval_of_ne_root hT r ι hv] at huv
    have hlen := congrArg length (add_inj.mp huv).1; rw [length_pow, length_pow, length_two] at hlen
    exact hι (Nat.succ.inj (Nat.pow_right_injective (by omega : 1 < 2) hlen))
private theorem immChild_dyadicTreeEval_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ι : V → ℕ} (hι : Function.Injective ι) {x y : V} :
    ImmChild (dyadicTreeEval hT r ι y) (dyadicTreeEval hT r ι x) ↔ hT.IsChild r x y := by
  refine ⟨fun himm ↦ ?_, fun hxy ↦ ?_⟩
  · have hy : y ≠ r := by
      rintro rfl; rw [dyadicTreeEval_root, ← mem_immChildOutSet_iff, immChildOutSet_one] at himm
      exact himm
    have hmem : dyadicTreeEval hT r ι x ∈ immChildOutSet (dyadicTreeEval hT r ι y) := himm
    rw [dyadicTreeEval_of_ne_root hT r ι hy, immChildOutSet_add] at hmem
    rcases hmem with hpow | hpar
    · exfalso; have hodd := length_dyadicTreeEval_mod_two hT r ι x
      rw [hpow, length_pow, length_two, Nat.pow_succ] at hodd
      omega
    · exact (hT.treeParent_eq_iff hy).mp (dyadicTreeEval_injective hT r hι hpar).symm
  · rw [dyadicTreeEval_of_isChild hT r ι hxy]; exact immChild_add_right _ _
/-- Every finite rooted tree `(T, r)` on `V` realizes at least one prime set
`p ∈ rootedTreeFamily hT r` of full cardinality `p.ncard = Nat.card V`. -/
theorem exists_mem_rootedTreeFamily_ncard_eq_card {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : ∃ p ∈ rootedTreeFamily hT r, p.ncard = Nat.card V := by
  obtain ⟨ι, hι⟩ := exists_injective_nat V
  refine ⟨Set.range (dyadicTreeEval hT r ι), ⟨dyadicTreeEval hT r ι, dyadicTreeEval_root hT r ι,
    fun x y hxy ↦ ⟨two ^ (ι y + 1), true, dyadicTreeEval_of_isChild hT r ι hxy⟩, rfl⟩, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (dyadicTreeEval_injective hT r hι),
    Set.ncard_univ]

/-- Two finite rooted trees define the same prime-set family `rootedTreeFamily` if and only if
they are isomorphic as rooted trees (`SimpleGraph.TreeRootedIso`). -/
theorem rootedTreeFamily_eq_iff_nonempty_rootedTreeIso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) : rootedTreeFamily hT₁ r₁ = rootedTreeFamily hT₂ r₂ ↔
      Nonempty (SimpleGraph.TreeRootedIso hT₁ r₁ hT₂ r₂) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ rootedTreeFamily_eq_of_rootedTreeIso e⟩
  have hle₁₂ : Nat.card V₁ ≤ Nat.card V₂ := by
    obtain ⟨p₁, hp₁, hc₁⟩ := exists_mem_rootedTreeFamily_ncard_eq_card hT₁ r₁
    exact hc₁ ▸ ncard_le_card_of_mem_rootedTreeFamily (heq ▸ hp₁)
  have hle₂₁ : Nat.card V₂ ≤ Nat.card V₁ := by
    obtain ⟨p₂, hp₂, hc₂⟩ := exists_mem_rootedTreeFamily_ncard_eq_card hT₂ r₂
    exact hc₂ ▸ ncard_le_card_of_mem_rootedTreeFamily (heq.symm ▸ hp₂)
  have hcard_eq : Nat.card V₁ = Nat.card V₂ := le_antisymm hle₁₂ hle₂₁
  obtain ⟨ι, hι⟩ := exists_injective_nat V₁; let φ₁ := dyadicTreeEval hT₁ r₁ ι
  have hφ₁_inj : Function.Injective φ₁ := dyadicTreeEval_injective hT₁ r₁ hι
  have hp₁_mem : Set.range φ₁ ∈ rootedTreeFamily hT₂ r₂ := heq ▸ ⟨φ₁, dyadicTreeEval_root hT₁ r₁ ι,
    fun x y hxy ↦ ⟨two ^ (ι y + 1), true, dyadicTreeEval_of_isChild hT₁ r₁ ι hxy⟩, rfl⟩
  obtain ⟨φ₂, hφ₂r, hφ₂c, hrange⟩ := hp₁_mem
  have hφ₂_inj : Function.Injective φ₂ := injective_of_range_ncard_eq_card <| by
    rw [← hrange, ← hcard_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hφ₁_inj,
      Set.ncard_univ]
  have hex₁ : ∀ v : V₂, ∃ u : V₁, φ₁ u = φ₂ v := fun v ↦
    Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self v)
  have hex₂ : ∀ u : V₁, ∃ v : V₂, φ₂ v = φ₁ u := fun u ↦
    Set.mem_range.mp (hrange ▸ Set.mem_range_self u)
  let toF : V₂ → V₁ := fun v ↦ Classical.choose (hex₁ v)
  let invF : V₁ → V₂ := fun u ↦ Classical.choose (hex₂ u)
  have he_eq : ∀ v : V₂, φ₁ (toF v) = φ₂ v := fun v ↦ Classical.choose_spec (hex₁ v)
  have hinv_eq : ∀ u : V₁, φ₂ (invF u) = φ₁ u := fun u ↦ Classical.choose_spec (hex₂ u)
  let e : V₂ ≃ V₁ := ⟨toF, invF, fun v ↦ hφ₂_inj ((hinv_eq (toF v)).trans (he_eq v)),
    fun u ↦ hφ₁_inj ((he_eq (invF u)).trans (hinv_eq u))⟩
  let hom : SimpleGraph.RootedTreeHom hT₂ r₂ hT₁ r₁ :=
    ⟨e, hφ₁_inj ((he_eq r₂).trans (hφ₂r.trans (dyadicTreeEval_root hT₁ r₁ ι).symm)),
      fun {x y} hxy ↦ by
        obtain ⟨a, s, hs⟩ := hφ₂c hxy
        have himm : ImmChild (φ₂ y) (φ₂ x) := hs ▸ immChild_pmAdd_right s a (φ₂ x)
        rw [← he_eq y, ← he_eq x] at himm; exact (immChild_dyadicTreeEval_iff hT₁ r₁ hι).mp himm⟩
  exact ⟨(SimpleGraph.TreeRootedIso.ofBijectiveHom hom e.bijective).symm⟩
end FamilyFaithfulness

/-! ### Part 2: The nine canonical $5$-vertex rooted trees and families -/

section FiveVertexTrees

private def finParentGraph {n : ℕ} (p : Fin (n + 1) → Fin (n + 1)) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v := u ≠ v ∧ ((u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private theorem finParentGraph_adj_of_lt {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v) {u v : Fin (n + 1)} :
    (finParentGraph p).Adj u v ↔ (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (hp u hu).ne heq
private theorem exists_max_val_mem {n : ℕ} :
    ∀ {L : List (Fin (n + 1))}, L ≠ [] → ∃ u ∈ L, ∀ z ∈ L, z ≤ u
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun _ hz ↦ (List.mem_singleton.mp hz) ▸ le_rfl⟩
  | a :: b :: rest, _ => by
      obtain ⟨u, hu, hmax⟩ := exists_max_val_mem (List.cons_ne_nil b rest)
      by_cases hau : u ≤ a
      · refine ⟨a, List.mem_cons_self, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'; exacts [le_rfl, (hmax z hz').trans hau]
      · refine ⟨u, List.mem_cons_of_mem a hu, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'; exacts [le_of_not_ge hau, hmax z hz']
private theorem exists_root_path_finParentGraph {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v) : ∀ (k : ℕ) (u : Fin (n + 1)), u.val = k →
      ∃ q : (finParentGraph p).Walk 0 u, q.IsPath ∧ (∀ z ∈ q.support, z ≤ u) ∧
        (u ≠ 0 → p u ∈ q.support) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u huk; by_cases hu0 : u = 0
    · subst hu0; exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, fun h ↦ (h rfl).elim⟩
    · have hlt : (p u).val < k := huk ▸ hp u hu0
      obtain ⟨q₀, hq₀_path, hq₀_le, _⟩ := ih (p u).val hlt (p u) rfl
      have hadj : (finParentGraph p).Adj (p u) u :=
        (finParentGraph_adj_of_lt hp).mpr (Or.inr ⟨hu0, rfl⟩)
      refine ⟨q₀.concat hadj, hq₀_path.concat (fun h ↦ (hp u hu0).not_ge (hq₀_le u h)) hadj,
        fun z hz ↦ ?_, fun _ ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz₀ | rfl; exacts [(hq₀_le z hz₀).trans (hp u hu0).le, le_rfl]
      · rw [SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl q₀.end_mem_support

private theorem isTree_finParentGraph {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v) : (finParentGraph p).IsTree := by
  refine ⟨SimpleGraph.Connected.mk (nonempty := ⟨0⟩) fun u v ↦ by
    obtain ⟨qu, _, _, _⟩ := exists_root_path_finParentGraph hp u.val u rfl
    obtain ⟨qv, _, _, _⟩ := exists_root_path_finParentGraph hp v.val v rfl
    exact qu.reachable.symm.trans qv.reachable, fun _ c hc ↦ ?_⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_val_mem (SimpleGraph.Walk.support_ne_nil c)
  let q : (finParentGraph p).Walk u u := c.rotate u hu; have hq : q.IsCycle := hc.rotate hu
  have heq_par : ∀ {w : Fin (n + 1)}, (finParentGraph p).Adj u w → w ≤ u → p u = w :=
    fun hadj hle ↦ ((finParentGraph_adj_of_lt hp).mp hadj).elim (fun ⟨_, h⟩ ↦ h)
      fun ⟨hw, hpw⟩ ↦ absurd (hpw ▸ hle) (not_le_of_gt (hp _ hw))
  have hpen_q : q.penultimate ∈ q.support := by
    rw [← SimpleGraph.Walk.snd_reverse, ← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
    exact q.reverse.getVert_mem_support 1
  exact hq.snd_ne_penultimate
    ((heq_par (q.adj_snd hq.not_nil)
        (hmax q.snd ((c.mem_support_rotate_iff u hu).mp (q.getVert_mem_support 1)))).symm.trans
      (heq_par (q.adj_penultimate hq.not_nil).symm
        (hmax q.penultimate ((c.mem_support_rotate_iff u hu).mp hpen_q))))

private theorem isChild_finParentGraph_iff {n : ℕ} {p : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v) {x y : Fin (n + 1)} :
    (isTree_finParentGraph hp).IsChild 0 x y ↔ y ≠ 0 ∧ p y = x := by
  refine ⟨fun hxy ↦ ?_, fun ⟨hy, hpy⟩ ↦ ?_⟩
  · have hy : y ≠ 0 := hxy.ne_root
    obtain ⟨q, hq_path, _, hpar_mem⟩ := exists_root_path_finParentGraph hp y.val y rfl
    have hq_eq := (isTree_finParentGraph hp).uniquePath_eq_of_isPath hq_path
    have hanc : (isTree_finParentGraph hp).IsAncestor 0 (p y) y := by
      rw [(isTree_finParentGraph hp).isAncestor_def, ← hq_eq]; exact hpar_mem hy
    exact ⟨hy, (hxy.unique_parent
      ⟨(finParentGraph_adj_of_lt hp).mpr (Or.inr ⟨hy, rfl⟩), hanc⟩).symm⟩
  · subst hpy; obtain ⟨q, hq_path, _, hpar_mem⟩ := exists_root_path_finParentGraph hp y.val y rfl
    have hq_eq := (isTree_finParentGraph hp).uniquePath_eq_of_isPath hq_path
    refine ⟨(finParentGraph_adj_of_lt hp).mpr (Or.inr ⟨hy, rfl⟩), ?_⟩
    rw [(isTree_finParentGraph hp).isAncestor_def, ← hq_eq]; exact hpar_mem hy

private theorem finParentGraph_iso_of_perm {n : ℕ} {p q : Fin (n + 1) → Fin (n + 1)}
    (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v) (hq : ∀ v : Fin (n + 1), v ≠ 0 → q v < v)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0)
    (hstep : ∀ v : Fin (n + 1), v ≠ 0 → q (σ v) = σ (p v)) :
    Nonempty (SimpleGraph.TreeRootedIso (isTree_finParentGraph hp) 0
      (isTree_finParentGraph hq) 0) :=
  ⟨SimpleGraph.TreeRootedIso.ofBijectiveHom
    { toFun := σ, map_root' := h0, map_isChild' := fun {x y} hxy ↦ by
        obtain ⟨hy, rfl⟩ := (isChild_finParentGraph_iff hp).mp hxy
        exact (isChild_finParentGraph_iff hq).mpr
          ⟨fun hσy ↦ hy (σ.injective (hσy.trans h0.symm)), hstep y hy⟩ } σ.bijective⟩

private theorem exists_finParentGraph_iso {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {n : ℕ} (hcard : Nat.card V = n + 1) :
    ∃ (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ v : Fin (n + 1), v ≠ 0 → p v < v),
      p 0 = 0 ∧ Nonempty (SimpleGraph.TreeRootedIso hT r (isTree_finParentGraph hp) 0) := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  let f : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])
  let key : V → ℕ ×ₗ ℕ := fun v ↦ toLex (T.vertexLength r v, (f v).val)
  have hkey_inj : Function.Injective key := fun u v h ↦
    f.injective (Fin.ext (congrArg (fun x : ℕ ×ₗ ℕ ↦ (ofLex x).2) h))
  let S : Finset (ℕ ×ₗ ℕ) := Finset.univ.image key
  have hScard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hcard]
  let ord := S.orderIsoOfFin hScard
  let toF : V → Fin (n + 1) := fun v ↦
    ord.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
  have htoF_inj : Function.Injective toF := fun u v huv ↦ by
    have h1 := congrArg (fun x : Fin (n + 1) ↦ (ord x).1) huv
    simp only [toF, OrderIso.apply_symm_apply] at h1; exact hkey_inj h1
  let e : V ≃ Fin (n + 1) :=
    Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨htoF_inj, by rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fin]⟩)
  have he_lt_iff : ∀ {u v : V}, e u < e v ↔ key u < key v := fun {u v} ↦ by
    change ord.symm ⟨key u, _⟩ < ord.symm ⟨key v, _⟩ ↔ _; rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have he_root : e r = 0 := Fin.ext <| Nat.eq_zero_of_le_zero <| Nat.le_of_not_lt fun hpos ↦ by
    obtain ⟨u, hu⟩ := e.surjective ⟨0, Nat.zero_lt_succ n⟩
    have hlt : key u < key r := he_lt_iff.mp (hu ▸ Fin.mk_lt_mk.mpr hpos)
    have hle : T.vertexLength r u ≤ T.vertexLength r r := by
      rcases Prod.Lex.lt_iff.mp hlt with h | ⟨h, _⟩ <;> exact h.le
    rw [SimpleGraph.vertexLength_self] at hle
    obtain rfl : u = r := hT.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    exact lt_irrefl _ hlt
  let p : Fin (n + 1) → Fin (n + 1) := fun v ↦ e (hT.treeParent r (e.symm v))
  have hp0 : p 0 = 0 := by
    have : e.symm 0 = r := e.symm_apply_eq.mpr he_root.symm
    simp only [p, this, hT.treeParent_root, he_root]
  have hp_lt : ∀ v : Fin (n + 1), v ≠ 0 → p v < v := fun v hv ↦ by
    have hne : e.symm v ≠ r := fun h ↦ hv (by rw [← e.apply_symm_apply v, h, he_root])
    have hlt : e (hT.treeParent r (e.symm v)) < e (e.symm v) := by
      refine he_lt_iff.mpr (Prod.Lex.lt_iff.mpr (Or.inl ?_))
      have hlen := hT.vertexLength_treeParent_add_one hne
      change T.vertexLength r (hT.treeParent r (e.symm v)) < T.vertexLength r (e.symm v); omega
    rwa [e.apply_symm_apply] at hlt
  refine ⟨p, hp_lt, hp0, ⟨SimpleGraph.TreeRootedIso.ofBijectiveHom ⟨e, he_root, fun {x y} hxy ↦ ?_⟩
    e.bijective⟩⟩
  rw [isChild_finParentGraph_iff hp_lt]
  exact ⟨fun h0 ↦ hxy.ne_root (e.injective (h0.trans he_root.symm)), by
    simp only [p, e.symm_apply_apply, hT.isAncestor_treeParent_of_isChild hxy]⟩

/-- Parent table on `Fin 5` (root `0`) for the nine canonical $5$-vertex rooted trees:
`0` star `[[][][][]]`, `1` `[[[]][][]]`, `2` `[[[]][[]]]`, `3` `[[[][]][]]` (fourth tree),
`4` `[[[][][]]]`, `5` `[[[[][]]]]`, `6` `[[[[]][]]]`, `7` `[[[[]]][]]`, `8` path `[[[[[]]]]]`. -/
def fiveVertexParent : Fin 9 → Fin 5 → Fin 5
  | 0 => fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0
  | 1 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0
  | 2 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 3
  | 3 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0
  | 4 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1
  | 5 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2
  | 6 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1
  | 7 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0
  | 8 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3

private theorem fiveVertexParent_lt (i : Fin 9) :
    ∀ v : Fin 5, v ≠ 0 → fiveVertexParent i v < v := by
  fin_cases i <;> intro v hv <;> fin_cases v <;> simp_all [fiveVertexParent]

/-- The nine canonical $5$-vertex rooted trees on `Fin 5` with root `0`. -/
def fiveVertexTree (i : Fin 9) : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u ≠ 0 ∧ fiveVertexParent i u = v) ∨ (v ≠ 0 ∧ fiveVertexParent i v = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem fiveVertexTree_def (i : Fin 9) : fiveVertexTree i = SimpleGraph.mk
    (fun u v ↦ u ≠ v ∧ ((u ≠ 0 ∧ fiveVertexParent i u = v) ∨ (v ≠ 0 ∧ fiveVertexParent i v = u)))
    ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := rfl
@[simp, grind =] theorem fiveVertexTree_adj {i : Fin 9} {u v : Fin 5} :
    (fiveVertexTree i).Adj u v ↔
      (u ≠ 0 ∧ fiveVertexParent i u = v) ∨ (v ≠ 0 ∧ fiveVertexParent i v = u) :=
  finParentGraph_adj_of_lt (fiveVertexParent_lt i)
/-- Index `0` of `fiveVertexTree` is `SimpleGraph.starGraph 0` on `Fin 5`. -/
theorem fiveVertexTree_zero_eq_starGraph :
    fiveVertexTree 0 = SimpleGraph.starGraph (0 : Fin 5) := by
  ext u v; rw [fiveVertexTree_adj, SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide
/-- Index `8` of `fiveVertexTree` is `SimpleGraph.pathGraph 5` on `Fin 5`. -/
theorem fiveVertexTree_eight_eq_pathGraph : fiveVertexTree 8 = SimpleGraph.pathGraph 5 := by
  ext u v; rw [fiveVertexTree_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide
/-- Every graph `fiveVertexTree i` (`i : Fin 9`) is a tree on `Fin 5`. -/
theorem isTree_fiveVertexTree (i : Fin 9) : (fiveVertexTree i).IsTree :=
  isTree_finParentGraph (fiveVertexParent_lt i)
@[simp] theorem isChild_fiveVertexTree_iff {i : Fin 9} {x y : Fin 5} :
    (isTree_fiveVertexTree i).IsChild 0 x y ↔ y ≠ 0 ∧ fiveVertexParent i y = x :=
  isChild_finParentGraph_iff (fiveVertexParent_lt i)

private noncomputable def rootedTreeProfile {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : ℕ × ℕ × ℕ × ℕ :=
  ({v : V | T.vertexLength r v = 1}.ncard, {v : V | T.vertexLength r v = 2}.ncard,
   {v : V | T.vertexLength r v = 3}.ncard, {v : V | hT.IsLeaf r v}.ncard)
private theorem rootedTreeProfile_eq_of_iso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} (e : SimpleGraph.TreeRootedIso hT₁ r₁ hT₂ r₂) :
    rootedTreeProfile hT₁ r₁ = rootedTreeProfile hT₂ r₂ := by
  have hdepth : ∀ k : ℕ,
      {v : V₁ | T₁.vertexLength r₁ v = k}.ncard = {w : V₂ | T₂.vertexLength r₂ w = k}.ncard :=
    fun k ↦ by
      have himg : e '' {v : V₁ | T₁.vertexLength r₁ v = k} = {w : V₂ | T₂.vertexLength r₂ w = k} :=
        Set.ext fun w ↦ ⟨fun ⟨v, hv, hve⟩ ↦ hve ▸ (e.map_vertexLength v).trans hv,
          fun hw ↦ ⟨e.symm w, (e.symm.map_vertexLength w).trans hw, e.apply_symm_apply w⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ (EquivLike.injective e)]
  have hleaves : {v : V₁ | hT₁.IsLeaf r₁ v}.ncard = {w : V₂ | hT₂.IsLeaf r₂ w}.ncard := by
    have himg : e '' {v : V₁ | hT₁.IsLeaf r₁ v} = {w : V₂ | hT₂.IsLeaf r₂ w} :=
      Set.ext fun w ↦ ⟨fun ⟨v, hv, hve⟩ ↦ hve ▸ e.map_isLeaf_iff.mpr hv,
        fun hw ↦ ⟨e.symm w, e.map_isLeaf_iff.mp (by rwa [e.apply_symm_apply]),
          e.apply_symm_apply w⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ (EquivLike.injective e)]
  simp only [rootedTreeProfile, hdepth 1, hdepth 2, hdepth 3, hleaves]
private def fiveVertexDepth (i : Fin 9) (v : Fin 5) : ℕ :=
  let p := fiveVertexParent i
  if v = 0 then 0 else if p v = 0 then 1 else if p (p v) = 0 then 2
  else if p (p (p v)) = 0 then 3 else 4
private theorem vertexLength_fiveVertexTree (i : Fin 9) :
    ∀ v : Fin 5, (fiveVertexTree i).vertexLength 0 v = fiveVertexDepth i v := by
  have hs : ∀ {w : Fin 5} (hw : w ≠ 0),
      (fiveVertexTree i).vertexLength 0 (fiveVertexParent i w) =
        fiveVertexDepth i (fiveVertexParent i w) →
      fiveVertexDepth i w = fiveVertexDepth i (fiveVertexParent i w) + 1 →
      (fiveVertexTree i).vertexLength 0 w = fiveVertexDepth i w := fun hw ih hdep ↦ by
    rw [((isChild_fiveVertexTree_iff (i := i)).mpr ⟨hw, rfl⟩).vertexLength_eq, ih, hdep]
  have hd0 : (fiveVertexTree i).vertexLength 0 0 = fiveVertexDepth i 0 := by
    rw [SimpleGraph.vertexLength_self]; fin_cases i <;> rfl
  have hd1 : (fiveVertexTree i).vertexLength 0 1 = fiveVertexDepth i 1 := by
    refine hs (by decide) ?_ (by fin_cases i <;> rfl); fin_cases i <;> exact hd0
  have hd2 : (fiveVertexTree i).vertexLength 0 2 = fiveVertexDepth i 2 := by
    refine hs (by decide) ?_ (by fin_cases i <;> rfl); fin_cases i <;> first | exact hd0 | exact hd1
  have hd3 : (fiveVertexTree i).vertexLength 0 3 = fiveVertexDepth i 3 := by
    refine hs (by decide) ?_ (by fin_cases i <;> rfl)
    fin_cases i <;> first | exact hd0 | exact hd1 | exact hd2
  have hd4 : (fiveVertexTree i).vertexLength 0 4 = fiveVertexDepth i 4 := by
    refine hs (by decide) ?_ (by fin_cases i <;> rfl)
    fin_cases i <;> first | exact hd0 | exact hd1 | exact hd2 | exact hd3
  intro v; fin_cases v; exacts [hd0, hd1, hd2, hd3, hd4]
private theorem ncard_fin5_eq_sum {P : Fin 5 → Prop} (b : Fin 5 → Bool)
    (hb : ∀ v : Fin 5, P v ↔ b v = true) :
    {v : Fin 5 | P v}.ncard = (if b 0 then 1 else 0) + (if b 1 then 1 else 0) +
      (if b 2 then 1 else 0) + (if b 3 then 1 else 0) + (if b 4 then 1 else 0) := by
  let F : Finset (Fin 5) := Finset.univ.filter fun v ↦ b v = true
  have hset : {v : Fin 5 | P v} = (F : Set (Fin 5)) := by ext v; simp [F, hb]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have huniv : (Finset.univ : Finset (Fin 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) :=
    by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega
private def fiveVertexProfileVal : Fin 9 → ℕ × ℕ × ℕ × ℕ
  | 0 => (4, 0, 0, 4) | 1 => (3, 1, 0, 3) | 2 => (2, 2, 0, 2)
  | 3 => (2, 2, 0, 3) | 4 => (1, 3, 0, 3) | 5 => (1, 1, 2, 2)
  | 6 => (1, 2, 1, 2) | 7 => (2, 1, 1, 2) | 8 => (1, 1, 1, 1)
private theorem rootedTreeProfile_fiveVertexTree (i : Fin 9) :
    rootedTreeProfile (isTree_fiveVertexTree i) 0 = fiveVertexProfileVal i := by
  have hdepth : ∀ k : ℕ, {v : Fin 5 | (fiveVertexTree i).vertexLength 0 v = k}.ncard =
      (if fiveVertexDepth i 0 == k then 1 else 0) + (if fiveVertexDepth i 1 == k then 1 else 0) +
        (if fiveVertexDepth i 2 == k then 1 else 0) + (if fiveVertexDepth i 3 == k then 1 else 0) +
        (if fiveVertexDepth i 4 == k then 1 else 0) := fun k ↦
    ncard_fin5_eq_sum (fun v ↦ fiveVertexDepth i v == k) fun v ↦ by
      rw [vertexLength_fiveVertexTree i v, beq_iff_eq]
  let isLf : Fin 5 → Bool := fun v ↦ !(fiveVertexParent i 1 == v) &&
    !(fiveVertexParent i 2 == v) && !(fiveVertexParent i 3 == v) && !(fiveVertexParent i 4 == v)
  have hleaf : {v : Fin 5 | (isTree_fiveVertexTree i).IsLeaf 0 v}.ncard =
      (if isLf 0 then 1 else 0) + (if isLf 1 then 1 else 0) + (if isLf 2 then 1 else 0) +
        (if isLf 3 then 1 else 0) + (if isLf 4 then 1 else 0) :=
    ncard_fin5_eq_sum isLf fun v ↦ by
      rw [(isTree_fiveVertexTree i).isLeaf_iff]
      simp only [isChild_fiveVertexTree_iff, isLf, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      exact ⟨fun h ↦ ⟨⟨⟨fun h1 ↦ h 1 ⟨by decide, h1⟩, fun h2 ↦ h 2 ⟨by decide, h2⟩⟩,
          fun h3 ↦ h 3 ⟨by decide, h3⟩⟩, fun h4 ↦ h 4 ⟨by decide, h4⟩⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ w ⟨hw0, hpw⟩ ↦ by
          fin_cases w; exacts [hw0 rfl, h1 hpw, h2 hpw, h3 hpw, h4 hpw]⟩
  rw [rootedTreeProfile, hdepth 1, hdepth 2, hdepth 3, hleaf]; fin_cases i <;> rfl
/-- Pairwise non-isomorphism of the nine canonical $5$-vertex rooted trees. -/
theorem isEmpty_rootedTreeIso_fiveVertexTree_of_ne {i j : Fin 9} (hij : i ≠ j) :
    IsEmpty (SimpleGraph.TreeRootedIso (isTree_fiveVertexTree i) 0
      (isTree_fiveVertexTree j) 0) :=
  ⟨fun e ↦ by
    have hprof := rootedTreeProfile_eq_of_iso e
    rw [rootedTreeProfile_fiveVertexTree, rootedTreeProfile_fiveVertexTree] at hprof
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd hprof (by decide)⟩
private def matchFiveVertexTreeIdx (p2 p3 p4 : Fin 5) : Fin 9 × Equiv.Perm (Fin 5) :=
  match p2.val, p3.val, p4.val with
  | 0, 0, 0 => (0, 1) | 0, 0, 1 => (1, Equiv.swap 2 3 * Equiv.swap 3 4)
  | 0, 0, 2 => (1, Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4)
  | 0, 0, 3 => (1, Equiv.swap 1 3 * Equiv.swap 2 4) | 0, 1, 0 => (1, Equiv.swap 2 3)
  | 0, 1, 1 => (3, Equiv.swap 2 4 * Equiv.swap 3 4) | 0, 1, 2 => (2, Equiv.swap 2 3)
  | 0, 1, 3 => (7, Equiv.swap 2 4 * Equiv.swap 3 4)
  | 0, 2, 0 => (1, Equiv.swap 1 3 * Equiv.swap 2 3)
  | 0, 2, 1 => (2, Equiv.swap 2 3 * Equiv.swap 3 4)
  | 0, 2, 2 => (3, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4)
  | 0, 2, 3 => (7, Equiv.swap 1 4 * Equiv.swap 2 4 * Equiv.swap 3 4)
  | 1, 0, 0 => (1, 1) | 1, 0, 1 => (3, Equiv.swap 3 4) | 1, 0, 2 => (7, Equiv.swap 3 4)
  | 1, 0, 3 => (2, 1) | 1, 1, 0 => (3, 1) | 1, 1, 1 => (4, 1)
  | 1, 1, 2 => (6, Equiv.swap 3 4) | 1, 1, 3 => (6, Equiv.swap 2 4 * Equiv.swap 3 4)
  | 1, 2, 0 => (7, 1) | 1, 2, 1 => (6, 1) | 1, 2, 2 => (5, 1) | _, _, _ => (8, 1)
private theorem exists_fiveVertexTree_iso_of_finParentGraph {p : Fin 5 → Fin 5}
    (hp : ∀ v : Fin 5, v ≠ 0 → p v < v) (hp0 : p 0 = 0) : ∃ i : Fin 9,
      Nonempty (SimpleGraph.TreeRootedIso (isTree_finParentGraph hp) 0
        (isTree_fiveVertexTree i) 0) := by
  have h1 : p 1 = 0 := by have := hp 1 (by decide); omega
  have hq : ∀ p2 p3 p4 : Fin 5, p2 < 2 → p3 < 3 → p4 < 4 →
      let q' : Fin 5 → Fin 5 := fun | 0 => 0 | 1 => 0 | 2 => p2 | 3 => p3 | 4 => p4
      let res := matchFiveVertexTreeIdx p2 p3 p4
      res.2 0 = 0 ∧ ∀ v : Fin 5, v ≠ 0 → fiveVertexParent res.1 (res.2 v) = res.2 (q' v) := by
    decide
  rcases hq (p 2) (p 3) (p 4) (hp 2 (by decide)) (hp 3 (by decide)) (hp 4 (by decide))
    with ⟨h0, hstep⟩
  refine ⟨(matchFiveVertexTreeIdx (p 2) (p 3) (p 4)).1,
    finParentGraph_iso_of_perm hp (fiveVertexParent_lt _)
      (matchFiveVertexTreeIdx (p 2) (p 3) (p 4)).2 h0 fun v hv ↦ ?_⟩
  have heq : p v = (fun | 0 => 0 | 1 => 0 | 2 => p 2 | 3 => p 3 | 4 => p 4) v := by
    fin_cases v <;> simp [hp0, h1]
  rw [heq]; exact hstep v hv
/-- Exhaustiveness and uniqueness of `fiveVertexTree`: every finite $5$-vertex rooted tree
`(T, r)` is isomorphic as a rooted tree to `(fiveVertexTree i, 0)` for a unique `i : Fin 9`. -/
theorem existsUnique_rootedTreeIso_fiveVertexTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (hcard : Nat.card V = 5) :
    ∃! i : Fin 9, Nonempty (SimpleGraph.TreeRootedIso hT r (isTree_fiveVertexTree i) 0) := by
  obtain ⟨p, hp, hp0, ⟨e₀⟩⟩ := exists_finParentGraph_iso hT r hcard
  obtain ⟨i, ⟨e₁⟩⟩ := exists_fiveVertexTree_iso_of_finParentGraph hp hp0
  exact ⟨i, ⟨e₀.trans e₁⟩, fun j ⟨ej⟩ ↦ by_contra fun hji ↦
    (isEmpty_rootedTreeIso_fiveVertexTree_of_ne hji).false (ej.symm.trans (e₀.trans e₁))⟩
/-- The map `i ↦ rootedTreeFamily (isTree_fiveVertexTree i) 0` on `Fin 9` is injective. -/
theorem fiveVertexTree_rootedTreeFamily_injective :
    Function.Injective (fun i : Fin 9 ↦ rootedTreeFamily (isTree_fiveVertexTree i) 0) := by
  intro i j heq
  obtain ⟨e⟩ := (rootedTreeFamily_eq_iff_nonempty_rootedTreeIso
    (isTree_fiveVertexTree i) 0 (isTree_fiveVertexTree j) 0).mp heq
  exact by_contra fun hij ↦ (isEmpty_rootedTreeIso_fiveVertexTree_of_ne hij).false e
/-- The set of all prime-set families `rootedTreeFamily hT r` over $5$-vertex rooted trees
coincides with `Set.range (fun i : Fin 9 ↦ rootedTreeFamily (isTree_fiveVertexTree i) 0)`. -/
theorem setOf_rootedTreeFamily_card_five_eq_range :
    {Λ : Set (Set (FreeAddMagma Unit)) | ∃ (V : Type) (T : SimpleGraph V) (hT : T.IsTree) (r : V),
      Finite V ∧ Nat.card V = 5 ∧ Λ = rootedTreeFamily hT r} =
      Set.range (fun i : Fin 9 ↦ rootedTreeFamily (isTree_fiveVertexTree i) 0) := by
  ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨V, T, hT, r, hfin, hcard, hΛ⟩ ↦ ?_, fun ⟨i, hΛ⟩ ↦ ?_⟩
  · obtain ⟨i, ⟨e⟩, _⟩ := @existsUnique_rootedTreeIso_fiveVertexTree V hfin T hT r hcard
    exact ⟨i, (rootedTreeFamily_eq_of_rootedTreeIso e).symm.trans hΛ.symm⟩
  · exact ⟨Fin 5, fiveVertexTree i, isTree_fiveVertexTree i, 0, inferInstance, by simp, hΛ.symm⟩
/-- There are exactly $9$ prime-set families arising from $5$-vertex rooted trees. -/
theorem ncard_setOf_rootedTreeFamily_card_five :
    {Λ : Set (Set (FreeAddMagma Unit)) | ∃ (V : Type) (T : SimpleGraph V) (hT : T.IsTree) (r : V),
      Finite V ∧ Nat.card V = 5 ∧ Λ = rootedTreeFamily hT r}.Finite ∧
    {Λ : Set (Set (FreeAddMagma Unit)) | ∃ (V : Type) (T : SimpleGraph V) (hT : T.IsTree) (r : V),
      Finite V ∧ Nat.card V = 5 ∧ Λ = rootedTreeFamily hT r}.ncard = 9 := by
  rw [setOf_rootedTreeFamily_card_five_eq_range]; refine ⟨Set.finite_range _, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ fiveVertexTree_rootedTreeFamily_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- Explicit evaluation of `rootedTreeFamily` on the fourth $5$-vertex rooted tree (`3 : Fin 9`,
corresponding to `[[[],[]],[]]`):
$\Lambda(T) = \{\{1, a \pm 1, b \pm 1, c \pm (a \pm 1), d \pm (a \pm 1)\} \mid a, b, c, d \in
\mathbb{M}\}$. -/
theorem rootedTreeFamily_fiveVertexTree_three :
    rootedTreeFamily (isTree_fiveVertexTree 3) 0 =
      {p | ∃ (a b c d : FreeAddMagma Unit) (s₁ s₂ s₃ s₄ : Bool),
        p = {1, pmAdd s₁ a 1, pmAdd s₂ b 1,
          pmAdd s₃ c (pmAdd s₁ a 1), pmAdd s₄ d (pmAdd s₁ a 1)}} := by
  ext p; simp only [mem_rootedTreeFamily_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨φ, hφ0, hφc, hp⟩ ↦ ?_, fun ⟨a, b, c, d, s₁, s₂, s₃, s₄, hp⟩ ↦ ?_⟩
  · obtain ⟨a, s₁, h1⟩ := hφc ((isChild_fiveVertexTree_iff (i := 3) (x := 0) (y := 1)).mpr
      ⟨by decide, rfl⟩)
    obtain ⟨b, s₂, h4⟩ := hφc ((isChild_fiveVertexTree_iff (i := 3) (x := 0) (y := 4)).mpr
      ⟨by decide, rfl⟩)
    obtain ⟨c, s₃, h2⟩ := hφc ((isChild_fiveVertexTree_iff (i := 3) (x := 1) (y := 2)).mpr
      ⟨by decide, rfl⟩)
    obtain ⟨d, s₄, h3⟩ := hφc ((isChild_fiveVertexTree_iff (i := 3) (x := 1) (y := 3)).mpr
      ⟨by decide, rfl⟩)
    rw [hφ0] at h1 h4; rw [h1] at h2 h3; refine ⟨a, b, c, d, s₁, s₂, s₃, s₄, hp.trans ?_⟩
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hv; fin_cases v
      exacts [Or.inl hφ0, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr (Or.inl h2))),
        Or.inr (Or.inr (Or.inr (Or.inr h3))), Or.inr (Or.inr (Or.inl h4))]
    · rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, hφ0⟩, ⟨1, h1⟩, ⟨4, h4⟩, ⟨2, h2⟩, ⟨3, h3⟩]
  · let φ : Fin 5 → FreeAddMagma Unit
      | 0 => 1 | 1 => pmAdd s₁ a 1 | 2 => pmAdd s₃ c (pmAdd s₁ a 1)
      | 3 => pmAdd s₄ d (pmAdd s₁ a 1) | 4 => pmAdd s₂ b 1
    refine ⟨φ, rfl, fun x y hxy ↦ ?_, hp.trans ?_⟩
    · obtain ⟨hy0, hpy⟩ := (isChild_fiveVertexTree_iff (i := 3)).mp hxy; subst hpy; fin_cases y
      exacts [(hy0 rfl).elim, ⟨a, s₁, rfl⟩, ⟨c, s₃, rfl⟩, ⟨d, s₄, rfl⟩, ⟨b, s₂, rfl⟩]
    · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      refine ⟨fun hz ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · subst hv; fin_cases v
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inr (Or.inr (Or.inl rfl))]
end FiveVertexTrees

/-! ### Part 3: Principal spectrum downsets and leaf-count lower bound on spectrum width -/

section PrincipalDownsetsAndLeaves

/-- Principal downset $\mathfrak{p}_y = \{x \in \mathfrak{p} \mid x \le y\} = \mathfrak{p} \cap
[y]$ of an additive prime set `p` at `y : FreeAddMagma Unit`, bundled as an element of
`AddPrimeSpectrum p`. -/
def primePrincipalDownset {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (y : FreeAddMagma Unit) : AddPrimeSpectrum p :=
  ⟨p ∩ subtreeSeg y, Set.inter_subset_left, (isAddPrimeSet_and_finite_inter_subtreeSeg hp y).1⟩
theorem primePrincipalDownset_def {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    (y : FreeAddMagma Unit) : primePrincipalDownset hp y =
      ⟨p ∩ subtreeSeg y, Set.inter_subset_left,
        (isAddPrimeSet_and_finite_inter_subtreeSeg hp y).1⟩ := rfl
@[simp] theorem coe_primePrincipalDownset {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (y : FreeAddMagma Unit) :
    (primePrincipalDownset hp y).1 = p ∩ subtreeSeg y := rfl
@[grind =] theorem mem_primePrincipalDownset_iff {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) {y z : FreeAddMagma Unit} :
    z ∈ (primePrincipalDownset hp y).1 ↔ z ∈ p ∧ z ≤ y := Iff.rfl
/-- Whenever `y ∈ p`, `y` belongs to `(primePrincipalDownset hp y).1`. -/
theorem self_mem_primePrincipalDownset {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) {y : FreeAddMagma Unit} (hy : y ∈ p) :
    y ∈ (primePrincipalDownset hp y).1 := (mem_primePrincipalDownset_iff hp).mpr ⟨hy, le_rfl⟩
/-- For `x ∈ p` and any `y : FreeAddMagma Unit`, `primePrincipalDownset hp x ≤
primePrincipalDownset hp y` holds if and only if `x ≤ y`. -/
theorem primePrincipalDownset_le_iff {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) {x y : FreeAddMagma Unit} (hx : x ∈ p) :
    primePrincipalDownset hp x ≤ primePrincipalDownset hp y ↔ x ≤ y :=
  ⟨fun h ↦ ((mem_primePrincipalDownset_iff hp).mp (h (self_mem_primePrincipalDownset hp hx))).2,
    fun hxy _ hz ↦ (mem_primePrincipalDownset_iff hp).mpr
      ⟨((mem_primePrincipalDownset_iff hp).mp hz).1,
        ((mem_primePrincipalDownset_iff hp).mp hz).2.trans hxy⟩⟩

/-- Order embedding `(p, ≤) ↪o AddPrimeSpectrum p` sending `y : p` to `primePrincipalDownset hp y`.
In particular, `≤`-maximal elements of `p` map to pairwise incomparable elements of
`AddPrimeSpectrum p`. -/
def primePrincipalDownsetOrderEmbedding {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) : p ↪o AddPrimeSpectrum p where
  toFun y := primePrincipalDownset hp y.1
  inj' x y h := Subtype.ext <| le_antisymm
    ((primePrincipalDownset_le_iff hp x.2).mp h.le) ((primePrincipalDownset_le_iff hp y.2).mp h.ge)
  map_rel_iff' {x _} := primePrincipalDownset_le_iff hp x.2
@[simp] theorem primePrincipalDownsetOrderEmbedding_apply {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (y : p) :
    primePrincipalDownsetOrderEmbedding hp y = primePrincipalDownset hp y.1 := rfl

private theorem isChild_starGraph_iff {V : Type*} {r x y : V} :
    (SimpleGraph.isTree_starGraph r).IsChild r x y ↔ x = r ∧ y ≠ r := by
  refine ⟨fun hxy ↦ ⟨(SimpleGraph.starGraph_adj.mp hxy.adj).2.resolve_right hxy.ne_root,
    hxy.ne_root⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  subst hx; exact ⟨SimpleGraph.starGraph_center_adj hy.symm,
    (SimpleGraph.isTree_starGraph x).isAncestor_root x y⟩
private theorem isLeaf_starGraph_fin_three_iff {v : Fin 3} :
    (SimpleGraph.isTree_starGraph (0 : Fin 3)).IsLeaf 0 v ↔ v ≠ 0 := by
  rw [(SimpleGraph.isTree_starGraph (0 : Fin 3)).isLeaf_iff]; simp only [isChild_starGraph_iff,
    not_and]; exact ⟨fun h hv ↦ h 1 hv (by decide), fun hv _ h0 _ ↦ hv h0⟩
private theorem encard_leaves_starGraph_fin_three :
    {v : Fin 3 | (SimpleGraph.isTree_starGraph (0 : Fin 3)).IsLeaf 0 v}.encard = 2 := by
  have heq : {v : Fin 3 | (SimpleGraph.isTree_starGraph (0 : Fin 3)).IsLeaf 0 v} = {1, 2} := by
    ext v; fin_cases v <;> simp [isLeaf_starGraph_fin_three_iff]
  rw [heq, Set.encard_pair (by decide)]
/-- Non-injective substitution counterexample when $|\mathfrak{p}| < |T|$: on the $3$-vertex star
tree `(SimpleGraph.starGraph 0, 0)` on `Fin 3` ($2$ leaves), `{1, two}` belongs to
`rootedTreeFamily` yet `Order.antichainWidthENat (AddPrimeSpectrum {1, two}) = 1 < 2`. -/
theorem starGraph_fin_three_width_lt_leaves :
    let hT := SimpleGraph.isTree_starGraph (0 : Fin 3)
    ({1, two} : Set (FreeAddMagma Unit)) ∈ rootedTreeFamily hT 0 ∧
      Order.antichainWidthENat (AddPrimeSpectrum ({1, two} : Set (FreeAddMagma Unit))) = 1 ∧
      Order.antichainWidthENat (AddPrimeSpectrum ({1, two} : Set (FreeAddMagma Unit))) <
        {v : Fin 3 | hT.IsLeaf 0 v}.encard := by
  dsimp only
  have hmem : ({1, two} : Set (FreeAddMagma Unit)) ∈
      rootedTreeFamily (SimpleGraph.isTree_starGraph (0 : Fin 3)) 0 := by
    let φ : Fin 3 → FreeAddMagma Unit | 0 => 1 | 1 => two | 2 => two
    refine ⟨φ, rfl, fun x y hxy ↦ ?_, ?_⟩
    · obtain ⟨rfl, hy⟩ := isChild_starGraph_iff.mp hxy; fin_cases y
      exacts [(hy rfl).elim, ⟨1, true, rfl⟩, ⟨1, true, rfl⟩]
    · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
        fun ⟨v, hv⟩ ↦ by subst hv; fin_cases v <;> simp [φ]⟩
  have htot : @Std.Total (AddPrimeSpectrum ({1, two} : Set (FreeAddMagma Unit))) (· ≤ ·) :=
    ⟨fun q₁ q₂ ↦ by
      by_contra hnot; push Not at hnot
      rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff] at hnot
      obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₂, hy₁⟩⟩ := Set.not_subset.mp hnot.1, Set.not_subset.mp hnot.2
      have h1₁ := one_mem_of_isAddPrimeSet q₁.2.2 ⟨x, hx₁⟩
      have h1₂ := one_mem_of_isAddPrimeSet q₂.2.2 ⟨y, hy₂⟩
      rcases q₁.2.1 hx₁ with rfl | rfl <;> rcases q₂.2.1 hy₂ with rfl | rfl
      exacts [hx₂ h1₂, hx₂ h1₂, hy₁ h1₁, hx₂ hy₂]⟩
  have hw : Order.antichainWidthENat (AddPrimeSpectrum ({1, two} : Set (FreeAddMagma Unit))) = 1 :=
    le_antisymm (Order.antichainWidthENat_le_one_of_isTotal _)
      (Order.one_le_antichainWidthENat_iff.mpr ⟨⊥⟩)
  exact ⟨hmem, hw, by rw [hw, encard_leaves_starGraph_fin_three]; decide⟩
/-- Non-maximality of leaf images even when $|\mathfrak{p}| = |T|$: on the $3$-vertex star tree
`(SimpleGraph.starGraph 0, 0)` on `Fin 3`, `φ = ![1, two, leftComb 3]` realizes
`p = {1, two, leftComb 3} ∈ rootedTreeFamily` with `p.ncard = 3 = Nat.card (Fin 3)`, yet the leaf
`1 : Fin 3` maps to `two < leftComb 3`, so `two` is not `≤`-maximal in `p` and
`primePrincipalDownset hp two < primePrincipalDownset hp (leftComb 3)`. -/
theorem starGraph_fin_three_leaf_not_maximal :
    let hT := SimpleGraph.isTree_starGraph (0 : Fin 3)
    let p : Set (FreeAddMagma Unit) := {1, two, leftComb 3}
    ∃ φ : Fin 3 → FreeAddMagma Unit, φ 0 = 1 ∧
      (∀ ⦃x y : Fin 3⦄, hT.IsChild 0 x y → ∃ a s, φ y = pmAdd s a (φ x)) ∧
      Set.range φ = p ∧ p.ncard = Nat.card (Fin 3) ∧ hT.IsLeaf 0 1 ∧ hT.IsLeaf 0 2 ∧
      ¬ Maximal (· ∈ p) (φ 1) ∧
      ∀ hp : AddMagma.IsAddPrimeSet p,
        primePrincipalDownset hp (φ 1) < primePrincipalDownset hp (φ 2) := by
  dsimp only; let p : Set (FreeAddMagma Unit) := {1, two, leftComb 3}
  let φ : Fin 3 → FreeAddMagma Unit | 0 => 1 | 1 => two | 2 => leftComb 3
  have hrange : Set.range φ = p := by
    ext z; simp only [p, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ by subst hv; fin_cases v <;> simp [φ],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have h12 : (1 : FreeAddMagma Unit) ≠ two := fun h ↦ by have := congrArg length h; simp at this
  have h13 : (1 : FreeAddMagma Unit) ≠ leftComb 3 := fun h ↦ by
    have := congrArg length h; rw [length_one, length_leftComb (by omega)] at this; omega
  have h23 : two ≠ leftComb 3 := fun h ↦ by
    have := congrArg length h; rw [length_two, length_leftComb (by omega)] at this; omega
  have hncard : p.ncard = Nat.card (Fin 3) := by
    simp only [p, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
  have hlt : two < leftComb 3 := lt_add_left two 1
  refine ⟨φ, rfl, fun x y hxy ↦ ?_, hrange, hncard,
    isLeaf_starGraph_fin_three_iff.mpr (by decide), isLeaf_starGraph_fin_three_iff.mpr (by decide),
    fun hmax ↦ hlt.not_ge (hmax.2 (Or.inr (Or.inr rfl)) hlt.le),
    fun hp ↦ lt_of_le_of_ne ((primePrincipalDownset_le_iff hp (Or.inr (Or.inl rfl))).mpr hlt.le)
      fun heq ↦ hlt.not_ge ((primePrincipalDownset_le_iff hp (Or.inr (Or.inr rfl))).mp heq.ge)⟩
  obtain ⟨rfl, hy⟩ := isChild_starGraph_iff.mp hxy; fin_cases y
  exacts [(hy rfl).elim, ⟨1, true, rfl⟩, ⟨two, true, rfl⟩]
/-- For every finite rooted tree `(T, r)` on `V` and every `p ∈ rootedTreeFamily hT r` of full
cardinality `p.ncard = Nat.card V`, the number of rooted leaves `{v : V | hT.IsLeaf r v}.encard` is
at most `Order.antichainWidthENat (AddPrimeSpectrum p)`. -/
theorem encard_leaves_le_antichainWidthENat_addPrimeSpectrum {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {p : Set (FreeAddMagma Unit)}
    (hp : p ∈ rootedTreeFamily hT r) (hcard : p.ncard = Nat.card V) :
    {v : V | hT.IsLeaf r v}.encard ≤ Order.antichainWidthENat (AddPrimeSpectrum p) := by
  obtain ⟨φ, hφr, hφc, rfl⟩ := hp
  have hφ_inj : Function.Injective φ := injective_of_range_ncard_eq_card hcard
  by_cases hnt : ∃ u : V, u ≠ r
  · obtain ⟨u₀, hu₀⟩ := hnt
    have hnot_root_leaf : ¬ hT.IsLeaf r r := fun hrl ↦ by
      let q := hT.uniquePath r u₀; have hnn : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hu₀.symm
      exact hT.isLeaf_iff.mp hrl q.snd ⟨q.adj_snd hnn, hT.isAncestor_root r q.snd⟩
    let L : Set V := {v : V | hT.IsLeaf r v}
    have hv_ne : ∀ v : L, v.1 ≠ r := fun v hvr ↦ by
      have hv : hT.IsLeaf r v.1 := v.2; rw [hvr] at hv; exact hnot_root_leaf hv
    have hpruned : ∀ v : L, AddMagma.IsAddPrimeSet (Set.range φ \ {φ v.1}) := fun v ↦ by
      have hv_leaf : hT.IsLeaf r v.1 := v.2
      obtain ⟨_, hpr, heq⟩ :=
        range_comp_subtype_mem_rootedTreeFamily_of_isLeaf hT (hv_ne v) hv_leaf hφr hφc
      rwa [heq hφ_inj] at hpr
    let f : L → AddPrimeSpectrum (Set.range φ) :=
      fun v ↦ ⟨Set.range φ \ {φ v.1}, Set.sdiff_subset, hpruned v⟩
    have hnot_le : ∀ {v w : L}, v ≠ w → ¬ f v ≤ f w := fun {v w} hvw hle ↦ by
      have hφ_ne : φ w.1 ≠ φ v.1 := fun h ↦ hvw (Subtype.ext (hφ_inj h.symm))
      exact (hle ⟨⟨w.1, rfl⟩, hφ_ne⟩).2 rfl
    have hf_inj : Function.Injective f := fun v w hfw ↦ by_contra fun hvw ↦ hnot_le hvw hfw.le
    have hanti : IsAntichain (· ≤ ·) (Set.range f) := by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hne; exact hnot_le fun hvw ↦ hne (congrArg f hvw)
    have henc : L.encard = (Set.range f).encard := by
      have h1 : (Set.range (Subtype.val : L → V)).encard = L.encard := Subtype.range_coe.symm ▸ rfl
      have h2 : (Set.range (Subtype.val : L → V)).encard = (Set.univ : Set L).encard := by
        rw [← Set.image_univ, Subtype.val_injective.encard_image]
      have h3 : (Set.range f).encard = (Set.univ : Set L).encard :=
        (Set.image_univ (f := f)) ▸ hf_inj.encard_image Set.univ
      exact h1.symm.trans (h2.trans h3.symm)
    exact henc ▸ Order.encard_le_antichainWidthENat hanti
  · push Not at hnt; have hsub : {v : V | hT.IsLeaf r v} ⊆ {r} := fun v _ ↦ hnt v
    calc {v : V | hT.IsLeaf r v}.encard
      _ ≤ ({r} : Set V).encard := Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton r
      _ ≤ Order.antichainWidthENat (AddPrimeSpectrum (Set.range φ)) :=
          Order.one_le_antichainWidthENat_iff.mpr ⟨⊥⟩
end PrincipalDownsetsAndLeaves
end FreeAddMagma


end Papers.arxiv_2407_17692
