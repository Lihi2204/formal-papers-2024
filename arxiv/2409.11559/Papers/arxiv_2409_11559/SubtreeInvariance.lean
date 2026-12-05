module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Isos
public import Papers.arxiv_2409_11559.Simplifications
public import Papers.arxiv_2409_11559.Subtrees

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Subtree Leaf-Deletion Invariance and Multiplicity Preservation

This module formalizes iterated single-arrow subtrees, leaf-deletion invariance of pseudo-rooted
subtrees $\mathcal{T}_X$, and equality of global multiplicities $M(\mathcal{T}) =
M(\mathcal{T}_{\mathcal{A} \setminus \mathcal{A}_0})$ under standard Lean axioms, following
Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `PseudoRootedTree.subTree_congr_iso`, `PseudoRootedTree.subTree_arrowSubTree_iso`,
  `PseudoRootedTree.M_subTree_arrowSubTree`, `PseudoRootedTree.F_subTree_arrowSubTree`:
  congruence and iterated single-arrow subtree isomorphism $(\mathcal{T}_X)_\alpha \cong
  \mathcal{T}_\alpha$.
* `DecoratedTree.deleteDeadEndGeneral_isPseudoRoot`,
  `DecoratedTree.deletePendingVertexGeneral_isPseudoRoot`,
  `PseudoRootedTree.deleteDeadEndGeneral`, `PseudoRootedTree.deletePendingVertexGeneral`,
  `PseudoRootedTree.deleteDeadEndGeneral_subTree_iso`,
  `PseudoRootedTree.deleteDeadEndGeneral_arrowSubTree_iso`,
  `PseudoRootedTree.deletePendingVertexGeneral_subTree_iso`: leaf-deletion invariance
  $(\mathcal{T}^-)_X \cong \mathcal{T}_X$.
* `PseudoRootedTree.M_subTree_nonZeroArrows`,
  `PseudoRootedTree.M_arrowSubTree_of_nonZeroArrows_eq_singleton`: preservation of global
  multiplicity $M(\mathcal{T}_{\mathcal{A} \setminus \mathcal{A}_0}) = M(\mathcal{T})$.

## Source correspondence

* Iterated single-arrow subtrees (`09o239r8d5beg56vq28gxcv9w`) —
  `PseudoRootedTree.subTree_arrowSubTree_iso`, `M_subTree_arrowSubTree`, `F_subTree_arrowSubTree`
* Subtree invariance under leaf deletion (`c56gmntsbnebeg5vrbqivuwy54678ik`) —
  `DecoratedTree.deleteDeadEndGeneral_isPseudoRoot`,
  `DecoratedTree.deletePendingVertexGeneral_isPseudoRoot`, `deleteDeadEndGeneral*`,
  `deletePendingVertexGeneral*`
* Preservation of $M(\mathcal{T})$ (`923hCbf9182uBe902hAwga0w91a`) —
  `PseudoRootedTree.M_subTree_nonZeroArrows`, `M_arrowSubTree_of_nonZeroArrows_eq_singleton`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### General walk and valency helpers -/

section Helpers

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := fun a b h ↦ by
  induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  rcases Sym2.eq_iff.mp (by simpa only [Sym2.map_mk] using h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [rw [hf h1, hf h2]; rw [hf h1, hf h2, Sym2.eq_swap]]

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem valency_eq_one_iff_existsUnique_adj (T : DecoratedTree V A) {x : V ⊕ A} :
    T.valency x = 1 ↔ ∃! y : V ⊕ A, T.graph.Adj x y := by
  rw [T.valency_eq_ncard_neighborSet, Set.ncard_eq_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by have h := Set.mem_singleton y; rwa [← hy] at h,
    fun z hz ↦ Set.mem_singleton_iff.mp (hy ▸ hz)⟩,
    fun ⟨y, hy, huniq⟩ ↦ ⟨y, Set.ext fun z ↦ ⟨huniq z, fun h ↦ h ▸ hy⟩⟩⟩

private theorem unique_neighbor_of_valency_one (T : DecoratedTree V A) {x y z : V ⊕ A}
    (hx : T.valency x = 1) (hy : T.graph.Adj x y) (hz : T.graph.Adj x z) : y = z :=
  let ⟨_, _, huniq⟩ := (valency_eq_one_iff_existsUnique_adj T).mp hx
  (huniq y hy).trans (huniq z hz).symm

private theorem eq_endpoints_of_valency_eq_one_mem_support (T : DecoratedTree V A)
    {x y w : V ⊕ A} {p : T.graph.Walk x y} (hp : p.IsPath) (hw : T.valency w = 1)
    (hmem : w ∈ p.support) : w = x ∨ w = y := by
  classical
  by_contra! hne
  obtain ⟨p₁, p₂, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hne.1.symm
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hne.2
  have heq : p₁.penultimate = p₂.snd := unique_neighbor_of_valency_one T hw
    (p₁.adj_penultimate hnil₁).symm (p₂.adj_snd hnil₂)
  have hmem₂ : p₁.penultimate ∈ p₂.support.tail := heq ▸ p₂.snd_mem_tail_support hnil₂
  have hnd : (p₁.support ++ p₂.support.tail).Nodup :=
    (SimpleGraph.Walk.support_append p₁ p₂) ▸ hp.support_nodup
  exact (List.disjoint_of_nodup_append hnd) (p₁.getVert_mem_support (p₁.length - 1)) hmem₂

private theorem mem_support_of_adj_interior_valency_two (T : DecoratedTree V A)
    {x y u z : V ⊕ A} {p : T.graph.Walk x y} (hp : p.IsPath)
    (hu_supp : u ∈ p.support) (hu_x : u ≠ x) (hu_y : u ≠ y)
    (hval : T.valency u = 2) (hadj : T.graph.Adj u z) : z ∈ p.support := by
  classical
  obtain ⟨p₁, p₂, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hu_supp
  have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hu_x.symm
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hu_y
  have hnd : (p₁.support ++ p₂.support.tail).Nodup :=
    (SimpleGraph.Walk.support_append p₁ p₂) ▸ hp.support_nodup
  have hne : p₁.penultimate ≠ p₂.snd := fun heq ↦
    have hm : p₁.penultimate ∈ p₂.support.tail := heq ▸ p₂.snd_mem_tail_support hnil₂
    (List.disjoint_of_nodup_append hnd) (p₁.getVert_mem_support (p₁.length - 1)) hm
  have hnb : T.graph.neighborSet u = {p₁.penultimate, p₂.snd} := (Set.eq_of_subset_of_ncard_le
    (by rintro w (rfl | rfl); exacts [(p₁.adj_penultimate hnil₁).symm, p₂.adj_snd hnil₂])
    (by rw [Set.ncard_pair hne, ← T.valency_eq_ncard_neighborSet, hval]) (Set.toFinite _)).symm
  have hz_mem : z ∈ ({p₁.penultimate, p₂.snd} : Set _) := hnb ▸ hadj
  rw [SimpleGraph.Walk.mem_support_append_iff]
  rcases hz_mem with rfl | h2
  · exact Or.inl (p₁.getVert_mem_support (p₁.length - 1))
  · exact Set.mem_singleton_iff.mp h2 ▸
      Or.inr (List.mem_of_mem_tail (p₂.snd_mem_tail_support hnil₂))

end Helpers

/-! ### Iterated single-arrow subtrees and leaf-deletion invariance -/

namespace PseudoRootedTree

section SubTreeIsos

private noncomputable def subTreeIsoOfData
    {V₁ A₁ V₂ A₂ : Type u} [Fintype V₁] [Fintype A₁] [Fintype V₂] [Fintype A₂]
    (P₁ : PseudoRootedTree V₁ A₁) (X₁ : Finset A₁) (h₁ : X₁ ⊆ P₁.tree.nonZeroArrows)
    (hne₁ : X₁.Nonempty) (P₂ : PseudoRootedTree V₂ A₂) (X₂ : Finset A₂)
    (h₂ : X₂ ⊆ P₂.tree.nonZeroArrows) (hne₂ : X₂.Nonempty)
    (eV : P₁.SubTreeVert X₁ ≃ P₂.SubTreeVert X₂)
    (hroot : eV (P₁.subTreeRoot hne₁) = P₂.subTreeRoot hne₂)
    (eA : { α : A₁ // α ∈ X₁ } ≃ { α : A₂ // α ∈ X₂ })
    (hf : ∀ α, P₂.tree.f (eA α).1 = P₁.tree.f α.1)
    (hadj : ∀ x y, P₂.tree.graph.Adj (P₂.subTreePrimeIncl X₂ (Equiv.sumCongr eV eA x))
        (P₂.subTreePrimeIncl X₂ (Equiv.sumCongr eV eA y)) ↔
      P₁.tree.graph.Adj (P₁.subTreePrimeIncl X₁ x) (P₁.subTreePrimeIncl X₁ y))
    (hdec : ∀ x y (h₁' : P₁.tree.graph.Adj (P₁.subTreePrimeIncl X₁ x) (P₁.subTreePrimeIncl X₁ y))
      (h₂' : P₂.tree.graph.Adj (P₂.subTreePrimeIncl X₂ (Equiv.sumCongr eV eA x))
        (P₂.subTreePrimeIncl X₂ (Equiv.sumCongr eV eA y))),
      P₂.tree.adjDec h₂' = P₁.tree.adjDec h₁')
    (hcoeff : ∀ u, P₂.subTreeCoeff X₂ (eV u) = P₁.subTreeCoeff X₁ u) :
    PseudoRootedTree.Iso (P₁.subTree X₁ h₁ hne₁) (P₂.subTree X₂ h₂ hne₂) :=
  let eArr := Equiv.sumCongr eA (eV.subtypeEquiv fun u ↦ by rw [hcoeff u])
  have hold_map : ∀ x₀, Equiv.sumCongr eV eArr (P₁.subTreeOldIncl X₁ x₀) =
      P₂.subTreeOldIncl X₂ (Equiv.sumCongr eV eA x₀) := fun x₀ ↦ by cases x₀ <;> rfl
  { toTreeIso :=
      { vertEquiv := eV, arrowEquiv := eArr
        adj_iff := fun x y ↦ by
          rcases P₁.subTree_cell_old_or_added X₁ x with ⟨x₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
            rcases P₁.subTree_cell_old_or_added X₁ y with ⟨y₀, rfl⟩ | ⟨w₂, rfl⟩
          · rw [hold_map x₀, hold_map y₀, P₂.subTree_adj_old_iff, P₁.subTree_adj_old_iff]
            exact hadj x₀ y₀
          · cases x₀ <;> simp [eArr, subTree_adj_added_right_iff, eV.injective.eq_iff]
          · cases y₀ <;> simp [eArr, subTree_adj_added_iff, eV.injective.eq_iff]
          · simp [eArr]
        f_map := fun a ↦ by rcases a with α | w <;> [simpa [eArr] using hf α; simp [eArr]]
        adjDec_map := fun {x y} h₁' h₂' ↦ by
          rcases P₁.subTree_cell_old_or_added X₁ x with ⟨x₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
            rcases P₁.subTree_cell_old_or_added X₁ y with ⟨y₀, rfl⟩ | ⟨w₂, rfl⟩
          · have h₂'' := hold_map x₀ ▸ hold_map y₀ ▸ h₂'
            exact (DecoratedTree.adjDec_congr _ (hold_map x₀) (hold_map y₀) h₂' h₂'').trans
              ((P₂.subTree_adjDec_old _ _ _ h₂'').trans
                ((hdec x₀ y₀ _ _).trans (P₁.subTree_adjDec_old _ _ _ h₁').symm))
          · rcases x₀ with u | α
            · cases Sum.inl.inj ((P₁.subTree_adj_added_iff X₁ h₁ hne₁ w₂ (.inl u)).mp h₁'.symm)
              let w₂' : { v : P₂.SubTreeVert X₂ // P₂.subTreeCoeff X₂ v ≠ 1 } :=
                ⟨eV w₂.1, (hcoeff w₂.1).symm ▸ w₂.2⟩
              have h₂'' : (P₂.subTree X₂ h₂ hne₂).tree.graph.Adj (.inl w₂'.1) (.inr (.inr w₂')) :=
                by simp [w₂']
              exact (DecoratedTree.adjDec_congr _ (by simp [eArr, w₂']) (by simp [eArr, w₂'])
                h₂' h₂'').trans ((P₂.subTree_adjDec_added X₂ h₂ hne₂ w₂' h₂'').trans
                  ((hcoeff w₂.1).trans (P₁.subTree_adjDec_added X₁ h₁ hne₁ w₂ h₁').symm))
            · exact (by simp [subTree_adj_added_right_iff] at h₁' : False).elim
          · exact ((P₂.subTree X₂ h₂ hne₂).tree.adjDec_inr h₂').trans
              ((P₁.subTree X₁ h₁ hne₁).tree.adjDec_inr h₁').symm
          · exact ((P₂.subTree X₂ h₂ hne₂).tree.adjDec_inr h₂').trans
              ((P₁.subTree X₁ h₁ hne₁).tree.adjDec_inr h₁').symm }
    root_map := by simpa using hroot }

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Canonical isomorphism $\mathcal{T}_{X_1} \cong \mathcal{T}_{X_2}$ induced by $X_1 = X_2$. -/
noncomputable def subTree_congr_iso (T : PseudoRootedTree V A) {X₁ X₂ : Finset A}
    (h₁ : X₁ ⊆ T.tree.nonZeroArrows) (hne₁ : X₁.Nonempty)
    (h₂ : X₂ ⊆ T.tree.nonZeroArrows) (hne₂ : X₂.Nonempty) (hX : X₁ = X₂) :
    PseudoRootedTree.Iso (T.subTree X₁ h₁ hne₁) (T.subTree X₂ h₂ hne₂) := by
  subst hX; exact PseudoRootedTree.Iso.refl _

/-- Iterated single-arrow subtree isomorphism $(\mathcal{T}_X)_\alpha \cong \mathcal{T}_\alpha$ for
$\alpha \in X \subseteq \mathcal{A} \setminus \mathcal{A}_0$. -/
noncomputable def subTree_arrowSubTree_iso (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) {α : A} (hαX : α ∈ X) :
    PseudoRootedTree.Iso
      ((T.subTree X hX_sub ⟨α, hαX⟩).arrowSubTree
        (T.inl_mem_nonZeroArrows_subTree X hX_sub ⟨α, hαX⟩ ⟨α, hαX⟩))
      (T.arrowSubTree (hX_sub hαX)) := by
  rw [(T.subTree X hX_sub ⟨α, hαX⟩).arrowSubTree_def, T.arrowSubTree_def]
  let hne : X.Nonempty := ⟨α, hαX⟩; let S := T.subTree X hX_sub hne
  let αX : { β : A // β ∈ X } := ⟨α, hαX⟩
  have hsupp : ∀ u : T.SubTreeVert X,
      Sum.inl u ∈ (S.tree.uniquePath (.inl S.root) (.inr (.inl αX))).support ↔
        Sum.inl u.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := fun u ↦ by
    have h1 := T.support_subTree_uniquePath_old X hX_sub hne (.inl (T.subTreeRoot hne)) (.inr αX)
    have h2 :=
      T.support_subTreePrimeIncl_uniquePath X hX_sub hne (.inl (T.subTreeRoot hne)) (.inr αX)
    rw [T.subTreeOldIncl_inl, T.subTreeOldIncl_inr] at h1
    rw [T.subTreePrimeIncl_inl, T.coe_subTreeRoot, T.subTreePrimeIncl_inr] at h2
    rw [T.subTree_root X hX_sub hne, ← T.subTreeOldIncl_inl X u, ← T.subTreePrimeIncl_inl X u]
    change T.subTreeOldIncl X (.inl u) ∈
      (S.tree.uniquePath (.inl (T.subTreeRoot hne)) (.inr (.inl αX))).support ↔
      T.subTreePrimeIncl X (.inl u) ∈ (T.tree.uniquePath (.inl T.root) (.inr αX.1)).support
    rw [h1, h2, List.mem_map_of_injective (T.subTreeOldIncl_injective X),
      List.mem_map_of_injective (T.subTreePrimeIncl_injective X)]
  let eV : S.SubTreeVert {.inl αX} ≃ T.SubTreeVert {α} :=
    { toFun := fun u ↦ ⟨u.1.1, α, Finset.mem_singleton_self α, by
        obtain ⟨γ, hγ, hu⟩ := u.2; rw [Finset.mem_singleton.mp hγ] at hu; exact (hsupp u.1).mp hu⟩
      invFun := fun v ↦
        let hv : Sum.inl v.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
          obtain ⟨β, hβ, hv⟩ := v.2; rwa [Finset.mem_singleton.mp hβ] at hv
        ⟨⟨v.1, α, hαX, hv⟩, .inl αX, Finset.mem_singleton_self _,
          (hsupp ⟨v.1, α, hαX, hv⟩).mpr hv⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eA : { γ : { β : A // β ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 } //
      γ ∈ ({Sum.inl αX} : Finset _) } ≃ { β : A // β ∈ ({α} : Finset A) } :=
    { toFun := fun _ ↦ ⟨α, Finset.mem_singleton_self α⟩
      invFun := fun _ ↦ ⟨.inl αX, Finset.mem_singleton_self _⟩
      left_inv := fun ⟨_, hγ⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hγ).symm
      right_inv := fun ⟨_, hβ⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hβ).symm }
  let f₀ : S.SubTreeVert {.inl αX} ⊕
      { γ : { β : A // β ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 } //
        γ ∈ ({Sum.inl αX} : Finset _) } → T.SubTreeVert X ⊕ { β : A // β ∈ X } :=
    Sum.map Subtype.val (fun _ ↦ αX)
  have hS : ∀ x, S.subTreePrimeIncl {.inl αX} x = T.subTreeOldIncl X (f₀ x) := by
    rintro (u | γ)
    · exact S.subTreePrimeIncl_inl _ u
    · rw [S.subTreePrimeIncl_inr, Finset.mem_singleton.mp γ.2]; rfl
  have hT : ∀ x, T.subTreePrimeIncl {α} (Equiv.sumCongr eV eA x) = T.subTreePrimeIncl X (f₀ x) := by
    rintro (u | γ)
    · exact (T.subTreePrimeIncl_inl {α} (eV u)).trans (T.subTreePrimeIncl_inl X u.1).symm
    · exact (T.subTreePrimeIncl_inr {α} (eA γ)).trans (T.subTreePrimeIncl_inr X αX).symm
  refine subTreeIsoOfData S {.inl αX} _ (Finset.singleton_nonempty _)
    T {α} _ (Finset.singleton_nonempty _) eV
    (Subtype.ext ((congrArg Subtype.val
      ((S.coe_subTreeRoot _).trans (T.subTree_root X hX_sub hne))).trans
      ((T.coe_subTreeRoot hne).trans (T.coe_subTreeRoot _).symm))) eA
    (fun γ ↦ by rw [show (eA γ).1 = α from rfl, Finset.mem_singleton.mp γ.2, T.subTree_f_inl])
    (fun x y ↦ by
      rw [hT x, hT y, hS x, hS y]; exact (T.subTree_adj_old_iff X hX_sub hne (f₀ x) (f₀ y)).symm)
    (fun x y h₁' h₂' ↦ by
      have h₁'' := hS x ▸ hS y ▸ h₁'
      have h₂'' := (T.subTree_adj_old_iff X hX_sub hne (f₀ x) (f₀ y)).mp h₁''
      exact (DecoratedTree.adjDec_congr T.tree (hT x) (hT y) h₂' h₂'').trans
        ((T.subTree_adjDec_old X hX_sub hne h₁'').symm.trans
          (DecoratedTree.adjDec_congr S.tree (hS x).symm (hS y).symm h₁'' h₁')))
    (fun u ↦ by
      rw [T.subTreeCoeff_singleton α (eV u), S.subTreeCoeff_singleton (.inl αX) u]
      have hQ :=
        (T.pathBigQ_subTree X hX_sub hne (.inl (T.subTreeRoot hne)) (.inr αX) (.inl u.1)).symm
      rwa [T.subTreePrimeIncl_inl, T.coe_subTreeRoot, T.subTreePrimeIncl_inr,
        T.subTreePrimeIncl_inl, T.subTreeOldIncl_inl, ← T.subTree_root X hX_sub hne,
        T.subTreeOldIncl_inr, T.subTreeOldIncl_inl] at hQ)

/-- Multiplicity equality $M((\mathcal{T}_X)_\alpha) = M(\mathcal{T}_\alpha)$ for $\alpha \in X$. -/
theorem M_subTree_arrowSubTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) {α : A} (hαX : α ∈ X) :
    ((T.subTree X hX_sub ⟨α, hαX⟩).arrowSubTree
      (T.inl_mem_nonZeroArrows_subTree X hX_sub ⟨α, hαX⟩ ⟨α, hαX⟩)).tree.M =
      (T.arrowSubTree (hX_sub hαX)).tree.M :=
  (T.subTree_arrowSubTree_iso X hX_sub hαX).toTreeIso.M_eq.symm

/-- $F$-invariant equality $F((\mathcal{T}_X)_\alpha) = F(\mathcal{T}_\alpha)$ for $\alpha \in
X$. -/
theorem F_subTree_arrowSubTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) {α : A} (hαX : α ∈ X) :
    ((T.subTree X hX_sub ⟨α, hαX⟩).arrowSubTree
      (T.inl_mem_nonZeroArrows_subTree X hX_sub ⟨α, hαX⟩ ⟨α, hαX⟩)).tree.F =
      (T.arrowSubTree (hX_sub hαX)).tree.F :=
  (T.subTree_arrowSubTree_iso X hX_sub hαX).toTreeIso.F_eq.symm

end SubTreeIsos

end PseudoRootedTree

section LeafDeletionSubTree

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem comap_isPseudoRoot {V' A' : Type u} [Fintype V'] [Fintype A']
    (T : DecoratedTree V A) (T' : DecoratedTree V' A') (ιV : V' → V) (hιV : Function.Injective ιV)
    (ιA : A' → A) (hιA : Function.Injective ιA)
    (hadj_iff : ∀ x y, T'.graph.Adj x y ↔ T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y))
    (hdec : ∀ x y (h' : T'.graph.Adj x y)
      (h : T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y)), T'.adjDec h' = T.adjDec h)
    {v₀' : V'} (hp : T.IsPseudoRoot (ιV v₀')) : T'.IsPseudoRoot v₀' := by
  let ι := Sum.map ιV ιA; have hι : Function.Injective ι := hιV.sumMap hιA
  let φ : T'.graph →g T.graph := ⟨ι, fun {x y} h ↦ (hadj_iff x y).mp h⟩
  rw [T'.isPseudoRoot_iff]
  refine ⟨fun e' he' hv₀' ↦ ?_,
    fun v' hv' e₁' e₂' he₁' he₂' hv₁' hv₂' hnot₁' hnot₂' hq₁' hq₂' ↦ ?_⟩
  · rw [T'.incDec_eq_adjDec_other he' hv₀']
    have hadj' : T'.graph.Adj (.inl v₀') (Sym2.Mem.other hv₀') :=
      T'.graph.mem_edgeSet.mp ((Sym2.other_spec hv₀').symm ▸ he')
    have hadj : T.graph.Adj (.inl (ιV v₀')) (ι (Sym2.Mem.other hv₀')) := (hadj_iff _ _).mp hadj'
    exact (hdec (.inl v₀') _ hadj' hadj).trans ((T.incDec_mk hadj).symm.trans
      (hp.1 _ (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)))
  · have hedges : (T.uniquePath (.inl (ιV v₀')) (.inl (ιV v'))).edges =
        (T'.uniquePath (.inl v₀') (.inl v')).edges.map (Sym2.map ι) :=
      (congrArg SimpleGraph.Walk.edges (T.uniquePath_eq_of_isPath
        ((T'.uniquePath_isPath (.inl v₀') (.inl v')).map (f := φ) hι))).trans
        (SimpleGraph.Walk.edges_map φ _)
    have hnot_map : ∀ {z' : V' ⊕ A'}, s(.inl v', z') ∉ (T'.uniquePath (.inl v₀') (.inl v')).edges →
        s(.inl (ιV v'), ι z') ∉ (T.uniquePath (.inl (ιV v₀')) (.inl (ιV v'))).edges :=
      fun {z'} hnot hm ↦ by
        obtain ⟨d, hd, heq⟩ := List.mem_map.mp (hedges ▸ hm)
        have heq' : Sym2.map ι d = Sym2.map ι s(.inl v', z') := heq
        exact hnot ((sym2_map_injective hι heq') ▸ hd)
    let z₁' := Sym2.Mem.other hv₁'; let z₂' := Sym2.Mem.other hv₂'
    have hz₁_spec : s(.inl v', z₁') = e₁' := Sym2.other_spec hv₁'
    have hz₂_spec : s(.inl v', z₂') = e₂' := Sym2.other_spec hv₂'
    have hadj₁' : T'.graph.Adj (.inl v') z₁' := T'.graph.mem_edgeSet.mp (hz₁_spec.symm ▸ he₁')
    have hadj₂' : T'.graph.Adj (.inl v') z₂' := T'.graph.mem_edgeSet.mp (hz₂_spec.symm ▸ he₂')
    have hadj₁ : T.graph.Adj (.inl (ιV v')) (ι z₁') := (hadj_iff (.inl v') z₁').mp hadj₁'
    have hadj₂ : T.graph.Adj (.inl (ιV v')) (ι z₂') := (hadj_iff (.inl v') z₂').mp hadj₂'
    rw [T'.incDec_eq_adjDec_other he₁' hv₁', hdec (.inl v') z₁' hadj₁' hadj₁] at hq₁'
    rw [T'.incDec_eq_adjDec_other he₂' hv₂', hdec (.inl v') z₂' hadj₂' hadj₂] at hq₂'
    have heq_T := hp.2 (ιV v') (hιV.ne hv') _ _
      (T.graph.mem_edgeSet.mpr hadj₁) (T.graph.mem_edgeSet.mpr hadj₂)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (hnot_map (hz₁_spec.symm ▸ hnot₁'))
      (hnot_map (hz₂_spec.symm ▸ hnot₂')) (by rwa [T.incDec_mk]) (by rwa [T.incDec_mk])
    have hz_eq : z₁' = z₂' :=
      hι ((Sym2.eq_iff.mp heq_T).elim (·.2) (fun h ↦ (hadj₂.ne h.1).elim))
    rw [← hz₁_spec, ← hz₂_spec, hz_eq]

/-- Deleting an arrow from a decorated tree preserves `IsPseudoRoot` at any vertex `v₀`. -/
theorem DecoratedTree.deleteDeadEndGeneral_isPseudoRoot [DecidableEq A] (T : DecoratedTree V A)
    {v₀ v : V} {α : A} (hp : T.IsPseudoRoot v₀) (hadj : T.graph.Adj (.inl v) (.inr α)) :
    (T.deleteDeadEndGeneral hadj).IsPseudoRoot v₀ :=
  comap_isPseudoRoot T (T.deleteDeadEndGeneral hadj) id Function.injective_id
    Subtype.val Subtype.val_injective (T.deleteDeadEndGeneral_adj_iff hadj)
    (fun _ _ h' _ ↦ T.deleteDeadEndGeneral_adjDec hadj h') hp

/-- Deleting a pending vertex `t ≠ v₀` from a decorated tree preserves `IsPseudoRoot` at `v₀`. -/
theorem DecoratedTree.deletePendingVertexGeneral_isPseudoRoot [DecidableEq V]
    (T : DecoratedTree V A) {v₀ v t : V} (hp : T.IsPseudoRoot v₀)
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1) (hne : v₀ ≠ t) :
    (T.deletePendingVertexGeneral hadj ht).IsPseudoRoot ⟨v₀, hne⟩ :=
  comap_isPseudoRoot T (T.deletePendingVertexGeneral hadj ht) Subtype.val Subtype.val_injective
    id Function.injective_id (T.deletePendingVertexGeneral_adj_iff hadj ht)
    (fun _ _ h' _ ↦ T.deletePendingVertexGeneral_adjDec hadj ht h') hp

namespace PseudoRootedTree

/-- Deleting an arrow `α` from a pseudo-rooted tree `T`, keeping the pseudo-root `T.root`. -/
noncomputable def deleteDeadEndGeneral [DecidableEq A] (T : PseudoRootedTree V A) {v : V} {α : A}
    (hadj : T.tree.graph.Adj (.inl v) (.inr α)) : PseudoRootedTree V { β : A // β ≠ α } where
  tree := T.tree.deleteDeadEndGeneral hadj
  root := T.root
  is_pseudoRoot := T.tree.deleteDeadEndGeneral_isPseudoRoot T.is_pseudoRoot hadj

@[simp] theorem deleteDeadEndGeneral_tree [DecidableEq A] (T : PseudoRootedTree V A) {v : V}
    {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.deleteDeadEndGeneral hadj).tree = T.tree.deleteDeadEndGeneral hadj := by rfl

@[simp] theorem deleteDeadEndGeneral_root [DecidableEq A] (T : PseudoRootedTree V A) {v : V}
    {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α)) :
    (T.deleteDeadEndGeneral hadj).root = T.root := by rfl

/-- Deleting a pending vertex `t ≠ T.root` from a pseudo-rooted tree `T`. -/
noncomputable def deletePendingVertexGeneral [DecidableEq V] (T : PseudoRootedTree V A) {v t : V}
    (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) : PseudoRootedTree { u : V // u ≠ t } A where
  tree := T.tree.deletePendingVertexGeneral hadj ht
  root := ⟨T.root, ht_root.symm⟩
  is_pseudoRoot := T.tree.deletePendingVertexGeneral_isPseudoRoot T.is_pseudoRoot hadj ht
    ht_root.symm

@[simp] theorem deletePendingVertexGeneral_tree [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) :
    (T.deletePendingVertexGeneral hadj ht ht_root).tree =
      T.tree.deletePendingVertexGeneral hadj ht := by rfl

@[simp] theorem deletePendingVertexGeneral_root [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) :
    (T.deletePendingVertexGeneral hadj ht ht_root).root = ⟨T.root, ht_root.symm⟩ := by rfl

private noncomputable def comapLeaf_subTree_iso {V' A' : Type u} [Fintype V'] [Fintype A']
    (P' : PseudoRootedTree V' A') (T : PseudoRootedTree V A) (ιV : V' → V)
    (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    (hadj_iff : ∀ x y, P'.tree.graph.Adj x y ↔ T.tree.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y))
    (hf : ∀ α', P'.tree.f α' = T.tree.f (ιA α'))
    (hdec : ∀ x y (h' : P'.tree.graph.Adj x y)
      (h : T.tree.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y)),
      P'.tree.adjDec h' = T.tree.adjDec h)
    (hv₀' : ιV P'.root = T.root) {w : V ⊕ A} {vw : V} (hw : T.tree.valency w = 1)
    (hadj_vw : T.tree.graph.Adj (.inl vw) w) (hne : ∀ x', Sum.map ιV ιA x' ≠ w)
    (hsurj : ∀ x, x ≠ w → ∃ x', Sum.map ιV ιA x' = x)
    (liftV : ∀ v : V, (.inl v : V ⊕ A) ≠ w → V') (hliftV : ∀ v hv, ιV (liftV v hv) = v)
    (hcond : T.tree.adjDec hadj_vw = 1 ∨ T.tree.valency (.inl vw) = 2)
    (X' : Finset A') (hX'_sub : X' ⊆ P'.tree.nonZeroArrows) (hX'_ne : X'.Nonempty)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (hX_iff : ∀ α', α' ∈ X' ↔ ιA α' ∈ X) (hX_surj : ∀ α ∈ X, ∃ α' ∈ X', ιA α' = α) :
    PseudoRootedTree.Iso (P'.subTree X' hX'_sub hX'_ne) (T.subTree X hX_sub hX_ne) := by
  classical
  let ι := Sum.map ιV ιA; have hι : Function.Injective ι := hιV.sumMap hιA
  let φ : P'.tree.graph →g T.tree.graph := ⟨ι, fun {x y} h ↦ (hadj_iff x y).mp h⟩
  have hsupp_map : ∀ x' y' : V' ⊕ A',
      (T.tree.uniquePath (ι x') (ι y')).support = (P'.tree.uniquePath x' y').support.map ι :=
    fun x' y' ↦ (congrArg SimpleGraph.Walk.support
      (T.tree.uniquePath_eq_of_isPath ((P'.tree.uniquePath_isPath x' y').map (f := φ) hι))).trans
      (SimpleGraph.Walk.support_map φ _)
  have hsupp_iff : ∀ z' : V' ⊕ A',
      (∃ α' ∈ X', z' ∈ (P'.tree.uniquePath (.inl P'.root) (.inr α')).support) ↔
        ∃ α ∈ X, ι z' ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := fun z' ↦ by
    refine ⟨fun ⟨α', hα', hz'⟩ ↦ ⟨ιA α', (hX_iff α').mp hα', ?_⟩,
      fun ⟨α, hα, hz⟩ ↦ let ⟨α', hα', h_eq⟩ := hX_surj α hα; ⟨α', hα', ?_⟩⟩
    · rw [← hv₀']; change ι z' ∈ (T.tree.uniquePath (ι (.inl P'.root)) (ι (.inr α'))).support
      rw [hsupp_map]; exact List.mem_map_of_mem hz'
    · subst h_eq; rw [← hv₀'] at hz
      change ι z' ∈ (T.tree.uniquePath (ι (.inl P'.root)) (ι (.inr α'))).support at hz
      rwa [hsupp_map, List.mem_map_of_injective hι] at hz
  have hne_w : ∀ z, (∃ α ∈ X, z ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support) → z ≠ w := by
    rintro z ⟨α, hα, hz⟩ rfl; obtain ⟨α', _, rfl⟩ := hX_surj α hα; rw [← hv₀'] at hz
    change z ∈ (T.tree.uniquePath (ι (.inl P'.root)) (ι (.inr α'))).support at hz
    obtain ⟨z', _, hz'⟩ := List.mem_map.mp (hsupp_map _ _ ▸ hz); exact hne z' hz'
  let eV : P'.SubTreeVert X' ≃ T.SubTreeVert X :=
    { toFun := fun u' ↦ ⟨ιV u'.1, (hsupp_iff (.inl u'.1)).mp u'.2⟩
      invFun := fun u ↦ ⟨liftV u.1 (hne_w _ u.2),
        (hsupp_iff (.inl _)).mpr (by simpa [ι, hliftV] using u.2)⟩
      left_inv := fun _ ↦ Subtype.ext (hιV (hliftV _ _))
      right_inv := fun _ ↦ Subtype.ext (hliftV _ _) }
  let eA : { α' : A' // α' ∈ X' } ≃ { α : A // α ∈ X } :=
    { toFun := fun α' ↦ ⟨ιA α'.1, (hX_iff α'.1).mp α'.2⟩
      invFun := fun α ↦ ⟨(hX_surj α.1 α.2).choose, (hX_surj α.1 α.2).choose_spec.1⟩
      left_inv := fun α' ↦ Subtype.ext (hιA (hX_surj _ ((hX_iff α'.1).mp α'.2)).choose_spec.2)
      right_inv := fun α ↦ Subtype.ext (hX_surj α.1 α.2).choose_spec.2 }
  have hmap_incl : ∀ x : P'.SubTreeVert X' ⊕ { α' : A' // α' ∈ X' },
      T.subTreePrimeIncl X (Equiv.sumCongr eV eA x) = ι (P'.subTreePrimeIncl X' x) := by
    rintro (u | α) <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      subTreePrimeIncl_inl, subTreePrimeIncl_inr] <;> rfl
  refine subTreeIsoOfData P' X' hX'_sub hX'_ne T X hX_sub hX_ne eV
    (Subtype.ext (((congrArg ιV (P'.coe_subTreeRoot hX'_ne)).trans hv₀').trans
      (T.coe_subTreeRoot hX_ne).symm)) eA
    (fun α' ↦ (hf α'.1).symm) (fun x y ↦ by rw [hmap_incl x, hmap_incl y, ← hadj_iff])
    (fun x y h₁' h₂' ↦
      have h₂'' := (hmap_incl x) ▸ (hmap_incl y) ▸ h₂'
      (DecoratedTree.adjDec_congr T.tree (hmap_incl x) (hmap_incl y) h₂' h₂'').trans
        (hdec _ _ h₁' h₂'').symm)
    (fun u' ↦ ?_)
  rw [T.subTreeCoeff_eq_prod_neighbors, P'.subTreeCoeff_eq_prod_neighbors]
  let U' := (Set.toFinite { z' : { z' : V' ⊕ A' // P'.tree.graph.Adj (.inl u'.1) z' } |
    ¬∃ α' ∈ X', z'.1 ∈ (P'.tree.uniquePath (.inl P'.root) (.inr α')).support }).toFinset
  let U := (Set.toFinite { z : { z : V ⊕ A // T.tree.graph.Adj (.inl (eV u').1) z } |
    ¬∃ α ∈ X, z.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support }).toFinset
  change (∏ z ∈ U, T.tree.adjDec z.2) = ∏ z' ∈ U', P'.tree.adjDec z'.2
  have hbij : (∏ z' ∈ U', P'.tree.adjDec z'.2) =
      ∏ z ∈ U.filter (fun z ↦ z.1 ≠ w), T.tree.adjDec z.2 :=
    Finset.prod_bij (fun z' _ ↦ ⟨ι z'.1, (hadj_iff (.inl u'.1) z'.1).mp z'.2⟩)
      (fun z' hz' ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨mt (hsupp_iff z'.1).mpr hz', hne z'.1⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (hι (congrArg Subtype.val heq)))
      (fun z hz ↦ by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        obtain ⟨z', hz'_eq⟩ := hsurj z.1 hz.2; have hz'_eq' : ι z' = z.1 := hz'_eq
        refine ⟨⟨z', (hadj_iff (.inl u'.1) z').mpr (hz'_eq ▸ z.2)⟩, ?_, Subtype.ext hz'_eq⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact mt (hsupp_iff z').mp (hz'_eq' ▸ hz.1))
      (fun z' _ ↦ hdec (.inl u'.1) z'.1 z'.2 _)
  rw [hbij]; symm; refine Finset.prod_subset (Finset.filter_subset _ U) (fun z hz hnot ↦ ?_)
  have hzw : z.1 = w := by rw [Finset.mem_filter] at hnot; tauto
  have hvw_eq : (Sum.inl (eV u').1 : V ⊕ A) = .inl vw :=
    unique_neighbor_of_valency_one T.tree hw (hzw ▸ z.2).symm hadj_vw.symm
  rw [DecoratedTree.adjDec_congr T.tree hvw_eq hzw z.2 hadj_vw]
  rcases hcond with hq1 | hval2
  · exact hq1
  · by_cases hv_root : vw = T.root
    · subst hv_root; rw [← T.tree.incDec_mk hadj_vw]
      exact T.is_pseudoRoot.1 _ (T.tree.graph.mem_edgeSet.mpr hadj_vw) (Sym2.mem_mk_left _ _)
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      obtain ⟨α, hα, hu_supp⟩ := (eV u').2; rw [Sum.inl.inj hvw_eq] at hu_supp
      exact (hz ⟨α, hα, hzw ▸ mem_support_of_adj_interior_valency_two T.tree
        (T.tree.uniquePath_isPath (.inl T.root) (.inr α)) hu_supp
        (fun h ↦ hv_root (Sum.inl.inj h)) Sum.inl_ne_inr hval2 hadj_vw⟩).elim

/-- Restriction of a subset $X \subseteq \mathcal{A} \setminus \mathcal{A}_0$ to the arrow subtype
`{ β : A // β ≠ α }` after deleting an arrow `α`. -/
theorem sub_nonZeroArrows_deleteDeadEndGeneral [DecidableEq A] (T : PseudoRootedTree V A)
    {v : V} {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α)) {X : Finset A}
    (hX_sub : X ⊆ T.tree.nonZeroArrows) :
    X.subtype (· ≠ α) ⊆ (T.deleteDeadEndGeneral hadj).tree.nonZeroArrows := fun β hβ ↦ by
  rw [deleteDeadEndGeneral_tree, DecoratedTree.mem_nonZeroArrows,
    T.tree.deleteDeadEndGeneral_f_apply hadj]
  exact T.tree.mem_nonZeroArrows.mp (hX_sub (Finset.mem_subtype.mp hβ))

omit [Fintype A] in
/-- Nonemptiness of `X.subtype (· ≠ α)` when `X` is nonempty and `α ∉ X`. -/
theorem nonempty_subtype_of_notMem [DecidableEq A] {X : Finset A} (hX_ne : X.Nonempty) {α : A}
    (hαX : α ∉ X) : (X.subtype (· ≠ α)).Nonempty :=
  let ⟨β, hβ⟩ := hX_ne; ⟨⟨β, fun h ↦ hαX (h ▸ hβ)⟩, Finset.mem_subtype.mpr hβ⟩

/-- Leaf-deletion invariance $(\mathcal{T}^-)_X \cong \mathcal{T}_X$ when removing an arrow
$\alpha \notin X$ whose neighbor $v$ satisfies $q(\{v, \alpha\}, v) = 1$ or $\delta_v = 2$. -/
noncomputable def deleteDeadEndGeneral_subTree_iso [DecidableEq A] (T : PseudoRootedTree V A)
    {v : V} {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α))
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (hαX : α ∉ X)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    PseudoRootedTree.Iso
      ((T.deleteDeadEndGeneral hadj).subTree (X.subtype (· ≠ α))
        (T.sub_nonZeroArrows_deleteDeadEndGeneral hadj hX_sub)
        (nonempty_subtype_of_notMem hX_ne hαX))
      (T.subTree X hX_sub hX_ne) :=
  comapLeaf_subTree_iso (T.deleteDeadEndGeneral hadj) T id Function.injective_id
    Subtype.val Subtype.val_injective (T.tree.deleteDeadEndGeneral_adj_iff hadj)
    (T.tree.deleteDeadEndGeneral_f_apply hadj)
    (fun _ _ h' _ ↦ T.tree.deleteDeadEndGeneral_adjDec hadj h') rfl (T.tree.valency_inr α) hadj
    DecoratedTree.deadEnd_ne (fun x hx ↦ ⟨DecoratedTree.liftNeArrow x hx,
      DecoratedTree.liftNeArrow_spec x hx⟩) (fun v _ ↦ v) (fun _ _ ↦ rfl) hcond
    (X.subtype (· ≠ α)) _ _ X hX_sub hX_ne (fun _ ↦ Finset.mem_subtype)
    (fun β hβ ↦ ⟨⟨β, fun h ↦ hαX (h ▸ hβ)⟩, Finset.mem_subtype.mpr hβ, rfl⟩)

/-- Preservation of $M$ on $\mathcal{T}_X$ under admissible arrow deletion. -/
theorem M_deleteDeadEndGeneral_subTree [DecidableEq A] (T : PseudoRootedTree V A)
    {v : V} {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α))
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (hαX : α ∉ X)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    ((T.deleteDeadEndGeneral hadj).subTree (X.subtype (· ≠ α))
      (T.sub_nonZeroArrows_deleteDeadEndGeneral hadj hX_sub)
      (nonempty_subtype_of_notMem hX_ne hαX)).tree.M = (T.subTree X hX_sub hX_ne).tree.M :=
  (T.deleteDeadEndGeneral_subTree_iso hadj X hX_sub hX_ne hαX hcond).toTreeIso.M_eq.symm

/-- Preservation of $F$ on $\mathcal{T}_X$ under admissible arrow deletion. -/
theorem F_deleteDeadEndGeneral_subTree [DecidableEq A] (T : PseudoRootedTree V A)
    {v : V} {α : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α))
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (hαX : α ∉ X)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    ((T.deleteDeadEndGeneral hadj).subTree (X.subtype (· ≠ α))
      (T.sub_nonZeroArrows_deleteDeadEndGeneral hadj hX_sub)
      (nonempty_subtype_of_notMem hX_ne hαX)).tree.F = (T.subTree X hX_sub hX_ne).tree.F :=
  (T.deleteDeadEndGeneral_subTree_iso hadj X hX_sub hX_ne hαX hcond).toTreeIso.F_eq.symm

/-- Single-arrow specialization $(\mathcal{T}^-)_\beta \cong \mathcal{T}_\beta$ when deleting an
arrow $\alpha \neq \beta$ whose neighbor $v$ satisfies $q(\{v, \alpha\}, v) = 1$ or $\delta_v =
2$. -/
noncomputable def deleteDeadEndGeneral_arrowSubTree_iso [DecidableEq A] (T : PseudoRootedTree V A)
    {v : V} {α β : A} (hadj : T.tree.graph.Adj (.inl v) (.inr α))
    (hβ : β ∈ T.tree.nonZeroArrows) (hne : β ≠ α)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    PseudoRootedTree.Iso
      ((T.deleteDeadEndGeneral hadj).arrowSubTree (α := ⟨β, hne⟩) (by
        rw [deleteDeadEndGeneral_tree, DecoratedTree.mem_nonZeroArrows,
          T.tree.deleteDeadEndGeneral_f_apply hadj]
        exact T.tree.mem_nonZeroArrows.mp hβ))
      (T.arrowSubTree hβ) := by
  rw [(T.deleteDeadEndGeneral hadj).arrowSubTree_def, T.arrowSubTree_def]
  refine PseudoRootedTree.Iso.trans ((T.deleteDeadEndGeneral hadj).subTree_congr_iso _ _ _ _ ?_)
    (T.deleteDeadEndGeneral_subTree_iso hadj {β} (Finset.singleton_subset_iff.mpr hβ)
      (Finset.singleton_nonempty β) (Finset.notMem_singleton.mpr hne.symm) hcond)
  ext ⟨γ, hγ⟩; simp [Subtype.ext_iff]

/-- Inclusion $X \subseteq \mathcal{A}(\mathcal{T}^-) \setminus \mathcal{A}_0(\mathcal{T}^-)$ when
deleting a pending vertex $t \neq v_0$. -/
theorem sub_nonZeroArrows_deletePendingVertexGeneral [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) {X : Finset A} (hX_sub : X ⊆ T.tree.nonZeroArrows) :
    X ⊆ (T.deletePendingVertexGeneral hadj ht ht_root).tree.nonZeroArrows := fun β hβ ↦ by
  rw [deletePendingVertexGeneral_tree, DecoratedTree.mem_nonZeroArrows,
    T.tree.deletePendingVertexGeneral_f_apply hadj ht]
  exact T.tree.mem_nonZeroArrows.mp (hX_sub hβ)

/-- Leaf-deletion invariance $(\mathcal{T}^-)_X \cong \mathcal{T}_X$ when removing a pending vertex
$t \neq v_0$ whose neighbor $v$ satisfies $q(\{v, t\}, v) = 1$ or $\delta_v = 2$. -/
noncomputable def deletePendingVertexGeneral_subTree_iso [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    PseudoRootedTree.Iso
      ((T.deletePendingVertexGeneral hadj ht ht_root).subTree X
        (T.sub_nonZeroArrows_deletePendingVertexGeneral hadj ht ht_root hX_sub) hX_ne)
      (T.subTree X hX_sub hX_ne) :=
  comapLeaf_subTree_iso (T.deletePendingVertexGeneral hadj ht ht_root) T
    Subtype.val Subtype.val_injective id Function.injective_id
    (T.tree.deletePendingVertexGeneral_adj_iff hadj ht)
    (T.tree.deletePendingVertexGeneral_f_apply hadj ht)
    (fun _ _ h' _ ↦ T.tree.deletePendingVertexGeneral_adjDec hadj ht h') rfl ht hadj
    DecoratedTree.pendingVert_ne (fun x hx ↦ ⟨DecoratedTree.liftNeVert x hx,
      DecoratedTree.liftNeVert_spec x hx⟩)
    (fun u hu ↦ ⟨u, fun h ↦ hu (congrArg Sum.inl h)⟩) (fun _ _ ↦ rfl) hcond
    X _ hX_ne X hX_sub hX_ne (fun _ ↦ Iff.rfl) (fun α hα ↦ ⟨α, hα, rfl⟩)

/-- Preservation of $M$ on $\mathcal{T}_X$ under admissible pending-vertex deletion. -/
theorem M_deletePendingVertexGeneral_subTree [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    ((T.deletePendingVertexGeneral hadj ht ht_root).subTree X
      (T.sub_nonZeroArrows_deletePendingVertexGeneral hadj ht ht_root hX_sub) hX_ne).tree.M =
      (T.subTree X hX_sub hX_ne).tree.M :=
  (T.deletePendingVertexGeneral_subTree_iso
    hadj ht ht_root X hX_sub hX_ne hcond).toTreeIso.M_eq.symm

/-- Preservation of $F$ on $\mathcal{T}_X$ under admissible pending-vertex deletion. -/
theorem F_deletePendingVertexGeneral_subTree [DecidableEq V] (T : PseudoRootedTree V A)
    {v t : V} (hadj : T.tree.graph.Adj (.inl v) (.inl t)) (ht : T.tree.valency (.inl t) = 1)
    (ht_root : t ≠ T.root) (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (hcond : T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl v) = 2) :
    ((T.deletePendingVertexGeneral hadj ht ht_root).subTree X
      (T.sub_nonZeroArrows_deletePendingVertexGeneral hadj ht ht_root hX_sub) hX_ne).tree.F =
      (T.subTree X hX_sub hX_ne).tree.F :=
  (T.deletePendingVertexGeneral_subTree_iso
    hadj ht ht_root X hX_sub hX_ne hcond).toTreeIso.F_eq.symm

end PseudoRootedTree

end LeafDeletionSubTree

/-! ### Preservation of $M(\mathcal{T})$ on $\mathcal{T}_{\mathcal{A} \setminus \mathcal{A}_0}$ -/

section NonZeroArrowsMultiplicity

private theorem pathBigQ_uniquePath_start_of_valency_one {V A : Type u} [Fintype V] [Fintype A]
    (D : DecoratedTree V A) {x y : V ⊕ A} (hne : x ≠ y) (hx : D.valency x = 1) :
    D.pathBigQ (D.uniquePath x y) x = 1 := by
  have hnil : ¬(D.uniquePath x y).Nil := SimpleGraph.Walk.not_nil_of_ne hne
  rw [D.pathBigQ_start_eq_adjBigQ (D.uniquePath_isPath x y) hnil, ← D.bigQ_mk]
  exact D.bigQ_eq_one_of_valency_eq_one _ _ hx

private theorem pathBigQ_cons_of_ne {V A : Type u} [Fintype V] [Fintype A]
    (D : DecoratedTree V A) {x y z u : V ⊕ A} (h : D.graph.Adj x y) (p : D.graph.Walk y z)
    (hux : u ≠ x) (huy : u ≠ y) : D.pathBigQ (.cons h p) u = D.pathBigQ p u := by
  rw [D.pathBigQ_def, D.pathBigQ_def]
  refine Finset.prod_congr (Finset.ext fun ε ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons,
    List.mem_cons, not_or]
  exact ⟨(·.2), fun hnot ↦ ⟨fun heq ↦ (Sym2.mem_iff.mp (heq ▸ ε.2.2)).elim hux huy, hnot⟩⟩

private theorem deleteLeaf_M_eq_of_valency_eq_two {V A V' A' : Type u}
    [Fintype V] [Fintype A] [Fintype V'] [Fintype A']
    (T : DecoratedTree V A) (T' : DecoratedTree V' A') (ιV : V' → V)
    (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    (hadj_iff : ∀ x y, T'.graph.Adj x y ↔ T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y))
    (hf : ∀ α', T'.f α' = T.f (ιA α'))
    (hdec : ∀ x y (h' : T'.graph.Adj x y)
      (h : T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y)), T'.adjDec h' = T.adjDec h)
    {vw : V} {vw' : V'} (hvw' : ιV vw' = vw) {w : V ⊕ A} (hw : T.valency w = 1)
    (hadj : T.graph.Adj (.inl vw) w) (hw_zero : T.IsZeroCell w)
    (hval2 : T.valency (.inl vw) = 2) (hval_vw' : T'.valency (.inl vw') = 1)
    (hval_ne : ∀ x', x' ≠ .inl vw' → T'.valency x' = T.valency (Sum.map ιV ιA x'))
    (hne : ∀ x', Sum.map ιV ιA x' ≠ w) (hsurj : ∀ x, x ≠ w → ∃ x', Sum.map ιV ιA x' = x) :
    T'.M = T.M := by
  classical
  subst hvw'; let ι := Sum.map ιV ιA; have hι : Function.Injective ι := hιV.sumMap hιA
  let φ : T'.graph →g T.graph := ⟨ι, fun {x y} h ↦ (hadj_iff x y).mp h⟩
  have hzero_surj : ∀ α ∈ T.nonZeroArrows, ∃ α', ιA α' = α := fun α hα ↦ by
    obtain ⟨x', hx'⟩ := hsurj (.inr α)
      (fun h ↦ (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hw_zero hα) h.symm)
    rcases x' with u' | α' <;> [simp at hx'; exact ⟨α', Sum.inr.inj hx'⟩]
  have hpath_eq : ∀ x' y' : V' ⊕ A', T.uniquePath (ι x') (ι y') = (T'.uniquePath x' y').map φ :=
    fun x' y' ↦ T.uniquePath_eq_of_isPath ((T'.uniquePath_isPath x' y').map (f := φ) hι)
  have hpathBigQ_ne : ∀ (x' y' u' : V' ⊕ A'), u' ≠ .inl vw' →
      T'.pathBigQ (T'.uniquePath x' y') u' = T.pathBigQ (T.uniquePath (ι x') (ι y')) (ι u') := by
    intro x' y' u' hu'
    have hp_edges : (T.uniquePath (ι x') (ι y')).edges =
        (T'.uniquePath x' y').edges.map (Sym2.map ι) :=
      (congrArg SimpleGraph.Walk.edges (hpath_eq x' y')).trans (SimpleGraph.Walk.edges_map φ _)
    rw [T'.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    refine Finset.prod_bij (fun z' _ ↦ ⟨ι z'.1, (hadj_iff u' z'.1).mp z'.2⟩)
      (fun z' hz' ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz' ⊢; rw [hp_edges, List.mem_map]
        rintro ⟨e0, he0, heq⟩
        have heq' : Sym2.map ι e0 = Sym2.map ι s(u', z'.1) := heq
        exact hz' ((sym2_map_injective hι heq') ▸ he0))
      (fun _ _ _ _ heq ↦ Subtype.ext (hι (congrArg Subtype.val heq)))
      (fun z hz ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        have hzw : z.1 ≠ w := fun hzw ↦ hu' (hι
          (unique_neighbor_of_valency_one T hw (hzw ▸ z.2).symm hadj.symm))
        obtain ⟨z', hz'_eq⟩ := hsurj z.1 hzw
        refine ⟨⟨z', (hadj_iff u' z').mpr (hz'_eq ▸ z.2)⟩, ?_, Subtype.ext hz'_eq⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact fun hm ↦ hz (hp_edges ▸ List.mem_map.mpr ⟨s(u', z'), hm, by simp [ι, hz'_eq]⟩))
      (fun z' _ ↦ hdec u' z'.1 z'.2 _)
  have hmult_ne : ∀ x' : V' ⊕ A', x' ≠ .inl vw' → T'.mult x' = T.mult (ι x') := fun x' hx' ↦
    T'.mult_eq_of_xVal_eq T ιA hιA hf hzero_surj x' (ι x')
      (fun α' ↦ ⟨fun h' heq ↦ h' (hι heq), fun h heq ↦ h (congrArg ι heq)⟩)
      (fun α' h' h ↦ by
        rw [T'.xVal_eq_f_mul_prod_support, T.xVal_eq_f_mul_prod_support, hf α']; congr 1
        have hsupp :
            (Set.toFinite { u | u ∈ (T.uniquePath (ι x') (.inr (ιA α'))).support }).toFinset =
            ((Set.toFinite { u' | u' ∈ (T'.uniquePath x' (.inr α')).support }).toFinset).image ι :=
          by
            ext u; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
            change u ∈ (T.uniquePath (ι x') (ι (.inr α'))).support ↔ _
            rw [hpath_eq x' (.inr α'), SimpleGraph.Walk.support_map]; exact List.mem_map
        rw [hsupp, Finset.prod_image (fun _ _ _ _ heq ↦ hι heq)]
        refine Finset.prod_congr rfl fun u' hu' ↦ hpathBigQ_ne x' (.inr α') u' fun huv ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, huv] at hu'
        exact (eq_endpoints_of_valency_eq_one_mem_support T'
          (T'.uniquePath_isPath x' (.inr α')) hval_vw' hu').elim (hx' ∘ Eq.symm) Sum.inl_ne_inr)
  have hmult_vw' : T'.mult (.inl vw') = T.mult w :=
    T'.mult_eq_of_xVal_eq T ιA hιA hf hzero_surj (.inl vw') w
      (fun α' ↦ ⟨fun _ ↦ (hne (.inr α')).symm, fun _ ↦ Sum.inl_ne_inr⟩)
      (fun α' h' h ↦ by
        rw [T'.xVal_eq_f_mul_prod_support, T.xVal_eq_f_mul_prod_support, hf α']; congr 1
        let p' := T'.uniquePath (.inl vw') (.inr α')
        let p_vw := T.uniquePath (.inl (ιV vw')) (.inr (ιA α'))
        let q := T.uniquePath w (.inr (ιA α'))
        have hp_vw_supp : p_vw.support = p'.support.map ι :=
          (congrArg SimpleGraph.Walk.support (hpath_eq (.inl vw') (.inr α'))).trans
            (SimpleGraph.Walk.support_map φ p')
        have hw_not_p : w ∉ p_vw.support := by
          rw [hp_vw_supp, List.mem_map]; rintro ⟨z', _, hz'⟩; exact hne z' hz'
        have hq_eq : q = .cons hadj.symm p_vw :=
          T.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hadj.symm p_vw).mpr
            ⟨T.uniquePath_isPath _ _, hw_not_p⟩)
        have hQw : T.pathBigQ q w = 1 := pathBigQ_uniquePath_start_of_valency_one T h hw
        have hQvw : T.pathBigQ q (.inl (ιV vw')) = 1 := by
          have hp_len : 0 < p_vw.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
            (SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr)
          have hq_len : 1 < q.length := by rw [hq_eq, SimpleGraph.Walk.length_cons]; omega
          have hq_v1 : q.getVert 1 = .inl (ιV vw') := by
            rw [hq_eq, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
          exact hq_v1 ▸ T.pathBigQ_eq_one_of_valency_eq_two (T.uniquePath_isPath w (.inr (ιA α')))
            Nat.zero_lt_one hq_len (hq_v1 ▸ hval2)
        have hQvw' : T'.pathBigQ p' (.inl vw') = 1 :=
          pathBigQ_uniquePath_start_of_valency_one T' h' hval_vw'
        let S' := (Set.toFinite { u' : V' ⊕ A' | u' ∈ p'.support }).toFinset
        let Sq := (Set.toFinite { u : V ⊕ A | u ∈ q.support }).toFinset
        have hvw'_mem : (.inl vw' : V' ⊕ A') ∈ S' := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact p'.start_mem_support
        change (∏ u' ∈ S', T'.pathBigQ p' u') = ∏ u ∈ Sq, T.pathBigQ q u
        rw [← Finset.mul_prod_erase S' (fun u' ↦ T'.pathBigQ p' u') hvw'_mem, hQvw', one_mul]
        have hsub : (S'.erase (.inl vw')).image ι ⊆ Sq := fun u hu ↦ by
          obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
          have hm := (Finset.mem_erase.mp hu').2
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm ⊢
          rw [hq_eq, SimpleGraph.Walk.support_cons, hp_vw_supp]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm)
        symm
        rw [← Finset.prod_subset hsub (fun u hu hnot ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hq_eq, SimpleGraph.Walk.support_cons,
            hp_vw_supp, List.mem_cons, List.mem_map] at hu
          rcases hu with rfl | ⟨u', hu'_supp, rfl⟩
          · exact hQw
          · by_cases huv : u' = .inl vw'
            · exact huv ▸ hQvw
            · exact (hnot (Finset.mem_image.mpr ⟨u', Finset.mem_erase.mpr ⟨huv, by
                rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hu'_supp⟩, rfl⟩)).elim),
          Finset.prod_image (fun _ _ _ _ heq ↦ hι heq)]
        refine Finset.prod_congr rfl fun u' hu' ↦ ?_
        have huv : u' ≠ .inl vw' := (Finset.mem_erase.mp hu').1
        rw [hq_eq, pathBigQ_cons_of_ne T hadj.symm p_vw (hne u') (fun hm ↦ huv (hι hm))]
        exact (hpathBigQ_ne (.inl vw') (.inr α') u' huv).symm)
  rw [T'.M_def, T.M_def]; congr 1
  have hw_mem : w ∈ T.zeroCells := T.mem_zeroCells.mpr hw_zero
  have hvw_mem : (.inl (ιV vw') : V ⊕ A) ∈ T.zeroCells.erase w :=
    Finset.mem_erase.mpr ⟨hadj.ne, T.mem_zeroCells.mpr (T.isZeroCell_inl _)⟩
  have hvw'_mem : (.inl vw' : V' ⊕ A') ∈ T'.zeroCells :=
    T'.mem_zeroCells.mpr (T'.isZeroCell_inl vw')
  rw [← Finset.add_sum_erase _ _ hw_mem, ← Finset.add_sum_erase _ _ hvw_mem,
    ← Finset.add_sum_erase _ _ hvw'_mem]
  have hrest : ∑ x' ∈ T'.zeroCells.erase (.inl vw'), T'.mult x' * ((T'.valency x' : ℤ) - 2) =
      ∑ x ∈ (T.zeroCells.erase w).erase (.inl (ιV vw')), T.mult x * ((T.valency x : ℤ) - 2) :=
    Finset.sum_bij (fun x' _ ↦ ι x')
      (fun x' hx' ↦ by
        rw [Finset.mem_erase, T'.mem_zeroCells] at hx'
        rw [Finset.mem_erase, Finset.mem_erase, T.mem_zeroCells]
        refine ⟨fun heq ↦ hx'.1 (hι heq), hne x', ?_⟩
        rcases x' with u' | α'
        · exact T.isZeroCell_inl _
        · simp only [ι, Sum.map_inr, DecoratedTree.isZeroCell_inr, DecoratedTree.mem_zeroArrows]
          exact (hf α').symm.trans (T'.mem_zeroArrows.mp (T'.isZeroCell_inr.mp hx'.2)))
      (fun _ _ _ _ heq ↦ hι heq)
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase, T.mem_zeroCells] at hx
        obtain ⟨x', rfl⟩ := hsurj x hx.2.1
        refine ⟨x', Finset.mem_erase.mpr ⟨fun h0 ↦ hx.1 (congrArg ι h0), ?_⟩, rfl⟩
        rw [T'.mem_zeroCells]; rcases x' with u' | α'
        · exact T'.isZeroCell_inl u'
        · simp only [DecoratedTree.isZeroCell_inr, DecoratedTree.mem_zeroArrows, hf α']
          exact T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.2.2))
      (fun x' hx' ↦ by
        have hne_v := (Finset.mem_erase.mp hx').1; rw [hmult_ne x' hne_v, hval_ne x' hne_v])
  rw [hrest, hmult_vw', hval_vw', hw, hval2]; push_cast; ring

private theorem M_deleteDeadEndGeneral_of_cond {V A : Type u} [Fintype V] [Fintype A]
    [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A} (hα : α ∈ T.zeroArrows)
    (hadj : T.graph.Adj (.inl v) (.inr α)) (hcond : T.adjDec hadj = 1 ∨ T.valency (.inl v) = 2) :
    (T.deleteDeadEndGeneral hadj).M = T.M := by
  rcases hcond with hq | hval2
  · rw [← T.deleteDeadEnd_def hα hadj hq, T.M_deleteDeadEnd]
  · have hval_v' : (T.deleteDeadEndGeneral hadj).valency (.inl v) = 1 := by
      have hv := T.valency_deleteDeadEndGeneral_v hadj; rw [hval2] at hv; omega
    exact deleteLeaf_M_eq_of_valency_eq_two T (T.deleteDeadEndGeneral hadj)
      id Function.injective_id Subtype.val Subtype.val_injective
      (T.deleteDeadEndGeneral_adj_iff hadj) (T.deleteDeadEndGeneral_f_apply hadj)
      (fun _ _ h' _ ↦ T.deleteDeadEndGeneral_adjDec hadj h') rfl (T.valency_inr α) hadj
      (T.isZeroCell_inr.mpr hα) hval2 hval_v'
      (fun _ hx' ↦ T.valency_deleteDeadEndGeneral_of_ne hadj hx') DecoratedTree.deadEnd_ne
      (fun x hx ↦ ⟨DecoratedTree.liftNeArrow x hx, DecoratedTree.liftNeArrow_spec x hx⟩)

private theorem M_deletePendingVertexGeneral_of_cond {V A : Type u} [Fintype V] [Fintype A]
    [DecidableEq V] (T : DecoratedTree V A) {v t : V} (hadj : T.graph.Adj (.inl v) (.inl t))
    (ht : T.valency (.inl t) = 1) (hcond : T.adjDec hadj = 1 ∨ T.valency (.inl v) = 2) :
    (T.deletePendingVertexGeneral hadj ht).M = T.M := by
  rcases hcond with hq | hval2
  · rw [← T.deletePendingVertex_def hadj ht hq, T.M_deletePendingVertex]
  · let v' : { w : V // w ≠ t } := ⟨v, fun h ↦ hadj.ne (congrArg Sum.inl h)⟩
    have hval_v' : (T.deletePendingVertexGeneral hadj ht).valency (.inl v') = 1 := by
      have hv := T.valency_deletePendingVertexGeneral_v hadj ht
      change T.valency (.inl v) = (T.deletePendingVertexGeneral hadj ht).valency (.inl v') + 1 at hv
      rw [hval2] at hv; omega
    exact deleteLeaf_M_eq_of_valency_eq_two T (T.deletePendingVertexGeneral hadj ht)
      Subtype.val Subtype.val_injective id Function.injective_id
      (T.deletePendingVertexGeneral_adj_iff hadj ht) (T.deletePendingVertexGeneral_f_apply hadj ht)
      (fun _ _ h' _ ↦ T.deletePendingVertexGeneral_adjDec hadj ht h') (vw' := v') rfl ht hadj
      (T.isZeroCell_inl t) hval2 hval_v'
      (fun x' hx' ↦ T.valency_deletePendingVertexGeneral_of_ne hadj ht fun heq ↦
        hx' (by rcases x' with ⟨u, hu⟩ | β <;> simp_all [v', Subtype.ext_iff]))
      DecoratedTree.pendingVert_ne
      (fun x hx ↦ ⟨DecoratedTree.liftNeVert x hx, DecoratedTree.liftNeVert_spec x hx⟩)

private theorem adj_start_edge_mem_iff_mem_support {V A : Type u} [Fintype V] [Fintype A]
    (D : DecoratedTree V A) {x y z : V ⊕ A} (hz : D.graph.Adj x z) :
    s(x, z) ∈ (D.uniquePath x y).edges ↔ z ∈ (D.uniquePath x y).support := by
  refine ⟨(D.uniquePath x y).snd_mem_support_of_mem_edges, fun hmem ↦ ?_⟩
  have hnil : ¬(D.uniquePath x y).Nil := fun hn ↦
    hz.ne (List.mem_singleton.mp ((SimpleGraph.Walk.nil_iff_support_eq.mp hn) ▸ hmem)).symm
  rw [D.isAcyclic.eq_snd_of_adj_start (D.uniquePath_isPath x y) hz hmem]
  exact (D.uniquePath x y).edge_firstDart hnil ▸
    List.mem_map_of_mem ((D.uniquePath x y).firstDart_mem_darts hnil)

namespace PseudoRootedTree

private def IsAdmissibleLeaf {V A : Type u} [Fintype V] [Fintype A]
    (T : PseudoRootedTree V A) (w : V ⊕ A) : Prop :=
  T.tree.IsZeroCell w ∧ w ≠ .inl T.root ∧ T.tree.valency w = 1 ∧
    ∃ vw : V, ∃ hadj : T.tree.graph.Adj (.inl vw) w,
      T.tree.adjDec hadj = 1 ∨ T.tree.valency (.inl vw) = 2

private theorem out_subTree_leaf_and_parent {V A : Type u} [Fintype V] [Fintype A]
    (T : PseudoRootedTree V A) (h_ne : T.tree.nonZeroArrows.Nonempty)
    (hno : ∀ w, ¬IsAdmissibleLeaf T w) :
    (∀ z : V ⊕ A, z ∉ Set.range (T.subTreePrimeIncl T.tree.nonZeroArrows) →
      T.tree.IsZeroCell z ∧ z ≠ .inl T.root ∧ T.tree.valency z = 1 ∧
        ∃ u : T.SubTreeVert T.tree.nonZeroArrows, ∃ hadj : T.tree.graph.Adj (.inl u.1) z,
          T.tree.adjDec hadj ≠ 1) ∧
    (∀ (u : T.SubTreeVert T.tree.nonZeroArrows) (z₁ z₂ : V ⊕ A),
      T.tree.graph.Adj (.inl u.1) z₁ → T.tree.graph.Adj (.inl u.1) z₂ →
      z₁ ∉ Set.range (T.subTreePrimeIncl T.tree.nonZeroArrows) →
      z₂ ∉ Set.range (T.subTreePrimeIncl T.tree.nonZeroArrows) → z₁ = z₂) := by
  classical
  let X := T.tree.nonZeroArrows
  let inSub : V ⊕ A → Prop := fun z ↦ z ∈ Set.range (T.subTreePrimeIncl X)
  let dist : V ⊕ A → ℕ := fun z ↦ (T.tree.uniquePath (.inl T.root) z).length
  have hinSub_root : inSub (.inl T.root) := ⟨.inl (T.subTreeRoot h_ne), by simp⟩
  have hout_zero : ∀ {z}, ¬inSub z → T.tree.IsZeroCell z ∧ z ≠ .inl T.root := by
    rintro (v | α) hz
    · exact ⟨T.tree.isZeroCell_inl v, fun h ↦ hz (h ▸ hinSub_root)⟩
    · refine ⟨T.tree.isZeroCell_inr.mpr (T.tree.mem_zeroArrows.mpr ?_), Sum.inr_ne_inl⟩
      by_contra hα; exact hz ⟨.inr ⟨α, T.tree.mem_nonZeroArrows.mpr hα⟩,
        T.subTreePrimeIncl_inr X ⟨α, T.tree.mem_nonZeroArrows.mpr hα⟩⟩
  have hinSub_prefix : ∀ {y w}, inSub y →
      w ∈ (T.tree.uniquePath (.inl T.root) y).support → inSub w := fun {y w} hy hw ↦ by
    dsimp only [inSub] at hy ⊢; rw [T.mem_range_subTreePrimeIncl_iff] at hy ⊢
    obtain ⟨α, hα, hyα⟩ := hy; refine ⟨α, hα, ?_⟩
    rw [← T.tree.uniquePath_append_of_mem_support hyα, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl hw
  have hval_adj_gt1 : ∀ (vp : V) {y : V ⊕ A}, T.tree.graph.Adj (.inl vp) y →
      T.tree.IsZeroCell y → T.tree.valency y = 1 → 2 ≤ T.tree.valency (.inl vp) :=
    fun vp {y} hadj hy_zero hy_val ↦ by
      have hne0 : T.tree.valency (.inl vp) ≠ 0 := by
        rw [T.tree.valency_eq_ncard_neighborSet]
        exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hadj⟩).ne'
      have hne1 : T.tree.valency (.inl vp) ≠ 1 := fun hv1 ↦ by
        obtain ⟨α, hα⟩ := h_ne
        have hnil : ¬(T.tree.uniquePath (.inl vp) (.inr α)).Nil :=
          SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
        have hsnd : (T.tree.uniquePath (.inl vp) (.inr α)).snd = y :=
          unique_neighbor_of_valency_one T.tree hv1
            ((T.tree.uniquePath (.inl vp) (.inr α)).adj_snd hnil) hadj
        have hym : y ∈ (T.tree.uniquePath (.inl vp) (.inr α)).support := hsnd ▸
          List.mem_of_mem_tail ((T.tree.uniquePath (.inl vp) (.inr α)).snd_mem_tail_support hnil)
        exact (eq_endpoints_of_valency_eq_one_mem_support T.tree
          (T.tree.uniquePath_isPath _ _) hy_val hym).elim (fun h1 ↦ hadj.ne h1.symm)
          (T.tree.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hy_zero hα)
      omega
  have hparent_decomp : ∀ {y : V ⊕ A} (hy_ne : y ≠ .inl T.root),
      let py := T.tree.uniquePath (.inl T.root) y; let p := py.penultimate
      T.tree.graph.Adj p y ∧ dist y = dist p + 1 ∧
        py.support = (T.tree.uniquePath (.inl T.root) p).support ++ [y] ∧
        y ∉ (T.tree.uniquePath (.inl T.root) p).support := fun {y} hy_ne ↦ by
    dsimp only; let py := T.tree.uniquePath (.inl T.root) y; let p := py.penultimate
    have hnil : ¬py.Nil := SimpleGraph.Walk.not_nil_of_ne hy_ne.symm
    have hadj : T.tree.graph.Adj p y := py.adj_penultimate hnil
    have happ : (T.tree.uniquePath (.inl T.root) p).append (.cons hadj .nil) = py :=
      (T.tree.uniquePath_adj hadj) ▸
        T.tree.uniquePath_append_of_mem_support (py.getVert_mem_support (py.length - 1))
    have hsupp : py.support = (T.tree.uniquePath (.inl T.root) p).support ++ [y] := by
      rw [← happ, SimpleGraph.Walk.support_append]; rfl
    have hnd := hsupp ▸ (T.tree.uniquePath_isPath (.inl T.root) y).support_nodup
    exact ⟨hadj, by simpa [dist] using (congrArg SimpleGraph.Walk.length happ).symm, hsupp,
      fun hm ↦ (List.disjoint_of_nodup_append hnd) hm (List.mem_singleton_self y)⟩
  have hdich_root : ∀ {y w : V ⊕ A} (hadj : T.tree.graph.Adj y w),
      w = (T.tree.uniquePath (.inl T.root) y).penultimate ∨
        (T.tree.uniquePath (.inl T.root) w =
          (T.tree.uniquePath (.inl T.root) y).append (.cons hadj .nil) ∧
          s(y, w) ∉ (T.tree.uniquePath (.inl T.root) y).edges) := fun {y w} hadj ↦ by
    rcases T.tree.adj_uniquePath_dichotomy hadj (.inl T.root) with ⟨h1, _, _, _⟩ | ⟨h2, _, he, _⟩
    · left; have hs := congrArg SimpleGraph.Walk.snd
        ((T.tree.uniquePath_reverse (.inl T.root) y).trans h1)
      rw [SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.snd_cons] at hs; exact hs.symm
    · right; refine ⟨?_, fun hm ↦ he ?_⟩
      · have hr := congrArg SimpleGraph.Walk.reverse h2
        rwa [T.tree.uniquePath_reverse, SimpleGraph.Walk.reverse_cons,
          T.tree.uniquePath_reverse] at hr
      · rwa [← T.tree.uniquePath_reverse (.inl T.root) y, SimpleGraph.Walk.edges_reverse,
          List.mem_reverse]
  let B : V ⊕ A → Finset (V ⊕ A) := fun p₀ ↦
    (Set.toFinite { y : V ⊕ A | p₀ ∈ (T.tree.uniquePath (.inl T.root) y).support }).toFinset
  have hmax_leaf : ∀ {p₀ y : V ⊕ A}, ¬inSub p₀ → y ∈ B p₀ → (∀ w ∈ B p₀, dist w ≤ dist y) →
      ¬inSub y ∧ T.tree.valency y = 1 := fun {p₀ y} hp₀ hyB hmax ↦ by
    have hy_out : ¬inSub y := fun hy ↦ hp₀ (hinSub_prefix hy (by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hyB; exact hyB))
    refine ⟨hy_out, (valency_eq_one_iff_existsUnique_adj T.tree).mpr
      ⟨_, (hparent_decomp (hout_zero hy_out).2).1.symm, fun w hadj_yw ↦ ?_⟩⟩
    rcases hdich_root hadj_yw with h | ⟨hw_eq, _⟩
    · exact h
    · have hwB : w ∈ B p₀ := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hyB ⊢
        rw [hw_eq, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hyB
      have hlen : dist w = dist y + 1 := by
        simpa [dist] using congrArg SimpleGraph.Walk.length hw_eq
      have := hmax w hwB; omega
  have hmax_eq : ∀ {p₀ y : V ⊕ A}, ¬inSub p₀ → y ∈ B p₀ → (∀ w ∈ B p₀, dist w ≤ dist y) →
      y = p₀ := fun {p₀ y} hp₀ hyB hmax ↦ by
    by_contra! hy_ne_p₀
    obtain ⟨hy_out, hy_val⟩ := hmax_leaf hp₀ hyB hmax
    obtain ⟨hy_zero, hy_ne⟩ := hout_zero hy_out
    let p := (T.tree.uniquePath (.inl T.root) y).penultimate
    have hp_dec := hparent_decomp hy_ne
    have hadj_py : T.tree.graph.Adj p y := hp_dec.1
    have hdist_y : dist y = dist p + 1 := hp_dec.2.1
    have hsupp_y : (T.tree.uniquePath (.inl T.root) y).support =
        (T.tree.uniquePath (.inl T.root) p).support ++ [y] := hp_dec.2.2.1
    have hy_not_p : y ∉ (T.tree.uniquePath (.inl T.root) p).support := hp_dec.2.2.2
    have hpB : p ∈ B p₀ := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hyB ⊢
      rw [hsupp_y, List.mem_append, List.mem_singleton] at hyB
      exact hyB.resolve_right hy_ne_p₀.symm
    have hp_out : ¬inSub p := fun hp ↦ hp₀ (hinSub_prefix hp (by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpB; exact hpB))
    obtain ⟨vp, hadj_vpy⟩ := T.tree.exists_inl_adj_of_valency_eq_one_of_ne_inl hy_val hy_ne
    have hp_eq : p = .inl vp :=
      unique_neighbor_of_valency_one T.tree hy_val hadj_py.symm hadj_vpy.symm
    have hvp_ne : vp ≠ T.root := fun h ↦ (hout_zero hp_out).2 (hp_eq.trans (congrArg Sum.inl h))
    have hnot_adm : ¬(T.tree.adjDec hadj_vpy = 1 ∨ T.tree.valency (.inl vp) = 2) :=
      fun hc ↦ hno y ⟨hy_zero, hy_ne, hy_val, vp, hadj_vpy, hc⟩
    have hval3 : 3 ≤ T.tree.valency (.inl vp) := by
      have := hval_adj_gt1 vp hadj_vpy hy_zero hy_val; have := mt Or.inr hnot_adm; omega
    let gp := (T.tree.uniquePath (.inl T.root) (.inl vp)).penultimate
    have hex_y' : ∃ y', T.tree.graph.Adj (.inl vp) y' ∧ y' ≠ gp ∧ y' ≠ y := by
      by_contra! hsub_all
      have hsub : T.tree.graph.neighborSet (.inl vp) ⊆ {gp, y} := fun z hz ↦ by
        by_cases hzg : z = gp <;> [exact Or.inl hzg; exact Or.inr (hsub_all z hz hzg)]
      have hle1 := Set.ncard_le_ncard hsub (Set.toFinite ({gp, y} : Set (V ⊕ A)))
      have hle2 : ({gp, y} : Set (V ⊕ A)).ncard ≤ 2 := (Set.ncard_insert_le gp {y}).trans (by simp)
      rw [← T.tree.valency_eq_ncard_neighborSet] at hle1; omega
    obtain ⟨y', hadj_vpy', hy'_gp, hy'_y⟩ := hex_y'
    rcases hdich_root hadj_vpy' with hgp | ⟨hy'_path, he_y'_not⟩
    · exact hy'_gp hgp
    · have hy'B : y' ∈ B p₀ := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpB ⊢
        rw [hp_eq] at hpB; rw [hy'_path, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hpB
      have hdist_y' : dist y' = dist y := by
        have hl : dist y' = dist (.inl vp) + 1 := by
          simpa [dist] using congrArg SimpleGraph.Walk.length hy'_path
        rw [hp_eq] at hdist_y; omega
      obtain ⟨hy'_out, hy'_val⟩ := hmax_leaf hp₀ hy'B (fun w hw ↦ hdist_y' ▸ hmax w hw)
      obtain ⟨hy'_zero, hy'_ne⟩ := hout_zero hy'_out
      have hq_y' : T.tree.adjDec hadj_vpy' ≠ 1 := fun hq1 ↦
        hno y' ⟨hy'_zero, hy'_ne, hy'_val, vp, hadj_vpy', Or.inl hq1⟩
      have he_y_not : s(.inl vp, y) ∉ (T.tree.uniquePath (.inl T.root) (.inl vp)).edges :=
        fun hm ↦ (hp_eq ▸ hy_not_p)
          ((T.tree.uniquePath (.inl T.root) (.inl vp)).snd_mem_support_of_mem_edges hm)
      have heq_e := T.is_pseudoRoot.2 vp hvp_ne _ _
        (T.tree.graph.mem_edgeSet.mpr hadj_vpy) (T.tree.graph.mem_edgeSet.mpr hadj_vpy')
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) he_y_not he_y'_not
        (by rw [T.tree.incDec_mk hadj_vpy]; exact mt Or.inl hnot_adm)
        (by rwa [T.tree.incDec_mk hadj_vpy'])
      exact (Sym2.eq_iff.mp heq_e).elim (fun h ↦ hy'_y h.2.symm) (fun h ↦ hadj_vpy'.ne h.1)
  have hleaf : ∀ z : V ⊕ A, ¬inSub z → T.tree.valency z = 1 := fun z hz ↦ by
    have hzB : z ∈ B z := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (T.tree.uniquePath (.inl T.root) z).end_mem_support
    obtain ⟨y, hyB, hmax⟩ := Finset.exists_max_image (B z) dist ⟨z, hzB⟩
    exact hmax_eq hz hyB hmax ▸ (hmax_leaf hz hyB hmax).2
  have hpart1 : ∀ z : V ⊕ A, ¬inSub z → T.tree.IsZeroCell z ∧ z ≠ .inl T.root ∧
      T.tree.valency z = 1 ∧ ∃ u : T.SubTreeVert X, ∃ hadj : T.tree.graph.Adj (.inl u.1) z,
        T.tree.adjDec hadj ≠ 1 := fun z hz ↦ by
    have hz_val := hleaf z hz; obtain ⟨hz_zero, hz_ne⟩ := hout_zero hz
    obtain ⟨u₀, hadj_uz⟩ := T.tree.exists_inl_adj_of_valency_eq_one_of_ne_inl hz_val hz_ne
    have hu_in : inSub (.inl u₀) := by
      by_contra hu_out
      have h1 := hleaf (.inl u₀) hu_out; have h2 := hval_adj_gt1 u₀ hadj_uz hz_zero hz_val; omega
    obtain ⟨u | α, hx₀⟩ := hu_in
    · rw [T.subTreePrimeIncl_inl] at hx₀; cases Sum.inl.inj hx₀
      exact ⟨hz_zero, hz_ne, hz_val, u, hadj_uz,
        fun hq1 ↦ hno z ⟨hz_zero, hz_ne, hz_val, u.1, hadj_uz, Or.inl hq1⟩⟩
    · rw [T.subTreePrimeIncl_inr] at hx₀; cases hx₀
  refine ⟨hpart1, fun u z₁ z₂ hadj₁ hadj₂ hz₁ hz₂ ↦ ?_⟩
  obtain ⟨_, _, hv₁, u₁, hadj_u₁, hq₁'⟩ := hpart1 z₁ hz₁
  obtain ⟨_, _, hv₂, u₂, hadj_u₂, hq₂'⟩ := hpart1 z₂ hz₂
  have hq₁ : T.tree.adjDec hadj₁ ≠ 1 := (DecoratedTree.adjDec_congr T.tree
    (unique_neighbor_of_valency_one T.tree hv₁ hadj₁.symm hadj_u₁.symm) rfl hadj₁ hadj_u₁) ▸ hq₁'
  have hq₂ : T.tree.adjDec hadj₂ ≠ 1 := (DecoratedTree.adjDec_congr T.tree
    (unique_neighbor_of_valency_one T.tree hv₂ hadj₂.symm hadj_u₂.symm) rfl hadj₂ hadj_u₂) ▸ hq₂'
  have hu_root : u.1 ≠ T.root := fun hr ↦ hq₁ (by
    have hadj_r : T.tree.graph.Adj (.inl T.root) z₁ := hr ▸ hadj₁
    exact (DecoratedTree.adjDec_congr T.tree (congrArg Sum.inl hr) rfl hadj₁ hadj_r).trans
      ((T.tree.incDec_mk hadj_r).symm.trans
        (T.is_pseudoRoot.1 _ (T.tree.graph.mem_edgeSet.mpr hadj_r) (Sym2.mem_mk_left _ _))))
  have hnot_edge : ∀ {z}, ¬inSub z →
      s(.inl u.1, z) ∉ (T.tree.uniquePath (.inl T.root) (.inl u.1)).edges := fun hz hm ↦
    hz (hinSub_prefix ⟨.inl u, T.subTreePrimeIncl_inl X u⟩
      ((T.tree.uniquePath (.inl T.root) (.inl u.1)).snd_mem_support_of_mem_edges hm))
  have heq_e := T.is_pseudoRoot.2 u.1 hu_root _ _
    (T.tree.graph.mem_edgeSet.mpr hadj₁) (T.tree.graph.mem_edgeSet.mpr hadj₂)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (hnot_edge hz₁) (hnot_edge hz₂)
    (by rwa [T.tree.incDec_mk hadj₁]) (by rwa [T.tree.incDec_mk hadj₂])
  exact (Sym2.eq_iff.mp heq_e).elim (·.2) (fun h ↦ (hadj₂.ne h.1).elim)

private theorem subTree_added_mult_eq_leaf_mult {V A : Type u} [Fintype V] [Fintype A]
    (T : PseudoRootedTree V A) (h_ne : T.tree.nonZeroArrows.Nonempty)
    (w : { v : T.SubTreeVert T.tree.nonZeroArrows // T.subTreeCoeff T.tree.nonZeroArrows v ≠ 1 })
    {z : V ⊕ A} (hadj_z : T.tree.graph.Adj (.inl w.1.1) z) (hz_val : T.tree.valency z = 1)
    (hz_zero : T.tree.IsZeroCell z)
    (hz_out : z ∉ Set.range (T.subTreePrimeIncl T.tree.nonZeroArrows))
    (hz_uniq : ∀ z', T.tree.graph.Adj (.inl w.1.1) z' →
      z' ∉ Set.range (T.subTreePrimeIncl T.tree.nonZeroArrows) → z' = z) :
    (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree.mult (.inr (.inr w)) =
      T.tree.mult z := by
  classical
  let X := T.tree.nonZeroArrows; let S := (T.subTree X (Finset.Subset.refl _) h_ne).tree
  have hw_zero : S.IsZeroCell (.inr (.inr w)) :=
    S.isZeroCell_inr.mpr (S.mem_zeroArrows.mpr (T.subTree_f_inr X (Finset.Subset.refl _) h_ne w))
  rw [S.mult_eq_sum_nonZeroArrows hw_zero, T.tree.mult_eq_sum_nonZeroArrows hz_zero]; symm
  refine Finset.sum_bij
    (fun α _ ↦ ⟨.inl α, T.inl_mem_nonZeroArrows_subTree X (Finset.Subset.refl _) h_ne α⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ heq ↦ Sum.inl.inj (congrArg Subtype.val heq))
    (fun a _ ↦ let ⟨α, hα⟩ :=
      (T.mem_nonZeroArrows_subTree_iff X (Finset.Subset.refl _) h_ne a.1).mp a.2
      ⟨α, Finset.mem_attach _ _, Subtype.ext hα.symm⟩) (fun α _ ↦ ?_)
  symm; have hne_T : z ≠ .inr α.1 := T.tree.ne_inr_of_isZeroCell_of_mem_nonZeroArrows hz_zero α.2
  rw [S.xVal_eq_f_mul_prod_support, T.tree.xVal_eq_f_mul_prod_support, T.subTree_f_inl]; congr 1
  let p_S := S.uniquePath (.inl w.1) (.inr (.inl α))
  let p_T := T.tree.uniquePath (.inl w.1.1) (.inr α.1)
  let q_S := S.uniquePath (.inr (.inr w)) (.inr (.inl α)); let q_T := T.tree.uniquePath z (.inr α.1)
  have hadj_S : S.graph.Adj (.inl w.1) (.inr (.inr w)) :=
    ((T.subTree_adj_added_iff X (Finset.Subset.refl _) h_ne w (.inl w.1)).mpr rfl).symm
  have hp_S_supp : p_S.support =
      ((T.subTreePrime X (Finset.Subset.refl _) h_ne).uniquePath (.inl w.1) (.inr α)).support.map
        (T.subTreeOldIncl X) :=
    T.support_subTree_uniquePath_old X (Finset.Subset.refl _) h_ne (.inl w.1) (.inr α)
  have hp_T_supp : p_T.support =
      ((T.subTreePrime X (Finset.Subset.refl _) h_ne).uniquePath (.inl w.1) (.inr α)).support.map
        (T.subTreePrimeIncl X) := by
    have h :=
      T.support_subTreePrimeIncl_uniquePath X (Finset.Subset.refl _) h_ne (.inl w.1) (.inr α)
    rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr] at h
  have hw_not_pS : Sum.inr (Sum.inr w) ∉ p_S.support := by
    rw [hp_S_supp, List.mem_map]; rintro ⟨y₀, _, hy₀⟩; cases y₀ <;> cases hy₀
  have hz_not_pT : z ∉ p_T.support := by
    rw [hp_T_supp, List.mem_map]; rintro ⟨y₀, _, hy₀⟩; exact hz_out ⟨y₀, hy₀⟩
  have hq_S : q_S = .cons hadj_S.symm p_S :=
    S.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hadj_S.symm p_S).mpr
      ⟨S.uniquePath_isPath _ _, hw_not_pS⟩)
  have hq_T : q_T = .cons hadj_z.symm p_T :=
    T.tree.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hadj_z.symm p_T).mpr
      ⟨T.tree.uniquePath_isPath _ _, hz_not_pT⟩)
  let UP := (Set.toFinite { u₀ : T.SubTreeVert X ⊕ { β : A // β ∈ X } |
    u₀ ∈ ((T.subTreePrime X (Finset.Subset.refl _) h_ne).uniquePath
      (.inl w.1) (.inr α)).support }).toFinset
  let Sq_S := (Set.toFinite { u | u ∈ q_S.support }).toFinset
  let Sq_T := (Set.toFinite { u | u ∈ q_T.support }).toFinset
  have hw_mem : Sum.inr (Sum.inr w) ∈ Sq_S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact q_S.start_mem_support
  have hz_mem : z ∈ Sq_T := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact q_T.start_mem_support
  change (∏ u ∈ Sq_S, S.pathBigQ q_S u) = ∏ u ∈ Sq_T, T.tree.pathBigQ q_T u
  rw [← Finset.mul_prod_erase Sq_S (fun u ↦ S.pathBigQ q_S u) hw_mem,
    pathBigQ_uniquePath_start_of_valency_one S (by simp) (S.valency_inr (.inr w)), one_mul,
    ← Finset.mul_prod_erase Sq_T (fun u ↦ T.tree.pathBigQ q_T u) hz_mem,
    pathBigQ_uniquePath_start_of_valency_one T.tree hne_T hz_val, one_mul]
  have herase_S : Sq_S.erase (.inr (.inr w)) = UP.image (T.subTreeOldIncl X) := by
    ext u; simp only [Sq_S, UP, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_image, hq_S, SimpleGraph.Walk.support_cons, List.mem_cons, hp_S_supp, List.mem_map]
    exact ⟨fun ⟨hne, hm⟩ ↦ hm.resolve_left hne,
      fun ⟨u₀, hu₀, heq⟩ ↦ ⟨heq ▸ by cases u₀ <;> simp, Or.inr ⟨u₀, hu₀, heq⟩⟩⟩
  have herase_T : Sq_T.erase z = UP.image (T.subTreePrimeIncl X) := by
    ext u; simp only [Sq_T, UP, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_image, hq_T, SimpleGraph.Walk.support_cons, List.mem_cons, hp_T_supp, List.mem_map]
    exact ⟨fun ⟨hne, hm⟩ ↦ hm.resolve_left hne,
      fun ⟨u₀, hu₀, heq⟩ ↦ ⟨fun h ↦ hz_out ⟨u₀, heq.trans h⟩, Or.inr ⟨u₀, hu₀, heq⟩⟩⟩
  rw [herase_S, herase_T, Finset.prod_image (fun _ _ _ _ h ↦ T.subTreeOldIncl_injective X h),
    Finset.prod_image (fun _ _ _ _ h ↦ T.subTreePrimeIncl_injective X h)]
  refine Finset.prod_congr rfl fun u₀ _ ↦ ?_
  by_cases hu₀ : u₀ = .inl w.1
  · subst hu₀
    rw [T.subTreeOldIncl_inl, T.subTreePrimeIncl_inl, S.pathBigQ_eq_prod_neighbors,
      T.tree.pathBigQ_eq_prod_neighbors]
    let US := (Set.toFinite { y : { y // S.graph.Adj (.inl w.1) y } |
      s(.inl w.1, y.1) ∉ q_S.edges }).toFinset
    let UT := (Set.toFinite { y : { y : V ⊕ A // T.tree.graph.Adj (.inl w.1.1) y } |
      s(.inl w.1.1, y.1) ∉ q_T.edges }).toFinset
    have hold_US : ∀ y ∈ US, ∃ y₀, T.subTreeOldIncl X y₀ = y.1 := fun y hy ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy
      rcases T.subTree_cell_old_or_added X y.1 with h | ⟨w', hw'⟩
      · exact h
      · have hww' : w' = w := Subtype.ext (Sum.inl.inj
          ((T.subTree_adj_added_iff X _ h_ne w' (.inl w.1)).mp (hw' ▸ y.2).symm)).symm
        exact (hy (by rw [hw', hww', hq_S, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
                      exact List.mem_cons_self)).elim
    have hin_UT : ∀ y ∈ UT, y.1 ∈ Set.range (T.subTreePrimeIncl X) := fun y hy ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy; by_contra hnot
      exact hy (by rw [hz_uniq y.1 y.2 hnot, hq_T, SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
                   exact List.mem_cons_self)
    have hpS_iff : ∀ y₀ (hy₀ : S.graph.Adj (.inl w.1) (T.subTreeOldIncl X y₀)),
        s(.inl w.1, T.subTreeOldIncl X y₀) ∈ q_S.edges ↔
          y₀ ∈ ((T.subTreePrime X (Finset.Subset.refl _) h_ne).uniquePath
            (.inl w.1) (.inr α)).support := fun y₀ hy₀ ↦ by
      rw [hq_S, SimpleGraph.Walk.edges_cons, List.mem_cons, or_iff_right (by cases y₀ <;> simp),
        adj_start_edge_mem_iff_mem_support S hy₀, hp_S_supp,
        List.mem_map_of_injective (T.subTreeOldIncl_injective X)]
    have hpT_iff : ∀ y₀ (hy₀ : T.tree.graph.Adj (.inl w.1.1) (T.subTreePrimeIncl X y₀)),
        s(.inl w.1.1, T.subTreePrimeIncl X y₀) ∈ q_T.edges ↔
          y₀ ∈ ((T.subTreePrime X (Finset.Subset.refl _) h_ne).uniquePath
            (.inl w.1) (.inr α)).support := fun y₀ hy₀ ↦ by
      have hne_edge : s(.inl w.1.1, T.subTreePrimeIncl X y₀) ≠ s(z, .inl w.1.1) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hadj_z.ne h.1) (fun h ↦ hz_out ⟨y₀, h.2⟩)
      rw [hq_T, SimpleGraph.Walk.edges_cons, List.mem_cons, or_iff_right hne_edge,
        adj_start_edge_mem_iff_mem_support T.tree hy₀, hp_T_supp,
        List.mem_map_of_injective (T.subTreePrimeIncl_injective X)]
    have hadj_old_w : ∀ y₀, S.graph.Adj (.inl w.1) (T.subTreeOldIncl X y₀) ↔
        T.tree.graph.Adj (.inl w.1.1) (T.subTreePrimeIncl X y₀) := fun y₀ ↦
      (T.subTreePrimeIncl_inl X w.1) ▸ T.subTree_adj_old_iff X _ h_ne (.inl w.1) y₀
    change (∏ y ∈ US, S.adjDec y.2) = ∏ y ∈ UT, T.tree.adjDec y.2
    refine Finset.prod_bij
      (fun y hy ↦ ⟨T.subTreePrimeIncl X (hold_US y hy).choose,
        (hadj_old_w _).mp ((hold_US y hy).choose_spec.symm ▸ y.2)⟩)
      (fun y hy ↦ by
        have hy_mem := hy; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy_mem ⊢
        have hadj_y := (hold_US y hy).choose_spec.symm ▸ y.2
        exact mt (hpT_iff (hold_US y hy).choose ((hadj_old_w _).mp hadj_y)).mp
          (mt (hpS_iff (hold_US y hy).choose hadj_y).mpr
            ((hold_US y hy).choose_spec.symm ▸ hy_mem)))
      (fun y₁ hy₁ y₂ hy₂ heq ↦ Subtype.ext <| by
        rw [← (hold_US y₁ hy₁).choose_spec, ← (hold_US y₂ hy₂).choose_spec,
          T.subTreePrimeIncl_injective X (congrArg Subtype.val heq)])
      (fun y hy ↦ by
        obtain ⟨y₀, hy₀⟩ := hin_UT y hy; have hadj_y₀ := (hadj_old_w y₀).mpr (hy₀ ▸ y.2)
        have hy_mem := hy; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy_mem
        have hyS : (⟨T.subTreeOldIncl X y₀, hadj_y₀⟩ : { a // S.graph.Adj (.inl w.1) a }) ∈ US := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact mt (hpS_iff y₀ hadj_y₀).mp (mt (hpT_iff y₀ (hy₀ ▸ y.2)).mpr (hy₀ ▸ hy_mem))
        refine ⟨⟨T.subTreeOldIncl X y₀, hadj_y₀⟩, hyS, Subtype.ext ?_⟩
        dsimp only; rw [T.subTreeOldIncl_injective X (hold_US _ hyS).choose_spec, hy₀])
      (fun y hy ↦ by
        have hadj_y₀ : S.graph.Adj (T.subTreeOldIncl X (.inl w.1))
            (T.subTreeOldIncl X (hold_US y hy).choose) := (hold_US y hy).choose_spec.symm ▸ y.2
        have hadj_T := (T.subTree_adj_old_iff X _ h_ne (.inl w.1) _).mp hadj_y₀
        exact (DecoratedTree.adjDec_congr S rfl (hold_US y hy).choose_spec.symm y.2 hadj_y₀).trans
          ((T.subTree_adjDec_old X (Finset.Subset.refl _) h_ne hadj_y₀).trans
            (DecoratedTree.adjDec_congr T.tree (T.subTreePrimeIncl_inl X w.1) rfl hadj_T _)))
  · rw [hq_S, pathBigQ_cons_of_ne S hadj_S.symm p_S (by cases u₀ <;> simp)
      (fun hm2 ↦ hu₀ (T.subTreeOldIncl_injective X hm2)),
      hq_T, pathBigQ_cons_of_ne T.tree hadj_z.symm p_T (fun hm1 ↦ hz_out ⟨u₀, hm1⟩)
        (fun hm2 ↦ hu₀ (T.subTreePrimeIncl_injective X
          ((T.subTreePrimeIncl_inl X w.1).symm ▸ hm2)))]
    have hQ := T.pathBigQ_subTree X (Finset.Subset.refl _) h_ne (.inl w.1) (.inr α) u₀
    rwa [T.subTreePrimeIncl_inl, T.subTreePrimeIncl_inr] at hQ

private theorem M_subTree_nonZeroArrows_of_no_admissibleLeaf {V A : Type u}
    [Fintype V] [Fintype A] (T : PseudoRootedTree V A) (h_ne : T.tree.nonZeroArrows.Nonempty)
    (hno : ∀ w, ¬IsAdmissibleLeaf T w) :
    (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree.M = T.tree.M := by
  classical
  let X := T.tree.nonZeroArrows; let S := (T.subTree X (Finset.Subset.refl _) h_ne).tree
  obtain ⟨hout_prop, hout_uniq⟩ := out_subTree_leaf_and_parent T h_ne hno
  have hcoeff_iff : ∀ u : T.SubTreeVert X, T.subTreeCoeff X u ≠ 1 ↔
      ∃ z : V ⊕ A, T.tree.graph.Adj (.inl u.1) z ∧ z ∉ Set.range (T.subTreePrimeIncl X) := by
    intro u; rw [T.subTreeCoeff_eq_prod_neighbors]
    let U := (Set.toFinite { z : { z : V ⊕ A // T.tree.graph.Adj (.inl u.1) z } |
      ¬∃ α ∈ X, z.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support }).toFinset
    refine ⟨fun hne1 ↦ ?_, fun ⟨z, hadj, hz_out⟩ ↦ ?_⟩
    · by_contra! hall; refine hne1 (Finset.prod_eq_one fun z hz ↦ ?_)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← T.mem_range_subTreePrimeIncl_iff] at hz
      exact (hz (hall z.1 z.2)).elim
    · obtain ⟨_, _, hz_val, u', hadj', hq'⟩ := hout_prop z hz_out
      have hq : T.tree.adjDec hadj ≠ 1 := (DecoratedTree.adjDec_congr T.tree
        (unique_neighbor_of_valency_one T.tree hz_val hadj.symm hadj'.symm) rfl hadj hadj') ▸ hq'
      have hU_eq : U = {⟨z, hadj⟩} := by
        ext y; simp only [U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
          ← T.mem_range_subTreePrimeIncl_iff]
        exact ⟨fun hy ↦ Subtype.ext (hout_uniq u y.1 z y.2 hadj hy hz_out), fun hy ↦ hy ▸ hz_out⟩
      change (∏ y ∈ U, T.tree.adjDec y.2) ≠ 1; rw [hU_eq, Finset.prod_singleton]; exact hq
  let zw : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 } → V ⊕ A :=
    fun w ↦ ((hcoeff_iff w.1).mp w.2).choose
  have hzw_adj : ∀ w, T.tree.graph.Adj (.inl w.1.1) (zw w) :=
    fun w ↦ ((hcoeff_iff w.1).mp w.2).choose_spec.1
  have hzw_out : ∀ w, zw w ∉ Set.range (T.subTreePrimeIncl X) :=
    fun w ↦ ((hcoeff_iff w.1).mp w.2).choose_spec.2
  let Φ : T.SubTreeVert X ⊕
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) → V ⊕ A
    | .inl v => .inl v.1 | .inr (.inl α) => .inr α.1 | .inr (.inr w) => zw w
  have hΦ_old : ∀ x₀, Φ (T.subTreeOldIncl X x₀) = T.subTreePrimeIncl X x₀ := by
    rintro (v | α) <;>
      [exact (T.subTreePrimeIncl_inl X v).symm; exact (T.subTreePrimeIncl_inr X α).symm]
  have hΦ_inj : Function.Injective Φ := fun a b hab ↦ by
    rcases T.subTree_cell_old_or_added X a with ⟨x₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
      rcases T.subTree_cell_old_or_added X b with ⟨y₀, rfl⟩ | ⟨w₂, rfl⟩
    · rw [hΦ_old, hΦ_old] at hab
      exact congrArg (T.subTreeOldIncl X) (T.subTreePrimeIncl_injective X hab)
    · rw [hΦ_old] at hab; exact (hzw_out w₂ ⟨x₀, hab⟩).elim
    · rw [hΦ_old] at hab; exact (hzw_out w₁ ⟨y₀, hab.symm⟩).elim
    · dsimp only [Φ] at hab
      have hw_eq := unique_neighbor_of_valency_one T.tree
        (hout_prop (zw w₁) (hzw_out w₁)).2.2.1 (hzw_adj w₁).symm (hab ▸ (hzw_adj w₂).symm)
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext (Sum.inl.inj hw_eq)))
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    by_cases hz : z ∈ Set.range (T.subTreePrimeIncl X)
    · obtain ⟨x₀, rfl⟩ := hz; exact ⟨T.subTreeOldIncl X x₀, hΦ_old x₀⟩
    · obtain ⟨_, _, _, u, hadj_uz, _⟩ := hout_prop z hz
      let w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 } :=
        ⟨u, (hcoeff_iff u).mpr ⟨z, hadj_uz, hz⟩⟩
      exact ⟨.inr (.inr w), hout_uniq u (zw w) z (hzw_adj w) hadj_uz (hzw_out w) hz⟩
  have hnot_zero_inl : ∀ α : { β : A // β ∈ X }, ¬S.IsZeroCell (.inr (.inl α)) := fun α hx ↦
    T.tree.mem_nonZeroArrows.mp α.2 ((T.subTree_f_inl X (Finset.Subset.refl _) h_ne α).symm.trans
      (S.mem_zeroArrows.mp (S.isZeroCell_inr.mp hx)))
  have hval_inl : ∀ u : T.SubTreeVert X, S.valency (.inl u) = T.tree.valency (.inl u.1) := by
    intro u; rw [S.valency_eq_ncard_neighborSet, T.tree.valency_eq_ncard_neighborSet]
    refine Set.ncard_congr (fun y _ ↦ Φ y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ hΦ_inj h)
      (fun z hz ↦ ?_)
    · rcases T.subTree_cell_old_or_added X y with ⟨y₀, rfl⟩ | ⟨w, rfl⟩
      · rw [hΦ_old, SimpleGraph.mem_neighborSet, ← T.subTreePrimeIncl_inl X u]
        exact (T.subTree_adj_old_iff X _ h_ne (.inl u) y₀).mp hy
      · exact (Sum.inl.inj ((T.subTree_adj_added_right_iff X _ h_ne (.inl u) w).mp hy)) ▸ hzw_adj w
    · obtain ⟨y, rfl⟩ := hΦ_surj z; refine ⟨y, ?_, rfl⟩
      rcases T.subTree_cell_old_or_added X y with ⟨y₀, rfl⟩ | ⟨w, rfl⟩
      · rw [hΦ_old, SimpleGraph.mem_neighborSet, ← T.subTreePrimeIncl_inl X u] at hz
        exact (T.subTree_adj_old_iff X _ h_ne (.inl u) y₀).mpr hz
      · have huw : u = w.1 := Subtype.ext (Sum.inl.inj (unique_neighbor_of_valency_one T.tree
          (hout_prop (zw w) (hzw_out w)).2.2.1 hz.symm (hzw_adj w).symm))
        exact (T.subTree_adj_added_right_iff X _ h_ne (.inl u) w).mpr (congrArg Sum.inl huw)
  rw [S.M_def, T.tree.M_def]; congr 1
  refine Finset.sum_bij (fun x _ ↦ Φ x)
    (fun x hx ↦ by
      rw [S.mem_zeroCells] at hx; rw [T.tree.mem_zeroCells]
      rcases x with u | (α | w)
      · exact T.tree.isZeroCell_inl u.1
      · exact (hnot_zero_inl α hx).elim
      · exact (hout_prop (zw w) (hzw_out w)).1)
    (fun _ _ _ _ h ↦ hΦ_inj h)
    (fun z hz ↦ by
      rw [T.tree.mem_zeroCells] at hz; obtain ⟨x, rfl⟩ := hΦ_surj z
      refine ⟨x, S.mem_zeroCells.mpr ?_, rfl⟩; rcases x with u | (α | w)
      · exact S.isZeroCell_inl u
      · exact (T.tree.mem_nonZeroArrows.mp α.2
          (T.tree.mem_zeroArrows.mp (T.tree.isZeroCell_inr.mp hz))).elim
      · exact S.isZeroCell_inr.mpr (S.mem_zeroArrows.mpr (T.subTree_f_inr X _ h_ne w)))
    (fun x hx ↦ by
      rw [S.mem_zeroCells] at hx; rcases x with u | (α | w)
      · rw [T.mult_subTree_nonZeroArrows_inl h_ne u, hval_inl u]
      · exact (hnot_zero_inl α hx).elim
      · obtain ⟨hz_zero, _, hz_val, _⟩ := hout_prop (zw w) (hzw_out w)
        have hmult := subTree_added_mult_eq_leaf_mult T h_ne w (hzw_adj w) hz_val hz_zero
          (hzw_out w) (fun z' hz'_adj hz'_out ↦
            hout_uniq w.1 z' (zw w) hz'_adj (hzw_adj w) hz'_out (hzw_out w))
        change S.mult (.inr (.inr w)) * ((S.valency (.inr (.inr w)) : ℤ) - 2) =
          T.tree.mult (zw w) * ((T.tree.valency (zw w) : ℤ) - 2)
        rw [hmult, S.valency_inr (.inr w), hz_val])

private theorem M_subTree_nonZeroArrows_aux (n : ℕ) :
    ∀ (V A : Type u) [Fintype V] [Fintype A] (T : PseudoRootedTree V A)
      (h_ne : T.tree.nonZeroArrows.Nonempty),
      Fintype.card V + Fintype.card A = n →
      (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree.M = T.tree.M := by
  refine Nat.strongRecOn n fun m ih V A _ _ T h_ne hm ↦ ?_; classical
  by_cases hadm : ∃ w, IsAdmissibleLeaf T w
  · obtain ⟨t | α, hw_zero, hw_ne, hw_val, vw, hadj, hcond⟩ := hadm
    · have ht_root : t ≠ T.root := fun h ↦ hw_ne (congrArg Sum.inl h)
      let T' := T.deletePendingVertexGeneral hadj hw_val ht_root
      have hX_eq : T.tree.nonZeroArrows = T'.tree.nonZeroArrows := by
        ext β; simp [T', DecoratedTree.mem_nonZeroArrows]
      have h_ne' : T'.tree.nonZeroArrows.Nonempty := hX_eq ▸ h_ne
      have hlt : Fintype.card { u : V // u ≠ t } + Fintype.card A < m :=
        have hc : Fintype.card { u : V // u ≠ t } < Fintype.card V :=
          Fintype.card_subtype_lt (x := t) (by simp)
        by omega
      exact ((T.M_deletePendingVertexGeneral_subTree hadj hw_val ht_root _
        (Finset.Subset.refl _) h_ne hcond).symm.trans
        (T'.subTree_congr_iso _ h_ne (Finset.Subset.refl _) h_ne' hX_eq).toTreeIso.M_eq.symm).trans
        ((ih _ hlt _ _ T' h_ne' rfl).trans
          (M_deletePendingVertexGeneral_of_cond T.tree hadj hw_val hcond))
    · have hα_zero : α ∈ T.tree.zeroArrows := T.tree.isZeroCell_inr.mp hw_zero
      have hα_not : α ∉ T.tree.nonZeroArrows := by simp [T.tree.mem_zeroArrows.mp hα_zero]
      let T' := T.deleteDeadEndGeneral hadj
      have hX_eq : T.tree.nonZeroArrows.subtype (· ≠ α) = T'.tree.nonZeroArrows := by
        ext ⟨β, hβ⟩; simp [T', DecoratedTree.mem_nonZeroArrows]
      have h_ne' : T'.tree.nonZeroArrows.Nonempty := hX_eq ▸ nonempty_subtype_of_notMem h_ne hα_not
      have hlt : Fintype.card V + Fintype.card { β : A // β ≠ α } < m :=
        have hc : Fintype.card { β : A // β ≠ α } < Fintype.card A :=
          Fintype.card_subtype_lt (x := α) (by simp)
        by omega
      exact ((T.M_deleteDeadEndGeneral_subTree hadj _ (Finset.Subset.refl _) h_ne
        hα_not hcond).symm.trans
        (T'.subTree_congr_iso _ _ (Finset.Subset.refl _) h_ne' hX_eq).toTreeIso.M_eq.symm).trans
        ((ih _ hlt _ _ T' h_ne' rfl).trans
          (M_deleteDeadEndGeneral_of_cond T.tree hα_zero hadj hcond))
  · exact M_subTree_nonZeroArrows_of_no_admissibleLeaf T h_ne fun w hw ↦ hadm ⟨w, hw⟩

/-- For any pseudo-rooted tree `T` with $\mathcal{A} \setminus \mathcal{A}_0 \neq \varnothing$,
passing to $\mathcal{T}_{\mathcal{A} \setminus \mathcal{A}_0}$ preserves the global multiplicity
$M(\mathcal{T})$. -/
@[simp] theorem M_subTree_nonZeroArrows {V A : Type u} [Fintype V] [Fintype A]
    (T : PseudoRootedTree V A) (h_ne : T.tree.nonZeroArrows.Nonempty) :
    (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree.M = T.tree.M :=
  M_subTree_nonZeroArrows_aux (Fintype.card V + Fintype.card A) V A T h_ne rfl

/-- When $\mathcal{A} \setminus \mathcal{A}_0 = \{\alpha\}$, the single-arrow subtree
$\mathcal{T}_\alpha$ satisfies $M(\mathcal{T}_\alpha) = M(\mathcal{T})$. -/
theorem M_arrowSubTree_of_nonZeroArrows_eq_singleton {V A : Type u} [Fintype V] [Fintype A]
    (T : PseudoRootedTree V A) {α : A} (hX : T.tree.nonZeroArrows = {α}) :
    (T.arrowSubTree (hX ▸ Finset.mem_singleton_self α)).tree.M = T.tree.M := by
  let hα : α ∈ T.tree.nonZeroArrows := hX ▸ Finset.mem_singleton_self α
  rw [T.arrowSubTree_def hα]
  exact (T.subTree_congr_iso _ _ (Finset.Subset.refl _) ⟨α, hα⟩ hX.symm).toTreeIso.M_eq.symm.trans
    (T.M_subTree_nonZeroArrows ⟨α, hα⟩)

end PseudoRootedTree

end NonZeroArrowsMultiplicity

end Papers.arxiv_2409_11559
