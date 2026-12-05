module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10847.QuasiFiniteBlueprints

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Sparse Saturation Classification for Quasi-Finite Families (Part 1)

This module proves subtree-attachment residue propagation for `ℱ`-saturated blueprints and
establishes Part 1 of the sparse saturation classification for quasi-finite families under
standard Lean axioms (`quasi_finite_family_blueprint_residues_asymptotics`,
`quasi_finite_family_asymptotics_part_one`).

## Main declarations

- `Papers.arxiv_2401_10847.mem_blueprintResidues_add_subtree`: residue-class propagation for
  `ℱ`-saturated blueprints via attachment subtrees.
- `Papers.arxiv_2401_10847.quasi_finite_family_blueprint_residues_asymptotics`: exact asymptotic
  characterization of `familySat n ℱ` in terms of `blueprintResidues ℱ r`.
- `Papers.arxiv_2401_10847.quasi_finite_family_asymptotics_part_one`: existential form of the
  sparse saturation classification for quasi-finite families.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Theorem `\label{quasfinfam}`
  part 1:
  - Claim 3 (lines 1110–1116): `mem_blueprintResidues_add_subtree`.
  - Theorem `\label{quasfinfam}`, part 1 (lines 181–197, 1086–1169):
    `quasi_finite_family_blueprint_residues_asymptotics`,
    `quasi_finite_family_asymptotics_part_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

section GraphHelpers

private def isoSumInduceCompl {V : Type*} (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)]
    (hsep : ∀ {u v : V}, u ∈ S → v ∉ S → ¬ G.Adj u v) :
    G ≃g (G.induce S) ⊕g (G.induce Sᶜ) where
  toEquiv := (Equiv.Set.sumCompl S).symm
  map_rel_iff' := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [Equiv.Set.sumCompl_symm_apply_of_mem ha, Equiv.Set.sumCompl_symm_apply_of_mem hb]
    · simp only [Equiv.Set.sumCompl_symm_apply_of_mem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb, sum_adj, false_iff]
      exact hsep ha hb
    · simp only [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_mem hb, sum_adj, false_iff]
      exact fun h ↦ hsep hb ha h.symm
    · simp [Equiv.Set.sumCompl_symm_apply_of_notMem ha,
        Equiv.Set.sumCompl_symm_apply_of_notMem hb]

private lemma ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h1 : (G ⊕g H).edgeSet.ncard = Nat.card (G ⊕g H).edgeSet := (Nat.card_coe_set_eq _).symm
  have h2 : G.edgeSet.ncard = Nat.card G.edgeSet := (Nat.card_coe_set_eq _).symm
  have h3 : H.edgeSet.ncard = Nat.card H.edgeSet := (Nat.card_coe_set_eq _).symm
  rw [h1, h2, h3, Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]

private lemma ncard_edgeSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard :=
  Set.ncard_congr' e.mapEdgeSet

end GraphHelpers

/-! ### Subtree Attachment Propagation of Blueprint Residues -/

section SubtreePropagation

/-- Given an `ℱ`-saturated blueprint `(H, T)` and an attachment subtree `S` of `T`, there exists
a new `ℱ`-saturated blueprint `(H', T)` using the *same* tree `T` with
`|H'| ≡ |H| + |S| (mod r)`. -/
private lemma exists_blueprint_add_subtree
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : IsQuasiFiniteFamily ℱ)
    {m r : ℕ} {H : SimpleGraph (Fin m)} {T : SimpleGraph (Fin r)}
    (hbp : IsFamilySaturatedBlueprint ℱ H T)
    {S : Set (Fin r)}
    (hattach : ∀ (v : S) (w : Fin r), ∃ k : ℕ,
      ∃ f : T.Copy (attachCopies (T.induce S) T v w k), Sum.inl v ∈ Set.range f) :
    ∃ (m' : ℕ) (H' : SimpleGraph (Fin m')),
      IsFamilySaturatedBlueprint ℱ H' T ∧
      (m' : ZMod r) = ((m + Nat.card S : ℕ) : ZMod r) := by
  classical
  have hT : T.IsTree := hbp.isTree
  obtain ⟨C_T, hCT2, _, hstab⟩ := exists_threshold_isFamilySaturatedBlueprint hℱ hT
  have hsat_ge : ∀ k ≥ C_T, IsFamilySaturated ℱ (H ⊕g replicateGraph k T) :=
    isFamilySaturated_of_blueprint_ge (hstab m H) hbp
  -- Pick `k_{v, w}` and the corresponding copy for each `(v : S, w : Fin r)`.
  choose kvw fvw hfvw using hattach
  let Ksum : ℕ := ∑ v : S, ∑ w : Fin r, kvw v w
  let k : ℕ := C_T + Ksum
  -- Base graph `G₀ = (H ⊕g replicateGraph k T) ⊕g T.induce S`.
  let G₀ : SimpleGraph ((Fin m ⊕ Fin k × Fin r) ⊕ S) :=
    (H ⊕g replicateGraph k T) ⊕g T.induce S
  -- `G₀` embeds into `H ⊕g replicateGraph (k + 1) T`, which is `ℱ`-free since `k + 1 ≥ C_T`.
  have hG₀_free : FamilyFree ℱ G₀ := by
    have hfree_k1 : FamilyFree ℱ (H ⊕g replicateGraph (k + 1) T) :=
      (hsat_ge (k + 1) (by omega)).familyFree
    let embFun : (Fin m ⊕ Fin k × Fin r) ⊕ S → Fin m ⊕ Fin (k + 1) × Fin r := fun
      | Sum.inl (Sum.inl u) => Sum.inl u
      | Sum.inl (Sum.inr (i, w)) => Sum.inr (i.castSucc, w)
      | Sum.inr v => Sum.inr (Fin.last k, v.1)
    have embInj : Function.Injective embFun := by
      rintro ((u₁ | ⟨i₁, w₁⟩) | v₁) ((u₂ | ⟨i₂, w₂⟩) | v₂) hEq
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj hEq)
      · exact absurd hEq Sum.inl_ne_inr
      · exact absurd hEq Sum.inl_ne_inr
      · exact absurd hEq Sum.inr_ne_inl
      · have hp := Prod.mk.inj (Sum.inr.inj hEq)
        exact congrArg (fun p ↦ Sum.inl (Sum.inr p))
          (Prod.ext (Fin.castSucc_injective k hp.1) hp.2)
      · have hp := Prod.mk.inj (Sum.inr.inj hEq)
        exact absurd hp.1 (Fin.castSucc_ne_last i₁)
      · exact absurd hEq Sum.inr_ne_inl
      · have hp := Prod.mk.inj (Sum.inr.inj hEq)
        exact absurd hp.1.symm (Fin.castSucc_ne_last i₂)
      · have hp := Prod.mk.inj (Sum.inr.inj hEq)
        exact congrArg Sum.inr (Subtype.ext hp.2)
    let emb : G₀ ↪g (H ⊕g replicateGraph (k + 1) T) :=
      ⟨⟨embFun, embInj⟩, by
        rintro ((u₁ | ⟨i₁, w₁⟩) | v₁) ((u₂ | ⟨i₂, w₂⟩) | v₂) <;>
          simp only [Function.Embedding.coeFn_mk, embFun]
        · simp [G₀]
        · simp [G₀]
        · simp [G₀]
        · simp [G₀]
        · simp [G₀]
        · simp [G₀, Fin.castSucc_ne_last]
        · simp [G₀]
        · simp [G₀, Ne.symm (Fin.castSucc_ne_last _)]
        · simp [G₀]⟩
    exact emb.isContained.familyFree_of_familyFree hfree_k1
  -- Extend `G₀` greedily to an `ℱ`-saturated graph `G ≥ G₀`.
  obtain ⟨G, hG₀G, hGsat⟩ := exists_isFamilySaturated_ge hG₀_free
  -- Since `H ⊕g replicateGraph k T` is `ℱ`-saturated, no new edges are added inside `Sum.inl`.
  have hG_inl_eq : ∀ {a b : Fin m ⊕ Fin k × Fin r},
      G.Adj (Sum.inl a) (Sum.inl b) ↔ (H ⊕g replicateGraph k T).Adj a b := by
    intro a b
    constructor
    · intro hadj
      by_contra hnot
      have hne : a ≠ b := fun h ↦ G.loopless.irrefl (Sum.inl a) (h ▸ hadj)
      have hnf := (hsat_ge k (by omega)).not_familyFree_sup_edge hne hnot
      have hle : ((H ⊕g replicateGraph k T) ⊔ SimpleGraph.edge a b) ⊑ G := by
        refine ⟨⟨⟨Sum.inl, fun {x y} hxy ↦ ?_⟩, Sum.inl_injective⟩⟩
        rcases hxy with hbase | hedge
        · exact hG₀G (by simpa [G₀] using hbase)
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
      exact hnf (hle.familyFree_of_familyFree hGsat.familyFree)
    · intro hbase
      exact hG₀G (by simpa [G₀] using hbase)
  -- For each `v : S` and `w : Fin r`, at most `kvw v w` copies `i : Fin k` satisfy `G.Adj (inr v)
  -- (inl (inr (i, w)))`.
  have hdeg_le : ∀ (v : S) (w : Fin r),
      (Finset.univ.filter fun i : Fin k ↦ G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))).card ≤
        kvw v w := by
    intro v w
    by_contra hgt
    push Not at hgt
    let N : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))
    have hNcard : kvw v w + 1 ≤ N.card := hgt
    let eN : Fin N.card ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let idxAtt : Fin (kvw v w) ↪ Fin k :=
      ⟨fun j ↦ (eN ⟨j.1, by omega⟩).1, fun a b h ↦ by
        have h' : eN ⟨a.1, by omega⟩ = eN ⟨b.1, by omega⟩ := Subtype.ext h
        have hval := congrArg Fin.val (eN.injective h')
        dsimp at hval
        exact Fin.ext hval⟩
    let iStar : Fin k := (eN ⟨kvw v w, by omega⟩).1
    have hiStar_mem : iStar ∈ N := (eN ⟨kvw v w, by omega⟩).2
    have hidxAtt_mem : ∀ j : Fin (kvw v w), idxAtt j ∈ N := fun j ↦ (eN ⟨j.1, by omega⟩).2
    have hiStar_ne : ∀ j : Fin (kvw v w), idxAtt j ≠ iStar := fun j h ↦ by
      have h' : eN ⟨j.1, by omega⟩ = eN ⟨kvw v w, by omega⟩ := Subtype.ext h
      have hval := congrArg Fin.val (eN.injective h')
      dsimp at hval; omega
    let usedSet : Finset (Fin k) :=
      insert iStar (Finset.univ.image idxAtt)
    have hused_card : usedSet.card = kvw v w + 1 := by
      have hnot : iStar ∉ Finset.univ.image idxAtt := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hiStar_ne
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ idxAtt.injective,
        Finset.card_univ, Fintype.card_fin]
    let remSet : Finset (Fin k) := Finset.univ \ usedSet
    have hrem_card : remSet.card = k - (kvw v w + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hused_card]
    obtain ⟨u₀, hu₀⟩ := hfvw v w
    let embAtt : (attachCopies (T.induce S) T v w (kvw v w)).Copy G :=
      { toHom :=
          { toFun := fun
              | Sum.inl s => Sum.inr s
              | Sum.inr (j, y) => Sum.inl (Sum.inr (idxAtt j, y))
            map_rel' := by
              rintro (s₁ | ⟨j₁, y₁⟩) (s₂ | ⟨j₂, y₂⟩) hadj
              · rcases hadj with hsum | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
                · exact hG₀G (by simpa [G₀] using hsum)
                · exact absurd h Sum.inl_ne_inr
                · exact absurd h Sum.inl_ne_inr
              · rcases hadj with hsum | ⟨j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                · exact absurd hsum (by simp)
                · have hs : s₁ = v := Sum.inl.inj h1
                  have hp := Prod.mk.inj (Sum.inr.inj h2)
                  subst hs; rcases hp with ⟨rfl, rfl⟩
                  exact (Finset.mem_filter.mp (hidxAtt_mem j₂)).2
                · exact absurd h1 Sum.inl_ne_inr
              · rcases hadj with hsum | ⟨j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                · exact absurd hsum (by simp)
                · exact absurd h1 Sum.inr_ne_inl
                · have hs : s₂ = v := Sum.inl.inj h2
                  have hp := Prod.mk.inj (Sum.inr.inj h1)
                  subst hs; rcases hp with ⟨rfl, rfl⟩
                  exact (Finset.mem_filter.mp (hidxAtt_mem j₁)).2.symm
              · rcases hadj with hsum | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
                · simp only [sum_adj_inr, replicateGraph_adj] at hsum
                  rcases hsum with ⟨rfl, hy⟩
                  exact hG₀G (by simp [G₀, hy])
                · exact absurd h1 Sum.inr_ne_inl
                · exact absurd h2 Sum.inr_ne_inl }
        injective' := by
          rintro (s₁ | ⟨j₁, y₁⟩) (s₂ | ⟨j₂, y₂⟩) hEq
          · exact congrArg Sum.inl (Sum.inr.inj hEq)
          · exact absurd hEq Sum.inr_ne_inl
          · exact absurd hEq Sum.inl_ne_inr
          · have hp := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hEq))
            exact congrArg Sum.inr (Prod.ext (idxAtt.injective hp.1) hp.2) }
    let fT : T.Copy G := embAtt.comp (fvw v w)
    have hfT_u₀ : fT u₀ = Sum.inr v := by
      simp only [fT, Copy.comp_apply, hu₀]; rfl
    have hk_sub : kvw v w ≤ Ksum := by
      calc
        kvw v w ≤ ∑ w' : Fin r, kvw v w' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
        _ ≤ ∑ v' : S, ∑ w' : Fin r, kvw v' w' :=
          Finset.single_le_sum (f := fun v' : S ↦ ∑ w' : Fin r, kvw v' w')
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    let mRem : ℕ := k - (kvw v w + 1)
    let eRem : Fin mRem ≃ remSet :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
    let nTot : ℕ := mRem + 2
    have hnTot_ge : C_T ≤ nTot := by omega
    let i0 : Fin nTot := ⟨0, by omega⟩
    let i1 : Fin nTot := ⟨1, by omega⟩
    let mapIdx : Fin nTot → Fin r → (Fin m ⊕ Fin k × Fin r) ⊕ S := fun idx y ↦
      if h0 : idx.1 = 0 then fT y
      else if h1 : idx.1 = 1 then Sum.inl (Sum.inr (iStar, y))
      else Sum.inl (Sum.inr ((eRem ⟨idx.1 - 2, by omega⟩).1, y))
    let phiFun : Fin m ⊕ Fin nTot × Fin r → (Fin m ⊕ Fin k × Fin r) ⊕ S := fun
      | Sum.inl x => Sum.inl (Sum.inl x)
      | Sum.inr (idx, y) => mapIdx idx y
    have hfT_range : ∀ y : Fin r,
        (∃ s : S, fT y = Sum.inr s) ∨
        ∃ j : Fin (kvw v w), ∃ y' : Fin r, fT y = Sum.inl (Sum.inr (idxAtt j, y')) := by
      intro y
      cases h : fvw v w y with
      | inl s => left; exact ⟨s, by simp only [fT, Copy.comp_apply, h]; rfl⟩
      | inr jy => right; exact ⟨jy.1, jy.2, by simp only [fT, Copy.comp_apply, h]; rfl⟩
    have hphi_inj : Function.Injective phiFun := by
      rintro (x₁ | ⟨idx₁, y₁⟩) (x₂ | ⟨idx₂, y₂⟩) hEq
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hEq))
      · exfalso
        simp only [phiFun, mapIdx] at hEq
        split_ifs at hEq with h0 h1
        · rcases hfT_range y₂ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
          · rw [hs] at hEq; exact Sum.inl_ne_inr hEq
          · rw [hy'] at hEq; exact Sum.inl_ne_inr (Sum.inl.inj hEq)
        · exact Sum.inl_ne_inr (Sum.inl.inj hEq)
        · exact Sum.inl_ne_inr (Sum.inl.inj hEq)
      · exfalso
        simp only [phiFun, mapIdx] at hEq
        split_ifs at hEq with h0 h1
        · rcases hfT_range y₁ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
          · rw [hs] at hEq; exact Sum.inr_ne_inl hEq
          · rw [hy'] at hEq; exact Sum.inr_ne_inl (Sum.inl.inj hEq)
        · exact Sum.inr_ne_inl (Sum.inl.inj hEq)
        · exact Sum.inr_ne_inl (Sum.inl.inj hEq)
      · simp only [phiFun, mapIdx] at hEq
        by_cases h10 : idx₁.1 = 0 <;> by_cases h20 : idx₂.1 = 0
        · simp only [h10, h20, ↓reduceDIte] at hEq
          exact congrArg Sum.inr (Prod.ext (Fin.ext (h10.trans h20.symm)) (fT.injective hEq))
        · exfalso
          simp only [h10, h20, ↓reduceDIte] at hEq
          split_ifs at hEq with h21
          · rcases hfT_range y₁ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
            · rw [hs] at hEq; exact Sum.inr_ne_inl hEq
            · rw [hy'] at hEq
              exact hiStar_ne j (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hEq))).1
          · rcases hfT_range y₁ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
            · rw [hs] at hEq; exact Sum.inr_ne_inl hEq
            · rw [hy'] at hEq
              have hi_eq := (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hEq))).1
              have hnot_used := (Finset.mem_sdiff.mp (eRem ⟨idx₂.1 - 2, by omega⟩).2).2
              apply hnot_used
              rw [← hi_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        · exfalso
          simp only [h10, h20, ↓reduceDIte] at hEq
          split_ifs at hEq with h11
          · rcases hfT_range y₂ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
            · rw [hs] at hEq; exact Sum.inl_ne_inr hEq
            · rw [hy'] at hEq
              exact hiStar_ne j (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hEq))).1.symm
          · rcases hfT_range y₂ with ⟨s, hs⟩ | ⟨j, y', hy'⟩
            · rw [hs] at hEq; exact Sum.inl_ne_inr hEq
            · rw [hy'] at hEq
              have hi_eq := (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hEq))).1
              have hnot_used := (Finset.mem_sdiff.mp (eRem ⟨idx₁.1 - 2, by omega⟩).2).2
              apply hnot_used
              rw [hi_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        · simp only [h10, h20, ↓reduceDIte] at hEq
          by_cases h11 : idx₁.1 = 1 <;> by_cases h21 : idx₂.1 = 1
          · simp only [h11, h21, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
            exact congrArg Sum.inr (Prod.ext (Fin.ext (h11.trans h21.symm)) hEq.2)
          · exfalso
            simp only [h11, h21, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
            have hnot_used := (Finset.mem_sdiff.mp (eRem ⟨idx₂.1 - 2, by omega⟩).2).2
            exact hnot_used (hEq.1 ▸ Finset.mem_insert_self iStar _)
          · exfalso
            simp only [h11, h21, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
            have hnot_used := (Finset.mem_sdiff.mp (eRem ⟨idx₁.1 - 2, by omega⟩).2).2
            exact hnot_used (hEq.1.symm ▸ Finset.mem_insert_self iStar _)
          · simp only [h11, h21, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
            have hrem_eq : eRem ⟨idx₁.1 - 2, by omega⟩ = eRem ⟨idx₂.1 - 2, by omega⟩ :=
              Subtype.ext hEq.1
            have hval := congrArg Fin.val (eRem.injective hrem_eq)
            dsimp at hval
            have hidx : idx₁.1 = idx₂.1 := by omega
            exact congrArg Sum.inr (Prod.ext (Fin.ext hidx) hEq.2)
    have hphi_hom : ∀ {a b : Fin m ⊕ Fin nTot × Fin r},
        ((H ⊕g replicateGraph nTot T) ⊔
          SimpleGraph.edge (Sum.inr (i0, u₀)) (Sum.inr (i1, w))).Adj a b →
        G.Adj (phiFun a) (phiFun b) := by
      intro a b hab
      rcases hab with hbase | hedge
      · rcases a with x₁ | ⟨idx₁, y₁⟩ <;> rcases b with x₂ | ⟨idx₂, y₂⟩
        · exact hG₀G (by simpa [G₀] using hbase)
        · exact absurd hbase (by simp)
        · exact absurd hbase (by simp)
        · simp only [sum_adj_inr, replicateGraph_adj] at hbase
          rcases hbase with ⟨rfl, hy⟩
          simp only [phiFun, mapIdx]
          split_ifs with h0 h1
          · exact fT.toHom.map_rel hy
          · exact hG₀G (by simp [G₀, hy])
          · exact hG₀G (by simp [G₀, hy])
      · rw [edge_adj] at hedge
        have hvw_adj : G.Adj (Sum.inr v) (Sum.inl (Sum.inr (iStar, w))) :=
          (Finset.mem_filter.mp hiStar_mem).2
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [phiFun, mapIdx, i0, i1]
          simp only [↓reduceDIte, one_ne_zero, hfT_u₀]
          exact hvw_adj
        · dsimp only [phiFun, mapIdx, i0, i1]
          simp only [↓reduceDIte, one_ne_zero, hfT_u₀]
          exact hvw_adj.symm
    have hcopy_G : ((H ⊕g replicateGraph nTot T) ⊔
        SimpleGraph.edge (Sum.inr (i0, u₀)) (Sum.inr (i1, w))) ⊑ G :=
      ⟨⟨⟨phiFun, @hphi_hom⟩, hphi_inj⟩⟩
    have hnf : ¬ FamilyFree ℱ ((H ⊕g replicateGraph nTot T) ⊔
        SimpleGraph.edge (Sum.inr (i0, u₀)) (Sum.inr (i1, w))) := by
      refine (hsat_ge nTot hnTot_ge).not_familyFree_sup_edge ?_ ?_
      · intro hEq
        have h01 := (Prod.mk.inj (Sum.inr.inj hEq)).1
        exact absurd (congrArg Fin.val h01) (by simp [i0, i1])
      · simp [i0, i1]
    exact hnf (hcopy_G.familyFree_of_familyFree hGsat.familyFree)
  let touched : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ ∃ (v : S) (w : Fin r),
      G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))
  have htouched_le : touched.card ≤ Ksum := by
    have hsub : touched ⊆ Finset.univ.biUnion fun v : S ↦
        Finset.univ.biUnion fun w : Fin r ↦
          Finset.univ.filter fun i : Fin k ↦ G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w))) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨v, w, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨w,
          Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩⟩
    calc
      touched.card ≤
          (Finset.univ.biUnion fun v : S ↦
            Finset.univ.biUnion fun w : Fin r ↦
              Finset.univ.filter fun i : Fin k ↦
                G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ v : S, (Finset.univ.biUnion fun w : Fin r ↦
            Finset.univ.filter fun i : Fin k ↦
              G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))).card := Finset.card_biUnion_le
      _ ≤ ∑ v : S, ∑ w : Fin r,
            (Finset.univ.filter fun i : Fin k ↦
              G.Adj (Sum.inr v) (Sum.inl (Sum.inr (i, w)))).card :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ v : S, ∑ w : Fin r, kvw v w :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ hdeg_le v w
  let A : Set ((Fin m ⊕ Fin k × Fin r) ⊕ S) :=
    {x | match x with
      | Sum.inl (Sum.inl _) => True
      | Sum.inl (Sum.inr (i, _)) => i ∈ touched
      | Sum.inr _ => True}
  have hsep : ∀ {x y : (Fin m ⊕ Fin k × Fin r) ⊕ S}, x ∈ A → y ∉ A → ¬ G.Adj x y := by
    intro x y hx hy hadj
    rcases y with (u | ⟨j, w⟩) | v
    · exact hy trivial
    · have hj : j ∉ touched := by simpa [A] using hy
      rcases x with (u | ⟨i, w'⟩) | v
      · have := hG_inl_eq.mp hadj
        exact absurd this (by simp)
      · have hi : i ∈ touched := by simpa [A] using hx
        have hbase := hG_inl_eq.mp hadj
        simp only [sum_adj_inr, replicateGraph_adj] at hbase
        exact hj (hbase.1 ▸ hi)
      · exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, w, hadj⟩)
    · exact hy trivial
  let untouched : Finset (Fin k) := Finset.univ \ touched
  let ℓ : ℕ := untouched.card
  have hℓ_ge : C_T ≤ ℓ := by
    have hcard_u : untouched.card = k - touched.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let eUnt : untouched ≃ Fin ℓ := Fintype.equivFinOfCardEq (Fintype.card_coe untouched)
  let eAc : (Aᶜ : Set ((Fin m ⊕ Fin k × Fin r) ⊕ S)) ≃ Fin ℓ × Fin r :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl (Sum.inl _), hx => False.elim (hx trivial)
        | Sum.inl (Sum.inr (i, w)), hx =>
          (eUnt ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [A] using hx⟩⟩, w)
        | Sum.inr _, hx => False.elim (hx trivial)
      invFun := fun ⟨i, w⟩ ↦
        ⟨Sum.inl (Sum.inr ((eUnt.symm i).1, w)), by
          change ¬ ((eUnt.symm i).1 ∈ touched)
          exact (Finset.mem_sdiff.mp (eUnt.symm i).2).2⟩
      left_inv := by
        rintro ⟨(u | ⟨i, w⟩) | v, hx⟩
        · exact False.elim (hx trivial)
        · apply Subtype.ext; simp
        · exact False.elim (hx trivial)
      right_inv := by
        rintro ⟨i, w⟩
        apply Prod.ext <;> simp }
  let isoAc : G.induce Aᶜ ≃g replicateGraph ℓ T :=
    { toEquiv := eAc
      map_rel_iff' := by
        rintro ⟨(u₁ | ⟨i₁, w₁⟩) | v₁, hx₁⟩ ⟨(u₂ | ⟨i₂, w₂⟩) | v₂, hx₂⟩
        · exact False.elim (hx₁ trivial)
        · exact False.elim (hx₁ trivial)
        · exact False.elim (hx₁ trivial)
        · exact False.elim (hx₂ trivial)
        · change (eUnt ⟨i₁, _⟩ = eUnt ⟨i₂, _⟩ ∧ T.Adj w₁ w₂) ↔
            G.Adj (Sum.inl (Sum.inr (i₁, w₁))) (Sum.inl (Sum.inr (i₂, w₂)))
          rw [hG_inl_eq, sum_adj_inr, replicateGraph_adj]
          constructor
          · rintro ⟨hi, hw⟩
            exact ⟨congrArg Subtype.val (eUnt.injective hi), hw⟩
          · rintro ⟨hi, hw⟩
            exact ⟨congrArg eUnt (Subtype.ext hi), hw⟩
        · exact False.elim (hx₂ trivial)
        · exact False.elim (hx₁ trivial)
        · exact False.elim (hx₁ trivial)
        · exact False.elim (hx₁ trivial) }
  let m' : ℕ := Fintype.card A
  let eA : (A : Set ((Fin m ⊕ Fin k × Fin r) ⊕ S)) ≃ Fin m' := Fintype.equivFin A
  let H' : SimpleGraph (Fin m') := (G.induce A).map eA.toEmbedding
  let isoG : G ≃g H' ⊕g replicateGraph ℓ T :=
    (isoSumInduceCompl G A hsep).trans ((Iso.map eA (G.induce A)).sumCongr isoAc)
  have hH'ℓ_sat : IsFamilySaturated ℱ (H' ⊕g replicateGraph ℓ T) :=
    isoG.isFamilySaturated_iff.mp hGsat
  have hH'_bp : IsFamilySaturatedBlueprint ℱ H' T := by
    refine ⟨hT, C_T, ?_⟩
    rcases hstab m' H' with hsat_all | hnsat_all
    · exact hsat_all
    · exact absurd hH'ℓ_sat (hnsat_all ℓ hℓ_ge)
  have hm'_eq : m' + ℓ * r = m + k * r + Nat.card S := by
    have hcard := Fintype.card_congr isoG.toEquiv
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
    rw [Nat.card_eq_fintype_card]
    exact hcard.symm
  have hmod : (m' : ZMod r) = ((m + Nat.card S : ℕ) : ZMod r) := by
    have hZ := congrArg (fun x : ℕ ↦ (x : ZMod r)) hm'_eq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hZ
    simpa [Nat.cast_add] using hZ
  exact ⟨m', H', hH'_bp, hmod⟩

/-- Subtree attachment propagation for blueprint residues: if `(H, T)` is an `ℱ`-saturated
blueprint on `Fin m` and `Fin r`, and `S : Set (Fin r)` is a vertex subset such that for all
`v : S` and `w : Fin r`, `attachCopies (T.induce S) T v w k` contains a copy of `T` hitting
`Sum.inl v` for some `k : ℕ`, then `((m + Nat.card S : ℕ) : ZMod r) ∈ blueprintResidues ℱ r`. -/
theorem mem_blueprintResidues_add_subtree
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : IsQuasiFiniteFamily ℱ)
    {m r : ℕ} {H : SimpleGraph (Fin m)} {T : SimpleGraph (Fin r)}
    (hbp : IsFamilySaturatedBlueprint ℱ H T)
    {S : Set (Fin r)}
    (hattach : ∀ (v : S) (w : Fin r), ∃ k : ℕ,
      ∃ f : T.Copy (attachCopies (T.induce S) T v w k), Sum.inl v ∈ Set.range f) :
    ((m + Nat.card S : ℕ) : ZMod r) ∈ blueprintResidues ℱ r := by
  obtain ⟨m', H', hbp', hmod⟩ := exists_blueprint_add_subtree hℱ hbp hattach
  exact ⟨m', H', T, hbp', hmod⟩

end SubtreePropagation

/-! ### Sparse Saturation Classification (Part 1) -/

section MainTheorems

/-- Helper: for coprime `a, r` (`r ≥ 1`), any subset `U ⊆ ZMod r` that is nonempty and closed under
adding `(a : ZMod r)` equals `Set.univ`. -/
private lemma eq_univ_of_nonempty_add_coprime {r a : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime a r)
    {U : Set (ZMod r)} (hne : U.Nonempty) (hstep : ∀ x ∈ U, x + (a : ZMod r) ∈ U) :
    U = Set.univ := by
  have : NeZero r := ⟨by omega⟩
  have hiter : ∀ (t : ℕ) (x : ZMod r), x ∈ U → x + ((t * a : ℕ) : ZMod r) ∈ U := by
    intro t
    induction t with
    | zero => intro x hx; simpa using hx
    | succ t ih =>
      intro x hx
      have h1 := hstep _ (ih x hx)
      simpa [Nat.succ_mul, Nat.cast_add, add_assoc] using h1
  obtain ⟨x₀, hx₀⟩ := hne
  refine Set.eq_univ_of_forall fun y ↦ ?_
  let d : ZMod r := y - x₀
  let t : ℕ := (d * (a⁻¹ : ZMod r)).val
  have hta : ((t * a : ℕ) : ZMod r) = d := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
    have hinv : (a⁻¹ : ZMod r) * (a : ZMod r) = 1 := by
      have h1 := ZMod.val_inv_mul hcop
      rwa [ZMod.natCast_zmod_val] at h1
    rw [hinv, mul_one]
  have hmem := hiter t x₀ hx₀
  rwa [hta, add_sub_cancel] at hmem

/-- Arithmetic helper: if `N` is nonempty in the intersection of a residue class mod `r` with
complements of residue classes mod `q < r`, then arbitrarily large `n` lie in that intersection. -/
private lemma exists_ge_in_residue_sdiff {r : ℕ} (hr : 1 ≤ r) (C : ZMod r)
    (S : ∀ q : ℕ, Set (ZMod q))
    (hne : ∃ n₀ : ℕ, (n₀ : ZMod r) = C ∧ ∀ q, 1 ≤ q → q < r → (n₀ : ZMod q) ∉ S q) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ (n : ZMod r) = C ∧ ∀ q, 1 ≤ q → q < r → (n : ZMod q) ∉ S q := by
  obtain ⟨n₀, hn₀C, hn₀S⟩ := hne
  let L : ℕ := (Finset.Icc 1 r).lcm id
  have hL_pos : 1 ≤ L := by
    have hLne : L ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro q hq
      have := (Finset.mem_Icc.mp hq).1
      dsimp only [id]; omega
    omega
  refine ⟨n₀ + B * L, by nlinarith, ?_, ?_⟩
  · have hrdvd : r ∣ L := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
    obtain ⟨t, ht⟩ := hrdvd
    rw [Nat.cast_add, Nat.cast_mul, ht, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
      add_zero, hn₀C]
  · intro q hq1 hqr
    have hqdvd : q ∣ L := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hq1, hqr.le⟩)
    obtain ⟨t, ht⟩ := hqdvd
    rw [Nat.cast_add, Nat.cast_mul, ht, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
      add_zero]
    exact hn₀S q hq1 hqr

/-- Blueprint-residue characterization of sparse saturation asymptotics:
for every quasi-finite family `ℱ` of finite simple graphs each having at least one edge,
letting `S r := blueprintResidues ℱ r`:
1. For every `r ≥ 1` and `C ∈ S r`, there exist `k_C : ℤ` and `N : ℕ` such that for all `n ≥ N`
   with `(n : ZMod r) = C` and `∀ q, 1 ≤ q → q < r → (n : ZMod q) ∉ S q`:
   `(r : ℤ) * (familySat n ℱ : ℤ) = (r - 1 : ℤ) * (n : ℤ) + k_C` and
   `(familySat n ℱ : ℝ) = ((r - 1 : ℝ) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ)`.
2. For every `r ≥ 1`, there exists `C_r : ℕ` such that for every `n : ℕ` avoiding `S q` for all
   `1 ≤ q < r`, `(1 - 1 / (r : ℝ)) * (n : ℝ) - (C_r : ℝ) ≤ (familySat n ℱ : ℝ)`.
3. On `A := {n : ℕ | ∀ r ≥ 1, (n : ZMod r) ∉ S r}`, `sat(n, ℱ) ≥ n + o(n)`, i.e., for every
   `ε > 0` there exists `N : ℕ` such that `(1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)` for all
   `n ≥ N` with `n ∈ A`.
4. For `r ∈ {1, 2, 3, 4, 5, 7}`, `S r = ∅ ∨ S r = Set.univ`. -/
theorem quasi_finite_family_blueprint_residues_asymptotics
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ_pos : ∀ F ∈ ℱ, F.2 ≠ ⊥) (hℱ_qf : IsQuasiFiniteFamily ℱ) :
    let S := blueprintResidues ℱ
    (∀ (r : ℕ), 1 ≤ r → ∀ C ∈ S r,
      ∃ (k_C : ℤ) (N : ℕ), ∀ n ≥ N,
        (n : ZMod r) = C → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
        (r : ℤ) * (familySat n ℱ : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k_C ∧
          (familySat n ℱ : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∃ C_r : ℕ, ∀ n : ℕ,
      (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
      (1 - 1 / (r : ℝ)) * (n : ℝ) - (C_r : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S r) →
      (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
    (∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ) := by
  dsimp only
  have hpart2 : ∀ (r : ℕ), 1 ≤ r → ∃ C_r : ℕ, ∀ n : ℕ,
      (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ blueprintResidues ℱ q) →
      (1 - 1 / (r : ℝ)) * (n : ℝ) - (C_r : ℝ) ≤ (familySat n ℱ : ℝ) := by
    intro r hr
    obtain ⟨C_r, hCr⟩ := le_familySat_of_not_mem_blueprintResidues hℱ_pos hℱ_qf hr
    exact ⟨C_r, fun n hn ↦ (hCr n hn).2⟩
  have hpart3 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ blueprintResidues ℱ r) →
      (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ) := by
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
    have hr1 : 1 ≤ r := by
      have hpos : (0 : ℝ) < (r : ℝ) := lt_trans (div_pos (by norm_num) hε) hr
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
    obtain ⟨C_r, hCr⟩ := hpart2 r hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C_r : ℝ) / ε)
    refine ⟨N, fun n hn hA ↦ ?_⟩
    have hlow := hCr n fun q hq _ ↦ hA q hq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h1r : 1 / (r : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 := (div_lt_iff₀ hε).mp hr
      linarith
    have hn_ge : 2 * (C_r : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hCr_lt : (C_r : ℝ) ≤ ε / 2 * (n : ℝ) := by
      have h2 := (div_lt_iff₀ hε).mp hn_ge
      linarith
    have hmul : (1 / (r : ℝ)) * (n : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h1r.le (Nat.cast_nonneg n)
    linarith
  have hpart4 : ∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ),
      blueprintResidues ℱ r = ∅ ∨ blueprintResidues ℱ r = Set.univ := by
    intro r hr
    by_cases hempty : blueprintResidues ℱ r = ∅
    · exact Or.inl hempty
    · right
      have hne : (blueprintResidues ℱ r).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨C₀, m₀, H₀, T₀, hbp₀, hC₀⟩ := hne
      have hr1 : 1 ≤ r := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hcardT : Fintype.card (Fin r) ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ) := by
        simpa using hr
      obtain ⟨S, hST, hcop, hattach⟩ :=
        exists_coprime_subtree_attachCopies hbp₀.isTree hcardT
      have hcop' : Nat.Coprime (Nat.card S) r := by simpa using hcop
      let U : Set (ZMod r) :=
        {C : ZMod r | ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          IsFamilySaturatedBlueprint ℱ H T₀ ∧ (m : ZMod r) = C}
      have hU_sub : U ⊆ blueprintResidues ℱ r := fun C ⟨m, H, hbp, hm⟩ ↦ ⟨m, H, T₀, hbp, hm⟩
      have hU_ne : U.Nonempty := ⟨C₀, m₀, H₀, hbp₀, hC₀⟩
      have hU_step : ∀ x ∈ U, x + (Nat.card S : ZMod r) ∈ U := by
        rintro x ⟨m, H, hbp, rfl⟩
        obtain ⟨m', H', hbp', hm'⟩ := exists_blueprint_add_subtree hℱ_qf hbp hattach
        exact ⟨m', H', hbp', by simpa [Nat.cast_add] using hm'⟩
      have hU_univ : U = Set.univ := eq_univ_of_nonempty_add_coprime hr1 hcop' hU_ne hU_step
      exact Set.eq_univ_of_subset (hU_univ ▸ hU_sub) rfl
  -- Part 1 (exact formula for `r ≥ 1`, `C ∈ S r`):
  have hpart1 : ∀ (r : ℕ), 1 ≤ r → ∀ C ∈ blueprintResidues ℱ r,
      ∃ (k_C : ℤ) (N : ℕ), ∀ n ≥ N,
        (n : ZMod r) = C → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ blueprintResidues ℱ q) →
        (r : ℤ) * (familySat n ℱ : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k_C ∧
          (familySat n ℱ : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ) := by
    intro r hr C hC
    by_cases hne : ∃ n₀ : ℕ, (n₀ : ZMod r) = C ∧
        ∀ q : ℕ, 1 ≤ q → q < r → (n₀ : ZMod q) ∉ blueprintResidues ℱ q
    · -- Non-vacuous case: minimize `r * e(H) - (r - 1) * m` over `ℱ`-saturated blueprints `(H, T)`
      -- with `|T| = r` and `(m : ZMod r) = C`.
      obtain ⟨C_r, hCr⟩ := le_familySat_of_not_mem_blueprintResidues hℱ_pos hℱ_qf hr
      obtain ⟨C_r1, hCr1⟩ := le_card_edgeSet_of_not_blueprint hℱ_qf (by omega : 1 ≤ r + 1)
      let Wset : Set ℤ :=
        {z : ℤ | ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin r)),
          IsFamilySaturatedBlueprint ℱ H T ∧ (m : ZMod r) = C ∧
          z = (r : ℤ) * (H.edgeSet.ncard : ℤ) - ((r : ℤ) - 1) * (m : ℤ)}
      have hWne : Wset.Nonempty := by
        obtain ⟨m, H, T, hbp, hmC⟩ := hC
        exact ⟨_, m, H, T, hbp, hmC, rfl⟩
      -- Every element of `Wset` is bounded below by `-(r * C_r : ℤ)`.
      have hWbnd : BddBelow Wset := by
        refine ⟨-((r : ℤ) * (C_r : ℤ)), ?_⟩
        rintro z ⟨m, H, T, hbp, hmC, rfl⟩
        obtain ⟨C_T, _, _, hstab⟩ := exists_threshold_isFamilySaturatedBlueprint hℱ_qf hbp.isTree
        have hsat_ge := isFamilySaturated_of_blueprint_ge (hstab m H) hbp
        obtain ⟨n, hn_ge, hnC, hnS⟩ := exists_ge_in_residue_sdiff hr C (blueprintResidues ℱ) hne
          (m + r * C_T)
        have hdvd : r ∣ n - m := by
          have hmodEq : n ≡ m [MOD r] := by
            rw [← ZMod.natCast_eq_natCast_iff, hnC, hmC]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmodEq.symm
        obtain ⟨k, hk⟩ := hdvd
        have hm_le : m ≤ n := le_trans (Nat.le_add_right m _) hn_ge
        have hnk : n = m + k * r := by
          have := (Nat.sub_eq_iff_eq_add hm_le).mp hk; linarith
        have hk_ge : C_T ≤ k := by nlinarith
        have hGsat : IsFamilySaturated ℱ (H ⊕g replicateGraph k T) := hsat_ge k hk_ge
        have hcardV : Fintype.card (Fin m ⊕ Fin k × Fin r) = n := by
          simp [hnk]
        have hsat_le : familySat n ℱ ≤ (H ⊕g replicateGraph k T).edgeSet.ncard :=
          familySat_le_of_isFamilySaturated hcardV hGsat
        have hT_edges : T.edgeSet.ncard = r - 1 := by
          have h := hbp.isTree.ncard_edgeSet_add_one
          rw [Nat.card_fin] at h
          omega
        have hedge_eq : (H ⊕g replicateGraph k T).edgeSet.ncard =
            H.edgeSet.ncard + k * (r - 1) := by
          rw [ncard_edgeSet_sum, ncard_edgeSet_replicateGraph, hT_edges]
        have hlow := (hCr n hnS).1
        have hlow' : (r - 1) * n ≤ r * (H.edgeSet.ncard + k * (r - 1) + C_r) :=
          hlow.trans (Nat.mul_le_mul_left r (Nat.add_le_add_right (hsat_le.trans hedge_eq.le) C_r))
        have hlowZ : ((r : ℤ) - 1) * (n : ℤ) ≤
            (r : ℤ) * ((H.edgeSet.ncard : ℤ) + (k : ℤ) * ((r : ℤ) - 1) + (C_r : ℤ)) := by
          have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr
          have hc : ((r - 1 : ℕ) : ℤ) * (n : ℤ) ≤
              (r : ℤ) * ((H.edgeSet.ncard : ℤ) + (k : ℤ) * ((r - 1 : ℕ) : ℤ) + (C_r : ℤ)) := by
            exact_mod_cast hlow'
          rwa [hsub] at hc
        have hnkZ : (n : ℤ) = (m : ℤ) + (k : ℤ) * (r : ℤ) := by exact_mod_cast hnk
        nlinarith
      -- Pick the minimum `k_C` of `Wset` and a minimizing blueprint `(H₀, T₀)`.
      obtain ⟨k_C, hkC_mem, hkC_min⟩ := Int.exists_least_of_bdd (P := (· ∈ Wset))
        (by obtain ⟨b, hb⟩ := hWbnd; exact ⟨b, fun x hx ↦ hb hx⟩) hWne
      obtain ⟨m₀, H₀, T₀, hbp₀, hm₀C, hkC_eq⟩ := hkC_mem
      obtain ⟨C_T₀, _, _, hstab₀⟩ := exists_threshold_isFamilySaturatedBlueprint hℱ_qf hbp₀.isTree
      have hsat_ge₀ := isFamilySaturated_of_blueprint_ge (hstab₀ m₀ H₀) hbp₀
      -- Choose threshold `N` large enough for both the upper bound (`m₀ + r * C_T₀`) and the edge
      -- lower bound for `r + 1`.
      let N : ℕ := max (m₀ + r * C_T₀) (Int.toNat (k_C * (r + 1) + (r : ℤ) * (r +
          1) * (C_r1 : ℤ) + 1))
      refine ⟨k_C, N, fun n hn hnC hnS ↦ ?_⟩
      -- Upper bound: `r * familySat n ℱ ≤ (r - 1) * n + k_C`.
      have hupper : (r : ℤ) * (familySat n ℱ : ℤ) ≤ ((r : ℤ) - 1) * (n : ℤ) + k_C := by
        have hn_ge₀ : m₀ + r * C_T₀ ≤ n := (le_max_left _ _).trans hn
        have hdvd : r ∣ n - m₀ := by
          have hmodEq : n ≡ m₀ [MOD r] := by
            rw [← ZMod.natCast_eq_natCast_iff, hnC, hm₀C]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmodEq.symm
        obtain ⟨k, hk⟩ := hdvd
        have hm₀_le : m₀ ≤ n := le_trans (Nat.le_add_right m₀ _) hn_ge₀
        have hnk : n = m₀ + k * r := by
          have := (Nat.sub_eq_iff_eq_add hm₀_le).mp hk; linarith
        have hk_ge : C_T₀ ≤ k := by nlinarith
        have hcardV : Fintype.card (Fin m₀ ⊕ Fin k × Fin r) = n := by simp [hnk]
        have hsat_le : familySat n ℱ ≤ (H₀ ⊕g replicateGraph k T₀).edgeSet.ncard :=
          familySat_le_of_isFamilySaturated hcardV (hsat_ge₀ k hk_ge)
        have hT₀_edges : T₀.edgeSet.ncard = r - 1 := by
          have h := hbp₀.isTree.ncard_edgeSet_add_one
          rw [Nat.card_fin] at h
          omega
        have hedge_eq : (H₀ ⊕g replicateGraph k T₀).edgeSet.ncard =
            H₀.edgeSet.ncard + k * (r - 1) := by
          rw [ncard_edgeSet_sum, ncard_edgeSet_replicateGraph, hT₀_edges]
        have hleZ : (familySat n ℱ : ℤ) ≤ (H₀.edgeSet.ncard : ℤ) + (k : ℤ) * ((r : ℤ) - 1) := by
          have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr
          have hc : (familySat n ℱ : ℤ) ≤
              (H₀.edgeSet.ncard : ℤ) + (k : ℤ) * ((r - 1 : ℕ) : ℤ) := by
            exact_mod_cast (hsat_le.trans hedge_eq.le)
          rwa [hsub] at hc
        have hnkZ : (n : ℤ) = (m₀ : ℤ) + (k : ℤ) * (r : ℤ) := by exact_mod_cast hnk
        have hrZ : (0 : ℤ) ≤ (r : ℤ) := by positivity
        nlinarith
      -- Lower bound: `((r : ℤ) - 1) * n + k_C ≤ r * familySat n ℱ`.
      have hlower : ((r : ℤ) - 1) * (n : ℤ) + k_C ≤ (r : ℤ) * (familySat n ℱ : ℤ) := by
        obtain ⟨G, hGsat, hGcard⟩ := exists_isFamilySaturated_ncard_edgeSet_eq
          (familySatSet_nonempty_of_forall_ne_bot n hℱ_pos)
        rw [← hGcard]
        by_cases hbp_form : ∃ (q m k : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin q)),
            q < r + 1 ∧ IsFamilySaturatedBlueprint ℱ H T ∧ Nonempty (G ≃g H ⊕g replicateGraph k T)
        · obtain ⟨q, m, k, H, T, hqr1, hbp, ⟨hiso⟩⟩ := hbp_form
          have hqpos : 1 ≤ q := by
            have hne_q : Nonempty (Fin q) := hbp.isTree.connected.nonempty
            exact Nat.succ_le_of_lt (by simpa using Fintype.card_pos_iff.mpr hne_q)
          have hnq : n = m + k * q := by
            have hcard := Fintype.card_congr hiso.toEquiv
            simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at hcard
            exact hcard
          have hmodq : (n : ZMod q) = (m : ZMod q) := by
            rw [hnq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          have hqr : q = r := by
            by_contra hne_qr
            have hqlt : q < r := by omega
            exact hnS q hqpos hqlt ⟨m, H, T, hbp, hmodq.symm⟩
          subst hqr
          have hmC : (m : ZMod q) = C := hmodq.symm.trans hnC
          have hmemW : (q : ℤ) * (H.edgeSet.ncard : ℤ) - ((q : ℤ) - 1) * (m : ℤ) ∈ Wset :=
            ⟨m, H, T, hbp, hmC, rfl⟩
          have hkC_le : k_C ≤ (q : ℤ) * (H.edgeSet.ncard : ℤ) - ((q : ℤ) - 1) * (m : ℤ) :=
            hkC_min _ hmemW
          have hT_edges : T.edgeSet.ncard = q - 1 := by
            have h := hbp.isTree.ncard_edgeSet_add_one
            rw [Nat.card_fin] at h
            omega
          have hG_edges : G.edgeSet.ncard = H.edgeSet.ncard + k * (q - 1) := by
            rw [ncard_edgeSet_congr hiso, ncard_edgeSet_sum, ncard_edgeSet_replicateGraph, hT_edges]
          have hGZ : (G.edgeSet.ncard : ℤ) = (H.edgeSet.ncard : ℤ) + (k : ℤ) * ((q : ℤ) - 1) := by
            have hsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub hr
            have hc : (G.edgeSet.ncard : ℤ) =
                (H.edgeSet.ncard : ℤ) + (k : ℤ) * ((q - 1 : ℕ) : ℤ) := by
              exact_mod_cast hG_edges
            rwa [hsub] at hc
          have hnqZ : (n : ℤ) = (m : ℤ) + (k : ℤ) * (q : ℤ) := by exact_mod_cast hnq
          nlinarith
        · have hbp_not : ∀ (q m k : ℕ) (H : SimpleGraph (Fin m)) (T : SimpleGraph (Fin q)),
              q < r + 1 → IsFamilySaturatedBlueprint ℱ H T →
              ¬ Nonempty (G ≃g H ⊕g replicateGraph k T) :=
            fun q m k H T h1 h2 h3 ↦ hbp_form ⟨q, m, k, H, T, h1, h2, h3⟩
          have hlow1 := (hCr1 n G hGsat hbp_not).1
          have hlow1Z : (r : ℤ) * (n : ℤ) ≤
              ((r : ℤ) + 1) * ((G.edgeSet.ncard : ℤ) + (C_r1 : ℤ)) := by
            have hsub : (r + 1 - 1 : ℕ) = r := by omega
            rw [hsub] at hlow1
            exact_mod_cast hlow1
          have hn_ge2 : k_C * ((r : ℤ) + 1) + (r : ℤ) * ((r : ℤ) + 1) * (C_r1 : ℤ) +
              1 ≤ (n : ℤ) := by
            have hle : Int.toNat (k_C * (r + 1) + (r : ℤ) * (r + 1) * (C_r1 : ℤ) + 1) ≤ n :=
              (le_max_right _ _).trans hn
            have h1 := Int.self_le_toNat (k_C * (r + 1) + (r : ℤ) * (r + 1) * (C_r1 : ℤ) + 1)
            have h2 : (Int.toNat (k_C * (r + 1) + (r : ℤ) * (r + 1) * (C_r1 : ℤ) +
                1) : ℤ) ≤ (n : ℤ) := by
              exact_mod_cast hle
            linarith
          have hr1_pos : (0 : ℤ) < (r : ℤ) + 1 := by positivity
          have hmul : ((r : ℤ) + 1) * (((r : ℤ) - 1) * (n : ℤ) + k_C) ≤
              ((r : ℤ) + 1) * ((r : ℤ) * (G.edgeSet.ncard : ℤ)) := by
            nlinarith
          exact le_of_mul_le_mul_left hmul hr1_pos
      have heqZ : (r : ℤ) * (familySat n ℱ : ℤ) = ((r : ℤ) - 1) * (n : ℤ) + k_C :=
        le_antisymm hupper hlower
      refine ⟨heqZ, ?_⟩
      have hrR_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have heqR : (r : ℝ) * (familySat n ℱ : ℝ) = ((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ) := by
        exact_mod_cast heqZ
      rw [eq_div_iff hrR_ne, mul_comm]
      exact heqR
    · -- Vacuous case: no `n` satisfies the modular conditions.
      push Not at hne
      refine ⟨0, 0, fun n _ hnC hnS ↦ ?_⟩
      obtain ⟨q, hq1, hqr, hqin⟩ := hne n hnC
      exact absurd hqin (hnS q hq1 hqr)
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Sparse saturation asymptotics for quasi-finite families (existential form):
for every quasi-finite family `ℱ` of finite simple graphs each having at least one edge,
there exist sets `S r : Set (ZMod r)` of residue classes modulo `r` and integers `k_C : ℤ`
(for `C ∈ S r`) such that:
1. For every `r ≥ 1` and `C ∈ S r`, `familySat n ℱ = ((r - 1) * n + k_C) / r` for all sufficiently
   large `n` with `(n : ZMod r) = C` and `(n : ZMod q) ∉ S q` for `1 ≤ q < r`.
2. For `n` avoiding `S r` for all `r ≥ 1`, `familySat n ℱ ≥ n + o(n)`.
3. For `r ∈ {1, 2, 3, 4, 5, 7}`, `S r = ∅` or `S r = Set.univ`. -/
theorem quasi_finite_family_asymptotics_part_one
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ_pos : ∀ F ∈ ℱ, F.2 ≠ ⊥) (hℱ_qf : IsQuasiFiniteFamily ℱ) :
    ∃ (S : ∀ r : ℕ, Set (ZMod r)),
      (∀ (r : ℕ), 1 ≤ r → ∀ C ∈ S r,
        ∃ (k_C : ℤ) (N : ℕ), ∀ n ≥ N,
          (n : ZMod r) = C → (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q) →
          (familySat n ℱ : ℝ) = (((r : ℝ) - 1) * (n : ℝ) + (k_C : ℝ)) / (r : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S r) →
        (1 - ε) * (n : ℝ) ≤ (familySat n ℱ : ℝ)) ∧
      (∀ r ∈ ({1, 2, 3, 4, 5, 7} : Set ℕ), S r = ∅ ∨ S r = Set.univ) := by
  obtain ⟨h1, _, h3, h4⟩ :=
    quasi_finite_family_blueprint_residues_asymptotics hℱ_pos hℱ_qf
  refine ⟨blueprintResidues ℱ, ?_, h3, h4⟩
  intro r hr C hC
  obtain ⟨k_C, N, hN⟩ := h1 r hr C hC
  exact ⟨k_C, N, fun n hn hnC hnS ↦ (hN n hn hnC hnS).2⟩

end MainTheorems


end Papers.arxiv_2401_10847
