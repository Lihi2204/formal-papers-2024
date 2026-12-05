module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.GraphMinor.Contraction
import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# General Treewidth Upper Bounds and Balanced Separators

Formalizes the preliminary graph-theoretic treewidth bounds and balanced tree-decomposition
separator results from Section 2 of Klaus Metsch, "On the treewidth of generalized $q$-Kneser
graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

* `Papers.«arxiv-2405.11584».treewidth_le_max_maxDegree_card_sub_indepNum_sub_one`: Result 2.1
  (Harvey--Wood bound) $\mathrm{tw}(G) \le \max\{\Delta(G), |V(G)| - \alpha(G) - 1\}$.
* `Papers.«arxiv-2405.11584».exists_treeDecomposition_minimal_and_balanced_separator`: Lemma 2.5
  (Robertson--Seymour minimal decomposition and balanced separator lemma).
* `Papers.«arxiv-2405.11584».exists_treeDecomposition_exact_width_minimal_and_balanced_separator`:
  exact-width optimality refinement for nonempty finite graphs.
* `Papers.«arxiv-2405.11584».exists_balanced_separator_cycleGraph_four`: non-vacuity witness
  instantiating Lemma 2.5 on `SimpleGraph.cycleGraph 4`.
-/

public section

namespace Papers.arxiv_2405_11584

/-! ### 1. Harvey--Wood Treewidth Bound -/

section HarveyWood

private lemma isTree_completeBipartiteGraph_unit (α : Type*) :
    (completeBipartiteGraph Unit α).IsTree := by
  rw [SimpleGraph.isTree_iff]
  refine ⟨SimpleGraph.Connected.mk fun x y ↦ ?_, fun u c hc ↦ ?_⟩
  · have toCenter : ∀ z : Unit ⊕ α, (completeBipartiteGraph Unit α).Reachable (Sum.inl ()) z
      | Sum.inl () => .refl _
      | Sum.inr a => SimpleGraph.Adj.reachable (by simp)
    exact (toCenter x).symm.trans (toCenter y)
  · have h3 : 3 ≤ c.length := hc.three_le_length
    have hadj01 := c.adj_getVert_succ (show 0 < c.length by omega)
    have hadj12 := c.adj_getVert_succ (show 1 < c.length by omega)
    cases h0 : c.getVert 0 with
    | inl u0 =>
      cases h1 : c.getVert 1 with
      | inl u1 => rw [h0, h1] at hadj01; simp at hadj01
      | inr a1 =>
        cases h2 : c.getVert 2 with
        | inl u2 =>
          have h02 : c.getVert 0 = c.getVert 2 := h0.trans (Subsingleton.elim u0 u2 ▸ h2.symm)
          have hne : (0 : ℕ) = 2 := hc.getVert_injOn' (by simp) (by simp; omega) h02
          omega
        | inr a2 => rw [h1, h2] at hadj12; simp at hadj12
    | inr a0 =>
      cases h1 : c.getVert 1 with
      | inr a1 => rw [h0, h1] at hadj01; simp at hadj01
      | inl u1 =>
        cases h2 : c.getVert 2 with
        | inl u2 => rw [h1, h2] at hadj12; simp at hadj12
        | inr a2 =>
          have hadj23 := c.adj_getVert_succ (show 2 < c.length by omega)
          rcases eq_or_lt_of_le h3 with hlen3 | hlt3
          · have h30 : c.getVert 3 = c.getVert 0 := by
              rw [hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
            rw [h30, h2, h0] at hadj23; simp at hadj23
          · cases h3v : c.getVert 3 with
            | inl u3 =>
              have h13 : c.getVert 1 = c.getVert 3 :=
                h1.trans (Subsingleton.elim u1 u3 ▸ h3v.symm)
              have hne : (1 : ℕ) = 3 :=
                hc.getVert_injOn' (by simp; omega) (by simp; omega) h13
              omega
            | inr a3 => rw [h2, h3v] at hadj23; simp at hadj23

/-- **Harvey--Wood treewidth upper bound**: for every finite graph `G`,
$\mathrm{tw}(G) \le \max\{\Delta(G), |V(G)| - \alpha(G) - 1\}$. -/
theorem treewidth_le_max_maxDegree_card_sub_indepNum_sub_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.treewidth ≤ max G.maxDegree (Fintype.card V - G.indepNum - 1) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let C : Finset V := sᶜ
  by_cases hC : C = ∅
  · have hs_univ : (s : Set V) = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true, Finset.mem_coe]
      by_contra hv
      have hvC : v ∈ C := Finset.mem_compl.mpr hv
      rw [hC] at hvC; exact Finset.notMem_empty v hvC
    have hG_bot : G = ⊥ := eq_bot_iff.mpr fun u v hadj ↦
      hs.isIndepSet (hs_univ ▸ Set.mem_univ u) (hs_univ ▸ Set.mem_univ v) hadj.ne hadj
    rw [SimpleGraph.treewidth_eq_zero_iff.mpr hG_bot]; exact Nat.zero_le _
  · have hC_card : C.card = Fintype.card V - G.indepNum := by rw [Finset.card_compl, hs.card_eq]
    let k : ℕ := max G.maxDegree (Fintype.card V - G.indepNum - 1)
    rw [SimpleGraph.treewidth_le_iff]
    let T : SimpleGraph (Unit ⊕ s) := completeBipartiteGraph Unit s
    let B : Unit ⊕ s → Set V := fun
      | Sum.inl () => (C : Set V)
      | Sum.inr v => insert v.1 (G.neighborSet v.1)
    refine SimpleGraph.HasTreewidthLe.of_finite (T := T) (X := B) ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact isTree_completeBipartiteGraph_unit s
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ s
      · exact ⟨Sum.inr ⟨x, hx⟩, Set.mem_insert x _⟩
      · exact ⟨Sum.inl (), Finset.mem_coe.mpr (Finset.mem_compl.mpr hx)⟩
    · intro u v hadj
      by_cases hu : u ∈ s
      · exact ⟨Sum.inr ⟨u, hu⟩, Set.mem_insert u _, Set.mem_insert_of_mem u hadj⟩
      · by_cases hv : v ∈ s
        · exact ⟨Sum.inr ⟨v, hv⟩, Set.mem_insert_of_mem v hadj.symm, Set.mem_insert v _⟩
        · exact ⟨Sum.inl (), Finset.mem_coe.mpr (Finset.mem_compl.mpr hu),
            Finset.mem_coe.mpr (Finset.mem_compl.mpr hv)⟩
    · intro x
      by_cases hx : x ∈ s
      · have hfiber : {t : Unit ⊕ s | x ∈ B t} = {Sum.inr ⟨x, hx⟩} := by
          ext (_ | v)
          · simp [B, C, hx]
          · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Sum.inr.injEq, Subtype.ext_iff, B,
              Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
            exact ⟨fun h ↦ h.elim Eq.symm fun hadj ↦ absurd hadj (hs.isIndepSet v.2 hx hadj.ne),
              fun h ↦ Or.inl h.symm⟩
        rw [hfiber]; exact SimpleGraph.Preconnected.of_subsingleton
      · have hxC : x ∈ B (Sum.inl ()) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hx)
        have toCenter : ∀ t : {t : Unit ⊕ s | x ∈ B t},
            (T.induce {t : Unit ⊕ s | x ∈ B t}).Reachable ⟨Sum.inl (), hxC⟩ t := by
          rintro ⟨_ | v, _⟩
          · exact .refl _
          · exact SimpleGraph.Adj.reachable (by simp [T])
        exact fun a b ↦ (toCenter a).symm.trans (toCenter b)
    · rintro (_ | v)
      · refine ⟨Set.toFinite _, ?_⟩
        change (C : Set V).ncard ≤ k + 1
        rw [Set.ncard_coe_finset, hC_card]; omega
      · refine ⟨Set.toFinite _, ?_⟩
        change (insert v.1 (G.neighborSet v.1)).ncard ≤ k + 1
        rw [← SimpleGraph.coe_neighborFinset, ← Finset.coe_insert, Set.ncard_coe_finset,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v.1)]
        have hdeg : (G.neighborFinset v.1).card ≤ G.maxDegree := G.degree_le_maxDegree v.1
        omega

end HarveyWood

/-! ### 2. Minimal Tree Decompositions and Balanced Separators -/

section RobertsonSeymour

private def contractBag {V : Type*} {m : ℕ} (B : Fin m → Set V) (x y : Fin m) :
    Quotient (SimpleGraph.edgeSetoid s(x, y)) → Set V :=
  Quotient.lift (fun z ↦ if z = x then B y else B z) fun a b hab ↦ by
    rcases SimpleGraph.edgeSetoid_rel_iff.mp hab with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma contractBag_apply_of_ne {V : Type*} {m : ℕ} (B : Fin m → Set V)
    {x y z : Fin m} (hz : z ≠ x) :
    contractBag B x y (Quotient.mk (SimpleGraph.edgeSetoid s(x, y)) z) = B z := by
  change (if z = x then B y else B z) = B z
  split_ifs with h
  · exact absurd h hz
  · rfl

private lemma contractBag_apply_left {V : Type*} {m : ℕ} (B : Fin m → Set V) (x y : Fin m) :
    contractBag B x y (Quotient.mk (SimpleGraph.edgeSetoid s(x, y)) x) = B y := by
  change (if x = x then B y else B x) = B y
  simp

private lemma subset_contractBag {V : Type*} {m : ℕ} {B : Fin m → Set V}
    {x y : Fin m} (hxy : B x ⊆ B y) (z : Fin m) :
    B z ⊆ contractBag B x y (SimpleGraph.contractProj s(x, y) z) := by
  rw [SimpleGraph.contractProj_def]
  by_cases hz : z = x
  · subst hz
    rw [contractBag_apply_left]
    exact hxy
  · rw [contractBag_apply_of_ne B hz]

private lemma exists_mem_of_mem_contractBag {V : Type*} {m : ℕ} {B : Fin m → Set V}
    {x y : Fin m} {c : Quotient (SimpleGraph.edgeSetoid s(x, y))} {v : V}
    (hv : v ∈ contractBag B x y c) :
    ∃ z : Fin m, v ∈ B z ∧ SimpleGraph.contractProj s(x, y) z = c := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  by_cases hz : z = x
  · subst hz
    rw [contractBag_apply_left] at hv
    exact ⟨y, hv, SimpleGraph.contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)⟩
  · rw [contractBag_apply_of_ne B hz] at hv
    exact ⟨z, hv, rfl⟩

private lemma isTreeDecompositionOfWidthLe_contractEdge {V : Type*} {m : ℕ}
    {G : SimpleGraph V} {T : SimpleGraph (Fin m)} {B : Fin m → Set V} {k : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T B k) {x y : Fin m} (hadj : T.Adj x y)
    (hsub : B x ⊆ B y) :
    G.IsTreeDecompositionOfWidthLe (T.contractEdge s(x, y)) (contractBag B x y) k := by
  rcases hTD with ⟨hdec, hbags⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.isTree_iff]
    refine ⟨hadj.connected_contractEdge_iff.mpr hdec.isTree.connected, ?_⟩
    rw [SimpleGraph.isAcyclic_iff_not_isMinor_completeGraph_fin3]
    intro hmin
    exact (SimpleGraph.isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hdec.isTree.isAcyclic)
      (hmin.trans hadj.isMinor_contractEdge)
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := hdec.exists_mem_of_vertex v
    exact ⟨SimpleGraph.contractProj s(x, y) z, subset_contractBag hsub z hz⟩
  · intro u v huv
    obtain ⟨z, hzu, hzv⟩ := hdec.exists_bag_of_adj huv
    exact ⟨SimpleGraph.contractProj s(x, y) z,
      subset_contractBag hsub z hzu, subset_contractBag hsub z hzv⟩
  · intro v ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    obtain ⟨z₁, hz₁, rfl⟩ := exists_mem_of_mem_contractBag hc₁
    obtain ⟨z₂, hz₂, rfl⟩ := exists_mem_of_mem_contractBag hc₂
    obtain ⟨p⟩ := hdec.preconnected_fiber v ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    have hreach : ∀ {a b : {z : Fin m | v ∈ B z}}
        (_ : (T.induce {z : Fin m | v ∈ B z}).Walk a b),
        ((T.contractEdge s(x, y)).induce {c | v ∈ contractBag B x y c}).Reachable
          ⟨SimpleGraph.contractProj s(x, y) a.1, subset_contractBag hsub a.1 a.2⟩
          ⟨SimpleGraph.contractProj s(x, y) b.1, subset_contractBag hsub b.1 b.2⟩ := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ a₂ _ ha _ ih =>
        by_cases heq :
            SimpleGraph.contractProj s(x, y) a₁.1 = SimpleGraph.contractProj s(x, y) a₂.1
        · exact (Subtype.ext heq :
            (⟨SimpleGraph.contractProj s(x, y) a₁.1, subset_contractBag hsub a₁.1 a₁.2⟩ :
              ↥{c | v ∈ contractBag B x y c}) =
              ⟨SimpleGraph.contractProj s(x, y) a₂.1, subset_contractBag hsub a₂.1 a₂.2⟩) ▸ ih
        · have hadj_c :
              ((T.contractEdge s(x, y)).induce {c | v ∈ contractBag B x y c}).Adj
                ⟨SimpleGraph.contractProj s(x, y) a₁.1, subset_contractBag hsub a₁.1 a₁.2⟩
                ⟨SimpleGraph.contractProj s(x, y) a₂.1, subset_contractBag hsub a₂.1 a₂.2⟩ :=
            SimpleGraph.contractEdge_adj_iff.mpr ⟨heq, a₁.1, a₂.1, ha, rfl, rfl⟩
          exact hadj_c.reachable.trans ih
    exact hreach p
  · intro c
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    by_cases hz : z = x
    · subst hz
      rw [contractBag_apply_left]
      exact hbags y
    · rw [contractBag_apply_of_ne B hz]
      exact hbags z

private lemma exists_minimal_isTreeDecompositionOfWidthLe :
    ∀ m : ℕ, ∀ {V : Type*} {G : SimpleGraph V} {T : SimpleGraph (Fin m)}
      {B : Fin m → Set V} {k : ℕ},
      G.IsTreeDecompositionOfWidthLe T B k →
      ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (B' : Fin n → Set V),
        G.IsTreeDecompositionOfWidthLe T' B' k ∧
        ∀ ⦃x y : Fin n⦄, T'.Adj x y → ¬ B' x ⊆ B' y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V G T B k hTD
    by_cases hmin : ∀ ⦃x y : Fin m⦄, T.Adj x y → ¬ B x ⊆ B y
    · exact ⟨m, T, B, hTD, hmin⟩
    · push Not at hmin
      obtain ⟨x, y, hadj, hsub⟩ := hmin
      have hTD' := isTreeDecompositionOfWidthLe_contractEdge hTD hadj hsub
      let Q := Quotient (SimpleGraph.edgeSetoid s(x, y))
      let _ : Fintype Q := Fintype.ofFinite Q
      let n : ℕ := Fintype.card Q
      let e : Fin n ≃ Q := (Fintype.equivFin Q).symm
      have hTD_fin :
          G.IsTreeDecompositionOfWidthLe ((T.contractEdge s(x, y)).comap e)
            (contractBag B x y ∘ e) k :=
        ⟨hTD'.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }, fun t ↦ hTD'.2 (e t)⟩
      have hcard_lt : n < m := by
        have hq := hadj.natCard_quotient_edgeSetoid_add_one
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hq
        exact Nat.lt_of_succ_le (hq ▸ le_rfl)
      exact ih n hcard_lt hTD_fin

private def walkFromOne {I : Type*} {T : SimpleGraph I} (f : I → I)
    (hf : ∀ u, T.Adj u (f u)) (w : I) : ∀ k : ℕ, T.Walk (f w) (f^[k + 1] w)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => (walkFromOne f hf w k).concat (by
      rw [Function.iterate_succ_apply' f (k + 1)]
      exact hf (f^[k + 1] w))

private lemma walkFromOne_support {I : Type*} {T : SimpleGraph I} (f : I → I)
    (hf : ∀ u, T.Adj u (f u)) (w : I) (k : ℕ) :
    (walkFromOne f hf w k).support = (List.range (k + 1)).map (fun j ↦ f^[j + 1] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkFromOne, SimpleGraph.Walk.support_concat, ih, List.range_succ, List.map_append,
      List.map_cons, List.map_nil]

private lemma walkFromOne_edges {I : Type*} {T : SimpleGraph I} (f : I → I)
    (hf : ∀ u, T.Adj u (f u)) (w : I) (k : ℕ) :
    ∀ e ∈ (walkFromOne f hf w k).edges, ∃ j < k, e = s(f^[j + 1] w, f^[j + 2] w) := by
  induction k with
  | zero =>
    intro e he
    simp [walkFromOne] at he
  | succ k ih =>
    intro e he
    simp only [walkFromOne, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨j, hj, rfl⟩ := ih e he
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, by rw [Function.iterate_succ_apply' f (k + 1)]⟩

private lemma exists_apply_apply_eq_of_isAcyclic {I : Type*} [Finite I] [Nonempty I]
    {T : SimpleGraph I} (hT : T.IsAcyclic) (f : I → I) (hf : ∀ u, T.Adj u (f u)) :
    ∃ u, f (f u) = u := by
  let _ : Fintype I := Fintype.ofFinite I
  by_contra! hne2
  let u₀ : I := Classical.arbitrary I
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card I + 1) ↦ f^[k.1] u₀) (by simp)
  have hS : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, f^[i + d] u₀ = f^[i] u₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨b.1 - a.1, by omega, a.1, by rw [Nat.add_sub_of_le hlt.le]; exact heq.symm⟩
    · exact ⟨a.1 - b.1, by omega, b.1, by rw [Nat.add_sub_of_le hgt.le]; exact heq⟩
  classical
  let m : ℕ := Nat.find hS
  obtain ⟨hm_pos, i₀, hi₀⟩ := Nat.find_spec hS
  let w : I := f^[i₀] u₀
  have hw_add (k : ℕ) : f^[k] w = f^[i₀ + k] u₀ := by
    rw [← Function.iterate_add_apply, add_comm]
  have hwm : f^[m] w = w := by rw [hw_add, hi₀]
  have hm1 : m ≠ 1 := fun h ↦ (hf w).ne (by simpa [h] using hwm.symm)
  have hm2 : m ≠ 2 := fun h ↦ hne2 w (by simpa [h, Function.iterate_succ_apply'] using hwm)
  have hm3 : 3 ≤ m := by omega
  have hinj : ∀ a b : ℕ, a < m → b < m → f^[a + 1] w = f^[b + 1] w → a = b := by
    intro a b ha hb hab_eq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hper : f^[(i₀ + (a + 1)) + (b - a)] u₀ = f^[i₀ + (a + 1)] u₀ := by
        rw [show (i₀ + (a + 1)) + (b - a) = i₀ + (b + 1) by omega, ← hw_add, ← hw_add]
        exact hab_eq.symm
      exact absurd ⟨by omega, i₀ + (a + 1), hper⟩ (Nat.find_min hS (by omega : b - a < m))
    · rfl
    · have hper : f^[(i₀ + (b + 1)) + (a - b)] u₀ = f^[i₀ + (b + 1)] u₀ := by
        rw [show (i₀ + (b + 1)) + (a - b) = i₀ + (a + 1) by omega, ← hw_add, ← hw_add]
        exact hab_eq
      exact absurd ⟨by omega, i₀ + (b + 1), hper⟩ (Nat.find_min hS (by omega : a - b < m))
  have hm_eq : m - 1 + 1 = m := by omega
  let p : T.Walk (f w) w := (walkFromOne f hf w (m - 1)).copy rfl (hm_eq ▸ hwm)
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, walkFromOne_support, hm_eq]
    exact (List.nodup_range (n := m)).map_on fun a ha b hb ↦
      hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb)
  have hedge_notMem : s(w, f w) ∉ p.edges := by
    intro hedge
    rw [SimpleGraph.Walk.edges_copy] at hedge
    obtain ⟨j, hj, hj_eq⟩ := walkFromOne_edges f hf w (m - 1) s(w, f w) hedge
    rcases Sym2.eq_iff.mp hj_eq with ⟨hwj1, _⟩ | ⟨hwj2, hfwj1⟩
    · have hper : f^[i₀ + (j + 1)] u₀ = f^[i₀] u₀ := by rw [← hw_add]; exact hwj1.symm
      exact Nat.find_min hS (by omega : j + 1 < m) ⟨by omega, i₀, hper⟩
    · have hj0 : j = 0 := (hinj 0 j (by omega) (by omega) (by simpa using hfwj1)).symm
      subst hj0
      exact hne2 w (by simpa [Function.iterate_succ_apply'] using hwj2.symm)
  exact hT _ ((SimpleGraph.Walk.cons_isCycle_iff p (hf w)).mpr ⟨hp_path, hedge_notMem⟩)

private def treeSide {I : Type*} {T : SimpleGraph I} {t₁ t₂ : I} (hadj : T.Adj t₁ t₂) : Set I :=
  {u : I | ∃ h : u ≠ t₂, (T.induce ({t₂}ᶜ : Set I)).Reachable ⟨t₁, hadj.ne⟩ ⟨u, h⟩}

private lemma mem_treeSide_self {I : Type*} {T : SimpleGraph I} {t₁ t₂ : I}
    (hadj : T.Adj t₁ t₂) : t₁ ∈ treeSide hadj :=
  ⟨hadj.ne, .refl _⟩

private lemma treeSide_disjoint {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t₁ t₂ : I} (hadj : T.Adj t₁ t₂) :
    Disjoint (treeSide hadj) (treeSide hadj.symm) := by
  classical
  rw [Set.disjoint_left]
  rintro u ⟨hu₂, ⟨p₁⟩⟩ ⟨hu₁, ⟨p₂⟩⟩
  let q₁ : T.Walk t₁ u := p₁.map (SimpleGraph.Embedding.induce ({t₂}ᶜ : Set I)).toHom
  let q₂ : T.Walk u t₂ := p₂.reverse.map (SimpleGraph.Embedding.induce ({t₁}ᶜ : Set I)).toHom
  let r : T.Path t₁ t₂ := (q₁.append q₂).toPath
  let edgePath : T.Path t₁ t₂ :=
    ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
      by simp [SimpleGraph.Walk.isPath_def, hadj.ne]⟩
  have hr_eq : (r : T.Walk t₁ t₂) = edgePath :=
    (hT.existsUnique_path t₁ t₂).unique r.2 edgePath.2
  have hedge_mem : s(t₁, t₂) ∈ (r : T.Walk t₁ t₂).edges := by rw [hr_eq]; simp [edgePath]
  have hedge_app := SimpleGraph.Walk.edges_toPath_subset_edges (q₁.append q₂) hedge_mem
  rw [SimpleGraph.Walk.edges_append, List.mem_append] at hedge_app
  rcases hedge_app with h1 | h2
  · have ht₂_supp := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h1
    change t₂ ∈ (p₁.map (SimpleGraph.Embedding.induce ({t₂}ᶜ : Set I)).toHom).support at ht₂_supp
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ht₂_supp
    obtain ⟨z, _, hz⟩ := ht₂_supp
    exact z.2 (Set.mem_singleton_iff.mpr hz)
  · have ht₁_supp := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h2
    change t₁ ∈ (p₂.reverse.map (SimpleGraph.Embedding.induce ({t₁}ᶜ : Set I)).toHom).support
      at ht₁_supp
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ht₁_supp
    obtain ⟨z, _, hz⟩ := ht₁_supp
    exact z.2 (Set.mem_singleton_iff.mpr hz)

private lemma walk_support_eq_cons_tail {I : Type*} {T : SimpleGraph I} {a b : I}
    (w : T.Walk a b) : w.support = a :: w.support.tail := by
  cases w <;> rfl

private lemma notMem_support_dropUntil {I : Type*} [DecidableEq I] {T : SimpleGraph I}
    {t₁ t₂ u : I} (hne : t₁ ≠ t₂) {p : T.Walk t₁ u} (hp : p.IsPath) (ht₂ : t₂ ∈ p.support) :
    t₁ ∉ (p.dropUntil t₂ ht₂).support := by
  intro hmem
  have hsupp :
      p.support = (p.takeUntil t₂ ht₂).support ++ (p.dropUntil t₂ ht₂).support.tail := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec p ht₂]
    rw [SimpleGraph.Walk.support_append]
  have hnodup := hp.support_nodup
  rw [hsupp] at hnodup
  rw [walk_support_eq_cons_tail, List.mem_cons] at hmem
  rcases hmem with rfl | htail
  · exact hne rfl
  · exact (List.disjoint_of_nodup_append hnodup)
      (p.takeUntil t₂ ht₂).start_mem_support htail

private lemma treeSide_union {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t₁ t₂ : I} (hadj : T.Adj t₁ t₂) (u : I) :
    u ∈ treeSide hadj ∨ u ∈ treeSide hadj.symm := by
  classical
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path t₁ u
  by_cases ht₂p : t₂ ∈ p.support
  · right
    have ht₁q : t₁ ∉ (p.dropUntil t₂ ht₂p).support :=
      notMem_support_dropUntil hadj.ne hp ht₂p
    have hu₁ : u ≠ t₁ := fun h ↦ ht₁q (h ▸ (p.dropUntil t₂ ht₂p).end_mem_support)
    exact ⟨hu₁, ⟨(p.dropUntil t₂ ht₂p).induce ({t₁}ᶜ : Set I)
      fun z hz hzt₁ ↦ ht₁q (hzt₁ ▸ hz)⟩⟩
  · left
    have hu₂ : u ≠ t₂ := fun h ↦ ht₂p (h ▸ p.end_mem_support)
    exact ⟨hu₂, ⟨p.induce ({t₂}ᶜ : Set I) fun z hz hzt₂ ↦ ht₂p (hzt₂ ▸ hz)⟩⟩

private lemma bag_inter_subset_of_treeSide {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} (hTD : G.IsTreeDecomposition T B) {t₁ t₂ : I} (hadj : T.Adj t₁ t₂)
    {u₁ u₂ : I} (hu₁ : u₁ ∈ treeSide hadj) (hu₂ : u₂ ∈ treeSide hadj.symm) :
    B u₁ ∩ B u₂ ⊆ B t₁ ∩ B t₂ := by
  rcases hu₁ with ⟨hu₁₂, ⟨p₁⟩⟩
  rcases hu₂ with ⟨hu₂₁, ⟨p₂⟩⟩
  intro v ⟨hv₁, hv₂⟩
  obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path u₁ u₂
  have ht₂_supp : t₂ ∈ p.support := by
    by_contra ht₂_not
    have hu₂₂ : u₂ ≠ t₂ := fun h ↦ ht₂_not (h ▸ p.end_mem_support)
    let p' : (T.induce ({t₂}ᶜ : Set I)).Walk ⟨u₁, hu₁₂⟩ ⟨u₂, hu₂₂⟩ :=
      p.induce ({t₂}ᶜ : Set I) fun z hz hzt₂ ↦ ht₂_not (hzt₂ ▸ hz)
    exact Set.disjoint_left.mp (treeSide_disjoint hTD.isTree hadj)
      ⟨hu₂₂, ⟨p₁.append p'⟩⟩ ⟨hu₂₁, ⟨p₂⟩⟩
  have ht₁_supp : t₁ ∈ p.support := by
    by_contra ht₁_not
    have hu₁₁ : u₁ ≠ t₁ := fun h ↦ ht₁_not (h ▸ p.start_mem_support)
    let p' : (T.induce ({t₁}ᶜ : Set I)).Walk ⟨u₂, hu₂₁⟩ ⟨u₁, hu₁₁⟩ :=
      p.reverse.induce ({t₁}ᶜ : Set I) fun z hz hzt₁ ↦
        ht₁_not (hzt₁ ▸ List.mem_reverse.mp (SimpleGraph.Walk.support_reverse p ▸ hz))
    exact Set.disjoint_left.mp (treeSide_disjoint hTD.isTree hadj)
      ⟨hu₁₂, ⟨p₁⟩⟩ ⟨hu₁₁, ⟨p₂.append p'⟩⟩
  have hpath := (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
    (hTD.preconnected_fiber v)) hv₁ hv₂ hp
  exact ⟨hpath ht₁_supp, hpath ht₂_supp⟩

private lemma compl_union_eq_sdiff_union {V : Type*} {P₀ V₁ V₂ Y : Set V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = P₀ᶜ) (hY_sub : Y ⊆ V₁) :
    (P₀ ∪ Y)ᶜ = (V₁ \ Y) ∪ V₂ := by
  ext x
  have hx_univ : x ∈ V₁ ∨ x ∈ V₂ ↔ x ∉ P₀ := by
    rw [← Set.mem_union, huniv, Set.mem_compl_iff]
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
  refine ⟨fun ⟨hxP₀, hxY⟩ ↦ ?_, ?_⟩
  · rcases hx_univ.mpr hxP₀ with hx1 | hx2
    · exact Or.inl ⟨hx1, hxY⟩
    · exact Or.inr hx2
  · rintro (⟨hx1, hxY⟩ | hx2)
    · exact ⟨(hx_univ.mp (Or.inl hx1)), hxY⟩
    · exact ⟨(hx_univ.mp (Or.inr hx2)), fun hxY ↦ Set.disjoint_left.mp hdisj (hY_sub hxY) hx2⟩

private lemma ncard_sub_le_of_compl_lt {V : Type*} [Finite V] {B_t P₀ V₁ V₂ S_t : Set V}
    (hP₀_sub : P₀ ⊆ B_t) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = P₀ᶜ)
    (hD_sub : B_t \ P₀ ⊆ V₁) (hS_sub : S_t ⊆ V₂)
    (hlt : (B_tᶜ : Set V).ncard < 2 * S_t.ncard) :
    V₁.ncard - V₂.ncard ≤ (B_t \ P₀).ncard := by
  let D := B_t \ P₀
  change V₁.ncard - V₂.ncard ≤ D.ncard
  have hBc_eq : B_tᶜ = (V₁ \ D) ∪ V₂ := by
    rw [← Set.union_sdiff_cancel hP₀_sub]
    exact compl_union_eq_sdiff_union hdisj huniv hD_sub
  have hBc_card : (B_tᶜ : Set V).ncard = (V₁ \ D).ncard + V₂.ncard := by
    rw [hBc_eq, Set.ncard_union_eq (hdisj.mono_left Set.sdiff_subset)
      (Set.toFinite _) (Set.toFinite _)]
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hD_sub (Set.toFinite _)
  have hS_le := Set.ncard_le_ncard hS_sub (Set.toFinite _)
  have hlt' : (V₁ \ D).ncard + V₂.ncard < 2 * S_t.ncard := hBc_card ▸ hlt
  have hD_eq : D.ncard = (B_t \ P₀).ncard := rfl
  have hdiff_eq : (V₁ \ D).ncard = (V₁ \ (B_t \ P₀)).ncard := rfl
  omega

private lemma exists_subset_balanced_of_partition {V : Type*} [Finite V] {G : SimpleGraph V}
    {B_t P₀ V₁ V₂ : Set V}
    (hP₀_sub : P₀ ⊆ B_t)
    (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = P₀ᶜ)
    (hno_edge : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v)
    (hD_sub : B_t \ P₀ ⊆ V₁)
    (hle : V₂.ncard ≤ V₁.ncard)
    (hdiff : V₁.ncard - V₂.ncard ≤ (B_t \ P₀).ncard) :
    ∃ P ⊆ B_t, ∀ c : (G.induce Pᶜ).ConnectedComponent,
      2 * Nat.card c ≤ (Pᶜ : Set V).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let D_fin : Finset V := (B_t \ P₀).toFinset
  have hD_card : V₁.ncard - V₂.ncard ≤ D_fin.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    exact hdiff
  obtain ⟨S_fin, hSD, hS_card⟩ := Finset.exists_subset_card_eq hD_card
  let S : Set V := (S_fin : Set V)
  have hS_sub_D : S ⊆ B_t \ P₀ := fun x hx ↦ (Set.mem_toFinset).mp (hSD hx)
  have hS_sub_V₁ : S ⊆ V₁ := hS_sub_D.trans hD_sub
  have hS_ncard : S.ncard = V₁.ncard - V₂.ncard := by
    rw [Set.ncard_coe_finset, hS_card]
  let P : Set V := P₀ ∪ S
  refine ⟨P, Set.union_subset hP₀_sub (hS_sub_D.trans Set.sdiff_subset), fun c ↦ ?_⟩
  have hdisj_sdiff_V₂ : Disjoint (V₁ \ S) V₂ := hdisj.mono_left Set.sdiff_subset
  have hPc_eq : Pᶜ = (V₁ \ S) ∪ V₂ := compl_union_eq_sdiff_union hdisj huniv hS_sub_V₁
  have hPc_ncard : (Pᶜ : Set V).ncard = 2 * V₂.ncard := by
    rw [hPc_eq, Set.ncard_union_eq hdisj_sdiff_V₂ (Set.toFinite _) (Set.toFinite _)]
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hS_sub_V₁ (Set.toFinite _)
    omega
  let K : Set V := Subtype.val '' c.supp
  have hc_card : Nat.card c = K.ncard := by
    rw [← c.ncard_supp, Set.ncard_image_of_injective c.supp Subtype.coe_injective]
  have hK_split : K ⊆ V₁ \ S ∨ K ⊆ V₂ := by
    by_contra! hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    obtain ⟨x, hxK, hxV₂⟩ := Set.not_subset.mp hnot2
    obtain ⟨⟨x, hxP⟩, hxc, rfl⟩ := hxK
    have hxPc : x ∈ (V₁ \ S) ∪ V₂ := hPc_eq ▸ hxP
    have hxV₁ : x ∈ V₁ := (hxPc.resolve_right hxV₂).1
    apply hnot1
    intro y hyK
    obtain ⟨⟨y, hyP⟩, hyc, rfl⟩ := hyK
    have hyPc : y ∈ (V₁ \ S) ∪ V₂ := hPc_eq ▸ hyP
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
    have hwalk_V₁ : ∀ {a b : ↥Pᶜ},
        (G.induce Pᶜ).Walk a b → a.1 ∈ V₁ → b.1 ∈ V₁ := by
      intro a b q' haV₁
      induction q' with
      | nil => exact haV₁
      | @cons a₁ a₂ _ hadj _ ih =>
        have ha₂Pc : a₂.1 ∈ (V₁ \ S) ∪ V₂ := hPc_eq ▸ a₂.2
        have ha₂V₁ : a₂.1 ∈ V₁ := by
          rcases ha₂Pc with ⟨ha₂V₁, _⟩ | ha₂V₂
          · exact ha₂V₁
          · exact False.elim (hno_edge haV₁ ha₂V₂ hadj)
        exact ih ha₂V₁
    have hyV₁ : y ∈ V₁ := hwalk_V₁ q hxV₁
    exact hyPc.resolve_right fun hyV₂ ↦ Set.disjoint_left.mp hdisj hyV₁ hyV₂
  rw [hc_card, hPc_ncard]
  rcases hK_split with hKV₁ | hKV₂
  · have hle_sdiff := Set.ncard_le_ncard hKV₁ (Set.toFinite _)
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hS_sub_V₁ (Set.toFinite _)
    omega
  · have hle_V₂ := Set.ncard_le_ncard hKV₂ (Set.toFinite _)
    omega

private lemma exists_balanced_separator_of_isTreeDecomposition
    {V I : Type*} [Finite V] [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} (hTD : G.IsTreeDecomposition T B) :
    ∃ t : I, ∃ P ⊆ B t, ∀ c : (G.induce Pᶜ).ConnectedComponent,
      2 * Nat.card c ≤ (Pᶜ : Set V).ncard := by
  classical
  by_contra! h_neg
  have hcomp : ∀ t : I, ∃ c : (G.induce (B t)ᶜ).ConnectedComponent,
      ((B t)ᶜ : Set V).ncard < 2 * Nat.card c := fun t ↦ h_neg t (B t) Set.Subset.rfl
  choose c_of hc_of using hcomp
  let S_of : I → Set V := fun t ↦ Subtype.val '' (c_of t).supp
  have hS_sub : ∀ t : I, S_of t ⊆ (B t)ᶜ := by
    rintro t _ ⟨⟨v, hv⟩, _, rfl⟩
    exact hv
  have hS_ne : ∀ t : I, (S_of t).Nonempty := by
    intro t
    obtain ⟨⟨v, hv⟩, hvc⟩ := (c_of t).nonempty_supp
    exact ⟨v, ⟨v, hv⟩, hvc, rfl⟩
  have hS_conn : ∀ t : I, (G.induce (S_of t)).Connected := by
    intro t
    let φ : ((G.induce (B t)ᶜ).induce (c_of t).supp) ≃g G.induce (S_of t) :=
      { toEquiv := Equiv.Set.image Subtype.val (c_of t).supp Subtype.coe_injective
        map_rel_iff' := Iff.rfl }
    exact φ.connected_iff.mp
      (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp (c_of t)).prop
  have hF_sub : ∀ t : I, SimpleGraph.bagFiber B (S_of t) ⊆ ({t}ᶜ : Set I) := by
    intro t u hu heq
    rw [heq] at hu
    obtain ⟨v, hvB, hvS⟩ := (SimpleGraph.mem_bagFiber_iff).mp hu
    exact hS_sub t hvS hvB
  have hF_ne : ∀ t : I, (SimpleGraph.bagFiber B (S_of t)).Nonempty :=
    fun t ↦ hTD.bagFiber_nonempty (hS_ne t)
  let nbrOf (t : I) : ↥(T.neighborSet t) :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t).symm
      ((T.induce ({t}ᶜ : Set I)).connectedComponentMk
        ⟨(hF_ne t).some, hF_sub t (hF_ne t).some_mem⟩)
  let f : I → I := fun t ↦ (nbrOf t).1
  have hf_adj : ∀ t : I, T.Adj t (f t) := fun t ↦ (nbrOf t).2
  have hS_reach : ∀ (t : I) (v : V), v ∈ S_of t →
      ∃ u : I, v ∈ B u ∧ ∃ h : u ≠ t,
        (T.induce ({t}ᶜ : Set I)).Reachable ⟨f t, (hf_adj t).ne.symm⟩ ⟨u, h⟩ := by
    intro t v hvS
    obtain ⟨u, huB⟩ := hTD.exists_mem_of_vertex v
    have huF : u ∈ SimpleGraph.bagFiber B (S_of t) :=
      (SimpleGraph.mem_bagFiber_iff).mpr ⟨v, huB, hvS⟩
    have hut : u ≠ t := hF_sub t huF
    refine ⟨u, huB, hut, ?_⟩
    have hF_conn := (hTD.connected_bagFiber (hS_conn t)).preconnected
    obtain ⟨p⟩ := hF_conn ⟨(hF_ne t).some, (hF_ne t).some_mem⟩ ⟨u, huF⟩
    have hreach_u₀ :
        (T.induce ({t}ᶜ : Set I)).Reachable
          ⟨(hF_ne t).some, hF_sub t (hF_ne t).some_mem⟩ ⟨u, hut⟩ :=
      SimpleGraph.Reachable.map (T.induceHomOfLE (hF_sub t)).toHom ⟨p⟩
    have hcomp_eq :
        (T.induce ({t}ᶜ : Set I)).connectedComponentMk ⟨f t, (hf_adj t).ne.symm⟩ =
          (T.induce ({t}ᶜ : Set I)).connectedComponentMk
            ⟨(hF_ne t).some, hF_sub t (hF_ne t).some_mem⟩ := by
      have happ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply
        hTD.isTree t (nbrOf t)
      rw [Equiv.apply_symm_apply] at happ
      exact happ.symm
    exact (SimpleGraph.ConnectedComponent.eq.mp hcomp_eq).trans hreach_u₀
  have : Nonempty I := hTD.isTree.connected.nonempty
  obtain ⟨t₁, ht₁⟩ := exists_apply_apply_eq_of_isAcyclic hTD.isTree.isAcyclic f hf_adj
  let t₂ : I := f t₁
  have hadj₁₂ : T.Adj t₁ t₂ := hf_adj t₁
  have hf₂ : f t₂ = t₁ := ht₁
  let P₀ : Set V := B t₁ ∩ B t₂
  let V₁ : Set V := (⋃ u ∈ treeSide hadj₁₂, B u) \ P₀
  let V₂ : Set V := (⋃ u ∈ treeSide hadj₁₂.symm, B u) \ P₀
  have hV_disj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    rintro v ⟨hv₁U, hv₁P⟩ ⟨hv₂U, _⟩
    obtain ⟨u₁, hu₁, hvu₁⟩ := Set.mem_iUnion₂.mp hv₁U
    obtain ⟨u₂, hu₂, hvu₂⟩ := Set.mem_iUnion₂.mp hv₂U
    exact hv₁P (bag_inter_subset_of_treeSide hTD hadj₁₂ hu₁ hu₂ ⟨hvu₁, hvu₂⟩)
  have hV_univ : V₁ ∪ V₂ = P₀ᶜ := by
    ext v
    simp only [Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro (⟨_, hvP⟩ | ⟨_, hvP⟩) <;> exact hvP
    · intro hvP
      obtain ⟨u, hvu⟩ := hTD.exists_mem_of_vertex v
      rcases treeSide_union hTD.isTree hadj₁₂ u with hu₁ | hu₂
      · exact Or.inl ⟨Set.mem_biUnion hu₁ hvu, hvP⟩
      · exact Or.inr ⟨Set.mem_biUnion hu₂ hvu, hvP⟩
  have hno_edge : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v := by
    rintro u v ⟨huU, huP⟩ ⟨hvU, hvP⟩ hadj
    obtain ⟨u₁, hu₁, huu₁⟩ := Set.mem_iUnion₂.mp huU
    obtain ⟨u₂, hu₂, hvu₂⟩ := Set.mem_iUnion₂.mp hvU
    obtain ⟨w, huw, hvw⟩ := hTD.exists_bag_of_adj hadj
    rcases treeSide_union hTD.isTree hadj₁₂ w with hw₁ | hw₂
    · exact hvP (bag_inter_subset_of_treeSide hTD hadj₁₂ hw₁ hu₂ ⟨hvw, hvu₂⟩)
    · exact huP (bag_inter_subset_of_treeSide hTD hadj₁₂ hu₁ hw₂ ⟨huu₁, huw⟩)
  have hS₁_sub : S_of t₁ ⊆ V₂ := by
    intro v hvS
    have hvP : v ∉ P₀ := fun hvP ↦ hS_sub t₁ hvS hvP.1
    obtain ⟨u, hvu, hu_ne, hreach⟩ := hS_reach t₁ v hvS
    exact ⟨Set.mem_biUnion (⟨hu_ne, hreach⟩ : u ∈ treeSide hadj₁₂.symm) hvu, hvP⟩
  have hS₂_sub : S_of t₂ ⊆ V₁ := by
    intro v hvS
    have hvP : v ∉ P₀ := fun hvP ↦ hS_sub t₂ hvS hvP.2
    obtain ⟨u, hvu, hu_ne, hreach⟩ := hS_reach t₂ v hvS
    have hreach' :
        (T.induce ({t₂}ᶜ : Set I)).Reachable ⟨t₁, hadj₁₂.ne⟩ ⟨u, hu_ne⟩ := by
      simpa [hf₂] using hreach
    exact ⟨Set.mem_biUnion (⟨hu_ne, hreach'⟩ : u ∈ treeSide hadj₁₂) hvu, hvP⟩
  have hD₁_sub : B t₁ \ P₀ ⊆ V₁ := fun v ⟨hvB, hvP⟩ ↦
    ⟨Set.mem_biUnion (mem_treeSide_self hadj₁₂) hvB, hvP⟩
  have hD₂_sub : B t₂ \ P₀ ⊆ V₂ := fun v ⟨hvB, hvP⟩ ↦
    ⟨Set.mem_biUnion (mem_treeSide_self hadj₁₂.symm) hvB, hvP⟩
  have hlt₁ : ((B t₁)ᶜ : Set V).ncard < 2 * (S_of t₁).ncard := by
    have h := hc_of t₁
    rwa [← (c_of t₁).ncard_supp, ← Set.ncard_image_of_injective _ Subtype.coe_injective] at h
  have hlt₂ : ((B t₂)ᶜ : Set V).ncard < 2 * (S_of t₂).ncard := by
    have h := hc_of t₂
    rwa [← (c_of t₂).ncard_supp, ← Set.ncard_image_of_injective _ Subtype.coe_injective] at h
  have hdiff₁ : V₁.ncard - V₂.ncard ≤ (B t₁ \ P₀).ncard :=
    ncard_sub_le_of_compl_lt Set.inter_subset_left hV_disj hV_univ hD₁_sub hS₁_sub hlt₁
  have hdiff₂ : V₂.ncard - V₁.ncard ≤ (B t₂ \ P₀).ncard :=
    ncard_sub_le_of_compl_lt Set.inter_subset_right hV_disj.symm
      (Set.union_comm V₂ V₁ ▸ hV_univ) hD₂_sub hS₂_sub hlt₂
  rcases le_total V₂.ncard V₁.ncard with hle | hle
  · obtain ⟨P, hPB, hPbal⟩ := exists_subset_balanced_of_partition
      Set.inter_subset_left hV_disj hV_univ hno_edge hD₁_sub hle hdiff₁
    obtain ⟨c, hc⟩ := h_neg t₁ P hPB
    have := hPbal c
    omega
  · obtain ⟨P, hPB, hPbal⟩ := exists_subset_balanced_of_partition
      Set.inter_subset_right hV_disj.symm (Set.union_comm V₂ V₁ ▸ hV_univ)
      (fun u v hu hv hadj ↦ hno_edge hv hu hadj.symm) hD₂_sub hle hdiff₂
    obtain ⟨c, hc⟩ := h_neg t₂ P hPB
    have := hPbal c
    omega

/-- **Robertson--Seymour minimal decomposition and balanced separator lemma**: every finite graph
`G` admits a tree decomposition `(T, B)` on `Fin n` of width at most `G.treewidth` in which no bag
of an adjacent tree node is contained in its neighbor's bag, together with a tree node `t` and a
subset `P ⊆ B t` of cardinality at most `G.treewidth + 1` such that every connected component of
`G.induce Pᶜ` has at most half of the vertices of `Pᶜ`. -/
theorem exists_treeDecomposition_minimal_and_balanced_separator
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B : Fin n → Set V) (t : Fin n) (P : Set V),
      G.IsTreeDecompositionOfWidthLe T B G.treewidth ∧
      (∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y) ∧
      P ⊆ B t ∧
      P.ncard ≤ G.treewidth + 1 ∧
      ∀ c : (G.induce Pᶜ).ConnectedComponent,
        2 * Nat.card c ≤ (Pᶜ : Set V).ncard := by
  obtain ⟨m, T₀, B₀, hTD₀⟩ := G.hasTreewidthLe_treewidth
  obtain ⟨n, T, B, hTD, hmin⟩ := exists_minimal_isTreeDecompositionOfWidthLe m hTD₀
  obtain ⟨t, P, hPB, hPbal⟩ := exists_balanced_separator_of_isTreeDecomposition hTD.1
  have hP_card : P.ncard ≤ G.treewidth + 1 :=
    (Set.ncard_le_ncard hPB (hTD.2 t).1).trans (hTD.2 t).2
  exact ⟨n, T, B, t, P, hTD, hmin, hPB, hP_card, hPbal⟩

/-- **Exact-width minimal decomposition and balanced separator corollary**:
the minimal tree decomposition `(T, B)` has width strictly equal to `G.treewidth` (in particular,
when `0 < G.treewidth`, it is not a tree decomposition of width at most `G.treewidth - 1`). -/
theorem exists_treeDecomposition_exact_width_minimal_and_balanced_separator
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B : Fin n → Set V) (t : Fin n) (P : Set V),
      G.IsTreeDecompositionOfWidthLe T B G.treewidth ∧
      (0 < G.treewidth → ¬ G.IsTreeDecompositionOfWidthLe T B (G.treewidth - 1)) ∧
      (∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y) ∧
      P ⊆ B t ∧
      P.ncard ≤ G.treewidth + 1 ∧
      ∀ c : (G.induce Pᶜ).ConnectedComponent,
        2 * Nat.card c ≤ (Pᶜ : Set V).ncard := by
  obtain ⟨n, T, B, t, P, hTD, hmin, hPB, hP_card, hPbal⟩ :=
    exists_treeDecomposition_minimal_and_balanced_separator G
  refine ⟨n, T, B, t, P, hTD, fun hpos hTD_lt ↦ ?_, hmin, hPB, hP_card, hPbal⟩
  have hle : G.treewidth ≤ G.treewidth - 1 :=
    SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_finite hTD_lt)
  omega

/-- Non-vacuity witness for Lemma 2.5 on the $4$-cycle `SimpleGraph.cycleGraph 4` (which has
treewidth $2$). -/
theorem exists_balanced_separator_cycleGraph_four :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (B : Fin n → Set (Fin 4)) (t : Fin n) (P : Set (Fin 4)),
      (SimpleGraph.cycleGraph 4).IsTreeDecompositionOfWidthLe T B 2 ∧
      ¬ (SimpleGraph.cycleGraph 4).IsTreeDecompositionOfWidthLe T B 1 ∧
      (∀ ⦃x y : Fin n⦄, T.Adj x y → ¬ B x ⊆ B y) ∧
      P ⊆ B t ∧
      P.ncard ≤ 3 ∧
      ∀ c : ((SimpleGraph.cycleGraph 4).induce Pᶜ).ConnectedComponent,
        2 * Nat.card c ≤ (Pᶜ : Set (Fin 4)).ncard := by
  obtain ⟨n, T, B, t, P, hTD, hexact, hmin, hPB, hP_card, hPbal⟩ :=
    exists_treeDecomposition_exact_width_minimal_and_balanced_separator (SimpleGraph.cycleGraph 4)
  rw [SimpleGraph.treewidth_cycleGraph_four] at hTD hexact hP_card
  exact ⟨n, T, B, t, P, hTD, hexact (by decide), hmin, hPB, hP_card, hPbal⟩

end RobertsonSeymour

end Papers.arxiv_2405_11584
