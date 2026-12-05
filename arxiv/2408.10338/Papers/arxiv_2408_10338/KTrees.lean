module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.KTreesColoring

import Mathlib.Tactic.Linarith

/-!
# Deterministic Logarithmic-Space Canonization and Isomorphism for `k`-Trees (§4.2, Theorem 4)

This module completes the formalization of Section 4.2 (`main.tex:566-688`):

* **Part 1 (LogSpace `k`-tree recognition)**: exact characterization
  `isKTreeBool_eq_true_iff : isKTreeBool k G = true ↔ G.induced.IsInductiveKTree k` for `1 ≤ k`,
  combining `kTreeCliqueTree_isTreeDecomposition` with leaf-peeling induction on
  `kTreeCliqueTree`.
* **Part 2 (Theorem 4, `ADKK12`, `main.tex:686-688`)**: deterministic logarithmic-space
  canonization `kTreeCanon k` (`kTreeCanon_computableInLogSpace`, `kTreeCanon_completeInvariant`),
  membership `kTreeIsomorphism_mem_L : KTreeIsomorphism k ∈ Cslib.Complexity.L encGraphIsomorphism`,
  and concrete non-vacuity witness `kTreeIsomorphism_witness` (`K_4 - e` as a `2`-tree).
-/

public section

namespace Papers.arxiv_2408_10338

open SimpleGraph Set Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Deterministic LogSpace `k`-Tree Recognition (`isKTreeBool_eq_true_iff`) -/

private theorem isCompleteGraphBool_eq_true_iff (G : Graph) :
    isCompleteGraphBool G = true ↔ G.induced = ⊤ := by
  rw [isCompleteGraphBool_eq]
  dsimp only
  set L := G.vertices.length
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro hno
    ext u v
    simp only [SimpleGraph.top_adj]
    constructor
    · exact fun hadj => hadj.ne
    · intro hne
      have hne_i : firstVertOf G u ≠ firstVertOf G v := (firstVertOf_injective G).ne hne
      have hpair : ∃ a b : {x // x ∈ G.vertices},
          firstVertOf G a < firstVertOf G b ∧ (G.induced.Adj a b → G.induced.Adj u v) := by
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · exact ⟨u, v, hlt, id⟩
        · exact ⟨v, u, hgt, SimpleGraph.Adj.symm⟩
      obtain ⟨a, b, hlt, himp⟩ := hpair
      have ha_lt : firstVertOf G a < L := firstVertOf_lt G a
      have hb_lt : firstVertOf G b < L := firstVertOf_lt G b
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) ha_lt
      let idx := firstVertOf G a * L + firstVertOf G b
      have hdiv : idx / L = firstVertOf G a := by
        dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hb_lt,
          Nat.add_zero]
      have hmod : idx % L = firstVertOf G b := by
        dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
      have hidx_lt : idx < L * L := by
        have : (firstVertOf G a + 1) * L ≤ L * L := Nat.mul_le_mul_right L ha_lt
        dsimp only [idx]; nlinarith
      have hbad := hno idx hidx_lt
      have hadj_ab : graphAdjIdx G (firstVertOf G a) (firstVertOf G b) = true := by
        cases h : graphAdjIdx G (firstVertOf G a) (firstVertOf G b)
        · exfalso
          exact hbad ⟨⟨⟨by rw [hdiv]; exact graphIsFirstVert_firstVertOf G a,
            by rw [hmod]; exact graphIsFirstVert_firstVertOf G b⟩, by rw [hdiv, hmod]; exact hlt⟩,
            by rw [hdiv, hmod, h]⟩
        · rfl
      exact himp ((graphAdjIdx_firstVertOf G a b).mp hadj_ab)
  · intro htop idx hidx hbad
    obtain ⟨⟨⟨hu, hv⟩, hlt⟩, hnadj⟩ := hbad
    have hne : vertOfFirstIdx G hu ≠ vertOfFirstIdx G hv := fun h => by
      have := congrArg (firstVertOf G) h
      rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this; omega
    have hadj : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
      rw [htop]; exact hne
    have htrue : graphAdjIdx G (idx / L) (idx % L) = true :=
      (graphAdjIdx_iff_induced G hu hv).mpr hadj
    rw [htrue] at hnadj; cases hnadj

private theorem notMem_uniquePath_of_unique_adj {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {lf P a b : I} (hL : ∀ y, T.Adj lf y ↔ y = P) (ha : a ≠ lf) (hb : b ≠ lf) :
    lf ∉ (hT.uniquePath a b).support := by
  have hwalk : ∀ {x y : I} (p : T.Walk x y), p.IsPath → x ≠ lf → y ≠ lf → lf ∉ p.support := by
    intro x y p hp hx hy
    induction p with
    | nil => simp [hx.symm]
    | @cons u v w huv q ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨hx.symm, ?_⟩
      have hv : v ≠ lf := by
        rintro rfl
        have huP : u = P := (hL u).mp huv.symm
        cases q with
        | nil => exact hy rfl
        | @cons _ z _ hLz r =>
          have hzP : z = P := (hL z).mp hLz
          have hu_not : u ∉ (SimpleGraph.Walk.cons hLz r).support :=
            ((SimpleGraph.Walk.cons_isPath_iff huv _).mp hp).2
          exact hu_not (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _
              (by rw [huP, ← hzP]; exact SimpleGraph.Walk.start_mem_support r))
      exact ih hp.of_cons hv hy
  exact hwalk (hT.uniquePath a b) (hT.uniquePath_isPath a b) ha hb

private theorem exists_leaf_of_two_le_card {I : Type*} [Fintype I] {T : SimpleGraph I}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card I) :
    ∃ lf P : I, P ≠ lf ∧ ∀ y, T.Adj lf y ↔ y = P := by
  classical
  have hne : Nonempty I := hT.connected.nonempty
  let r₀ : I := hne.some
  obtain ⟨lf, _, hLmax⟩ := Finset.exists_max_image Finset.univ (fun u => T.dist r₀ u)
    Finset.univ_nonempty
  have hL_ne : lf ≠ r₀ := by
    intro hLr
    subst hLr
    have hex : ∃ w : I, w ≠ r₀ := by
      by_contra h; push Not at h
      have hsub : Subsingleton I := ⟨fun a b => (h a).trans (h b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hw⟩ := hex
    have hpos : 0 < T.dist r₀ w :=
      Nat.pos_of_ne_zero fun h0 => hw (hT.connected.dist_eq_zero_iff.mp h0).symm
    have hle := hLmax w (Finset.mem_univ w)
    rw [SimpleGraph.dist_self] at hle
    omega
  let P := hT.treeParent r₀ lf
  have hch := hT.isChild_treeParent hL_ne
  refine ⟨lf, P, hch.ne, fun y => ⟨fun hadj => ?_, fun hy => hy ▸ hch.adj.symm⟩⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp hadj with hLy | hyL
  · exfalso
    have hd := (hT.isChild_iff_adj_and_dist_eq.mp hLy).2
    have hle := hLmax y (Finset.mem_univ y)
    omega
  · exact hyL.unique_parent hch

private theorem isTree_induce_compl_of_unique_adj {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {lf P : I} (hPL : P ≠ lf) (hL : ∀ y, T.Adj lf y ↔ y = P) :
    (T.induce ({lf}ᶜ : Set I)).IsTree := by
  have hne : Nonempty ↥({lf}ᶜ : Set I) := ⟨⟨P, hPL⟩⟩
  refine ⟨⟨fun a b => ?_⟩,
    hT.isAcyclic.comap (SimpleGraph.Embedding.induce ({lf}ᶜ : Set I)).toHom Subtype.val_injective⟩
  have hnot := notMem_uniquePath_of_unique_adj hT hL a.2 b.2
  have hind : ∀ {x y : I} (p : T.Walk x y), (hx : x ≠ lf) → (hy : y ≠ lf) →
      lf ∉ p.support → (T.induce ({lf}ᶜ : Set I)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p hx hy hmem
    induction p with
    | nil => rfl
    | @cons u v w huv q ih =>
      have hv : v ≠ lf := fun h => hmem (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support _))
      have hq : lf ∉ q.support := fun h => hmem (List.mem_cons_of_mem _ h)
      have hadj : (T.induce ({lf}ᶜ : Set I)).Adj ⟨u, hx⟩ ⟨v, hv⟩ := huv
      exact hadj.reachable.trans (ih hv hy hq)
  exact hind (hT.uniquePath a.1 b.1) a.2 b.2 hnot

private theorem isKTree_top_succ {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (hcard : Nat.card V = k + 1) : (⊤ : SimpleGraph V).IsInductiveKTree k := by
  have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  let v₀ := hne.some
  have hcard_compl : Nat.card ↥({v₀}ᶜ : Set V) = k := by
    have h1 : ({v₀}ᶜ : Set V).ncard + ({v₀} : Set V).ncard = Nat.card V := by
      have := Set.ncard_add_ncard_compl ({v₀} : Set V); omega
    rw [Set.ncard_singleton, hcard] at h1
    rw [Nat.card_coe_set_eq]; omega
  have hind_top : ((⊤ : SimpleGraph V).induce ({v₀}ᶜ : Set V)) = ⊤ := by
    ext a b; simp [Subtype.ext_iff]
  have hK_compl : ((⊤ : SimpleGraph V).induce ({v₀}ᶜ : Set V)).IsInductiveKTree k := by
    rw [hind_top]; exact isKTree_top hk hcard_compl
  have hnb : (⊤ : SimpleGraph V).neighborSet v₀ = ({v₀}ᶜ : Set V) := by
    ext x; simp
  exact SimpleGraph.IsInductiveKTree.addVertex v₀ ({v₀}ᶜ : Set V)
    (fun _ _ _ _ hab => hab) (Set.toFinite _) (by rw [← Nat.card_coe_set_eq]; exact hcard_compl)
    hnb hK_compl

/-- Converse of Lemma 9: for `1 ≤ k` and any finite graph `H` on `≥ k + 1` vertices, if
`kTreeCliqueTree H k` yields a tree decomposition of `H`, then `H` is an inductive `k`-tree. -/
theorem isInductiveKTree_of_kTreeCliqueTree_isTreeDecomposition {k : ℕ} (hk : 1 ≤ k) :
    ∀ n {V : Type*} [Finite V] {H : SimpleGraph V},
      Nat.card V = n → k + 1 ≤ n →
      H.IsTreeDecomposition (kTreeCliqueTree H k) Subtype.val →
      H.IsInductiveKTree k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ H hcard hn hTD
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hT := hTD.isTree
    -- Helper: every vertex lies in a `(k + 1)`-clique node!
    have hex_k1 : ∀ v : V, ∃ M : KTreeNode H k, M.1.ncard = k + 1 ∧ v ∈ M.1 := by
      intro v
      obtain ⟨M, hvM⟩ := hTD.exists_mem_of_vertex v
      rcases M.2.2.2 with h1 | ⟨hkM, hdeg⟩
      · exact ⟨M, h1, hvM⟩
      · rw [SimpleGraph.kCliqueDegree_def] at hdeg
        have hpos : 0 < Nat.card {w : V // w ∉ M.1 ∧ H.IsClique (insert w M.1)} := by omega
        obtain ⟨⟨w, hwn, hwcl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
        exact ⟨⟨insert w M.1, hwcl, M.2.2.1.insert w,
          Or.inl (by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM])⟩,
          by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM], Set.mem_insert_of_mem w hvM⟩
    rcases eq_or_lt_of_le hn with rfl | hgt
    · -- Base case `Nat.card V = k + 1`: `H = ⊤`, which is a `k`-tree via `isKTree_top_succ`!
      have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨M, hMcard, _⟩ := hex_k1 hne.some
      have hMuniv : M.1 = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ M.1)
          (by rw [Set.ncard_univ, hcard, hMcard]) (Set.toFinite _)
      have htop : H = ⊤ := by
        ext a b
        simp only [SimpleGraph.top_adj]
        exact ⟨fun h => h.ne, fun h => M.2.1 (hMuniv ▸ Set.mem_univ a) (hMuniv ▸ Set.mem_univ b) h⟩
      subst htop
      exact isKTree_top_succ hk hcard
    · -- Inductive step `k + 1 < Nat.card V`: `KTreeNode H k` has `≥ 2` nodes, so peel a leaf!
      have _ : Finite (KTreeNode H k) := Finite.of_injective Subtype.val Subtype.val_injective
      let _ : Fintype (KTreeNode H k) := Fintype.ofFinite _
      have h2nodes : 2 ≤ Fintype.card (KTreeNode H k) := by
        have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
        obtain ⟨M₁, hM₁, _⟩ := hex_k1 hne.some
        have hex_out : ∃ u : V, u ∉ M₁.1 := by
          by_contra hall; push Not at hall
          have hsub : Set.univ ⊆ M₁.1 := fun x _ => hall x
          have hle := Set.ncard_le_ncard hsub M₁.2.2.1
          rw [Set.ncard_univ, hcard, hM₁] at hle; omega
        obtain ⟨u, hu⟩ := hex_out
        obtain ⟨M₂, _, huM₂⟩ := hex_k1 u
        have hneM : M₁ ≠ M₂ := fun heq => hu (heq ▸ huM₂)
        have hpair : ({M₁, M₂} : Finset (KTreeNode H k)).card ≤ Fintype.card (KTreeNode H k) :=
          Finset.card_le_univ _
        rw [Finset.card_pair hneM] at hpair; exact hpair
      obtain ⟨lf, P, hPL, hLadj⟩ := exists_leaf_of_two_le_card hT h2nodes
      -- `lf` cannot be a `k`-clique (since every `k`-clique has `kCliqueDegree ≥ 2`, hence ≥ 2
      -- neighbors)!
      have hL_k1 : lf.1.ncard = k + 1 := by
        rcases lf.2.2.2 with h1 | ⟨hkL, hdeg⟩
        · exact h1
        · exfalso
          rw [SimpleGraph.kCliqueDegree_def] at hdeg
          have h2w : ∃ w₁ w₂ : {w : V // w ∉ lf.1 ∧ H.IsClique (insert w lf.1)}, w₁ ≠ w₂ := by
            by_contra hno; push Not at hno
            have _ : Subsingleton {w : V // w ∉ lf.1 ∧ H.IsClique (insert w lf.1)} :=
              ⟨fun a b => hno a b⟩
            let _ : Fintype {w : V // w ∉ lf.1 ∧ H.IsClique (insert w lf.1)} := Fintype.ofFinite _
            have hle1 : Fintype.card {w : V // w ∉ lf.1 ∧ H.IsClique (insert w lf.1)} ≤ 1 :=
              Fintype.card_le_one_iff_subsingleton.mpr inferInstance
            rw [Nat.card_eq_fintype_card] at hdeg
            omega
          obtain ⟨⟨w₁, hw₁n, hw₁cl⟩, ⟨w₂, hw₂n, hw₂cl⟩, hne12⟩ := h2w
          let M₁ : KTreeNode H k := ⟨insert w₁ lf.1, hw₁cl, lf.2.2.1.insert w₁,
            Or.inl (by rw [Set.ncard_insert_of_notMem hw₁n lf.2.2.1, hkL])⟩
          let M₂ : KTreeNode H k := ⟨insert w₂ lf.1, hw₂cl, lf.2.2.1.insert w₂,
            Or.inl (by rw [Set.ncard_insert_of_notMem hw₂n lf.2.2.1, hkL])⟩
          have h1P : M₁ = P := (hLadj M₁).mp (Or.inl ⟨hkL,
            by rw [Set.ncard_insert_of_notMem hw₁n lf.2.2.1, hkL], Set.subset_insert w₁ lf.1⟩)
          have h2P : M₂ = P := (hLadj M₂).mp (Or.inl ⟨hkL,
            by rw [Set.ncard_insert_of_notMem hw₂n lf.2.2.1, hkL], Set.subset_insert w₂ lf.1⟩)
          have hset : insert w₁ lf.1 = insert w₂ lf.1 := congrArg Subtype.val (h1P.trans h2P.symm)
          have hw1_in : w₁ ∈ insert w₂ lf.1 := hset ▸ Set.mem_insert w₁ lf.1
          rcases Set.mem_insert_iff.mp hw1_in with rfl | h
          · exact hne12 rfl
          · exact hw₁n h
      have hP_info : P.1.ncard = k ∧ P.1 ⊆ lf.1 := by
        rcases (hLadj P).mpr rfl with ⟨h1, _, _⟩ | ⟨h1, _, hsub⟩
        · omega
        · exact ⟨h1, hsub⟩
      have hdiff1 : (lf.1 \ P.1).ncard = 1 := by
        have := Set.ncard_sdiff_add_ncard_of_subset hP_info.2 lf.2.2.1; omega
      obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hdiff1
      have hv_in : v ∈ lf.1 ∧ v ∉ P.1 := by
        have : v ∈ lf.1 \ P.1 := by rw [hv_eq]; exact Set.mem_singleton v
        exact this
      have hL_eq_ins : lf.1 = insert v P.1 := by
        ext x; constructor
        · intro hx
          by_cases hxP : x ∈ P.1
          · exact Set.mem_insert_of_mem v hxP
          · have : x ∈ lf.1 \ P.1 := ⟨hx, hxP⟩
            rw [hv_eq] at this; exact Set.mem_insert_iff.mpr (Or.inl this)
        · rintro (rfl | hxP)
          · exact hv_in.1
          · exact hP_info.2 hxP
      -- `v` belongs to NO node `M ≠ lf`!
      have hv_only_L : ∀ M : KTreeNode H k, v ∈ M.1 → M = lf := by
        intro M hvM
        by_contra hML
        have hp_sub : ∀ Q ∈ (hT.uniquePath lf M).support, v ∈ Q.1 :=
          (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
            hv_in.1 hvM (hT.uniquePath_isPath lf M)
        cases hp : hT.uniquePath lf M with
        | nil => exact hML rfl
        | @cons _ Y _ hLY q =>
          have hYP : Y = P := (hLadj Y).mp hLY
          have hYmem : Y ∈ (hT.uniquePath lf M).support := by
            rw [hp, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          exact hv_in.2 (hYP ▸ hp_sub Y hYmem)
      -- `H.neighborSet v = P.1`!
      have hnb : H.neighborSet v = P.1 := by
        ext u
        rw [SimpleGraph.mem_neighborSet]
        constructor
        · intro hadj
          obtain ⟨M, hvM, huM⟩ := hTD.exists_bag_of_adj hadj
          have hML := hv_only_L M hvM
          subst hML
          rw [hL_eq_ins] at huM
          exact (Set.mem_insert_iff.mp huM).resolve_left hadj.ne'
        · intro huP
          exact lf.2.1 hv_in.1 (hP_info.2 huP) (fun h => hv_in.2 (h ▸ huP))
      -- Delete `v`: `H' := H.induce ({v}ᶜ : Set V)`!
      let H' := H.induce ({v}ᶜ : Set V)
      have hcard' : Nat.card ↥({v}ᶜ : Set V) = n - 1 := by
        have h1 : ({v}ᶜ : Set V).ncard + ({v} : Set V).ncard = Nat.card V := by
          have := Set.ncard_add_ncard_compl ({v} : Set V); omega
        rw [Set.ncard_singleton, hcard] at h1
        rw [Nat.card_coe_set_eq]; omega
      -- Compare `kCliqueDegree` in `H'` and `H`!
      let P' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' P.1
      have hP'_img : Subtype.val '' P' = P.1 :=
        Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => hv_in.2 (h ▸ hx)⟩, rfl⟩
      have hP'_card : P'.ncard = k := by
        have := congrArg Set.ncard hP'_img
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hP_info.1] at this
      have hdeg_rel : ∀ S' : Set ↥({v}ᶜ : Set V), H'.IsClique S' → S'.ncard = k →
          H.kCliqueDegree (Subtype.val '' S') =
            if Subtype.val '' S' = P.1 then H'.kCliqueDegree S' + 1 else H'.kCliqueDegree S' := by
        intro S' _ hS'card
        rw [SimpleGraph.kCliqueDegree_def, SimpleGraph.kCliqueDegree_def]
        let A := {w : V // w ∉ Subtype.val '' S' ∧ H.IsClique (insert w (Subtype.val '' S'))}
        let B := {w : ↥({v}ᶜ : Set V) // w ∉ S' ∧ H'.IsClique (insert w S')}
        have hemb : ∀ w : B, w.1.1 ∉ Subtype.val '' S' ∧
            H.IsClique (insert w.1.1 (Subtype.val '' S')) := by
          rintro ⟨w, hwn, hwcl⟩
          refine ⟨fun ⟨z, hz, hzw⟩ => hwn (by
            have hwz : w = z := Subtype.ext hzw.symm
            rw [hwz]; exact hz), ?_⟩
          have : insert w.1 (Subtype.val '' S') = Subtype.val '' insert w S' := by simp
          rw [this]
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact hwcl ha hb (Subtype.val_injective.ne_iff.mp hab)
        split_ifs with hSP
        · -- `Subtype.val '' S' = P.1`: `A ≃ Option B` (with `none ↔ v`)!
          have hv_in_A : v ∉ Subtype.val '' S' ∧ H.IsClique (insert v (Subtype.val '' S')) := by
            rw [hSP, ← hL_eq_ins]; exact ⟨hv_in.2, lf.2.1⟩
          let e : Option B ≃ A :=
            { toFun := fun o => match o with
                | none => ⟨v, hv_in_A⟩
                | some b => ⟨b.1.1, hemb b⟩
              invFun := fun a =>
                if ha : a.1 = v then none
                else some ⟨⟨a.1, ha⟩, fun h => a.2.1 ⟨⟨a.1, ha⟩, h, rfl⟩,
                  fun x hx y hy hxy => a.2.2
                    (by rcases hx with rfl | hx
                        · exact Or.inl rfl
                        · exact Or.inr ⟨x, hx, rfl⟩)
                    (by rcases hy with rfl | hy
                        · exact Or.inl rfl
                        · exact Or.inr ⟨y, hy, rfl⟩)
                    (Subtype.val_injective.ne hxy)⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some b =>
                  dsimp only
                  have hbne : b.1.1 ≠ v := b.1.2
                  simp only [hbne, ↓reduceDIte]
                  rfl
              right_inv := fun a => by
                dsimp only
                by_cases ha : a.1 = v
                · simp only [ha, ↓reduceDIte]; exact Subtype.ext ha.symm
                · simp only [ha, ↓reduceDIte]; rfl }
          let _ : Fintype A := Fintype.ofFinite _
          let _ : Fintype B := Fintype.ofFinite _
          rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_option]
        · -- `Subtype.val '' S' ≠ P.1`: `v` cannot extend `Subtype.val '' S'`!
          have hv_not : ¬(v ∉ Subtype.val '' S' ∧ H.IsClique (insert v (Subtype.val '' S'))) := by
            rintro ⟨_, hvcl⟩
            have hsubP : Subtype.val '' S' ⊆ P.1 := by
              rintro x ⟨z, hz, rfl⟩
              rw [← hnb, SimpleGraph.mem_neighborSet]
              exact hvcl (Set.mem_insert v _) (Set.mem_insert_of_mem v ⟨z, hz, rfl⟩) (Ne.symm z.2)
            have heq := Set.eq_of_subset_of_ncard_le hsubP
              (by rw [Set.ncard_image_of_injective _ Subtype.val_injective, hS'card, hP_info.1])
              P.2.2.1
            exact hSP heq
          let e : B ≃ A :=
            { toFun := fun b => ⟨b.1.1, hemb b⟩
              invFun := fun ⟨w, hw1, hw2⟩ =>
                have ha : w ≠ v := fun h => by subst h; exact hv_not ⟨hw1, hw2⟩
                ⟨⟨w, ha⟩, fun h => hw1 ⟨⟨w, ha⟩, h, rfl⟩,
                  fun x hx y hy hxy => hw2
                    (by rcases hx with rfl | hx
                        · exact Or.inl rfl
                        · exact Or.inr ⟨x, hx, rfl⟩)
                    (by rcases hy with rfl | hy
                        · exact Or.inl rfl
                        · exact Or.inr ⟨y, hy, rfl⟩)
                    (Subtype.val_injective.ne hxy)⟩
              left_inv := fun b => Subtype.ext (Subtype.ext rfl)
              right_inv := fun a => Subtype.ext rfl }
          exact (Nat.card_congr e).symm
      -- Embed `KTreeNode H' k → KTreeNode H k`!
      let embed : KTreeNode H' k → KTreeNode H k := fun M' =>
        ⟨Subtype.val '' M'.1,
         by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact M'.2.1 ha hb (Subtype.val_injective.ne_iff.mp hab),
         M'.2.2.1.image _,
         by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
            rcases M'.2.2.2 with h1 | ⟨h2, hdeg⟩
            · exact Or.inl h1
            · right; refine ⟨h2, ?_⟩
              rw [hdeg_rel M'.1 M'.2.1 h2]; split_ifs <;> omega⟩
      have hembed_inj : Function.Injective embed := fun a b hab =>
        Subtype.ext (Set.image_injective.mpr Subtype.val_injective (congrArg Subtype.val hab))
      have hembed_adj : ∀ a b : KTreeNode H' k,
          (kTreeCliqueTree H k).Adj (embed a) (embed b) ↔ (kTreeCliqueTree H' k).Adj a b :=
        fun a b => by
          rw [kTreeCliqueTree_adj, kTreeCliqueTree_adj]
          simp only [embed,
            Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.image_subset_image_iff Subtype.val_injective]
      have hembed_ne_L : ∀ M' : KTreeNode H' k, embed M' ≠ lf := fun M' heq => by
        have hv_in' : v ∈ Subtype.val '' M'.1 := by
          change v ∈ (embed M').1; rw [heq]; exact hv_in.1
        rcases hv_in' with ⟨x, _, hxv⟩
        exact x.2 hxv
      -- Every node `M ≠ lf` is either `embed M'` or `P` (when `H'.kCliqueDegree P' = 1`)!
      have hP_deg_H : 2 ≤ H.kCliqueDegree P.1 := by
        rcases P.2.2.2 with h1 | ⟨_, h2⟩
        · omega
        · exact h2
      have hP'_deg_pos : 1 ≤ H'.kCliqueDegree P' := by
        have h1 := hdeg_rel P'
          (fun a ha b hb hab => P.2.1 ha hb (Subtype.val_injective.ne_iff.mpr hab)) hP'_card
        simp only [hP'_img, ↓reduceIte] at h1
        omega
      have hsurj : ∀ M : KTreeNode H k, M ≠ lf →
          M = P ∨ ∃ M' : KTreeNode H' k, embed M' = M := by
        intro M hML
        have hv_not : v ∉ M.1 := fun h => hML (hv_only_L M h)
        by_cases hMP : M.1 = P.1
        · left; exact Subtype.ext hMP
        · right
          let S' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' M.1
          have hS'_img : Subtype.val '' S' = M.1 :=
            Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => hv_not (h ▸ hx)⟩, rfl⟩
          have hS'_cl : H'.IsClique S' := fun a ha b hb hab =>
            M.2.1 ha hb (Subtype.val_injective.ne_iff.mpr hab)
          have hS'_card : S'.ncard = M.1.ncard := by
            have := congrArg Set.ncard hS'_img
            rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at this
          refine ⟨⟨S', hS'_cl, Set.toFinite S', ?_⟩, Subtype.ext hS'_img⟩
          rcases M.2.2.2 with h1 | ⟨h2, hdeg⟩
          · exact Or.inl (hS'_card.trans h1)
          · right; refine ⟨hS'_card.trans h2, ?_⟩
            have hrel := hdeg_rel S' hS'_cl (hS'_card.trans h2)
            simp only [hS'_img, hMP, ↓reduceIte] at hrel; omega
      -- Witness a `(k + 1)`-clique `M₀' : KTreeNode H' k` extending `P'`!
      have hM₀_ex : ∃ M₀' : KTreeNode H' k, M₀'.1.ncard = k + 1 ∧ P' ⊆ M₀'.1 := by
        rw [SimpleGraph.kCliqueDegree_def] at hP'_deg_pos
        have hpos : 0 < Nat.card {w : ↥({v}ᶜ : Set V) // w ∉ P' ∧ H'.IsClique (insert w P')} :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one hP'_deg_pos
        obtain ⟨⟨w, hwn, hwcl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
        exact ⟨⟨insert w P', hwcl, Set.toFinite _,
          Or.inl (by rw [Set.ncard_insert_of_notMem hwn (Set.toFinite P'), hP'_card])⟩,
          by rw [Set.ncard_insert_of_notMem hwn (Set.toFinite P'), hP'_card],
          Set.subset_insert w P'⟩
      obtain ⟨M₀', hM₀'_card, hP'_sub_M₀'⟩ := hM₀_ex
      -- Verify `H'.IsTreeDecomposition (kTreeCliqueTree H' k) Subtype.val`!
      have hTD' : H'.IsTreeDecomposition (kTreeCliqueTree H' k) Subtype.val := by
        have hT_noL : ((kTreeCliqueTree H k).induce ({lf}ᶜ : Set (KTreeNode H k))).IsTree :=
          isTree_induce_compl_of_unique_adj hT hPL hLadj
        have hT' : (kTreeCliqueTree H' k).IsTree := by
          by_cases hPdeg2 : 2 ≤ H'.kCliqueDegree P'
          · let PNode' : KTreeNode H' k := ⟨P',
              fun a ha b hb hab => P.2.1 ha hb (Subtype.val_injective.ne_iff.mpr hab),
              Set.toFinite _, Or.inr ⟨hP'_card, hPdeg2⟩⟩
            have hP_eq : embed PNode' = P := Subtype.ext hP'_img
            have hbij : Function.Bijective (fun M' : KTreeNode H' k =>
                (⟨embed M', hembed_ne_L M'⟩ : ↥({lf}ᶜ : Set (KTreeNode H k)))) := by
              refine ⟨fun a b h => hembed_inj (congrArg Subtype.val h), fun ⟨M, hM⟩ => ?_⟩
              rcases hsurj M hM with rfl | ⟨M', rfl⟩
              · exact ⟨PNode', Subtype.ext hP_eq⟩
              · exact ⟨M', rfl⟩
            let e : kTreeCliqueTree H' k ≃g
                (kTreeCliqueTree H k).induce ({lf}ᶜ : Set (KTreeNode H k)) :=
              { toEquiv := Equiv.ofBijective _ hbij
                map_rel_iff' := fun {a b} => hembed_adj a b }
            exact e.isTree_iff.mpr hT_noL
          · -- `H'.kCliqueDegree P' = 1`: `P` is a leaf of `{lf}ᶜ` adjacent only to `embed M₀'`!
            have hPdeg1 : H'.kCliqueDegree P' = 1 := by omega
            have hembed_ne_P : ∀ M' : KTreeNode H' k, embed M' ≠ P := fun M' heq => by
              have hset : Subtype.val '' M'.1 = P.1 := congrArg Subtype.val heq
              have hM'_eq : M'.1 = P' :=
                Set.image_injective.mpr Subtype.val_injective (hset.trans hP'_img.symm)
              rcases M'.2.2.2 with h1 | ⟨_, h2⟩
              · rw [hM'_eq, hP'_card] at h1; omega
              · rw [hM'_eq] at h2; omega
            let PSub : ↥({lf}ᶜ : Set (KTreeNode H k)) := ⟨P, hPL⟩
            let M₀Sub : ↥({lf}ᶜ : Set (KTreeNode H k)) := ⟨embed M₀', hembed_ne_L M₀'⟩
            have hM₀_ne_P : M₀Sub ≠ PSub := fun h => hembed_ne_P M₀' (congrArg Subtype.val h)
            have hPadj : ∀ y : ↥({lf}ᶜ : Set (KTreeNode H k)),
                ((kTreeCliqueTree H k).induce ({lf}ᶜ : Set (KTreeNode H k))).Adj PSub y ↔
                  y = M₀Sub := by
              rintro ⟨M, hM⟩
              constructor
              · intro hadj
                change (kTreeCliqueTree H k).Adj P M at hadj
                rcases hadj with ⟨_, hM_card, hP_sub_M⟩ | ⟨_, hP_k1, _⟩
                · rcases hsurj M hM with rfl | ⟨M', rfl⟩
                  · omega
                  · -- Both `M'` and `M₀'` extend `P'` to a `(k+1)`-clique in `H'`, so `M' = M₀'`!
                    have hM'_card : M'.1.ncard = k + 1 := by
                      change (Subtype.val '' M'.1).ncard = k + 1 at hM_card
                      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at hM_card
                    have hP'_sub : P' ⊆ M'.1 := fun x hx => by
                      obtain ⟨z, hz, hzx⟩ := hP_sub_M hx
                      exact (Subtype.ext hzx) ▸ hz
                    have hdiffM : (M'.1 \ P').Nonempty := by
                      have := Set.ncard_sdiff_add_ncard_of_subset hP'_sub M'.2.2.1
                      exact Set.nonempty_of_ncard_ne_zero (by omega)
                    have hdiffM0 : (M₀'.1 \ P').Nonempty := by
                      have := Set.ncard_sdiff_add_ncard_of_subset hP'_sub_M₀' M₀'.2.2.1
                      exact Set.nonempty_of_ncard_ne_zero (by omega)
                    obtain ⟨w₁, hw₁M, hw₁P⟩ := hdiffM
                    obtain ⟨w₂, hw₂M, hw₂P⟩ := hdiffM0
                    rw [SimpleGraph.kCliqueDegree_def] at hPdeg1
                    have hw12 : w₁ = w₂ := congrArg Subtype.val
                      ((Nat.card_eq_one_iff_unique.mp hPdeg1).1.elim
                        ⟨w₁, hw₁P, M'.2.1.subset (Set.insert_subset hw₁M hP'_sub)⟩
                        ⟨w₂, hw₂P, M₀'.2.1.subset (Set.insert_subset hw₂M hP'_sub_M₀')⟩)
                    subst hw12
                    have h1 : M'.1 = insert w₁ P' :=
                      (Set.eq_of_subset_of_ncard_le (Set.insert_subset hw₁M hP'_sub)
                        (by rw [Set.ncard_insert_of_notMem hw₁P (Set.toFinite P'), hP'_card]; omega)
                        M'.2.2.1).symm
                    have h2 : M₀'.1 = insert w₁ P' :=
                      (Set.eq_of_subset_of_ncard_le (Set.insert_subset hw₂M hP'_sub_M₀')
                        (by rw [Set.ncard_insert_of_notMem hw₂P (Set.toFinite P'), hP'_card]; omega)
                        M₀'.2.2.1).symm
                    exact Subtype.ext (Subtype.ext (show (embed M').1 = (embed M₀').1 by
                      dsimp only [embed]; rw [h1, h2]))
                · omega
              · intro heq
                have hM_eq : M = embed M₀' := congrArg Subtype.val heq
                subst hM_eq
                refine Or.inl ⟨hP_info.1, ?_, ?_⟩
                · change (Subtype.val '' M₀'.1).ncard = k + 1
                  rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hM₀'_card
                · change P.1 ⊆ Subtype.val '' M₀'.1
                  rw [← hP'_img]; exact Set.image_mono hP'_sub_M₀'
            have hT_noLP := isTree_induce_compl_of_unique_adj hT_noL hM₀_ne_P hPadj
            have hbij : Function.Bijective (fun M' : KTreeNode H' k =>
                (⟨⟨embed M', hembed_ne_L M'⟩,
                  fun h => hembed_ne_P M' (congrArg Subtype.val h)⟩ :
                  ↥({PSub}ᶜ : Set ↥({lf}ᶜ : Set (KTreeNode H k))))) := by
              refine ⟨fun a b h => hembed_inj (congrArg (fun z => z.1.1) h),
                fun ⟨⟨M, hML⟩, hMP⟩ => ?_⟩
              rcases hsurj M hML with rfl | ⟨M', rfl⟩
              · exact absurd rfl hMP
              · exact ⟨M', rfl⟩
            let e : kTreeCliqueTree H' k ≃g
                ((kTreeCliqueTree H k).induce ({lf}ᶜ : Set (KTreeNode H k))).induce
                  ({PSub}ᶜ : Set ↥({lf}ᶜ : Set (KTreeNode H k))) :=
              { toEquiv := Equiv.ofBijective _ hbij
                map_rel_iff' := fun {a b} => hembed_adj a b }
            exact e.isTree_iff.mpr hT_noLP
        refine ⟨hT', ?_, ?_, ?_⟩
        · -- Vertex cover of `H'`
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨M, hxM⟩ := hTD.exists_mem_of_vertex x.1
          by_cases hML : M = lf
          · subst hML
            have hxP : x.1 ∈ P.1 := (Set.mem_insert_iff.mp (hL_eq_ins ▸ hxM)).resolve_left x.2
            exact ⟨M₀', hP'_sub_M₀' hxP⟩
          · rcases hsurj M hML with rfl | ⟨M', rfl⟩
            · exact ⟨M₀', hP'_sub_M₀' hxM⟩
            · obtain ⟨y, hy, hyx⟩ := hxM
              exact ⟨M', (Subtype.ext hyx) ▸ hy⟩
        · -- Edge cover of `H'`
          intro a b hab
          obtain ⟨M, haM, hbM⟩ := hTD.exists_bag_of_adj (u := a.1) (v := b.1) hab
          by_cases hML : M = lf
          · subst hML
            have haP : a.1 ∈ P.1 := (Set.mem_insert_iff.mp (hL_eq_ins ▸ haM)).resolve_left a.2
            have hbP : b.1 ∈ P.1 := (Set.mem_insert_iff.mp (hL_eq_ins ▸ hbM)).resolve_left b.2
            exact ⟨M₀', hP'_sub_M₀' haP, hP'_sub_M₀' hbP⟩
          · rcases hsurj M hML with rfl | ⟨M', rfl⟩
            · exact ⟨M₀', hP'_sub_M₀' haM, hP'_sub_M₀' hbM⟩
            · obtain ⟨a', ha', hae⟩ := haM
              obtain ⟨b', hb', hbe⟩ := hbM
              exact ⟨M', (Subtype.ext hae) ▸ ha', (Subtype.ext hbe) ▸ hb'⟩
        · -- Connected fibers of `H'`!
          intro x
          rw [hT'.preconnected_induce_iff_forall_isPath_subset]
          intro M₁' M₂' hM₁' hM₂' p' hp' Q' hQ'
          -- Map path `p'` in `kTreeCliqueTree H' k` to a path in `kTreeCliqueTree H k` via `embed`!
          let fEmb : kTreeCliqueTree H' k →g kTreeCliqueTree H k :=
            { toFun := embed, map_rel' := fun hadj => (hembed_adj _ _).mpr hadj }
          have hp_map : (p'.map fEmb).IsPath := hp'.map hembed_inj
          have hQ_mem : embed Q' ∈ (p'.map fEmb).support := by
            rw [SimpleGraph.Walk.support_map]
            exact List.mem_map.mpr ⟨Q', hQ', rfl⟩
          have hx1 : x.1 ∈ (embed M₁').1 := ⟨x, hM₁', rfl⟩
          have hx2 : x.1 ∈ (embed M₂').1 := ⟨x, hM₂', rfl⟩
          have hx_in := (hT.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.preconnected_fiber x.1)) hx1 hx2 hp_map hQ_mem
          obtain ⟨y, hy, hyx⟩ := hx_in
          exact (Subtype.ext hyx) ▸ hy
      have hH' : H'.IsInductiveKTree k := ih (n - 1) (by omega) hcard' (by omega) hTD'
      exact SimpleGraph.IsInductiveKTree.addVertex v P.1 P.2.1 P.2.2.1 hP_info.1 hnb hH'

/-- On any rooted tree `(T, root)`, a subset `S` induces a preconnected subgraph if and only
if at most one vertex `x ∈ S` satisfies `x = root ∨ hT.treeParent root x ∉ S`. -/
private theorem preconnected_induce_iff_minimal_le_one {I : Type*}
    {T : SimpleGraph I} (hT : T.IsTree) (root : I) (S : Set I) :
    (T.induce S).Preconnected ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        (x₁ = root ∨ hT.treeParent root x₁ ∉ S) →
        (x₂ = root ∨ hT.treeParent root x₂ ∉ S) → x₁ = x₂ := by
  classical
  constructor
  · intro hconn x₁ hx₁ x₂ hx₂ hm₁ hm₂
    by_contra hne
    have hpath_sub : ∀ y ∈ (hT.uniquePath x₁ x₂).support, y ∈ S :=
      (hT.preconnected_induce_iff_forall_isPath_subset.mp hconn) hx₁ hx₂
        (hT.uniquePath_isPath x₁ x₂)
    -- Helper: if `¬hT.IsAncestor root a b`, then `a ≠ root` and `treeParent root a` is on
    -- `uniquePath a b`!
    have hpar_on_path : ∀ a b, ¬hT.IsAncestor root a b →
        a ≠ root ∧ hT.treeParent root a ∈ (hT.uniquePath a b).support := by
      intro a b hna
      have har : a ≠ root := fun h => hna (h ▸ hT.isAncestor_root root b)
      refine ⟨har, ?_⟩
      have hab : a ≠ b := fun h => hna (h ▸ hT.isAncestor_refl root a)
      cases hp : hT.uniquePath a b with
      | nil => exact absurd rfl hab
      | @cons _ y _ hay q =>
        have hy_mem : y ∈ (hT.uniquePath a b).support := by
          rw [hp, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hay with hch | hpar
        · exfalso
          -- Since `a ∉ q.support` and `y` is a child of `a`, `b ∈ sector root y ⊆ sector root a`!
          have ha_not : a ∉ q.support :=
            ((SimpleGraph.Walk.cons_isPath_iff hay q).mp (hp ▸ hT.uniquePath_isPath a b)).2
          have hsec_q : ∀ {u w : I} (r : T.Walk u w), u ∈ hT.sector root y → a ∉ r.support →
              w ∈ hT.sector root y := by
            intro u w r hu ha_r
            induction r with
            | nil => exact hu
            | @cons c d e hcd s ihs =>
              have hd_ne_a : d ≠ a := fun h => ha_r (by
                rw [SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support _))
              have hd_sec : d ∈ hT.sector root y := by
                rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hcd with hcd_ch | hdc_ch
                · exact hT.isAncestor_trans hu hcd_ch.isAncestor
                · by_cases hcy : c = y
                  · subst hcy
                    exact absurd (hdc_ch.unique_parent hch) hd_ne_a
                  · have hpc : hT.IsAncestor root y c := hu
                    have hpy : hT.IsAncestor root y d := by
                      have hsplit := hT.uniquePath_append_of_mem_support
                        ((hT.isAncestor_def root y c).mp hpc)
                      have hd_anc : hT.IsAncestor root d c := hdc_ch.isAncestor
                      have hlt : T.dist root d < T.dist root c := by
                        have := (hT.isChild_iff_adj_and_dist_eq.mp hdc_ch).2; omega
                      have hle_y : T.dist root y ≤ T.dist root d := by
                        have hlt_y : T.dist root y < T.dist root c := by
                          have h1 := (hT.isAncestor_iff_dist_add_dist_eq).mp hpc
                          have hpos : 0 < T.dist y c :=
                            Nat.pos_of_ne_zero fun h0 =>
                              hcy (hT.connected.dist_eq_zero_iff.mp h0).symm
                          omega
                        have := (hT.isChild_iff_adj_and_dist_eq.mp hdc_ch).2; omega
                      have hd_on : d ∈ (hT.uniquePath root c).support :=
                        (hT.isAncestor_def root d c).mp hd_anc
                      rw [← hsplit, SimpleGraph.Walk.support_append, List.mem_append] at hd_on
                      rcases hd_on with h1 | h2
                      · have hdy := (hT.isAncestor_iff_dist_add_dist_eq).mp
                          ((hT.isAncestor_def root d y).mp h1)
                        have heq : d = y := by
                          have : T.dist d y = 0 := by omega
                          exact hT.connected.dist_eq_zero_iff.mp this
                        exact heq ▸ hT.isAncestor_refl root y
                      · have hd_tail : d ∈ (hT.uniquePath y c).support :=
                          List.mem_of_mem_tail h2
                        have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hd_tail
                        have hsum2 := (hT.isAncestor_iff_dist_add_dist_eq).mp hpc
                        have htri := hT.connected.dist_triangle (u := root) (v := y) (w := d)
                        have hsum3 := (hT.isAncestor_iff_dist_add_dist_eq).mp hd_anc
                        exact (hT.isAncestor_iff_dist_add_dist_eq).mpr (by omega)
                    exact hpy
              exact ihs hd_sec (fun h => ha_r (List.mem_cons_of_mem _ h))
          exact hna
            (hT.isAncestor_trans hch.isAncestor (hsec_q q (hT.self_mem_sector root y) ha_not))
        · have hy_eq : y = hT.treeParent root a := hpar.unique_parent (hT.isChild_treeParent har)
          rw [← hy_eq, ← hp]; exact hy_mem
    by_cases hanc12 : hT.IsAncestor root x₁ x₂
    · have hna21 : ¬hT.IsAncestor root x₂ x₁ := fun h => hne (hT.isAncestor_antisymm hanc12 h)
      obtain ⟨hx₂r, hpar_mem⟩ := hpar_on_path x₂ x₁ hna21
      have hpar_mem' : hT.treeParent root x₂ ∈ (hT.uniquePath x₁ x₂).support := by
        rw [← hT.uniquePath_reverse x₁ x₂, SimpleGraph.Walk.support_reverse,
          List.mem_reverse] at hpar_mem
        exact hpar_mem
      exact (hm₂.resolve_left hx₂r) (hpath_sub _ hpar_mem')
    · obtain ⟨hx₁r, hpar_mem⟩ := hpar_on_path x₁ x₂ hanc12
      exact (hm₁.resolve_left hx₁r) (hpath_sub _ hpar_mem)
  · intro huniq ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    have hto_min : ∀ d (x : I) (hx : x ∈ S), T.dist root x = d →
        ∃ (m : I) (hm : m ∈ S), (m = root ∨ hT.treeParent root m ∉ S) ∧
          (T.induce S).Reachable ⟨x, hx⟩ ⟨m, hm⟩ := by
      intro d
      induction d with
      | zero =>
        intro x hx hd
        have hxr : x = root := (hT.connected.dist_eq_zero_iff.mp hd).symm
        exact ⟨x, hx, Or.inl hxr, SimpleGraph.Reachable.refl _⟩
      | succ d ih =>
        intro x hx hd
        have hxr : x ≠ root := fun h => by subst h; simp at hd
        by_cases hpS : hT.treeParent root x ∈ S
        · have hch := hT.isChild_treeParent hxr
          have hdp : T.dist root (hT.treeParent root x) = d := by
            have := (hT.isChild_iff_adj_and_dist_eq.mp hch).2; omega
          obtain ⟨m, hm, hmin, hreach⟩ := ih (hT.treeParent root x) hpS hdp
          exact ⟨m, hm, hmin,
            (SimpleGraph.Adj.reachable (show (T.induce S).Adj ⟨x, hx⟩ ⟨hT.treeParent root x, hpS⟩
              from hch.adj.symm)).trans hreach⟩
        · exact ⟨x, hx, Or.inr hpS, SimpleGraph.Reachable.refl _⟩
    obtain ⟨m₁, hm₁S, hmin₁, hr₁⟩ := hto_min _ x₁ hx₁ rfl
    obtain ⟨m₂, hm₂S, hmin₂, hr₂⟩ := hto_min _ x₂ hx₂ rfl
    have hm_eq : m₁ = m₂ := huniq m₁ hm₁S m₂ hm₂S hmin₁ hmin₂
    subst hm_eq
    exact hr₁.trans hr₂.symm

/-- Exact specification of `isKTreeBool k G`: for `1 ≤ k`, `isKTreeBool k G = true` if and only if
`G.induced.IsInductiveKTree k`. -/
theorem isKTreeBool_eq_true_iff {k : ℕ} (hk : 1 ≤ k) (G : Graph) :
    isKTreeBool k G = true ↔ G.induced.IsInductiveKTree k := by
  classical
  have hk0 : k ≠ 0 := by omega
  rw [isKTreeBool_eq]
  dsimp only
  simp only [hk0, ↓reduceIte]
  by_cases hlt : numFirstVerts G < k
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hG
    have hle := hG.le_card
    rw [← numFirstVerts_eq_card G] at hle; omega
  · simp only [hlt, ↓reduceIte]
    by_cases heq : numFirstVerts G = k
    · simp only [heq, ↓reduceIte, isCompleteGraphBool_eq_true_iff]
      have hcard : Nat.card {x // x ∈ G.vertices} = k := by
        rw [← numFirstVerts_eq_card G]; exact heq
      constructor
      · intro htop; rw [htop]; exact isKTree_top hk hcard
      · intro hG; exact hG.eq_top_of_card_eq hcard
    · simp only [heq, ↓reduceIte]
      have hcard : k + 1 ≤ Nat.card {x // x ∈ G.vertices} := by
        rw [← numFirstVerts_eq_card G]; omega
      let 𝒯 := kTreeCliqueTreeGraph k G
      let ψ := kTreeCliqueTreeGraphIso k G
      rw [isKTreeBodyBool_eq]
      dsimp only
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
        decide_eq_true_eq, isTreeBool_eq_true_iff]
      constructor
      · rintro ⟨⟨⟨hT, hvcov⟩, hecov⟩, hfib⟩
        have hT_ct : (kTreeCliqueTree G.induced k).IsTree := ψ.isTree_iff.mp hT
        refine isInductiveKTree_of_kTreeCliqueTree_isTreeDecomposition hk _ rfl hcard
          ⟨hT_ct, ?_, ?_, ?_⟩
        · -- Vertex cover
          ext v
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          have hnot := hvcov (firstVertOf G v) (firstVertOf_lt G v)
          by_contra hno
          push Not at hno
          refine hnot ⟨graphIsFirstVert_firstVertOf G v, fun x hx hbad => ?_⟩
          obtain ⟨⟨hxf, hev⟩, hcont⟩ := hbad
          let xV := vertOfFirstIdx 𝒯 hxf
          rw [← firstVertOf_vertOfFirstIdx 𝒯 hxf, kTreeNodeContains_iff k G xV v] at hcont
          exact hno (ψ xV) hcont
        · -- Edge cover
          intro a b hab
          have hne_i : firstVertOf G a ≠ firstVertOf G b := (firstVertOf_injective G).ne hab.ne
          have hpair : ∃ u v : {x // x ∈ G.vertices},
              firstVertOf G u < firstVertOf G v ∧ G.induced.Adj u v ∧
              (∀ M : KTreeNode G.induced k, u ∈ M.1 ∧ v ∈ M.1 → a ∈ M.1 ∧ b ∈ M.1) := by
            rcases lt_or_gt_of_ne hne_i with h1 | h2
            · exact ⟨a, b, h1, hab, fun _ h => h⟩
            · exact ⟨b, a, h2, hab.symm, fun _ h => ⟨h.2, h.1⟩⟩
          obtain ⟨u, v, huv_lt, huv_adj, himp⟩ := hpair
          set L := G.vertices.length
          have huL := firstVertOf_lt G u
          have hvL := firstVertOf_lt G v
          have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) huL
          let idx := firstVertOf G u * L + firstVertOf G v
          have hdiv : idx / L = firstVertOf G u := by
            dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL,
              Nat.add_zero]
          have hmod : idx % L = firstVertOf G v := by
            dsimp only [idx]; rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
          have hidx_lt : idx < L * L := by
            have : (firstVertOf G u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL
            dsimp only [idx]; nlinarith
          have hnot := hecov idx hidx_lt
          by_contra hno; push Not at hno
          refine hnot ⟨⟨⟨⟨by rw [hdiv]; exact graphIsFirstVert_firstVertOf G u,
            by rw [hmod]; exact graphIsFirstVert_firstVertOf G v⟩,
            by rw [hdiv, hmod]; exact huv_lt⟩,
            by rw [hdiv, hmod]; exact (graphAdjIdx_firstVertOf G u v).mpr huv_adj⟩,
            fun x hx hbad => ?_⟩
          obtain ⟨⟨⟨hxf, _⟩, hcu⟩, hcv⟩ := hbad
          let xV := vertOfFirstIdx 𝒯 hxf
          rw [hdiv, ← firstVertOf_vertOfFirstIdx 𝒯 hxf, kTreeNodeContains_iff k G xV u] at hcu
          rw [hmod, ← firstVertOf_vertOfFirstIdx 𝒯 hxf, kTreeNodeContains_iff k G xV v] at hcv
          exact hno (ψ xV) (himp (ψ xV) ⟨hcu, hcv⟩).1 (himp (ψ xV) ⟨hcu, hcv⟩).2
        · -- Preconnected fibers
          intro v
          have hlen_pos : 0 < 𝒯.vertices.length := by
            have := hT.connected.nonempty.some
            exact lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt 𝒯 this)
          have h0f : graphIsFirstVert 𝒯 0 = true :=
            (graphIsFirstVert_eq_true_iff 𝒯 0).mpr ⟨hlen_pos, fun _ hj => by omega⟩
          let r0 : {x // x ∈ 𝒯.vertices} := vertOfFirstIdx 𝒯 h0f
          have hr0_idx : firstVertOf 𝒯 r0 = 0 := firstVertOf_vertOfFirstIdx 𝒯 h0f
          -- Transfer preconnectedness from `𝒯.induced` via `ψ`!
          suffices hprec_𝒯 : (𝒯.induced.induce {x | v ∈ (ψ x).1}).Preconnected by
            let eF : 𝒯.induced.induce {x | v ∈ (ψ x).1} ≃g
                (kTreeCliqueTree G.induced k).induce {t : KTreeNode G.induced k | v ∈ t.1} :=
              { toEquiv :=
                  { toFun := fun ⟨x, hx⟩ => ⟨ψ x, hx⟩
                    invFun := fun ⟨t, ht⟩ => ⟨ψ.symm t, by simpa using ht⟩
                    left_inv := fun ⟨x, _⟩ => Subtype.ext (ψ.symm_apply_apply x)
                    right_inv := fun ⟨t, _⟩ => Subtype.ext (ψ.apply_symm_apply t) }
                map_rel_iff' := fun {a b} => ψ.map_rel_iff }
            intro a b
            simpa using (hprec_𝒯 (eF.symm a) (eF.symm b)).map eF.toHom
          rw [preconnected_induce_iff_minimal_le_one hT r0]
          intro x₁ hx₁ x₂ hx₂ hm₁ hm₂
          by_contra hne
          have hnot := hfib (firstVertOf G v) (firstVertOf_lt G v)
          have hcnt_lt : ((List.range 𝒯.vertices.length).countP fun x =>
              graphIsFirstVert 𝒯 x && kTreeNodeContains k G 𝒯 x (firstVertOf G v) &&
              (decide (x = 0) ||
                !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 x) (firstVertOf G v))) < 2 := by
            by_contra hge
            exact hnot ⟨graphIsFirstVert_firstVertOf G v, Nat.le_of_not_lt hge⟩
          have hpred_ok : ∀ x : {x // x ∈ 𝒯.vertices}, v ∈ (ψ x).1 →
              (x = r0 ∨ hT.treeParent r0 x ∉ {y | v ∈ (ψ y).1}) →
              (graphIsFirstVert 𝒯 (firstVertOf 𝒯 x) &&
                kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 x) (firstVertOf G v) &&
                (decide (firstVertOf 𝒯 x = 0) ||
                  !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 (firstVertOf 𝒯 x))
                    (firstVertOf G v))) = true := by
            intro x hx hmin
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            refine ⟨⟨graphIsFirstVert_firstVertOf 𝒯 x, (kTreeNodeContains_iff k G x v).mpr hx⟩, ?_⟩
            rcases hmin with rfl | hpnot
            · exact Or.inl hr0_idx
            · by_cases hxr : x = r0
              · exact Or.inl (hxr ▸ hr0_idx)
              · right
                rw [← hr0_idx, treeParentIdx_spec hT r0 x hxr]
                exact Bool.eq_false_iff.mpr fun ht =>
                  hpnot ((kTreeNodeContains_iff k G (hT.treeParent r0 x) v).mp ht)
          have hpair_sub : ({firstVertOf 𝒯 x₁, firstVertOf 𝒯 x₂} : Finset ℕ) ⊆
              ((List.range 𝒯.vertices.length).filter fun x =>
                graphIsFirstVert 𝒯 x && kTreeNodeContains k G 𝒯 x (firstVertOf G v) &&
                (decide (x = 0) ||
                  !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 x) (firstVertOf G v))).toFinset := by
            intro i hi
            rw [List.mem_toFinset, List.mem_filter, List.mem_range]
            rcases Finset.mem_insert.mp hi with rfl | hi2
            · exact ⟨firstVertOf_lt 𝒯 x₁, hpred_ok x₁ hx₁ hm₁⟩
            · rw [Finset.mem_singleton.mp hi2]
              exact ⟨firstVertOf_lt 𝒯 x₂, hpred_ok x₂ hx₂ hm₂⟩
          have hcard2 := Finset.card_le_card hpair_sub
          rw [Finset.card_pair ((firstVertOf_injective 𝒯).ne hne),
            List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
            ← List.countP_eq_length_filter] at hcard2
          omega
      · -- Forward: `IsInductiveKTree k → isKTreeBodyBool = true`!
        intro hG
        have hTD := (kTreeCliqueTree_isTreeDecomposition hG hcard).1
        have hT_ct := hTD.isTree
        have hT : 𝒯.induced.IsTree := ψ.isTree_iff.mpr hT_ct
        refine ⟨⟨⟨hT, ?_⟩, ?_⟩, ?_⟩
        · -- Vertex cover by even nodes
          intro v hv hbad
          obtain ⟨hvf, hno⟩ := hbad
          let vV := vertOfFirstIdx G hvf
          obtain ⟨M, hvM⟩ := hTD.exists_mem_of_vertex vV
          have hM1 : ∃ M₁ : KTreeNode G.induced k, M₁.1.ncard = k + 1 ∧ vV ∈ M₁.1 := by
            rcases M.2.2.2 with h1 | ⟨hkM, hdeg⟩
            · exact ⟨M, h1, hvM⟩
            · rw [SimpleGraph.kCliqueDegree_def] at hdeg
              have hpos : 0 < Nat.card {w : {x // x ∈ G.vertices} //
                  w ∉ M.1 ∧ G.induced.IsClique (insert w M.1)} := by omega
              obtain ⟨⟨w, hwn, hwcl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
              exact ⟨⟨insert w M.1, hwcl, M.2.2.1.insert w,
                Or.inl (by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM])⟩,
                by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM], Set.mem_insert_of_mem w hvM⟩
          obtain ⟨M₁, hM₁card, hvM₁⟩ := hM1
          let x := ψ.symm M₁
          have hcont : kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 x) v = true := by
            rw [← firstVertOf_vertOfFirstIdx G hvf, kTreeNodeContains_iff k G x vV]
            change vV ∈ (ψ (ψ.symm M₁)).1
            rwa [ψ.apply_symm_apply]
          have heven : kTreeVertIdCap k G 𝒯 (firstVertOf 𝒯 x) % 2 = 0 := by
            rw [kTreeCliqueTreeGraph_getD_firstVertOf, kTreeCliqueTreeGraphIso_even_iff]
            change (ψ (ψ.symm M₁)).1.ncard = k + 1
            rwa [ψ.apply_symm_apply]
          exact hno (firstVertOf 𝒯 x) (firstVertOf_lt 𝒯 x)
            ⟨⟨graphIsFirstVert_firstVertOf 𝒯 x, heven⟩, hcont⟩
        · -- Edge cover by even nodes
          intro idx hidx hbad
          obtain ⟨⟨⟨⟨hu, hv⟩, _⟩, hadj⟩, hno⟩ := hbad
          have hadj' : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
            (graphAdjIdx_iff_induced G hu hv).mp hadj
          obtain ⟨S, hScl, hSfin, hSc, huS, hvS⟩ := hG.exists_clique_of_adj hcard hadj'
          let M : KTreeNode G.induced k := ⟨S, hScl, hSfin, Or.inl hSc⟩
          let x := ψ.symm M
          have hcu : kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 x) (idx / G.vertices.length) =
            true := by
            rw [← firstVertOf_vertOfFirstIdx G hu, kTreeNodeContains_iff k G x _]
            change vertOfFirstIdx G hu ∈ (ψ (ψ.symm M)).1
            rw [ψ.apply_symm_apply]; exact huS
          have hcv : kTreeNodeContains k G 𝒯 (firstVertOf 𝒯 x) (idx % G.vertices.length) =
            true := by
            rw [← firstVertOf_vertOfFirstIdx G hv, kTreeNodeContains_iff k G x _]
            change vertOfFirstIdx G hv ∈ (ψ (ψ.symm M)).1
            rw [ψ.apply_symm_apply]; exact hvS
          have heven : kTreeVertIdCap k G 𝒯 (firstVertOf 𝒯 x) % 2 = 0 := by
            rw [kTreeCliqueTreeGraph_getD_firstVertOf, kTreeCliqueTreeGraphIso_even_iff]
            change (ψ (ψ.symm M)).1.ncard = k + 1
            rw [ψ.apply_symm_apply]; exact hSc
          exact hno (firstVertOf 𝒯 x) (firstVertOf_lt 𝒯 x)
            ⟨⟨⟨graphIsFirstVert_firstVertOf 𝒯 x, heven⟩, hcu⟩, hcv⟩
        · -- Fiber minimal nodes count ≤ 1
          intro v hv hbad
          obtain ⟨hvf, hge2⟩ := hbad
          let vV := vertOfFirstIdx G hvf
          have hlen_pos : 0 < 𝒯.vertices.length := by
            have := hT.connected.nonempty.some
            exact lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt 𝒯 this)
          have h0f : graphIsFirstVert 𝒯 0 = true :=
            (graphIsFirstVert_eq_true_iff 𝒯 0).mpr ⟨hlen_pos, fun _ hj => by omega⟩
          let r0 : {x // x ∈ 𝒯.vertices} := vertOfFirstIdx 𝒯 h0f
          have hr0_idx : firstVertOf 𝒯 r0 = 0 := firstVertOf_vertOfFirstIdx 𝒯 h0f
          have hprec_𝒯 : (𝒯.induced.induce {x | vV ∈ (ψ x).1}).Preconnected := by
            let eF : 𝒯.induced.induce {x | vV ∈ (ψ x).1} ≃g
                (kTreeCliqueTree G.induced k).induce {t : KTreeNode G.induced k | vV ∈ t.1} :=
              { toEquiv :=
                  { toFun := fun ⟨x, hx⟩ => ⟨ψ x, hx⟩
                    invFun := fun ⟨t, ht⟩ => ⟨ψ.symm t, by simpa using ht⟩
                    left_inv := fun ⟨x, _⟩ => Subtype.ext (ψ.symm_apply_apply x)
                    right_inv := fun ⟨t, _⟩ => Subtype.ext (ψ.apply_symm_apply t) }
                map_rel_iff' := fun {a b} => ψ.map_rel_iff }
            intro a b
            simpa using (hTD.preconnected_fiber vV (eF a) (eF b)).map eF.symm.toHom
          have huniq := (preconnected_induce_iff_minimal_le_one hT r0 {x | vV ∈ (ψ x).1}).mp hprec_𝒯
          let fil := (List.range 𝒯.vertices.length).filter fun x =>
            graphIsFirstVert 𝒯 x && kTreeNodeContains k G 𝒯 x v &&
            (decide (x = 0) || !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 x) v)
          have hfil_card : 2 ≤ fil.toFinset.card := by
            rw [List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
              ← List.countP_eq_length_filter]
            exact hge2
          obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < fil.toFinset.card)
          have hspec : ∀ i ∈ fil.toFinset, ∃ hi : graphIsFirstVert 𝒯 i = true,
              vV ∈ (ψ (vertOfFirstIdx 𝒯 hi)).1 ∧
              (vertOfFirstIdx 𝒯 hi = r0 ∨
                hT.treeParent r0 (vertOfFirstIdx 𝒯 hi) ∉ {x | vV ∈ (ψ x).1}) := by
            intro i hi
            rw [List.mem_toFinset, List.mem_filter] at hi
            have hcond := hi.2
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hcond
            have hif : graphIsFirstVert 𝒯 i = true := hcond.1.1
            have hcont : kTreeNodeContains k G 𝒯 i v = true := hcond.1.2
            refine ⟨hif, ?_, ?_⟩
            · rw [← firstVertOf_vertOfFirstIdx 𝒯 hif, ← firstVertOf_vertOfFirstIdx G hvf,
                kTreeNodeContains_iff] at hcont
              exact hcont
            · rcases hcond.2 with hi0 | hpfalse
              · left; apply firstVertOf_injective 𝒯
                rw [firstVertOf_vertOfFirstIdx, hr0_idx, hi0]
              · by_cases hxr : vertOfFirstIdx 𝒯 hif = r0
                · exact Or.inl hxr
                · right
                  intro hpar_in
                  have hp' : kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 i) v = false := hpfalse
                  rw [← firstVertOf_vertOfFirstIdx 𝒯 hif, ← hr0_idx,
                    treeParentIdx_spec hT r0 (vertOfFirstIdx 𝒯 hif) hxr,
                    ← firstVertOf_vertOfFirstIdx G hvf] at hp'
                  have ht := (kTreeNodeContains_iff k G (hT.treeParent r0 _) vV).mpr hpar_in
                  rw [ht] at hp'; cases hp'
          obtain ⟨h1f, hv1, hm1⟩ := hspec i₁ hi₁
          obtain ⟨h2f, hv2, hm2⟩ := hspec i₂ hi₂
          have heqV := huniq _ hv1 _ hv2 hm1 hm2
          have := congrArg (firstVertOf 𝒯) heqV
          rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this
          exact hne12 this

/-! ### Part 2: Theorem 4 (`ADKK12`, `main.tex:686-688`) and Non-Vacuity Witness -/

/-- Clamp arbitrary `permCode : ℕ` into a valid permutation code `< (k + 1) ^ (k + 1)`. -/
@[expose]
def clampPerm (k permCode : ℕ) : ℕ :=
  if isPermCode (k + 1) permCode then permCode else idPermCode (k + 1)

private theorem clampPerm_isPermCode (k permCode : ℕ) :
    isPermCode (k + 1) (clampPerm k permCode) = true := by
  unfold clampPerm
  split_ifs with h
  · exact h
  · exact idPermCode_isPermCode

private theorem clampPerm_lt (k permCode : ℕ) :
    clampPerm k permCode < (k + 1) ^ (k + 1) :=
  (isPermCode_iff.mp (clampPerm_isPermCode k permCode)).1

private theorem clampPerm_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (fun p : ℕ × Graph => clampPerm k p.1)
      (encPair encNat encGraph) encNat := by
  let encP := encPair encNat encGraph
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let P : ℕ × Graph → Bool := fun p => decide (p.1 < (k + 1) ^ (k + 1))
  have hP : ComputableInLogSpace P encP encBool :=
    natLt_bound_computableInLogSpace (budget_const ((k + 1) ^ (k + 1)))
  have hlogP : (fun p : ℕ × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S]; omega⟩
  have hp₁ : ComputableInSpace (fun p : ℕ × Graph => p.1) encP encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hclamp_ctx : ComputableInSpace (fun p : ℕ × Graph => clampPerm k p.1) encP encNat S :=
    (budget_ite (budget_isPermCode (k + 1) hp₁) hp₁ (budget_const (idPermCode (k + 1)))).of_enc_eq
      fun p => by unfold clampPerm; cases isPermCode (k + 1) p.1 <;> simp
  have htrue := (inSpace_restrict_of_encNat_le (budget_const ((k + 1) ^ (k + 1))) hclamp_ctx
    (pred := fun p => P p = true)
    fun p hp => length_encNat_mono (of_decide_eq_true hp).le).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hP htrue
    ((ComputableInLogSpace.const (idPermCode (k + 1))).restrict _)).congr_fun fun p => ?_
  by_cases hlt : p.1 < (k + 1) ^ (k + 1)
  · simp [P, hlt]
  · have hfalse : isPermCode (k + 1) p.1 = false :=
      Bool.eq_false_iff.mpr fun ht => hlt (isPermCode_iff.mp ht).1
    simp [P, hlt, clampPerm, hfalse]

/-- Candidate rooted canonical code of `(kTreeCliqueTreeGraph k G, kTreeColorList k G p, r₀)` for
permutation code `permCode`. -/
@[expose]
def kTreeCanonCand (k : ℕ) (G : Graph) (permCode : ℕ) : List Bool :=
  let p := clampPerm k permCode
  let 𝒯 := kTreeCliqueTreeGraph k G
  rootedColoredTreeCanon 𝒯 (kTreeColorList k G p) (treeCenterIdx 𝒯)

private theorem kTreeCanonCand_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
      (encPair encNat encGraph) encBits := by
  have h𝒯 : ComputableInLogSpace (fun p : ℕ × Graph => kTreeCliqueTreeGraph k p.2)
      (encPair encNat encGraph) encGraph :=
    (kTreeCliqueTreeGraph_computableInLogSpace k).comp' (ComputableInLogSpace.snd _ _)
  have hr₀ : ComputableInLogSpace (fun p : ℕ × Graph => treeCenterIdx (kTreeCliqueTreeGraph k p.2))
      (encPair encNat encGraph) encNat :=
    treeCenterIdx_inSpace.computableInLogSpace.comp' h𝒯
  have hcs : ComputableInLogSpace
      (fun p : ℕ × Graph => kTreeColorList k p.2 (clampPerm k p.1))
      (encPair encNat encGraph) (encList encNat) := by
    refine ((kTreeColorList_guarded_computableInLogSpace k).comp'
      (ComputableInLogSpace.pair (clampPerm_computableInLogSpace k)
        (ComputableInLogSpace.snd _ _))).congr_fun fun p => ?_
    simp [clampPerm_lt k p.1]
  have hcomp := rootedColoredTreeCanon_computableInLogSpace.comp'
    (ComputableInLogSpace.pair hr₀ (ComputableInLogSpace.pair h𝒯 hcs))
  exact hcomp.congr_fun fun _ => rfl

private def kTreeCanonMin (k : ℕ) (G : Graph) : List Bool :=
  kTreeCanonCand k G
    (lexMinIdx (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
      (fun _ => (k + 1) ^ (k + 1)) G)

private theorem kTreeCanonMin_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (kTreeCanonMin k) encGraph encBits := by
  have hm : ComputableInSpace (fun _ : Graph => (k + 1) ^ (k + 1)) encGraph encNat
      (fun G => Nat.log2 (encGraph G).length) :=
    budget_const ((k + 1) ^ (k + 1))
  have h := lexMinBits_computableInLogSpace hm (kTreeCanonCand_computableInLogSpace k)
  exact h.congr_fun fun _ => rfl

private def kTreeCanonBody (k : ℕ) (G : Graph) : List Bool :=
  if numFirstVerts G = k then [] else kTreeCanonMin k G

private theorem kTreeCanonBody_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (kTreeCanonBody k) encGraph encBits := by
  have htag : ComputableInLogSpace (fun G : Graph => decide (numFirstVerts G = k))
      encGraph encBool :=
    (budget_natEq numFirstVerts_inSpace (budget_const k)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype htag
    ((ComputableInLogSpace.const ([] : List Bool)).restrict _)
    ((kTreeCanonMin_computableInLogSpace k).restrict _)).congr_fun fun G => ?_
  unfold kTreeCanonBody
  by_cases h : numFirstVerts G = k
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 4 (`ADKK12`, `main.tex:686-688`)**: deterministic logarithmic-space canonical form for
`k`-trees (`k ≥ 1`), separating `K_k` (`numFirstVerts G = k`) via a tag bit and taking the
lexicographically minimal centred labelled clique-tree canonical code over all `(k + 1)!` centre
colourings for `|V| ≥ k + 1`. -/
def kTreeCanon (k : ℕ) (G : Graph) : List Bool :=
  encPair encBool encBits (decide (numFirstVerts G = k), kTreeCanonBody k G)

/-- **Theorem 4 (LogSpace bound)**: for every fixed `k : ℕ`, `kTreeCanon k` is computable in
deterministic logarithmic space. -/
theorem kTreeCanon_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (kTreeCanon k) encGraph encBits :=
  (ComputableInLogSpace.pair
    (budget_natEq numFirstVerts_inSpace (budget_const k)).computableInLogSpace
    (kTreeCanonBody_computableInLogSpace k)).encoding_comp

/-- **Theorem 4 (`ADKK12`, completeness)**: `kTreeCanon k` is a complete isomorphism
invariant for finite `k`-trees. -/
theorem kTreeCanon_completeInvariant {k : ℕ} {G₁ G₂ : Graph}
    (h₁ : G₁.induced.IsInductiveKTree k) (h₂ : G₂.induced.IsInductiveKTree k) :
    kTreeCanon k G₁ = kTreeCanon k G₂ ↔ Nonempty (G₁.induced ≃g G₂.induced) := by
  classical
  have hcard₁_ge := h₁.le_card
  have hcard₂_ge := h₂.le_card
  rw [← numFirstVerts_eq_card G₁] at hcard₁_ge
  rw [← numFirstVerts_eq_card G₂] at hcard₂_ge
  by_cases hn1 : numFirstVerts G₁ = k <;> by_cases hn2 : numFirstVerts G₂ = k
  · -- Both have `k` vertices: both are `K_k`, hence isomorphic and equal canon!
    have htop1 : G₁.induced = ⊤ :=
      h₁.eq_top_of_card_eq (by rw [← numFirstVerts_eq_card G₁]; exact hn1)
    have htop2 : G₂.induced = ⊤ :=
      h₂.eq_top_of_card_eq (by rw [← numFirstVerts_eq_card G₂]; exact hn2)
    have he : {x // x ∈ G₁.vertices} ≃ {x // x ∈ G₂.vertices} :=
      Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← numFirstVerts_eq_card G₁, ← numFirstVerts_eq_card G₂, hn1, hn2])
    have hiso : G₁.induced ≃g G₂.induced :=
      { toEquiv := he, map_rel_iff' := by rw [htop1, htop2]; simp }
    simp [kTreeCanon, kTreeCanonBody, hn1, hn2, Nonempty.intro hiso]
  · -- `|V₁| = k`, `|V₂| > k`: different tag bits AND cannot be isomorphic!
    constructor
    · intro heq
      have hpair := (encPair encBool encBits).injective heq
      have htag := congrArg Prod.fst hpair
      simp [hn1, hn2] at htag
    · rintro ⟨φ⟩
      have hcard_eq := Nat.card_congr φ.toEquiv
      rw [← numFirstVerts_eq_card G₁, ← numFirstVerts_eq_card G₂] at hcard_eq
      omega
  · -- `|V₁| > k`, `|V₂| = k`: different tag bits AND cannot be isomorphic!
    constructor
    · intro heq
      have hpair := (encPair encBool encBits).injective heq
      have htag := congrArg Prod.fst hpair
      simp [hn1, hn2] at htag
    · rintro ⟨φ⟩
      have hcard_eq := Nat.card_congr φ.toEquiv
      rw [← numFirstVerts_eq_card G₁, ← numFirstVerts_eq_card G₂] at hcard_eq
      omega
  · -- Main case: both `G₁, G₂` have `≥ k + 1` vertices!
    have hcard₁ : k + 1 ≤ Nat.card {x // x ∈ G₁.vertices} := by
      rw [← numFirstVerts_eq_card G₁]; omega
    have hcard₂ : k + 1 ≤ Nat.card {x // x ∈ G₂.vertices} := by
      rw [← numFirstVerts_eq_card G₂]; omega
    let 𝒯₁ := kTreeCliqueTreeGraph k G₁
    let 𝒯₂ := kTreeCliqueTreeGraph k G₂
    let ψ₁ := kTreeCliqueTreeGraphIso k G₁
    let ψ₂ := kTreeCliqueTreeGraphIso k G₂
    have hT₁ : 𝒯₁.induced.IsTree := ψ₁.isTree_iff.mpr (kTreeCliqueTree_isTree h₁ hcard₁)
    have hT₂ : 𝒯₂.induced.IsTree := ψ₂.isTree_iff.mpr (kTreeCliqueTree_isTree h₂ hcard₂)
    obtain ⟨R₁, hR₁, hR₁u⟩ := existsUnique_center_of_kTreeCliqueTreeGraph h₁ hcard₁
    obtain ⟨R₂, hR₂, hR₂u⟩ := existsUnique_center_of_kTreeCliqueTreeGraph h₂ hcard₂
    have hR₁_iff : ∀ u, IsGraphCenter 𝒯₁.induced u ↔ u = R₁ := fun u =>
      ⟨fun h => hR₁u u h, fun h => h ▸ hR₁⟩
    have hR₂_iff : ∀ u, IsGraphCenter 𝒯₂.induced u ↔ u = R₂ := fun u =>
      ⟨fun h => hR₂u u h, fun h => h ▸ hR₂⟩
    have hcen₁ : treeCenterIdx 𝒯₁ = firstVertOf 𝒯₁ R₁ := treeCenterIdx_spec hT₁ hR₁_iff
    have hcen₂ : treeCenterIdx 𝒯₂ = firstVertOf 𝒯₂ R₂ := treeCenterIdx_spec hT₂ hR₂_iff
    have hpow_pos : 0 < (k + 1) ^ (k + 1) := Nat.pow_pos (Nat.succ_pos k)
    constructor
    · intro hcan
      have hpair := (encPair encBool encBits).injective hcan
      have hbody : kTreeCanonCand k G₁
            (lexMinIdx (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
              (fun _ => (k + 1) ^ (k + 1)) G₁) =
          kTreeCanonCand k G₂
            (lexMinIdx (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
              (fun _ => (k + 1) ^ (k + 1)) G₂) := by
        have := congrArg Prod.snd hpair
        simpa [kTreeCanonBody, kTreeCanonMin, hn1, hn2] using this
      set p₁ := clampPerm k (lexMinIdx (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
        (fun _ => (k + 1) ^ (k + 1)) G₁)
      set p₂ := clampPerm k (lexMinIdx (fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
        (fun _ => (k + 1) ^ (k + 1)) G₂)
      have hp₁ : isPermCode (k + 1) p₁ = true := clampPerm_isPermCode k _
      have hp₂ : isPermCode (k + 1) p₂ = true := clampPerm_isPermCode k _
      obtain ⟨χ₁, hχ₁, _⟩ := existsUnique_coloring_of_permCode h₁ hcard₁ R₁ hp₁
      obtain ⟨χ₂, hχ₂, _⟩ := existsUnique_coloring_of_permCode h₂ hcard₂ R₂ hp₂
      change rootedColoredTreeCanon 𝒯₁ (kTreeColorList k G₁ p₁) (treeCenterIdx 𝒯₁) =
        rootedColoredTreeCanon 𝒯₂ (kTreeColorList k G₂ p₂) (treeCenterIdx 𝒯₂) at hbody
      rw [hcen₁, hcen₂] at hbody
      obtain ⟨eT, _, hcol⟩ := (rootedColoredTreeCanon_completeInvariant hT₁ hT₂ R₁ R₂).mp hbody
      refine (kTree_iso_iff_exists_coloring_treeIso h₁ h₂ hcard₁ hcard₂).mpr
        ⟨χ₁, χ₂, (ψ₁.symm.trans eT).trans ψ₂, fun M => ?_⟩
      have hc1 : colorOf 𝒯₁ (kTreeColorList k G₁ p₁) (ψ₁.symm M).1 =
          kTreeNodeLabel χ₁ (ψ₁ (ψ₁.symm M)) :=
        colorOf_kTreeColorList_eq h₁ hcard₁ hR₁_iff hp₁ χ₁ hχ₁ (ψ₁.symm M)
      have hc2 : colorOf 𝒯₂ (kTreeColorList k G₂ p₂) (eT (ψ₁.symm M)).1 =
          kTreeNodeLabel χ₂ (ψ₂ (eT (ψ₁.symm M))) :=
        colorOf_kTreeColorList_eq h₂ hcard₂ hR₂_iff hp₂ χ₂ hχ₂ (eT (ψ₁.symm M))
      have hsame := hcol (ψ₁.symm M)
      rw [ψ₁.apply_symm_apply] at hc1
      change kTreeNodeLabel χ₂ (ψ₂ (eT (ψ₁.symm M))) = kTreeNodeLabel χ₁ M
      exact hc2.symm.trans (hsame.trans hc1)
    · rintro ⟨φ⟩
      unfold kTreeCanon kTreeCanonBody kTreeCanonMin
      simp only [hn1, hn2, decide_false, ↓reduceIte]
      congr 1
      refine Prod.ext rfl ?_
      refine lexMinBits_eq_of_same_image
        (g₁ := fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
        (g₂ := fun p : ℕ × Graph => kTreeCanonCand k p.2 p.1)
        (m₁ := fun _ => (k + 1) ^ (k + 1))
        (m₂ := fun _ => (k + 1) ^ (k + 1))
        (a := G₁) (b := G₂) hpow_pos hpow_pos ?_ ?_
      · intro i _
        set p₁ := clampPerm k i
        have hp₁ : isPermCode (k + 1) p₁ = true := clampPerm_isPermCode k i
        obtain ⟨χ₁, hχ₁, _⟩ := existsUnique_coloring_of_permCode h₁ hcard₁ R₁ hp₁
        let χ₂ : G₂.induced.Coloring (Fin (k + 1)) :=
          SimpleGraph.Coloring.mk (fun v => χ₁ (φ.symm v)) fun hab =>
            χ₁.valid (φ.symm.map_rel_iff.mpr hab)
        obtain ⟨p₂, hp₂, hχ₂⟩ := exists_permCode_of_coloring R₂ χ₂
        refine ⟨p₂, (isPermCode_iff.mp hp₂).1, ?_⟩
        change rootedColoredTreeCanon 𝒯₁ (kTreeColorList k G₁ p₁) (treeCenterIdx 𝒯₁) =
          rootedColoredTreeCanon 𝒯₂ (kTreeColorList k G₂ (clampPerm k p₂)) (treeCenterIdx 𝒯₂)
        have hcl₂ : clampPerm k p₂ = p₂ := by simp [clampPerm, hp₂]
        rw [hcl₂, hcen₁, hcen₂, rootedColoredTreeCanon_completeInvariant hT₁ hT₂ R₁ R₂]
        let eT : 𝒯₁.induced ≃g 𝒯₂.induced := (ψ₁.trans (kTreeCliqueTreeIso k φ)).trans ψ₂.symm
        have heR : eT R₁ = R₂ := (hR₂_iff (eT R₁)).mp ((isGraphCenter_iso_iff eT R₁).mpr hR₁)
        refine ⟨eT, heR, fun x => ?_⟩
        rw [colorOf_kTreeColorList_eq h₁ hcard₁ hR₁_iff hp₁ χ₁ hχ₁ x,
          colorOf_kTreeColorList_eq h₂ hcard₂ hR₂_iff hp₂ χ₂ hχ₂ (eT x)]
        have hM_eq : ψ₂ (eT x) = kTreeCliqueTreeIso k φ (ψ₁ x) := by
          simp [eT, RelIso.trans_apply]
        change kTreeNodeLabel χ₂ (ψ₂ (eT x)) = kTreeNodeLabel χ₁ (ψ₁ x)
        rw [hM_eq, kTreeNodeLabel_eq, kTreeNodeLabel_eq]
        have hval : (kTreeCliqueTreeIso k φ (ψ₁ x)).1 = φ '' (ψ₁ x).1 :=
          kTreeCliqueTreeIso_apply_val k φ (ψ₁ x)
        have hnc : (kTreeCliqueTreeIso k φ (ψ₁ x)).1.ncard = (ψ₁ x).1.ncard := by
          rw [hval]; exact Set.ncard_image_of_injective _ φ.injective
        by_cases hkx : (ψ₁ x).1.ncard = k
        · have hkx' : (kTreeCliqueTreeIso k φ (ψ₁ x)).1.ncard = k := hnc.trans hkx
          simp only [hkx, hkx', ↓reduceDIte]
          congr 1
          symm
          rw [missingColor_eq_iff]
          intro w hw
          rw [hval] at hw
          rcases hw with ⟨v, hv, rfl⟩
          change χ₁ (φ.symm (φ v)) ≠ _
          rw [φ.symm_apply_apply]
          exact missingColor_notMem χ₁ (ψ₁ x).2.1 (ψ₁ x).2.2.1 hkx v hv
        · have hkx' : (kTreeCliqueTreeIso k φ (ψ₁ x)).1.ncard ≠ k := hnc.symm ▸ hkx
          simp [hkx, hkx']
      · intro j _
        set p₂ := clampPerm k j
        have hp₂ : isPermCode (k + 1) p₂ = true := clampPerm_isPermCode k j
        obtain ⟨χ₂, hχ₂, _⟩ := existsUnique_coloring_of_permCode h₂ hcard₂ R₂ hp₂
        let χ₁ : G₁.induced.Coloring (Fin (k + 1)) :=
          SimpleGraph.Coloring.mk (fun v => χ₂ (φ v)) fun hab =>
            χ₂.valid (φ.map_rel_iff.mpr hab)
        obtain ⟨p₁, hp₁, hχ₁⟩ := exists_permCode_of_coloring R₁ χ₁
        refine ⟨p₁, (isPermCode_iff.mp hp₁).1, ?_⟩
        change rootedColoredTreeCanon 𝒯₂ (kTreeColorList k G₂ p₂) (treeCenterIdx 𝒯₂) =
          rootedColoredTreeCanon 𝒯₁ (kTreeColorList k G₁ (clampPerm k p₁)) (treeCenterIdx 𝒯₁)
        have hcl₁ : clampPerm k p₁ = p₁ := by simp [clampPerm, hp₁]
        rw [hcl₁, hcen₁, hcen₂, rootedColoredTreeCanon_completeInvariant hT₂ hT₁ R₂ R₁]
        let eT : 𝒯₂.induced ≃g 𝒯₁.induced := (ψ₂.trans (kTreeCliqueTreeIso k φ.symm)).trans ψ₁.symm
        have heR : eT R₂ = R₁ := (hR₁_iff (eT R₂)).mp ((isGraphCenter_iso_iff eT R₂).mpr hR₂)
        refine ⟨eT, heR, fun x => ?_⟩
        rw [colorOf_kTreeColorList_eq h₂ hcard₂ hR₂_iff hp₂ χ₂ hχ₂ x,
          colorOf_kTreeColorList_eq h₁ hcard₁ hR₁_iff hp₁ χ₁ hχ₁ (eT x)]
        have hM_eq : ψ₁ (eT x) = kTreeCliqueTreeIso k φ.symm (ψ₂ x) := by
          simp [eT, RelIso.trans_apply]
        change kTreeNodeLabel χ₁ (ψ₁ (eT x)) = kTreeNodeLabel χ₂ (ψ₂ x)
        rw [hM_eq, kTreeNodeLabel_eq, kTreeNodeLabel_eq]
        have hval : (kTreeCliqueTreeIso k φ.symm (ψ₂ x)).1 = φ.symm '' (ψ₂ x).1 :=
          kTreeCliqueTreeIso_apply_val k φ.symm (ψ₂ x)
        have hnc : (kTreeCliqueTreeIso k φ.symm (ψ₂ x)).1.ncard = (ψ₂ x).1.ncard := by
          rw [hval]; exact Set.ncard_image_of_injective _ φ.symm.injective
        by_cases hkx : (ψ₂ x).1.ncard = k
        · have hkx' : (kTreeCliqueTreeIso k φ.symm (ψ₂ x)).1.ncard = k := hnc.trans hkx
          simp only [hkx, hkx', ↓reduceDIte]
          congr 1
          symm
          rw [missingColor_eq_iff]
          intro w hw
          rw [hval] at hw
          rcases hw with ⟨v, hv, rfl⟩
          change χ₂ (φ (φ.symm v)) ≠ _
          rw [φ.apply_symm_apply]
          exact missingColor_notMem χ₂ (ψ₂ x).2.1 (ψ₂ x).2.2.1 hkx v hv
        · have hkx' : (kTreeCliqueTreeIso k φ.symm (ψ₂ x)).1.ncard ≠ k := hnc.symm ▸ hkx
          simp [hkx, hkx']

/-- **`k`-Tree Isomorphism** decision problem on `encGraphIsomorphism` (`main.tex:686-688`). -/
@[expose]
def KTreeIsomorphism (k : ℕ) : Set GraphIsomorphismInstance :=
  {x | x.first.induced.IsInductiveKTree k ∧ x.second.induced.IsInductiveKTree k ∧
    Nonempty (x.first.induced ≃g x.second.induced)}

/-- **Theorem 4 (`ADKK12`, `main.tex:686-688`)**: for every fixed `k ≥ 1`, `k`-Tree Isomorphism is
decidable in deterministic logarithmic space (`KTreeIsomorphism k ∈ L`). -/
theorem kTreeIsomorphism_mem_L {k : ℕ} (hk : 1 ≤ k) :
    KTreeIsomorphism k ∈ Cslib.Complexity.L encGraphIsomorphism := by
  let dec : GraphIsomorphismInstance → Bool := fun x =>
    isKTreeBool k x.first && isKTreeBool k x.second &&
      decide (kTreeCanon k x.first = kTreeCanon k x.second)
  refine ⟨dec, ?_, fun x => ?_⟩
  · have hfirst := graphIso_first_logSpace
    have hsecond := graphIso_second_logSpace
    have hK1 := (isKTreeBool_computableInLogSpace k).comp' hfirst
    have hK2 := (isKTreeBool_computableInLogSpace k).comp' hsecond
    have heq := eqBits_computableInLogSpace
      ((kTreeCanon_computableInLogSpace k).comp' hfirst)
      ((kTreeCanon_computableInLogSpace k).comp' hsecond)
    exact (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
      (budget_prod
        (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
          (budget_prod (hK1.inSpace_of_length_log ⟨1, fun _ => by simp⟩)
            (hK2.inSpace_of_length_log ⟨1, fun _ => by simp⟩)))
        (heq.inSpace_of_length_log ⟨1, fun _ => by simp⟩))).computableInLogSpace
  · simp only [KTreeIsomorphism, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isKTreeBool_eq_true_iff hk, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, hiso⟩
      exact ⟨⟨h1, h2⟩, (kTreeCanon_completeInvariant h1 h2).mpr hiso⟩
    · rintro ⟨⟨h1, h2⟩, hcan⟩
      exact ⟨h1, h2, (kTreeCanon_completeInvariant h1 h2).mp hcan⟩

/-- Non-vacuity witness for `KTreeIsomorphism 2`: two differently labelled 4-vertex `2`-trees
(`K_4 - e`, two triangles sharing an edge) are isomorphic `2`-trees. -/
theorem kTreeIsomorphism_witness :
    (⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 0), (1, 3), (2, 3)]⟩,
      ⟨[10, 20, 30, 40], [(10, 20), (20, 30), (30, 10), (20, 40), (30, 40)]⟩⟩ :
      GraphIsomorphismInstance) ∈ KTreeIsomorphism 2 := by
  let G₁ : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 0), (1, 3), (2, 3)]⟩
  let G₂ : Graph := ⟨[10, 20, 30, 40], [(10, 20), (20, 30), (30, 10), (20, 40), (30, 40)]⟩
  let v0 : {x // x ∈ G₁.vertices} := ⟨0, by simp [G₁]⟩
  let v1 : {x // x ∈ G₁.vertices} := ⟨1, by simp [G₁]⟩
  let v2 : {x // x ∈ G₁.vertices} := ⟨2, by simp [G₁]⟩
  let v3 : {x // x ∈ G₁.vertices} := ⟨3, by simp [G₁]⟩
  -- `G₁` is built from triangle `{0, 1, 2}` (`K_3`, itself `isKTree_top_succ`) by attaching `v3`
  -- to the `2`-clique `{v1, v2}`!
  let H₁ := G₁.induced.induce ({v3}ᶜ : Set {x // x ∈ G₁.vertices})
  have hH₁_top : H₁ = ⊤ := by
    ext ⟨⟨a, ha⟩, ha3⟩ ⟨⟨b, hb⟩, hb3⟩
    change (a ≠ b ∧ ((a, b) ∈ G₁.edges ∨ (b, a) ∈ G₁.edges)) ↔
      (⟨⟨a, ha⟩, ha3⟩ : ↥({v3}ᶜ : Set {x // x ∈ G₁.vertices})) ≠ ⟨⟨b, hb⟩, hb3⟩
    have ha3' : a ≠ 3 := fun h => ha3 (Subtype.ext h)
    have hb3' : b ≠ 3 := fun h => hb3 (Subtype.ext h)
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by simpa [G₁, ha3'] using ha) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by simpa [G₁, hb3'] using hb) with rfl | rfl | rfl <;>
    simp [G₁]
  have hH₁_card : Nat.card ↥({v3}ᶜ : Set {x // x ∈ G₁.vertices}) = 3 := by
    let e : Fin 3 ≃ ↥({v3}ᶜ : Set {x // x ∈ G₁.vertices}) :=
      { toFun := fun i =>
          if i.1 = 0 then ⟨v0, by simp [v0, v3]⟩
          else if i.1 = 1 then ⟨v1, by simp [v1, v3]⟩
          else ⟨v2, by simp [v2, v3]⟩
        invFun := fun ⟨⟨x, _⟩, _⟩ =>
          if x = 0 then ⟨0, by omega⟩ else if x = 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨⟨x, hx⟩, hx3⟩ => by
          have hx3' : x ≠ 3 := fun h => hx3 (Subtype.ext h)
          rcases (show x = 0 ∨ x = 1 ∨ x = 2 by simpa [G₁, hx3'] using hx) with
            rfl | rfl | rfl <;> rfl }
    rw [← Nat.card_congr e, Nat.card_fin]
  have hH₁_ktree : H₁.IsInductiveKTree 2 := by
    rw [hH₁_top]; exact isKTree_top_succ (by omega) hH₁_card
  have hnb3 : G₁.induced.neighborSet v3 = {v1, v2} := by
    ext ⟨x, hx⟩
    change (3 ≠ x ∧ ((3, x) ∈ G₁.edges ∨ (x, 3) ∈ G₁.edges)) ↔
      ⟨x, hx⟩ = v1 ∨ ⟨x, hx⟩ = v2
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by simpa [G₁] using hx) with
      rfl | rfl | rfl | rfl <;> simp [G₁, v1, v2]
  have hcl12 : G₁.induced.IsClique ({v1, v2} : Set {x // x ∈ G₁.vertices}) := by
    intro a ha b hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨by decide, Or.inl (by simp [G₁, v1, v2])⟩
    · exact ⟨by decide, Or.inr (by simp [G₁, v1, v2])⟩
    · exact absurd rfl hab
  have hK1 : G₁.induced.IsInductiveKTree 2 :=
    SimpleGraph.IsInductiveKTree.addVertex v3 {v1, v2} hcl12 (Set.toFinite _)
      (Set.ncard_pair (by simp [v1, v2])) hnb3 hH₁_ktree
  let f : {x // x ∈ G₁.vertices} → {x // x ∈ G₂.vertices} := fun x =>
    if x.1 = 0 then ⟨10, by simp [G₂]⟩
    else if x.1 = 1 then ⟨20, by simp [G₂]⟩
    else if x.1 = 2 then ⟨30, by simp [G₂]⟩
    else ⟨40, by simp [G₂]⟩
  let g : {x // x ∈ G₂.vertices} → {x // x ∈ G₁.vertices} := fun y =>
    if y.1 = 10 then ⟨0, by simp [G₁]⟩
    else if y.1 = 20 then ⟨1, by simp [G₁]⟩
    else if y.1 = 30 then ⟨2, by simp [G₁]⟩
    else ⟨3, by simp [G₁]⟩
  have hφ : G₁.induced ≃g G₂.induced :=
    ⟨⟨f, g, fun ⟨x, hx⟩ => by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by simpa [G₁] using hx) with
        rfl | rfl | rfl | rfl <;> rfl,
      fun ⟨y, hy⟩ => by
      rcases (show y = 10 ∨ y = 20 ∨ y = 30 ∨ y = 40 by simpa [G₂] using hy) with
        rfl | rfl | rfl | rfl <;> rfl⟩,
      fun {a b} => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        change (f ⟨a, ha⟩).1 ≠ (f ⟨b, hb⟩).1 ∧
            (((f ⟨a, ha⟩).1, (f ⟨b, hb⟩).1) ∈ G₂.edges ∨
              ((f ⟨b, hb⟩).1, (f ⟨a, ha⟩).1) ∈ G₂.edges) ↔
          a ≠ b ∧ ((a, b) ∈ G₁.edges ∨ (b, a) ∈ G₁.edges)
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by simpa [G₁] using ha) with
          rfl | rfl | rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by simpa [G₁] using hb) with
          rfl | rfl | rfl | rfl <;>
        simp [f, G₁, G₂]⟩
  exact ⟨hK1, (hφ.isInductiveKTree_iff 2).mp hK1, ⟨hφ⟩⟩

end Papers.arxiv_2408_10338
