module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.LeafIntervalRemoval

/-!
# Graded Chain Covers of Finite Graded Tree Posets (Lemma 2.8)

This module formalizes Lemma 2.8 and prefix tree/duality
preservation for graded chain covers from Subsection 2.1 of `arXiv:2405.09635v2` (*On the number
of $P$-free set systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C.
Wigal), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.IsGradedChainCover.isConnected_induce_prefix`,
  `Papers.arxiv_2405_09635.IsGradedChainCover.isTreePoset_prefix`: every prefix union
  $\bigcup_{i \le j} C_i$ of a graded chain cover of a finite tree poset $P$ induces a connected
  Hasse subgraph and is itself a tree poset.
* `Papers.arxiv_2405_09635.IsGradedChainCover.of_dual`,
  `Papers.arxiv_2405_09635.IsGradedChainCover.dual`: order-duality transport for graded chain
  covers.
* `Papers.arxiv_2405_09635.exists_graded_chain_cover`: Lemma 2.8,
  existence of a graded chain cover for every finite graded tree poset.
* `Papers.arxiv_2405_09635.exists_chain_cover_literal_conditions`: literal conditions (i)–(iii)
  of Lemma 2.8 derived from `exists_graded_chain_cover`.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:decomposition}` (lines 243–268): `exists_graded_chain_cover`,
    `exists_chain_cover_literal_conditions`, `IsGradedChainCover.isTreePoset_prefix`.

## Formalization notes

* In `\label{lem:decomposition}` (lines 243–250), condition (iii) requires
  $C_j \setminus I_j \subseteq C_i$ for some $i < j$ without explicitly stating
  $C_j \setminus I_j \neq \emptyset$, whereas the proof (lines 257–267, via Lemma 2.7
  `\label{lem:boris_decomposition}`) constructs $C_j$ with $I_j$ attaching to an element
  $u \in C_j \setminus I_j$, and Lemma 2.10 (`\label{lem:AuxSupersat1}`, line 323) invokes
  Lemma 2.8 to obtain $|C_\ell \setminus I| > 0$. `IsGradedChainCover` includes
  `(C j \ chainIncrement C j).Nonempty` in `diff_subset_prev` (established in
  `exists_graded_chain_cover`), while `exists_chain_cover_literal_conditions` records the
  literal conditions without `(C j \ chainIncrement C j).Nonempty`.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

private lemma walk_mem_head_or_tail {V : Type*} {G : SimpleGraph V} {a b z : V} {w : G.Walk a b}
    (hz : z ∈ w.support) : z = a ∨ z ∈ w.support.tail := by cases w <;> simp_all

private lemma connected_induce_of_inter {V : Type*} {G : SimpleGraph V} {A B U : Set V}
    (hU : U = A ∪ B) (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {z₀ : V} (hzA : z₀ ∈ A) (hzB : z₀ ∈ B) : (G.induce U).Connected := by
  have : Nonempty U := ⟨⟨z₀, hU ▸ Or.inl hzA⟩⟩
  let homA : G.induce A →g G.induce U := ⟨fun t ↦ ⟨t.1, hU ▸ Or.inl t.2⟩, fun h ↦ h⟩
  let homB : G.induce B →g G.induce U := ⟨fun t ↦ ⟨t.1, hU ▸ Or.inr t.2⟩, fun h ↦ h⟩
  have hreach : ∀ x : U, (G.induce U).Reachable ⟨z₀, hU ▸ Or.inl hzA⟩ x := fun ⟨x, hx⟩ ↦
    (hU ▸ hx).elim (fun hxA ↦ ⟨(hA.preconnected ⟨z₀, hzA⟩ ⟨x, hxA⟩).some.map homA⟩)
      fun hxB ↦ ⟨(hB.preconnected ⟨z₀, hzB⟩ ⟨x, hxB⟩).some.map homB⟩
  exact SimpleGraph.Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)

/-- Every prefix union $\bigcup_{i \le j} C_i$ of a graded chain cover of a finite tree poset $P$
induces a connected subgraph of `SimpleGraph.hasse P`. -/
theorem IsGradedChainCover.isConnected_induce_prefix {P : Type*} [PartialOrder P] [Finite P]
    {ℓ : ℕ} {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C) (hP : IsTreePoset P) (j : Fin ℓ) :
    ((SimpleGraph.hasse P).induce (chainPrefixUnion C j)).Connected := by
  have : Nonempty P := hP.nonempty
  suffices hconn : ∀ (n : ℕ) (hn : n < ℓ),
      ((SimpleGraph.hasse P).induce (chainPrefixUnion C ⟨n, hn⟩)).Connected from hconn j.1 j.2
  intro n; induction n with
  | zero =>
    intro hn
    have heq : chainPrefixUnion C ⟨0, hn⟩ = C ⟨0, hn⟩ := Set.ext fun x ↦ by
      rw [mem_chainPrefixUnion]
      exact ⟨fun ⟨i, hi, hx⟩ ↦
        (Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hi)) : i = ⟨0, hn⟩) ▸ hx,
        fun hx ↦ ⟨⟨0, hn⟩, le_rfl, hx⟩⟩
    exact heq ▸ isConnected_induce_hasse_of_isMaxChain (hC.isMaxChain ⟨0, hn⟩)
  | succ m ih =>
    intro hn
    let j₀ : Fin ℓ := ⟨m, Nat.lt_of_succ_lt hn⟩; let j₁ : Fin ℓ := ⟨m + 1, hn⟩
    have hU : chainPrefixUnion C j₁ = chainPrefixUnion C j₀ ∪ C j₁ := Set.ext fun x ↦ by
      simp only [mem_chainPrefixUnion, Set.mem_union, Fin.le_def, j₀, j₁]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ (Nat.lt_or_eq_of_le hi).elim
          (fun hlt ↦ Or.inl ⟨i, Nat.le_of_lt_succ hlt, hx⟩)
          fun heq ↦ Or.inr ((Fin.ext heq : i = ⟨m + 1, hn⟩) ▸ hx),
        fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.le_succ_of_le hi, hx⟩)
          fun hx ↦ ⟨j₁, le_rfl, hx⟩⟩
    obtain ⟨⟨z₀, hz₀_C, hz₀_not⟩, _⟩ := hC.diff_subset_prev j₁ (Nat.succ_pos m)
    obtain ⟨i, hi_lt, hzi⟩ : ∃ i : Fin ℓ, i < j₁ ∧ z₀ ∈ C i := by
      by_contra! hall; exact hz₀_not (mem_chainIncrement.mpr ⟨hz₀_C, hall⟩)
    exact connected_induce_of_inter hU (ih j₀.2)
      (isConnected_induce_hasse_of_isMaxChain (hC.isMaxChain j₁))
      (mem_chainPrefixUnion.mpr ⟨i, Nat.le_of_lt_succ hi_lt, hzi⟩) hz₀_C

/-- Every prefix union $\bigcup_{i \le j} C_i$ of a graded chain cover of a finite tree poset $P$
is itself a tree poset. -/
theorem IsGradedChainCover.isTreePoset_prefix {P : Type*} [PartialOrder P] [Finite P]
    {ℓ : ℕ} {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C) (hP : IsTreePoset P) (j : Fin ℓ) :
    IsTreePoset (chainPrefixUnion C j) :=
  isTreePoset_of_connected_induce_hasse hP (hC.isConnected_induce_prefix hP j)

/-- Dualizing a graded chain cover on $P^{\mathrm{op}}$ gives a graded chain cover on $P$. -/
theorem IsGradedChainCover.of_dual {P : Type*} [PartialOrder P] {ℓ : ℕ}
    {C : Fin ℓ → Set Pᵒᵈ} (hC : IsGradedChainCover Pᵒᵈ C) :
    IsGradedChainCover P (fun i ↦ OrderDual.ofDual '' C i) := by
  let C' : Fin ℓ → Set P := fun i ↦ OrderDual.ofDual '' C i
  have hch : ∀ A : Set Pᵒᵈ, IsChain (· ≤ ·) (OrderDual.ofDual '' A) ↔ IsChain (· ≤ ·) A :=
    fun A ↦ ⟨fun h x hx y hy hne ↦ by
      rcases h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (OrderDual.ofDual.injective.ne hne) with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2,
      fun h _ ⟨x, hx, hxa⟩ _ ⟨y, hy, hya⟩ hne ↦ by
      subst hxa hya
      rcases h hx hy (fun hxy ↦ hne (congrArg OrderDual.ofDual hxy)) with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2⟩
  have hpre : ∀ j : Fin ℓ, chainPrefixUnion C' j = OrderDual.ofDual '' chainPrefixUnion C j :=
      fun j ↦ Set.ext fun x ↦ by
    simp only [mem_chainPrefixUnion, Set.mem_image, C']
    exact ⟨fun ⟨i, hij, a, ha, hax⟩ ↦ ⟨a, ⟨i, hij, ha⟩, hax⟩,
      fun ⟨a, ⟨i, hij, ha⟩, hax⟩ ↦ ⟨i, hij, a, ha, hax⟩⟩
  have hinc : ∀ j : Fin ℓ, chainIncrement C' j = OrderDual.ofDual '' chainIncrement C j :=
      fun j ↦ Set.ext fun x ↦ by
    simp only [mem_chainIncrement, Set.mem_image, C']
    exact ⟨fun ⟨⟨a, ha, hax⟩, hall⟩ ↦ ⟨a, ⟨ha, fun i hij hai ↦ hall i hij ⟨a, hai, hax⟩⟩, hax⟩,
      fun ⟨a, ⟨ha, hall⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, fun i hij ⟨b, hb, hbx⟩ ↦
        hall i hij (OrderDual.ofDual.injective (hax.trans hbx.symm) ▸ hb)⟩⟩
  refine ⟨hC.one_le_len, fun i ↦ ?_, fun j ↦ ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hc, hm⟩ := hC.isMaxChain i
    refine ⟨(hch _).mpr hc, fun B hB hsub ↦ ?_⟩
    have himgB : OrderDual.ofDual '' (OrderDual.toDual '' B) = B := by ext z; simp
    have hA : IsChain (· ≤ ·) (OrderDual.toDual '' B) := (hch _).mp (himgB.symm ▸ hB)
    have hCA : C i = OrderDual.toDual '' B :=
      hm hA fun x hx ↦ ⟨OrderDual.ofDual x, hsub ⟨x, hx, rfl⟩, rfl⟩
    change OrderDual.ofDual '' C i = B; rw [hCA]; ext z; simp
  · let e : (chainPrefixUnion C j)ᵒᵈ ≃o chainPrefixUnion C' j :=
      { toFun := fun x ↦ ⟨OrderDual.ofDual (OrderDual.ofDual x).1,
          hpre j ▸ ⟨(OrderDual.ofDual x).1, (OrderDual.ofDual x).2, rfl⟩⟩
        invFun := fun y ↦ OrderDual.toDual ⟨OrderDual.toDual y.1, by
          obtain ⟨a, ha, hay⟩ := (hpre j ▸ y.2 : y.1 ∈ OrderDual.ofDual '' chainPrefixUnion C j)
          exact (show a = OrderDual.toDual y.1 from OrderDual.ofDual.injective hay) ▸ ha⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨(OrderIso.isGradedPoset_iff e).mp ((isGradedPoset_dual_iff _).mpr
      (hC.prefix_graded_height j).1), ?_⟩
    rw [← OrderIso.posetHeight_eq e, posetHeight_dual, (hC.prefix_graded_height j).2,
      posetHeight_dual]
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ :=
      Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hC.iUnion_eq_univ (OrderDual.toDual x))
    exact ⟨i, OrderDual.toDual x, hi, rfl⟩
  · obtain ⟨hne, ⟨a, b, hab⟩, ⟨v, hv, hext⟩⟩ := hC.increment_interval_extremal j hj
    refine ⟨hinc j ▸ hne.image _, ⟨OrderDual.ofDual b, OrderDual.ofDual a, ?_⟩,
      ⟨OrderDual.ofDual v, hinc j ▸ ⟨v, hv, rfl⟩, hext.symm⟩⟩
    rw [hinc j, hab]; ext z
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨hw.2, hw.1⟩, fun hz ↦ ⟨OrderDual.toDual z, ⟨hz.2, hz.1⟩, rfl⟩⟩
  · obtain ⟨hne, i, hij, hsub⟩ := hC.diff_subset_prev j hj
    have hdiff : C' j \ chainIncrement C' j = OrderDual.ofDual '' (C j \ chainIncrement C j) := by
      rw [hinc j]; exact (Set.image_sdiff OrderDual.ofDual.injective _ _).symm
    exact ⟨hdiff ▸ hne.image _, i, hij, hdiff ▸ Set.image_mono hsub⟩

/-- Dualizing a graded chain cover on $P$ gives a graded chain cover on $P^{\mathrm{op}}$. -/
theorem IsGradedChainCover.dual {P : Type*} [PartialOrder P] {ℓ : ℕ}
    {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C) :
    IsGradedChainCover Pᵒᵈ (fun i ↦ OrderDual.toDual '' C i) := by
  let C' : Fin ℓ → Set Pᵒᵈ := fun i ↦ OrderDual.toDual '' C i
  have hmc_dual : ∀ S : Set P, IsMaxChain (· ≤ ·) (OrderDual.toDual '' S) ↔ IsMaxChain (· ≤ ·) S :=
    fun S ↦ by
      have hch : ∀ T : Set P, IsChain (· ≤ ·) (OrderDual.toDual '' T) ↔ IsChain (· ≤ ·) T :=
        fun T ↦
          ⟨fun h x hx y hy hne ↦ (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne).symm,
           fun h _ ⟨x, hx, hax⟩ _ ⟨y, hy, hay⟩ hne ↦ by
             subst hax hay; exact (h hx hy hne).symm⟩
      refine ⟨fun ⟨hc, hm⟩ ↦ ⟨(hch S).mp hc, fun T hT hST ↦ Set.image_injective.mpr
          OrderDual.toDual.injective (hm ((hch T).mpr hT) (Set.image_mono hST))⟩,
        fun ⟨hc, hm⟩ ↦ ⟨(hch S).mpr hc, fun T hT hST ↦ ?_⟩⟩
      let U : Set P := OrderDual.ofDual '' T
      have hTU : OrderDual.toDual '' U = T := by ext z; simp [U]
      rw [← hTU, ← hm ((hch U).mp (hTU.symm ▸ hT)) fun x hx ↦
        ⟨OrderDual.toDual x, hST ⟨x, hx, rfl⟩, rfl⟩]
  have hpref_eq : ∀ j : Fin ℓ,
      chainPrefixUnion C' j = OrderDual.toDual '' chainPrefixUnion C j := fun j ↦ by
    ext x; simp only [mem_chainPrefixUnion, C', Set.mem_image]
    exact ⟨fun ⟨i, hi, y, hy, hyx⟩ ↦ ⟨y, ⟨i, hi, hy⟩, hyx⟩,
      fun ⟨y, ⟨i, hi, hy⟩, hyx⟩ ↦ ⟨i, hi, y, hy, hyx⟩⟩
  have hinc_eq : ∀ j : Fin ℓ,
      chainIncrement C' j = OrderDual.toDual '' chainIncrement C j := fun j ↦ by
    ext x; simp only [mem_chainIncrement, C', Set.mem_image]
    refine ⟨fun ⟨⟨y, hy, hyx⟩, hprev⟩ ↦ ⟨y, ⟨hy, fun i hi hyi ↦ hprev i hi ⟨y, hyi, hyx⟩⟩, hyx⟩,
      fun ⟨y, ⟨hy, hprev⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, fun i hi ⟨z, hzi, hzx⟩ ↦
        hprev i hi ((OrderDual.toDual.injective (hzx.trans hyx.symm)) ▸ hzi)⟩⟩
  refine ⟨hC.one_le_len, fun i ↦ (hmc_dual (C i)).mpr (hC.isMaxChain i), fun j ↦ ?_,
    ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · let e : chainPrefixUnion C' j ≃o (chainPrefixUnion C j)ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual x.1, by
          obtain ⟨y, hy, hyx⟩ := (hpref_eq j ▸ x.2 : x.1 ∈ OrderDual.toDual '' chainPrefixUnion C j)
          exact hyx ▸ hy⟩
        invFun := fun x ↦ ⟨OrderDual.toDual (OrderDual.ofDual x).1,
          hpref_eq j ▸ ⟨_, (OrderDual.ofDual x).2, rfl⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hgj := hC.prefix_graded_height j
    exact ⟨(OrderIso.isGradedPoset_iff e).mpr ((isGradedPoset_dual_iff _).mpr hgj.1),
      (OrderIso.posetHeight_eq e).trans ((posetHeight_dual _).trans
        (hgj.2.trans (posetHeight_dual P).symm))⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_image]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC.iUnion_eq_univ ▸ Set.mem_univ (OrderDual.ofDual x))
    exact ⟨i, OrderDual.ofDual x, hi, rfl⟩
  · obtain ⟨⟨w, hw⟩, ⟨a₀, b₀, hI⟩, ⟨v, hv, hext⟩⟩ := hC.increment_interval_extremal j hj
    refine ⟨⟨OrderDual.toDual w, hinc_eq j ▸ ⟨w, hw, rfl⟩⟩,
      ⟨OrderDual.toDual b₀, OrderDual.toDual a₀, ?_⟩,
      ⟨OrderDual.toDual v, hinc_eq j ▸ ⟨v, hv, rfl⟩,
        hext.symm.imp (fun h _ hz ↦ h hz) (fun h _ hz ↦ h hz)⟩⟩
    rw [hinc_eq j]; ext x; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨(hI ▸ hy).2, (hI ▸ hy).1⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨OrderDual.ofDual x, hI ▸ ⟨hx2, hx1⟩, rfl⟩⟩
  · obtain ⟨⟨w, hwC, hwnot⟩, ⟨i, hi, hsub⟩⟩ := hC.diff_subset_prev j hj
    exact ⟨⟨OrderDual.toDual w, ⟨w, hwC, rfl⟩, fun h ↦
        hwnot (let ⟨y, hy, hyw⟩ := hinc_eq j ▸ h; (OrderDual.toDual.injective hyw) ▸ hy)⟩,
      i, hi, fun _ ⟨⟨y, hyC, hyx⟩, hynot⟩ ↦ ⟨y, hsub ⟨hyC, fun hyI ↦
        hynot (hinc_eq j ▸ ⟨y, hyI, hyx⟩)⟩, hyx⟩⟩

private lemma exists_graded_chain_cover_of_upward_branch.{u} {P : Type u} [PartialOrder P]
    [Finite P] (hP : IsTreePoset P) (hgrad : IsGradedPoset P)
    {v b u : P} (hB : IsUpwardLeafBranch v b u)
    (ih : ∀ (Q : Type u) [PartialOrder Q] [Finite Q], Nat.card Q < Nat.card P →
      IsTreePoset Q → IsGradedPoset Q → ∃ (ℓ : ℕ) (D : Fin ℓ → Set Q), IsGradedChainCover Q D) :
    ∃ (ℓ' : ℕ) (C : Fin ℓ' → Set P), IsGradedChainCover P C := by
  classical
  obtain ⟨hv_min, hvI, huI, _, hord, htree_c, hgrad_c, hht_c, hext, hlift_max⟩ :=
    leaf_removal_of_isUpwardLeafBranch hP hgrad hB
  let I := Set.Icc v b
  have hlt_card : Nat.card (Iᶜ : Set P) < Nat.card P := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ P]
    exact Set.ncard_lt_ncard
      (Set.ssubset_univ_iff.mpr fun hc ↦ (Set.eq_univ_iff_forall.mp hc v) hvI) (Set.toFinite _)
  obtain ⟨ℓ, D, hD⟩ := ih (Iᶜ : Set P) hlt_card htree_c hgrad_c
  have : Nonempty (Iᶜ : Set P) := ⟨⟨u, huI⟩⟩
  let D' : Fin ℓ → Set P := fun i ↦ Subtype.val '' D i
  have hD'_max : ∀ i : Fin ℓ, IsMaxChain (· ≤ ·) (D' i) :=
    fun i ↦ hlift_max (D i) (hD.isMaxChain i)
  obtain ⟨i₀, hi₀_mem⟩ :=
    Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hD.iUnion_eq_univ ⟨u, huI⟩)
  have hu_D' : u ∈ D' i₀ := ⟨⟨u, huI⟩, hi₀_mem, rfl⟩
  let C_last : Set P := I ∪ {x ∈ D' i₀ | u ≤ x}
  have hClast_max : IsMaxChain (· ≤ ·) C_last := by
    have : Nonempty P := hP.nonempty
    obtain ⟨_, _, w₀, _, hb₀_max, hw₀, hsupp₀⟩ :=
      exists_isUpwardHasseWalk_of_isMaxChain (hD'_max i₀)
    have hu_w₀ : u ∈ w₀.support := show u ∈ {z | z ∈ w₀.support} from hsupp₀.symm ▸ hu_D'
    let w_tk := w₀.takeUntil u hu_w₀; let w_up := w₀.dropUntil u hu_w₀
    have hcat₀ : w_tk.append w_up = w₀ := SimpleGraph.Walk.take_spec w₀ hu_w₀
    have hw_tk : IsUpwardHasseWalk w_tk := (isUpwardHasseWalk_def w_tk).mpr fun d hd ↦
      (isUpwardHasseWalk_def w₀).mp hw₀ d
        (hcat₀ ▸ SimpleGraph.Walk.darts_append _ _ ▸ List.mem_append_left _ hd)
    have hw_up : IsUpwardHasseWalk w_up := (isUpwardHasseWalk_def w_up).mpr fun d hd ↦
      (isUpwardHasseWalk_def w₀).mp hw₀ d
        (hcat₀ ▸ SimpleGraph.Walk.darts_append _ _ ▸ List.mem_append_right _ hd)
    have hup_eq : {z : P | z ∈ w_up.support} = {x ∈ D' i₀ | u ≤ x} := Set.ext fun z ↦
      ⟨fun hz ↦ ⟨hsupp₀ ▸ SimpleGraph.Walk.support_dropUntil_subset_support w₀ hu_w₀ hz,
          (hw_up.isChain_support.1 hz).1⟩,
        fun ⟨hzD, huz⟩ ↦ (List.mem_append.mp
          (SimpleGraph.Walk.support_append w_tk w_up ▸ hcat₀.symm ▸
            (show z ∈ {t | t ∈ w₀.support} from hsupp₀.symm ▸ hzD))).elim
          (fun htk ↦ (le_antisymm (hw_tk.isChain_support.1 htk).2 huz) ▸
            w_up.start_mem_support) List.mem_of_mem_tail⟩
    have hB' := (isUpwardLeafBranch_def v b u).mp hB
    obtain ⟨w_vb, hw_vb⟩ := exists_isUpwardHasseWalk_of_le hB'.1
    let w_vu := w_vb.concat (SimpleGraph.hasse_adj.mpr (Or.inl hB'.2.1))
    have hw_all : IsUpwardHasseWalk (w_vu.append w_up) :=
      (hw_vb.append ((isUpwardHasseWalk_cons _ _).mpr ⟨hB'.2.1, isUpwardHasseWalk_nil u⟩)).append
        hw_up
    have hsupp_all : {z : P | z ∈ (w_vu.append w_up).support} = C_last := Set.ext fun z ↦ by
      have hvb_eq := hw_vb.support_eq_Icc_of_isAcyclic hP.isAcyclic
      change z ∈ (w_vu.append w_up).support ↔ z ∈ I ∪ {x ∈ D' i₀ | u ≤ x}
      rw [SimpleGraph.Walk.support_append, List.mem_append]
      refine ⟨fun h ↦ h.elim (fun hvu ↦ ?_) fun htl ↦ Or.inr
          (show z ∈ {x ∈ D' i₀ | u ≤ x} from
            hup_eq ▸ (List.mem_of_mem_tail htl : z ∈ {t | t ∈ w_up.support})),
        fun h ↦ h.elim (fun hzI ↦ Or.inl (SimpleGraph.Walk.support_subset_support_concat w_vb _
            (show z ∈ {t | t ∈ w_vb.support} from hvb_eq.symm ▸ hzI)))
          fun hz_up ↦ (walk_mem_head_or_tail
            (show z ∈ {t | t ∈ w_up.support} from hup_eq.symm ▸ hz_up)).elim
            (fun h ↦ Or.inl (h ▸ w_vu.end_mem_support)) Or.inr⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hvu
      exact hvu.elim (fun hvb ↦ Or.inl (show z ∈ Set.Icc v b from
        hvb_eq ▸ (hvb : z ∈ {t | t ∈ w_vb.support})))
        fun h ↦ Or.inr ⟨h ▸ hu_D', h ▸ le_rfl⟩
    exact hsupp_all ▸ hw_all.isMaxChain_support hv_min hb₀_max
  let C : Fin (ℓ + 1) → Set P := fun j ↦ if h : j.1 < ℓ then D' ⟨j.1, h⟩ else C_last
  have hD'_iUnion : (⋃ i : Fin ℓ, D' i) = Iᶜ := Set.ext fun x ↦ by
    simp only [Set.mem_iUnion, D', Set.mem_image]
    exact ⟨fun ⟨i, y, _, hyx⟩ ↦ hyx ▸ y.2, fun hx ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hD.iUnion_eq_univ ⟨x, hx⟩)
      ⟨i, ⟨x, hx⟩, hi, rfl⟩⟩
  have hC_iUnion : (⋃ j : Fin (ℓ + 1), C j) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    rw [Set.mem_iUnion]; by_cases hxI : x ∈ I
    · exact ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, by simp only [C, lt_irrefl, ↓reduceDIte]; exact Or.inl hxI⟩
    · have hxIc : x ∈ Iᶜ := hxI; rw [← hD'_iUnion] at hxIc
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxIc
      exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp only [C, i.2, ↓reduceDIte]; exact hi⟩
  have hinc_lt : ∀ (j : Fin (ℓ + 1)) (hj : j.1 < ℓ),
      chainIncrement C j = Subtype.val '' chainIncrement D ⟨j.1, hj⟩ :=
    fun j hj ↦ Set.ext fun x ↦ by
      simp only [mem_chainIncrement, Set.mem_image, C, hj, ↓reduceDIte, D']
      exact ⟨fun ⟨⟨y, hy, hyx⟩, hall⟩ ↦ ⟨y, ⟨hy, fun i hij hyi ↦
          hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hij
            (by simp only [i.2, ↓reduceDIte]; exact ⟨y, hyi, hyx⟩)⟩, hyx⟩,
        fun ⟨y, ⟨hy, hall⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, fun i hij hxi ↦ by
          have hi : i.1 < ℓ := Nat.lt_trans hij hj; simp only [hi, ↓reduceDIte] at hxi
          obtain ⟨z, hz, hzx⟩ := hxi
          exact hall ⟨i.1, hi⟩ hij (Subtype.ext (hyx.trans hzx.symm) ▸ hz)⟩⟩
  have hinc_last : chainIncrement C ⟨ℓ, Nat.lt_succ_self ℓ⟩ = I := Set.ext fun x ↦ by
    simp only [mem_chainIncrement, C, lt_irrefl, ↓reduceDIte]
    refine ⟨fun ⟨hxC, hall⟩ ↦ hxC.elim id fun ⟨hxD, _⟩ ↦
        False.elim (hall ⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩ i₀.2 (by simp [i₀.2, hxD])),
      fun hxI ↦ ⟨Or.inl hxI, fun i hi hxi ↦ by
        have hi' : i.1 < ℓ := hi; simp only [hi', ↓reduceDIte, D', Set.mem_image] at hxi
        obtain ⟨y, _, rfl⟩ := hxi; exact y.2 hxI⟩⟩
  refine ⟨ℓ + 1, C, Nat.le_add_left 1 ℓ, fun j ↦ ?_, fun j ↦ ?_, hC_iUnion, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · by_cases hj : j.1 < ℓ <;> simp only [C, hj, ↓reduceDIte]
    · exact hD'_max ⟨j.1, hj⟩
    · exact hClast_max
  · by_cases hj : j.1 < ℓ
    · have hpre : chainPrefixUnion C j = Subtype.val '' chainPrefixUnion D ⟨j.1, hj⟩ :=
        Set.ext fun x ↦ by
          simp only [mem_chainPrefixUnion, Set.mem_image, C, D']
          exact ⟨fun ⟨i, hij, hxi⟩ ↦ by
              have hi : i.1 < ℓ := Nat.lt_of_le_of_lt hij hj
              simp only [hi, ↓reduceDIte, Set.mem_image] at hxi
              obtain ⟨y, hy, hyx⟩ := hxi; exact ⟨y, ⟨⟨i.1, hi⟩, hij, hy⟩, hyx⟩,
            fun ⟨y, ⟨i, hij, hyi⟩, hyx⟩ ↦ ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hij,
              by simp only [i.2, ↓reduceDIte, Set.mem_image]; exact ⟨y, hyi, hyx⟩⟩⟩
      let e : chainPrefixUnion D ⟨j.1, hj⟩ ≃o chainPrefixUnion C j :=
        { toFun := fun x ↦ ⟨x.1.1, hpre ▸ ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            have hy' : y.1 ∈ Subtype.val '' chainPrefixUnion D ⟨j.1, hj⟩ := hpre ▸ y.2
            have hyI : y.1 ∈ Iᶜ := by obtain ⟨a, _, hay⟩ := hy'; exact hay ▸ a.2
            ⟨⟨y.1, hyI⟩, by
              obtain ⟨a, ha, hay⟩ := hy'
              exact (show a = ⟨y.1, hyI⟩ from Subtype.ext hay) ▸ ha⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      refine ⟨(OrderIso.isGradedPoset_iff e).mp (hD.prefix_graded_height ⟨j.1, hj⟩).1, ?_⟩
      rw [← OrderIso.posetHeight_eq e, (hD.prefix_graded_height ⟨j.1, hj⟩).2, hht_c]
    · have hpre : chainPrefixUnion C j = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
        let ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hC_iUnion x)
        mem_chainPrefixUnion.mpr ⟨i, Nat.le_of_lt_succ (lt_of_lt_of_le i.2
          (Nat.succ_le_succ (Nat.not_lt.mp hj))), hi⟩
      let e : (Set.univ : Set P) ≃o P :=
        { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      rw [hpre]; exact ⟨(OrderIso.isGradedPoset_iff e).mpr hgrad, OrderIso.posetHeight_eq e⟩
  · by_cases hjl : j.1 < ℓ
    · obtain ⟨hne, ⟨a, b', hab⟩, ⟨w, hw, hw_ext⟩⟩ := hD.increment_interval_extremal ⟨j.1, hjl⟩ hj
      refine ⟨hinc_lt j hjl ▸ hne.image _, ⟨a.1, b'.1, ?_⟩,
        ⟨w.1, hinc_lt j hjl ▸ ⟨w, hw, rfl⟩, hw_ext.imp (hext w).1 (hext w).2⟩⟩
      rw [hinc_lt j hjl, hab]; ext z
      exact ⟨fun ⟨t, ht, htz⟩ ↦ htz ▸ ht, fun hz ↦ ⟨⟨z, hord.out a.2 b'.2 hz⟩, hz, rfl⟩⟩
    · have hj_eq : j = ⟨ℓ, Nat.lt_succ_self ℓ⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.2) (Nat.not_lt.mp hjl))
      subst hj_eq; rw [hinc_last]; exact ⟨⟨v, hvI⟩, ⟨v, b, rfl⟩, ⟨v, hvI, Or.inl hv_min⟩⟩
  · by_cases hjl : j.1 < ℓ
    · obtain ⟨hne, i, hij, hsub⟩ := hD.diff_subset_prev ⟨j.1, hjl⟩ hj
      have hdiff : C j \ chainIncrement C j =
          Subtype.val '' (D ⟨j.1, hjl⟩ \ chainIncrement D ⟨j.1, hjl⟩) := by
        simp only [C, hjl, ↓reduceDIte, hinc_lt j hjl, D']
        exact (Set.image_sdiff Subtype.val_injective _ _).symm
      refine ⟨hdiff ▸ hne.image _, ⟨i.1, Nat.lt_succ_of_lt i.2⟩, hij, ?_⟩
      simp only [C, i.2, ↓reduceDIte, hdiff, D']; exact Set.image_mono hsub
    · have hj_eq : j = ⟨ℓ, Nat.lt_succ_self ℓ⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.2) (Nat.not_lt.mp hjl))
      subst hj_eq
      have hdiff : C ⟨ℓ, Nat.lt_succ_self ℓ⟩ \ chainIncrement C ⟨ℓ, Nat.lt_succ_self ℓ⟩ =
          {x ∈ D' i₀ | u ≤ x} := by
        rw [hinc_last]; simp only [C, lt_irrefl, ↓reduceDIte, C_last]; ext x
        exact ⟨fun ⟨hx, hxI⟩ ↦ hx.resolve_left hxI, fun ⟨hxD, hux⟩ ↦
          ⟨Or.inr ⟨hxD, hux⟩, let ⟨y, _, hyx⟩ := hxD; hyx ▸ y.2⟩⟩
      refine ⟨hdiff ▸ ⟨u, hu_D', le_rfl⟩, ⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩, i₀.2, ?_⟩
      rw [hdiff]; simp only [C, i₀.2, ↓reduceDIte]; exact fun _ hx ↦ hx.1

/-- Every finite graded tree poset $P$ admits a graded chain cover $C_1, \dots, C_\ell$
satisfying `IsGradedChainCover P C`. -/
theorem exists_graded_chain_cover.{u} {P : Type u} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) :
    ∃ (ℓ : ℕ) (C : Fin ℓ → Set P), IsGradedChainCover P C := by
  suffices hmain : ∀ (n : ℕ) (Q : Type u) [PartialOrder Q] [Finite Q], Nat.card Q = n →
      IsTreePoset Q → IsGradedPoset Q → ∃ (ℓ : ℕ) (C : Fin ℓ → Set Q), IsGradedChainCover Q C from
    hmain (Nat.card P) P rfl hP hgrad
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hQ hgradQ
    by_cases hch : IsChain (· ≤ ·) (Set.univ : Set Q)
    · let C : Fin 1 → Set Q := fun _ ↦ Set.univ
      let e : (Set.univ : Set Q) ≃o Q :=
        { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      refine ⟨1, C, le_rfl, fun _ ↦ ⟨hch, fun _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩,
        fun j ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
        fun _ hj ↦ by omega, fun _ hj ↦ by omega⟩
      rw [Set.eq_univ_iff_forall.mpr fun x ↦ mem_chainPrefixUnion.mpr ⟨0, by omega, trivial⟩]
      exact ⟨(OrderIso.isGradedPoset_iff e).mpr hgradQ, OrderIso.posetHeight_eq e⟩
    · have ihQ : ∀ (R : Type u) [PartialOrder R] [Finite R], Nat.card R < Nat.card Q →
          IsTreePoset R → IsGradedPoset R →
          ∃ (ℓ : ℕ) (D : Fin ℓ → Set R), IsGradedChainCover R D :=
        fun R _ _ hlt hR hgradR ↦ ih (Nat.card R) (hcard ▸ hlt) R rfl hR hgradR
      rcases exists_isUpwardLeafBranch_self_or_dual hQ hch with ⟨v, b, u, hB⟩ | ⟨v, b, u, hB⟩
      · exact exists_graded_chain_cover_of_upward_branch hQ hgradQ hB ihQ
      · have ihQd : ∀ (R : Type u) [PartialOrder R] [Finite R], Nat.card R < Nat.card Qᵒᵈ →
            IsTreePoset R → IsGradedPoset R →
            ∃ (ℓ : ℕ) (D : Fin ℓ → Set R), IsGradedChainCover R D :=
          fun R _ _ hlt hR hgradR ↦
            ihQ R (by rwa [Nat.card_congr OrderDual.toDual] at hlt) hR hgradR
        obtain ⟨ℓ, D, hD⟩ := exists_graded_chain_cover_of_upward_branch
          ((isTreePoset_dual_iff Q).mpr hQ) ((isGradedPoset_dual_iff Q).mpr hgradQ) hB ihQd
        exact ⟨ℓ, _, hD.of_dual⟩

/-- Existence of maximal chains $C_1, \dots, C_\ell$ in a finite graded tree poset $P$
satisfying the graded-prefix, full-union, nonempty extremal increment, and prefix-inclusion
conditions without requiring `(C j \ chainIncrement C j).Nonempty`, derived from
`exists_graded_chain_cover`. -/
theorem exists_chain_cover_literal_conditions.{u} {P : Type u} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) :
    ∃ (ℓ : ℕ) (C : Fin ℓ → Set P),
      1 ≤ ℓ ∧
      (∀ i : Fin ℓ, IsMaxChain (· ≤ ·) (C i)) ∧
      (∀ j : Fin ℓ, IsGradedPoset (chainPrefixUnion C j) ∧
        posetHeight (chainPrefixUnion C j) = posetHeight P) ∧
      (⋃ i : Fin ℓ, C i) = Set.univ ∧
      (∀ j : Fin ℓ, 0 < j.1 →
        (chainIncrement C j).Nonempty ∧
        (∃ a b : P, chainIncrement C j = Set.Icc a b) ∧
        (∃ v ∈ chainIncrement C j, IsMin v ∨ IsMax v)) ∧
      (∀ j : Fin ℓ, 0 < j.1 →
        ∃ i : Fin ℓ, i < j ∧ C j \ chainIncrement C j ⊆ C i) := by
  obtain ⟨ℓ, C, hC⟩ := exists_graded_chain_cover hP hgrad
  exact ⟨ℓ, C, hC.one_le_len, hC.isMaxChain, hC.prefix_graded_height,
    hC.iUnion_eq_univ, hC.increment_interval_extremal,
    fun j hj ↦ (hC.diff_subset_prev j hj).2⟩

end Papers.arxiv_2405_09635
