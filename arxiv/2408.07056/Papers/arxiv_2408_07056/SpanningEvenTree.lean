module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07056.Defs
public import Papers.arxiv_2408_07056.Counterexample
import Papers.arxiv_2408_07056.GoodEvenTree
import Papers.arxiv_2408_07056.AdditiveChains

/-!
# Spanning Even Trees in Regular Nonbipartite Connected Graphs

This module completes the formalization of `arXiv:2408.07056v1` under standard Lean axioms,
proving that every finite odd-regular nonbipartite connected simple graph contains a spanning even
tree, and combining the odd-regular theorem with the `2`-factor case and Petersen's `2`-factor
theorem to resolve the Jackson–Yoshimoto conjecture for all regular nonbipartite connected finite
simple graphs:

1. **Good-to-spanning extension theorem** (`exists_isSpanningEvenTree_of_exists_isGoodEvenTree`):
   in any finite `r`-regular nonbipartite connected simple graph, every vertex-maximal good even
   tree is spanning; otherwise maximizing the cardinality of additive bipartite
   `{1, 2}`-components in the complement factor leads to a contradiction in both the
   independent-union case and the internal-edge case.
2. **Headline spanning-even-tree theorems**:
   - `exists_isSpanningEvenTree_of_isKFactor_two`: Jackson and Yoshimoto's theorem for regular
     nonbipartite connected graphs possessing a `2`-factor.
   - `exists_isSpanningEvenTree_of_isRegularOfDegree_odd`: the odd-regular theorem of Ai, Gao,
     Liu, and Yue.
   - `exists_isSpanningEvenTree_of_isRegularOfDegree`: the full Jackson–Yoshimoto conjecture for
     all finite `r`-regular nonbipartite connected simple graphs.
3. **Intended-domain joint non-vacuity outside the `2`-factor regime**
   (`exists_isSpanningEvenTree_cubicBridgeCounterexample`,
   `cubicBridgeCounterexample_spanningEvenTree_without_twoFactor`): instantiating the odd-regular
   theorem on the `16`-vertex `3`-regular connected nonbipartite graph `cubicBridgeCounterexample`
   witnesses a concrete graph satisfying all hypotheses and possessing a spanning even tree while
   admitting no `2`-factor.

## Main declarations

- `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_exists_isGoodEvenTree`
- `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isKFactor_two`
- `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isRegularOfDegree_odd`
- `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isRegularOfDegree`
- `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_cubicBridgeCounterexample`
- `Papers.arxiv_2408_07056.cubicBridgeCounterexample_spanningEvenTree_without_twoFactor`

## Source correspondence

Corresponds to Section 1 and Section 2 of `arXiv:2408.07056v1`
(`main.tex`, lines 80–90 and 251–313):
-  (Theorem 2.2, lines 251–313):
  `exists_isSpanningEvenTree_of_exists_isGoodEvenTree`,
  `exists_isSpanningEvenTree_of_isRegularOfDegree_odd`.
- Unlabeled Jackson–Yoshimoto `2`-factor theorem (lines 85–87):
  `exists_isSpanningEvenTree_of_isKFactor_two`.
-  (Conjecture 1.1, lines 81–84, 92):
  `exists_isSpanningEvenTree_of_isRegularOfDegree`.
- Joint instantiation on  (Figure 1, lines 90, 95–140):
  `exists_isSpanningEvenTree_cubicBridgeCounterexample`,
  `cubicBridgeCounterexample_spanningEvenTree_without_twoFactor`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2408_07056

/-! ### 1. Additive-Set Case Analysis and Good-to-Spanning Extension -/

section AdditiveSetCases

variable {V : Type*}

private lemma ncard_biUnion_eq_of_evenCompBip [Finite V] {U : Set V} {F : SimpleGraph U}
    {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e)) (S : Set (EvenComp F)) :
    (⋃ e ∈ S, (B e).1).ncard = (⋃ e ∈ S, (B e).2).ncard := by
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk Quot.exists_rep
  cases nonempty_fintype (EvenComp F)
  classical
  let Sf := S.toFinset
  have hX_eq : (⋃ e ∈ S, (B e).1) = ⋃ e ∈ Sf, (B e).1 := by ext v; simp [Sf]
  have hY_eq : (⋃ e ∈ S, (B e).2) = ⋃ e ∈ Sf, (B e).2 := by ext v; simp [Sf]
  rw [hX_eq, hY_eq]
  induction Sf using Finset.induction_on with
  | empty => simp
  | @insert e₀ R hnot ih =>
    simp only [Finset.set_biUnion_insert]
    have hdisjX : Disjoint (B e₀).1 (⋃ e ∈ R, (B e).1) :=
      Set.disjoint_iUnion₂_right.mpr fun e he ↦
        (compSet_pairwise_disjoint (fun heq : e₀.1 = e.1 ↦ hnot (Subtype.ext heq ▸ he))).mono
          ((hB e₀).union_eq ▸ Set.subset_union_left) ((hB e).union_eq ▸ Set.subset_union_left)
    have hdisjY : Disjoint (B e₀).2 (⋃ e ∈ R, (B e).2) :=
      Set.disjoint_iUnion₂_right.mpr fun e he ↦
        (compSet_pairwise_disjoint (fun heq : e₀.1 = e.1 ↦ hnot (Subtype.ext heq ▸ he))).mono
          ((hB e₀).union_eq ▸ Set.subset_union_right) ((hB e).union_eq ▸ Set.subset_union_right)
    rw [Set.ncard_union_eq hdisjX (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjY (Set.toFinite _) (Set.toFinite _),
      (hB e₀).ncard_eq, ih]

private lemma contradict_max_case_indep [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) (hconn : G.Connected)
    {T : G.Subgraph} {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hno_X₀ : ∀ x ∈ X₀, ∀ w ∉ T.verts, ¬ G.Adj x w)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    (B₀ : EvenComp F → Set V × Set V)
    (hB₀ : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B₀ e))
    {sMax : EvenComp F → Bool}
    (hsMax : ∀ s : EvenComp F → Bool,
      {e : EvenComp F | AddReach G Y₀
        (fun e' ↦ if s e' = false then B₀ e' else (B₀ e').swap) e}.ncard ≤
      {e : EvenComp F | AddReach G Y₀
        (fun e' ↦ if sMax e' = false then B₀ e' else (B₀ e').swap) e}.ncard)
    (hAddSet_ne : {e : EvenComp F | AddReach G Y₀
        (fun e' ↦ if sMax e' = false then B₀ e' else (B₀ e').swap) e}.Nonempty)
    (hY_indep : G.IsIndepSet (⋃ e ∈ {e : EvenComp F | AddReach G Y₀
        (fun e' ↦ if sMax e' = false then B₀ e' else (B₀ e').swap) e},
      (if sMax e = false then B₀ e else (B₀ e).swap).2)) : False := by
  classical
  let mkB : (EvenComp F → Bool) → EvenComp F → Set V × Set V := fun s e ↦
    if s e = false then B₀ e else (B₀ e).swap
  let B := mkB sMax
  have hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e) := fun e ↦ by
    dsimp only [B, mkB]
    split_ifs; exacts [hB₀ e, (hB₀ e).swap]
  let AddSet : Set (EvenComp F) := {e | AddReach G Y₀ B e}
  let X_add : Set V := ⋃ e ∈ AddSet, (B e).1
  let Y_add : Set V := ⋃ e ∈ AddSet, (B e).2
  have hY_add_ne : Y_add.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hAddSet_ne
    have hc_ne : ((B e₀).1 ∪ (B e₀).2).Nonempty := (hB e₀).union_eq.symm ▸ by
      obtain ⟨u₀, hu₀⟩ := e₀.1.nonempty_supp; exact ⟨u₀.1, u₀, hu₀, rfl⟩
    have hpos : 0 < (B e₀).1.ncard + (B e₀).2.ncard := by
      rw [← Set.ncard_union_eq (hB e₀).disjoint (Set.toFinite _) (Set.toFinite _)]
      exact (Set.ncard_pos (Set.toFinite _)).mpr hc_ne
    have hce := (hB e₀).ncard_eq
    obtain ⟨y₁, hy₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (B e₀).2.ncard by omega)
    exact ⟨y₁, Set.mem_biUnion he₀ hy₁⟩
  have hdisj_XY : Disjoint X_add Y_add := by
    refine Set.disjoint_left.mpr fun v hvX hvY ↦ ?_
    obtain ⟨ea, _, hvea⟩ := Set.mem_iUnion₂.mp hvX
    obtain ⟨eb, _, hveb⟩ := Set.mem_iUnion₂.mp hvY
    have hea : v ∈ Subtype.val '' ea.1.supp := (hB ea).union_eq ▸ .inl hvea
    have heb : v ∈ Subtype.val '' eb.1.supp := (hB eb).union_eq ▸ .inr hveb
    by_cases heq : ea = eb
    · subst heq; exact Set.disjoint_left.mp (hB ea).disjoint hvea hveb
    · exact Set.disjoint_left.mp
        (compSet_pairwise_disjoint (Subtype.coe_injective.ne heq)) hea heb
  obtain ⟨y_p, hy_p_add, z, hz_not_add, hadj_pz⟩ :=
    exists_adj_compl_union_of_isIndepSet hreg hnbip hconn hY_add_ne hY_indep hdisj_XY
      (ncard_biUnion_eq_of_evenCompBip hB AddSet).le
  obtain ⟨e_p, hep_add, hy_p⟩ := Set.mem_iUnion₂.mp hy_p_add
  have hyp_not_T : y_p ∉ T.verts := fun hT ↦ by
    obtain ⟨u, _, hu⟩ := (hB e_p).union_eq ▸ Set.mem_union_right (B e_p).1 hy_p
    exact u.2 (hu ▸ hT)
  by_cases hz_T : z ∈ T.verts
  · rcases (hbip₀.union_eq.symm ▸ hz_T : z ∈ X₀ ∪ Y₀) with hzX₀ | hzY₀
    · exact hno_X₀ z hzX₀ y_p hyp_not_T hadj_pz.symm
    · obtain ⟨m, f, hchain⟩ := addReach_iff.mp hep_add
      exact contradict_max_via_erased_addChain_chord hB hmax hTree₀ hbip₀ hY₀_deg hF
        hchain hy_p (.inl hzY₀) hadj_pz.symm
  · let z' : ↑T.vertsᶜ := ⟨z, hz_T⟩
    let C_j := F.connectedComponentMk z'
    by_cases hCj_bip : (F.induce C_j.supp).IsBipartite
    · let e_j : EvenComp F := ⟨C_j, hCj_bip⟩
      have hz_comp : z ∈ Subtype.val '' e_j.1.supp := ⟨z', rfl, rfl⟩
      have hej_not_add : e_j ∉ AddSet := fun hej_add ↦
        ((hB e_j).union_eq ▸ hz_comp : z ∈ (B e_j).1 ∪ (B e_j).2).elim
          (fun hzX ↦ hz_not_add (.inl (Set.mem_biUnion hej_add hzX)))
          (fun hzY ↦ hz_not_add (.inr (Set.mem_biUnion hej_add hzY)))
      have hex_bj : ∃ b_j : Bool, z ∈ (mkB (Function.update sMax e_j b_j) e_j).1 :=
        ((hB₀ e_j).union_eq ▸ hz_comp : z ∈ (B₀ e_j).1 ∪ (B₀ e_j).2).elim
          (fun hzX₀ ↦ ⟨false, by simp [mkB, hzX₀]⟩)
          (fun hzY₀ ↦ ⟨true, by simp [mkB, hzY₀]⟩)
      obtain ⟨b_j, hb_j⟩ := hex_bj
      let s' := Function.update sMax e_j b_j
      have hmk_eq : ∀ e ≠ e_j, mkB s' e = B e := fun e hne ↦ by
        simp [B, mkB, s', Function.update_of_ne hne]
      have hf_prefix_ne : ∀ {m : ℕ} {f : Fin (m + 1) → EvenComp F},
          AddChain G Y₀ B (f (Fin.last m)) m f → ∀ i, f i ≠ e_j := by
        intro m f hcf i heq
        obtain ⟨hinj, _, hinit, hsteps⟩ := addChain_iff.mp hcf
        have hi_add : f i ∈ AddSet := addReach_iff.mpr
          ⟨i.val, fun t ↦ f ⟨t.val, by omega⟩, addChain_iff.mpr
            ⟨fun t₁ t₂ h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h)),
              congrArg f (Fin.ext rfl), by simpa using hinit, fun t ↦ hsteps ⟨t.val, by omega⟩⟩⟩
        exact hej_not_add (heq ▸ hi_add)
      have hsub_add : AddSet ⊆ {e | AddReach G Y₀ (mkB s') e} := by
        intro e he
        obtain ⟨m, f, hcf⟩ := addReach_iff.mp he
        obtain ⟨hinj, hflast, hinit, hsteps⟩ := addChain_iff.mp hcf
        have hf_ne := hf_prefix_ne (addChain_iff.mpr ⟨hinj, rfl, hinit, hsteps⟩)
        refine addReach_iff.mpr ⟨m, f, addChain_iff.mpr ⟨hinj, hflast, ?_, fun h ↦ ?_⟩⟩
        · rw [hmk_eq _ (hf_ne 0)]; exact hinit
        · rw [hmk_eq _ (hf_ne h.castSucc), hmk_eq _ (hf_ne h.succ)]; exact hsteps h
      have hej_reach' : e_j ∈ {e | AddReach G Y₀ (mkB s') e} := by
        have hep_ne_ej : e_p ≠ e_j := fun heq ↦ hej_not_add (heq ▸ hep_add)
        obtain ⟨m, f, hcf⟩ := addReach_iff.mp hep_add
        obtain ⟨hinj, hflast, hinit, hsteps⟩ := addChain_iff.mp hcf
        have hf_ne := hf_prefix_ne (addChain_iff.mpr ⟨hinj, rfl, hinit, hsteps⟩)
        let f' : Fin (m + 2) → EvenComp F := fun i ↦
          if hi : i.val < m + 1 then f ⟨i.val, hi⟩ else e_j
        have hf'_lt : ∀ i : Fin (m + 1), f' i.castSucc = f i := fun i ↦ by
          have hi : (i.castSucc).val < m + 1 := by simp [i.isLt]
          simp only [f', hi, ↓reduceDIte]; rfl
        have hf'_last : f' (Fin.last (m + 1)) = e_j := by simp [f']
        have hf'_inj : Function.Injective f' := by
          intro i₁ i₂ h
          by_cases h1 : i₁.val < m + 1 <;> by_cases h2 : i₂.val < m + 1
          · simp only [f', h1, h2, ↓reduceDIte] at h
            exact Fin.ext (by simpa using congrArg Fin.val (hinj h))
          · simp only [f', h1, h2, ↓reduceDIte] at h; exact (hf_ne ⟨i₁.val, h1⟩ h).elim
          · simp only [f', h1, h2, ↓reduceDIte] at h; exact (hf_ne ⟨i₂.val, h2⟩ h.symm).elim
          · exact Fin.ext (by omega)
        refine addReach_iff.mpr ⟨m + 1, f', addChain_iff.mpr ⟨hf'_inj, hf'_last, ?_, fun h ↦ ?_⟩⟩
        · rw [show f' 0 = f 0 by simp [f'], hmk_eq _ (hf_ne 0)]; exact hinit
        · by_cases hh : h.val < m
          · let j : Fin m := ⟨h.val, hh⟩
            have hc1 : f' h.castSucc = f j.castSucc := hf'_lt h
            have hc2 : f' h.succ = f j.succ := by
              have hlt : (h.succ).val < m + 1 := by simp [hh]
              simp only [f', j, hlt, ↓reduceDIte]; rfl
            rw [hc1, hc2, hmk_eq _ (hf_ne j.castSucc), hmk_eq _ (hf_ne j.succ)]
            exact hsteps j
          · obtain rfl : h = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            rw [(hf'_lt (Fin.last m)).trans hflast, Fin.succ_last, hf'_last, hmk_eq e_p hep_ne_ej]
            exact ⟨y_p, hy_p, z, hb_j, hadj_pz⟩
      have hssub : AddSet ⊂ {e | AddReach G Y₀ (mkB s') e} :=
        ⟨hsub_add, fun hrev ↦ hej_not_add (hrev hej_reach')⟩
      exact lt_irrefl _ ((Set.ncard_lt_ncard hssub (Set.toFinite _)).trans_le (hsMax s'))
    · obtain ⟨m, f, hchain⟩ := addReach_iff.mp hep_add
      exact contradict_max_via_open_addChain_oddCycle hB hmax hTree₀ hbip₀ hY₀_deg hF
        hchain hy_p z' hCj_bip hadj_pz

private lemma contradict_max_case_not_indep [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {X₀ Y₀ : Set V} {F : SimpleGraph ↑T.vertsᶜ}
    {B : EvenComp F → Set V × Set V}
    (hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e))
    (hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard)
    (hTree₀ : T.coe.IsTree) (hbip₀ : IsBipartiteOn T X₀ Y₀)
    (hY₀_deg : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    (hY_not_indep : ¬ G.IsIndepSet (⋃ e ∈ {e | AddReach G Y₀ B e}, (B e).2)) : False := by
  classical
  rw [IsIndepSet, Set.Pairwise] at hY_not_indep
  push Not at hY_not_indep
  obtain ⟨y_p, hy_p_add, y_q, hy_q_add, hyp_ne_yq, hadj_pq⟩ := hY_not_indep
  obtain ⟨e_p, hep_add, hy_p⟩ := Set.mem_iUnion₂.mp hy_p_add
  obtain ⟨e_q, heq_add, hy_q⟩ := Set.mem_iUnion₂.mp hy_q_add
  obtain ⟨m₁, f₁, hchain₁⟩ := addReach_iff.mp hep_add
  obtain ⟨m₂, f₂, hchain₂⟩ := addReach_iff.mp heq_add
  by_cases hq_in_1 : ∃ i, f₁ i = e_q
  · obtain ⟨i_q, rfl⟩ := hq_in_1
    exact contradict_max_via_erased_addChain_chord hB hmax hTree₀ hbip₀ hY₀_deg hF
      hchain₁ hy_p (.inr ⟨Set.mem_iUnion.mpr ⟨i_q, hy_q⟩, hyp_ne_yq.symm⟩) hadj_pq.symm
  · by_cases hp_in_2 : ∃ j, f₂ j = e_p
    · obtain ⟨j_p, rfl⟩ := hp_in_2
      exact contradict_max_via_erased_addChain_chord hB hmax hTree₀ hbip₀ hY₀_deg hF
        hchain₂ hy_q (.inr ⟨Set.mem_iUnion.mpr ⟨j_p, hy_p⟩, hyp_ne_yq⟩) hadj_pq
    · push Not at hq_in_1 hp_in_2
      obtain ⟨hinj₂, hf₂_last, ⟨y₀', hy₀', x₁', hx₁', hadj₀'⟩, hsteps₂⟩ := addChain_iff.mp hchain₂
      choose yStep₂ hyStep₂ xStep₂ hxStep₂ hadjStep₂ using hsteps₂
      let in1 : Finset (Fin (m₂ + 1)) := Finset.univ.filter fun j ↦ ∃ i, f₁ i = f₂ j
      by_cases hin1_ne : in1.Nonempty
      · obtain ⟨b, hb_mem, hb_max⟩ := in1.exists_max_image Fin.val hin1_ne
        obtain ⟨a, ha_eq⟩ := (Finset.mem_filter.mp hb_mem).2
        have hb_lt : b.val < m₂ :=
          lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) fun hval ↦
            hq_in_1 a (ha_eq.trans ((Fin.ext hval : b = Fin.last m₂) ▸ hf₂_last))
        let k : ℕ := m₂ - (b.val + 1)
        have hk_eq : b.val + 1 + k = m₂ := by omega
        let idx₂ : Fin (k + 1) → Fin (m₂ + 1) := fun t ↦ ⟨b.val + 1 + t.val, by omega⟩
        have hidx₂_inj : Function.Injective idx₂ := fun t₁ t₂ h ↦ by
          have hv := congrArg Fin.val h; dsimp only [idx₂] at hv; exact Fin.ext (by omega)
        let g : Fin (k + 1) → EvenComp F := fun t ↦ f₂ (idx₂ t)
        have hg_last : g (Fin.last k) = e_q :=
          (congrArg f₂ (Fin.ext (by simp [idx₂, hk_eq]))).trans hf₂_last
        have hg_disj : ∀ t i, f₁ i ≠ g t := fun t i heq ↦ by
          have hle := hb_max (idx₂ t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, heq⟩)
          dsimp only [idx₂] at hle; omega
        let stepIdx : Fin k → Fin m₂ := fun t ↦ ⟨b.val + 1 + t.val, by omega⟩
        have hstep_cast : ∀ t : Fin k, (stepIdx t).castSucc = idx₂ t.castSucc := fun _ ↦ rfl
        have hstep_succ : ∀ t : Fin k, (stepIdx t).succ = idx₂ t.succ := fun t ↦
          Fin.ext (by simp [stepIdx, idx₂, Nat.add_assoc])
        let bStep : Fin m₂ := ⟨b.val, hb_lt⟩
        have hy_br_Ya : yStep₂ bStep ∈ (B (f₁ a)).2 :=
          ha_eq.symm ▸ ((Fin.ext rfl : bStep.castSucc = b) ▸ hyStep₂ bStep)
        have hy_br_ne_yp : yStep₂ bStep ≠ y_p := fun heq ↦ by
          have ha_mem : yStep₂ bStep ∈ Subtype.val '' (f₁ a).1.supp :=
            (hB (f₁ a)).union_eq ▸ Or.inr hy_br_Ya
          have hp_mem : y_p ∈ Subtype.val '' e_p.1.supp := (hB e_p).union_eq ▸ Or.inr hy_p
          have hne_comp : (f₁ a).1 ≠ e_p.1 :=
            Subtype.coe_injective.ne fun h_ep ↦ hp_in_2 b (ha_eq.symm.trans h_ep)
          exact Set.disjoint_left.mp (compSet_pairwise_disjoint hne_comp) ha_mem (heq ▸ hp_mem)
        have hx_br_g0 : xStep₂ bStep ∈ (B (g 0)).1 := by
          have hb_succ : bStep.succ = idx₂ 0 := Fin.ext (by simp [bStep, idx₂])
          change xStep₂ bStep ∈ (B (f₂ (idx₂ 0))).1
          rw [← hb_succ]; exact hxStep₂ bStep
        exact contradict_max_via_two_arm_addChains hB hmax hTree₀ hbip₀ hY₀_deg hF
          hchain₁ (hinj₂.comp hidx₂_inj) hg_last hg_disj
          (yStep_g := fun t ↦ yStep₂ (stepIdx t)) (xStep_g := fun t ↦ xStep₂ (stepIdx t))
          (fun t ↦ by
            change yStep₂ (stepIdx t) ∈ (B (f₂ (idx₂ t.castSucc))).2
            rw [← hstep_cast t]; exact hyStep₂ (stepIdx t))
          (fun t ↦ by
            change xStep₂ (stepIdx t) ∈ (B (f₂ (idx₂ t.succ))).1
            rw [← hstep_succ t]; exact hxStep₂ (stepIdx t))
          (fun t ↦ hadjStep₂ (stepIdx t))
          (.inr ⟨Set.mem_iUnion.mpr ⟨a, hy_br_Ya⟩, hy_br_ne_yp⟩)
          hx_br_g0 (hadjStep₂ bStep) hy_p hy_q hadj_pq.symm
      · have hg_disj : ∀ t i, f₁ i ≠ f₂ t := fun t i heq ↦
          hin1_ne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, i, heq⟩⟩
        exact contradict_max_via_two_arm_addChains hB hmax hTree₀ hbip₀ hY₀_deg hF
          hchain₁ hinj₂ hf₂_last hg_disj
          hyStep₂ hxStep₂ hadjStep₂ (.inl hy₀') hx₁' hadj₀' hy_p hy_q hadj_pq.symm

end AdditiveSetCases

/-- **Good-to-spanning even tree extension**: in a finite `r`-regular nonbipartite connected
simple graph `G`, if `G` contains a good even tree, then `G` contains a spanning even tree. -/
theorem exists_isSpanningEvenTree_of_exists_isGoodEvenTree
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) (hconn : G.Connected)
    (hex : ∃ T : G.Subgraph, IsGoodEvenTree T) :
    ∃ T : SimpleGraph V, IsSpanningEvenTree G T := by
  classical
  cases nonempty_fintype V
  obtain ⟨T₀, hT₀⟩ := hex
  let goodSubgraphs : Finset G.Subgraph := Finset.univ.filter IsGoodEvenTree
  have hne_good : goodSubgraphs.Nonempty :=
    ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀⟩⟩
  obtain ⟨T, hT_mem, hT_max_fin⟩ :=
    goodSubgraphs.exists_max_image (fun H : G.Subgraph ↦ H.verts.ncard) hne_good
  have hT : IsGoodEvenTree T := (Finset.mem_filter.mp hT_mem).2
  have hmax : ∀ T' : G.Subgraph, IsGoodEvenTree T' → T'.verts.ncard ≤ T.verts.ncard :=
    fun T' hT' ↦ hT_max_fin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)
  by_cases hspan : T.IsSpanning
  · exact ⟨T.spanningCoe, hT.isSpanningEvenTree_spanningCoe hspan⟩
  · exfalso
    obtain ⟨X₀, Y₀, hbip₀, hleaves₀, hY₀_deg⟩ :=
      exists_isBipartiteOn_of_isEvenTree hT.isEvenTree
    obtain ⟨hno_X₀, y₀_init, hy₀_init, w_init, hw_init, hadj_init⟩ :=
      not_adj_left_and_exists_adj_right_of_maximal_isGoodEvenTree hconn hT hmax hspan
        hbip₀ hleaves₀
    obtain ⟨F, hF⟩ := hT.exists_isComponentRegularFactor
    have : Finite F.ConnectedComponent :=
      Finite.of_surjective F.connectedComponentMk Quot.exists_rep
    cases nonempty_fintype (EvenComp F)
    have hinh_bip : ∀ e : EvenComp F,
        ∃ XY : Set V × Set V, IsComplementCompBip F e.1 XY := fun e ↦ by
      obtain ⟨u₀, hu₀⟩ := e.1.nonempty_supp
      obtain ⟨XY, hXY, _⟩ := exists_pointed_isComplementCompBip hF e.1 e.2 hu₀
      exact ⟨XY, hXY⟩
    choose B₀ hB₀ using hinh_bip
    let mkB : (EvenComp F → Bool) → EvenComp F → Set V × Set V := fun s e ↦
      if s e = false then B₀ e else (B₀ e).swap
    let score : (EvenComp F → Bool) → ℕ :=
      fun s ↦ {e : EvenComp F | AddReach G Y₀ (mkB s) e}.ncard
    obtain ⟨sMax, _, hsMax⟩ :=
      Finset.univ.exists_max_image score ⟨fun _ ↦ false, Finset.mem_univ _⟩
    let B := mkB sMax
    let AddSet : Set (EvenComp F) := {e | AddReach G Y₀ B e}
    have hAddSet_ne : AddSet.Nonempty := by
      let w' : ↑T.vertsᶜ := ⟨w_init, hw_init⟩
      let e_init : EvenComp F :=
        ⟨F.connectedComponentMk w',
          not_adj_right_oddComponent_of_maximal_isGoodEvenTree hmax hT.isTree hbip₀ hY₀_deg hF
            hy₀_init w' hadj_init⟩
      have hw_comp : w_init ∈ Subtype.val '' e_init.1.supp := ⟨w', rfl, rfl⟩
      have hex_b : ∃ b₀ : Bool, w_init ∈ (mkB (Function.update sMax e_init b₀) e_init).1 :=
        ((hB₀ e_init).union_eq ▸ hw_comp : w_init ∈ (B₀ e_init).1 ∪ (B₀ e_init).2).elim
          (fun hwX ↦ ⟨false, by simp [mkB, hwX]⟩)
          (fun hwY ↦ ⟨true, by simp [mkB, hwY]⟩)
      obtain ⟨b₀, hb₀⟩ := hex_b
      let s₀ := Function.update sMax e_init b₀
      have he_reach_s₀ : e_init ∈ {e | AddReach G Y₀ (mkB s₀) e} := addReach_iff.mpr
        ⟨0, fun _ ↦ e_init, addChain_iff.mpr
          ⟨fun i j _ ↦ Fin.ext (by omega), rfl, ⟨y₀_init, hy₀_init, w_init, hb₀, hadj_init⟩,
            fun h ↦ Fin.elim0 h⟩⟩
      have hpos_s₀ : 0 < score s₀ :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨e_init, he_reach_s₀⟩
      have hle_s₀ : score s₀ ≤ score sMax := hsMax s₀ (Finset.mem_univ _)
      exact (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le hpos_s₀ hle_s₀)
    by_cases hY_indep : G.IsIndepSet (⋃ e ∈ AddSet, (B e).2)
    · exact contradict_max_case_indep hreg hnbip hconn hmax hT.isTree hbip₀ hY₀_deg hno_X₀ hF
        B₀ hB₀ (fun s ↦ hsMax s (Finset.mem_univ s)) hAddSet_ne hY_indep
    · have hB : ∀ e : EvenComp F, IsComplementCompBip F e.1 (B e) := fun e ↦ by
        dsimp only [B, mkB]
        split_ifs; exacts [hB₀ e, (hB₀ e).swap]
      exact contradict_max_case_not_indep hB hmax hT.isTree hbip₀ hY₀_deg hF hY_indep

/-! ### 2. Headline Spanning-Even-Tree Theorems -/

/-- **Jackson–Yoshimoto `2`-factor theorem**: every finite `r`-regular nonbipartite connected
simple graph possessing a `2`-factor contains a spanning even tree. -/
theorem exists_isSpanningEvenTree_of_isKFactor_two
    {V : Type*} [Finite V] {G F : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) (hconn : G.Connected)
    (hF : G.IsKFactor F 2) :
    ∃ T : SimpleGraph V, IsSpanningEvenTree G T := by
  obtain ⟨u₀⟩ := hconn.nonempty
  have hF12 : G.IsComponentRegularFactor F 1 2 :=
    hF.isComponentRegularFactor (by decide) le_rfl
  have hC₁ : ∃ C₁ : F.ConnectedComponent, ∀ v ∈ C₁.supp, (F.neighborSet v).ncard = 2 :=
    ⟨F.connectedComponentMk u₀, fun v _ ↦ hF.ncard_neighborSet v⟩
  exact exists_isSpanningEvenTree_of_exists_isGoodEvenTree hreg hnbip hconn
    (exists_isGoodEvenTree_of_isComponentRegularFactor_one_two_two_regular
      hreg hnbip hconn hF12 hC₁)

/-- **Spanning even trees in odd-regular nonbipartite connected graphs**: every finite `r`-regular
nonbipartite connected simple graph with `r` odd contains a spanning even tree. -/
theorem exists_isSpanningEvenTree_of_isRegularOfDegree_odd
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hodd : Odd r)
    (hnbip : ¬ G.IsBipartite) (hconn : G.Connected) :
    ∃ T : SimpleGraph V, IsSpanningEvenTree G T :=
  exists_isSpanningEvenTree_of_exists_isGoodEvenTree hreg hnbip hconn
    (exists_isGoodEvenTree_of_isRegularOfDegree_odd hreg hodd hnbip hconn)

/-- **Resolution of the Jackson–Yoshimoto Conjecture**: every finite `r`-regular nonbipartite
connected simple graph contains a spanning even tree. -/
theorem exists_isSpanningEvenTree_of_isRegularOfDegree
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) (hconn : G.Connected) :
    ∃ T : SimpleGraph V, IsSpanningEvenTree G T := by
  rcases Nat.even_or_odd r with heven | hodd
  · obtain ⟨_, hr2⟩ := two_le_of_isRegularOfDegree_of_not_isBipartite hreg hnbip
    obtain ⟨k, hk_eq⟩ := heven
    have hreg2 : G.IsRegularOfDegree (2 * k) := by
      convert hreg using 1
      omega
    have hk_pos : 0 < k := by omega
    obtain ⟨F, hF⟩ := petersen_two_factor hk_pos hreg2
    exact exists_isSpanningEvenTree_of_isKFactor_two hreg hnbip hconn hF
  · exact exists_isSpanningEvenTree_of_isRegularOfDegree_odd hreg hodd hnbip hconn

/-! ### 3. Joint Non-Vacuity Outside the `2`-Factor Regime -/

/-- The `16`-vertex `3`-regular connected nonbipartite graph `cubicBridgeCounterexample` contains
a spanning even tree, despite admitting no `2`-factor. -/
theorem exists_isSpanningEvenTree_cubicBridgeCounterexample :
    ∃ T : SimpleGraph (Fin 16), IsSpanningEvenTree cubicBridgeCounterexample T :=
  exists_isSpanningEvenTree_of_isRegularOfDegree_odd
    isRegularOfDegree_cubicBridgeCounterexample (by decide)
    not_isBipartite_cubicBridgeCounterexample connected_cubicBridgeCounterexample

/-- Joint intended-domain witness: `cubicBridgeCounterexample` is `3`-regular (odd-regular),
nonbipartite, and connected, admits no `2`-factor (so the `2`-factor theorem does not apply), and
nonetheless possesses a spanning even tree. -/
theorem cubicBridgeCounterexample_spanningEvenTree_without_twoFactor :
    cubicBridgeCounterexample.IsRegularOfDegree 3 ∧ Odd 3 ∧
      ¬ cubicBridgeCounterexample.IsBipartite ∧ cubicBridgeCounterexample.Connected ∧
      (¬ ∃ F : SimpleGraph (Fin 16), cubicBridgeCounterexample.IsKFactor F 2) ∧
      ∃ T : SimpleGraph (Fin 16), IsSpanningEvenTree cubicBridgeCounterexample T :=
  ⟨isRegularOfDegree_cubicBridgeCounterexample, by decide,
    not_isBipartite_cubicBridgeCounterexample, connected_cubicBridgeCounterexample,
    not_exists_isKFactor_two_cubicBridgeCounterexample,
    exists_isSpanningEvenTree_cubicBridgeCounterexample⟩

end Papers.arxiv_2408_07056
