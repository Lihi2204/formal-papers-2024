module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_10620.RelationsPart2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 5 Relations, Part 3: Motif Expansion, Structural Helpers, and Relations 1--4

This module links the local motif counts `localRelCount r G` (`r : Fin 7`) to the 14 six-vertex
induced subgraph counts `fig6Count G idx` (`IsUpperTriQuad.localRelCount_eq_fig6`), supplies
shared double-counting and induced-cycle structural lemmas, and proves the first four
double-counting identities of Proposition 5 (`\label{relations}`, lines 302--324 of
`lower_bound_for_hexagons.tex`, `arXiv:2409.10620v1`).

## Main declarations

- `IsUpperTriQuad.localRelCount_eq_fig6`, `IsUpperTriQuad.localRelCount_four_eq`,
  `IsUpperTriQuad.localRelCount_five_eq`, `IsUpperTriQuad.localRelCount_six_eq`: global
  motif-to-`fig6Count` expansions.
- `card_neighborFinset_sdiff_of_subset`: remaining degree outside a subset of neighbors in a
  regular graph.
- `IsUniqueTriangleQuad.fig6Count_one_real`, `fig6Count_three_add_seven_real`,
  `six_mul_fig6Count_zero_add_three_real`, `three_mul_fig6Count_zero_add_two_real`:
  Proposition 5 Relations 1--4.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 5 (`\label{relations}`, lines 302--324): Relations 1--4 (`n_2`, `n_4 + n_8`,
    `6 n_1 + n_4`, and `3 n_1 + n_3`).
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Linking Local Motif Counts to `fig6Count` -/

section LocalRelToFig6

/-- Sum of `localRelCount r G` over 6-subsets equals the `fig6Count` linear combination. -/
theorem IsUpperTriQuad.localRelCount_eq_fig6 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUpperTriQuad G) (r : Fin 7) :
    localRelCount r G = ∑ idx : Fin 14, localRelExpCoeff r idx * fig6Count G idx := by
  classical
  rw [localRelCount_def]
  have heach : ∀ S ∈ (Finset.univ : Finset V).powersetCard 6,
      localRelSetCard r G S = ∑ idx : Fin 14,
        if Nonempty (fig6Graph idx ≃g G.induce (S : Set V))
        then localRelExpCoeff r idx else 0 := fun S hS ↦ by
    have hSc : S.card = 6 := (Finset.mem_powersetCard.mp hS).2
    let eS := (Fintype.equivFinOfCardEq (by simp [hSc] : Fintype.card (S : Set V) = 6)).symm
    let hiso : (G.induce (S : Set V)).comap eS ≃g G.induce (S : Set V) := ⟨eS, Iff.rfl⟩
    have hH := (Iso.isUpperTriQuad_iff hiso).mpr (hG.induce (S : Set V))
    rw [← localRelSetCard_induce_eq G S r, ← Iso.localRelSetCard_eq hiso r,
      hH.localRelSetCard_eq_sum_fig6 _ r]
    exact Finset.sum_congr rfl fun idx _ ↦ if_congr
      ⟨fun ⟨φ⟩ ↦ ⟨φ.trans hiso⟩, fun ⟨φ⟩ ↦ ⟨φ.trans hiso.symm⟩⟩ rfl rfl
  rw [Finset.sum_congr rfl heach, Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    fig6Count_def, inducedSubgraphCount_def, Fintype.card_fin, mul_comm]

private lemma card_cn_fig6 (idx : Fin 14) (u v : Fin 6) :
    Fintype.card ((fig6Graph idx).commonNeighbors u v) = ((Finset.univ : Finset (Fin 6)).filter
      fun w ↦ fig6AdjBool idx u w && fig6AdjBool idx v w).card :=
  Fintype.card_of_subtype _ fun _ ↦ by simp [SimpleGraph.mem_commonNeighbors, fig6Graph_adj_iff]

private lemma fig6Graph_isUpperTriQuad (idx : Fin 14) : IsUpperTriQuad (fig6Graph idx) := by
  rw [isUpperTriQuad_iff]; simp only [card_cn_fig6]
  exact ⟨fun u v h ↦ (by decide : ∀ (i : Fin 14) (a b : Fin 6), fig6AdjBool i a b = true →
      ((Finset.univ : Finset (Fin 6)).filter
        fun w ↦ fig6AdjBool i a w && fig6AdjBool i b w).card ≤ 1) idx u v h,
    fun u v hne hna ↦ (by decide : ∀ (i : Fin 14) (a b : Fin 6), a ≠ b →
      fig6AdjBool i a b = false → ((Finset.univ : Finset (Fin 6)).filter
        fun w ↦ fig6AdjBool i a w && fig6AdjBool i b w).card ≤ 2) idx u v hne
      (Bool.eq_false_iff.mpr hna)⟩

private def isTriB6 (idx : Fin 14) (T : Finset (Fin 6)) : Bool :=
  decide (T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → fig6AdjBool idx u v = true)

private def isQuadB6 (idx : Fin 14) (Q : Finset (Fin 6)) : Bool :=
  decide (Q.card = 4 ∧ ∀ u ∈ Q, (Q.filter fun v ↦ fig6AdjBool idx u v = true).card = 2)

private def isPentB6 (idx : Fin 14) (P : Finset (Fin 6)) : Bool :=
  decide (P.card = 5 ∧ ∀ u ∈ P, (P.filter fun v ↦ fig6AdjBool idx u v = true).card = 2)

private lemma isTriB6_iff (idx : Fin 14) (T : Finset (Fin 6)) :
    isTriB6 idx T = true ↔ isTriSub (fig6Graph idx) T := by
  rw [isTriSub_iff_all_adj, isTriB6, decide_eq_true_eq]; rfl

private lemma isQuadB6_iff (idx : Fin 14) (Q : Finset (Fin 6)) :
    isQuadB6 idx Q = true ↔ isQuadSub (fig6Graph idx) Q := by
  rw [isQuadSub_iff_deg_two, isQuadB6, decide_eq_true_eq]; rfl

private lemma isPentB6_iff (idx : Fin 14) (P : Finset (Fin 6)) :
    isPentB6 idx P = true ↔ isPentSub (fig6Graph idx) P := by
  rw [isPentSub_iff_deg_two, isPentB6, decide_eq_true_eq]; rfl

private def relCountB (r : Fin 7) (idx : Fin 14) : ℕ :=
  let U := (Finset.univ : Finset (Fin 6))
  match r.val with
  | 0 => ∑ Q ∈ U.powersetCard 4, if isQuadB6 idx Q then
      (Q.filter fun b ↦ let nbrs := Q.filter fun x ↦ fig6AdjBool idx b x = true
        decide (∃ a ∈ nbrs, ∃ c ∈ nbrs, a ≠ c ∧ ∃ u ∈ U \ Q, ∃ v ∈ U \ Q, u ≠ v ∧
          fig6AdjBool idx u a = true ∧ fig6AdjBool idx u b = true ∧
          fig6AdjBool idx v b = true ∧ fig6AdjBool idx v c = true)).card else 0
  | 1 => ∑ P ∈ U.powersetCard 5, if isPentB6 idx P then
      (P.sym2.filter fun e ↦ decide (¬ e.IsDiag ∧ ∀ a b : Fin 6, e = s(a, b) →
        fig6AdjBool idx a b = true ∧ ∃ z ∈ U \ P,
          fig6AdjBool idx z a = true ∧ fig6AdjBool idx z b = true)).card else 0
  | 2 => ∑ T ∈ U.powersetCard 3, if isTriB6 idx T then
      ∑ a ∈ T, ((U \ T).filter fun d ↦ fig6AdjBool idx a d &&
        decide (∃ b ∈ T.erase a, ∃ c ∈ T.erase a, b ≠ c ∧
          ∃ x ∈ (U \ T).erase d, ∃ y ∈ (U \ T).erase d, x ≠ y ∧
            fig6AdjBool idx x b = true ∧ fig6AdjBool idx x d = true ∧
            fig6AdjBool idx y c = true ∧ fig6AdjBool idx y d = true)).card else 0
  | 3 => ∑ Q ∈ U.powersetCard 4, if isQuadB6 idx Q then
      ((Q.sym2.powersetCard 2).filter fun op ↦
        decide (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ fig6AdjBool idx a b = true ∧
          ∃ c ∈ Q, c ≠ a ∧ c ≠ b ∧ fig6AdjBool idx b c = true ∧
          ∃ d ∈ Q, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
            fig6AdjBool idx c d = true ∧ fig6AdjBool idx d a = true ∧ op = {s(a, b), s(c, d)} ∧
          ∃ u ∈ U \ Q, ∃ v ∈ U \ Q, u ≠ v ∧
            fig6AdjBool idx u a = true ∧ fig6AdjBool idx u b = true ∧
            fig6AdjBool idx v c = true ∧ fig6AdjBool idx v d = true)).card else 0
  | 4 => (((U.powersetCard 4).filter (fun Q ↦ isQuadB6 idx Q = true)).powersetCard 2).filter
      (fun P ↦ decide (∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂ ∧ (Q₁ ∩ Q₂).card = 2 ∧
        ∃ x ∈ Q₁ ∩ Q₂, ∃ y ∈ Q₁ ∩ Q₂, x ≠ y ∧ fig6AdjBool idx x y = true)) |>.card
  | 5 => (((U.powersetCard 3).filter (fun T ↦ isTriB6 idx T = true)).powersetCard 2).filter
      (fun P ↦ decide (∃ T₁ ∈ P, ∃ T₂ ∈ P, T₁ ≠ T₂ ∧ Disjoint T₁ T₂)) |>.card
  | _ => ((U.powersetCard 4).filter fun Q ↦ isQuadB6 idx Q &&
      decide (∃ u ∈ U \ Q, ∃ v ∈ U \ Q, u ≠ v ∧ fig6AdjBool idx u v = true)).card

private lemma card_biUnion_inst {α β : Type*} {dec : DecidableEq β} (s : Finset α)
    (f : α → Finset β) (h : (s : Set α).PairwiseDisjoint f) :
    (@Finset.biUnion _ _ dec s f).card = ∑ a ∈ s, (f a).card := by convert Finset.card_biUnion h

private lemma card_image_inst {α β : Type*} {dec : DecidableEq β} {s : Finset α} {f : α → β}
    (hf : Function.Injective f) : (@Finset.image _ _ dec f s).card = s.card := by
  convert Finset.card_image_of_injective s hf

/-- Key-fiber disjointness for `Finset.image` families. -/
theorem pairwiseDisjoint_of_key {α β δ : Type*} {dec : DecidableEq δ} (s : Set α)
    (f : α → Finset β) (g : (x : α) → β → δ) (k : δ → α) (hk : ∀ x b, k (g x b) = x) :
    s.PairwiseDisjoint (fun x ↦ @Finset.image _ _ dec (g x) (f x)) := by
  intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro p h1 h2; simp only [Finset.mem_image] at h1 h2
  obtain ⟨b₁, _, rfl⟩ := h1; obtain ⟨b₂, _, hEq⟩ := h2
  exact hne ((hk x₁ b₁).symm.trans ((congrArg k hEq.symm).trans (hk x₂ b₂)))

private lemma sum_ite_eq_if {α : Type*} (s : Finset α) (P : α → Prop) (b : α → Bool)
    {dec : DecidablePred P} (hiff : ∀ x, b x = true ↔ P x) (f g : α → ℕ)
    (hfg : ∀ x ∈ s, P x → f x = g x) :
    ∑ x ∈ s, (@ite _ (P x) (dec x) (f x) 0) = ∑ x ∈ s, (if b x then g x else 0) :=
  Finset.sum_congr rfl fun x hx ↦ by
    split_ifs with h1 h2 h2
    · exact hfg x hx h1
    · exact absurd ((hiff x).mpr h1) h2
    · exact absurd ((hiff x).mp h2) h1
    · rfl

private lemma card_biUnion_filter_fst_if {α β : Type*} {dec : DecidableEq (α × β)}
    (s : Finset α) (P : α → Prop) (b : α → Bool) {decP : DecidablePred P}
    (hiff : ∀ x, b x = true ↔ P x) (f : α → Finset β) (g : α → ℕ)
    (hfg : ∀ x ∈ s, P x → (f x).card = g x) :
    (@Finset.biUnion _ _ dec (@Finset.filter _ P decP s) fun a ↦
      @Finset.image _ _ dec (fun y ↦ (a, y)) (f a)).card = ∑ a ∈ s, if b a then g a else 0 := by
  rw [card_biUnion_inst _ _ (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl),
    Finset.sum_filter]
  exact sum_ite_eq_if _ _ _ hiff _ _ fun a ha hP ↦ by
    rw [card_image_inst fun _ _ h ↦ (Prod.mk.inj h).2, hfg a ha hP]

private lemma localRelSetCard_fig6_eq (idx : Fin 14) (r : Fin 7) :
    localRelSetCard r (fig6Graph idx) Finset.univ = relCountB r idx := by
  rw [localRelSetCard_def]; fin_cases r <;> dsimp only [relCountB]
  · refine card_biUnion_filter_fst_if _ _ _ (isQuadB6_iff idx) _ _ fun Q _ _ ↦ ?_
    congr 1; ext b; simp only [Finset.mem_filter, decide_eq_true_eq]; congr!
  · refine card_biUnion_filter_fst_if _ _ _ (isPentB6_iff idx) _ _ fun P _ _ ↦ ?_
    congr 1; ext e; simp only [Finset.mem_filter, decide_eq_true_eq]; congr!
  · rw [card_biUnion_inst _ _ (fun T₁ _ T₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
      exact hne (Prod.mk.inj hEq).1.symm), Finset.sum_filter]
    refine sum_ite_eq_if _ _ _ (isTriB6_iff idx) _ _ fun T _ _ ↦ ?_
    rw [card_biUnion_inst _ _
      (pairwiseDisjoint_of_key _ _ (fun a d ↦ (T, a, d)) (fun p ↦ p.2.1) fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [card_image_inst (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
    congr 1; ext d; simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; congr!
  · refine card_biUnion_filter_fst_if _ _ _ (isQuadB6_iff idx) _ _ fun Q _ _ ↦ ?_
    congr 1; ext op; simp only [Finset.mem_filter, decide_eq_true_eq]
    refine and_congr Iff.rfl ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, hop, u, hu, v, hv, h11, h12, h13, h14, h15⟩ ↦
      ⟨a, ha, b, hb, h1, h7, c, hc, h2.symm, h4.symm, h8, d, hd, h3.symm, h5.symm, h6.symm, h9,
        h10, by convert hop, u, by convert hu, v, by convert hv, h11, h12, h13, h14, h15⟩,
      fun ⟨a, ha, b, hb, h1, h7, c, hc, h2, h4, h8, d, hd, h3, h5, h6, h9, h10, hop, u, hu, v,
        hv, h11, h12, h13, h14, h15⟩ ↦
      ⟨a, ha, b, hb, c, hc, d, hd, h1, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7, h8, h9,
        h10, by convert hop, u, by convert hu, v, by convert hv, h11, h12, h13, h14, h15⟩⟩
  · congr 1; ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      decide_eq_true_eq, isQuadB6_iff]; congr!
  · congr 1; ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      decide_eq_true_eq, isTriB6_iff]
  · congr 1; ext Q; simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      isQuadB6_iff, and_assoc]; congr!

private lemma localRelExpCoeff_eq_relCountB (r : Fin 7) (idx : Fin 14) :
    localRelExpCoeff r idx = relCountB r idx := by
  classical
  have hsum := (fig6Graph_isUpperTriQuad idx).localRelSetCard_eq_sum_fig6 (fig6Graph idx) r
  rw [Finset.sum_eq_single idx] at hsum
  · simp only [Nonempty.intro Iso.refl, ↓reduceIte] at hsum; rw [← hsum, localRelSetCard_fig6_eq]
  · exact fun _ _ hj ↦ ite_eq_right_iff.mpr fun ⟨ψ⟩ ↦ False.elim ((fig6Graph_not_iso hj).false ψ)
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

private lemma relCountB_eval : ∀ r : Fin 7, ∀ idx : Fin 14, relCountB r idx =
    (![ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ![6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![3, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        ![3, 0, 0, 2, 0, 1, 1, 0, 2, 1, 1, 0, 1, 0] ] : Fin 7 → Fin 14 → ℕ) r idx := by
  decide

private lemma localRelCount_eq_relCountB {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUpperTriQuad G) (r : Fin 7) :
    localRelCount r G = ∑ idx : Fin 14, relCountB r idx * fig6Count G idx := by
  rw [hG.localRelCount_eq_fig6 r]; simp only [localRelExpCoeff_eq_relCountB]


/-- Evaluation of `localRelCount 4 G` as a linear combination of `fig6Count` values. -/
theorem IsUpperTriQuad.localRelCount_four_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUpperTriQuad G) :
    localRelCount 4 G = 3 * fig6Count G 0 + fig6Count G 3 + fig6Count G 8 := by
  rw [localRelCount_eq_relCountB hG 4]
  simp [relCountB_eval, Fin.sum_univ_succ]
  ring

/-- Evaluation of `localRelCount 5 G` as a linear combination of `fig6Count` values. -/
theorem IsUpperTriQuad.localRelCount_five_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUpperTriQuad G) :
    localRelCount 5 G = fig6Count G 0 + fig6Count G 2 + fig6Count G 4 + fig6Count G 13 := by
  rw [localRelCount_eq_relCountB hG 5]
  simp [relCountB_eval, Fin.sum_univ_succ]
  ring

/-- Evaluation of `localRelCount 6 G` as a linear combination of `fig6Count` values. -/
theorem IsUpperTriQuad.localRelCount_six_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUpperTriQuad G) :
    localRelCount 6 G = 3 * fig6Count G 0 + 2 * fig6Count G 3 + fig6Count G 5 +
      fig6Count G 6 + 2 * fig6Count G 8 + fig6Count G 9 + fig6Count G 10 + fig6Count G 12 := by
  rw [localRelCount_eq_relCountB hG 6]
  simp [relCountB_eval, Fin.sum_univ_succ]
  ring

end LocalRelToFig6
/-! ### 2. Shared Double-Counting and Cycle-Structure Helpers -/

section Helpers

private lemma mem_pair_iff {α : Type*} [DecidableEq α] {x a b : α} :
    x ∈ ({a, b} : Finset α) ↔ x = a ∨ x = b := by simp

private lemma eq_pair_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a b : α}
    (hP : P.card = 2) (hab : a ≠ b) (ha : a ∈ P) (hb : b ∈ P) : P = {a, b} :=
  (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb])
    (by rw [hP, Finset.card_pair hab])).symm

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

/-- Double-counting fiber sum over `6`-element vertex subsets. -/
theorem sum_card_fiber_eq {V β : Type*} [Fintype V] (F : Finset V → Finset β)
    (T : Finset β) (supp : β → Finset V)
    (h1 : ∀ S ∈ (Finset.univ : Finset V).powersetCard 6, ∀ m ∈ F S, m ∈ T ∧ supp m = S)
    (h2 : ∀ m ∈ T, supp m ∈ (Finset.univ : Finset V).powersetCard 6 ∧ m ∈ F (supp m)) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 6, (F S).card = T.card := by
  classical
  have hpart : T = ((Finset.univ : Finset V).powersetCard 6).biUnion F := by
    ext m; simp only [Finset.mem_biUnion]
    exact ⟨fun hm ↦ ⟨supp m, (h2 m hm).1, (h2 m hm).2⟩, fun ⟨S, hS, hm⟩ ↦ (h1 S hS m hm).1⟩
  rw [hpart, Finset.card_biUnion fun S₁ hS₁ S₂ hS₂ hne ↦ Finset.disjoint_left.mpr fun m h₁ h₂ ↦
    hne ((h1 S₁ hS₁ m h₁).2.symm.trans (h1 S₂ hS₂ m h₂).2)]

/-- Remaining degree outside a subset `A` of the neighbor finset in a `k`-regular graph. -/
theorem card_neighborFinset_sdiff_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {u : V} {A : Finset V} (hsub : A ⊆ G.neighborFinset u) :
    (G.neighborFinset u \ A).card = k - A.card := by
  rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, hreg u]

private lemma card_biUnion_fst {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (B : α → Finset β) {c : ℕ} (hc : ∀ a ∈ A, (B a).card = c) :
    (A.biUnion fun a ↦ (B a).image fun b ↦ (a, b)).card = A.card * c := by
  rw [Finset.card_biUnion (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl)]
  simp_rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]

private lemma disjoint_pair_of_notMem {α : Type*} [DecidableEq α] {A : Finset α} {u v : α}
    (hu : u ∉ A) (hv : v ∉ A) : Disjoint A ({u, v} : Finset α) :=
  Finset.disjoint_left.mpr fun _ _ hxu ↦ by
    rcases mem_pair_iff.mp hxu with rfl | rfl <;> contradiction

private lemma union_pair_eq_of_subset {V : Type*} [DecidableEq V] {S Q : Finset V} {u v : V}
    (hS : S.card = 6) (hQ : Q.card = 4) (hQS : Q ⊆ S) (huS : u ∈ S) (huQ : u ∉ Q)
    (hvS : v ∈ S) (hvQ : v ∉ Q) (huv : u ≠ v) : Q ∪ {u, v} = S :=
  Finset.eq_of_subset_of_card_le (Finset.union_subset hQS
      (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩))
    (by rw [Finset.card_union_of_disjoint (disjoint_pair_of_notMem huQ hvQ),
      hQ, Finset.card_pair huv, hS])

private lemma card_union_pair_of_notMem {V : Type*} [DecidableEq V] {A : Finset V} {u v : V}
    (hc : A.card = 4) (hu : u ∉ A) (hv : v ∉ A) (huv : u ≠ v) : (A ∪ {u, v}).card = 6 := by
  rw [Finset.card_union_of_disjoint (disjoint_pair_of_notMem hu hv), hc, Finset.card_pair huv]

private lemma filter_adj_eq_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u x y : V} (hcard : (S.filter (G.Adj u ·)).card = 2)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y) :
    S.filter (G.Adj u ·) = {x, y} :=
  (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hx, hy, hux, huy])
    (by rw [hcard, Finset.card_pair hxy])).symm

private lemma filter_four_card_two {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y) (hux : G.Adj u x)
    (huy : G.Adj u y) (hall : ∀ z ∈ S, G.Adj u z → z = x ∨ z = y) :
    (S.filter (G.Adj u ·)).card = 2 := by
  classical
  have hf : S.filter (G.Adj u ·) = {x, y} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hzS, huz⟩ ↦ hall z hzS huz, by rintro (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩⟩
  rw [hf, Finset.card_pair hxy]

/-- A `4`-cycle without chords induces a quadrilateral subgraph (`isQuadSub`). -/
theorem four_cycle_isQuadSub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) : isQuadSub G {a, b, c, d} := by
  classical
  rw [isQuadSub_iff_deg_two]; refine ⟨card_four_of_ne hab hac had hbc hbd hcd, fun u hu ↦ ?_⟩
  have hm : ∀ t ∈ ({a, b, c, d} : Finset V), t = a ∨ t = b ∨ t = c ∨ t = d := by simp
  have hc : ∀ {x y z w : V}, y ≠ w → y ∈ ({a, b, c, d} : Finset V) →
      w ∈ ({a, b, c, d} : Finset V) → G.Adj x y → G.Adj x w → ¬ G.Adj x z →
      (∀ t ∈ ({a, b, c, d} : Finset V), t = x ∨ t = y ∨ t = z ∨ t = w) →
      (({a, b, c, d} : Finset V).filter (G.Adj x ·)).card = 2 := fun hyw hy hw hxy hxw hxz all ↦
    filter_four_card_two hy hw hyw hxy hxw fun t ht hxt ↦ by
      rcases all t ht with rfl | rfl | rfl | rfl <;> first
        | exact absurd hxt G.irrefl | exact Or.inl rfl | exact absurd hxt hxz | exact Or.inr rfl
  rcases hm u hu with rfl | rfl | rfl | rfl
  · exact hc hbd (by simp) (by simp) h1 h4.symm hnac fun t ht ↦ by have := hm t ht; tauto
  · exact hc hac (by simp) (by simp) h1.symm h2 hnbd fun t ht ↦ by have := hm t ht; tauto
  · exact hc hbd (by simp) (by simp) h2.symm h3 (mt (·.symm) hnac) fun t ht ↦ by
      have := hm t ht; tauto
  · exact hc hac (by simp) (by simp) h4 h3.symm (mt (·.symm) hnbd) fun t ht ↦ by
      have := hm t ht; tauto

private noncomputable def sym2PartnerOpt {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) (e : Sym2 V) : Option V :=
  e.lift ⟨fun a b ↦ if h : G.Adj a b then some (hG.uniqueTrianglePartner h) else none,
    fun a b ↦ by
      by_cases h : G.Adj a b
      · simp [h, h.symm, hG.uniqueTrianglePartner_symm h]
      · simp only [h, show ¬ G.Adj b a from mt (·.symm) h, ↓reduceDIte]⟩

private lemma sym2PartnerOpt_mk {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUniqueTriangleQuad G) {a b : V} (hab : G.Adj a b) :
    sym2PartnerOpt hG s(a, b) = some (hG.uniqueTrianglePartner hab) := by
  rw [sym2PartnerOpt, Sym2.lift_mk]; dsimp only; split_ifs; rfl

/-- When `k < 4`, all `fig6Count G idx` values vanish and `(n, k)` is `(1, 0)` or `(3, 2)`. -/
theorem small_degree_fig6_zero {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk4 : k < 4) : (∀ idx : Fin 14, (fig6Count G idx : ℝ) = 0) ∧
      ((Fintype.card V = 1 ∧ k = 0) ∨ (Fintype.card V = 3 ∧ k = 2)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; have h2n := hG.two_mul_card_eq_sq_add_two hreg
  obtain ⟨m, rfl⟩ := hreg v₀ ▸ hG.even_degree v₀
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
    [exact ⟨fun idx ↦ by simp [fig6Count_eq_zero_of_lt G idx (by omega)], Or.inl ⟨by omega, rfl⟩⟩;
     exact ⟨fun idx ↦ by simp [fig6Count_eq_zero_of_lt G idx (by omega)], Or.inr ⟨by omega, rfl⟩⟩]

/-- Structural decomposition of an induced quadrilateral `Q` around a base vertex `b`. -/
theorem quad_structure {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q : Finset V} (hQ : isQuadSub G Q) {b : V} (hb : b ∈ Q) :
    ∃ a c d : V, a ∈ Q ∧ c ∈ Q ∧ d ∈ Q ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Q = {a, b, c, d} ∧ Q.filter (G.Adj b ·) = {a, c} ∧
      G.Adj b a ∧ G.Adj b c ∧ G.Adj d a ∧ G.Adj d c ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d := by
  rw [isQuadSub_iff_deg_two] at hQ; obtain ⟨hc4, hdeg⟩ := hQ
  obtain ⟨a, c, hac, hnb_b⟩ := Finset.card_eq_two.mp (hdeg b hb)
  have haf := Finset.mem_filter.mp (hnb_b ▸ Finset.mem_insert_self a {c})
  have hcf := Finset.mem_filter.mp (hnb_b ▸ mem_pair_iff.mpr (Or.inr rfl))
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (show (Q \ {a, b, c}).card = 1 by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, haf.1, hb, hcf.1]), hc4,
      Finset.card_insert_of_notMem (by simp [haf.2.ne.symm, hac]), Finset.card_pair hcf.2.ne])
  obtain ⟨hdQ, hd_not⟩ := Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hd_not
  obtain ⟨hda, hdb, hdc⟩ := hd_not
  have hQ_eq : Q = {a, b, c, d} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, haf.1, hb, hcf.1, hdQ])
    (by rw [hc4, card_four_of_ne haf.2.ne.symm hac hda.symm hcf.2.ne hdb.symm hdc.symm])).symm
  have hnbd : ¬ G.Adj b d := fun hadj ↦
    absurd (hnb_b ▸ Finset.mem_filter.mpr ⟨hdQ, hadj⟩) (by simp [hda, hdc])
  have hnb_d : Q.filter (G.Adj d ·) = {a, c} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rw [Finset.mem_filter] at hx; have hxQ := hx.1; rw [hQ_eq] at hxQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
    rcases hxQ with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hx.2.symm hnbd |
        exact absurd hx.2 G.irrefl) (by rw [hdeg d hdQ, Finset.card_pair hac])
  have hda_adj := (Finset.mem_filter.mp (hnb_d.symm ▸ Finset.mem_insert_self a {c})).2
  have hdc_adj := (Finset.mem_filter.mp (hnb_d.symm ▸ mem_pair_iff.mpr (Or.inr rfl))).2
  have hnb_a := filter_adj_eq_pair (hdeg a haf.1) hb hdQ hdb.symm haf.2.symm hda_adj.symm
  have hnac : ¬ G.Adj a c := fun hadj ↦
    absurd (hnb_a ▸ Finset.mem_filter.mpr ⟨hcf.1, hadj⟩) (by simp [hcf.2.ne.symm, hdc.symm])
  exact ⟨a, c, d, haf.1, hcf.1, hdQ, haf.2.ne.symm, hac, hda.symm, hcf.2.ne, hdb.symm, hdc.symm,
    hQ_eq, hnb_b, haf.2, hcf.2, hda_adj, hdc_adj, hnac, hnbd⟩

/-- Every edge inside an induced quadrilateral `{a, b, c, d}` lies on its 4-cycle. -/
theorem quad_adj_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Q : Finset V}
    {a b c d u v : V} (hQ_eq : Q = {a, b, c, d}) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hu : u ∈ Q) (hv : v ∈ Q) (huv : G.Adj u v) :
    s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, d) ∨ s(u, v) = s(d, a) := by
  have hu' : u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [hQ_eq] using hu
  have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [hQ_eq] using hv
  rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
    first | exact absurd huv G.irrefl | exact absurd huv hnac | exact absurd huv.symm hnac |
      exact absurd huv hnbd | exact absurd huv.symm hnbd | simp

private lemma quad_diag_commonNeighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsUniqueTriangleQuad G) {a b c d : V} (hba : G.Adj b a) (hbc : G.Adj b c)
    (hda : G.Adj d a) (hdc : G.Adj d c) (hac : a ≠ c) (hbd : b ≠ d) (hnac : ¬ G.Adj a c)
    {w : V} (haw : G.Adj a w) (hcw : G.Adj c w) : w = b ∨ w = d := by
  classical
  have := Fintype.ofFinite V
  have hsp := (hG.uniqueQuadPartner_spec hac hnac ⟨hba.symm, hbc.symm⟩).2.2
  rcases hsp w ⟨haw, hcw⟩ with rfl | hw
  · exact Or.inl rfl
  · rcases hsp d ⟨hda.symm, hdc.symm⟩ with rfl | hd
    · exact absurd rfl hbd
    · exact Or.inr (hw.trans hd.symm)

/-- Transfer of triangle-freeness from `cycleGraph m` to an induced cycle `G.induce S`. -/
theorem no_triangle_in_cycle {m : ℕ} (hm : ∀ i j k : Fin m,
    ¬ ((cycleGraph m).Adj i j ∧ (cycleGraph m).Adj i k ∧ (cycleGraph m).Adj j k))
    {V : Type*} {G : SimpleGraph V} {S : Finset V} (φ : cycleGraph m ≃g G.induce (S : Set V))
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  hm (φ.symm ⟨a, ha⟩) (φ.symm ⟨b, hb⟩) (φ.symm ⟨c, hc⟩)
    ⟨φ.symm.map_adj_iff.mpr hab, φ.symm.map_adj_iff.mpr hac, φ.symm.map_adj_iff.mpr hbc⟩

private lemma deg_two_of_cycleIso {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hm : ∀ i : Fin m,
      ((Finset.univ : Finset (Fin m)).filter fun j ↦ (cycleGraph m).Adj i j).card = 2)
    {S : Finset V} (hcard : S.card = m) (φ : cycleGraph m ≃g G.induce (S : Set V)) :
    ∀ u ∈ S, (S.filter fun v ↦ G.Adj u v).card = 2 := by
  classical
  intro u hu
  have hinj : Function.Injective (fun i : Fin m ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hS : S = Finset.univ.image (fun i : Fin m ↦ (φ i).1) := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (φ i).2)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard])).symm
  let iu := φ.symm ⟨u, hu⟩; have hiu : φ iu = ⟨u, hu⟩ := φ.apply_symm_apply _
  have hfilt : (S.filter fun v ↦ G.Adj u v) =
      (Finset.univ.filter fun j : Fin m ↦ (cycleGraph m).Adj iu j).image fun j ↦ (φ j).1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hvS, huv⟩ ↦ ?_, fun ⟨j, hij, hv⟩ ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS ▸ hvS)
      exact ⟨j, φ.map_adj_iff.mp (by change G.Adj (φ iu).1 (φ j).1; rw [hiu]; exact huv), rfl⟩
    · subst hv; have hadj : (G.induce (S : Set V)).Adj (φ iu) (φ j) := φ.map_adj_iff.mpr hij
      change G.Adj (φ iu).1 (φ j).1 at hadj; rw [hiu] at hadj; exact ⟨(φ j).2, hadj⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj, hm iu]

private lemma cycleIso_of_list {V : Type*} {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    (v : Fin m → V) (hmem : ∀ i, v i ∈ S) (hinj : Function.Injective v) (hcard : S.card = m)
    (hadj : ∀ i j, G.Adj (v i) (v j) ↔ (cycleGraph m).Adj i j) :
    Nonempty (cycleGraph m ≃g G.induce (S : Set V)) := by
  classical
  let f : Fin m → (S : Set V) := fun i ↦ ⟨v i, hmem i⟩
  have hSc : Fintype.card (S : Set V) = m := by simpa using hcard
  exact ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), by rw [Fintype.card_fin, hSc]⟩),
    fun {i j} ↦ hadj i j⟩⟩

/-- Equivalence between `isQuadSub G Q` and inducing `cycleGraph 4`. -/
theorem isQuadSub_iff_iso_cycleFour {V : Type*} {G : SimpleGraph V} {Q : Finset V} :
    isQuadSub G Q ↔ Q.card = 4 ∧ Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) := by
  classical
  rw [isQuadSub_iff_deg_two]
  refine ⟨fun hQ ↦ ?_, fun ⟨hc4, ⟨φ⟩⟩ ↦
    ⟨hc4, deg_two_of_cycleIso (fun i ↦ by fin_cases i <;> decide) hc4 φ⟩⟩
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨a, c, d, ha, hc, hd, hab, hac, had, hbc, hbd, hcd, _, _,
    hba, hbc_adj, hda, hdc, hnac, hnbd⟩ := quad_structure (isQuadSub_iff_deg_two.mpr hQ) hb
  refine ⟨hQ.1, cycleIso_of_list ![a, b, c, d] (fun i ↦ by fin_cases i <;> assumption)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h (by simp [hab, hac, had, hbc, hbd, hcd,
        hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]))
    hQ.1 fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | refine iff_of_true ?_ (by decide)
      first | exact hba.symm | exact hba | exact hbc_adj | exact hbc_adj.symm |
        exact hdc.symm | exact hdc | exact hda | exact hda.symm
    | refine iff_of_false ?_ (by decide)
      first | exact G.irrefl | exact hnac | exact (mt (·.symm) hnac) |
        exact hnbd | exact (mt (·.symm) hnbd)

private lemma deg_two_five_no_tri {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} (hc5 : P.card = 5) (hdeg : ∀ u ∈ P, (P.filter fun v ↦ G.Adj u v).card = 2)
    {a b c : V} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) : False := by
  classical
  have hna := filter_adj_eq_pair (hdeg a ha) hb hc hbc.ne hab hac
  have hnb := filter_adj_eq_pair (hdeg b hb) ha hc hac.ne hab.symm hbc
  have hnc := filter_adj_eq_pair (hdeg c hc) ha hb hab.ne hac.symm hbc.symm
  obtain ⟨x, y, _, hrem⟩ := Finset.card_eq_two.mp (show (P \ {a, b, c}).card = 2 by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, ha, hb, hc]), hc5,
      Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne])
  obtain ⟨hxP, hxn⟩ := Finset.mem_sdiff.mp (hrem ▸ Finset.mem_insert_self x {y})
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hxn
  have hle : (P.filter (G.Adj x ·)).card ≤ ({y} : Finset V).card :=
    Finset.card_le_card fun z hz ↦ by
      rw [Finset.mem_filter] at hz; have hzx : z ≠ x := fun h ↦ G.irrefl (h ▸ hz.2)
      have hz3 : z ∉ ({a, b, c} : Finset V) := fun h ↦ by
        rcases (by simpa using h : z = a ∨ z = b ∨ z = c) with rfl | rfl | rfl <;>
          [exact absurd (hna ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩) (by simp [hxn]);
           exact absurd (hnb ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩) (by simp [hxn]);
           exact absurd (hnc ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩) (by simp [hxn])]
      exact Finset.mem_singleton.mpr
        ((mem_pair_iff.mp (hrem ▸ Finset.mem_sdiff.mpr ⟨hz.1, hz3⟩)).resolve_left hzx)
  rw [hdeg x hxP, Finset.card_singleton] at hle; omega

private lemma isPentSub_iff_iso_cycleFive {V : Type*} {G : SimpleGraph V} {P : Finset V} :
    isPentSub G P ↔ P.card = 5 ∧ Nonempty (cycleGraph 5 ≃g G.induce (P : Set V)) := by
  classical
  rw [isPentSub_iff_deg_two]
  refine ⟨?_, fun ⟨hc5, ⟨φ⟩⟩ ↦
    ⟨hc5, deg_two_of_cycleIso (fun i ↦ by fin_cases i <;> decide) hc5 φ⟩⟩
  rintro ⟨hc5, hdeg⟩
  obtain ⟨v₀, hv0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨v₁, v₄, h14, hnb0⟩ := Finset.card_eq_two.mp (hdeg v₀ hv0)
  obtain ⟨hv1, h01⟩ := Finset.mem_filter.mp (hnb0 ▸ Finset.mem_insert_self v₁ {v₄})
  obtain ⟨hv4, h04⟩ := Finset.mem_filter.mp (hnb0 ▸ mem_pair_iff.mpr (Or.inr rfl))
  have hna14 : ¬ G.Adj v₁ v₄ := fun h ↦ deg_two_five_no_tri hc5 hdeg hv0 hv1 hv4 h01 h04 h
  have hstep : ∀ {x : V}, x ∈ P → G.Adj v₀ x →
      ∃ y ∈ P, y ≠ v₀ ∧ G.Adj x y ∧ ¬ G.Adj v₀ y ∧ P.filter (G.Adj x ·) = {v₀, y} := by
    intro x hx h0x
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (show ((P.filter (G.Adj x ·)).erase v₀).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv0, h0x.symm⟩), hdeg x hx])
    have hym := hy_eq ▸ Finset.mem_singleton_self y
    simp only [Finset.mem_erase, Finset.mem_filter] at hym; obtain ⟨hy0, hy, hxy⟩ := hym
    exact ⟨y, hy, hy0, hxy, fun h ↦ deg_two_five_no_tri hc5 hdeg hv0 hx hy h0x h hxy,
      filter_adj_eq_pair (hdeg x hx) hv0 hy hy0.symm h0x.symm hxy⟩
  obtain ⟨v₂, hv2, h20, h12, hna02, hnb1⟩ := hstep hv1 h01
  obtain ⟨v₃, hv3, h30, h43, hna03, hnb4⟩ := hstep hv4 h04
  have h24 : v₂ ≠ v₄ := fun h ↦ hna14 (h ▸ h12)
  have h31 : v₃ ≠ v₁ := fun h ↦ hna14 (h ▸ h43).symm
  have h32 : v₃ ≠ v₂ := fun h32_eq ↦ by
    have hnb2 := filter_adj_eq_pair (hdeg v₂ hv2) hv1 hv4 h14 h12.symm (h32_eq ▸ h43).symm
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (show (P \ {v₀, v₁, v₂, v₄}).card = 1 by
      rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hv0, hv1, hv2, hv4]),
        hc5, card_four_of_ne h01.ne h20.symm h04.ne h12.ne h14 h24])
    obtain ⟨hzP, hzn⟩ := Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
    have hem : P.filter (G.Adj z ·) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      have hw4 : w ∉ ({v₀, v₁, v₂, v₄} : Finset V) := fun h ↦ by
        rcases (by simpa using h : w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₄) with
          rfl | rfl | rfl | rfl <;>
          [exact absurd (hnb0 ▸ Finset.mem_filter.mpr ⟨hzP, hw.2.symm⟩) (by simp [hzn]);
           exact absurd (hnb1 ▸ Finset.mem_filter.mpr ⟨hzP, hw.2.symm⟩) (by simp [hzn]);
           exact absurd (hnb2 ▸ Finset.mem_filter.mpr ⟨hzP, hw.2.symm⟩) (by simp [hzn]);
           exact absurd (hnb4 ▸ Finset.mem_filter.mpr ⟨hzP, hw.2.symm⟩) (by simp [hzn, h32_eq])]
      exact G.irrefl ((Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_sdiff.mpr ⟨hw.1, hw4⟩)) ▸ hw.2)
    have hc0 := congrArg Finset.card hem; rw [hdeg z hzP, Finset.card_empty] at hc0; omega
  have hna13 : ¬ G.Adj v₁ v₃ := fun h ↦
    absurd (hnb1 ▸ Finset.mem_filter.mpr ⟨hv3, h⟩) (by simp [h30, h32])
  have hna24 : ¬ G.Adj v₂ v₄ := fun h ↦
    absurd (hnb4 ▸ Finset.mem_filter.mpr ⟨hv2, h.symm⟩) (by simp [h20, h32.symm])
  have hP' : P = {v₀, v₁, v₂, v₃, v₄} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hv0, hv1, hv2, hv3, hv4])
    (by rw [hc5, Finset.card_insert_of_notMem (by simp [h01.ne, h20.symm, h30.symm, h04.ne]),
      card_four_of_ne h12.ne h31.symm h14 h32.symm h24 h43.ne.symm])).symm
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (show ((P.filter (G.Adj v₂ ·)).erase v₁).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv1, h12.symm⟩), hdeg v₂ hv2])
  have hwm := hw_eq ▸ Finset.mem_singleton_self w
  simp only [Finset.mem_erase, Finset.mem_filter] at hwm; obtain ⟨hw1, hwP, h2w⟩ := hwm
  have hw_eq3 : w = v₃ := by
    rcases (by simpa [hP'] using hwP : w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄) with
      rfl | rfl | rfl | rfl | rfl <;>
      [exact absurd h2w.symm hna02; exact absurd rfl hw1;
       exact absurd h2w G.irrefl; rfl; exact absurd h2w hna24]
  have h23_adj : G.Adj v₂ v₃ := hw_eq3 ▸ h2w
  refine ⟨hc5, cycleIso_of_list ![v₀, v₁, v₂, v₃, v₄] (fun i ↦ by fin_cases i <;> assumption)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by
      simp [h01.ne, h20, h30, h04.ne, h12.ne, h31, h14, h32, h24, h43.ne,
        h01.ne.symm, h20.symm, h30.symm, h04.ne.symm, h12.ne.symm, h31.symm, h14.symm,
        h32.symm, h24.symm, h43.ne.symm]))
    hc5 fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | refine iff_of_true ?_ (by decide)
      first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23_adj |
        exact h23_adj.symm | exact h43 | exact h43.symm | exact h04 | exact h04.symm
    | refine iff_of_false ?_ (by decide)
      first | exact G.irrefl | exact hna02 | exact (mt (·.symm) hna02) | exact hna03 |
        exact (mt (·.symm) hna03) | exact hna13 | exact (mt (·.symm) hna13) |
        exact hna14 | exact (mt (·.symm) hna14) | exact hna24 | exact (mt (·.symm) hna24)

private lemma polyCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (P : Finset V → Prop) [DecidablePred P]
    (hP : ∀ S : Finset V, P S ↔ S.card = m ∧ Nonempty (cycleGraph m ≃g G.induce (S : Set V))) :
    polyCount G m = ((Finset.univ : Finset V).powersetCard m |>.filter P).card := by
  classical
  rw [polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
  refine Finset.card_bij (fun S _ ↦ S) (fun S hS ↦ by
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨hS.1, (hP S).mpr ⟨hS.1.2, hS.2⟩⟩) (fun _ _ _ _ h ↦ h) (fun S hS ↦ by
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hS.1, ((hP S).mp hS.2).2⟩, rfl⟩)

/-- Filter cardinality formula for `polyCount G 3`. -/
theorem polyCount_three_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred (isTriSub G)] : polyCount G 3 =
      ((Finset.univ : Finset V).powersetCard 3 |>.filter (isTriSub G)).card :=
  polyCount_eq_card_filter G 3 (isTriSub G) fun _ ↦ isTriSub_iff_iso_cycleThree

/-- Filter cardinality formula for `polyCount G 4`. -/
theorem polyCount_four_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred (isQuadSub G)] : polyCount G 4 =
      ((Finset.univ : Finset V).powersetCard 4 |>.filter (isQuadSub G)).card :=
  polyCount_eq_card_filter G 4 (isQuadSub G) fun _ ↦ isQuadSub_iff_iso_cycleFour

private lemma polyCount_five_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred (isPentSub G)] : polyCount G 5 =
      ((Finset.univ : Finset V).powersetCard 5 |>.filter (isPentSub G)).card :=
  polyCount_eq_card_filter G 5 (isPentSub G) fun _ ↦ isPentSub_iff_iso_cycleFive

private lemma tri_ext_nonadj {V : Type*} {G : SimpleGraph V} (hG : IsUniqueTriangleQuad G)
    {T : Finset V} (hT : isTriSub G T) {a b c d : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c) (had : G.Adj a d) (hdT : d ∉ T) :
    ¬ G.Adj b d ∧ ¬ G.Adj c d := by
  have hT_adj := (isTriSub_iff_all_adj.mp hT).2
  have hab := hT_adj a ha b hb hba.symm; have hac := hT_adj a ha c hc hca.symm
  have hbc_adj := hT_adj b hb c hc hbc
  exact ⟨fun hbd ↦ hdT ((hG.uniqueTrianglePartner_eq hab had hbd).trans
      (hG.uniqueTrianglePartner_eq hab hac hbc_adj).symm ▸ hc),
    fun hcd ↦ hdT ((hG.uniqueTrianglePartner_eq hac had hcd).trans
      (hG.uniqueTrianglePartner_eq hac hab hbc_adj.symm).symm ▸ hb)⟩

private lemma quad_partner_not_mem {V : Type*} {G : SimpleGraph V} (hG : IsUniqueTriangleQuad G)
    {Q : Finset V} (hQ : isQuadSub G Q) {p q : V} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : G.Adj p q) :
    hG.uniqueTrianglePartner hpq ∉ Q := fun hwQ ↦ by
  obtain ⟨_, ⟨φ⟩⟩ := isQuadSub_iff_iso_cycleFour.mp hQ
  have hsp := hG.uniqueTrianglePartner_spec hpq
  exact no_triangle_in_cycle (by decide) φ hp hq hwQ hpq hsp.1.1 hsp.1.2

private lemma quad_opp_partners {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsUniqueTriangleQuad G) {Q : Finset V} (hQ : isQuadSub G Q)
    {a b c d : V} (hb : b ∈ Q) (hd : d ∈ Q) (hac : a ≠ c) (hbd : b ≠ d) (hnac : ¬ G.Adj a c)
    (hba : G.Adj b a) (hbc : G.Adj b c) (hda : G.Adj d a) (hdc : G.Adj d c)
    {p₁ q₁ p₂ q₂ : V} (hp1 : p₁ ∈ Q) (hq1 : q₁ ∈ Q) (hp2 : p₂ ∈ Q) (hq2 : q₂ ∈ Q)
    (h1 : G.Adj p₁ q₁) (h2 : G.Adj p₂ q₂) (h1_a : p₁ = a ∨ q₁ = a) (h2_c : p₂ = c ∨ q₂ = c) :
    let u := hG.uniqueTrianglePartner h1; let v := hG.uniqueTrianglePartner h2
    u ∉ Q ∧ v ∉ Q ∧ u ≠ v := by
  intro u v
  have hu := quad_partner_not_mem hG hQ hp1 hq1 h1
  have hv := quad_partner_not_mem hG hQ hp2 hq2 h2
  refine ⟨hu, hv, fun hEq ↦ ?_⟩
  have hua : G.Adj a u := by rcases h1_a with rfl | rfl <;>
    [exact (hG.uniqueTrianglePartner_spec h1).1.1; exact (hG.uniqueTrianglePartner_spec h1).1.2]
  have hvc : G.Adj c v := by rcases h2_c with rfl | rfl <;>
    [exact (hG.uniqueTrianglePartner_spec h2).1.1; exact (hG.uniqueTrianglePartner_spec h2).1.2]
  rcases quad_diag_commonNeighbors hG hba hbc hda hdc hac hbd hnac hua (hEq ▸ hvc) with
    rfl | rfl <;> [exact hu hb; exact hu hd]

private lemma tri_ext_partners {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {T : Finset V} (hT : isTriSub G T)
    {a b c d : V} (ha : a ∈ T) (hb : b ∈ T.erase a) (hc : c ∈ T.erase a) (hbc : b ≠ c)
    (had : G.Adj a d) (hdT : d ∉ T) :
    ∃ x y : V, x ∉ T ∧ y ∉ T ∧ x ≠ y ∧ x ≠ d ∧ y ≠ d ∧ G.Adj b x ∧ G.Adj d x ∧ G.Adj c y ∧
      G.Adj d y ∧ (∀ w, G.Adj w b → G.Adj w d → w ≠ a → w = x) ∧
      (∀ w, G.Adj w c → G.Adj w d → w ≠ a → w = y) ∧ ((T.erase a).image fun z ↦
        if h : z ≠ d ∧ ¬ G.Adj z d ∧ a ∈ G.commonNeighbors z d
        then hG.uniqueQuadPartner h.1 h.2.1 h.2.2 else a) = {x, y} := by
  have hc3 := (isTriSub_iff_all_adj.mp hT).1; have hT_adj := (isTriSub_iff_all_adj.mp hT).2
  have hb' := Finset.mem_erase.mp hb; have hc' := Finset.mem_erase.mp hc
  have hnb := tri_ext_nonadj hG hT ha hb'.2 hc'.2 hb'.1 hc'.1 hbc had hdT
  have hbd_ne : b ≠ d := fun h ↦ hdT (h ▸ hb'.2)
  have hcd_ne : c ≠ d := fun h ↦ hdT (h ▸ hc'.2)
  have hca_b : a ∈ G.commonNeighbors b d := ⟨(hT_adj a ha b hb'.2 hb'.1.symm).symm, had.symm⟩
  have hca_c : a ∈ G.commonNeighbors c d := ⟨(hT_adj a ha c hc'.2 hc'.1.symm).symm, had.symm⟩
  let x := hG.uniqueQuadPartner hbd_ne hnb.1 hca_b
  let y := hG.uniqueQuadPartner hcd_ne hnb.2 hca_c
  have hx_sp := hG.uniqueQuadPartner_spec hbd_ne hnb.1 hca_b
  have hy_sp := hG.uniqueQuadPartner_spec hcd_ne hnb.2 hca_c
  have hTe : T.erase a = {b, c} := eq_pair_of_card_two
    (by rw [Finset.card_erase_of_mem ha, hc3]) hbc hb hc
  have hnot_T : ∀ {u v w : V}, T.erase a = {u, v} → ¬ G.Adj v d → G.Adj u w → G.Adj d w →
      w ≠ a → w ∉ T := by
    intro u v w huv hnv huw hdw hwa hwT
    have hmem : w = u ∨ w = v := by
      rw [← mem_pair_iff, ← huv]; exact Finset.mem_erase.mpr ⟨hwa, hwT⟩
    rcases hmem with rfl | rfl
    · exact G.irrefl huw
    · exact hnv hdw.symm
  have hx_not : x ∉ T := hnot_T hTe hnb.2 hx_sp.1.1 hx_sp.1.2 hx_sp.2.1
  have hy_not : y ∉ T :=
    hnot_T (hTe.trans (Finset.pair_comm b c)) hnb.1 hy_sp.1.1 hy_sp.1.2 hy_sp.2.1
  have hxy : x ≠ y := fun hEq ↦ by
    have hcy : G.Adj c x := hEq ▸ hy_sp.1.1
    exact hx_sp.2.1 ((hG.uniqueTrianglePartner_eq (hT_adj b hb'.2 c hc'.2 hbc) hx_sp.1.1 hcy).trans
      (hG.uniqueTrianglePartner_eq (hT_adj b hb'.2 c hc'.2 hbc)
        (hT_adj a ha b hb'.2 hb'.1.symm).symm (hT_adj a ha c hc'.2 hc'.1.symm).symm).symm)
  have himg : ((T.erase a).image fun z ↦
      if h : z ≠ d ∧ ¬ G.Adj z d ∧ a ∈ G.commonNeighbors z d
      then hG.uniqueQuadPartner h.1 h.2.1 h.2.2 else a) = {x, y} := by
    rw [hTe]; ext z; simp only [Finset.mem_image, mem_pair_iff]
    exact ⟨by rintro ⟨w, rfl | rfl, rfl⟩ <;> [left; right] <;>
        simp [hbd_ne, hnb.1, hca_b, hcd_ne, hnb.2, hca_c, x, y],
      by rintro (rfl | rfl) <;>
        [exact ⟨b, Or.inl rfl, by simp [hbd_ne, hnb.1, hca_b, x]⟩;
         exact ⟨c, Or.inr rfl, by simp [hcd_ne, hnb.2, hca_c, y]⟩]⟩
  exact ⟨x, y, hx_not, hy_not, hxy, hx_sp.1.2.ne.symm, hy_sp.1.2.ne.symm,
    hx_sp.1.1, hx_sp.1.2, hy_sp.1.1, hy_sp.1.2,
    fun w hwb hwd hwa ↦ (hx_sp.2.2 w ⟨hwb.symm, hwd.symm⟩).resolve_left hwa,
    fun w hwc hwd hwa ↦ (hy_sp.2.2 w ⟨hwc.symm, hwd.symm⟩).resolve_left hwa, himg⟩

/-- Double-counting fiber identity over `biUnion` families indexed by `m`-subsets. -/
theorem sum_biUnion_fiber_eq {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (m : ℕ) (P : Finset V → Prop) [DecidablePred P]
    (B : Finset V → Finset V → Finset β) (B₀ : Finset V → Finset β)
    (supp : Finset V × β → Finset V)
    (h1 : ∀ S ∈ (Finset.univ : Finset V).powersetCard 6,
      ∀ a ∈ (S.powersetCard m).filter P, ∀ b ∈ B S a, b ∈ B₀ a ∧ supp (a, b) = S)
    (h2 : ∀ a ∈ ((Finset.univ : Finset V).powersetCard m).filter P, ∀ b ∈ B₀ a,
      supp (a, b) ∈ (Finset.univ : Finset V).powersetCard 6 ∧ a ⊆ supp (a, b) ∧
        b ∈ B (supp (a, b)) a) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
      (((S.powersetCard m).filter P).biUnion fun a ↦ (B S a).image fun b ↦ (a, b)).card =
      ((((Finset.univ : Finset V).powersetCard m).filter P).biUnion
        fun a ↦ (B₀ a).image fun b ↦ (a, b)).card :=
  sum_card_fiber_eq _ _ supp
    (fun S hS x hx ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_image] at hx ⊢
      obtain ⟨a, ⟨⟨haS, ham⟩, haP⟩, b, hb, rfl⟩ := hx
      have h := h1 S hS a (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨haS, ham⟩, haP⟩) b hb
      exact ⟨⟨a, ⟨⟨Finset.subset_univ _, ham⟩, haP⟩, b, h.1, rfl⟩, h.2⟩)
    (fun x hx ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_image] at hx ⊢
      obtain ⟨a, ⟨⟨_, ham⟩, haP⟩, b, hb, rfl⟩ := hx
      obtain ⟨hS, haS, hbS⟩ := h2 a
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ham⟩, haP⟩) b hb
      exact ⟨Finset.mem_powersetCard.mp hS, a, ⟨⟨haS, ham⟩, haP⟩, b, hbS, rfl⟩)

end Helpers
/-! ### 3. The Seven Double-Counting Relations -/

section Prop5Relations

/-- Double-counting identity for `fig6Count G 1` on regular graphs satisfying
`IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.fig6Count_one_real {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (fig6Count G 1 : ℝ) = (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let Q4 := (Finset.univ : Finset V).powersetCard 4 |>.filter (isQuadSub G)
  let T0 := Q4.biUnion fun Q ↦ Q.image fun b ↦ (Q, b)
  let supp0 : Finset V × V → Finset V := fun p ↦ p.1 ∪ ((p.1.filter fun x ↦ G.Adj p.2 x).image
    fun x ↦ if h : G.Adj p.2 x then hG.uniqueTrianglePartner h else p.2)
  have himg_eq : ∀ {Q : Finset V} {b a c u v : V} (hba : G.Adj b a) (hbc : G.Adj b c),
      Q.filter (G.Adj b ·) = {a, c} → hG.uniqueTrianglePartner hba = u →
      hG.uniqueTrianglePartner hbc = v → ((Q.filter fun x ↦ G.Adj b x).image fun x ↦
        if h : G.Adj b x then hG.uniqueTrianglePartner h else b) = {u, v} := by
    intro Q b a c u v hba hbc hnb hu hv
    rw [hnb]; ext x; simp only [Finset.mem_image, mem_pair_iff]
    exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩ <;> simp [hba, hbc, hu, hv], by rintro (rfl | rfl) <;>
      [exact ⟨_, Or.inl rfl, by simp [hba, hu]⟩; exact ⟨_, Or.inr rfl, by simp [hbc, hv]⟩]⟩
  have hrel0 : localRelCount 0 G = T0.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    refine sum_biUnion_fiber_eq 4 (isQuadSub G) _ (fun Q ↦ Q) supp0
      (fun S hS Q hQ b hb ↦ ?_) fun Q hQ b hbQ ↦ ?_
    · rw [Finset.mem_powersetCard] at hS; have hQf := Finset.mem_filter.mp hQ
      obtain ⟨hQS, hc4⟩ := Finset.mem_powersetCard.mp hQf.1
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hb
      obtain ⟨hbQ, a, ha, c, hc, hac, u, hu, v, hv, huv, hua, hub, hvb, hvc⟩ := hb
      have hnb :=
        filter_adj_eq_pair ((isQuadSub_iff_deg_two.mp hQf.2).2 b hbQ) ha.1 hc.1 hac ha.2 hc.2
      refine ⟨hbQ, ?_⟩; dsimp only [supp0]
      rw [himg_eq ha.2 hc.2 hnb (hG.uniqueTrianglePartner_eq ha.2 hub.symm hua.symm).symm
        (hG.uniqueTrianglePartner_eq hc.2 hvb.symm hvc.symm).symm]
      exact union_pair_eq_of_subset hS.2 hc4 hQS hu.1 hu.2 hv.1 hv.2 huv
    · have hQf := Finset.mem_filter.mp hQ; have hc4 := (Finset.mem_powersetCard.mp hQf.1).2
      obtain ⟨a, c, d, ha, hc, hd, _, hac, _, _, hbd, _, _, hnb,
        hba, hbc, hda, hdc, hnac, _⟩ := quad_structure hQf.2 hbQ
      let u := hG.uniqueTrianglePartner hba; let v := hG.uniqueTrianglePartner hbc
      have hu_sp := hG.uniqueTrianglePartner_spec hba
      have hv_sp := hG.uniqueTrianglePartner_spec hbc
      obtain ⟨hu_not, hv_not, huv⟩ := quad_opp_partners hG hQf.2 hbQ hd hac hbd hnac
        hba hbc hda hdc hbQ ha hbQ hc hba hbc (Or.inr rfl) (Or.inr rfl)
      have hsupp : supp0 (Q, b) = Q ∪ {u, v} := by dsimp [supp0]; rw [himg_eq hba hbc hnb rfl rfl]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hsupp ▸ card_union_pair_of_notMem hc4 hu_not hv_not huv⟩,
        hsupp ▸ Finset.subset_union_left, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨hbQ, a, ⟨ha, hba⟩, c, ⟨hc, hbc⟩, hac, u, ⟨hsupp ▸ Finset.mem_union_right _
        (by simp), hu_not⟩, v, ⟨hsupp ▸ Finset.mem_union_right _ (by simp), hv_not⟩,
        huv, hu_sp.1.2.symm, hu_sp.1.1.symm, hv_sp.1.1.symm, hv_sp.1.2.symm⟩
  have hT0 : T0.card = 4 * polyCount G 4 := by
    rw [card_biUnion_fst Q4 (fun Q ↦ Q) fun Q hQ ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2,
      mul_comm, polyCount_four_eq_card_filter]
  have hlc : localRelCount 0 G = fig6Count G 1 := by
    rw [localRelCount_eq_relCountB hG.isUpperTriQuad 0]; simp [relCountB_eval, Fin.sum_univ_succ]
  have hreal : (fig6Count G 1 : ℝ) = 4 * (polyCount G 4 : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel0, hT0] : fig6Count G 1 = 4 * polyCount G 4)
  rw [hreal, hG.polyCount_four_real hreg]; ring

/-- Double-counting identity for `fig6Count G 3 + fig6Count G 7` on regular graphs satisfying
`IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.fig6Count_three_add_seven_real {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (fig6Count G 3 : ℝ) + (fig6Count G 7 : ℝ) =
      (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 4) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let P5 := (Finset.univ : Finset V).powersetCard 5 |>.filter (isPentSub G)
  let edgeFilter (P : Finset V) : Finset (Sym2 V) :=
    P.sym2.filter fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → G.Adj a b
  let T1 := P5.biUnion fun P ↦ (edgeFilter P).image fun e ↦ (P, e)
  let supp1 : Finset V × Sym2 V → Finset V := fun p ↦
    match sym2PartnerOpt hG p.2 with | some z => insert z p.1 | none => p.1
  have hrel1 : localRelCount 1 G = T1.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    refine sum_biUnion_fiber_eq 5 (isPentSub G) _ edgeFilter supp1
      (fun S hS P hP e he ↦ ?_) fun P hP e heP ↦ ?_
    · rw [Finset.mem_powersetCard] at hS; simp only [Finset.mem_filter] at he
      obtain ⟨heP, hnd, hspec⟩ := he
      obtain ⟨hPS, hc5⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1
      refine ⟨Finset.mem_filter.mpr ⟨heP, hnd, fun a b hab ↦ (hspec a b hab).1⟩, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨hab, z, hzSP, hza, hzb⟩ := hspec a b rfl; dsimp only [supp1]
      rw [sym2PartnerOpt_mk hG hab, ← hG.uniqueTrianglePartner_eq hab hza.symm hzb.symm]
      rw [Finset.mem_sdiff] at hzSP
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hzSP.1, hPS⟩)
        (by rw [Finset.card_insert_of_notMem hzSP.2, hc5, hS.2])
    · have hPf := Finset.mem_filter.mp hP; have hc5 := (Finset.mem_powersetCard.mp hPf.1).2
      simp only [edgeFilter, Finset.mem_filter] at heP; obtain ⟨he'P, hnd, hadj⟩ := heP
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := hadj a b rfl
      have haP := Finset.mem_sym2_iff.mp he'P a (Sym2.mem_mk_left a b)
      have hbP := Finset.mem_sym2_iff.mp he'P b (Sym2.mem_mk_right a b)
      let z := hG.uniqueTrianglePartner hab; have hz_sp := hG.uniqueTrianglePartner_spec hab
      have hz_not : z ∉ P := fun hzP ↦ deg_two_five_no_tri hc5
        (isPentSub_iff_deg_two.mp hPf.2).2 haP hbP hzP hab hz_sp.1.1 hz_sp.1.2
      have hsupp : supp1 (P, s(a, b)) = insert z P := by
        dsimp [supp1]; rw [sym2PartnerOpt_mk hG hab]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [hsupp, Finset.card_insert_of_notMem hz_not, hc5]⟩,
        hsupp ▸ Finset.subset_insert z P, ?_⟩
      simp only [Finset.mem_filter]; refine ⟨he'P, hnd, fun x y hxy ↦ ?_⟩
      have hzm : z ∈ insert z P \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hz_not⟩
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact ⟨hab, z, hsupp ▸ hzm, hz_sp.1.1.symm, hz_sp.1.2.symm⟩;
         exact ⟨hab.symm, z, hsupp ▸ hzm, hz_sp.1.2.symm, hz_sp.1.1.symm⟩]
  have hT1 : T1.card = 5 * polyCount G 5 := by
    rw [card_biUnion_fst P5 edgeFilter (c := 5) fun P hP ↦ ?_, mul_comm,
      polyCount_five_eq_card_filter]
    obtain ⟨hc5, hdeg⟩ := isPentSub_iff_deg_two.mp (Finset.mem_filter.mp hP).2
    let H := G.induce (P : Set V)
    have hdegH : ∀ x : (P : Set V), H.degree x = 2 := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdeg x.1 x.2]
      exact Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (H.mem_neighborFinset x y).mp hy⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ by
          rw [Finset.mem_filter] at hv; exact ⟨⟨v, hv.1⟩, (H.mem_neighborFinset _ _).mpr hv.2, rfl⟩
    have hH5 : H.edgeFinset.card = 5 := by
      have hs := H.sum_degrees_eq_twice_card_edges
      simp only [hdegH, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
      have hcardP : Fintype.card (P : Set V) = 5 := by simpa using hc5
      rw [hcardP] at hs; omega
    rw [← hH5]; refine (Finset.card_bij (fun (e : Sym2 (P : Set V)) _ ↦ e.map Subtype.val)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      fun e he ↦ ?_).symm
    · induction e using Sym2.ind with | _ x y =>
      rw [H.mem_edgeFinset] at he; change G.Adj x.1 y.1 at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.coe_prop _,
        Sym2.mk_isDiag_iff.not.mpr he.ne, fun u v huv ↦ by
          rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he; exact he.symm]⟩
    · induction e using Sym2.ind with | _ a b =>
      simp only [edgeFilter, Finset.mem_filter, Finset.mem_sym2_iff] at he
      exact ⟨s(⟨a, he.1 a (Sym2.mem_mk_left _ _)⟩, ⟨b, he.1 b (Sym2.mem_mk_right _ _)⟩),
        H.mem_edgeFinset.mpr (he.2.2 a b rfl), rfl⟩
  have hlc : localRelCount 1 G = fig6Count G 3 + fig6Count G 7 := by
    rw [localRelCount_eq_relCountB hG.isUpperTriQuad 1]; simp [relCountB_eval, Fin.sum_univ_succ]
  have hreal : (fig6Count G 3 : ℝ) + (fig6Count G 7 : ℝ) = 5 * (polyCount G 5 : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel1, hT1] : fig6Count G 3 + fig6Count G 7 = 5 * polyCount G 5)
  rw [hreal, hG.polyCount_five_real hreg]; ring

/-- Double-counting identity for `6 * fig6Count G 0 + fig6Count G 3` on regular graphs satisfying
`IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.six_mul_fig6Count_zero_add_three_real {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    6 * (fig6Count G 0 : ℝ) + (fig6Count G 3 : ℝ) =
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let T3 := (Finset.univ : Finset V).powersetCard 3 |>.filter (isTriSub G)
  let T2 := T3.biUnion fun T ↦ T.biUnion fun a ↦ (G.neighborFinset a \ T).image fun d ↦ (T, a, d)
  let supp2 : Finset V × V × V → Finset V := fun p ↦
    insert p.2.2 (p.1 ∪ ((p.1.erase p.2.1).image fun b ↦
      if h : b ≠ p.2.2 ∧ ¬ G.Adj b p.2.2 ∧ p.2.1 ∈ G.commonNeighbors b p.2.2
      then hG.uniqueQuadPartner h.1 h.2.1 h.2.2 else p.2.1))
  have hrel2 : localRelCount 2 G = T2.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    refine sum_card_fiber_eq _ T2 supp2 (fun S hS m hm ↦ ?_) fun ⟨T, a, d⟩ hmT2 ↦ ?_
    · rw [Finset.mem_powersetCard] at hS
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_powersetCard] at hm
      obtain ⟨T, ⟨⟨hTS, hc3⟩, hT⟩, a, haT, d, ⟨hdST, had, b, hbT, c, hcT, hbc, x, hx, y, hy, hxy,
        hxb, hxd, hyc, hyd⟩, rfl⟩ := hm
      rw [Finset.mem_sdiff] at hdST; rw [Finset.mem_erase, Finset.mem_sdiff] at hx hy
      refine ⟨Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hc3⟩, hT⟩, Finset.mem_biUnion.mpr ⟨a, haT, Finset.mem_image.mpr
          ⟨d, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a d).mpr had, hdST.2⟩, rfl⟩⟩⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hx_u, hy_u, himg⟩ :=
        tri_ext_partners hG hT haT hbT hcT hbc had hdST.2
      dsimp only [supp2]
      rw [himg, ← hx_u x hxb hxd (fun h' ↦ hx.2.2 (h' ▸ haT)),
        ← hy_u y hyc hyd (fun h' ↦ hy.2.2 (h' ▸ haT))]
      have hd_not : d ∉ T ∪ ({x, y} : Finset V) := by
        simp only [Finset.mem_union, mem_pair_iff]
        rintro (h | rfl | rfl) <;> [exact hdST.2 h; exact hx.1 rfl; exact hy.1 rfl]
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by
        rw [Finset.card_insert_of_notMem hd_not,
          Finset.card_union_of_disjoint (disjoint_pair_of_notMem hx.2.2 hy.2.2),
          hc3, Finset.card_pair hxy, hS.2])
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz
      rcases hz with rfl | hzT | rfl | rfl <;>
        first | exact hdST.1 | exact hTS hzT | exact hx.2.1 | exact hy.2.1
    · simp only [T2, T3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_powersetCard, Prod.mk.injEq] at hmT2
      obtain ⟨T', ⟨⟨_, hc3⟩, hT⟩, a', ha', d', hd', rfl, rfl, rfl⟩ := hmT2
      rw [Finset.mem_sdiff, G.mem_neighborFinset] at hd'; obtain ⟨had, hd_not⟩ := hd'
      obtain ⟨b, c, hbc, hTe⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha', hc3])
      have hbT : b ∈ T'.erase a' := hTe ▸ Finset.mem_insert_self b {c}
      have hcT : c ∈ T'.erase a' := hTe ▸ mem_pair_iff.mpr (Or.inr rfl)
      obtain ⟨x, y, hx_not, hy_not, hxy, hxd, hyd, hbx, hdx, hcy, hdy, _, _, himg⟩ :=
        tri_ext_partners hG hT ha' hbT hcT hbc had hd_not
      have hsupp : supp2 (T', a', d') = insert d' (T' ∪ {x, y}) := by dsimp [supp2]; rw [himg]
      have hd_not2 : d' ∉ T' ∪ ({x, y} : Finset V) := by
        simp only [Finset.mem_union, mem_pair_iff]
        rintro (h | rfl | rfl) <;> [exact hd_not h; exact hxd rfl; exact hyd rfl]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [hsupp, Finset.card_insert_of_notMem hd_not2,
          Finset.card_union_of_disjoint (disjoint_pair_of_notMem hx_not hy_not),
          hc3, Finset.card_pair hxy]⟩, ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨T', ⟨⟨hsupp ▸ Finset.subset_union_left.trans (Finset.subset_insert _ _), hc3⟩, hT⟩,
        a', ha', d', ⟨Finset.mem_sdiff.mpr ⟨hsupp ▸ Finset.mem_insert_self _ _, hd_not⟩,
          had, b, hbT, c, hcT, hbc, x, Finset.mem_erase.mpr ⟨hxd, Finset.mem_sdiff.mpr
            ⟨hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp)), hx_not⟩⟩,
          y, Finset.mem_erase.mpr ⟨hyd, Finset.mem_sdiff.mpr
            ⟨hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp)), hy_not⟩⟩,
          hxy, hbx.symm, hdx.symm, hcy.symm, hdy.symm⟩, rfl⟩
  have hT2 : T2.card = 3 * (k - 2) * polyCount G 3 := by
    rw [Finset.card_biUnion fun T₁ _ T₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
      exact hne (Prod.mk.inj hEq).1.symm]
    have heach_T : ∀ T ∈ T3,
        (T.biUnion fun a ↦ (G.neighborFinset a \ T).image fun d ↦ (T, a, d)).card =
          3 * (k - 2) := fun T hT ↦ by
      simp only [T3, Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hT_adj := (isTriSub_iff_all_adj.mp hT.2).2
      rw [Finset.card_biUnion (pairwiseDisjoint_of_key _ _ (fun a d ↦ (T, a, d))
        (fun p ↦ p.2.1) fun _ _ ↦ rfl)]
      have heach_a : ∀ a ∈ T, ((G.neighborFinset a \ T).image fun d ↦ (T, a, d)).card = k - 2 :=
        fun a ha ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
          have hdiff : G.neighborFinset a \ T = G.neighborFinset a \ T.erase a := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h1, fun hz ↦ h2 ⟨h1.ne.symm, hz⟩⟩⟩
          rw [hdiff, card_neighborFinset_sdiff_of_subset hreg fun z hz ↦
              (G.mem_neighborFinset a z).mpr (hT_adj a ha z (Finset.mem_erase.mp hz).2
                (Finset.mem_erase.mp hz).1.symm), Finset.card_erase_of_mem ha, hT.1.2]
      rw [Finset.sum_congr rfl heach_a, Finset.sum_const, hT.1.2, smul_eq_mul]
    rw [Finset.sum_congr rfl heach_T, Finset.sum_const, smul_eq_mul, mul_comm,
      polyCount_three_eq_card_filter]
  have hlc : localRelCount 2 G = 6 * fig6Count G 0 + fig6Count G 3 := by
    rw [localRelCount_eq_relCountB hG.isUpperTriQuad 2]; simp [relCountB_eval, Fin.sum_univ_succ]
  have hr : ((6 * fig6Count G 0 + fig6Count G 3 : ℕ) : ℝ) =
      ((3 * (k - 2) * polyCount G 3 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel2, hT2] :
      6 * fig6Count G 0 + fig6Count G 3 = 3 * (k - 2) * polyCount G 3)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)] at hr; push_cast at hr
  rw [hr, hG.polyCount_three_real hreg]; ring

/-- Double-counting identity for `3 * fig6Count G 0 + fig6Count G 2` on regular graphs satisfying
`IsUniqueTriangleQuad`. -/
theorem IsUniqueTriangleQuad.three_mul_fig6Count_zero_add_two_real {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    3 * (fig6Count G 0 : ℝ) + (fig6Count G 2 : ℝ) =
      (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) := by
  classical
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain ⟨hz, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := small_degree_fig6_zero hG hreg hk4 <;> simp [hz, hn]
  let Q4 := (Finset.univ : Finset V).powersetCard 4 |>.filter (isQuadSub G)
  let oppPred (Q : Finset V) (op : Finset (Sym2 V)) : Prop :=
    ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ op = {s(a, b), s(c, d)}
  let T3 := Q4.biUnion fun Q ↦ ((Q.sym2.powersetCard 2).filter (oppPred Q)).image fun op ↦ (Q, op)
  let supp3 : Finset V × Finset (Sym2 V) → Finset V := fun p ↦
    p.1 ∪ p.2.biUnion fun e ↦ match sym2PartnerOpt hG e with | some w => {w} | none => ∅
  have hbi_eq : ∀ {a b c d u v : V} (h1 : G.Adj a b) (h3 : G.Adj c d),
      hG.uniqueTrianglePartner h1 = u → hG.uniqueTrianglePartner h3 = v →
      ({s(a, b), s(c, d)} : Finset (Sym2 V)).biUnion
        (fun e ↦ match sym2PartnerOpt hG e with | some w => {w} | none => ∅) = {u, v} := by
    intro a b c d u v h1 h3 hu hv; ext z; simp only [Finset.mem_biUnion, mem_pair_iff]
    refine ⟨by rintro ⟨e, rfl | rfl, hz⟩ <;> [rw [sym2PartnerOpt_mk hG h1] at hz;
        rw [sym2PartnerOpt_mk hG h3] at hz] <;> simp only [Finset.mem_singleton] at hz <;>
        [exact Or.inl (hz.trans hu); exact Or.inr (hz.trans hv)], by rintro (rfl | rfl) <;>
      [exact ⟨_, Or.inl rfl, by simp [sym2PartnerOpt_mk hG h1, hu]⟩;
       exact ⟨_, Or.inr rfl, by simp [sym2PartnerOpt_mk hG h3, hv]⟩]⟩
  have hrel3 : localRelCount 3 G = T3.card := by
    rw [localRelCount_def]; simp_rw [localRelSetCard_def]
    refine sum_biUnion_fiber_eq 4 (isQuadSub G) _
      (fun Q ↦ (Q.sym2.powersetCard 2).filter (oppPred Q)) supp3
      (fun S hS Q hQ op hop ↦ ?_) fun Q hQ op hop ↦ ?_
    · rw [Finset.mem_powersetCard] at hS; have hQf := Finset.mem_filter.mp hQ
      obtain ⟨hQS, hc4⟩ := Finset.mem_powersetCard.mp hQf.1
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_sdiff] at hop
      obtain ⟨_, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
        h1, h2, h3, h4, rfl, u, hu, v, hv, huv, hua, hub, hvc, hvd⟩ := hop
      have hQ_sub : ({s(a, b), s(c, d)} : Finset (Sym2 V)) ⊆ Q.sym2 := fun e he ↦ by
        rcases mem_pair_iff.mp he with rfl | rfl <;> rw [Finset.mem_sym2_iff] <;>
          (intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hQ_sub, Finset.card_pair (by simp [hac, had])⟩, a, ha, b, hb, c, hc, d, hd,
        hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩, ?_⟩; dsimp only [supp3]
      rw [hbi_eq h1 h3 (hG.uniqueTrianglePartner_eq h1 hua.symm hub.symm).symm
        (hG.uniqueTrianglePartner_eq h3 hvc.symm hvd.symm).symm]
      exact union_pair_eq_of_subset hS.2 hc4 hQS hu.1 hu.2 hv.1 hv.2 huv
    · have hQf := Finset.mem_filter.mp hQ; have hc4 := (Finset.mem_powersetCard.mp hQf.1).2
      simp only [oppPred, Finset.mem_filter, Finset.mem_powersetCard] at hop
      obtain ⟨⟨hop_sub, hop_c⟩, a, ha, b, hb, c, hc, d, hd,
        hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, rfl⟩ := hop
      have hnb_a :=
        filter_adj_eq_pair ((isQuadSub_iff_deg_two.mp hQf.2).2 a ha) hb hd hbd h1 h4.symm
      have hnac : ¬ G.Adj a c := fun h ↦
        absurd (hnb_a ▸ Finset.mem_filter.mpr ⟨hc, h⟩) (by simp [hbc.symm, hcd])
      let u := hG.uniqueTrianglePartner h1; let v := hG.uniqueTrianglePartner h3
      have hu_sp := hG.uniqueTrianglePartner_spec h1; have hv_sp := hG.uniqueTrianglePartner_spec h3
      obtain ⟨hu_not, hv_not, huv⟩ := quad_opp_partners hG hQf.2 hb hd hac hbd hnac
        h1.symm h2 h4 h3.symm ha hb hc hd h1 h3 (Or.inl rfl) (Or.inl rfl)
      have hsupp : supp3 (Q, {s(a, b), s(c, d)}) = Q ∪ {u, v} := by
        dsimp [supp3]; rw [hbi_eq h1 h3 rfl rfl]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hsupp ▸ card_union_pair_of_notMem hc4 hu_not hv_not huv⟩,
        hsupp ▸ Finset.subset_union_left, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_sdiff]
      exact ⟨⟨hop_sub, hop_c⟩, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
        h1, h2, h3, h4, rfl, u, ⟨hsupp ▸ Finset.mem_union_right _ (by simp), hu_not⟩,
        v, ⟨hsupp ▸ Finset.mem_union_right _ (by simp), hv_not⟩,
        huv, hu_sp.1.1.symm, hu_sp.1.2.symm, hv_sp.1.1.symm, hv_sp.1.2.symm⟩
  have hT3 : T3.card = 2 * polyCount G 4 := by
    rw [card_biUnion_fst Q4 (fun Q ↦ (Q.sym2.powersetCard 2).filter (oppPred Q)) fun Q hQ ↦ ?_,
      mul_comm, polyCount_four_eq_card_filter]
    have hQ' := (Finset.mem_filter.mp hQ).2
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [(isQuadSub_iff_deg_two.mp hQ').1]; decide : 0 < Q.card)
    obtain ⟨a, c, d, ha, hc, hd, hab, hac, had, hbc, hbd, hcd, hQ_eq, _,
      hba, hbc_adj, hda, hdc, hnac, hnbd⟩ := quad_structure hQ' hb
    let op₁ : Finset (Sym2 V) := {s(a, b), s(c, d)}
    let op₂ : Finset (Sym2 V) := {s(b, c), s(d, a)}
    have hop_ne : op₁ ≠ op₂ := fun h ↦ by
      have hs : s(a, b) ∈ op₂ := h ▸ Finset.mem_insert_self _ _
      simp only [op₂, mem_pair_iff, Sym2.eq_iff] at hs
      rcases hs with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨h1, _⟩) <;> contradiction
    have hsym : ∀ {x y : V}, x ∈ Q → y ∈ Q → s(x, y) ∈ Q.sym2 := fun hx hy ↦
      Finset.mem_sym2_iff.mpr fun _ hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hfilt_eq : (Q.sym2.powersetCard 2).filter (oppPred Q) = {op₁, op₂} := by
      ext op; simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_pair_iff]; constructor
      · rintro ⟨_, a', ha', b', hb', c', hc', d', hd', _, _, _, _, _, _, h1, _, h3, _, rfl⟩
        have hde : ∀ x, x ∈ s(a', b') → x ∈ s(c', d') → False := fun x h1' h2' ↦ by
          rcases Sym2.mem_iff.mp h1' with rfl | rfl <;>
            rcases Sym2.mem_iff.mp h2' with h | h <;> contradiction
        rcases quad_adj_mem hQ_eq hnac hnbd ha' hb' h1 with hL | hL | hL | hL <;>
          rcases quad_adj_mem hQ_eq hnac hnbd hc' hd' h3 with hR | hR | hR | hR <;> first
          | (exfalso; first
              | (apply hde a <;> first | (rw [hL]; simp; done) | (rw [hR]; simp; done))
              | (apply hde b <;> first | (rw [hL]; simp; done) | (rw [hR]; simp; done))
              | (apply hde c <;> first | (rw [hL]; simp; done) | (rw [hR]; simp; done))
              | (apply hde d <;> first | (rw [hL]; simp; done) | (rw [hR]; simp; done)))
          | (rw [hL, hR]; first
              | exact Or.inl rfl | exact Or.inl (Finset.pair_comm _ _)
              | exact Or.inr rfl | exact Or.inr (Finset.pair_comm _ _))
      · rintro (rfl | rfl)
        · refine ⟨⟨fun e he ↦ ?_, Finset.card_pair (by simp [hac, had])⟩, a, ha, b, hb, c, hc,
            d, hd, hab, hac, had, hbc, hbd, hcd, hba.symm, hbc_adj, hdc.symm, hda, rfl⟩
          rcases mem_pair_iff.mp he with rfl | rfl <;> [exact hsym ha hb; exact hsym hc hd]
        · refine ⟨⟨fun e he ↦ ?_, Finset.card_pair (by simp [hbd, hab.symm])⟩, b, hb, c, hc,
            d, hd, a, ha, hbc, hbd, hab.symm, hcd, hac.symm, had.symm,
            hbc_adj, hdc.symm, hda, hba.symm, rfl⟩
          rcases mem_pair_iff.mp he with rfl | rfl <;> [exact hsym hb hc; exact hsym hd ha]
    rw [hfilt_eq, Finset.card_pair hop_ne]
  have hlc : localRelCount 3 G = 3 * fig6Count G 0 + fig6Count G 2 := by
    rw [localRelCount_eq_relCountB hG.isUpperTriQuad 3]; simp [relCountB_eval, Fin.sum_univ_succ]
  have hreal : 3 * (fig6Count G 0 : ℝ) + (fig6Count G 2 : ℝ) = 2 * (polyCount G 4 : ℝ) := by
    exact_mod_cast (by rw [← hlc, hrel3, hT3] :
      3 * fig6Count G 0 + fig6Count G 2 = 2 * polyCount G 4)
  rw [hreal, hG.polyCount_four_real hreg]; ring

end Prop5Relations

end Papers.arxiv_2409_10620
