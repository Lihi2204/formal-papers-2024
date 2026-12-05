module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2408_01479/README.md. -/

public import Papers.arxiv_2408_01479.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ramsey Achievement Games: Small-Order Paths and Four-Vertex Trees

Small-order path achievement (`n = 3, 4, 5`), 4-vertex tree classification (`P_4`, `K_{1, 3}`),
and `a(K_{1, 3}) = 5` for Huang–Kobayashi–Mao–Ning–Wang (`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.achievementNum_pathGraph_three`,
  `Papers.arxiv_2408_01479.not_biasedWeakGraphWins_four_pathGraph_four`,
  `Papers.arxiv_2408_01479.biasedStrongGraphWins_five_pathGraph_four`,
  `Papers.arxiv_2408_01479.achievementNum_pathGraph_four` (`a(P_3) = 3`, `a(P_4) = 5`),
  `Papers.arxiv_2408_01479.biasedStrongGraphWins_five_pathGraph_five`,
  `Papers.arxiv_2408_01479.achievementNum_pathGraph_five` (`a(P_5) = 5`).
- `Papers.arxiv_2408_01479.tree_fin_four_iso_path_or_star`,
  `Papers.arxiv_2408_01479.not_biasedWeakGraphWins_four_starGraph_four`,
  `Papers.arxiv_2408_01479.biasedStrongGraphWins_five_starGraph_four`,
  `Papers.arxiv_2408_01479.starGraph_four_achievementNum`,
  `Papers.arxiv_2408_01479.achievementNum_eq_five_of_isTree_fin_four` (`a(T) = 5` for 4-trees).
- Source: `main.tex`. -/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph

/-! ### 1. Shared Finite-Board and Game-Step Helpers -/

section Helpers

private lemma sdiff_completeEdgeBoard_five_nonempty {A C : Finset (Sym2 (Fin 5))}
    (hCard : A.card + C.card < 10) : (completeEdgeBoard 5 \ (A ∪ C)).Nonempty := by
  rw [← Finset.card_pos]
  have := (by rw [card_completeEdgeBoard]; decide : (completeEdgeBoard 5).card = 10)
  have := Finset.card_union_le A C
  have := Finset.card_sdiff_add_card_inter (completeEdgeBoard 5) (A ∪ C)
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := completeEdgeBoard 5) (s₂ := A ∪ C))
  omega

private lemma sdiff5_ne_two_one (a b c : Sym2 (Fin 5)) :
    (completeEdgeBoard 5 \ (insert a (insert b ∅) ∪ insert c ∅)).Nonempty :=
  sdiff_completeEdgeBoard_five_nonempty (by
    have : (insert a (insert b (∅ : Finset (Sym2 (Fin 5))))).card ≤ 2 := Finset.card_le_two
    have : (insert c (∅ : Finset (Sym2 (Fin 5)))).card = 1 := Finset.card_singleton c
    omega)

private lemma sdiff5_ne_three_two (a b c d e : Sym2 (Fin 5)) :
    (completeEdgeBoard 5 \
      (insert a (insert b (insert c ∅)) ∪ insert d (insert e ∅))).Nonempty :=
  sdiff_completeEdgeBoard_five_nonempty (by
    have := Finset.card_insert_le a (insert b (insert c (∅ : Finset (Sym2 (Fin 5)))))
    have : (insert b (insert c (∅ : Finset (Sym2 (Fin 5))))).card ≤ 2 := Finset.card_le_two
    have : (insert d (insert e (∅ : Finset (Sym2 (Fin 5))))).card ≤ 2 := Finset.card_le_two
    omega)

private lemma biasedStrongWins_now_singleton {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (e : X)
    (he : e ∈ B \ (A ∪ C)) (hWin : insert e A ∈ ℱ) : BiasedStrongWins 1 1 B ℱ A C :=
  BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e, he⟩)])
    (Finset.singleton_nonempty e) (by simpa [Finset.union_singleton] using hWin)

private lemma biasedStrongWins_step_singleton {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (e : X)
    (he : e ∈ B \ (A ∪ C)) (hne : (B \ (insert e A ∪ C)).Nonempty)
    (hSafe : ∀ f ∈ B \ (insert e A ∪ C), insert f C ∉ ℱ)
    (hNext : ∀ f ∈ B \ (insert e A ∪ C), BiasedStrongWins 1 1 B ℱ (insert e A) (insert f C)) :
    BiasedStrongWins 1 1 B ℱ A C := by
  have hne' : (B \ ((A ∪ {e}) ∪ C)).Nonempty := by simpa [Finset.union_singleton] using hne
  refine BiasedStrongWins.step (Finset.singleton_subset_iff.mpr he)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e, he⟩)])
    (Finset.singleton_nonempty e) hne' ?_ ?_ <;>
  · intro Q hQSub hQCard
    obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp
      (by rw [hQCard, min_eq_left (Finset.card_pos.mpr hne')])
    have hf : f ∈ B \ (insert e A ∪ C) := by
      simpa [Finset.union_singleton] using Finset.singleton_subset_iff.mp hQSub
    simpa [Finset.union_singleton] using (by first | exact hSafe f hf | exact hNext f hf)

private lemma biasedStrongGraphWins_five_of_first_zero_one {W : Type*} {H : SimpleGraph W}
    (hSafe : ∀ f₁ : Sym2 (Fin 5), insert f₁ ∅ ∉ graphAchievementFamily 5 H)
    (hNext : ∀ f₁ ∈ completeEdgeBoard 5 \ {s(0, 1)},
      BiasedStrongWins 1 1 (completeEdgeBoard 5) (graphAchievementFamily 5 H)
        (insert s(0, 1) ∅) (insert f₁ ∅)) :
    BiasedStrongGraphWins 1 1 5 H := by
  rw [biasedStrongGraphWins_def, ← completeEdgeBoard_def]
  have he1 : s((0 : Fin 5), 1) ∈ completeEdgeBoard 5 \ (∅ ∪ ∅) := by
    rw [Finset.empty_union, Finset.mem_sdiff, s_mem_completeEdgeBoard_iff]
    exact ⟨by decide, by simp⟩
  refine biasedStrongWins_step_singleton s(0, 1) he1 (sdiff_completeEdgeBoard_five_nonempty
    (by decide)) (fun f₁ _ ↦ hSafe f₁) fun f₁ hf₁ ↦
      hNext f₁ (by simpa [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] using hf₁)

private lemma pathGraph_not_mem_of_card_lt {N m : ℕ} {S : Finset (Sym2 (Fin N))}
    (hCard : S.card < m - 1) : S ∉ graphAchievementFamily N (SimpleGraph.pathGraph m) := by
  intro hS; obtain ⟨f, hadj⟩ := exists_embedding_of_mem_graphAchievementFamily_pathGraph hS
  let eMap : Fin (m - 1) ↪ Sym2 (Fin N) :=
    ⟨fun i ↦ s(f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (Fin.mk.inj (f.injective h1))
      · have := Fin.mk.inj (f.injective h1); have := Fin.mk.inj (f.injective h2); omega⟩
  have hLe : ((Finset.univ : Finset (Fin (m - 1))).map eMap).card ≤ S.card :=
    Finset.card_le_card fun e he ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he; exact hadj i.1 (by omega)
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hLe; omega

private lemma starGraph_four_not_mem_of_card_lt {N : ℕ} {S : Finset (Sym2 (Fin N))}
    (hCard : S.card < 3) : S ∉ graphAchievementFamily N (SimpleGraph.starGraph (0 : Fin 4)) := by
  intro hS; obtain ⟨v, hv⟩ :=
    (mem_graphAchievementFamily_starGraph_succ_iff (N := N) (n := 3)).mp hS
  rw [colorDegree_def] at hv
  have := Finset.card_le_card (Finset.inter_subset_left : S ∩ incidentEdgeFinset N v ⊆ S); omega

private lemma mem_pathGraph_of_list {N m : ℕ} {S : Finset (Sym2 (Fin N))}
    (l : List (Fin N)) (hLen : l.length = m) (hNodup : l.Nodup)
    (hEdges : ∀ i : ℕ, (hi : i + 1 < m) → s(l[i]'(by omega), l[i + 1]'(by omega)) ∈ S) :
    S ∈ graphAchievementFamily N (SimpleGraph.pathGraph m) :=
  copy_pathGraph_of_embedding
    ⟨fun i ↦ l[i.1]'(by omega), fun _ _ hij ↦ Fin.ext (hNodup.getElem_inj_iff.mp hij)⟩ hEdges

private lemma mem_pathGraph4_of_vertices {N : ℕ} {S : Finset (Sym2 (Fin N))}
    (v₀ v₁ v₂ v₃ : Fin N) (hNodup : ([v₀, v₁, v₂, v₃] : List (Fin N)).Nodup)
    (hEdges : s(v₀, v₁) ∈ S ∧ s(v₁, v₂) ∈ S ∧ s(v₂, v₃) ∈ S) :
    S ∈ graphAchievementFamily N (SimpleGraph.pathGraph 4) :=
  mem_pathGraph_of_list [v₀, v₁, v₂, v₃] rfl hNodup fun i _ ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [hEdges.1, hEdges.2.1, hEdges.2.2]

private lemma mem_pathGraph5_of_vertices {N : ℕ} {S : Finset (Sym2 (Fin N))}
    (v₀ v₁ v₂ v₃ v₄ : Fin N) (hNodup : ([v₀, v₁, v₂, v₃, v₄] : List (Fin N)).Nodup)
    (hEdges : s(v₀, v₁) ∈ S ∧ s(v₁, v₂) ∈ S ∧ s(v₂, v₃) ∈ S ∧ s(v₃, v₄) ∈ S) :
    S ∈ graphAchievementFamily N (SimpleGraph.pathGraph 5) :=
  mem_pathGraph_of_list [v₀, v₁, v₂, v₃, v₄] rfl hNodup fun i _ ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    exacts [hEdges.1, hEdges.2.1, hEdges.2.2.1, hEdges.2.2.2]

private lemma sym2_eq_of_mem_of_mem {α : Type*} {c d : α} {e : Sym2 α}
    (hcd : c ≠ d) (hc : c ∈ e) (hd : d ∈ e) : e = s(c, d) := by
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at hc hd; rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  exacts [absurd rfl hcd, rfl, Sym2.eq_swap, absurd rfl hcd]

private lemma sym2_ne_of_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1; exact had h1]

private lemma sym2_pair_ne_right {α : Type*} {a b c : α} (hbc : b ≠ c) : s(a, b) ≠ s(a, c) :=
  fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨rfl, rfl⟩; exacts [hbc h2, hbc rfl]

private lemma ne_of_two_eq_three {α : Type*} {x y z a b : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : z ≠ a ∧ z ≠ b := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [absurd rfl hxy, ⟨hxz.symm, hyz.symm⟩, ⟨hyz.symm, hxz.symm⟩, absurd rfl hxy]

private lemma achievementNum_eq_five_of_wins_of_not_four {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hCard : Fintype.card W = 4) (hWin5 : BiasedStrongGraphWins 1 1 5 H)
    (hLose4 : ¬ BiasedWeakGraphWins 1 1 4 H) : achievementNum H = 5 := by
  rw [achievementNum_def, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, biasedAchievementNum_eq_coe_iff]
  refine ⟨by decide, hWin5, fun m hm _ hWin ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hLt | rfl
  · exact not_biasedWeakGraphWins_of_lt_card H (hCard ▸ hLt) hWin.to_biasedWeakGraphWins
  · exact hLose4 hWin.to_biasedWeakGraphWins

end Helpers

/-! ### 2. Small-Order Paths `n = 3` and `n = 4` -/

section PathThreeAndFour

/-- **Path achievement (`n = 3`)**: the strong achievement number of `P_3` equals `3`. -/
theorem achievementNum_pathGraph_three : achievementNum (SimpleGraph.pathGraph 3) = 3 :=
  Combinatorics.achievementNum_pathGraph_three

private def oppEdgeFin4 (e : Sym2 (Fin 4)) : Sym2 (Fin 4) :=
  if e = s(0, 1) then s(2, 3) else if e = s(2, 3) then s(0, 1)
  else if e = s(0, 2) then s(1, 3) else if e = s(1, 3) then s(0, 2)
  else if e = s(0, 3) then s(1, 2) else if e = s(1, 2) then s(0, 3) else e

private lemma oppEdgeFin4_involutive (e : Sym2 (Fin 4)) : oppEdgeFin4 (oppEdgeFin4 e) = e := by
  induction e using Sym2.ind with | _ a b => revert a b; decide

private lemma oppEdgeFin4_mem_board {e : Sym2 (Fin 4)} (he : e ∈ completeEdgeBoard 4) :
    oppEdgeFin4 e ∈ completeEdgeBoard 4 := by
  rw [mem_completeEdgeBoard_iff] at he ⊢
  induction e using Sym2.ind with | _ a b => revert a b; decide

private lemma oppEdgeFin4_ne {e : Sym2 (Fin 4)} (he : e ∈ completeEdgeBoard 4) :
    oppEdgeFin4 e ≠ e := by
  rw [mem_completeEdgeBoard_iff] at he
  induction e using Sym2.ind with | _ a b => revert a b; decide

private lemma mem_oppEdgeFin4_iff {e : Sym2 (Fin 4)} (he : e ∈ completeEdgeBoard 4)
    (x : Fin 4) : x ∈ oppEdgeFin4 e ↔ x ∉ e := by
  rw [mem_completeEdgeBoard_iff] at he
  induction e using Sym2.ind with | _ a b => revert a b x; decide

private lemma pathGraph4_not_mem_of_disjoint_opp {S : Finset (Sym2 (Fin 4))}
    (hSub : S ⊆ completeEdgeBoard 4) (hOpp : ∀ e ∈ S, oppEdgeFin4 e ∉ S) :
    S ∉ graphAchievementFamily 4 (SimpleGraph.pathGraph 4) := by
  intro hS; obtain ⟨f, hadj⟩ := exists_embedding_of_mem_graphAchievementFamily_pathGraph hS
  have he01 : s(f 0, f 1) ∈ S := hadj 0 (by decide)
  have hnot : ∀ k : Fin 4, k = 2 ∨ k = 3 → f k ∉ s(f 0, f 1) := fun k hk ↦ by
    simp only [Sym2.mem_iff, not_or]
    rcases hk with rfl | rfl <;> exact ⟨f.injective.ne (by decide), f.injective.ne (by decide)⟩
  exact hOpp _ he01 ((sym2_eq_of_mem_of_mem (f.injective.ne (by decide))
    ((mem_oppEdgeFin4_iff (hSub he01) _).mpr (hnot 2 (Or.inl rfl)))
    ((mem_oppEdgeFin4_iff (hSub he01) _).mpr (hnot 3 (Or.inr rfl)))) ▸ hadj 2 (by decide))

/-- **Weak lower bound for `P_4`**: Maker cannot force a weak `P_4` achievement win on `K_4`. -/
theorem not_biasedWeakGraphWins_four_pathGraph_four :
    ¬ BiasedWeakGraphWins 1 1 4 (SimpleGraph.pathGraph 4) := by
  classical
  rw [biasedWeakGraphWins_def, ← completeEdgeBoard_def]
  let Inv : Finset (Sym2 (Fin 4)) → Finset (Sym2 (Fin 4)) → Prop := fun A C ↦
    A ⊆ completeEdgeBoard 4 ∧ C ⊆ completeEdgeBoard 4 ∧ Disjoint A C ∧ C = A.image oppEdgeFin4
  refine not_biasedWeakWins_of_invariant Inv
    ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _, by simp⟩
    (fun A C ⟨hAB, _, hDisj, hEq⟩ ↦ pathGraph4_not_mem_of_disjoint_opp hAB fun e heA heOpp ↦
      Finset.disjoint_left.mp hDisj heOpp (hEq ▸ Finset.mem_image_of_mem oppEdgeFin4 heA)) ?_
  intro A C ⟨hAB, hCB, hDisj, hEq⟩ P hPSub hPCard hPne
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp
    (by rw [hPCard, min_eq_left (Finset.card_pos.mpr (hPne.mono hPSub))])
  obtain ⟨heB, heAC⟩ := Finset.mem_sdiff.mp (Finset.singleton_subset_iff.mp hPSub)
  obtain ⟨heA, heC⟩ := by simpa only [Finset.mem_union, not_or] using heAC
  have hfB := oppEdgeFin4_mem_board heB; have hfNe := oppEdgeFin4_ne heB
  have hfNotA : oppEdgeFin4 e ∉ A := fun hMem ↦
    heC (hEq ▸ Finset.mem_image.mpr ⟨oppEdgeFin4 e, hMem, oppEdgeFin4_involutive e⟩)
  have hfNotC : oppEdgeFin4 e ∉ C := fun hMem ↦ by
    obtain ⟨a, ha, haEq⟩ := Finset.mem_image.mp (hEq ▸ hMem)
    exact heA ((by simpa [oppEdgeFin4_involutive] using congrArg oppEdgeFin4 haEq : a = e) ▸ ha)
  have hDisjE : ∀ x ∈ A ∪ {e}, oppEdgeFin4 x ∉ A ∪ {e} := by
    simp only [Finset.mem_union, Finset.mem_singleton]
    rintro x (hxA | rfl) (h1 | h2)
    exacts [Finset.disjoint_left.mp hDisj h1 (hEq ▸ Finset.mem_image_of_mem oppEdgeFin4 hxA),
      heC (hEq ▸ Finset.mem_image.mpr ⟨x, hxA, h2⟩), hfNotA h1, hfNe h2]
  refine ⟨pathGraph4_not_mem_of_disjoint_opp (Finset.union_subset hAB
    (Finset.singleton_subset_iff.mpr heB)) hDisjE, fun hneRem ↦ ⟨{oppEdgeFin4 e},
    Finset.singleton_subset_iff.mpr (by simp [hfB, hfNotA, hfNe, hfNotC]),
    by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr hneRem)],
    Finset.union_subset hAB (Finset.singleton_subset_iff.mpr heB),
    Finset.union_subset hCB (Finset.singleton_subset_iff.mpr hfB),
    by simp [hDisj, heC, hfNotA, hfNe], by rw [Finset.image_union, Finset.image_singleton, hEq]⟩⟩

private lemma pathGraph4_pick_pair {f₁ : Sym2 (Fin 5)}
    (hf₁ : f₁ ∈ completeEdgeBoard 5 \ {s(0, 1)}) :
    ∃ a b : Fin 5, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      a ≠ b ∧ s(a, b) ≠ f₁ ∧ s(0, a) ≠ f₁ ∧ s(0, b) ≠ f₁ := by
  rw [Finset.mem_sdiff, mem_completeEdgeBoard_iff, Finset.mem_singleton] at hf₁
  induction f₁ using Sym2.ind with | _ x y =>
  have h : ∀ x y : Fin 5, ¬ (s(x, y) : Sym2 (Fin 5)).IsDiag → s(x, y) ≠ s(0, 1) →
      let p : Fin 5 × Fin 5 := if s(x, y) = s(0, 3) then (2, 4)
        else if s(x, y) = s(0, 4) ∨ s(x, y) = s(3, 4) then (2, 3) else (3, 4)
      p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2 ∧
        s(p.1, p.2) ≠ s(x, y) ∧ s(0, p.1) ≠ s(x, y) ∧ s(0, p.2) ≠ s(x, y) := by decide
  have hp := h x y hf₁.1 hf₁.2
  exact ⟨_, _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-- **Upper bound for `P_4`**: Alice forces a strong `P_4` achievement win on `K_5`. -/
theorem biasedStrongGraphWins_five_pathGraph_four :
    BiasedStrongGraphWins 1 1 5 (SimpleGraph.pathGraph 4) := by
  refine biasedStrongGraphWins_five_of_first_zero_one
    (fun f₁ ↦ pathGraph_not_mem_of_card_lt (by simp)) fun f₁ hf₁ ↦ ?_
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hab, h1, h2, h3⟩ := pathGraph4_pick_pair hf₁
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have ha0' := ha0.symm; have hb0' := hb0.symm; have hab' := hab.symm
  have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
  refine biasedStrongWins_step_singleton s(a, b) (by simp [*])
    (sdiff5_ne_two_one s(a, b) s(0, 1) f₁)
    (fun f₂ _ ↦ pathGraph_not_mem_of_card_lt (Finset.card_le_two.trans_lt (by decide)))
    fun f₂ _ ↦ ?_
  by_cases hCase : f₂ = s(0, a)
  · exact biasedStrongWins_now_singleton s(0, b) (by simp [*]) (mem_pathGraph4_of_vertices 1 0 b a
      (by simp [h01.symm, hb1.symm, ha1.symm, hb0', ha0', hab']) (by simp [Sym2.eq_swap]))
  · have hCase' := Ne.symm hCase
    exact biasedStrongWins_now_singleton s(0, a) (by simp [*]) (mem_pathGraph4_of_vertices 1 0 a b
      (by simp [h01.symm, ha1.symm, hb1.symm, ha0', hb0', hab]) (by simp [Sym2.eq_swap]))

/-- **Path achievement (`n = 4`)**: the strong achievement number of `P_4` equals `5`. -/
theorem achievementNum_pathGraph_four : achievementNum (SimpleGraph.pathGraph 4) = 5 :=
  achievementNum_eq_five_of_wins_of_not_four (Fintype.card_fin 4)
    biasedStrongGraphWins_five_pathGraph_four not_biasedWeakGraphWins_four_pathGraph_four

end PathThreeAndFour

/-! ### 3. Small-Order Path `n = 5` -/

section PathFive

private lemma unpack_nodup_01 {u v w : Fin 5}
    (h : ([0, 1, u, v, w] : List (Fin 5)).Nodup) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ 0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ w ∧ 1 ≠ u ∧ 1 ≠ v ∧ 1 ≠ w := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2,
    h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩

private lemma pathGraph5_classify_f1 {f₁ : Sym2 (Fin 5)}
    (hf₁ : f₁ ∈ completeEdgeBoard 5 \ {s(0, 1)}) :
    (∃ u v w : Fin 5, ([0, 1, u, v, w] : List (Fin 5)).Nodup ∧ f₁ = s(u, v)) ∨
      (∃ c u v w : Fin 5, (c = 0 ∨ c = 1) ∧
        ([0, 1, u, v, w] : List (Fin 5)).Nodup ∧ f₁ = s(c, u)) := by
  rw [Finset.mem_sdiff, mem_completeEdgeBoard_iff, Finset.mem_singleton] at hf₁
  induction f₁ using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hf₁.1
  have hC : ∀ c d : Fin 5, (c = 0 ∨ c = 1) → c ≠ d → s(c, d) ≠ s(0, 1) →
      let p := if d = 2 then (3, 4) else if d = 3 then (2, 4) else (2, 3)
      ([0, 1, d, p.1, p.2] : List (Fin 5)).Nodup := by decide
  have hI : ∀ c d : Fin 5, c ≠ d → ¬(c = 0 ∨ c = 1) → ¬(d = 0 ∨ d = 1) →
      ([0, 1, c, d, if c ≠ 2 ∧ d ≠ 2 then 2 else if c ≠ 3 ∧ d ≠ 3 then 3 else 4] :
        List (Fin 5)).Nodup := by decide
  by_cases ha : a = 0 ∨ a = 1
  · exact Or.inr ⟨a, b, _, _, ha, hC a b ha hab hf₁.2, rfl⟩
  · by_cases hb : b = 0 ∨ b = 1
    · exact Or.inr ⟨b, a, _, _, hb,
        hC b a hb hab.symm (by rw [Sym2.eq_swap]; exact hf₁.2), Sym2.eq_swap⟩
    · exact Or.inl ⟨a, b, _, hI a b hab ha hb, rfl⟩

private lemma pathGraph5_step_two_finishes {A C : Finset (Sym2 (Fin 5))}
    (e₃ d₀ d₁ : Sym2 (Fin 5)) (he3 : e₃ ∈ completeEdgeBoard 5 \ (A ∪ C))
    (hd0 : d₀ ∈ completeEdgeBoard 5 \ (insert e₃ A ∪ C))
    (hd1 : d₁ ∈ completeEdgeBoard 5 \ (insert e₃ A ∪ C)) (hdNe : d₀ ≠ d₁)
    (hACard : A.card ≤ 2) (hCCard : C.card ≤ 2)
    (hWin0 : insert d₀ (insert e₃ A) ∈ graphAchievementFamily 5 (SimpleGraph.pathGraph 5))
    (hWin1 : insert d₁ (insert e₃ A) ∈ graphAchievementFamily 5 (SimpleGraph.pathGraph 5)) :
    BiasedStrongWins 1 1 (completeEdgeBoard 5)
      (graphAchievementFamily 5 (SimpleGraph.pathGraph 5)) A C := by
  refine biasedStrongWins_step_singleton e₃ he3
    (sdiff_completeEdgeBoard_five_nonempty (by have := Finset.card_insert_le e₃ A; omega))
    (fun f₃ _ ↦ pathGraph_not_mem_of_card_lt (by have := Finset.card_insert_le f₃ C; omega))
    fun f₃ _ ↦ ?_
  by_cases hf : f₃ = d₀
  · refine biasedStrongWins_now_singleton d₁ ?_ hWin1
    simpa [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, hf, hdNe.symm] using hd1
  · refine biasedStrongWins_now_singleton d₀ ?_ hWin0
    simpa [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Ne.symm hf] using hd0

private lemma pathGraph5_orbit_interior {u v w : Fin 5}
    (hNodup : ([0, 1, u, v, w] : List (Fin 5)).Nodup) :
    BiasedStrongWins 1 1 (completeEdgeBoard 5) (graphAchievementFamily 5 (SimpleGraph.pathGraph 5))
      (insert s(0, 1) ∅) (insert s(u, v) ∅) := by
  obtain ⟨huv, huw, hvw, h0u, h0v, h0w, h1u, h1v, h1w⟩ := unpack_nodup_01 hNodup
  have hvu := huv.symm; have hwu := huw.symm; have hwv := hvw.symm; have hu0 := h0u.symm
  have hv0 := h0v.symm; have hw0 := h0w.symm; have hu1 := h1u.symm; have hv1 := h1v.symm
  have hw1 := h1w.symm; have h01 := (by decide : (0 : Fin 5) ≠ 1); have h10 := h01.symm
  refine biasedStrongWins_step_singleton s(v, w) (by simp [*])
    (sdiff5_ne_two_one s(v, w) s(0, 1) s(u, v))
    (fun f₂ _ ↦ pathGraph_not_mem_of_card_lt (Finset.card_le_two.trans_lt (by decide)))
    fun f₂ _ ↦ ?_
  by_cases hCase : f₂ = s(u, w)
  · exact pathGraph5_step_two_finishes s(0, u) s(1, v) s(1, w) (by simp [*]) (by simp [*])
      (by simp [*]) (sym2_pair_ne_right hvw) Finset.card_le_two Finset.card_le_two
      (mem_pathGraph5_of_vertices u 0 1 v w (by simp [*]) (by simp [Sym2.eq_swap]))
      (mem_pathGraph5_of_vertices u 0 1 w v (by simp [*]) (by simp [Sym2.eq_swap]))
  · have hCase' := Ne.symm hCase
    refine biasedStrongWins_step_singleton s(u, w) (by simp [*])
      (sdiff5_ne_three_two s(u, w) s(v, w) s(0, 1) f₂ s(u, v))
      (fun f₃ _ ↦ pathGraph_not_mem_of_card_lt ((Finset.card_insert_le f₃ _).trans_lt
        (Nat.succ_lt_succ (Finset.card_le_two.trans_lt (by decide))))) fun f₃ _ ↦ ?_
    by_cases h0uM : f₂ ≠ s(0, u) ∧ f₃ ≠ s(0, u)
    · exact biasedStrongWins_now_singleton s(0, u) (by simp [*, h0uM.1.symm, h0uM.2.symm])
        (mem_pathGraph5_of_vertices 1 0 u w v (by simp [*]) (by simp [Sym2.eq_swap]))
    · by_cases h0vM : f₂ ≠ s(0, v) ∧ f₃ ≠ s(0, v)
      · exact biasedStrongWins_now_singleton s(0, v) (by simp [*, h0vM.1.symm, h0vM.2.symm])
          (mem_pathGraph5_of_vertices 1 0 v w u (by simp [*]) (by simp [Sym2.eq_swap]))
      · have h1uM := ne_of_two_eq_three (sym2_pair_ne_right huv) (sym2_ne_of_ne_left h01 h0u)
          (sym2_ne_of_ne_left h01 h0u)
          (by tauto : s(0, u) = f₂ ∨ s(0, u) = f₃) (by tauto : s(0, v) = f₂ ∨ s(0, v) = f₃)
        exact biasedStrongWins_now_singleton s(1, u) (by simp [*, h1uM.1, h1uM.2])
          (mem_pathGraph5_of_vertices 0 1 u w v (by simp [*]) (by simp [Sym2.eq_swap]))

private lemma pathGraph5_orbit_cross {c u v w : Fin 5} (hc : c = 0 ∨ c = 1)
    (hNodup : ([0, 1, u, v, w] : List (Fin 5)).Nodup) :
    BiasedStrongWins 1 1 (completeEdgeBoard 5) (graphAchievementFamily 5 (SimpleGraph.pathGraph 5))
      (insert s(0, 1) ∅) (insert s(c, u) ∅) := by
  obtain ⟨huv, huw, hvw, h0u, h0v, h0w, h1u, h1v, h1w⟩ := unpack_nodup_01 hNodup
  have hvu := huv.symm; have hwu := huw.symm; have hwv := hvw.symm; have hu0 := h0u.symm
  have hv0 := h0v.symm; have hw0 := h0w.symm; have hu1 := h1u.symm; have hv1 := h1v.symm
  have hw1 := h1w.symm; have h01 := (by decide : (0 : Fin 5) ≠ 1); have h10 := h01.symm
  obtain ⟨hcu, hcv, hcw⟩ : c ≠ u ∧ c ≠ v ∧ c ≠ w := by
    rcases hc with rfl | rfl; exacts [⟨h0u, h0v, h0w⟩, ⟨h1u, h1v, h1w⟩]
  have huc := hcu.symm; have hvc := hcv.symm; have hwc := hcw.symm
  refine biasedStrongWins_step_singleton s(v, w) (by simp [*])
    (sdiff5_ne_two_one s(v, w) s(0, 1) s(c, u))
    (fun f₂ _ ↦ pathGraph_not_mem_of_card_lt (Finset.card_le_two.trans_lt (by decide)))
    fun f₂ _ ↦ ?_
  by_cases hCase : f₂ = s(u, w) ∨ f₂ = s(0, v) ∨ f₂ = s(1, v)
  · exact pathGraph5_step_two_finishes s(u, v) s(0, w) s(1, w)
      (by rcases hCase with rfl | rfl | rfl <;> simp [*])
      (by rcases hCase with rfl | rfl | rfl <;> simp [*])
      (by rcases hCase with rfl | rfl | rfl <;> simp [*])
      (sym2_ne_of_ne_left h01 h0w) Finset.card_le_two Finset.card_le_two
      (mem_pathGraph5_of_vertices 1 0 w v u (by simp [*]) (by simp [Sym2.eq_swap]))
      (mem_pathGraph5_of_vertices 0 1 w v u (by simp [*]) (by simp [Sym2.eq_swap]))
  · push Not at hCase
    exact pathGraph5_step_two_finishes s(u, w) s(0, v) s(1, v)
      (by simp [*, hCase.1.symm]) (by simp [*, hCase.2.1.symm]) (by simp [*, hCase.2.2.symm])
      (sym2_ne_of_ne_left h01 h0v) Finset.card_le_two Finset.card_le_two
      (mem_pathGraph5_of_vertices 1 0 v w u (by simp [*]) (by simp [Sym2.eq_swap]))
      (mem_pathGraph5_of_vertices 0 1 v w u (by simp [*]) (by simp [Sym2.eq_swap]))

/-- **Upper bound for `P_5`**: Alice forces a strong `P_5` achievement win on `K_5`. -/
theorem biasedStrongGraphWins_five_pathGraph_five :
    BiasedStrongGraphWins 1 1 5 (SimpleGraph.pathGraph 5) := by
  refine biasedStrongGraphWins_five_of_first_zero_one
    (fun f₁ ↦ pathGraph_not_mem_of_card_lt (by simp)) fun f₁ hf₁ ↦ ?_
  rcases pathGraph5_classify_f1 hf₁ with
    ⟨u, v, w, hNodup, rfl⟩ | ⟨c, u, v, w, hc, hNodup, rfl⟩
  · exact pathGraph5_orbit_interior hNodup
  · exact pathGraph5_orbit_cross hc hNodup

/-- **Path achievement (`n = 5`)**: the strong achievement number of `P_5` equals `5`. -/
theorem achievementNum_pathGraph_five : achievementNum (SimpleGraph.pathGraph 5) = 5 := by
  rw [achievementNum_def, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl]
  exact le_antisymm
    (biasedAchievementNum_le_of_wins (by decide) biasedStrongGraphWins_five_pathGraph_five)
    ((card_le_biasedAchievementNum 1 1 (SimpleGraph.pathGraph 5)).trans_eq' (by simp))

end PathFive

/-! ### 4. Four-Vertex Trees and Star `K_{1, 3}` -/

section FourVertexTrees

private lemma exists_fourth_fin4 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d :=
  ⟨_, (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    let d : Fin 4 := if 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c then 0
      else if 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c then 1 else if 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c then 2 else 3
    d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d) a b c hab hac hbc⟩

/-- **Four-vertex tree classification**: every tree on `Fin 4` is isomorphic to either `P_4`
(`SimpleGraph.pathGraph 4`) or `K_{1, 3}` (`SimpleGraph.starGraph (0 : Fin 4)`). -/
theorem tree_fin_four_iso_path_or_star (T : SimpleGraph (Fin 4)) (hT : T.IsTree) :
    Nonempty (T ≃g SimpleGraph.pathGraph 4) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 4)) := by
  classical
  have hDegPos : ∀ v : Fin 4, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    cases (hT.connected v w).some with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hadj _ =>
      exact T.card_neighborFinset_eq_degree v ▸ Finset.card_pos.mpr
        ⟨u, (T.mem_neighborFinset v u).mpr hadj⟩
  have hDegLe : ∀ v : Fin 4, T.degree v ≤ 3 := fun v ↦ by
    have h := T.degree_lt_card_verts v; simp only [Fintype.card_fin] at h; omega
  by_cases hThree : ∃ c : Fin 4, T.degree c = 3
  · obtain ⟨c, hc⟩ := hThree
    have hUniv : T.IsUniversal c := fun v hvc ↦ by
      have hSub : T.neighborFinset c ⊆ Finset.univ.erase c := fun u hu ↦
        Finset.mem_erase.mpr ⟨((T.mem_neighborFinset c u).mp hu).ne.symm, Finset.mem_univ _⟩
      have hEq := Finset.eq_of_subset_of_card_le hSub
        (by simp [T.card_neighborFinset_eq_degree, hc])
      exact (T.mem_neighborFinset c v).mp (hEq ▸ Finset.mem_erase.mpr ⟨hvc.symm, Finset.mem_univ _⟩)
    have hStar := SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three
      hUniv hT.isAcyclic.cliqueFree_three
    let e : Fin 4 ≃ Fin 4 := Equiv.swap c 0; have hc0 : e c = 0 := Equiv.swap_apply_left c 0
    refine Or.inr ⟨⟨e, fun {a b} ↦ ?_⟩⟩
    rw [hStar]; simp only [SimpleGraph.starGraph_adj]
    exact and_congr e.injective.ne_iff
      (or_congr (by rw [← hc0, e.injective.eq_iff]) (by rw [← hc0, e.injective.eq_iff]))
  · have hLe2 : ∀ v : Fin 4, T.degree v ≤ 2 := fun v ↦
      Nat.lt_succ_iff.mp (lt_of_le_of_ne (hDegLe v) fun h ↦ hThree ⟨v, h⟩)
    have hDegSum : ∑ v : Fin 4, T.degree v = 6 := by
      have h := hT.card_edgeFinset; simp only [Fintype.card_fin] at h
      rw [T.sum_degrees_eq_twice_card_edges]; omega
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 4, T.degree v₀ = 1 := by
      by_contra hNo
      have : 8 ≤ ∑ v : Fin 4, T.degree v := le_trans (by decide)
        (Finset.sum_le_sum fun v _ ↦ Nat.lt_of_le_of_ne (hDegPos v) fun h ↦ hNo ⟨v, h.symm⟩)
      omega
    obtain ⟨v₁, hv0Nbr⟩ := Finset.card_eq_one.mp (T.card_neighborFinset_eq_degree v₀ ▸ hv₀)
    have hAdj01 : T.Adj v₀ v₁ :=
      (T.mem_neighborFinset v₀ v₁).mp (hv0Nbr ▸ Finset.mem_singleton_self v₁)
    have h01 := hAdj01.ne
    have hNotDeg1 : T.degree v₁ ≠ 1 := fun hDeg1 ↦ by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (T.card_neighborFinset_eq_degree v₁ ▸ hDeg1)
      have hv1Nbr : T.neighborFinset v₁ = {v₀} :=
        (Finset.mem_singleton.mp (hz ▸ (T.mem_neighborFinset v₁ v₀).mpr hAdj01.symm)) ▸ hz
      have hReach : ∀ {a b : Fin 4}, T.Walk a b → a = v₀ ∨ a = v₁ → b = v₀ ∨ b = v₁ := by
        intro a b p; induction p with
        | nil => exact id
        | cons hadj _ ih =>
          rintro (ha | ha) <;> rw [ha] at hadj
          · exact ih (Or.inr (Finset.mem_singleton.mp
              (hv0Nbr ▸ (T.mem_neighborFinset v₀ _).mpr hadj)))
          · exact ih (Or.inl (Finset.mem_singleton.mp
              (hv1Nbr ▸ (T.mem_neighborFinset v₁ _).mpr hadj)))
      have hCard2 : ({v₀, v₁} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        have := (Finset.card_le_two : ({v₀, v₁} : Finset (Fin 4)).card ≤ 2)
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard2
      rcases hReach (hT.connected v₀ w).some (Or.inl rfl) with rfl | rfl <;> simp at hw
    have hDeg1_eq : T.degree v₁ = 2 := by have := hDegPos v₁; have := hLe2 v₁; omega
    obtain ⟨v₂, hv2Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem ((T.mem_neighborFinset v₁ v₀).mpr hAdj01.symm),
        T.card_neighborFinset_eq_degree, hDeg1_eq] : ((T.neighborFinset v₁).erase v₀).card = 1)
    have hv2Mem := Finset.mem_erase.mp (hv2Eq ▸ Finset.mem_singleton_self v₂)
    have h02 := hv2Mem.1.symm; have hAdj12 : T.Adj v₁ v₂ := (T.mem_neighborFinset v₁ v₂).mp hv2Mem.2
    have h12 := hAdj12.ne
    have hv1Nbr : T.neighborFinset v₁ = {v₀, v₂} := by
      rw [← hv2Eq, Finset.insert_erase ((T.mem_neighborFinset v₁ v₀).mpr hAdj01.symm)]
    obtain ⟨v₃, hv30, hv31, hv32, hAll⟩ := exists_fourth_fin4 h01 h02 h12
    have h03 := hv30.symm; have h13 := hv31.symm; have h23 := hv32.symm
    have hOnly01 : ∀ w, T.Adj v₀ w → w = v₁ := fun w h ↦
      Finset.mem_singleton.mp (hv0Nbr ▸ (T.mem_neighborFinset v₀ w).mpr h)
    have hNot02 : ¬ T.Adj v₀ v₂ := fun h ↦ h12 (hOnly01 v₂ h).symm
    have hNot03 : ¬ T.Adj v₀ v₃ := fun h ↦ h13 (hOnly01 v₃ h).symm
    have hNot13 : ¬ T.Adj v₁ v₃ := fun h ↦ by
      rcases Finset.mem_insert.mp (hv1Nbr ▸ (T.mem_neighborFinset v₁ v₃).mpr h) with hE | hE
      exacts [h03 hE.symm, h23 (Finset.mem_singleton.mp hE).symm]
    have hAdj23 : T.Adj v₂ v₃ := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (T.card_neighborFinset_eq_degree v₃ ▸ hDegPos v₃)
      have hadj := (T.mem_neighborFinset v₃ w).mp hw
      rcases hAll w with rfl | rfl | rfl | rfl
      exacts [absurd hadj.symm hNot03, absurd hadj.symm hNot13, hadj.symm, absurd rfl hadj.ne]
    have hNodup : ([v₀, v₁, v₂, v₃] : List (Fin 4)).Nodup := by simp [h01, h02, h03, h12, h13, h23]
    let f : Fin 4 → Fin 4 := fun i ↦ ([v₀, v₁, v₂, v₃] : List (Fin 4))[i.1]
    exact Or.inl ⟨({
      toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp
        fun _ _ hij ↦ Fin.ext (hNodup.getElem_inj_iff.mp hij))
      map_rel_iff' := by
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [f, SimpleGraph.pathGraph_adj, hAdj01, hAdj01.symm, hAdj12, hAdj12.symm,
            hAdj23, hAdj23.symm, hNot02, mt SimpleGraph.Adj.symm hNot02,
            hNot03, mt SimpleGraph.Adj.symm hNot03, hNot13, mt SimpleGraph.Adj.symm hNot13] } :
      SimpleGraph.pathGraph 4 ≃g T).symm⟩

private lemma star4_split_edges {e₁ e₂ : Sym2 (Fin 4)}
    (he₁ : e₁ ∈ completeEdgeBoard 4) (he₂ : e₂ ∈ completeEdgeBoard 4)
    (hne1 : e₂ ≠ e₁) (hne2 : e₂ ≠ oppEdgeFin4 e₁) :
    ∃ u v x y : Fin 4, u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      e₁ = s(u, v) ∧ e₂ = s(u, x) ∧ oppEdgeFin4 e₁ = s(x, y) ∧
      ∀ z : Fin 4, z = u ∨ z = v ∨ z = x ∨ z = y := by
  have h1 := mem_completeEdgeBoard_iff.mp he₁; have h2 := mem_completeEdgeBoard_iff.mp he₂
  induction e₁ using Sym2.ind with | _ a b =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp h1
  have splitUV : ∃ u v : Fin 4, u ≠ v ∧ s(a, b) = s(u, v) ∧ u ∈ e₂ ∧ v ∉ e₂ := by
    by_cases ha : a ∈ e₂
    · exact ⟨a, b, hab, rfl, ha, fun hb ↦ hne1 (sym2_eq_of_mem_of_mem hab ha hb)⟩
    · refine ⟨b, a, hab.symm, Sym2.eq_swap, ?_, ha⟩
      by_contra hb; induction e₂ using Sym2.ind with | _ c d =>
      have hNot : ∀ z ∈ s(c, d), z ∉ s(a, b) := fun z hz hzab ↦ by
        rcases Sym2.mem_iff.mp hzab with rfl | rfl <;> contradiction
      exact hne2 (sym2_eq_of_mem_of_mem (Sym2.mk_isDiag_iff.not.mp h2)
        ((mem_oppEdgeFin4_iff he₁ c).mpr (hNot c (Sym2.mem_mk_left c d)))
        ((mem_oppEdgeFin4_iff he₁ d).mpr (hNot d (Sym2.mem_mk_right c d)))).symm
  obtain ⟨u, v, huv, huvEq, hue, hve⟩ := splitUV
  have he₁' : s(u, v) ∈ completeEdgeBoard 4 := huvEq ▸ he₁
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hue; subst hx
  have hux : u ≠ x := Sym2.mk_isDiag_iff.not.mp h2
  have hvx : v ≠ x := fun h ↦ hve (h ▸ Sym2.mem_mk_right u x)
  obtain ⟨y, hyu, hyv, hyx, hAll⟩ := exists_fourth_fin4 huv hux hvx
  have hOpp : oppEdgeFin4 s(a, b) = s(x, y) := by
    rw [huvEq]; exact sym2_eq_of_mem_of_mem hyx.symm
      ((mem_oppEdgeFin4_iff he₁' x).mpr (by simp [Sym2.mem_iff, hux.symm, hvx.symm]))
      ((mem_oppEdgeFin4_iff he₁' y).mpr (by simp [Sym2.mem_iff, hyu, hyv]))
  exact ⟨u, v, x, y, huv, hux, hyu.symm, hvx, hyv.symm, hyx.symm, huvEq, rfl, hOpp, hAll⟩

private lemma colorDegree_insert_le {N : ℕ} (S : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N))
    (v : Fin N) : colorDegree (insert e S) v ≤ colorDegree S v + 1 := by
  by_cases hv : e ∈ incidentEdgeFinset N v
  · by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he]; omega
    · rw [colorDegree_insert_of_mem he hv]
  · rw [colorDegree_insert_of_notMem hv]; omega

/-- **Weak lower bound for `K_{1, 3}`**: Maker cannot force a weak `K_{1, 3}` win on `K_4`. -/
theorem not_biasedWeakGraphWins_four_starGraph_four :
    ¬ BiasedWeakGraphWins 1 1 4 (SimpleGraph.starGraph (0 : Fin 4)) := by
  classical
  rw [biasedWeakGraphWins_def, ← completeEdgeBoard_def]
  let Inv : Finset (Sym2 (Fin 4)) → Finset (Sym2 (Fin 4)) → Prop := fun A C ↦
    A ⊆ completeEdgeBoard 4 ∧ C ⊆ completeEdgeBoard 4 ∧ Disjoint A C ∧
      ((A = ∅ ∧ C = ∅) ∨ (∃ e₁ ∈ completeEdgeBoard 4, A = {e₁} ∧ C = {oppEdgeFin4 e₁}) ∨
        (A.card = 2 ∧ C.card = 2 ∧ ∃ v : Fin 4, colorDegree A v ≤ 1 ∧ colorDegree C v = 0 ∧
          ∀ z : Fin 4, z ≠ v → 1 ≤ colorDegree C z) ∨
        (A.card = 3 ∧ C.card = 3 ∧ ∀ z : Fin 4, 1 ≤ colorDegree C z))
  refine not_biasedWeakWins_of_invariant Inv
    ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _, Or.inl ⟨rfl, rfl⟩⟩
    ?_ ?_
  · intro A C ⟨_, _, hDisj, hSt⟩
    rcases hSt with ⟨rfl, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨hA2, _, _⟩ | ⟨_, _, hDeg⟩
    · exact starGraph_four_not_mem_of_card_lt (by decide)
    · exact starGraph_four_not_mem_of_card_lt (by simp)
    · exact starGraph_four_not_mem_of_card_lt (by omega)
    · intro hMem; obtain ⟨z, hz⟩ :=
        (mem_graphAchievementFamily_starGraph_succ_iff (N := 4) (n := 3)).mp hMem
      have := colorDegree_add_le hDisj z; have := hDeg z; omega
  · intro A C ⟨hAB, hCB, hDisj, hSt⟩ P hPSub hPCard hPne
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp
      (by rw [hPCard, min_eq_left (Finset.card_pos.mpr (hPne.mono hPSub))])
    have he : e ∈ completeEdgeBoard 4 \ (A ∪ C) := Finset.singleton_subset_iff.mp hPSub
    obtain ⟨heB, heAC⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heA, heC⟩ := by simpa only [Finset.mem_union, not_or] using heAC
    have hDisj' : Disjoint (A ∪ {e}) C := Finset.disjoint_union_left.mpr ⟨hDisj, by simp [heC]⟩
    have hAB' : A ∪ {e} ⊆ completeEdgeBoard 4 :=
      Finset.union_subset hAB (Finset.singleton_subset_iff.mpr heB)
    rcases hSt with ⟨rfl, rfl⟩ | ⟨e₁, he1B, rfl, rfl⟩ |
      ⟨hA2, hC2, v, hAv, hCv, hCz⟩ | ⟨hA3, hC3, _⟩
    · refine ⟨starGraph_four_not_mem_of_card_lt (by simp), fun hneRem ↦ ?_⟩
      have hfB := oppEdgeFin4_mem_board heB; have hfNe := oppEdgeFin4_ne heB
      exact ⟨{oppEdgeFin4 e}, Finset.singleton_subset_iff.mpr (by simp [hfB, hfNe]),
        by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr hneRem)],
        hAB', by simp [hfB], by simp [hfNe.symm], Or.inr (Or.inl ⟨e, heB, by simp, by simp⟩)⟩
    · refine ⟨starGraph_four_not_mem_of_card_lt
        ((Finset.card_union_le ({e₁} : Finset _) {e}).trans_lt (by simp)), fun hneRem ↦ ?_⟩
      obtain ⟨u, v, x, y, huv, hux, huy, hvx, hvy, hxy, rfl, rfl, hOpp, hAll⟩ :=
        star4_split_edges he1B heB (by simpa using heA) (by simpa using heC)
      have hfB : s(u, y) ∈ completeEdgeBoard 4 := s_mem_completeEdgeBoard_iff.mpr huy
      have hne1 : s(u, y) ≠ s(u, v) := sym2_pair_ne_right hvy.symm
      have hne2 : s(u, y) ≠ s(u, x) := sym2_pair_ne_right hxy.symm
      have hne3 : s(u, y) ≠ s(x, y) := fun h ↦
        sym2_pair_ne_right hux (by simpa [Sym2.eq_swap] using h)
      have hDegAv : colorDegree ({s(u, v)} ∪ {s(u, x)}) v ≤ 1 := by
        rw [Finset.union_singleton, colorDegree_insert_of_notMem (by simp [huv.symm, hvx]),
          colorDegree_def]
        exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      have hDegCv : colorDegree ({oppEdgeFin4 s(u, v)} ∪ {s(u, y)}) v = 0 := by
        rw [hOpp, colorDegree_def, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        simp [huv.symm, hvx, hvy]
      have hDegCz : ∀ z : Fin 4, z ≠ v →
          1 ≤ colorDegree ({oppEdgeFin4 s(u, v)} ∪ {s(u, y)}) z := fun z hzv ↦ by
        rw [hOpp, colorDegree_def]; refine Finset.card_pos.mpr ?_
        rcases hAll z with h | h | h | h <;> rw [h]
        exacts [⟨s(u, y), by simp [huy]⟩, absurd rfl (h ▸ hzv),
          ⟨s(x, y), by simp [hxy]⟩, ⟨s(x, y), by simp [hxy]⟩]
      refine ⟨{s(u, y)}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hfB, by
        rw [hOpp]; simp [hne1, hne2, hne3]⟩),
        by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr hneRem)],
        hAB', Finset.union_subset hCB (Finset.singleton_subset_iff.mpr hfB),
        Finset.disjoint_union_right.mpr ⟨hDisj', by simp [hne1, hne2]⟩,
        Or.inr (Or.inr (Or.inl ⟨?_, ?_, v, hDegAv, hDegCv, hDegCz⟩))⟩
      · rw [Finset.union_singleton, Finset.card_pair (by simpa using heA)]
      · rw [Finset.union_singleton, Finset.card_pair (by simp [hOpp, hne3])]
    · have hNotWinE : (A ∪ {e}) ∉ graphAchievementFamily 4 (SimpleGraph.starGraph (0 : Fin 4)) := by
        intro hWin; obtain ⟨z, hz⟩ :=
          (mem_graphAchievementFamily_starGraph_succ_iff (N := 4) (n := 3)).mp hWin
        by_cases hzv : z = v
        · have hLe := colorDegree_insert_le A e v
          rw [← Finset.union_singleton] at hLe; rw [hzv] at hz; omega
        · have := colorDegree_add_le hDisj' z; have := hCz z hzv; omega
      refine ⟨hNotWinE, fun hneRem ↦ ?_⟩
      have hSdiffDeg : 1 ≤ colorDegree (completeEdgeBoard 4 \ (insert e A ∪ C)) v := by
        have hSum := colorDegree_add_sdiff (Finset.union_subset
          (Finset.insert_subset_iff.mpr ⟨heB, hAB⟩) hCB) v
        rw [colorDegree_union_disjoint (by simpa [Finset.union_singleton] using hDisj') v] at hSum
        have := colorDegree_insert_le A e v; omega
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by rwa [colorDegree_def] at hSdiffDeg)
      obtain ⟨hfRem, hfIncV⟩ := Finset.mem_inter.mp hf
      obtain ⟨hfB, hfAC⟩ := Finset.mem_sdiff.mp hfRem
      simp only [Finset.mem_union, Finset.mem_insert, not_or] at hfAC
      refine ⟨{f}, Finset.singleton_subset_iff.mpr (by simpa [Finset.union_singleton] using hfRem),
        by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr hneRem)],
        hAB', Finset.union_subset hCB (Finset.singleton_subset_iff.mpr hfB),
        by simp [hDisj, hfAC.1.2, hfAC.1.1, heC], Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))⟩
      · rw [Finset.union_singleton, Finset.card_insert_of_notMem heA, hA2]
      · rw [Finset.union_singleton, Finset.card_insert_of_notMem hfAC.2, hC2]
      · intro z; by_cases hzv : z = v
        · rw [hzv, colorDegree_def]
          exact Finset.card_pos.mpr ⟨f, Finset.mem_inter.mpr ⟨by simp, hfIncV⟩⟩
        · exact (hCz z hzv).trans (colorDegree_mono Finset.subset_union_left z)
    · have hLe := Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨heB, Finset.union_subset hAB hCB⟩)
      have hB4 : (completeEdgeBoard 4).card = 6 := by rw [card_completeEdgeBoard]; decide
      rw [Finset.card_insert_of_notMem heAC, Finset.card_union_of_disjoint hDisj, hA3, hC3,
        hB4] at hLe; omega

/-- **Upper bound for `K_{1, 3}`**: Alice forces a strong `K_{1, 3}` achievement win on `K_5`. -/
theorem biasedStrongGraphWins_five_starGraph_four :
    BiasedStrongGraphWins 1 1 5 (SimpleGraph.starGraph (0 : Fin 4)) := by
  refine biasedStrongGraphWins_five_of_first_zero_one
    (fun f₁ ↦ starGraph_four_not_mem_of_card_lt (by simp)) fun f₁ hf₁ ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hf₁
  let c : Fin 5 := if (0 : Fin 5) ∈ f₁ then 1 else 0
  let d : Fin 5 := if (0 : Fin 5) ∈ f₁ then 0 else 1
  have hcNot : c ∉ f₁ := by
    by_cases h0 : (0 : Fin 5) ∈ f₁
    · simpa [c, h0] using fun h1 ↦ hf₁.2 (sym2_eq_of_mem_of_mem (by decide) h0 h1)
    · simp [c, h0]
  have hNe : c ≠ d ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 := by
    dsimp [c, d]; split_ifs <;> decide
  obtain ⟨hcd, hc2, hc3, hc4, hd2, hd3, hd4⟩ := hNe
  have h01eq : s((0 : Fin 5), 1) = s(c, d) := by
    dsimp [c, d]; split_ifs <;> first | exact Sym2.eq_swap | rfl
  have he2 : s(c, 2) ∈ completeEdgeBoard 5 \ (insert s(0, 1) ∅ ∪ insert f₁ ∅) := by
    simp only [Finset.mem_sdiff, mem_completeEdgeBoard_iff, Sym2.mk_isDiag_iff,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨hc2, h01eq ▸ sym2_pair_ne_right hd2.symm, fun hEq ↦ hcNot (hEq ▸ Sym2.mem_mk_left c 2)⟩
  refine biasedStrongWins_step_singleton s(c, 2) he2 (sdiff5_ne_two_one s(c, 2) s(0, 1) f₁)
    (fun f₂ _ ↦ starGraph_four_not_mem_of_card_lt (Finset.card_le_two.trans_lt (by decide)))
    fun f₂ _ ↦ ?_
  let v₃ : Fin 5 := if f₂ = s(c, 3) then 4 else 3
  have hcv3 : c ≠ v₃ := by dsimp [v₃]; split_ifs <;> assumption
  have hdv3 : d ≠ v₃ := by dsimp [v₃]; split_ifs <;> assumption
  have hv32 : (2 : Fin 5) ≠ v₃ := by dsimp [v₃]; split_ifs <;> decide
  have hf2v3 : s(c, v₃) ≠ f₂ := by
    dsimp [v₃]; split_ifs with hf2
    exacts [hf2 ▸ (sym2_pair_ne_right (by decide)).symm, Ne.symm hf2]
  have he3Mem : s(c, v₃) ∈ completeEdgeBoard 5 \
      (insert s(c, 2) (insert s(0, 1) ∅) ∪ insert f₂ (insert f₁ ∅)) := by
    simp only [Finset.mem_sdiff, mem_completeEdgeBoard_iff, Sym2.mk_isDiag_iff,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
    exact ⟨hcv3, ⟨sym2_pair_ne_right hv32.symm, h01eq ▸ (sym2_pair_ne_right hdv3).symm⟩,
      hf2v3, fun hEq ↦ hcNot (hEq ▸ Sym2.mem_mk_left c v₃)⟩
  refine biasedStrongWins_now_singleton s(c, v₃) he3Mem
    ((mem_graphAchievementFamily_starGraph_succ_iff (N := 5) (n := 3)).mpr ⟨c, ?_⟩)
  rw [colorDegree_def]
  have hSub : ({s(c, d), s(c, 2), s(c, v₃)} : Finset (Sym2 (Fin 5))) ⊆
      insert s(c, v₃) (insert s(c, 2) (insert s(0, 1) ∅)) ∩ incidentEdgeFinset 5 c := by
    intro g hg; rcases (by simpa using hg : g = s(c, d) ∨ g = s(c, 2) ∨ g = s(c, v₃)) with
      rfl | rfl | rfl
    exacts [by simp [h01eq, hcd], by simp [hc2], by simp [hcv3]]
  exact (by rw [Finset.card_insert_of_notMem (by simp [sym2_pair_ne_right hd2,
    sym2_pair_ne_right hdv3]), Finset.card_pair (sym2_pair_ne_right hv32)] :
    ({s(c, d), s(c, 2), s(c, v₃)} : Finset (Sym2 (Fin 5))).card = 3) ▸ Finset.card_le_card hSub

/-- **Star achievement (`K_{1, 3}`)**: the strong achievement number of `K_{1, 3}` equals `5`. -/
theorem starGraph_four_achievementNum :
    achievementNum (SimpleGraph.starGraph (0 : Fin 4)) = 5 :=
  achievementNum_eq_five_of_wins_of_not_four (Fintype.card_fin 4)
    biasedStrongGraphWins_five_starGraph_four not_biasedWeakGraphWins_four_starGraph_four

/-- **Four-vertex trees**: every tree `T` on `Fin 4` satisfies `a(T) = 5`. -/
theorem achievementNum_eq_five_of_isTree_fin_four (T : SimpleGraph (Fin 4)) (hT : T.IsTree) :
    achievementNum T = 5 := by
  rcases tree_fin_four_iso_path_or_star T hT with h | h
  · obtain ⟨e⟩ := h; rw [achievementNum_congr e, achievementNum_pathGraph_four]
  · obtain ⟨e⟩ := h; rw [achievementNum_congr e, starGraph_four_achievementNum]

end FourVertexTrees

end Papers.arxiv_2408_01479
