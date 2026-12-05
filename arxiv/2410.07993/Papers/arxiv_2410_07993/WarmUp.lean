module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Combinatorics.EdgeColoring.BalancedMatching

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Warm-Up Bound and Pardey–Rautenbach Bound (`arXiv:2410.07993`)

Formalization of Hollom's edge-swap inequality (`claim_swap_ineq`, `claim_swap`,
`nonvacuity_claim_swap`), the no-contradicting-swap predicate (`HasNoContradictingSwap`), the
existence of a quadratic-weight minimizing perfect matching
(`exists_min_weightSqSum_perfectMatching`), the warm-up discrepancy bounds
`f(M) < k * √(2 * n)` (`thm_warm_up_lt`) and `f(M) ≤ k * √(2 * n)` (`thm_warm_up`), and the
deduction of Pardey–Rautenbach's bound `f(M) ≤ 3 * k * √(k * n * log (2 * k))` (`thm_pardey`). All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.swapMatching`, `swapMatching_edgeSet`,
  `swapMatching_isPerfectMatching`: 2-edge swap operation on perfect matchings.
- `Papers.arxiv_2410_07993.claim_swap_ineq`, `claim_swap`, `nonvacuity_claim_swap`:
  quadratic-weight decrease under a contradicting 2-edge swap and concrete `K_6` witness.
- `Papers.arxiv_2410_07993.HasNoContradictingSwap`,
  `exists_min_weightSqSum_perfectMatching`: existence of a quadratic-weight minimizer with no
  contradicting swap.
- `Papers.arxiv_2410_07993.thm_warm_up_lt`, `thm_warm_up`: uniform `k * √(2 * n)` discrepancy
  bounds.
- `Papers.arxiv_2410_07993.thm_pardey`: Pardey–Rautenbach bound deduced from `thm_warm_up`.

## Source correspondence

Corresponds to `arXiv:2410.07993`:
- `thm:pardey` (`main.tex:81-87`): `thm_pardey`.
- `sec:warm-up`, `thm:warm-up` (`main.tex:114-120`): `thm_warm_up`.
- `claim:swap` (`main.tex:148-152`): `claim_swap_ineq`, `claim_swap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07993

open SimpleGraph Finset
open scoped SimpleGraph.EdgeLabeling

section SwapMatching

variable {V : Type*}

/-- Replacing the edges `{u, v}` and `{x, y}` of `M` by `{u, x}` and `{v, y}`. -/
def swapMatching (M : (⊤ : SimpleGraph V).Subgraph) (u v x y : V) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := Set.univ
  Adj a b := a ≠ b ∧ ((M.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨
    s(a, b) = s(u, x) ∨ s(a, b) = s(v, y))
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm.symm a b h := ⟨h.1.symm, by
    rcases h.2 with ⟨hm, h1, h2⟩ | h1 | h2
    · exact Or.inl ⟨hm.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
    · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))⟩

/-- Vertex set of `swapMatching M u v x y` is `Set.univ`. -/
@[simp]
theorem swapMatching_verts (M : (⊤ : SimpleGraph V).Subgraph) (u v x y : V) :
    (swapMatching M u v x y).verts = Set.univ := by rfl

/-- Adjacency characterization for `swapMatching M u v x y`. -/
@[simp]
theorem swapMatching_adj (M : (⊤ : SimpleGraph V).Subgraph) (u v x y a b : V) :
    (swapMatching M u v x y).Adj a b ↔
      a ≠ b ∧ ((M.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨
        s(a, b) = s(u, x) ∨ s(a, b) = s(v, y)) := by exact Iff.rfl

/-- Scoped decidability of adjacency in `swapMatching M u v x y`. -/
scoped instance instDecidableRelSwapMatchingAdj [DecidableEq V]
    (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj] (u v x y : V) :
    DecidableRel (swapMatching M u v x y).Adj :=
  fun a b ↦ decidable_of_iff' _ (swapMatching_adj M u v x y a b)

/-- Edge-set characterization of `swapMatching`: when `u ≠ x` and `v ≠ y`,
`(swapMatching M u v x y).edgeSet = (M.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, x), s(v, y)}`
(`\label{claim:swap}`, `main.tex:L148-152`). -/
theorem swapMatching_edgeSet (M : (⊤ : SimpleGraph V).Subgraph) {u v x y : V}
    (hux : u ≠ x) (hvy : v ≠ y) :
    (swapMatching M u v x y).edgeSet =
      (M.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, x), s(v, y)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Subgraph.mem_edgeSet, swapMatching_adj, Set.mem_union, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨_, hm | h1 | h2⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (⟨hm, h1, h2⟩ | h1 | h2)
      · exact ⟨M.adj_sub hm, Or.inl ⟨hm, h1, h2⟩⟩
      · refine ⟨fun hab ↦ ?_, Or.inr (Or.inl h1)⟩
        subst hab
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hux rfl
        · exact hux rfl
      · refine ⟨fun hab ↦ ?_, Or.inr (Or.inr h2)⟩
        subst hab
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvy rfl
        · exact hvy rfl

/-- Distinct edges `{u, v}` and `{x, y}` of a perfect matching `M` have pairwise distinct
endpoints. -/
theorem uv_xy_pairwise_ne {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsPerfectMatching)
    {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y) (hne : s(u, v) ≠ s(x, y)) :
    u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have huv_ne : u ≠ v := M.adj_sub huv
  have hxy_ne : x ≠ y := M.adj_sub hxy
  have hux : u ≠ x := by
    rintro rfl
    exact hne (by rw [hM.1.eq_of_adj_left huv hxy])
  have huy : u ≠ y := by
    rintro rfl
    exact hne (by rw [hM.1.eq_of_adj_left huv hxy.symm, Sym2.eq_swap])
  have hvx : v ≠ x := by
    rintro rfl
    exact hne (by rw [hM.1.eq_of_adj_left huv.symm hxy, Sym2.eq_swap])
  have hvy : v ≠ y := by
    rintro rfl
    exact hne (by rw [hM.1.eq_of_adj_left huv.symm hxy.symm])
  exact ⟨huv_ne, hxy_ne, hux, huy, hvx, hvy⟩

private lemma not_mem_pair_ne {a b p q : V} (hp : a ≠ p) (hq : a ≠ q) :
    s(a, b) ≠ s(p, q) := fun heq ↦ by
  have hmem : a ∈ s(p, q) := heq ▸ Sym2.mem_mk_left a b
  rw [Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl <;> contradiction

/-- Swapping two distinct edges of a perfect matching yields a perfect matching. -/
theorem swapMatching_isPerfectMatching {M : (⊤ : SimpleGraph V).Subgraph}
    (hM : M.IsPerfectMatching) {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y)
    (hne : s(u, v) ≠ s(x, y)) : (swapMatching M u v x y).IsPerfectMatching := by
  obtain ⟨huv_ne, hxy_ne, hux, huy, hvx, hvy⟩ := uv_xy_pairwise_ne hM huv hxy hne
  rw [Subgraph.isPerfectMatching_iff]
  intro a
  by_cases hau : a = u
  · subst hau
    refine ⟨x, (swapMatching_adj M a v x y a x).mpr ⟨hux, Or.inr (Or.inl rfl)⟩, fun b hb ↦ ?_⟩
    change (swapMatching M a v x y).Adj a b at hb
    rw [swapMatching_adj] at hb
    rcases hb.2 with ⟨hm, h1, _⟩ | h1 | h2
    · exact absurd (congrArg (fun t ↦ s(a, t)) (hM.1.eq_of_adj_left huv hm)).symm h1
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, rfl⟩ | ⟨hax, _⟩
      · rfl
      · exact absurd hax hux
    · exact absurd h2 (not_mem_pair_ne huv_ne huy)
  · by_cases hax : a = x
    · subst hax
      refine ⟨u, (swapMatching_adj M u v a y a u).mpr
        ⟨hux.symm, Or.inr (Or.inl Sym2.eq_swap)⟩, fun b hb ↦ ?_⟩
      change (swapMatching M u v a y).Adj a b at hb
      rw [swapMatching_adj] at hb
      rcases hb.2 with ⟨hm, _, h2⟩ | h1 | h2
      · exact absurd (congrArg (fun t ↦ s(a, t)) (hM.1.eq_of_adj_left hxy hm)).symm h2
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨hau', _⟩ | ⟨_, rfl⟩
        · exact absurd hau' hau
        · rfl
      · exact absurd h2 (not_mem_pair_ne hvx.symm hxy_ne)
    · by_cases hav : a = v
      · subst hav
        refine ⟨y, (swapMatching_adj M u a x y a y).mpr ⟨hvy, Or.inr (Or.inr rfl)⟩, fun b hb ↦ ?_⟩
        change (swapMatching M u a x y).Adj a b at hb
        rw [swapMatching_adj] at hb
        rcases hb.2 with ⟨hm, h1, _⟩ | h1 | h2
        · have heq : b = u := hM.1.eq_of_adj_left hm huv.symm
          exact absurd (by rw [heq, Sym2.eq_swap]) h1
        · exact absurd h1 (not_mem_pair_ne huv_ne.symm hvx)
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨_, rfl⟩ | ⟨hay, _⟩
          · rfl
          · exact absurd hay hvy
      · by_cases hay : a = y
        · subst hay
          refine ⟨v, (swapMatching_adj M u v x a a v).mpr
            ⟨hvy.symm, Or.inr (Or.inr Sym2.eq_swap)⟩, fun b hb ↦ ?_⟩
          change (swapMatching M u v x a).Adj a b at hb
          rw [swapMatching_adj] at hb
          rcases hb.2 with ⟨hm, _, h2⟩ | h1 | h2
          · have heq : b = x := hM.1.eq_of_adj_left hm hxy.symm
            exact absurd (by rw [heq, Sym2.eq_swap]) h2
          · exact absurd h1 (not_mem_pair_ne huy.symm hxy_ne.symm)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨hav', _⟩ | ⟨_, rfl⟩
            · exact absurd hav' hav
            · rfl
        · obtain ⟨b, hMb, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) a
          refine ⟨b, (swapMatching_adj M u v x y a b).mpr
            ⟨M.adj_sub hMb, Or.inl ⟨hMb, not_mem_pair_ne hau hav, not_mem_pair_ne hax hay⟩⟩,
            fun b' hb' ↦ ?_⟩
          change (swapMatching M u v x y).Adj a b' at hb'
          rw [swapMatching_adj] at hb'
          rcases hb'.2 with ⟨hm, _, _⟩ | h1 | h2
          · exact huniq b' hm
          · exact absurd h1 (not_mem_pair_ne hau hax)
          · exact absurd h2 (not_mem_pair_ne hav hay)

end SwapMatching

section ClaimSwap

variable {V K : Type*} [Fintype V] [DecidableEq V] [Finite K] [DecidableEq K]

omit [Finite K] in
private lemma subgraphEdgeCount_swapMatching (c : TopEdgeLabeling V K)
    {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj] (hM : M.IsPerfectMatching)
    {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y) (hne : s(u, v) ≠ s(x, y))
    (hux : u ≠ x) (hvy : v ≠ y) (i : K) :
    (c.subgraphEdgeCount (swapMatching M u v x y) i : ℤ) =
      (c.subgraphEdgeCount M i : ℤ) +
        (if c.get u x hux = i then 1 else 0) +
        (if c.get v y hvy = i then 1 else 0) -
        (if c.get u v (M.adj_sub huv) = i then 1 else 0) -
        (if c.get x y (M.adj_sub hxy) = i then 1 else 0) := by
  classical
  obtain ⟨huv_ne, hxy_ne, _, huy, hvx, _⟩ := uv_xy_pairwise_ne hM huv hxy hne
  let M' := swapMatching M u v x y
  let d' : DecidableRel M'.Adj := instDecidableRelSwapMatchingAdj M u v x y
  have he1_ne_f1 : s(u, v) ≠ s(u, x) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hvx'⟩ | ⟨hux', _⟩
    · exact hvx hvx'
    · exact hux hux'
  have he1_ne_f2 : s(u, v) ≠ s(v, y) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨huv', _⟩ | ⟨huy', _⟩
    · exact huv_ne huv'
    · exact huy huy'
  have he2_ne_f1 : s(x, y) ≠ s(u, x) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hxu, _⟩ | ⟨_, hyu⟩
    · exact hux hxu.symm
    · exact huy hyu.symm
  have he2_ne_f2 : s(x, y) ≠ s(v, y) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hxv, _⟩ | ⟨hxy', _⟩
    · exact hvx hxv.symm
    · exact hxy_ne hxy'
  have hf1_ne_f2 : s(u, x) ≠ s(v, y) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨huv', _⟩ | ⟨huy', _⟩
    · exact huv_ne huv'
    · exact huy huy'
  have hf1_notMem : s(u, x) ∉ M.edgeSet := fun hmem ↦
    hvx (hM.1.eq_of_adj_left huv (Subgraph.mem_edgeSet.mp hmem))
  have hf2_notMem : s(v, y) ∉ M.edgeSet := fun hmem ↦
    huy (hM.1.eq_of_adj_left huv.symm (Subgraph.mem_edgeSet.mp hmem))
  let e1 : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, v), M.adj_sub huv⟩
  let e2 : (⊤ : SimpleGraph V).edgeSet := ⟨s(x, y), M.adj_sub hxy⟩
  let f1 : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, x), hux⟩
  let f2 : (⊤ : SimpleGraph V).edgeSet := ⟨s(v, y), hvy⟩
  have he1_e2 : e1 ≠ e2 := fun h ↦ hne (congrArg Subtype.val h)
  have he1_f1 : e1 ≠ f1 := fun h ↦ he1_ne_f1 (congrArg Subtype.val h)
  have he1_f2 : e1 ≠ f2 := fun h ↦ he1_ne_f2 (congrArg Subtype.val h)
  have he2_f1 : e2 ≠ f1 := fun h ↦ he2_ne_f1 (congrArg Subtype.val h)
  have he2_f2 : e2 ≠ f2 := fun h ↦ he2_ne_f2 (congrArg Subtype.val h)
  have hf1_f2 : f1 ≠ f2 := fun h ↦ hf1_ne_f2 (congrArg Subtype.val h)
  have hM'_cnt : (c.subgraphEdgeCount M' i : ℤ) =
      ∑ e : (⊤ : SimpleGraph V).edgeSet,
        if (e : Sym2 V) ∈ M'.edgeSet ∧ c e = i then (1 : ℤ) else 0 := by
    rw [c.subgraphEdgeCount_congr_decidable M' _ d' i,
      c.subgraphEdgeCount_eq_card_filter_edgeSet M' i, Finset.card_filter]
    push_cast
    rfl
  have hM_cnt : (c.subgraphEdgeCount M i : ℤ) =
      ∑ e : (⊤ : SimpleGraph V).edgeSet,
        if (e : Sym2 V) ∈ M.edgeSet ∧ c e = i then (1 : ℤ) else 0 := by
    rw [c.subgraphEdgeCount_eq_card_filter_edgeSet M i, Finset.card_filter]
    push_cast
    rfl
  rw [hM'_cnt, hM_cnt]
  have hsum_diff :
      (∑ e : (⊤ : SimpleGraph V).edgeSet,
          if (e : Sym2 V) ∈ M'.edgeSet ∧ c e = i then (1 : ℤ) else 0) -
        (∑ e : (⊤ : SimpleGraph V).edgeSet,
          if (e : Sym2 V) ∈ M.edgeSet ∧ c e = i then (1 : ℤ) else 0) =
      ∑ e : (⊤ : SimpleGraph V).edgeSet,
        ((if e = f1 ∧ c.get u x hux = i then (1 : ℤ) else 0) +
          (if e = f2 ∧ c.get v y hvy = i then (1 : ℤ) else 0) -
          (if e = e1 ∧ c.get u v (M.adj_sub huv) = i then (1 : ℤ) else 0) -
          (if e = e2 ∧ c.get x y (M.adj_sub hxy) = i then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hM'e : (e : Sym2 V) ∈ M'.edgeSet ↔
        (((e : Sym2 V) ∈ M.edgeSet ∧ (e : Sym2 V) ≠ s(u, v) ∧ (e : Sym2 V) ≠ s(x, y)) ∨
          (e : Sym2 V) = s(u, x) ∨ (e : Sym2 V) = s(v, y)) := by
      rcases e with ⟨es, hes⟩
      induction es using Sym2.inductionOn with
      | _ a b =>
        simp only [Subgraph.mem_edgeSet, M', swapMatching_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hes, h⟩⟩
    by_cases h1 : e = e1
    · subst h1
      have hc1 : c e1 = c.get u v (M.adj_sub huv) := rfl
      have hM1 : (e1 : Sym2 V) ∈ M.edgeSet := huv
      have hM'1 : (e1 : Sym2 V) ∉ M'.edgeSet := by
        rw [hM'e]
        rintro (⟨_, h, _⟩ | h | h)
        · exact h rfl
        · exact he1_ne_f1 h
        · exact he1_ne_f2 h
      simp [he1_e2, he1_f1, he1_f2, hM1, hM'1, hc1]
    · by_cases h2 : e = e2
      · subst h2
        have hc2 : c e2 = c.get x y (M.adj_sub hxy) := rfl
        have hM2 : (e2 : Sym2 V) ∈ M.edgeSet := hxy
        have hM'2 : (e2 : Sym2 V) ∉ M'.edgeSet := by
          rw [hM'e]
          rintro (⟨_, _, h⟩ | h | h)
          · exact h rfl
          · exact he2_ne_f1 h
          · exact he2_ne_f2 h
        simp [he1_e2.symm, he2_f1, he2_f2, hM2, hM'2, hc2]
      · by_cases h3 : e = f1
        · subst h3
          have hf1' : c f1 = c.get u x hux := rfl
          have hM3 : (f1 : Sym2 V) ∉ M.edgeSet := hf1_notMem
          have hM'3 : (f1 : Sym2 V) ∈ M'.edgeSet := hM'e.mpr (Or.inr (Or.inl rfl))
          simp [he1_f1.symm, he2_f1.symm, hf1_f2, hM3, hM'3, hf1']
        · by_cases h4 : e = f2
          · subst h4
            have hf2' : c f2 = c.get v y hvy := rfl
            have hM4 : (f2 : Sym2 V) ∉ M.edgeSet := hf2_notMem
            have hM'4 : (f2 : Sym2 V) ∈ M'.edgeSet := hM'e.mpr (Or.inr (Or.inr rfl))
            simp [he1_f2.symm, he2_f2.symm, hf1_f2.symm, hM4, hM'4, hf2']
          · have hs1 : (e : Sym2 V) ≠ s(u, v) := fun h ↦ h1 (Subtype.ext h)
            have hs2 : (e : Sym2 V) ≠ s(x, y) := fun h ↦ h2 (Subtype.ext h)
            have hs3 : (e : Sym2 V) ≠ s(u, x) := fun h ↦ h3 (Subtype.ext h)
            have hs4 : (e : Sym2 V) ≠ s(v, y) := fun h ↦ h4 (Subtype.ext h)
            have heqv : (e : Sym2 V) ∈ M'.edgeSet ↔ (e : Sym2 V) ∈ M.edgeSet := by
              rw [hM'e]
              exact ⟨fun h ↦ h.elim (fun ⟨hm, _⟩ ↦ hm)
                (fun h' ↦ h'.elim (fun h1 ↦ absurd h1 hs3) (fun h2 ↦ absurd h2 hs4)),
                fun hm ↦ Or.inl ⟨hm, hs1, hs2⟩⟩
            simp [h1, h2, h3, h4, heqv]
  have hind : ∀ (e₀ : (⊤ : SimpleGraph V).edgeSet) (P : Prop) [Decidable P],
      (∑ e : (⊤ : SimpleGraph V).edgeSet, if e = e₀ ∧ P then (1 : ℤ) else 0) =
        if P then 1 else 0 := fun e₀ P _ ↦ by
    by_cases hP : P <;> simp [hP]
  rw [sub_eq_iff_eq_add] at hsum_diff
  rw [hsum_diff]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hind]
  ring

/-- Quantitative quadratic-weight change under a 2-edge swap (`\label{claim:swap}`,
`main.tex:L148-162`): `g(M') + 2 * (w_M(uv) + w_M(xy) - w_M(ux) - w_M(vy) - 4) ≤ g(M)`. -/
theorem claim_swap_ineq (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) {u v x y : V} (huv : M.Adj u v)
    (hxy : M.Adj x y) (hne : s(u, v) ≠ s(x, y)) (hux : u ≠ x) (hvy : v ≠ y) :
    (c.matchingWeightSqSum (swapMatching M u v x y) : ℤ) +
        2 * ((c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) : ℤ) +
          c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy)) -
          c.subgraphEdgeCount M (c.get u x hux) -
          c.subgraphEdgeCount M (c.get v y hvy) - 4) ≤
      c.matchingWeightSqSum M := by
  let _ : Fintype K := Fintype.ofFinite K
  let M' := swapMatching M u v x y
  let c1 := c.get u v (M.adj_sub huv)
  let c2 := c.get x y (M.adj_sub hxy)
  let d1 := c.get u x hux
  let d2 := c.get v y hvy
  let m : K → ℤ := fun i ↦ (c.subgraphEdgeCount M i : ℤ)
  let a : K → ℤ := fun i ↦ (if d1 = i then 1 else 0) + (if d2 = i then 1 else 0)
  let b : K → ℤ := fun i ↦ (if c1 = i then 1 else 0) + (if c2 = i then 1 else 0)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> norm_num
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦ by dsimp [b]; split_ifs <;> norm_num
  have hm' : ∀ i : K, (c.subgraphEdgeCount M' i : ℤ) = m i + (a i - b i) := fun i ↦ by
    have h := subgraphEdgeCount_swapMatching c hM huv hxy hne hux hvy i
    change (c.subgraphEdgeCount M' i : ℤ) = _ at h
    rw [h]
    dsimp [m, a, b, c1, c2, d1, d2]
    ring
  have hgM' : (c.matchingWeightSqSum M' : ℤ) = ∑ i : K, (m i + (a i - b i)) ^ 2 := by
    rw [c.matchingWeightSqSum_eq_sum_sq M']
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm' i]
  have hgM : (c.matchingWeightSqSum M : ℤ) = ∑ i : K, m i ^ 2 := by
    rw [c.matchingWeightSqSum_eq_sum_sq M]
    push_cast
    rfl
  have hsum_ma : ∑ i : K, m i * a i = m d1 + m d2 := by
    simp only [a, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_mb : ∑ i : K, m i * b i = m c1 + m c2 := by
    simp only [b, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_pair : ∀ p q : K,
      ∑ i : K, ((if p = i then (1 : ℤ) else 0) + (if q = i then 1 else 0)) ^ 2 ≤ 4 := by
    intro p q
    calc ∑ i : K, ((if p = i then (1 : ℤ) else 0) + (if q = i then 1 else 0)) ^ 2
        = ∑ i : K, ((if p = i then (1 : ℤ) else 0) + (if q = i then 1 else 0) +
            2 * (if p = i ∧ q = i then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : p = i
          · by_cases h2 : q = i <;> simp [h1, h2]
          · by_cases h2 : q = i <;> simp [h1, h2]
      _ = 2 + 2 * (if p = q then (1 : ℤ) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
          by_cases hpq : p = q
          · rw [hpq]
            simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          · have h0 : (∑ i : K, if p = i ∧ q = i then (1 : ℤ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                simp [show ¬(p = i ∧ q = i) from fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)]
            rw [h0]
            simp [hpq]
      _ ≤ 4 := by split_ifs <;> norm_num
  have hsum_diff2 : ∑ i : K, (a i - b i) ^ 2 ≤ 8 := by
    calc ∑ i : K, (a i - b i) ^ 2
        ≤ ∑ i : K, (a i ^ 2 + b i ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h2ab : 0 ≤ 2 * a i * b i := mul_nonneg (mul_nonneg (by norm_num) (ha_nonneg i))
            (hb_nonneg i)
          linarith [show (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * a i * b i by ring]
      _ = (∑ i : K, a i ^ 2) + ∑ i : K, b i ^ 2 := Finset.sum_add_distrib
      _ ≤ 4 + 4 := add_le_add (hsum_pair d1 d2) (hsum_pair c1 c2)
      _ = 8 := by norm_num
  have hexp : ∑ i : K, (m i + (a i - b i)) ^ 2 =
      (∑ i : K, m i ^ 2) + 2 * ((∑ i : K, m i * a i) - (∑ i : K, m i * b i)) +
        ∑ i : K, (a i - b i) ^ 2 := by
    calc ∑ i : K, (m i + (a i - b i)) ^ 2
        = ∑ i : K, (m i ^ 2 + 2 * (m i * a i - m i * b i) + (a i - b i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : K, m i ^ 2) + 2 * ((∑ i : K, m i * a i) - (∑ i : K, m i * b i)) +
            ∑ i : K, (a i - b i) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hgM', hgM, hexp, hsum_ma, hsum_mb]
  linarith

/-- Swapping `{u, v}` and `{x, y}` strictly decreases `c.matchingWeightSqSum` whenever
`w_M(ux) + w_M(vy) + 4 < w_M(uv) + w_M(xy)` (`\label{claim:swap}`, `main.tex:L148-152`). -/
theorem claim_swap (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) {u v x y : V} (huv : M.Adj u v)
    (hxy : M.Adj x y) (hne : s(u, v) ≠ s(x, y)) (hux : u ≠ x) (hvy : v ≠ y)
    (hlt : c.subgraphEdgeCount M (c.get u x hux) + c.subgraphEdgeCount M (c.get v y hvy) + 4 <
      c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) +
        c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy))) :
    c.matchingWeightSqSum (swapMatching M u v x y) < c.matchingWeightSqSum M := by
  have hineq := claim_swap_ineq c hM huv hxy hne hux hvy
  omega

end ClaimSwap

section SwapNonvacuity

private def k6SwapColor (u v : Fin 6) : Fin 3 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5) ∨
      (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 5) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 5) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 4) then 1
  else 2

private def k6SwapLabeling : TopEdgeLabeling (Fin 6) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦ k6SwapColor u v)
    (fun u v _ ↦ by simp [k6SwapColor, min_comm, max_comm])

private def k6MonoPartner (u : Fin 6) : Fin 6 :=
  ![1, 0, 3, 2, 5, 4] u

private def k6MonoMatching : (⊤ : SimpleGraph (Fin 6)).Subgraph where
  verts := Set.univ
  Adj u v := k6MonoPartner u = v
  adj_sub {u v} h := by
    fin_cases u
    all_goals fin_cases v
    all_goals revert h
    all_goals decide
  edge_vert _ := Set.mem_univ _
  symm.symm u v h := by
    fin_cases u
    all_goals fin_cases v
    all_goals simp_all [k6MonoPartner]

private instance instDecidableRelK6MonoMatchingAdj : DecidableRel k6MonoMatching.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (k6MonoPartner u = v))

/-- Concrete joint-hypothesis nonvacuity witness on `K_6` (`n = 1, k = 3`) for `claim_swap` and
`claim_swap_ineq`: a colour-balanced `3`-colouring and monochromatic perfect matching admitting a
genuine contradicting 2-edge swap (`0 + 0 + 4 < 3 + 3`) that strictly reduces
`matchingWeightSqSum` from `9` to `3`. -/
theorem nonvacuity_claim_swap :
    ∃ (c : TopEdgeLabeling (Fin 6) (Fin 3)) (M : (⊤ : SimpleGraph (Fin 6)).Subgraph)
      (u v x y : Fin 6) (huv : M.Adj u v) (hxy : M.Adj x y) (hux : u ≠ x) (hvy : v ≠ y),
      c.IsColorBalanced ∧ M.IsPerfectMatching ∧ s(u, v) ≠ s(x, y) ∧
        ∀ [DecidableRel M.Adj],
          c.subgraphEdgeCount M (c.get u x hux) + c.subgraphEdgeCount M (c.get v y hvy) + 4 <
            c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) +
              c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy)) ∧
          c.matchingWeightSqSum (swapMatching M u v x y) < c.matchingWeightSqSum M := by
  have he : ∀ j : Fin 3, k6SwapLabeling.edgeCount j = 5 := by
    intro j
    rw [EdgeLabeling.edgeCount_def]
    fin_cases j <;> decide
  have hc : k6SwapLabeling.IsColorBalanced :=
    (EdgeLabeling.isColorBalanced_iff k6SwapLabeling).mpr fun a b ↦ (he a).trans (he b).symm
  have hM : k6MonoMatching.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro a
    fin_cases a <;> exact ⟨_, rfl, fun w (hw : k6MonoPartner _ = w) ↦ hw.symm⟩
  have huv : k6MonoMatching.Adj 0 1 := rfl
  have hxy : k6MonoMatching.Adj 2 3 := rfl
  have hne : s((0 : Fin 6), 1) ≠ s(2, 3) := by decide
  have hux : (0 : Fin 6) ≠ 2 := by decide
  have hvy : (1 : Fin 6) ≠ 3 := by decide
  refine ⟨k6SwapLabeling, k6MonoMatching, 0, 1, 2, 3, huv, hxy, hux, hvy, hc, hM, hne,
    fun [dM : DecidableRel k6MonoMatching.Adj] ↦ ?_⟩
  obtain rfl := Subsingleton.elim dM instDecidableRelK6MonoMatchingAdj
  have hlt :
      k6SwapLabeling.subgraphEdgeCount k6MonoMatching (k6SwapLabeling.get 0 2 hux) +
          k6SwapLabeling.subgraphEdgeCount k6MonoMatching (k6SwapLabeling.get 1 3 hvy) + 4 <
        k6SwapLabeling.subgraphEdgeCount k6MonoMatching
            (k6SwapLabeling.get 0 1 (k6MonoMatching.adj_sub huv)) +
          k6SwapLabeling.subgraphEdgeCount k6MonoMatching
            (k6SwapLabeling.get 2 3 (k6MonoMatching.adj_sub hxy)) := by
    have hc01 : k6SwapLabeling.get 0 1 (k6MonoMatching.adj_sub huv) = 0 := rfl
    have hc23 : k6SwapLabeling.get 2 3 (k6MonoMatching.adj_sub hxy) = 0 := rfl
    have hc02 : k6SwapLabeling.get 0 2 hux = 1 := rfl
    have hc13 : k6SwapLabeling.get 1 3 hvy = 2 := rfl
    rw [hc01, hc23, hc02, hc13]
    simp only [EdgeLabeling.subgraphEdgeCount_def]
    decide
  exact ⟨hlt, claim_swap k6SwapLabeling hM huv hxy hne hux hvy hlt⟩

end SwapNonvacuity

section Minimizer

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- Predicate asserting that a subgraph `M` admits no contradicting 2-edge swap under `c`. -/
def HasNoContradictingSwap (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph)
    [DecidableRel M.Adj] : Prop :=
  ∀ {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y), s(u, v) ≠ s(x, y) →
    ∀ (hux : u ≠ x) (hvy : v ≠ y),
    c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) +
        c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy)) ≤
      c.subgraphEdgeCount M (c.get u x hux) +
        c.subgraphEdgeCount M (c.get v y hvy) + 4

/-- Definitional expansion of `HasNoContradictingSwap`. -/
theorem hasNoContradictingSwap_def (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph)
    [DecidableRel M.Adj] :
    HasNoContradictingSwap c M =
      (∀ {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y), s(u, v) ≠ s(x, y) →
        ∀ (hux : u ≠ x) (hvy : v ≠ y),
        c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) +
            c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy)) ≤
          c.subgraphEdgeCount M (c.get u x hux) +
            c.subgraphEdgeCount M (c.get v y hvy) + 4) := by
  rfl

/-- Logical characterization of `HasNoContradictingSwap`. -/
theorem hasNoContradictingSwap_iff (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph)
    [DecidableRel M.Adj] :
    HasNoContradictingSwap c M ↔
      ∀ {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y), s(u, v) ≠ s(x, y) →
        ∀ (hux : u ≠ x) (hvy : v ≠ y),
        c.subgraphEdgeCount M (c.get u v (M.adj_sub huv)) +
            c.subgraphEdgeCount M (c.get x y (M.adj_sub hxy)) ≤
          c.subgraphEdgeCount M (c.get u x hux) +
            c.subgraphEdgeCount M (c.get v y hvy) + 4 := by
  exact Iff.rfl

/-- Every clique on `2 * k * n` vertices (`1 ≤ n`, `1 ≤ k`) admits a perfect matching minimizing
`c.matchingWeightSqSum`, and any such minimizer satisfies `HasNoContradictingSwap c M`. -/
theorem exists_min_weightSqSum_perfectMatching [Finite K] {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (c : TopEdgeLabeling V K) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        (∀ M' : (⊤ : SimpleGraph V).Subgraph, M'.IsPerfectMatching →
          ∀ [DecidableRel M.Adj] [DecidableRel M'.Adj],
            c.matchingWeightSqSum M ≤ c.matchingWeightSqSum M') ∧
        ∀ [DecidableRel M.Adj], HasNoContradictingSwap c M := by
  classical
  have heven : Even (Fintype.card V) := ⟨k * n, by rw [hV]; ring⟩
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  have hpos : 0 < Fintype.card V - 1 := by
    rw [hV, mul_assoc]
    have : 1 ≤ k * n := Nat.mul_pos hk hn
    omega
  obtain ⟨μ, hμ, -⟩ :=
    SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor ⟨0, hpos⟩)
  let M₀ : (⊤ : SimpleGraph V).Subgraph := hμ.toSubgraph
  have hM₀ : M₀.IsPerfectMatching := hμ.isPerfectMatching_toSubgraph
  let P : ℕ → Prop := fun w ↦
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧ ∀ [DecidableRel M.Adj], c.matchingWeightSqSum M = w
  have hex : ∃ w, P w := ⟨c.matchingWeightSqSum M₀, M₀, hM₀, fun [DecidableRel _] ↦
    c.matchingWeightSqSum_congr_decidable M₀ _ _⟩
  obtain ⟨M, hM, hMw⟩ := Nat.find_spec hex
  have hmin : ∀ M' : (⊤ : SimpleGraph V).Subgraph, M'.IsPerfectMatching →
      ∀ [DecidableRel M.Adj] [DecidableRel M'.Adj],
        c.matchingWeightSqSum M ≤ c.matchingWeightSqSum M' := by
    intro M' hM' _ _
    have hP' : P (c.matchingWeightSqSum M') := ⟨M', hM', fun [DecidableRel _] ↦
      c.matchingWeightSqSum_congr_decidable M' _ _⟩
    rw [hMw]
    exact Nat.find_min' hex hP'
  refine ⟨M, hM, hmin, fun [DecidableRel M.Adj] ↦ ?_⟩
  rw [hasNoContradictingSwap_iff]
  intro u v x y huv hxy hne hux hvy
  by_contra! hlt
  have hdec : c.matchingWeightSqSum (swapMatching M u v x y) < c.matchingWeightSqSum M :=
    claim_swap c hM huv hxy hne hux hvy hlt
  have hle : c.matchingWeightSqSum M ≤ c.matchingWeightSqSum (swapMatching M u v x y) :=
    hmin (swapMatching M u v x y) (swapMatching_isPerfectMatching hM huv hxy hne)
  omega

end Minimizer

section WarmUp

section

variable {V K : Type*} [Fintype V] [DecidableEq V] [Finite K] [DecidableEq K]

private lemma sum_edgeW_partner_eq_two_mul_matchingWeightSqSum (c : TopEdgeLabeling V K)
    {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (μ : V → V) (hμ_adj : ∀ u, M.Adj u (μ u)) (hμ_uniq : ∀ u v, M.Adj u v → v = μ u) :
    ∑ u : V, c.subgraphEdgeCount M (c.get u (μ u) (M.adj_sub (hμ_adj u))) =
      2 * c.matchingWeightSqSum M := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hsum_i : ∀ i : K,
      ∑ u : V, (if c.get u (μ u) (M.adj_sub (hμ_adj u)) = i then 1 else 0) =
        2 * c.subgraphEdgeCount M i := by
    intro i
    rw [← c.sum_degree_inf_labelGraph_eq_two_mul_subgraphEdgeCount M i]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (M.spanningCoe ⊓ c.labelGraph i).neighborFinset u =
        if c.get u (μ u) (M.adj_sub (hμ_adj u)) = i then {μ u} else ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.inf_adj, Subgraph.spanningCoe_adj,
        EdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]
      split_ifs with hcol
      · rw [Finset.mem_singleton]
        refine ⟨fun ⟨hm, _⟩ ↦ hμ_uniq u w hm, fun hw ↦ ?_⟩
        subst hw
        exact ⟨hμ_adj u, M.adj_sub (hμ_adj u), hcol⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro hm ⟨_, hcol'⟩
        have hw : w = μ u := hμ_uniq u w hm
        subst hw
        exact hcol hcol'
    rw [hsub]
    split_ifs <;> simp
  calc ∑ u : V, c.subgraphEdgeCount M (c.get u (μ u) (M.adj_sub (hμ_adj u)))
      = ∑ u : V, ∑ i : K,
          if c.get u (μ u) (M.adj_sub (hμ_adj u)) = i then c.subgraphEdgeCount M i else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by simp
    _ = ∑ i : K, ∑ u : V,
          if c.get u (μ u) (M.adj_sub (hμ_adj u)) = i then c.subgraphEdgeCount M i else 0 :=
        Finset.sum_comm
    _ = ∑ i : K, (∑ u : V,
          if c.get u (μ u) (M.adj_sub (hμ_adj u)) = i then 1 else 0) * c.subgraphEdgeCount M i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    _ = ∑ i : K, (2 * c.subgraphEdgeCount M i) * c.subgraphEdgeCount M i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsum_i i]
    _ = 2 * ∑ i : K, (c.subgraphEdgeCount M i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 2 * c.matchingWeightSqSum M := by rw [c.matchingWeightSqSum_eq_sum_sq M]

end

private lemma warmUp_total_edgeW {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] {n k : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k * n)
    (hK : Fintype.card K = k) (hc : c.IsColorBalanced)
    (hM_sum : ∑ i : K, c.subgraphEdgeCount M i = k * n) :
    ∑ u : V, ∑ x : V,
        (if h : u ≠ x then c.subgraphEdgeCount M (c.get u x h) else 0) =
      2 * n * (2 * n * k - 1) * (k * n) := by
  let edgeW : V → V → ℕ := fun a b ↦
    if h : a ≠ b then c.subgraphEdgeCount M (c.get a b h) else 0
  have hedgeW_self : ∀ a : V, edgeW a a = 0 := fun a ↦
    dite_eq_right_iff.mpr fun h ↦ absurd rfl h
  have hbal_cnt : ∀ i : K, c.edgeCount i = n * (2 * n * k - 1) := by
    have hV' : Fintype.card V = 2 * n * k := by rw [hV]; ring
    exact (TopEdgeLabeling.isColorBalanced_iff_forall_edgeCount_eq c hV' hK hk).mp hc
  have hpt : ∀ u x : V, edgeW u x =
      ∑ i : K, if (c.labelGraph i).Adj u x then c.subgraphEdgeCount M i else 0 := by
    intro u x
    by_cases hux : u ≠ x
    · dsimp only [edgeW]
      split_ifs
      symm
      calc ∑ i : K, (if (c.labelGraph i).Adj u x then c.subgraphEdgeCount M i else 0)
          = ∑ i : K, (if c.get u x hux = i then c.subgraphEdgeCount M i else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hiff : (c.labelGraph i).Adj u x ↔ c.get u x hux = i := by
              rw [EdgeLabeling.labelGraph_adj]
              exact ⟨fun ⟨_, hc'⟩ ↦ hc', fun hc' ↦ ⟨hux, hc'⟩⟩
            exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
        _ = c.subgraphEdgeCount M (c.get u x hux) := by simp
    · push Not at hux
      subst hux
      rw [hedgeW_self]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by simp
  have hdeg_i : ∀ i : K,
      ∑ u : V, ∑ x : V, (if (c.labelGraph i).Adj u x then 1 else 0) = 2 * c.edgeCount i := by
    intro i
    rw [EdgeLabeling.edgeCount_def, ← (c.labelGraph i).sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnbr : (c.labelGraph i).neighborFinset u =
        Finset.univ.filter (fun x ↦ (c.labelGraph i).Adj u x) := by
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_filter]
  calc ∑ u : V, ∑ x : V, edgeW u x
      = ∑ u : V, ∑ x : V,
          ∑ i : K, if (c.labelGraph i).Adj u x then c.subgraphEdgeCount M i else 0 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ hpt u x
    _ = ∑ u : V, ∑ i : K, ∑ x : V,
          if (c.labelGraph i).Adj u x then c.subgraphEdgeCount M i else 0 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ i : K, ∑ u : V, ∑ x : V,
          if (c.labelGraph i).Adj u x then c.subgraphEdgeCount M i else 0 := Finset.sum_comm
    _ = ∑ i : K, (∑ u : V, ∑ x : V, if (c.labelGraph i).Adj u x then 1 else 0) *
          c.subgraphEdgeCount M i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = ∑ i : K, (2 * c.edgeCount i) * c.subgraphEdgeCount M i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdeg_i i]
    _ = (2 * n * (2 * n * k - 1)) * ∑ i : K, c.subgraphEdgeCount M i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hbal_cnt i]; ring
    _ = 2 * n * (2 * n * k - 1) * (k * n) := by rw [hM_sum]

private lemma warmUp_doubleCount_ineq {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) (hno : HasNoContradictingSwap c M)
    {n k : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    (hc : c.IsColorBalanced) (hM_sum : ∑ i : K, c.subgraphEdgeCount M i = k * n) :
    2 * c.matchingWeightSqSum M ≤ 2 * n * (2 * n * k - 1) * (k * n) ∧
      16 * (k * n - 1) * c.matchingWeightSqSum M ≤
        4 * (2 * n * (2 * n * k - 1) * (k * n) - 2 * c.matchingWeightSqSum M) +
          32 * k * n * (k * n - 1) := by
  rw [hasNoContradictingSwap_iff] at hno
  have hM' := (Subgraph.isPerfectMatching_iff.mp hM)
  let μ : V → V := fun u ↦ (hM' u).choose
  have hμ_adj : ∀ u : V, M.Adj u (μ u) := fun u ↦ (hM' u).choose_spec.1
  have hμ_uniq : ∀ u v : V, M.Adj u v → v = μ u := fun u v huv ↦ (hM' u).choose_spec.2 v huv
  have hμ_inv : Function.Involutive μ := fun u ↦ (hμ_uniq (μ u) u (hμ_adj u).symm).symm
  have hμ_ne : ∀ u : V, μ u ≠ u := fun u ↦ (M.adj_sub (hμ_adj u)).symm
  let eμ : V ≃ V := hμ_inv.toPerm μ
  have heμ_apply : ∀ u : V, eμ u = μ u := fun _ ↦ rfl
  let edgeW : V → V → ℕ := fun a b ↦
    if h : a ≠ b then c.subgraphEdgeCount M (c.get a b h) else 0
  have hedgeW_self : ∀ a : V, edgeW a a = 0 := fun a ↦
    dite_eq_right_iff.mpr fun h ↦ absurd rfl h
  have hpair_ineq : ∀ u x : V, x ≠ u → x ≠ μ u →
      2 * (edgeW u (μ u) + edgeW x (μ x)) ≤
        edgeW u x + edgeW u (μ x) + edgeW (μ u) x + edgeW (μ u) (μ x) + 8 := by
    intro u x hxu hxmu
    have huv : M.Adj u (μ u) := hμ_adj u
    have hxy : M.Adj x (μ x) := hμ_adj x
    have hne : s(u, μ u) ≠ s(x, μ x) := fun heq ↦ by
      have hmem : x ∈ s(u, μ u) := heq ▸ Sym2.mem_mk_left x (μ x)
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    have hne' : s(u, μ u) ≠ s(μ x, x) := fun h ↦ hne (by simpa [Sym2.eq_swap] using h)
    have hux : u ≠ x := hxu.symm
    have hvy : μ u ≠ μ x := fun h ↦ hxu (hμ_inv.injective h).symm
    have huy : u ≠ μ x := fun h ↦ hxmu (calc
      x = μ (μ x) := (hμ_inv x).symm
      _ = μ u := congrArg μ h.symm)
    have hvx : μ u ≠ x := hxmu.symm
    have hi1 := hno huv hxy hne hux hvy
    have hi2 := hno huv hxy.symm hne' huy hvx
    have hw1 : c.subgraphEdgeCount M (c.get u (μ u) (M.adj_sub huv)) = edgeW u (μ u) := by
      simp [edgeW, (hμ_ne u).symm]
    have hw2 : c.subgraphEdgeCount M (c.get x (μ x) (M.adj_sub hxy)) = edgeW x (μ x) := by
      simp [edgeW, (hμ_ne x).symm]
    have hw2' : c.subgraphEdgeCount M (c.get (μ x) x (M.adj_sub hxy.symm)) = edgeW x (μ x) := by
      rw [EdgeLabeling.get_comm, hw2]
    have hw3 : c.subgraphEdgeCount M (c.get u x hux) = edgeW u x := by simp [edgeW, hux]
    have hw4 : c.subgraphEdgeCount M (c.get (μ u) (μ x) hvy) = edgeW (μ u) (μ x) := by
      simp [edgeW, hvy]
    have hw5 : c.subgraphEdgeCount M (c.get u (μ x) huy) = edgeW u (μ x) := by simp [edgeW, huy]
    have hw6 : c.subgraphEdgeCount M (c.get (μ u) x hvx) = edgeW (μ u) x := by simp [edgeW, hvx]
    omega
  have hsum_ineq :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then 2 * (edgeW u (μ u) + edgeW x (μ x)) else 0) ≤
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then
        edgeW u x + edgeW u (μ x) + edgeW (μ u) x + edgeW (μ u) (μ x) + 8 else 0) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun x _ ↦ by
      split_ifs with h
      · exact hpair_ineq u x h.1 h.2
      · exact le_rfl
  have hcard_S : ∀ u : V, #{x : V | x ≠ u ∧ x ≠ μ u} = 2 * (k * n - 1) := by
    intro u
    have heq : Finset.univ.filter (fun x : V ↦ x ≠ u ∧ x ≠ μ u) =
        (Finset.univ.erase u).erase (μ u) := by
      ext x
      simp [and_comm]
    have hV' : Fintype.card V = 2 * (k * n) := by rw [hV, mul_assoc]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hμ_ne u, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV']
    omega
  have hpartner : ∑ u : V, edgeW u (μ u) = 2 * c.matchingWeightSqSum M := by
    have hcongr : ∑ u : V, edgeW u (μ u) =
        ∑ u : V, c.subgraphEdgeCount M (c.get u (μ u) (M.adj_sub (hμ_adj u))) :=
      Finset.sum_congr rfl fun u _ ↦ by simp [edgeW, (hμ_ne u).symm]
    rw [hcongr]
    exact sum_edgeW_partner_eq_two_mul_matchingWeightSqSum c μ hμ_adj hμ_uniq
  have hLHS1 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ u) else 0) =
        4 * (k * n - 1) * c.matchingWeightSqSum M := by
    calc ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ u) else 0)
        = ∑ u : V, #{x : V | x ≠ u ∧ x ≠ μ u} * edgeW u (μ u) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ u : V, 2 * (k * n - 1) * edgeW u (μ u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hcard_S u]
      _ = 2 * (k * n - 1) * ∑ u : V, edgeW u (μ u) := by rw [Finset.mul_sum]
      _ = 4 * (k * n - 1) * c.matchingWeightSqSum M := by rw [hpartner]; ring
  have hcond_symm : ∀ u x : V, (x ≠ u ∧ x ≠ μ u) ↔ (u ≠ x ∧ u ≠ μ x) := fun u x ↦ by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1.symm, fun h ↦ h2 (by rw [h, hμ_inv x])⟩
    · exact ⟨h1.symm, fun h ↦ h2 (by rw [h, hμ_inv u])⟩
  have hLHS2 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0) =
        4 * (k * n - 1) * c.matchingWeightSqSum M := by
    calc ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0)
        = ∑ x : V, ∑ u : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0) := Finset.sum_comm
      _ = ∑ x : V, ∑ u : V, (if u ≠ x ∧ u ≠ μ x then edgeW x (μ x) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ by
            simp only [hcond_symm u x]
      _ = 4 * (k * n - 1) * c.matchingWeightSqSum M := hLHS1
  have hLHS :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then 2 * (edgeW u (μ u) + edgeW x (μ x)) else 0) =
        16 * (k * n - 1) * c.matchingWeightSqSum M := by
    have hsplit :
        ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then 2 * (edgeW u (μ u) + edgeW x (μ x)) else 0) =
          2 * ((∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ u) else 0)) +
            ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0)) := by
      calc ∑ u : V, ∑ x : V,
              (if x ≠ u ∧ x ≠ μ u then 2 * (edgeW u (μ u) + edgeW x (μ x)) else 0)
          = ∑ u : V, ((2 * ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ u) else 0)) +
              2 * ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        _ = 2 * ((∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ u) else 0)) +
              ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW x (μ x) else 0)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    rw [hsplit, hLHS1, hLHS2]
    ring
  have htotal_W : ∑ u : V, ∑ x : V, edgeW u x = 2 * n * (2 * n * k - 1) * (k * n) :=
    warmUp_total_edgeW c hk hV hK hc hM_sum
  have hsum_all_split :
      ∑ u : V, ∑ x : V, edgeW u x =
        (∑ u : V, edgeW u (μ u)) +
          ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdecomp : ∑ x : V, edgeW u x =
        ∑ x : V, (if x = u ∨ x = μ u then edgeW u x else 0) +
          ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxu : x = u
      · simp [hxu]
      · by_cases hxmu : x = μ u <;> simp [hxu, hxmu]
    have hpart : ∑ x : V, (if x = u ∨ x = μ u then edgeW u x else 0) = edgeW u (μ u) := by
      calc ∑ x : V, (if x = u ∨ x = μ u then edgeW u x else 0)
          = ∑ x : V, (if x = μ u then edgeW u (μ u) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxu : x = u
            · subst hxu; simp [(hμ_ne x).symm, hedgeW_self x]
            · by_cases hxmu : x = μ u
              · subst hxmu; simp [hxu]
              · simp [hxu, hxmu]
        _ = edgeW u (μ u) := by simp
    rw [hdecomp, hpart]
  have hRHS1 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) =
        2 * n * (2 * n * k - 1) * (k * n) - 2 * c.matchingWeightSqSum M := by omega
  have hpartner_le : 2 * c.matchingWeightSqSum M ≤ 2 * n * (2 * n * k - 1) * (k * n) := by omega
  have hRHS2_u : ∀ u : V,
      ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ x) else 0) =
        ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) := fun u ↦ by
    refine Fintype.sum_equiv eμ
      (fun x ↦ if x ≠ u ∧ x ≠ μ u then edgeW u (μ x) else 0)
      (fun x ↦ if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) fun x ↦ ?_
    have heqv : (x ≠ u ∧ x ≠ μ u) ↔ (μ x ≠ u ∧ μ x ≠ μ u) := by
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨fun h ↦ h2 (by rw [← h, hμ_inv x]), fun h ↦ h1 (hμ_inv.injective h)⟩
      · exact ⟨fun h ↦ h2 (by rw [h]), fun h ↦ h1 (by rw [h, hμ_inv u])⟩
    simp only [heμ_apply]
    exact ite_congr (propext heqv) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hRHS2 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ x) else 0) =
        ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) :=
    Finset.sum_congr rfl fun u _ ↦ hRHS2_u u
  have hRHS3 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) x else 0) =
        ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) := by
    refine Fintype.sum_equiv eμ
      (fun u ↦ ∑ x : V, if x ≠ u ∧ x ≠ μ u then edgeW (μ u) x else 0)
      (fun u ↦ ∑ x : V, if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) fun u ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heqv : (x ≠ u ∧ x ≠ μ u) ↔ (x ≠ μ u ∧ x ≠ μ (μ u)) := by
      rw [hμ_inv u]
      exact and_comm
    simp only [heμ_apply]
    exact ite_congr (propext heqv) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hRHS4 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) (μ x) else 0) =
        ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0) := by
    have hstep :
        ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) (μ x) else 0) =
          ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) x else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have heqv : ∀ x : V, (x ≠ u ∧ x ≠ μ u) ↔ (x ≠ μ u ∧ x ≠ μ (μ u)) := fun x ↦ by
        rw [hμ_inv u]
        exact and_comm
      calc ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) (μ x) else 0)
          = ∑ x : V, (if x ≠ μ u ∧ x ≠ μ (μ u) then edgeW (μ u) (μ x) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ ite_congr (propext (heqv x)) (fun _ ↦ rfl) (fun _ ↦ rfl)
        _ = ∑ x : V, (if x ≠ μ u ∧ x ≠ μ (μ u) then edgeW (μ u) x else 0) := hRHS2_u (μ u)
        _ = ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) x else 0) :=
            Finset.sum_congr rfl fun x _ ↦
              ite_congr (propext (heqv x).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact hstep.trans hRHS3
  have hRHS5 :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then (8 : ℕ) else 0) =
        32 * k * n * (k * n - 1) := by
    calc ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then (8 : ℕ) else 0)
        = ∑ u : V, #{x : V | x ≠ u ∧ x ≠ μ u} * 8 :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ _u : V, 2 * (k * n - 1) * 8 :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hcard_S u]
      _ = (2 * k * n) * (2 * (k * n - 1) * 8) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hV]
      _ = 32 * k * n * (k * n - 1) := by ring
  have hRHS_split :
      ∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then
          edgeW u x + edgeW u (μ x) + edgeW (μ u) x + edgeW (μ u) (μ x) + 8 else 0) =
        (∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u x else 0)) +
        (∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW u (μ x) else 0)) +
        (∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) x else 0)) +
        (∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then edgeW (μ u) (μ x) else 0)) +
        (∑ u : V, ∑ x : V, (if x ≠ u ∧ x ≠ μ u then (8 : ℕ) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      split_ifs <;> ring
  rw [hLHS, hRHS_split, hRHS2, hRHS3, hRHS4, hRHS1, hRHS5] at hsum_ineq
  refine ⟨hpartner_le, ?_⟩
  have h4 : ∀ a b : ℕ, a + a + a + a + b = 4 * a + b := fun a b ↦ by ring
  rwa [h4] at hsum_ineq

private lemma warmUp_sum_sq_dev_lt {K : Type*} [Fintype K] {n k g : ℕ} (m : K → ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hK : Fintype.card K = k) (hm_sum : ∑ i : K, m i = k * n)
    (hg_eq : g = ∑ i : K, m i ^ 2) (h2g : 2 * g ≤ 2 * n * (2 * n * k - 1) * (k * n))
    (hg_ineq : 16 * (k * n - 1) * g ≤
      4 * (2 * n * (2 * n * k - 1) * (k * n) - 2 * g) + 32 * k * n * (k * n - 1)) :
    ∑ i : K, ((m i : ℤ) - n) ^ 2 < 2 * (k : ℤ) * n := by
  let d : ℤ := 2 * (k : ℤ) * (n : ℤ) - 1
  have hd_pos : 0 < d := by dsimp [d]; nlinarith
  have hkn1 : 1 ≤ k * n := Nat.mul_pos hk hn
  have h2nk1 : 1 ≤ 2 * n * k := by nlinarith
  have hsum_ineq_z :
      16 * ((k : ℤ) * n - 1) * g ≤
        4 * (2 * (n : ℤ) * (2 * (n : ℤ) * k - 1) * (k * n) - 2 * g) +
          32 * k * n * ((k : ℤ) * n - 1) := by
    have htmp : ((16 * (k * n - 1) * g : ℕ) : ℤ) ≤
        ((4 * (2 * n * (2 * n * k - 1) * (k * n) - 2 * g) + 32 * k * n * (k * n - 1) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hg_ineq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hkn1, Nat.cast_sub h2g, Nat.cast_sub h2nk1] at htmp
    linarith
  have hgM_z8 : 8 * d * (g : ℤ) ≤ 8 * ((k : ℤ) * n * n * d + 4 * k * n * ((k : ℤ) * n - 1)) := by
    dsimp [d] at *
    linarith [show (8 * (2 * (k : ℤ) * n - 1) : ℤ) * g =
        16 * ((k : ℤ) * n - 1) * g + 8 * g by ring,
      show 8 * ((k : ℤ) * n * n * (2 * (k : ℤ) * n - 1) + 4 * k * n * ((k : ℤ) * n - 1)) =
        8 * (n : ℤ) * (2 * (n : ℤ) * k - 1) * (k * n) + 32 * k * n * ((k : ℤ) * n - 1) by ring]
  have hgM_z : d * (g : ℤ) ≤ (k : ℤ) * n * n * d + 4 * k * n * ((k : ℤ) * n - 1) := by linarith
  have hsum_sq_dev : ∑ i : K, ((m i : ℤ) - n) ^ 2 = (g : ℤ) - (k : ℤ) * (n : ℤ) ^ 2 := by
    have h1 : ∑ i : K, ((m i : ℤ) - n) ^ 2 =
        (∑ i : K, (m i : ℤ) ^ 2) - 2 * (n : ℤ) * (∑ i : K, (m i : ℤ)) +
          ∑ _i : K, (n : ℤ) ^ 2 := by
      calc ∑ i : K, ((m i : ℤ) - n) ^ 2
          = ∑ i : K, ((m i : ℤ) ^ 2 - 2 * n * m i + (n : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : K, (m i : ℤ) ^ 2) - 2 * (n : ℤ) * (∑ i : K, (m i : ℤ)) +
              ∑ _i : K, (n : ℤ) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : K, (m i : ℤ) ^ 2 = g := by
      rw [hg_eq]
      push_cast
      rfl
    have h3 : ∑ i : K, (m i : ℤ) = (k : ℤ) * n := by
      have hm_z : ((∑ i : K, m i : ℕ) : ℤ) = ((k * n : ℕ) : ℤ) := congrArg Nat.cast hm_sum
      push_cast at hm_z
      exact hm_z
    have h4 : ∑ _i : K, (n : ℤ) ^ 2 = (k : ℤ) * (n : ℤ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hK, nsmul_eq_mul]
    rw [h1, h2, h3, h4]
    ring
  have hdev_mul_le : d * ∑ i : K, ((m i : ℤ) - n) ^ 2 ≤ 4 * (k : ℤ) * n * ((k : ℤ) * n - 1) := by
    rw [hsum_sq_dev]
    linarith [show d * ((g : ℤ) - (k : ℤ) * (n : ℤ) ^ 2) =
      d * (g : ℤ) - (k : ℤ) * n * n * d by ring]
  have hcmp : 4 * (k : ℤ) * n * ((k : ℤ) * n - 1) < d * (2 * (k : ℤ) * n) := by
    have heq : d * (2 * (k : ℤ) * n) - 4 * (k : ℤ) * n * ((k : ℤ) * n - 1) =
        2 * (k : ℤ) * n := by dsimp [d]; ring
    have hpos : (0 : ℤ) < 2 * (k : ℤ) * n := by positivity
    linarith
  have hmul_lt : d * ∑ i : K, ((m i : ℤ) - n) ^ 2 < d * (2 * (k : ℤ) * n) :=
    hdev_mul_le.trans_lt hcmp
  nlinarith

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Strict uniform warm-up discrepancy bound (`\label{thm:warm-up}`, `main.tex:L114-120` and
`main.tex:L198`): every colour-balanced `k`-edge-colouring of `K_{2kn}` admits a perfect matching
`M` with strict inequality `f(M) < k * √(2 * n)`. -/
theorem thm_warm_up_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          (c.matchingDiscrepancy M n : ℝ) < (k : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
  classical
  obtain ⟨M, hM, -, hno_all⟩ := exists_min_weightSqSum_perfectMatching hn hk hV c
  refine ⟨M, hM, fun [DecidableRel M.Adj] ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnk1 : n * k = 1
  · have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_left hnk1
    have hV1 : Fintype.card V = 2 * n := by rw [hV, hk1, mul_one]
    have hK1 : Fintype.card K = 1 := by rw [hK, hk1]
    have hzero := c.matchingDiscrepancy_eq_zero_of_card_one hV1 hK1 hM
    rw [hzero, Nat.cast_zero]
    exact mul_pos hk_pos (Real.sqrt_pos.mpr (by positivity))
  have hM_sum : ∑ i : K, c.subgraphEdgeCount M i = k * n := by
    have h1 := c.sum_subgraphEdgeCount_eq_card_edgeFinset M
    have h2 := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
    rw [hV, mul_assoc] at h2
    omega
  obtain ⟨h2g, hg_ineq⟩ := warmUp_doubleCount_ineq c hM hno_all hk hV hK hc hM_sum
  have hdev_lt_z := warmUp_sum_sq_dev_lt (fun i : K ↦ c.subgraphEdgeCount M i) hn hk hK hM_sum
    (c.matchingWeightSqSum_eq_sum_sq M) h2g hg_ineq
  have hdev_real :
      ∑ i : K, ((c.subgraphEdgeCount M i : ℝ) - n) ^ 2 < 2 * (k : ℝ) * n := by
    have hcast : ((∑ i : K, ((c.subgraphEdgeCount M i : ℤ) - n) ^ 2 : ℤ) : ℝ) <
        ((2 * (k : ℤ) * n : ℤ) : ℝ) := by
      exact_mod_cast hdev_lt_z
    push_cast at hcast
    exact hcast
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K)
    (fun i : K ↦ |(c.subgraphEdgeCount M i : ℝ) - n|) (fun _ : K ↦ (1 : ℝ))
  have hsum1 : ∑ i : K, |(c.subgraphEdgeCount M i : ℝ) - n| * (1 : ℝ) =
      (c.matchingDiscrepancy M n : ℝ) := by
    rw [c.matchingDiscrepancy_cast_real M n]
    simp only [mul_one]
  have hsum2 : ∑ i : K, (|(c.subgraphEdgeCount M i : ℝ) - n|) ^ 2 < 2 * (k : ℝ) * n := by
    simpa only [sq_abs] using hdev_real
  have hsum3 : ∑ _i : K, (1 : ℝ) ^ 2 = (k : ℝ) := by
    simp [Finset.sum_const, hK]
  rw [hsum1, hsum3] at hcs
  have hsq_lt : (c.matchingDiscrepancy M n : ℝ) ^ 2 <
      ((k : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ 2 := by
    calc (c.matchingDiscrepancy M n : ℝ) ^ 2
        ≤ (∑ i : K, (|(c.subgraphEdgeCount M i : ℝ) - n|) ^ 2) * (k : ℝ) := hcs
      _ < (2 * (k : ℝ) * n) * (k : ℝ) := mul_lt_mul_of_pos_right hsum2 hk_pos
      _ = (k : ℝ) ^ 2 * (2 * (n : ℝ)) := by ring
      _ = (k : ℝ) ^ 2 * (Real.sqrt (2 * (n : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ = ((k : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ 2 := by ring
  by_contra! hge
  have hsq_ge : ((k : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ 2 ≤
      (c.matchingDiscrepancy M n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  linarith

/-- Uniform warm-up discrepancy bound (`\label{thm:warm-up}`, `main.tex:L114-120`): every
colour-balanced `k`-edge-colouring of `K_{2kn}` admits a perfect matching `M` with discrepancy
`f(M) ≤ k * √(2 * n)`. -/
theorem thm_warm_up {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          (c.matchingDiscrepancy M n : ℝ) ≤ (k : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
  obtain ⟨M, hM, hlt⟩ := thm_warm_up_lt hn hk hV hK hc
  exact ⟨M, hM, fun [DecidableRel M.Adj] ↦ (hlt).le⟩

end WarmUp

section Pardey

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Pardey–Rautenbach bound deduced from `thm_warm_up` (`\label{thm:pardey}`, `main.tex:L81-87`):
every colour-balanced `k`-edge-colouring of `K_{2kn}` admits a perfect matching `M` with
`f(M) ≤ 3 * k * √(k * n * log (2 * k))`. -/
theorem thm_pardey {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          (c.matchingDiscrepancy M n : ℝ) ≤
            3 * (k : ℝ) * Real.sqrt ((k : ℝ) * n * Real.log (2 * k)) := by
  obtain ⟨M, hM, hdisc⟩ := thm_warm_up hn hk hV hK hc
  refine ⟨M, hM, fun [DecidableRel M.Adj] ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_le : Real.log 2 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 ≤ Real.log (2 * (k : ℝ)) := by linarith
  have htwo_le : (2 : ℝ) ≤ 9 * ((k : ℝ) * Real.log (2 * k)) := by
    have h9log : (2 : ℝ) ≤ 9 * Real.log (2 * (k : ℝ)) := by linarith
    have hk_mul : 9 * Real.log (2 * (k : ℝ)) ≤ 9 * ((k : ℝ) * Real.log (2 * k)) := by
      have : 1 * (9 * Real.log (2 * (k : ℝ))) ≤ (k : ℝ) * (9 * Real.log (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hk1 (by positivity)
      linarith
    exact h9log.trans hk_mul
  have hrad : 2 * (n : ℝ) ≤ 9 * ((k : ℝ) * n * Real.log (2 * k)) := by
    have hmul := mul_le_mul_of_nonneg_right htwo_le (Nat.cast_nonneg n)
    linarith
  have hsqrt : Real.sqrt (2 * (n : ℝ)) ≤ 3 * Real.sqrt ((k : ℝ) * n * Real.log (2 * k)) := by
    calc Real.sqrt (2 * (n : ℝ))
        ≤ Real.sqrt (9 * ((k : ℝ) * n * Real.log (2 * k))) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (3 ^ 2 * ((k : ℝ) * n * Real.log (2 * k))) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      _ = Real.sqrt (3 ^ 2) * Real.sqrt ((k : ℝ) * n * Real.log (2 * k)) :=
          Real.sqrt_mul (by norm_num) _
      _ = 3 * Real.sqrt ((k : ℝ) * n * Real.log (2 * k)) := by
          rw [Real.sqrt_sq (by norm_num)]
  calc (c.matchingDiscrepancy M n : ℝ)
      ≤ (k : ℝ) * Real.sqrt (2 * (n : ℝ)) := hdisc
    _ ≤ (k : ℝ) * (3 * Real.sqrt ((k : ℝ) * n * Real.log (2 * k))) :=
        mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg k)
    _ = 3 * (k : ℝ) * Real.sqrt ((k : ℝ) * n * Real.log (2 * k)) := by ring

end Pardey

end Papers.arxiv_2410_07993
