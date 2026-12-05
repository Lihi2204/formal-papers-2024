module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel McGuigan, Katherine Pan, "Bipartite
   and Euclidean Gallai-Ramsey Theory", arXiv:2410.07634 (v1), https://arxiv.org/abs/2410.07634v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07634.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Zarankiewicz Bounds and Linear Bipartite Gallai–Ramsey Numbers for $K_{s,t}$

Formalizes Section 2.1 of `arXiv:2410.07634v1` (`\label{lem:zarankiewicz}`, collision Claim, and
`\label{thm:K_st}` in
unoriented and oriented forms) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2410_07634.zarankiewicz_kst_le`
- `Papers.arxiv_2410_07634.size_bound_le`, `Papers.arxiv_2410_07634.size_bound_lt`
- `Papers.arxiv_2410_07634.adj_colors_one_card_lt`,
  `Papers.arxiv_2410_07634.adj_colors_one_card_lt_right`,
  `Papers.arxiv_2410_07634.adj_colors_one_unoriented`
- `Papers.arxiv_2410_07634.pair_same_color_card_le`,
  `Papers.arxiv_2410_07634.hasOrientedRainbowBipartite_of_adj_bounds` (Claim & union bound)
- `Papers.arxiv_2410_07634.bipartite_gallaiRamsey_linear_const`,
  `Papers.arxiv_2410_07634.exists_const_bipartite_gallaiRamsey`,
  `Papers.arxiv_2410_07634.oriented_bipartite_gallaiRamsey_linear`,
  `Papers.arxiv_2410_07634.exists_const_oriented_bipartite_gallaiRamsey`

## Formalization Notes

1. `\label{lem:zarankiewicz}` (`graphnumbers.tex:7-10`): strict `<` with factor `n - t + 1` fails
   at `(m, n, s, t) = (1, 1, 2, 2)` and `(2, 1, 3, 3)`, and even `≤` with `n - t + 1` fails when
   `n < t - 1` and `3 ≤ s` (e.g. `(1, 1, 5, 3)` where `z(1, 1; 5, 3) = 1 > 2 - 4^(1/3)`).
   `zarankiewicz_kst_le` states the unconditional `≤` bound with `n`.
2. `\label{lem:size_bound}` (`graphnumbers.tex:14-17`): strict `>` fails at `t = 1` (e.g.
   `K_{1,1}` with `(m, s, t, k) = (1, 2, 1, 1)`); `size_bound_le` gives `≤` for `2 ≤ s, 1 ≤ t`,
   and `size_bound_lt` gives `<` for `2 ≤ s, 2 ≤ t, 1 ≤ m`.
-/

public section

namespace Papers.arxiv_2410_07634

open Finset

/-! ### 1. Kővári–Sós–Turán and Size Bounds -/

section ZarankiewiczAndSizeBound

/-- Asymmetric Kővári–Sós–Turán bound on `SimpleGraph.zarankiewicz m n s t` for `1 ≤ s, 1 ≤ t`. -/
theorem zarankiewicz_kst_le (m n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (SimpleGraph.zarankiewicz m n s t : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) *
        (m : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) + ((t : ℝ) - 1) * (m : ℝ) := by
  rw [SimpleGraph.zarankiewicz_comm]
  exact SimpleGraph.zarankiewicz_le n m t s ht hs

private lemma degree_inl_eq_card_filter {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph U V)
    (u : U) : H.degree (.inl u) = #{v : V | H.Adj (.inl u) (.inr v)} := by
  classical
  rw [← H.card_neighborFinset_eq_degree,
    ← Finset.card_map (⟨Sum.inr, Sum.inr_injective⟩ : V ↪ U ⊕ V)]
  congr 1; ext x; cases x with
  | inl u' =>
    simp only [SimpleGraph.mem_neighborFinset, mem_map, mem_filter, mem_univ,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
    exact fun hadj ↦ by have hcomp := hH hadj; simp at hcomp
  | inr v =>
    simp only [SimpleGraph.mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]

private lemma sum_choose_degree_inl_le_of_no_oriented {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hno : ¬ ∃ (A : Finset U) (B : Finset V),
      #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v)) (S₀ : Finset U) :
    ∑ u ∈ S₀, (H.degree (.inl u)).choose t ≤ (s - 1) * (Fintype.card V).choose t := by
  classical
  have hcount : ∑ u ∈ S₀, (H.degree (.inl u)).choose t =
      ∑ T ∈ (univ : Finset V).powersetCard t,
        #(S₀.filter fun u : U ↦ ∀ v ∈ T, H.Adj (.inl u) (.inr v)) := by
    rw [show (∑ T ∈ (univ : Finset V).powersetCard t,
        #(S₀.filter fun u : U ↦ ∀ v ∈ T, H.Adj (.inl u) (.inr v))) =
        ∑ u ∈ S₀, #(((univ : Finset V).powersetCard t).filter
          fun T ↦ ∀ v ∈ T, H.Adj (.inl u) (.inr v)) by simp_rw [card_filter]; exact sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    have hfilt : ((univ : Finset V).powersetCard t).filter
          (fun T ↦ ∀ v ∈ T, H.Adj (.inl u) (.inr v)) =
        (univ.filter fun v : V ↦ H.Adj (.inl u) (.inr v)).powersetCard t := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_iff, mem_univ, true_and]; tauto
    rw [hfilt, card_powersetCard, degree_inl_eq_card_filter hH u]
  rw [hcount]
  refine (sum_le_sum fun T hT ↦ ?_).trans_eq
    (by rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, mul_comm])
  by_contra hlt
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (by omega :
    s ≤ #(S₀.filter fun u : U ↦ ∀ v ∈ T, H.Adj (.inl u) (.inr v)))
  exact hno ⟨A, T, hAcard, (mem_powersetCard.mp hT).2, fun u hu v hv ↦
    (mem_filter.mp (hAsub hu)).2 v hv⟩

private lemma rpow_inv_nat_cancel {x : ℝ} {t : ℕ} (hx : 0 ≤ x) (ht : 1 ≤ t) :
    (x ^ t) ^ ((1 : ℝ) / (t : ℝ)) = x := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [← Real.rpow_natCast x t, ← Real.rpow_mul hx, mul_one_div_cancel ht_pos.ne', Real.rpow_one]

private lemma sub_one_pos_cast {s : ℕ} (hs : 2 ≤ s) : (0 : ℝ) < (s : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (by omega : 1 < s))

private lemma sub_add_one_nonpos {k t : ℕ} (h : ¬ t ≤ k) : (k : ℝ) - (t : ℝ) + 1 ≤ 0 := by
  have : (k : ℝ) + 1 ≤ t := by exact_mod_cast (by omega : k + 1 ≤ t)
  linarith

private lemma size_bound_nat_ineq {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t m k : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hno : ¬ ∃ (A : Finset U) (B : Finset V),
      #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v))
    {S : Finset U} (hmS : m ≤ #S) (hdeg : ∀ u ∈ S, k ≤ H.degree (.inl u)) :
    m * k.descFactorial t ≤ (s - 1) * (Fintype.card V) ^ t := by
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq hmS
  calc m * k.descFactorial t
      = ∑ _u ∈ S₀, k.descFactorial t := by rw [sum_const, hS₀card, smul_eq_mul]
    _ ≤ ∑ u ∈ S₀, (H.degree (.inl u)).descFactorial t := sum_le_sum fun u hu ↦ by
        simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_choose t (hdeg u (hS₀sub hu)))
    _ = t.factorial * ∑ u ∈ S₀, (H.degree (.inl u)).choose t := by
        simp_rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_sum]
    _ ≤ t.factorial * ((s - 1) * (Fintype.card V).choose t) :=
        Nat.mul_le_mul_left _ (sum_choose_degree_inl_le_of_no_oriented hH hno S₀)
    _ = (s - 1) * (Fintype.card V).descFactorial t := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (s - 1) * (Fintype.card V) ^ t := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

private lemma size_bound_div_cast {m s t k nV : ℕ} (hs : 2 ≤ s) (htk : t ≤ k) :
    0 ≤ (k : ℝ) - (t : ℝ) + 1 ∧
      ((m * (k + 1 - t) ^ t : ℕ) : ℝ) / ((s : ℝ) - 1) =
        ((m : ℝ) / ((s : ℝ) - 1)) * ((k : ℝ) - (t : ℝ) + 1) ^ t ∧
      (((s - 1) * nV ^ t : ℕ) : ℝ) / ((s : ℝ) - 1) = (nV : ℝ) ^ t := by
  have hk_cast : ((k + 1 - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨by have : (t : ℝ) ≤ k := Nat.cast_le.mpr htk; linarith,
    by push_cast [hk_cast]; ring,
    by rw [Nat.cast_mul, Nat.cast_pow, hs_cast, mul_div_cancel_left₀ _ (sub_one_pos_cast hs).ne']⟩

private lemma size_bound_core_le {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t m k : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hno : ¬ ∃ (A : Finset U) (B : Finset V),
      #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v))
    (hs : 2 ≤ s) (ht : 1 ≤ t) {S : Finset U} (hmS : m ≤ #S)
    (hdeg : ∀ u ∈ S, k ≤ H.degree (.inl u)) :
    ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((k : ℝ) - (t : ℝ) + 1) ≤
      (Fintype.card V : ℝ) := by
  have hs_pos := sub_one_pos_cast hs
  by_cases htk : t ≤ k
  · have hnat := (Nat.mul_le_mul_left m (Nat.pow_sub_le_descFactorial k t)).trans
      (size_bound_nat_ineq hH hno hmS hdeg)
    obtain ⟨hkt, hL, hR⟩ := size_bound_div_cast (m := m) (nV := Fintype.card V) hs htk
    have hdiv : ((m : ℝ) / ((s : ℝ) - 1)) * ((k : ℝ) - (t : ℝ) + 1) ^ t ≤
        (Fintype.card V : ℝ) ^ t := by
      rw [← hL, ← hR]; exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) hs_pos.le
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
    rwa [Real.mul_rpow (by positivity) (pow_nonneg hkt t),
      rpow_inv_nat_cancel hkt ht, rpow_inv_nat_cancel (Nat.cast_nonneg _) ht] at hrpow
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _)
      (sub_add_one_nonpos htk)).trans (Nat.cast_nonneg _)

private lemma size_bound_core_lt {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t m k : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hno : ¬ ∃ (A : Finset U) (B : Finset V),
      #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v))
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 1 ≤ m) {S : Finset U} (hmS : m ≤ #S)
    (hdeg : ∀ u ∈ S, k ≤ H.degree (.inl u)) :
    ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((k : ℝ) - (t : ℝ) + 1) <
      (Fintype.card V : ℝ) := by
  have hs_pos := sub_one_pos_cast hs
  have hm_pos : (0 : ℝ) < (m : ℝ) / ((s : ℝ) - 1) := div_pos (Nat.cast_pos.mpr hm) hs_pos
  by_cases htk : t ≤ k
  · have hnat := (Nat.mul_lt_mul_of_pos_left (Nat.pow_sub_lt_descFactorial ht htk) hm).trans_le
      (size_bound_nat_ineq hH hno hmS hdeg)
    obtain ⟨hkt, hL, hR⟩ := size_bound_div_cast (m := m) (nV := Fintype.card V) hs htk
    have hdiv : ((m : ℝ) / ((s : ℝ) - 1)) * ((k : ℝ) - (t : ℝ) + 1) ^ t <
        (Fintype.card V : ℝ) ^ t := by
      rw [← hL, ← hR]; exact div_lt_div_of_pos_right (by exact_mod_cast hnat) hs_pos
    have hrpow := Real.rpow_lt_rpow (by positivity) hdiv (by positivity : (0 : ℝ) < 1 / (t : ℝ))
    rwa [Real.mul_rpow hm_pos.le (pow_nonneg hkt t), rpow_inv_nat_cancel hkt (by omega),
      rpow_inv_nat_cancel (Nat.cast_nonneg _) (by omega)] at hrpow
  · by_cases hV : Fintype.card V = 0
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < #S)
      have hdeg0 : H.degree (.inl u₀) = 0 := by
        rw [degree_inl_eq_card_filter hH u₀]; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
        simp
      have hk0 : k = 0 := by have := hdeg u₀ hu₀; omega
      rw [hk0, hV]; simp only [Nat.cast_zero, zero_sub]
      have : (2 : ℝ) ≤ t := Nat.cast_le.mpr ht
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hm_pos _) (by linarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hm_pos.le _)
        (sub_add_one_nonpos htk)).trans_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV))

private lemma no_oriented_of_free_completeBipartiteGraph {U V : Type*}
    {H : SimpleGraph (U ⊕ V)} {s t : ℕ}
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H) :
    ¬ ∃ (A : Finset U) (B : Finset V),
      #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v) := by
  rintro ⟨A, B, hA, hB, hadj⟩; apply hfree
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
  refine ⟨A.map ⟨Sum.inl, Sum.inl_injective⟩, B.map ⟨Sum.inr, Sum.inr_injective⟩,
    by simp [hA], by simp [hB], fun x hx y hy ↦ ?_⟩
  rw [mem_coe, mem_map] at hx hy
  rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩; exact hadj u hu v hv

/-- Non-strict right-part lower bound for a $K_{s,t}$-free bipartite graph (`2 ≤ s`, `1 ≤ t`)
having at least `m` left vertices of degree at least `k`. -/
theorem size_bound_le {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t m k : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H)
    (hs : 2 ≤ s) (ht : 1 ≤ t) {S : Finset U} (hmS : m ≤ #S)
    (hdeg : ∀ u ∈ S, k ≤ H.degree (.inl u)) :
    ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((k : ℝ) - (t : ℝ) + 1) ≤
      (Fintype.card V : ℝ) :=
  size_bound_core_le hH (no_oriented_of_free_completeBipartiteGraph hfree) hs ht hmS hdeg

/-- Strict right-part lower bound for a $K_{s,t}$-free bipartite graph (`2 ≤ s`, `2 ≤ t`,
`1 ≤ m`) having at least `m` left vertices of degree at least `k`. -/
theorem size_bound_lt {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph (U ⊕ V)} [DecidableRel H.Adj] {s t m k : ℕ}
    (hH : H ≤ completeBipartiteGraph U V)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hm : 1 ≤ m) {S : Finset U} (hmS : m ≤ #S)
    (hdeg : ∀ u ∈ S, k ≤ H.degree (.inl u)) :
    ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((k : ℝ) - (t : ℝ) + 1) <
      (Fintype.card V : ℝ) :=
  size_bound_core_lt hH (no_oriented_of_free_completeBipartiteGraph hfree) hs ht hm hmS hdeg

end ZarankiewiczAndSizeBound

/-! ### 2. Monochromatic High-Degree Vertex Bounds -/

section AdjColorsOne

private lemma pullback_swap_get {U V κ : Type*}
    (C : (completeBipartiteGraph U V).EdgeLabeling κ) (v : V) (u : U) :
    (C.pullback (SimpleGraph.completeBipartiteGraphSwapIso V U).toHom).get (.inl v) (.inr u)
        (SimpleGraph.completeBipartiteGraph_adj_inl_inr v u) =
      C.get (.inl u) (.inr v) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) :=
  congrArg C (Subtype.ext Sym2.eq_swap)

/-- Left-part monochromatic-degree bound: if a `Fin r`-edge-labeling `C` of $K_{n,n}$ avoids an
oriented monochromatic $K_{s,t}$ and `((m / (s - 1)) ^ (1 / t)) * (d - t + 1) > n`, then fewer
than `m * r` left vertices have `≥ d` monochromatic neighbors of some color. -/
theorem adj_colors_one_card_lt {n m d r s t : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hbound : ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((d : ℝ) - (t : ℝ) + 1) >
      (n : ℝ))
    {C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)}
    (hno : ¬ HasOrientedMonoBipartite C s t) :
    #{u : Fin n | ∃ c : Fin r,
        d ≤ #{v : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r := by
  classical
  let bad : Fin r → Finset (Fin n) := fun c ↦ univ.filter fun u : Fin n ↦
    d ≤ #{v : Fin n | C.get (.inl u) (.inr v)
      (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}
  have hsub : (univ.filter fun u : Fin n ↦ ∃ c : Fin r, d ≤ #{v : Fin n | C.get (.inl u) (.inr v)
      (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}) ⊆ univ.biUnion bad :=
    fun u hu ↦ let ⟨c, hc⟩ := (mem_filter.mp hu).2
      mem_biUnion.mpr ⟨c, mem_univ c, mem_filter.mpr ⟨mem_univ u, hc⟩⟩
  have hcolor : ∀ c : Fin r, #(bad c) < m := fun c ↦ by
    by_contra! hge
    let H := C.labelGraph c
    have hno_H : ¬ ∃ (A B : Finset (Fin n)),
        #A = s ∧ #B = t ∧ ∀ u ∈ A, ∀ v ∈ B, H.Adj (.inl u) (.inr v) :=
      fun ⟨A, B, hA, hB, hadj⟩ ↦ hno (hasOrientedMonoBipartite_iff.mpr ⟨c, A, B, hA, hB,
        fun u hu v hv ↦ ((SimpleGraph.EdgeLabeling.labelGraph_adj (Sum.inl u) (Sum.inr v)).mp
          (hadj u hu v hv)).2⟩)
    have hdeg : ∀ u ∈ bad c, d ≤ H.degree (.inl u) := fun u hu ↦
      (mem_filter.mp hu).2.trans <| by
        rw [degree_inl_eq_card_filter C.labelGraph_le u]
        exact card_le_card fun v hv ↦ mem_filter.mpr ⟨mem_univ _,
          (SimpleGraph.EdgeLabeling.labelGraph_adj (Sum.inl u) (Sum.inr v)).mpr
            ⟨SimpleGraph.completeBipartiteGraph_adj_inl_inr u v, (mem_filter.mp hv).2⟩⟩
    have hle_n := size_bound_core_le C.labelGraph_le hno_H hs ht hge hdeg
    rw [Fintype.card_fin] at hle_n; linarith
  calc _ ≤ #(univ.biUnion bad) := card_le_card hsub
    _ ≤ ∑ c : Fin r, #(bad c) := card_biUnion_le
    _ < ∑ _c : Fin r, m := sum_lt_sum (fun c _ ↦ (hcolor c).le)
        ⟨⟨0, hr⟩, mem_univ _, hcolor ⟨0, hr⟩⟩
    _ = m * r := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Right-part monochromatic-degree bound: symmetrically to `adj_colors_one_card_lt`, if `C`
avoids `HasOrientedMonoBipartite C t s`, then fewer than `m * r` right vertices have `≥ d`
monochromatic neighbors of some color. -/
theorem adj_colors_one_card_lt_right {n m d r s t : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hbound : ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((d : ℝ) - (t : ℝ) + 1) >
      (n : ℝ))
    {C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)}
    (hno : ¬ HasOrientedMonoBipartite C t s) :
    #{v : Fin n | ∃ c : Fin r,
        d ≤ #{u : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r := by
  let Cswap := C.pullback (SimpleGraph.completeBipartiteGraphSwapIso (Fin n) (Fin n)).toHom
  have hno_swap : ¬ HasOrientedMonoBipartite Cswap s t := fun h ↦ by
    obtain ⟨c, S, T, hS, hT, hmono⟩ := hasOrientedMonoBipartite_iff.mp h
    exact hno (hasOrientedMonoBipartite_iff.mpr ⟨c, T, S, hT, hS, fun u hu v hv ↦ by
      simpa only [Cswap, pullback_swap_get] using hmono v hv u hu⟩)
  simpa only [Cswap, pullback_swap_get] using adj_colors_one_card_lt hs ht hr hbound hno_swap

/-- Unoriented monochromatic-degree bound: if `C` avoids monochromatic copies of $K_{s,t}$, then
fewer than `m * r` vertices in each part have `≥ d` monochromatic neighbors of some color. -/
theorem adj_colors_one_unoriented {n m d r s t : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hbound : ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) * ((d : ℝ) - (t : ℝ) + 1) >
      (n : ℝ))
    {C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)}
    (hno : ¬ C.HasMonoCopy (completeBipartiteGraph (Fin s) (Fin t))) :
    #{u : Fin n | ∃ c : Fin r,
        d ≤ #{v : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r ∧
      #{v : Fin n | ∃ c : Fin r,
        d ≤ #{u : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r := by
  have hno_st : ¬ HasOrientedMonoBipartite C s t := fun h ↦ hno h.hasMonoCopy
  have hno_ts : ¬ HasOrientedMonoBipartite C t s := fun h ↦ by
    obtain ⟨c, S, T, hS, hT, hmono⟩ := hasOrientedMonoBipartite_iff.mp h
    exact hno ((SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff
      (by omega) ht).mpr ⟨c, Or.inr ⟨S, T, hS, hT, hmono⟩⟩)
  exact ⟨adj_colors_one_card_lt hs ht hr hbound hno_st,
    adj_colors_one_card_lt_right hs ht hr hbound hno_ts⟩

end AdjColorsOne

/-! ### 3. Collision Counting Claim and Union Bound -/

section CollisionClaim

private lemma card_bad_embedding_swap_mul_le {A X P κ : Type*}
    [Fintype X] [Fintype P] [DecidableEq κ] [Fintype (A ↪ X)]
    (col₁ col₂ : P → X → κ) {d : ℕ}
    (hdeg : ∀ p : P, ∀ c : κ, #{x : X | col₂ p x = c} ≤ d)
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    #{pg : P × (A ↪ X) | col₁ pg.1 (pg.2 a₁) = col₂ pg.1 (pg.2 a₂)} * (Fintype.card X - 1) ≤
      d * Fintype.card (P × (A ↪ X)) := by
  classical
  let Bad := univ.filter fun pg : P × (A ↪ X) ↦ col₁ pg.1 (pg.2 a₁) = col₂ pg.1 (pg.2 a₂)
  let dom := Bad.sigma fun pg ↦ (univ : Finset X).erase (pg.2 a₁)
  let target := (univ : Finset (P × (A ↪ X))).sigma fun pg ↦
    univ.filter fun x : X ↦ col₂ pg.1 x = col₁ pg.1 (pg.2 a₁)
  have hdom_card : #dom = #Bad * (Fintype.card X - 1) := by
    rw [card_sigma, sum_congr rfl fun _ _ ↦ by rw [card_erase_of_mem (mem_univ _), card_univ],
      sum_const, smul_eq_mul]
  have htarget_card : #target ≤ d * Fintype.card (P × (A ↪ X)) := by
    rw [card_sigma]; exact (sum_le_sum fun pg _ ↦ hdeg pg.1 _).trans_eq
      (by rw [sum_const, card_univ, smul_eq_mul, mul_comm])
  let mkEmb : (A ↪ X) → X → (A ↪ X) := fun g w ↦
    if h : w ∈ Set.range g then (Equiv.swap a₂ h.choose).toEmbedding.trans g
    else ⟨fun a ↦ if a = a₂ then w else g a, fun x y hxy ↦ by
      dsimp only at hxy; split_ifs at hxy with hx hy hy'
      · exact hx.trans hy.symm
      · exact False.elim (h ⟨y, hxy.symm⟩)
      · exact False.elim (h ⟨x, hxy⟩)
      · exact g.injective hxy⟩
  have hmkEmb_a₂ (g : A ↪ X) (w : X) : mkEmb g w a₂ = w := by
    dsimp [mkEmb]; split_ifs with h
    · simpa using h.choose_spec
    · change (if a₂ = a₂ then w else g a₂) = w; simp
  have hmkEmb_a₁ (g : A ↪ X) (w : X) (hw : w ≠ g a₁) : mkEmb g w a₁ = g a₁ := by
    dsimp [mkEmb]; split_ifs with h
    · have hne' : a₁ ≠ h.choose := fun heq ↦ hw (by rw [← h.choose_spec, ← heq])
      simp [Equiv.swap_apply_of_ne_of_ne hne hne']
    · change (if a₁ = a₂ then w else g a₁) = g a₁; simp [hne]
  have hrange_mem (g : A ↪ X) (w : X) : g a₂ ∈ Set.range (mkEmb g w) ↔ w ∈ Set.range g := by
    dsimp [mkEmb]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ ⟨h.choose, by simp⟩⟩
    · refine ⟨fun ⟨a, ha⟩ ↦ False.elim ?_, fun hg ↦ False.elim (h hg)⟩
      change (if a = a₂ then w else g a) = g a₂ at ha
      split_ifs at ha with ha₂
      · exact h ⟨a₂, ha.symm⟩
      · exact ha₂ (g.injective ha)
  let φ : Sigma (fun _ : P × (A ↪ X) ↦ X) → Sigma (fun _ : P × (A ↪ X) ↦ X) :=
    fun s ↦ ⟨(s.1.1, mkEmb s.1.2 s.2), s.1.2 a₂⟩
  have hφ_maps : Set.MapsTo φ (dom : Set _) (target : Set _) := by
    rintro ⟨⟨p, g⟩, w⟩ hmem
    simp only [mem_coe, dom, mem_sigma, Bad, mem_filter, mem_univ, true_and, mem_erase,
      ne_eq, target, φ] at hmem ⊢
    rw [hmkEmb_a₁ g w hmem.2.1]; exact hmem.1.symm
  have hφ_inj : Set.InjOn φ (dom : Set _) := by
    rintro ⟨⟨p₁, g₁⟩, w₁⟩ _ ⟨⟨p₂, g₂⟩, w₂⟩ _ hEq
    obtain rfl : p₁ = p₂ := congrArg (fun z ↦ z.1.1) hEq
    have hEmb : mkEmb g₁ w₁ = mkEmb g₂ w₂ := congrArg (fun z ↦ z.1.2) hEq
    have hv : g₁ a₂ = g₂ a₂ := congrArg Sigma.snd hEq
    obtain rfl : w₁ = w₂ := by simpa only [hmkEmb_a₂] using DFunLike.congr_fun hEmb a₂
    suffices g₁ = g₂ by subst this; rfl
    have hiff : w₁ ∈ Set.range g₁ ↔ w₁ ∈ Set.range g₂ := by
      rw [← hrange_mem g₁ w₁, ← hrange_mem g₂ w₁, hEmb, hv]
    by_cases hr₁ : w₁ ∈ Set.range g₁
    · have hr₂ := hiff.mp hr₁
      have hch_eq : hr₁.choose = hr₂.choose := (mkEmb g₁ w₁).injective <| by
        have h1 : mkEmb g₁ w₁ hr₁.choose = g₁ a₂ := by dsimp [mkEmb]; simp [hr₁]
        have h2 : mkEmb g₂ w₁ hr₂.choose = g₂ a₂ := by dsimp [mkEmb]; simp [hr₂]
        rw [h1, hEmb, h2, hv]
      ext a; have hstep := DFunLike.congr_fun hEmb (Equiv.swap a₂ hr₁.choose a)
      dsimp [mkEmb] at hstep; split_ifs at hstep
      simp only [Function.Embedding.coe_trans, Function.comp_apply, Equiv.coe_toEmbedding,
        ← hch_eq, Equiv.swap_apply_self] at hstep
      exact hstep
    · have hr₂ : w₁ ∉ Set.range g₂ := fun h ↦ hr₁ (hiff.mpr h)
      ext a; by_cases ha : a = a₂
      · rw [ha, hv]
      · have hstep := DFunLike.congr_fun hEmb a
        dsimp [mkEmb] at hstep; split_ifs at hstep
        change (if a = a₂ then w₁ else g₁ a) = (if a = a₂ then w₁ else g₂ a) at hstep
        simpa [ha] using hstep
  exact hdom_card ▸ (card_le_card_of_injOn φ hφ_maps hφ_inj).trans htarget_card

private lemma card_filter_coe_le {α : Type*} [Fintype α]
    {S : Finset α} (p : α → Prop) [DecidablePred p] :
    #{x : ↥S | p x.1} ≤ #{x : α | p x} := by
  classical
  rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
  refine card_le_card fun x hx ↦ ?_
  rcases mem_map.mp hx with ⟨x', hx', rfl⟩
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx').2⟩

private lemma card_sdiff_univ_eq {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    #(Finset.univ \ S) + #S = Fintype.card α := by
  have hs := card_sdiff_add_card_inter (univ : Finset α) S; rwa [univ_inter, card_univ] at hs

/-- Counting form of the collision Claim: for any fixed pair `p₁ ≠ p₂` in `Fin s × Fin t`, the
number of injective pairs `(f : Fin s ↪ ↥U', g : Fin t ↪ ↥V')` for which `(f p₁.1, g p₁.2)` and
`(f p₂.1, g p₂.2)` receive the same color satisfies
`#bad * (n - m * r) ≤ d * Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V'))`. -/
theorem pair_same_color_card_le {n m d r s t : ℕ}
    {C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)}
    {U' V' : Finset (Fin n)}
    (hU'_deg : ∀ u ∈ U', ∀ c : Fin r,
      #{v : Fin n | C.get (.inl u) (.inr v)
        (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c} < d)
    (hV'_deg : ∀ v ∈ V', ∀ c : Fin r,
      #{u : Fin n | C.get (.inl u) (.inr v)
        (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c} < d)
    (hU'_card : n - m * r < #U') (hV'_card : n - m * r < #V')
    {p₁ p₂ : Fin s × Fin t} (hp : p₁ ≠ p₂) :
    #{fg : (Fin s ↪ ↥U') × (Fin t ↪ ↥V') |
        C.get (.inl (fg.1 p₁.1).1) (.inr (fg.2 p₁.2).1)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr (fg.1 p₁.1).1 (fg.2 p₁.2).1) =
        C.get (.inl (fg.1 p₂.1).1) (.inr (fg.2 p₂.2).1)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr (fg.1 p₂.1).1 (fg.2 p₂.2).1)} *
      (n - m * r) ≤
      d * Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) := by
  classical
  let col : Fin n → Fin n → Fin r := fun u v ↦
    C.get (.inl u) (.inr v) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v)
  by_cases hj : p₁.2 ≠ p₂.2
  · have hmain := card_bad_embedding_swap_mul_le
      (fun (f : Fin s ↪ ↥U') (v : ↥V') ↦ col (f p₁.1).1 v.1)
      (fun (f : Fin s ↪ ↥U') (v : ↥V') ↦ col (f p₂.1).1 v.1) (fun f c ↦
        (card_filter_coe_le fun v ↦ col (f p₂.1).1 v = c).trans
          (hU'_deg (f p₂.1).1 (f p₂.1).2 c).le) hj
    rw [Fintype.card_coe] at hmain
    exact (Nat.mul_le_mul_left _ (by omega : n - m * r ≤ #V' - 1)).trans hmain
  · have hi : p₁.1 ≠ p₂.1 := fun heq ↦ hp (Prod.ext heq (not_ne_iff.mp hj))
    have hmain := card_bad_embedding_swap_mul_le
      (fun (g : Fin t ↪ ↥V') (u : ↥U') ↦ col u.1 (g p₁.2).1)
      (fun (g : Fin t ↪ ↥V') (u : ↥U') ↦ col u.1 (g p₂.2).1) (fun g c ↦
        (card_filter_coe_le fun u ↦ col u (g p₂.2).1 = c).trans
          (hV'_deg (g p₂.2).1 (g p₂.2).2 c).le) hi
    rw [Fintype.card_coe] at hmain
    change #(univ.filter fun fg : (Fin s ↪ ↥U') × (Fin t ↪ ↥V') ↦
        col (fg.1 p₁.1).1 (fg.2 p₁.2).1 = col (fg.1 p₂.1).1 (fg.2 p₂.2).1) * (n - m * r) ≤ _
    rw [card_bij (fun fg _ ↦ fg.swap) (fun _ h ↦ by simpa [Prod.swap] using h)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun gf h ↦ ⟨gf.swap, by simpa [Prod.swap] using h, Prod.swap_swap gf⟩)
      (t := univ.filter fun gf : (Fin t ↪ ↥V') × (Fin s ↪ ↥U') ↦
        col (gf.2 p₁.1).1 (gf.1 p₁.2).1 = col (gf.2 p₂.1).1 (gf.1 p₂.2).1),
      ← show Fintype.card ((Fin t ↪ ↥V') × (Fin s ↪ ↥U')) =
        Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) by
        rw [Fintype.card_prod, Fintype.card_prod, mul_comm]]
    exact (Nat.mul_le_mul_left _ (by omega : n - m * r ≤ #U' - 1)).trans hmain

/-- Union bound over all `(s * t).choose 2` unordered edge pairs yielding an oriented rainbow
copy of $K_{s,t}$ whenever few vertices have `≥ d` monochromatic neighbors of some color. -/
theorem hasOrientedRainbowBipartite_of_adj_bounds {n m d r s t : ℕ}
    {C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)}
    (hmr : m * r < n) (hsU : s ≤ n - m * r + 1) (htV : t ≤ n - m * r + 1)
    (hunion : (s * t).choose 2 * d < n - m * r)
    (hU_lt : #{u : Fin n | ∃ c : Fin r,
        d ≤ #{v : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r)
    (hV_lt : #{v : Fin n | ∃ c : Fin r,
        d ≤ #{u : Fin n | C.get (.inl u) (.inr v)
          (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v) = c}} < m * r) :
    HasOrientedRainbowBipartite C s t := by
  classical
  let col : Fin n → Fin n → Fin r := fun u v ↦
    C.get (.inl u) (.inr v) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u v)
  let badU := univ.filter fun u : Fin n ↦ ∃ c : Fin r, d ≤ #{v : Fin n | col u v = c}
  let badV := univ.filter fun v : Fin n ↦ ∃ c : Fin r, d ≤ #{u : Fin n | col u v = c}
  let U' : Finset (Fin n) := univ \ badU; let V' : Finset (Fin n) := univ \ badV
  have hU'_deg : ∀ u ∈ U', ∀ c : Fin r, #{v : Fin n | col u v = c} < d := fun u hu ↦ by
    simpa only [badU, mem_filter, mem_univ, true_and, not_exists, not_le] using
      (mem_sdiff.mp hu).2
  have hV'_deg : ∀ v ∈ V', ∀ c : Fin r, #{u : Fin n | col u v = c} < d := fun v hv ↦ by
    simpa only [badV, mem_filter, mem_univ, true_and, not_exists, not_le] using
      (mem_sdiff.mp hv).2
  have hU'_card : n - m * r < #U' := by
    have hs := card_sdiff_univ_eq badU; rw [Fintype.card_fin] at hs
    have : #badU < m * r := hU_lt; change #U' + #badU = n at hs; omega
  have hV'_card : n - m * r < #V' := by
    have hs := card_sdiff_univ_eq badV; rw [Fintype.card_fin] at hs
    have : #badV < m * r := hV_lt; change #V' + #badV = n at hs; omega
  let pairs := (univ : Finset (Fin s × Fin t)).powersetCard 2
  let badPair (P : Finset (Fin s × Fin t)) :=
    univ.filter fun fg : (Fin s ↪ ↥U') × (Fin t ↪ ↥V') ↦
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧ col (fg.1 p₁.1).1 (fg.2 p₁.2).1 =
        col (fg.1 p₂.1).1 (fg.2 p₂.2).1
  let badAll := univ.filter fun fg : (Fin s ↪ ↥U') × (Fin t ↪ ↥V') ↦
    ∃ p₁ p₂ : Fin s × Fin t, p₁ ≠ p₂ ∧
      col (fg.1 p₁.1).1 (fg.2 p₁.2).1 = col (fg.1 p₂.1).1 (fg.2 p₂.2).1
  have hAll_pos : 0 < Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega))
      (Nat.descFactorial_pos.mpr (by omega))
  have hbadAll_lt : #badAll < Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) := by
    refine Nat.lt_of_mul_lt_mul_right (calc #badAll * (n - m * r)
        ≤ #(pairs.biUnion badPair) * (n - m * r) := Nat.mul_le_mul_right _ (card_le_card
          fun fg hfg ↦ by
            obtain ⟨p₁, p₂, hp, hcol⟩ := (mem_filter.mp hfg).2
            exact mem_biUnion.mpr ⟨{p₁, p₂}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hp⟩,
              mem_filter.mpr ⟨mem_univ _, p₁, mem_insert_self _ _,
                p₂, mem_insert_of_mem (mem_singleton_self _), hp, hcol⟩⟩)
      _ ≤ (∑ P ∈ pairs, #(badPair P)) * (n - m * r) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ pairs, (#(badPair P) * (n - m * r)) := sum_mul ..
      _ ≤ ∑ _P ∈ pairs, (d * Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V'))) :=
          sum_le_sum fun P hP ↦ by
            obtain ⟨p₁, p₂, hp, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
            refine (Nat.mul_le_mul_right _ (card_le_card fun fg hfg ↦ ?_)).trans
              (pair_same_color_card_le hU'_deg hV'_deg hU'_card hV'_card hp)
            obtain ⟨q₁, hq₁, q₂, hq₂, hqne, hcol⟩ := (mem_filter.mp hfg).2
            rw [mem_insert, mem_singleton] at hq₁ hq₂; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
            · exact absurd rfl hqne
            · exact hcol
            · exact hcol.symm
            · exact absurd rfl hqne
      _ = ((s * t).choose 2 * d) * Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) := by
          rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, mul_assoc]
      _ < (n - m * r) * Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) :=
          Nat.mul_lt_mul_of_pos_right hunion hAll_pos
      _ = Fintype.card ((Fin s ↪ ↥U') × (Fin t ↪ ↥V')) * (n - m * r) := mul_comm _ _)
  obtain ⟨⟨f, g⟩, hfg⟩ : (univ \ badAll : Finset ((Fin s ↪ ↥U') × (Fin t ↪ ↥V'))).Nonempty := by
    rw [← card_pos]; have := card_sdiff_univ_eq badAll; omega
  rw [hasOrientedRainbowBipartite_iff]
  refine ⟨univ.map (f.trans ⟨Subtype.val, Subtype.val_injective⟩),
    univ.map (g.trans ⟨Subtype.val, Subtype.val_injective⟩), by simp, by simp, ?_⟩
  intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne hcol
  obtain ⟨i₁, -, rfl⟩ := mem_map.mp hu₁; obtain ⟨j₁, -, rfl⟩ := mem_map.mp hv₁
  obtain ⟨i₂, -, rfl⟩ := mem_map.mp hu₂; obtain ⟨j₂, -, rfl⟩ := mem_map.mp hv₂
  exact (mem_sdiff.mp hfg).2 (mem_filter.mpr ⟨mem_univ _, (i₁, j₁), (i₂, j₂),
    fun heq ↦ hne (by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]), hcol⟩)

end CollisionClaim

/-! ### 4. Linear Bipartite Gallai–Ramsey Theorems -/

section MainTheorems

private lemma isOrientedBipartiteGallaiRamsey_one_left {n₁ n₂ r t : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : (t - 1) ^ 2 + 1 ≤ n₂) :
    IsOrientedBipartiteGallaiRamsey n₁ n₂ (Fin r) 1 t 1 t := by
  classical
  rw [isOrientedBipartiteGallaiRamsey_iff]; intro C
  let u₀ : Fin n₁ := ⟨0, hn₁⟩
  let φ : Fin n₂ → Fin r := fun j ↦
    C.get (.inl u₀) (.inr j) (SimpleGraph.completeBipartiteGraph_adj_inl_inr u₀ j)
  let cols : Finset (Fin r) := univ.image φ
  by_cases hcols : t ≤ #cols
  · obtain ⟨cols', hsub, hcard⟩ := exists_subset_card_eq hcols
    have hmem (c : cols') : ∃ j : Fin n₂, φ j = c.1 := (mem_image.mp (hsub c.2)).imp fun _ h ↦ h.2
    let g : cols' ↪ Fin n₂ := ⟨fun c ↦ (hmem c).choose,
      fun c₁ c₂ (h : (hmem c₁).choose = (hmem c₂).choose) ↦
        Subtype.ext <| by rw [← (hmem c₁).choose_spec, ← (hmem c₂).choose_spec, h]⟩
    refine Or.inl (hasOrientedRainbowBipartite_iff.mpr ⟨{u₀}, univ.map g, by simp,
      by simp [hcard], fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne ↦ ?_⟩)
    obtain rfl : u₁ = u₀ := mem_singleton.mp hu₁; obtain rfl : u₂ = u₀ := mem_singleton.mp hu₂
    obtain ⟨c₁, -, rfl⟩ := mem_map.mp hv₁; obtain ⟨c₂, -, rfl⟩ := mem_map.mp hv₂
    change φ (hmem c₁).choose ≠ φ (hmem c₂).choose
    rw [(hmem c₁).choose_spec, (hmem c₂).choose_spec]
    exact fun hce ↦ hne (by rw [Subtype.ext hce])
  · have hsum_lt : ∑ _c ∈ cols, (t - 1) < ∑ c ∈ cols, #{j : Fin n₂ | φ j = c} := by
      rw [show ∑ c ∈ cols, #{j : Fin n₂ | φ j = c} = n₂ by
        simpa [cols] using (card_eq_sum_card_image φ univ).symm, sum_const, smul_eq_mul]
      exact (calc #cols * (t - 1) ≤ (t - 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (t - 1) ^ 2 := (sq _).symm).trans_lt (by omega)
    obtain ⟨c, -, hc_lt⟩ := exists_lt_of_sum_lt hsum_lt
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq (by omega : t ≤ #{j : Fin n₂ | φ j = c})
    exact Or.inr (hasOrientedMonoBipartite_iff.mpr ⟨c, {u₀}, T, by simp, hT_card,
      fun u hu v hv ↦ by
        obtain rfl : u = u₀ := mem_singleton.mp hu; exact (mem_filter.mp (hT_sub hv)).2⟩)

private lemma isOrientedBipartiteGallaiRamsey_one_right {n₁ n₂ r s : ℕ}
    (hn₁ : (s - 1) ^ 2 + 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    IsOrientedBipartiteGallaiRamsey n₁ n₂ (Fin r) s 1 s 1 := by
  rw [isOrientedBipartiteGallaiRamsey_iff]; intro C
  let Cswap := C.pullback (SimpleGraph.completeBipartiteGraphSwapIso (Fin n₂) (Fin n₁)).toHom
  rcases isOrientedBipartiteGallaiRamsey_iff.mp
      (isOrientedBipartiteGallaiRamsey_one_left hn₂ hn₁ (r := r)) Cswap with hrain | hmono
  · obtain ⟨S, T, hS, hT, hdist⟩ := hasOrientedRainbowBipartite_iff.mp hrain
    exact Or.inl (hasOrientedRainbowBipartite_iff.mpr ⟨T, S, hT, hS,
      fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne ↦ by
        simpa only [Cswap, pullback_swap_get] using hdist hv₁ hu₁ hv₂ hu₂
          fun heq ↦ hne (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)⟩)
  · obtain ⟨c, S, T, hS, hT, hcol⟩ := hasOrientedMonoBipartite_iff.mp hmono
    exact Or.inr (hasOrientedMonoBipartite_iff.mpr ⟨c, T, S, hT, hS, fun u hu v hv ↦ by
      simpa only [Cswap, pullback_swap_get] using hcol v hv u hu⟩)

private lemma isOriented_star_linear {s t r : ℕ} (hr : 1 ≤ r) (hstar : s = 1 ∨ t = 1) :
    IsOrientedBipartiteGallaiRamsey (bipartiteLinearBoundConst s t * r)
      (bipartiteLinearBoundConst s t * r) (Fin r) s t s t := by
  rcases hstar with rfl | rfl
  · rw [show bipartiteLinearBoundConst 1 t = (t - 1) ^ 2 + 1 by
      simp [bipartiteLinearBoundConst_def]]
    exact isOrientedBipartiteGallaiRamsey_one_left
      (Nat.mul_pos (Nat.succ_pos _) hr) (Nat.le_mul_of_pos_right _ hr)
  · by_cases hs1 : s ≤ 1
    · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · rw [show bipartiteLinearBoundConst 0 1 = 1 by simp [bipartiteLinearBoundConst_def],
          one_mul, isOrientedBipartiteGallaiRamsey_iff]
        exact fun _ ↦ Or.inl (hasOrientedRainbowBipartite_iff.mpr
          ⟨∅, {⟨0, hr⟩}, by simp, by simp, fun _ _ _ _ hu₁ ↦ False.elim (by simp at hu₁)⟩)
      · rw [show bipartiteLinearBoundConst 1 1 = 1 by simp [bipartiteLinearBoundConst_def],
          one_mul]; exact isOrientedBipartiteGallaiRamsey_one_left hr hr
    · rw [show bipartiteLinearBoundConst s 1 = (s - 1) ^ 2 + 1 by
        simp [bipartiteLinearBoundConst_def, hs1]]
      exact isOrientedBipartiteGallaiRamsey_one_right
        (Nat.le_mul_of_pos_right _ hr) (Nat.mul_pos (Nat.succ_pos _) hr)

private lemma zarankiewicz_rpow_arith {s t m r : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hm : (s - 1) * s ^ (2 * t) * t ^ (2 * t) ≤ m) :
    ((3 * m * r : ℕ) : ℝ) < ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) *
      (((4 * m * r / (s ^ 2 * t ^ 2) : ℕ) : ℝ) - (t : ℝ) + 1) := by
  let A : ℕ := s ^ 2 * t ^ 2; let d : ℕ := 4 * m * r / A
  have hm_A : (s - 1) * A ^ t ≤ m := by
    rwa [show A ^ t = s ^ (2 * t) * t ^ (2 * t) by dsimp [A]; rw [mul_pow, ← pow_mul, ← pow_mul],
      ← mul_assoc]
  have hrpow_le : (A : ℝ) ≤ ((m : ℝ) / ((s : ℝ) - 1)) ^ ((1 : ℝ) / (t : ℝ)) := by
    have hreal : (A : ℝ) ^ t ≤ (m : ℝ) / ((s : ℝ) - 1) := by
      rw [le_div_iff₀ (sub_one_pos_cast hs)]
      have hcast : (((s - 1) * A ^ t : ℕ) : ℝ) ≤ m := by exact_mod_cast hm_A
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hcast; linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
    rwa [rpow_inv_nat_cancel (Nat.cast_nonneg _) (by omega)] at hrpow
  have hAt_le_mr : A * t ≤ m * r := ((calc A * t = 1 * (s ^ 2 * t ^ 3) := by dsimp [A]; ring
    _ ≤ (s - 1) * (s ^ (2 * t) * t ^ (2 * t)) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega)))).trans
    (by simpa only [mul_assoc] using hm)).trans (Nat.le_mul_of_pos_right m hr)
  have hdiv_lt : 4 * m * r < (d + 1) * A :=
    mul_comm (d + 1) A ▸ Nat.lt_mul_div_succ _ (by positivity)
  have htd : t ≤ d := Nat.lt_succ_iff.mp <| Nat.lt_of_mul_lt_mul_right <| by
    rw [mul_comm t A, Nat.succ_eq_add_one]; linarith [show 0 ≤ 3 * m * r from Nat.zero_le _]
  have hnat_lt : 3 * m * r < A * (d - t + 1) := by
    have : A * (d - t + 1) + A * t = (d + 1) * A := by
      rw [← mul_add, show d - t + 1 + t = d + 1 by omega, mul_comm]
    linarith
  have hreal_lt : ((3 * m * r : ℕ) : ℝ) < (A : ℝ) * ((d : ℝ) - (t : ℝ) + 1) := by
    have hcast : ((3 * m * r : ℕ) : ℝ) < ((A * (d - t + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_lt
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub htd, Nat.cast_one] using hcast
  exact hreal_lt.trans_le
    (mul_le_mul_of_nonneg_right hrpow_le (by have : (t : ℝ) ≤ d := Nat.cast_le.mpr htd; linarith))

private lemma zarankiewicz_union_and_size {s t m r : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hm : (s - 1) * s ^ (2 * t) * t ^ (2 * t) ≤ m) :
    1 ≤ m ∧ m * r < 3 * m * r ∧ s ≤ 3 * m * r - m * r + 1 ∧ t ≤ 3 * m * r - m * r + 1 ∧
      (s * t).choose 2 * (4 * m * r / (s ^ 2 * t ^ 2)) < 3 * m * r - m * r := by
  have hm_pos : 1 ≤ m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega)
    (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) hm
  have hsm : s ≤ m := (calc s = 1 * s * 1 := by ring
    _ ≤ (s - 1) * s ^ (2 * t) * t ^ (2 * t) := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (Nat.le_self_pow (by omega) s)) (Nat.one_le_pow _ _ (by omega))).trans hm
  have htm : t ≤ m := (calc t = 1 * 1 * t := by ring
    _ ≤ (s - 1) * s ^ (2 * t) * t ^ (2 * t) := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (Nat.one_le_pow _ _ (by omega))) (Nat.le_self_pow (by omega) t)).trans hm
  have hmmr : m ≤ 2 * m * r := by nlinarith
  have hunion : (s * t).choose 2 * (4 * m * r / (s ^ 2 * t ^ 2)) < 2 * m * r := by
    set d := 4 * m * r / (s ^ 2 * t ^ 2)
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero]; nlinarith
    · have hchoose2 : 2 * (s * t).choose 2 < s ^ 2 * t ^ 2 := by
        have h1 : (s * t).choose 2 * 2 = s * t * (s * t - 1) := Nat.choose_two_right (s * t) ▸
          Nat.div_mul_cancel (Nat.even_mul_pred_self (s * t)).two_dvd
        have h2 : s * t * (s * t - 1) < s * t * (s * t) :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by nlinarith) zero_lt_one) (by nlinarith)
        linarith [show s * t * (s * t) = s ^ 2 * t ^ 2 by ring]
      exact Nat.lt_of_mul_lt_mul_left (calc 2 * ((s * t).choose 2 * d)
          = (2 * (s * t).choose 2) * d := by ring
        _ < (s ^ 2 * t ^ 2) * d := Nat.mul_lt_mul_of_pos_right hchoose2 (Nat.pos_of_ne_zero hd0)
        _ = d * (s ^ 2 * t ^ 2) := mul_comm _ _
        _ ≤ 4 * m * r := Nat.div_mul_le_self _ _
        _ = 2 * (2 * m * r) := by ring)
  rw [show 3 * m * r - m * r = 2 * m * r by
    rw [show 3 * m * r = 2 * m * r + m * r by ring, Nat.add_sub_cancel]]
  exact ⟨hm_pos, by nlinarith, by omega, by omega, hunion⟩

/-- Explicit linear-in-`r` unoriented bipartite Gallai–Ramsey theorem: every `Fin r`-edge-labeling
of `completeBipartiteGraph (Fin (C_{s,t} * r)) (Fin (C_{s,t} * r))` contains either a rainbow or
a monochromatic copy of $K_{s,t}$. -/
theorem bipartite_gallaiRamsey_linear_const {s t r : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (completeBipartiteGraph
        (Fin (bipartiteLinearBoundConst s t * r))
        (Fin (bipartiteLinearBoundConst s t * r))).IsGallaiRamsey
      (Fin r) (completeBipartiteGraph (Fin s) (Fin t))
      (completeBipartiteGraph (Fin s) (Fin t)) := by
  by_cases hstar : s = 1 ∨ t = 1
  · exact (isOriented_star_linear hr hstar).isGallaiRamsey
  obtain ⟨hs2, ht2⟩ : 2 ≤ s ∧ 2 ≤ t := by omega
  rw [bipartiteLinearBoundConst_eq_of_two_le hs2 ht2]
  set m : ℕ := (s - 1) * s ^ (2 * t) * t ^ (2 * t)
  rw [show 3 * (s - 1) * s ^ (2 * t) * t ^ (2 * t) * r = 3 * m * r by dsimp [m]; ring]
  intro C
  by_cases hmono : C.HasMonoCopy (completeBipartiteGraph (Fin s) (Fin t))
  · exact Or.inr hmono
  obtain ⟨_, hmr, hsU, htV, hunion⟩ := zarankiewicz_union_and_size hs2 ht2 hr le_rfl
  have ⟨hU_lt, hV_lt⟩ := adj_colors_one_unoriented hs2 ht hr
    (zarankiewicz_rpow_arith hs2 ht2 hr le_rfl) hmono
  exact Or.inl
    (hasOrientedRainbowBipartite_of_adj_bounds hmr hsU htV hunion hU_lt hV_lt).hasRainbowCopy

/-- Existential linear-in-`r` unoriented bipartite Gallai–Ramsey theorem for $K_{s,t}$. -/
theorem exists_const_bipartite_gallaiRamsey {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      (completeBipartiteGraph (Fin (C * r)) (Fin (C * r))).IsGallaiRamsey
        (Fin r) (completeBipartiteGraph (Fin s) (Fin t))
        (completeBipartiteGraph (Fin s) (Fin t)) :=
  ⟨bipartiteLinearBoundConst s t, bipartiteLinearBoundConst_pos s t,
    fun _ hr ↦ bipartite_gallaiRamsey_linear_const hs ht hr⟩

/-- Explicit linear-in-`r` oriented bipartite Gallai–Ramsey theorem: every `Fin r`-edge-labeling
of $K_{n,n}$ with `n = orientedBipartiteLinearConst s t * r` contains either an oriented rainbow
or an oriented monochromatic copy of $K_{s,t}$. -/
theorem oriented_bipartite_gallaiRamsey_linear {s t r : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hr : 1 ≤ r) :
    IsOrientedBipartiteGallaiRamsey
      (orientedBipartiteLinearConst s t * r)
      (orientedBipartiteLinearConst s t * r) (Fin r) s t s t := by
  by_cases hstar : s = 1 ∨ t = 1
  · have hle : bipartiteLinearBoundConst s t * r ≤ orientedBipartiteLinearConst s t * r := by
      rw [orientedBipartiteLinearConst_def]; exact Nat.mul_le_mul_right r (le_max_left _ _)
    exact (isOriented_star_linear hr hstar).mono_host hle hle
  obtain ⟨hs2, ht2⟩ : 2 ≤ s ∧ 2 ≤ t := by omega
  set m₁ : ℕ := (s - 1) * s ^ (2 * t) * t ^ (2 * t)
  set m₂ : ℕ := (t - 1) * t ^ (2 * s) * s ^ (2 * s); set m : ℕ := max m₁ m₂
  have hm_eq : orientedBipartiteLinearConst s t = 3 * m := by
    rw [orientedBipartiteLinearConst_def, bipartiteLinearBoundConst_eq_of_two_le hs2 ht2,
      bipartiteLinearBoundConst_eq_of_two_le ht2 hs2, mul_assoc 3, mul_assoc 3,
      mul_assoc 3, mul_assoc 3, ← Nat.mul_max_mul_left]
  rw [hm_eq, isOrientedBipartiteGallaiRamsey_iff]; intro C
  by_cases hmono : HasOrientedMonoBipartite C s t
  · exact Or.inr hmono
  refine Or.inl ?_
  have hm₁ : m₁ ≤ m := le_max_left _ _; have hm₂ : m₂ ≤ m := le_max_right _ _
  obtain ⟨_, hmr, hsU, htV, hunion⟩ := zarankiewicz_union_and_size hs2 ht2 hr hm₁
  have hboundV : ((m : ℝ) / ((t : ℝ) - 1)) ^ ((1 : ℝ) / (s : ℝ)) *
      (((4 * m * r / (s ^ 2 * t ^ 2) : ℕ) : ℝ) - (s : ℝ) + 1) > ((3 * m * r : ℕ) : ℝ) := by
    simpa only [show t ^ 2 * s ^ 2 = s ^ 2 * t ^ 2 by ring] using
      zarankiewicz_rpow_arith ht2 hs2 hr hm₂
  exact hasOrientedRainbowBipartite_of_adj_bounds hmr hsU htV hunion
    (adj_colors_one_card_lt hs2 ht hr (zarankiewicz_rpow_arith hs2 ht2 hr hm₁) hmono)
    (adj_colors_one_card_lt_right ht2 hs hr hboundV hmono)

/-- Existential linear-in-`r` oriented bipartite Gallai–Ramsey theorem for $K_{s,t}$. -/
theorem exists_const_oriented_bipartite_gallaiRamsey {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      IsOrientedBipartiteGallaiRamsey (C * r) (C * r) (Fin r) s t s t :=
  ⟨orientedBipartiteLinearConst s t, orientedBipartiteLinearConst_pos s t,
    fun _ hr ↦ oriented_bipartite_gallaiRamsey_linear hs ht hr⟩

end MainTheorems

end Papers.arxiv_2410_07634
