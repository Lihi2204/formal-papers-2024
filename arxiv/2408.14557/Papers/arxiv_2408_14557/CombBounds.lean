module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14557.EdgeMooreTree

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Combinatorial Lower Bounds and Divisibility Conditions for VGR Graphs

Formalization of the combinatorial lower bounds (Theorems 5, 6, and 7) and handshaking/cycle-count
divisibility (Observation 3) from Section 4 of `arXiv:2408.14557v1` (lines 488–549, 594–600),
building on `Papers/arxiv_2408_14557/EdgeMooreTree.lean`. All results are proved under standard
Lean axioms.

## Main declarations

- **Theorem 5 (even girth & bipartite refinement)**:
  `Papers.arxiv_2408_14557.thm5_even_lower_bound`,
  `Papers.arxiv_2408_14557.thm5_even_closed_lower_bound`,
  `Papers.arxiv_2408_14557.thm5_even_vgrMinOrder`,
  `Papers.arxiv_2408_14557.thm5_even_bipartite_lower_bound`,
  `Papers.arxiv_2408_14557.thm5_even_bipartite_closed_lower_bound`,
  `Papers.arxiv_2408_14557.thm5_even_vgrBipartiteMinOrder`.
- **Theorem 6 (odd girth)**:
  `Papers.arxiv_2408_14557.thm6_odd_lower_bound`,
  `Papers.arxiv_2408_14557.thm6_odd_closed_lower_bound`,
  `Papers.arxiv_2408_14557.thm6_odd_vgrMinOrder`.
- **Theorem 7 (APKP edge-refined even-girth bound)**:
  `Papers.arxiv_2408_14557.apkpInnerBound`, `Papers.arxiv_2408_14557.apkpDenom`,
  `Papers.arxiv_2408_14557.apkpExcessTerm`,
  `Papers.arxiv_2408_14557.thm7_apkpDenom_pos_of_lt`,
  `Papers.arxiv_2408_14557.thm7_even_edge_lower_bound`,
  `Papers.arxiv_2408_14557.thm7_even_edge_closed_lower_bound`.
- **Observation 3 (divisibility & lifting)**:
  `Papers.arxiv_2408_14557.even_mul_degree_of_isVGRWith`,
  `Papers.arxiv_2408_14557.dvd_mul_of_isVGRWith`,
  `Papers.arxiv_2408_14557.obs_divisibility`,
  `Papers.arxiv_2408_14557.vgrMinOrder_succ_of_not_dvd_or_odd`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 4,
lines 488–549 and 594–600. Source discrepancies: the proof display of
Theorem 5 writes `(k - 1)^h - 2` in place of `(k - 1)^h - 1` (the theorem statement has
`(k - 1)^h - 1`), and closed forms with denominator `k - 2` require `3 ≤ k` (the `mooreBound`
versions hold for all `k ≥ 2`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

/-! ### 1. Theorems 5, 6, and 7: Combinatorial Lower Bounds -/

section CombBoundsTheorems

private lemma le_ceil_div_of_mul_le {a : ℤ} {k b : ℕ} (hk : 0 < k)
    (h : a ≤ (k : ℤ) * (b : ℤ)) : ⌈(a : ℚ) / (k : ℚ)⌉ ≤ (b : ℤ) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [Int.ceil_le, div_le_iff₀ hkQ]
  have hQ : (a : ℚ) ≤ (k : ℚ) * (b : ℚ) := by exact_mod_cast h
  have hmul : ((b : ℤ) : ℚ) * (k : ℚ) = (k : ℚ) * (b : ℚ) := by push_cast; ring
  linarith

private lemma color_of_walk_fin2 {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u w : V} (p : G.Walk u w), c w = if Even p.length then c u else 1 - c u
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    rw [color_of_walk_fin2 c q, Walk.length_cons]
    have hne := c.valid hadj
    have hfin : ∀ a b : Fin 2, a ≠ b → b = 1 - a ∧ a = 1 - b := by decide
    obtain ⟨h1, h2⟩ := hfin _ _ hne
    by_cases he : Even q.length
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h he).elim),
        ite_eq_right_iff.mpr (fun h ↦ ((Nat.even_add_one.mp h) he).elim), h1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.even_add_one.mpr he)).elim), h2]

private lemma edge_moore_out_sums {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h) lam)
    {u v : V} (hadj : G.Adj u v) :
    let Du := Finset.univ.filter fun w : V ↦
      G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
    let Dv := Finset.univ.filter fun w : V ↦
      G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
    let T := (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
        G.edist u w = (d : ℕ) ∧ G.edist v w = ((d + 1 : ℕ) : ℕ∞)) ∪
      (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
        G.edist v w = (d : ℕ) ∧ G.edist u w = ((d + 1 : ℕ) : ℕ∞))
    #(Finset.univ \ T) + mooreBound k (2 * h) = n ∧
    Disjoint Du Dv ∧
    ∑ a ∈ Du, (G.neighborFinset a ∩ (Finset.univ \ T)).card +
      G.edgeCycleCountOfLength (2 * h) s(u, v) = (k - 1) ^ h ∧
    ∑ b ∈ Dv, (G.neighborFinset b ∩ (Finset.univ \ T)).card +
      G.edgeCycleCountOfLength (2 * h) s(u, v) = (k - 1) ^ h := by
  intro Du Dv T
  have hh2 : 2 ≤ h := by have := hG.three_le_girth; omega
  obtain ⟨hD_card, hT_card, _, hAu, hAv, hLam_eq⟩ :=
    edge_moore_tree_even hh2 hG.isRegularOfDegree hG.egirth_eq hadj
  have hpow : (k - 1) * (k - 1) ^ (h - 1) = (k - 1) ^ h := by
    rw [← pow_succ', show h - 1 + 1 = h by omega]
  have hrem : #(Finset.univ \ T) + mooreBound k (2 * h) = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hG.card_eq, hT_card,
      Nat.sub_add_cancel hG.mooreBound_le_order]
  have hdisj : Disjoint Du Dv := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    have := Nat.cast_injective
      ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.2); omega
  have hsum_u : ∑ a ∈ Du, (G.neighborFinset a ∩ (Finset.univ \ T)).card +
      G.edgeCycleCountOfLength (2 * h) s(u, v) = (k - 1) ^ h := by
    rw [hLam_eq, add_comm, ← Finset.sum_add_distrib]
    change ∑ a ∈ Du, ((G.neighborFinset a ∩ Dv).card +
      (G.neighborFinset a ∩ (Finset.univ \ T)).card) = (k - 1) ^ h
    rw [Finset.sum_congr rfl fun a ha ↦ (hAu a ha).1, Finset.sum_const, smul_eq_mul,
      (hD_card (h - 1) (by omega)).1, mul_comm, hpow]
  have hsum_v : ∑ b ∈ Dv, (G.neighborFinset b ∩ (Finset.univ \ T)).card +
      G.edgeCycleCountOfLength (2 * h) s(u, v) = (k - 1) ^ h := by
    rw [hLam_eq, show (∑ a ∈ Du, (G.neighborFinset a ∩ Dv).card) =
      ∑ b ∈ Dv, (G.neighborFinset b ∩ Du).card from sum_card_inter_comm Du Dv,
      add_comm, ← Finset.sum_add_distrib]
    change ∑ b ∈ Dv, ((G.neighborFinset b ∩ Du).card +
      (G.neighborFinset b ∩ (Finset.univ \ T)).card) = (k - 1) ^ h
    rw [Finset.sum_congr rfl fun b hb ↦ hAv b hb, Finset.sum_const, smul_eq_mul,
      (hD_card (h - 1) (by omega)).2, mul_comm, hpow]
  exact ⟨hrem, hdisj, hsum_u, hsum_v⟩

/-- **Theorem 5 (even girth, `mooreBound` form)**: any `vgr(n, k, 2 * h, lam)`-graph satisfies
`M(k, 2h) + ⌈(2 (k - 1)^h - 2 ⌊2 λ / k⌋) / k⌉ ≤ n`. -/
theorem thm5_even_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h) lam) :
    (mooreBound k (2 * h) : ℤ) +
      ⌈((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤ (n : ℤ) := by
  classical
  have hk2 : 2 ≤ k := hG.two_le_degree
  obtain ⟨e, he, hLam_le⟩ := exists_mem_edgeSet_edgeCycleCount_le_floor hG
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := (G.mem_edgeSet (v := u) (w := v)).mp he
  obtain ⟨hrem, hdisj, hsum_u, hsum_v⟩ := edge_moore_out_sums hG hadj
  set Du := Finset.univ.filter fun w : V ↦
    G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set Dv := Finset.univ.filter fun w : V ↦
    G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set T := (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist u w = (d : ℕ) ∧ G.edist v w = ((d + 1 : ℕ) : ℕ∞)) ∪
    (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist v w = (d : ℕ) ∧ G.edist u w = ((d + 1 : ℕ) : ℕ∞))
  have hout_le : ∑ a ∈ Du, (G.neighborFinset a ∩ (Finset.univ \ T)).card +
      ∑ b ∈ Dv, (G.neighborFinset b ∩ (Finset.univ \ T)).card ≤ k * #(Finset.univ \ T) := by
    rw [← Finset.sum_union hdisj, sum_card_inter_comm]
    calc ∑ w ∈ Finset.univ \ T, (G.neighborFinset w ∩ (Du ∪ Dv)).card
        ≤ ∑ _w ∈ Finset.univ \ T, k := Finset.sum_le_sum fun w _ ↦
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (by rw [card_neighborFinset_eq_degree, hG.isRegularOfDegree w])
      _ = k * #(Finset.univ \ T) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfloor : ((G.edgeCycleCountOfLength (2 * h) s(u, v) : ℕ) : ℤ) ≤
      ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋ := by
    have hfl := nat_div_eq_int_floor_div (a := 2 * lam) (by omega : 0 < k)
    push_cast at hfl; rw [← hfl]; exact_mod_cast hLam_le
  have hceil : ⌈((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤
      (#(Finset.univ \ T) : ℤ) := by
    have hq : (((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℤ) : ℚ) =
        ((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) := by push_cast; rfl
    rw [← hq]
    refine le_ceil_div_of_mul_le (by omega : 0 < k) ?_
    have hnat : 2 * (k - 1) ^ h ≤
        k * #(Finset.univ \ T) + 2 * G.edgeCycleCountOfLength (2 * h) s(u, v) := by omega
    have hz : (2 * ((k - 1) ^ h : ℕ) : ℤ) ≤
        (k : ℤ) * (#(Finset.univ \ T) : ℤ) +
          2 * (G.edgeCycleCountOfLength (2 * h) s(u, v) : ℤ) := by
      exact_mod_cast hnat
    have hpowZ : (((k - 1) ^ h : ℕ) : ℤ) = (k - 1 : ℤ) ^ h := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hpowZ] at hz; linarith
  have hremZ : (#(Finset.univ \ T) : ℤ) + (mooreBound k (2 * h) : ℤ) = (n : ℤ) := by
    exact_mod_cast hrem
  linarith

/-- **Theorem 5 (even girth, closed form for `3 ≤ k`)**: literal formula with `k - 2`
denominator. -/
theorem thm5_even_closed_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hk : 3 ≤ k) (hG : IsVGRWith G n k (2 * h) lam) :
    ((2 * ((k - 1) ^ h - 1) / (k - 2) : ℕ) : ℤ) +
      ⌈((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤ (n : ℤ) := by
  rw [← mooreBound_even_closed_eq hk]; exact thm5_even_lower_bound hG

/-- **Theorem 5** lifted to the extremal order `vgrMinOrder k (2 * h) lam`. -/
theorem thm5_even_vgrMinOrder {k h lam : ℕ} :
    ((Int.toNat ((mooreBound k (2 * h) : ℤ) +
      ⌈((2 * ((k - 1 : ℤ) ^ h) - 2 * ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉) : ℕ) : ℕ∞) ≤
      vgrMinOrder k (2 * h) lam := by
  rw [le_vgrMinOrder_iff]; rintro v ⟨G, hG⟩
  exact Nat.cast_le.mpr (Int.toNat_le.mpr (thm5_even_lower_bound hG))

private lemma bip_ceil_step {k h lam Lam m : ℕ} (hk2 : 2 ≤ k) (hLam_le : Lam ≤ (2 * lam) / k)
    (hm : (k - 1) ^ h ≤ k * m + Lam) :
    ⌈((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤ (m : ℤ) := by
  have hfloor : (Lam : ℤ) ≤ ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋ := by
    have hfl := nat_div_eq_int_floor_div (a := 2 * lam) (by omega : 0 < k)
    push_cast at hfl; rw [← hfl]; exact_mod_cast hLam_le
  have hq : (((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℤ) : ℚ) =
      ((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) := by push_cast; rfl
  rw [← hq]
  refine le_ceil_div_of_mul_le (by omega : 0 < k) ?_
  have hz : (((k - 1) ^ h : ℕ) : ℤ) ≤ (k : ℤ) * (m : ℤ) + (Lam : ℤ) := by exact_mod_cast hm
  have hpowZ : (((k - 1) ^ h : ℕ) : ℤ) = (k - 1 : ℤ) ^ h := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hpowZ] at hz; linarith

/-- **Theorem 5 (bipartite even girth, `mooreBound` form)**: any bipartite
`vgr(n, k, 2 * h, lam)`-graph satisfies
`M(k, 2h) + 2 ⌈((k - 1)^h - ⌊2 λ / k⌋) / k⌉ ≤ n`. -/
theorem thm5_even_bipartite_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h) lam) (hbip : G.IsBipartite) :
    (mooreBound k (2 * h) : ℤ) +
      2 * ⌈((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤ (n : ℤ) := by
  classical
  obtain ⟨c⟩ := hbip
  have hk2 : 2 ≤ k := hG.two_le_degree
  obtain ⟨e, he, hLam_le⟩ := exists_mem_edgeSet_edgeCycleCount_le_floor hG
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := (G.mem_edgeSet (v := u) (w := v)).mp he
  obtain ⟨hrem, _, hsum_u, hsum_v⟩ := edge_moore_out_sums hG hadj
  set Du := Finset.univ.filter fun w : V ↦
    G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set Dv := Finset.univ.filter fun w : V ↦
    G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set T := (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist u w = (d : ℕ) ∧ G.edist v w = ((d + 1 : ℕ) : ℕ∞)) ∪
    (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist v w = (d : ℕ) ∧ G.edist u w = ((d + 1 : ℕ) : ℕ∞))
  have hfin2 : ∀ a b : Fin 2, a ≠ b ↔ b = 1 - a := by decide
  have hsub_inv : ∀ a : Fin 2, 1 - (1 - a) = a := by decide
  let colU : Fin 2 := 1 - (if Even (h - 1) then c u else 1 - c u)
  let U1 : Finset V := (Finset.univ \ T).filter fun w ↦ c w = colU
  let U2 : Finset V := (Finset.univ \ T).filter fun w ↦ c w = 1 - colU
  have hU_card : #U1 + #U2 = #(Finset.univ \ T) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      exact ((hfin2 colU (1 - colU)).mpr rfl) (h1'.symm.trans h2'))]
    congr 1; ext w; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
    have hall : ∀ a b : Fin 2, a = b ∨ a = 1 - b := by decide
    exact ⟨fun h' ↦ h'.elim And.left And.left,
      fun hw ↦ (hall (c w) colU).imp (⟨hw, ·⟩) (⟨hw, ·⟩)⟩
  have hnb_col : ∀ (S : Finset V) (col : Fin 2), (∀ x ∈ S, c x = 1 - col) →
      ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ T)).card ≤
        k * #((Finset.univ \ T).filter fun w ↦ c w = col) := fun S col hS ↦ by
    have hsub : ∀ x ∈ S, G.neighborFinset x ∩ (Finset.univ \ T) =
        G.neighborFinset x ∩ ((Finset.univ \ T).filter fun w ↦ c w = col) := fun x hx ↦ by
      ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun ⟨hadjw, hwT⟩ ↦ ⟨hadjw, hwT, ?_⟩, fun ⟨hadjw, hwT, _⟩ ↦ ⟨hadjw, hwT⟩⟩
      have hne := c.valid hadjw; rw [hS x hx] at hne
      rw [(hfin2 _ _).mp hne, hsub_inv]
    rw [Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card (hsub x hx), sum_card_inter_comm]
    calc ∑ w ∈ (Finset.univ \ T).filter (c · = col), (G.neighborFinset w ∩ S).card
        ≤ ∑ _w ∈ (Finset.univ \ T).filter (c · = col), k := Finset.sum_le_sum fun w _ ↦
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (by rw [card_neighborFinset_eq_degree, hG.isRegularOfDegree w])
      _ = k * #((Finset.univ \ T).filter fun w ↦ c w = col) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU1_le : ∑ a ∈ Du, (G.neighborFinset a ∩ (Finset.univ \ T)).card ≤ k * #U1 :=
    hnb_col Du colU fun a ha ↦ by
      obtain ⟨p, _, hplen⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp ha).2.1
      rw [color_of_walk_fin2 c p, hplen]; dsimp only [colU]; rw [hsub_inv]
  have hU2_le : ∑ b ∈ Dv, (G.neighborFinset b ∩ (Finset.univ \ T)).card ≤ k * #U2 :=
    hnb_col Dv (1 - colU) fun b hb ↦ by
      obtain ⟨p, _, hplen⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hb).2.1
      rw [color_of_walk_fin2 c p, hplen, (hfin2 (c u) (c v)).mp (c.valid hadj), hsub_inv]
      dsimp only [colU]; split_ifs <;> simp [hsub_inv]
  have hceil1 := bip_ceil_step hk2 hLam_le (m := #U1)
    (by rw [← hsum_u]; exact Nat.add_le_add_right hU1_le _)
  have hceil2 := bip_ceil_step hk2 hLam_le (m := #U2)
    (by rw [← hsum_v]; exact Nat.add_le_add_right hU2_le _)
  have hsum_card : (#U1 : ℤ) + (#U2 : ℤ) + (mooreBound k (2 * h) : ℤ) = (n : ℤ) := by
    have : #U1 + #U2 + mooreBound k (2 * h) = n := by rw [hU_card, hrem]
    exact_mod_cast this
  linarith

/-- **Theorem 5 (bipartite even girth, closed form for `3 ≤ k`)**. -/
theorem thm5_even_bipartite_closed_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hk : 3 ≤ k) (hG : IsVGRWith G n k (2 * h) lam) (hbip : G.IsBipartite) :
    ((2 * ((k - 1) ^ h - 1) / (k - 2) : ℕ) : ℤ) +
      2 * ⌈((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉ ≤ (n : ℤ) := by
  rw [← mooreBound_even_closed_eq hk]; exact thm5_even_bipartite_lower_bound hG hbip

/-- **Theorem 5 (bipartite)** lifted to `vgrBipartiteMinOrder k (2 * h) lam`. -/
theorem thm5_even_vgrBipartiteMinOrder {k h lam : ℕ} :
    ((Int.toNat ((mooreBound k (2 * h) : ℤ) +
      2 * ⌈((((k - 1 : ℤ) ^ h) - ⌊(2 * (lam : ℚ)) / (k : ℚ)⌋) : ℚ) / (k : ℚ)⌉) : ℕ) : ℕ∞) ≤
      vgrBipartiteMinOrder k (2 * h) lam := by
  rw [le_vgrBipartiteMinOrder_iff]; rintro v ⟨G, hG, hbip⟩
  exact Nat.cast_le.mpr (Int.toNat_le.mpr (thm5_even_bipartite_lower_bound hG hbip))

/-- **Theorem 6 (odd girth, `mooreBound` form)**: any `vgr(n, k, 2 * h + 1, lam)`-graph satisfies
`M(k, 2h + 1) + ⌈(k (k - 1)^h - 2 λ) / k⌉ ≤ n`. -/
theorem thm6_odd_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h + 1) lam) :
    (mooreBound k (2 * h + 1) : ℤ) +
      ⌈((((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℚ) / (k : ℚ))⌉ ≤ (n : ℤ) := by
  classical
  have hk2 : 2 ≤ k := hG.two_le_degree
  have hh1 : 1 ≤ h := by have := hG.three_le_girth; omega
  obtain ⟨u⟩ := hG.nonempty
  let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u x = m
  let ball := (Finset.range (h + 1)).biUnion S
  obtain ⟨hS0, hS_card, _, hpar⟩ :=
    sphere_structure hh1 le_rfl hG.isRegularOfDegree hG.egirth_eq u
  have hball_card : #ball = mooreBound k (2 * h + 1) := by
    have hdisj : (Finset.range (h + 1) : Set ℕ).PairwiseDisjoint S := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro x hi hj
      exact hij (Nat.cast_injective
        ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', hS0, add_comm,
      mooreBound_of_odd k ⟨h, rfl⟩, mooreBoundOdd_def]
    simp only [show (2 * h + 1 - 1) / 2 = h by omega, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      simpa [S] using hS_card (i + 1) (Nat.succ_pos i) (by have := Finset.mem_range.mp hi; omega)
  have h2lam : 2 * lam = ∑ a ∈ S h, (G.neighborFinset a ∩ S h).card := by
    rw [← hG.vertexCycleCount_eq u, odd_vertexCycleCount_eq_card_midEdges hh1 hG.egirth_eq u,
      two_mul_card_sym2_filter, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, mem_edgeFinset,
      mem_edgeSet]
    exact ⟨fun ⟨hb, _, hadj⟩ ↦ ⟨hadj, Finset.mem_filter.mpr hb⟩,
      fun ⟨hadj, hb⟩ ↦ ⟨Finset.mem_filter.mp hb, hadj.ne, hadj⟩⟩
  have ha_split : ∀ a ∈ S h, (G.neighborFinset a ∩ S h).card +
      (G.neighborFinset a ∩ (Finset.univ \ ball)).card = k - 1 := fun a ha ↦ by
    obtain ⟨p, hp, hadjp, hun⟩ := hpar a ha
    have hdisj : Disjoint (S h) (Finset.univ \ ball) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      (Finset.mem_sdiff.mp hw2).2
        (Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr (by omega), hw1⟩)
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left]
    have heq : G.neighborFinset a ∩ (S h ∪ (Finset.univ \ ball)) =
        (G.neighborFinset a).erase p := by
      ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨hw, hw'⟩ ↦ ⟨fun hwp ↦ ?_, hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, ?_⟩⟩
      · subst hwp; rcases hw' with h1 | h2
        · have := Nat.cast_injective ((Finset.mem_filter.mp hp).2.symm.trans
            (Finset.mem_filter.mp h1).2); omega
        · exact h2 (Finset.mem_biUnion.mpr ⟨h - 1, Finset.mem_range.mpr (by omega), hp⟩)
      · by_cases hwB : w ∈ ball
        · left; obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp hwB
          rcases eq_or_lt_of_le (by have := Finset.mem_range.mp hm; omega : m ≤ h) with rfl | hmlt
          · exact hwm
          · exact absurd (hun w hw ((Finset.mem_filter.mp hwm).2 ▸ Nat.cast_lt.mpr hmlt)) hne
        · exact Or.inr hwB
    rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadjp),
      card_neighborFinset_eq_degree, hG.isRegularOfDegree a]
  have hout_eq : ∑ a ∈ S h, (G.neighborFinset a ∩ (Finset.univ \ ball)).card + 2 * lam =
      k * (k - 1) ^ h := by
    rw [h2lam, add_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl ha_split,
      Finset.sum_const, smul_eq_mul, hS_card h hh1 le_rfl]
    conv_rhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    ring
  have hout_le : ∑ a ∈ S h, (G.neighborFinset a ∩ (Finset.univ \ ball)).card ≤
      k * #(Finset.univ \ ball) := by
    rw [sum_card_inter_comm]
    calc ∑ w ∈ Finset.univ \ ball, (G.neighborFinset w ∩ S h).card
        ≤ ∑ _w ∈ Finset.univ \ ball, k := Finset.sum_le_sum fun w _ ↦
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (by rw [card_neighborFinset_eq_degree, hG.isRegularOfDegree w])
      _ = k * #(Finset.univ \ ball) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrem : #(Finset.univ \ ball) + mooreBound k (2 * h + 1) = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ball), Finset.card_univ, hG.card_eq,
      hball_card, Nat.sub_add_cancel hG.mooreBound_le_order]
  have hceil : ⌈((((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℚ) / (k : ℚ))⌉ ≤
      (#(Finset.univ \ ball) : ℤ) := by
    have hq : (((((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℤ) : ℚ)) =
        (((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℚ) := by push_cast; rfl
    rw [← hq]
    refine le_ceil_div_of_mul_le (by omega : 0 < k) ?_
    have hnat : k * (k - 1) ^ h ≤ k * #(Finset.univ \ ball) + 2 * lam := by omega
    have hz : ((k * (k - 1) ^ h : ℕ) : ℤ) ≤
        (k : ℤ) * (#(Finset.univ \ ball) : ℤ) + 2 * (lam : ℤ) := by exact_mod_cast hnat
    have hpowZ : ((k * (k - 1) ^ h : ℕ) : ℤ) = (k : ℤ) * ((k - 1 : ℤ) ^ h) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hremZ : (#(Finset.univ \ ball) : ℤ) + (mooreBound k (2 * h + 1) : ℤ) = (n : ℤ) := by
    exact_mod_cast hrem
  linarith

/-- **Theorem 6 (odd girth, closed form for `3 ≤ k`)**. -/
theorem thm6_odd_closed_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hk : 3 ≤ k) (hG : IsVGRWith G n k (2 * h + 1) lam) :
    ((k * (k - 1) ^ h - 2) / (k - 2) : ℕ) +
      ⌈((((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℚ) / (k : ℚ))⌉ ≤ (n : ℤ) := by
  rw [← mooreBound_odd_closed_eq hk]; exact thm6_odd_lower_bound hG

/-- **Theorem 6** lifted to `vgrMinOrder k (2 * h + 1) lam`. -/
theorem thm6_odd_vgrMinOrder {k h lam : ℕ} :
    ((Int.toNat ((mooreBound k (2 * h + 1) : ℤ) +
      ⌈((((k : ℤ) * ((k - 1 : ℤ) ^ h) - 2 * (lam : ℤ)) : ℚ) / (k : ℚ))⌉) : ℕ) : ℕ∞) ≤
      vgrMinOrder k (2 * h + 1) lam := by
  rw [le_vgrMinOrder_iff]; rintro v ⟨G, hG⟩
  exact Nat.cast_le.mpr (Int.toNat_le.mpr (thm6_odd_lower_bound hG))

/-- Inner APKP cycle-count lower bound `max(0, ⌈Λ^2 / (2 (k - 1)^(h - 1)) - Λ / 2⌉)`. -/
def apkpInnerBound (k h Lambda : ℕ) : ℤ :=
  max 0 ⌈(Lambda : ℚ) ^ 2 / (2 * ((k - 1 : ℚ)) ^ (h - 1)) - (Lambda : ℚ) / 2⌉

/-- Definitional unfolding of `apkpInnerBound`. -/
theorem apkpInnerBound_def (k h Lambda : ℕ) :
    apkpInnerBound k h Lambda =
      max 0 ⌈(Lambda : ℚ) ^ 2 / (2 * ((k - 1 : ℚ)) ^ (h - 1)) - (Lambda : ℚ) / 2⌉ := by rfl

/-- APKP denominator `2 λ - 3 Λ + (k - 1)^h - 2 * apkpInnerBound k h Λ`. -/
def apkpDenom (k h lam Lambda : ℕ) : ℤ :=
  2 * (lam : ℤ) - 3 * (Lambda : ℤ) + ((k - 1 : ℤ) ^ h) - 2 * apkpInnerBound k h Lambda

/-- Definitional unfolding of `apkpDenom`. -/
theorem apkpDenom_def (k h lam Lambda : ℕ) :
    apkpDenom k h lam Lambda =
      2 * (lam : ℤ) - 3 * (Lambda : ℤ) + ((k - 1 : ℤ) ^ h) - 2 * apkpInnerBound k h Lambda := by
  rfl

/-- APKP excess-vertex term `⌈((k - 1)^h - Λ)^2 / apkpDenom k h lam Λ⌉`. -/
def apkpExcessTerm (k h lam Lambda : ℕ) : ℤ :=
  ⌈((((k - 1 : ℤ) ^ h - (Lambda : ℤ)) : ℚ) ^ 2) / (apkpDenom k h lam Lambda : ℚ)⌉

/-- Definitional unfolding of `apkpExcessTerm`. -/
theorem apkpExcessTerm_def (k h lam Lambda : ℕ) :
    apkpExcessTerm k h lam Lambda =
      ⌈((((k - 1 : ℤ) ^ h - (Lambda : ℤ)) : ℚ) ^ 2) / (apkpDenom k h lam Lambda : ℚ)⌉ := by rfl

private lemma thm7_sum_sq_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k h lam Lambda : ℕ}
    (hG : IsVGRWith G n k (2 * h) lam) {u v : V} (hadj : G.Adj u v)
    (hLam : G.edgeCycleCountOfLength (2 * h) s(u, v) = Lambda) :
    let Du := Finset.univ.filter fun w : V ↦
      G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
    let Dv := Finset.univ.filter fun w : V ↦
      G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
    let M := (Finset.univ.filter fun w : V ↦ G.edist u w = (h : ℕ)) \ Dv
    (#M : ℤ) ≤ (n : ℤ) - (mooreBound k (2 * h) : ℤ) ∧
    (∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ)) = ((k - 1 : ℤ) ^ h) - (Lambda : ℤ) ∧
    (∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) ^ 2) ≤ apkpDenom k h lam Lambda := by
  intro Du Dv M
  have hk2 : 2 ≤ k := hG.two_le_degree
  have hh2 : 2 ≤ h := by have := hG.three_le_girth; omega
  obtain ⟨hD_card, hT_card, hM_sub, hAu, _, hLam_eq⟩ :=
    edge_moore_tree_even hh2 hG.isRegularOfDegree hG.egirth_eq hadj
  set T := (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist u w = (d : ℕ) ∧ G.edist v w = ((d + 1 : ℕ) : ℕ∞)) ∪
    (Finset.range h).biUnion (fun d ↦ Finset.univ.filter fun w : V ↦
      G.edist v w = (d : ℕ) ∧ G.edist u w = ((d + 1 : ℕ) : ℕ∞))
  set Sh := Finset.univ.filter fun w : V ↦ G.edist u w = (h : ℕ)
  set Sp := Finset.univ.filter fun a : V ↦ G.edist u a = ((h - 1 : ℕ) : ℕ∞)
  have hM_card_le : (#M : ℤ) ≤ (n : ℤ) - (mooreBound k (2 * h) : ℤ) := by
    have h1 : #M ≤ #(Finset.univ \ T) := Finset.card_le_card hM_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hG.card_eq, hT_card]
      at h1
    have := hG.mooreBound_le_order; omega
  have hsum_y : ∑ w ∈ Dv, (G.neighborFinset w ∩ Du).card = Lambda := by
    rw [sum_card_inter_comm]; exact hLam_eq.symm.trans hLam
  have hsum_x_nat : ∑ w ∈ M, (G.neighborFinset w ∩ Du).card + Lambda = (k - 1) ^ h := by
    rw [sum_card_inter_comm, ← hLam, hLam_eq, add_comm, ← Finset.sum_add_distrib]
    have hstep : ∀ a ∈ Du,
        (G.neighborFinset a ∩ Dv).card + (G.neighborFinset a ∩ M).card = k - 1 :=
      fun a ha ↦ by rw [← (hAu a ha).2]; exact (hAu a ha).1
    change ∑ a ∈ Du, ((G.neighborFinset a ∩ Dv).card + (G.neighborFinset a ∩ M).card) = (k - 1) ^ h
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul,
      (hD_card (h - 1) (by omega)).1, mul_comm, ← pow_succ', show h - 1 + 1 = h by omega]
  have hsum_x : ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) =
      ((k - 1 : ℤ) ^ h) - (Lambda : ℤ) := by
    have h1 : ((∑ w ∈ M, (G.neighborFinset w ∩ Du).card : ℕ) : ℤ) + (Lambda : ℤ) =
        (((k - 1 : ℕ) ^ h : ℕ) : ℤ) := by exact_mod_cast hsum_x_nat
    rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at h1; linarith
  have hSp_part : Sp = Du ∪ Finset.univ.filter (fun w : V ↦
      G.edist v w = ((h - 2 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 : ℕ) : ℕ∞)) := by
    ext w; simp only [Sp, Du, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hed ↦ ?_, fun h' ↦ h'.elim And.left And.right⟩
    rcases edist_symm_layer hadj hG.egirth_eq (d := h - 1) le_rfl hed with h1 | ⟨_, h2⟩
    · exact Or.inl ⟨hed, h1⟩
    · exact Or.inr ⟨by simpa [show h - 1 - 1 = h - 2 by omega] using h2, hed⟩
  have hM_deg : ∀ w ∈ M, G.neighborFinset w ∩ Sp = G.neighborFinset w ∩ Du := fun w hw ↦ by
    ext a; simp only [hSp_part, Finset.mem_inter, Finset.mem_union, mem_neighborFinset]
    refine ⟨fun ⟨hadjw, ha⟩ ↦ ⟨hadjw, ha.elim id fun ha2 ↦ False.elim ?_⟩,
      fun ⟨hadjw, ha⟩ ↦ ⟨hadjw, Or.inl ha⟩⟩
    have hedw : G.edist u w = (h : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have htri := G.edist_triangle (u := v) (v := a) (w := w)
    rw [(Finset.mem_filter.mp ha2).2.1, edist_eq_one_iff_adj.mpr hadjw.symm] at htri
    have hle : G.edist v w ≤ ((h - 1 : ℕ) : ℕ∞) :=
      htri.trans_eq (by exact_mod_cast (by omega : h - 2 + 1 = h - 1))
    have hge : ((h - 1 : ℕ) : ℕ∞) ≤ G.edist v w := by
      have ht2 := G.edist_triangle (u := u) (v := v) (w := w)
      rw [hedw, edist_eq_one_iff_adj.mpr hadj] at ht2
      cases hv : G.edist v w with
      | top => exact le_top
      | coe d =>
        rw [hv] at ht2; exact Nat.cast_le.mpr (by
          have := Nat.cast_le.mp (ht2.trans_eq (Nat.cast_add 1 d).symm); omega)
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_antisymm hle hge, by simpa [show h - 1 + 1 = h by omega] using hedw⟩)
  have hDv_deg : ∀ w ∈ Dv,
      (G.neighborFinset w ∩ Sp).card = (G.neighborFinset w ∩ Du).card + 1 := by
    intro w hw
    obtain ⟨_, _, _, hpar_v⟩ :=
      sphere_structure (t := h - 1) (by omega) (by omega) hG.isRegularOfDegree hG.egirth_eq v
    obtain ⟨p, hp, hadjp, hun⟩ := hpar_v w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩)
    have hpu : G.edist u p = ((h - 1 : ℕ) : ℕ∞) := by
      have hpv : G.edist v p = ((h - 2 : ℕ) : ℕ∞) := by
        simpa [show h - 1 - 1 = h - 2 by omega] using (Finset.mem_filter.mp hp).2
      refine le_antisymm ?_ ?_
      · have htri := G.edist_triangle (u := u) (v := v) (w := p)
        rw [edist_eq_one_iff_adj.mpr hadj, hpv] at htri
        exact htri.trans_eq (by exact_mod_cast (by omega : 1 + (h - 2) = h - 1))
      · have htri := G.edist_triangle (u := u) (v := p) (w := w)
        rw [(Finset.mem_filter.mp hw).2.2, edist_eq_one_iff_adj.mpr hadjp.symm] at htri
        cases hu' : G.edist u p with
        | top => exact le_top
        | coe d =>
          rw [hu'] at htri; exact Nat.cast_le.mpr (by
            have := Nat.cast_le.mp (htri.trans_eq (Nat.cast_add d 1).symm); omega)
    have hsp_eq : G.neighborFinset w ∩ Sp = insert p (G.neighborFinset w ∩ Du) := by
      ext a; simp only [hSp_part, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hadja, ha⟩ ↦ ha.elim (fun h1 ↦ Or.inr ⟨hadja, h1⟩)
        (fun h2 ↦ Or.inl (hun a hadja (h2.1 ▸ Nat.cast_lt.mpr (by omega)))), fun h' ↦ ?_⟩
      rcases h' with rfl | ⟨hadja, ha1⟩
      · exact ⟨hadjp, Or.inr ⟨by simpa [show h - 1 - 1 = h - 2 by omega] using
          (Finset.mem_filter.mp hp).2, hpu⟩⟩
      · exact ⟨hadja, Or.inl ha1⟩
    have hp_not : p ∉ G.neighborFinset w ∩ Du := fun hmem ↦ by
      have := Nat.cast_injective ((Finset.mem_filter.mp hp).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2.2); omega
    rw [hsp_eq, Finset.card_insert_of_notMem hp_not]
  have h2lam := even_cycles_eq_sum_antipodal hh2 hG.egirth_eq u
  rw [hG.vertexCycleCount_eq u] at h2lam
  have hSh_eq : Sh = Dv ∪ M := by
    ext w; simp only [Sh, Dv, M, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, show h - 1 + 1 = h by omega]; tauto
  change 2 * lam = ∑ w ∈ Sh, (G.neighborFinset w ∩ Sp).card *
    ((G.neighborFinset w ∩ Sp).card - 1) at h2lam
  have hsum_Dv : ∑ w ∈ Dv, (G.neighborFinset w ∩ Sp).card *
      ((G.neighborFinset w ∩ Sp).card - 1) =
      (∑ w ∈ Dv, (G.neighborFinset w ∩ Du).card * ((G.neighborFinset w ∩ Du).card - 1)) +
        2 * Lambda := by
    rw [← hsum_y, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hDv_deg w hw]; set y := (G.neighborFinset w ∩ Du).card
    cases y with | zero => simp | succ y => simp only [Nat.add_sub_cancel]; ring
  have hsum_M : ∑ w ∈ M, (G.neighborFinset w ∩ Sp).card *
      ((G.neighborFinset w ∩ Sp).card - 1) =
      ∑ w ∈ M, (G.neighborFinset w ∩ Du).card * ((G.neighborFinset w ∩ Du).card - 1) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [hM_deg w hw]
  rw [hSh_eq, Finset.sum_union Finset.disjoint_sdiff, hsum_Dv, hsum_M] at h2lam
  have hcs_y : 2 * apkpInnerBound k h Lambda ≤
      ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1) := by
    have hnonneg : (0 : ℤ) ≤ ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1) :=
      Finset.sum_nonneg fun w _ ↦ by
        set y := (G.neighborFinset w ∩ Du).card
        cases y with
        | zero => simp
        | succ y => push_cast; simp only [add_sub_cancel_right]; positivity
    have heven_y : (2 : ℤ) ∣ ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1) :=
      Finset.dvd_sum fun w _ ↦ by
        set y := (G.neighborFinset w ∩ Du).card
        rcases Nat.even_or_odd y with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨(m : ℤ) * ((y : ℤ) - 1), by rw [hm]; push_cast; ring⟩
        · exact ⟨(y : ℤ) * (m : ℤ), by rw [hm]; push_cast; ring⟩
    obtain ⟨c, hc⟩ := heven_y
    rw [hc]; refine mul_le_mul_of_nonneg_left ?_ (by decide)
    rw [apkpInnerBound_def]; refine max_le (by omega) (Int.ceil_le.mpr ?_)
    have hcsQ := sq_sum_le_card_mul_sum_sq (s := Dv)
      (f := fun w ↦ ((G.neighborFinset w ∩ Du).card : ℚ))
    have hcardDv : (#Dv : ℚ) = ((k - 1 : ℚ)) ^ (h - 1) := by
      rw [(hD_card (h - 1) (by omega)).2, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hsumQ : ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℚ) = (Lambda : ℚ) := by
      exact_mod_cast hsum_y
    have hcQ : 2 * (c : ℚ) =
        (∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℚ) ^ 2) - (Lambda : ℚ) := by
      have hc' : 2 * (c : ℚ) = ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℚ) *
          (((G.neighborFinset w ∩ Du).card : ℚ) - 1) := by exact_mod_cast hc.symm
      rw [← hsumQ, hc', ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcardDv, hsumQ] at hcsQ
    have hKpos : (0 : ℚ) < 2 * ((k - 1 : ℚ)) ^ (h - 1) := by
      have : (0 : ℚ) < (k - 1 : ℚ) := by
        have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        linarith
      positivity
    have hsum_sq : ∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℚ) ^ 2 =
        2 * (c : ℚ) + (Lambda : ℚ) := by linarith
    have hid : ((c : ℚ) + (Lambda : ℚ) / 2) * (2 * ((k - 1 : ℚ)) ^ (h - 1)) =
        ((k - 1 : ℚ)) ^ (h - 1) * (2 * (c : ℚ) + (Lambda : ℚ)) := by ring
    rw [sub_le_iff_le_add, div_le_iff₀ hKpos, hid, ← hsum_sq]
    exact hcsQ
  have h2lamZ : 2 * (lam : ℤ) =
      (∑ w ∈ Dv, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1)) +
      2 * (Lambda : ℤ) +
      ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1) := by
    have hcast : ∀ s : Finset V, ((∑ w ∈ s, (G.neighborFinset w ∩ Du).card *
        ((G.neighborFinset w ∩ Du).card - 1) : ℕ) : ℤ) =
        ∑ w ∈ s, ((G.neighborFinset w ∩ Du).card : ℤ) *
          (((G.neighborFinset w ∩ Du).card : ℤ) - 1) := fun s ↦ by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      set y := (G.neighborFinset w ∩ Du).card; cases y <;> simp
    have h2' : (2 * (lam : ℤ)) =
        ((∑ w ∈ Dv, (G.neighborFinset w ∩ Du).card *
          ((G.neighborFinset w ∩ Du).card - 1) : ℕ) : ℤ) +
        2 * (Lambda : ℤ) +
        ((∑ w ∈ M, (G.neighborFinset w ∩ Du).card *
          ((G.neighborFinset w ∩ Du).card - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2lam
    rwa [hcast Dv, hcast M] at h2'
  have hsq_id : ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) ^ 2 =
      (∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) *
        (((G.neighborFinset w ∩ Du).card : ℤ) - 1)) +
      ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hM_card_le, hsum_x, ?_⟩
  rw [apkpDenom_def, hsq_id, hsum_x]; linarith

/-- Strict positivity of the APKP denominator `apkpDenom k h lam Lambda` whenever an edge `e`
has `Lambda = G.edgeCycleCountOfLength (2 * h) e < (k - 1)^h`. -/
theorem thm7_apkpDenom_pos_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam Lambda : ℕ} (hG : IsVGRWith G n k (2 * h) lam)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hLam : G.edgeCycleCountOfLength (2 * h) e = Lambda)
    (hlt : Lambda < (k - 1) ^ h) : 0 < apkpDenom k h lam Lambda := by
  classical
  have hk2 : 2 ≤ k := hG.two_le_degree
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨_, hsum_x, hsq_le⟩ :=
    thm7_sum_sq_bound hG ((G.mem_edgeSet (v := u) (w := v)).mp he) hLam
  set Du := Finset.univ.filter fun w : V ↦
    G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set Dv := Finset.univ.filter fun w : V ↦
    G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set M := (Finset.univ.filter fun w : V ↦ G.edist u w = (h : ℕ)) \ Dv
  have hsum_pos : 0 < ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) := by
    rw [hsum_x]
    have h1 : (Lambda : ℤ) < (((k - 1 : ℕ) ^ h : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at h1; linarith
  have hle_sq : ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) ≤
      ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℤ) ^ 2 :=
    Finset.sum_le_sum fun w _ ↦ by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (G.neighborFinset w ∩ Du).card
  linarith

/-- **Theorem 7 (even girth, `mooreBound` form)**: if a `vgr(n, k, 2 * h, lam)`-graph has an edge
lying on `Lambda` girth-cycles, then `M(k, 2h) + apkpExcessTerm k h lam Lambda ≤ n`. -/
theorem thm7_even_edge_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam Lambda : ℕ} (hG : IsVGRWith G n k (2 * h) lam)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hLam : G.edgeCycleCountOfLength (2 * h) e = Lambda) :
    (mooreBound k (2 * h) : ℤ) + apkpExcessTerm k h lam Lambda ≤ (n : ℤ) := by
  classical
  have hk2 : 2 ≤ k := hG.two_le_degree
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hM_le, hsum_x, hsq_le⟩ :=
    thm7_sum_sq_bound hG ((G.mem_edgeSet (v := u) (w := v)).mp he) hLam
  set Du := Finset.univ.filter fun w : V ↦
    G.edist u w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist v w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set Dv := Finset.univ.filter fun w : V ↦
    G.edist v w = ((h - 1 : ℕ) : ℕ∞) ∧ G.edist u w = ((h - 1 + 1 : ℕ) : ℕ∞)
  set M := (Finset.univ.filter fun w : V ↦ G.edist u w = (h : ℕ)) \ Dv
  have hsum_nn : 0 ≤ ((k - 1 : ℤ) ^ h) - (Lambda : ℤ) := by
    rw [← hsum_x]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · rw [apkpExcessTerm_def]
    have hnum0 : ((((k - 1 : ℤ) ^ h) - (Lambda : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hzero.symm
    have hnum0' : ((((k - 1 : ℤ) : ℚ) ^ h) - ((Lambda : ℤ) : ℚ)) = 0 := by
      simpa using hnum0
    rw [hnum0']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Int.ceil_zero,
      add_zero]
    exact_mod_cast hG.mooreBound_le_order
  · have hlt : Lambda < (k - 1) ^ h := by
      have : (Lambda : ℤ) < (((k - 1 : ℕ) ^ h : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]; linarith
      exact_mod_cast this
    have hden_pos : (0 : ℚ) < (apkpDenom k h lam Lambda : ℚ) := by
      exact_mod_cast thm7_apkpDenom_pos_of_lt hG he hLam hlt
    have hcsQ := sq_sum_le_card_mul_sum_sq (s := M)
      (f := fun w ↦ ((G.neighborFinset w ∩ Du).card : ℚ))
    have hsumQ : ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℚ) =
        (((k - 1 : ℤ) ^ h - (Lambda : ℤ)) : ℚ) := by exact_mod_cast hsum_x
    have hsqQ : ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℚ) ^ 2 ≤
        (apkpDenom k h lam Lambda : ℚ) := by exact_mod_cast hsq_le
    rw [hsumQ] at hcsQ
    have hceil_le : apkpExcessTerm k h lam Lambda ≤ (#M : ℤ) := by
      rw [apkpExcessTerm_def, Int.ceil_le, div_le_iff₀ hden_pos]
      have hM_nn : (0 : ℚ) ≤ (#M : ℚ) := by positivity
      calc ((((k - 1 : ℤ) ^ h - (Lambda : ℤ)) : ℚ) ^ 2)
          ≤ (#M : ℚ) * ∑ w ∈ M, ((G.neighborFinset w ∩ Du).card : ℚ) ^ 2 := hcsQ
        _ ≤ (#M : ℚ) * (apkpDenom k h lam Lambda : ℚ) := mul_le_mul_of_nonneg_left hsqQ hM_nn
        _ = ((#M : ℤ) : ℚ) * (apkpDenom k h lam Lambda : ℚ) := by norm_cast
    linarith

/-- **Theorem 7 (even girth, closed form for `3 ≤ k`)**. -/
theorem thm7_even_edge_closed_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam Lambda : ℕ} (hk : 3 ≤ k) (hG : IsVGRWith G n k (2 * h) lam)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hLam : G.edgeCycleCountOfLength (2 * h) e = Lambda) :
    ((2 * ((k - 1) ^ h - 1) / (k - 2) : ℕ) : ℤ) + apkpExcessTerm k h lam Lambda ≤ (n : ℤ) := by
  rw [← mooreBound_even_closed_eq hk]; exact thm7_even_edge_lower_bound hG he hLam

end CombBoundsTheorems

/-! ### 2. Observation 3: Handshaking Parity, Cycle Divisibility, and Order Lifting -/

section Observation3

/-- By the handshaking lemma, every `vgr(v, k, g, lam)`-graph satisfies `Even (v * k)`. -/
theorem even_mul_degree_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (hG : IsVGRWith G v k g lam) : Even (v * k) := by
  classical
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hreg : ∀ u : V, G.degree u = k := hG.isRegularOfDegree
  rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, Finset.card_univ, hG.card_eq,
    smul_eq_mul] at hhs
  exact ⟨G.edgeFinset.card, by omega⟩

/-- In every `vgr(v, k, g, lam)`-graph, the girth `g` divides `v * lam`. -/
theorem dvd_mul_of_isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (hG : IsVGRWith G v k g lam) : g ∣ v * lam :=
  ⟨G.cycleCount g, (mul_cycleCount_eq_of_isVGRWith hG).symm⟩

/-- **Observation 3**: a `vgr(v, k, g, lam)`-graph has exactly
`(v * lam) / g` girth-cycles. -/
theorem obs_divisibility {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (hG : IsVGRWith G v k g lam) :
    G.cycleCount g = (v * lam) / g := by
  have hg_pos : 0 < g := by have := hG.three_le_girth; omega
  rw [← mul_cycleCount_eq_of_isVGRWith hG, Nat.mul_div_right _ hg_pos]

/-- Recursive divisibility and parity lifting for `vgrMinOrder`: if `v ≤ n(k, g, lam)` and `v`
violates `Even (v * k) ∧ g ∣ v * lam`, then `v + 1 ≤ n(k, g, lam)`. -/
theorem vgrMinOrder_succ_of_not_dvd_or_odd {v k g lam : ℕ}
    (hle : (v : ℕ∞) ≤ vgrMinOrder k g lam) (hfail : ¬ (Even (v * k) ∧ g ∣ v * lam)) :
    ((v + 1 : ℕ) : ℕ∞) ≤ vgrMinOrder k g lam := by
  rw [le_vgrMinOrder_iff] at hle ⊢
  intro n hn; have hvn : v ≤ n := Nat.cast_le.mp (hle n hn)
  refine Nat.cast_le.mpr ?_
  rcases eq_or_lt_of_le hvn with rfl | hlt
  · obtain ⟨G, hG⟩ := hn
    exact (hfail ⟨even_mul_degree_of_isVGRWith hG, dvd_mul_of_isVGRWith hG⟩).elim
  · omega

end Observation3

end Papers.arxiv_2408_14557
