module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "Relations between
   average shortest path length and another centralities in graphs", arXiv:2412.03601 (v1),
   https://arxiv.org/abs/2412.03601, DOI: https://doi.org/10.31857/S0005231025050072. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.03601/README.md.
-/

public import «Papers».arxiv_2412_03601.Neighborhoods

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closeness Centrality, Radiality, and Clustering Bounds (`arXiv:2412.03601v1`)

This module formalizes the Section 2 centrality boundedness remark (line `98`) and the
closeness-centrality and radiality results from Section 3 (lines `195–241`) of Mikhail Tuzhilin,
*"Relations between average shortest path length and another centralities in graphs"*
(`arXiv:2412.03601v1`):

* **Section 2 boundedness remark** (line `98`): nonnegativity of `L(G)`, `c_i`, `C_{WS}(G)`,
  `C(G)`, `Clo(v)`, `Rad(v)`, and `Str(i)`, together with `≤ 1` bounds for `c_i`, `C_{WS}(G)`,
  `C(G)`, and `Clo(v)` (`centralities_nonneg_and_le_one`).
* **Lemma 3** (lines `195–206`): `L(G) ≥ n / ∑_{v ∈ V} Clo(v)`
  (`meanDist_ge_card_div_sum_closenessCentrality`), together with the equality characterization
  when all vertex total distances `∑_t dist(v, t)` are equal
  (`meanDist_eq_card_div_sum_closenessCentrality_iff`).
* **Lemma 4** (`\label{lm3}`, lines `210–220`): `L(G) = diam(G) + 1 - (1 / n) ∑_{v ∈ V} Rad(v)`
  (`meanDist_eq_diam_add_one_sub_avg_radiality`).
* **Theorem 3** (lines `223–241`):
  `C_{WS}(G) / 2 ≥ (1 / n) ∑_{i ∈ V} (∑_{v ∈ N(i)} \overline{Rad}(v)) / d_i - 2 +
  #{N(i) complete} / n` (`localClusteringCoeff_div_two_ge_radiality_bound`), including the
  intrinsic-vs-ambient distance inequality on `N'(i)` (`L_int(N'(i)) ≥ L_amb(N'(i))`), exact
  diameter evaluation `diam(N'(i)) = 2 - χ_{K_{d_i}}(N(i))` for `1 ≤ d_i`, and the `pathGraph 3`
  counterexample to the equality in line `231` (`not_thm3_proof_equality_pathGraph_three`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.03601v1`), lines `98` and
`195–241`. See `README.md#formalization-notes` for the `=` vs. `≤` step in the proof of
Theorem 3.
-/

public section

namespace Papers.arxiv_2412_03601

open SimpleGraph

section ClosenessAndRadiality

variable {V : Type*}

/-- **Section 2 boundedness remark (`main.tex:98`)**: in any finite connected simple graph `G`,
all graph centralities are nonnegative, and `c_i`, `C_{WS}(G)`, `C(G)`, and `Clo(v)` lie in
`[0, 1]`. -/
theorem centralities_nonneg_and_le_one [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (i v : V) :
    0 ≤ G.meanDist ∧ 0 ≤ G.vertexClusteringCoeff i ∧ 0 ≤ G.localClusteringCoeff ∧
      0 ≤ G.globalClusteringCoeff ∧ 0 ≤ G.closenessCentrality v ∧ 0 ≤ G.radiality v ∧
      0 ≤ (G.stressCentrality i : ℝ) ∧ G.vertexClusteringCoeff i ≤ 1 ∧
      G.localClusteringCoeff ≤ 1 ∧ G.globalClusteringCoeff ≤ 1 ∧
      G.closenessCentrality v ≤ 1 :=
  ⟨G.meanDist_nonneg, G.vertexClusteringCoeff_nonneg i, G.localClusteringCoeff_nonneg,
    G.globalClusteringCoeff_nonneg, G.closenessCentrality_nonneg v, hG.radiality_nonneg v,
    Nat.cast_nonneg _, G.vertexClusteringCoeff_le_one i, G.localClusteringCoeff_le_one,
    G.globalClusteringCoeff_le_one, hG.closenessCentrality_le_one v⟩

/-- **Lemma 3**: For any finite connected simple graph `G`, `L(G) ≥ |V| / ∑ v, Clo(v)`. -/
theorem meanDist_ge_card_div_sum_closenessCentrality [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (Fintype.card V : ℝ) / (∑ v : V, G.closenessCentrality v) ≤ G.meanDist := by
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [G.meanDist_of_subsingleton]
    have hsum0 : ∑ v : V, G.closenessCentrality v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ G.closenessCentrality_of_subsingleton v
    rw [hsum0, div_zero]
  · let S : V → ℝ := fun v ↦ ∑ t : V, (G.dist v t : ℝ)
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hS_pos : ∀ v : V, 0 < S v := fun v ↦ by
      obtain ⟨w, hvw⟩ := exists_ne v
      have hmem : w ∈ (Finset.univ : Finset V) := Finset.mem_univ w
      have hpos_w : (0 : ℝ) < (G.dist v w : ℝ) := Nat.cast_pos.mpr (hG.pos_dist_of_ne hvw.symm)
      exact lt_of_lt_of_le hpos_w
        (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg _) hmem)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v ↦ Real.sqrt (S v)) (fun v ↦ (Real.sqrt (S v))⁻¹)
    have hleft : (∑ v : V, Real.sqrt (S v) * (Real.sqrt (S v))⁻¹) ^ 2 =
        (Fintype.card V : ℝ) ^ 2 := by
      have h1 : ∀ v ∈ (Finset.univ : Finset V),
          Real.sqrt (S v) * (Real.sqrt (S v))⁻¹ = 1 := fun v _ ↦
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hS_pos v))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hright1 : ∑ v : V, (Real.sqrt (S v)) ^ 2 = ∑ v : V, S v :=
      Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hS_pos v).le
    have hright2 : ∑ v : V, ((Real.sqrt (S v))⁻¹) ^ 2 = ∑ v : V, (S v)⁻¹ :=
      Finset.sum_congr rfl fun v _ ↦ by rw [inv_pow, Real.sq_sqrt (hS_pos v).le]
    rw [hleft, hright1, hright2] at hcs
    have hclo_sum : ∑ v : V, G.closenessCentrality v =
        ((Fintype.card V : ℝ) - 1) * ∑ v : V, (S v)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [closenessCentrality_def, div_eq_mul_inv]
    have hclo_pos : 0 < ∑ v : V, G.closenessCentrality v := by
      rw [hclo_sum]
      exact mul_pos hn1_pos (Finset.sum_pos (fun v _ ↦ inv_pos.mpr (hS_pos v))
        Finset.univ_nonempty)
    have hmean : G.meanDist =
        (∑ v : V, S v) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
      G.meanDist_eq_sum_univ_div
    rw [div_le_iff₀ hclo_pos, hmean, hclo_sum]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    calc (Fintype.card V : ℝ)
        = (Fintype.card V : ℝ) ^ 2 / (Fintype.card V : ℝ) := by field_simp
      _ ≤ ((∑ v : V, S v) * ∑ v : V, (S v)⁻¹) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right hcs hn_pos.le
      _ = (∑ v : V, S v) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
            (((Fintype.card V : ℝ) - 1) * ∑ v : V, (S v)⁻¹) := by
          field_simp [hn1_pos.ne']

/-- Equality characterization for **Lemma 3**: in a finite connected graph with `2 ≤ |V|`,
`L(G) = |V| / ∑ v, Clo(v)` if and only if the total distance `∑ t, G.dist v t` is constant across
all vertices `v : V`. -/
theorem meanDist_eq_card_div_sum_closenessCentrality_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / (∑ v : V, G.closenessCentrality v) = G.meanDist ↔
      ∀ u v : V, ∑ t : V, (G.dist u t : ℝ) = ∑ t : V, (G.dist v t : ℝ) := by
  let S : V → ℝ := fun v ↦ ∑ t : V, (G.dist v t : ℝ)
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hS_pos : ∀ v : V, 0 < S v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    have hpos_w : (0 : ℝ) < (G.dist v w : ℝ) := Nat.cast_pos.mpr (hG.pos_dist_of_ne hvw.symm)
    exact lt_of_lt_of_le hpos_w
      (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg _) (Finset.mem_univ w))
  have hclo_sum : ∑ v : V, G.closenessCentrality v =
      ((Fintype.card V : ℝ) - 1) * ∑ v : V, (S v)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [closenessCentrality_def, div_eq_mul_inv]
  have hclo_pos : 0 < ∑ v : V, G.closenessCentrality v := by
    rw [hclo_sum]
    exact mul_pos hn1_pos
      (Finset.sum_pos (fun v _ ↦ inv_pos.mpr (hS_pos v)) Finset.univ_nonempty)
  have hmean : G.meanDist =
      (∑ v : V, S v) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
    G.meanDist_eq_sum_univ_div
  constructor
  · intro heq u v
    have hcs_eq : (∑ a : V, S a) * (∑ a : V, (S a)⁻¹) = (Fintype.card V : ℝ) ^ 2 := by
      have hmul : (Fintype.card V : ℝ) = G.meanDist * ∑ a : V, G.closenessCentrality a :=
        (div_eq_iff hclo_pos.ne').mp heq
      rw [hmean, hclo_sum] at hmul
      have hmul' : (Fintype.card V : ℝ) =
          ((∑ a : V, S a) * (∑ a : V, (S a)⁻¹)) / (Fintype.card V : ℝ) := by
        calc (Fintype.card V : ℝ)
            = (∑ a : V, S a) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
                (((Fintype.card V : ℝ) - 1) * ∑ a : V, (S a)⁻¹) := hmul
          _ = ((∑ a : V, S a) * (∑ a : V, (S a)⁻¹)) / (Fintype.card V : ℝ) := by
              field_simp [hn1_pos.ne', hn_pos.ne']
      calc (∑ a : V, S a) * (∑ a : V, (S a)⁻¹)
          = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := (div_eq_iff hn_pos.ne').mp hmul'.symm
        _ = (Fintype.card V : ℝ) ^ 2 := by ring
    have hdiff_zero : ∑ a : V, ∑ b : V, (S a - S b) ^ 2 / (S a * S b) = 0 := by
      have hid : ∑ a : V, ∑ b : V, (S a - S b) ^ 2 / (S a * S b) =
          2 * ((∑ a : V, S a) * (∑ b : V, (S b)⁻¹) - (Fintype.card V : ℝ) ^ 2) := by
        have hterm : ∀ a b : V,
            (S a - S b) ^ 2 / (S a * S b) = S a * (S b)⁻¹ + S b * (S a)⁻¹ - 2 := fun a b ↦ by
          have ha := (hS_pos a).ne'
          have hb := (hS_pos b).ne'
          field_simp [ha, hb]
          ring
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hswap : ∑ x : V, (∑ i : V, S i) * (S x)⁻¹ = (∑ i : V, S i) * ∑ x : V, (S x)⁻¹ :=
          (Finset.mul_sum Finset.univ _ _).symm
        rw [hswap]
        ring
      rw [hid, hcs_eq, sub_self, mul_zero]
    have hnonneg : ∀ a ∈ (Finset.univ : Finset V), ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ (S a - S b) ^ 2 / (S a * S b) := fun a _ b _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (hS_pos a) (hS_pos b)).le
    have hall : ∀ a ∈ (Finset.univ : Finset V),
        ∑ b : V, (S a - S b) ^ 2 / (S a * S b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hnonneg a (Finset.mem_univ a) b (Finset.mem_univ b)).mp
        hdiff_zero
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      hnonneg u (Finset.mem_univ u) b (Finset.mem_univ b)).mp
      (hall u (Finset.mem_univ u)) v (Finset.mem_univ v)
    have hden_pos : 0 < S u * S v := mul_pos (hS_pos u) (hS_pos v)
    have hsq0 : (S u - S v) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (S u - S v) ^ 2 / (S u * S v) :=
        div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)) hden_pos
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hconst
    obtain ⟨v₀⟩ := hG.nonempty
    have hsum1 : ∑ v : V, S v = (Fintype.card V : ℝ) * S v₀ := by
      rw [Finset.sum_congr rfl fun v _ ↦ hconst v v₀, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hsum2 : ∑ v : V, (S v)⁻¹ = (Fintype.card V : ℝ) * (S v₀)⁻¹ := by
      have hinv : ∀ v : V, (S v)⁻¹ = (S v₀)⁻¹ := fun v ↦ congrArg Inv.inv (hconst v v₀)
      rw [Finset.sum_congr rfl fun v _ ↦ hinv v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hmean, hclo_sum, hsum1, hsum2]
    field_simp [(hS_pos v₀).ne', hn_pos.ne', hn1_pos.ne']

/-- **Lemma 4** (`\label{lm3}`): For any finite simple graph `G` with `2 ≤ |V|`,
`L(G) = diam(G) + 1 - (1 / n) ∑_{v ∈ V} Rad(v)`. -/
theorem meanDist_eq_diam_add_one_sub_avg_radiality [Fintype V] (hcard : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) :
    G.meanDist = (G.diam : ℝ) + 1 - (∑ v : V, G.radiality v) / (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have hrad : ∑ v : V, G.radiality v =
      (Fintype.card V : ℝ) * ((G.diam : ℝ) + 1) -
        (∑ v : V, ∑ t : V, (G.dist v t : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ G.radiality_eq_diam_add_one_sub hcard v,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  rw [hrad, G.meanDist_eq_sum_univ_div]
  field_simp [hn]
  ring

private lemma connected_closedNeighborhoodGraph (G : SimpleGraph V) (i : V) :
    (closedNeighborhoodGraph G i).Connected := by
  have hi : i ∈ G.closedNeighborSet i := G.self_mem_closedNeighborSet i
  refine (closedNeighborhoodGraph G i).connected_iff_exists_forall_reachable.mpr
    ⟨⟨i, hi⟩, fun u ↦ ?_⟩
  rcases (G.mem_closedNeighborSet i u.1).mp u.2 with hu0 | hadj
  · have hu_eq : u = ⟨i, hi⟩ := Subtype.ext hu0
    rw [hu_eq]
  · exact Adj.reachable ((closedNeighborhoodGraph_adj G i ⟨i, hi⟩ u).mpr hadj)

private lemma diam_closedNeighborhoodGraph_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (hdeg : 1 ≤ G.degree i) :
    ((closedNeighborhoodGraph G i).diam : ℝ) =
      2 - (by classical exact if (openNeighborhoodGraph G i) = ⊤ then (1 : ℝ) else 0) := by
  classical
  have hi_mem : i ∈ G.closedNeighborSet i := G.self_mem_closedNeighborSet i
  have : Nonempty (G.closedNeighborSet i) := ⟨⟨i, hi_mem⟩⟩
  have hconn := connected_closedNeighborhoodGraph G i
  have hed : (closedNeighborhoodGraph G i).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hdist_le_two : ∀ x y : G.closedNeighborSet i,
      (closedNeighborhoodGraph G i).dist x y ≤ 2 := fun x y ↦ by
    have hx : (closedNeighborhoodGraph G i).dist ⟨i, hi_mem⟩ x ≤ 1 := by
      rcases (G.mem_closedNeighborSet i x.1).mp x.2 with hx0 | hadjx
      · have hx_eq : x = ⟨i, hi_mem⟩ := Subtype.ext hx0
        subst hx_eq; simp
      · exact (dist_le (Walk.cons ((closedNeighborhoodGraph_adj G i ⟨i, hi_mem⟩ x).mpr hadjx)
          Walk.nil)).trans_eq rfl
    have hy : (closedNeighborhoodGraph G i).dist ⟨i, hi_mem⟩ y ≤ 1 := by
      rcases (G.mem_closedNeighborSet i y.1).mp y.2 with hy0 | hadjy
      · have hy_eq : y = ⟨i, hi_mem⟩ := Subtype.ext hy0
        subst hy_eq; simp
      · exact (dist_le (Walk.cons ((closedNeighborhoodGraph_adj G i ⟨i, hi_mem⟩ y).mpr hadjy)
          Walk.nil)).trans_eq rfl
    have htri := (hconn x ⟨i, hi_mem⟩).dist_triangle_left y
    rw [dist_comm (u := x) (v := ⟨i, hi_mem⟩)] at htri
    omega
  have hdiam_le_two : (closedNeighborhoodGraph G i).diam ≤ 2 := by
    have hed_le : (closedNeighborhoodGraph G i).ediam ≤ 2 := by
      refine ediam_le_of_edist_le fun x y ↦ ?_
      rw [← (hconn x y).coe_dist_eq_edist]
      exact_mod_cast hdist_le_two x y
    rw [diam]
    exact_mod_cast (ENat.toNat_le_of_le_natCast hed_le)
  have hex_edge : ∃ u ∈ G.neighborFinset i, True := by
    have hpos : 0 < (G.neighborFinset i).card := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, hu, trivial⟩
  obtain ⟨u₀, hu₀, _⟩ := hex_edge
  have hu₀_adj : G.Adj i u₀ := (G.mem_neighborFinset i u₀).mp hu₀
  have hdiam_ge_one : 1 ≤ (closedNeighborhoodGraph G i).diam := by
    have hd1 : (closedNeighborhoodGraph G i).dist ⟨i, hi_mem⟩
        ⟨u₀, G.neighborSet_subset_closedNeighborSet i hu₀_adj⟩ = 1 :=
      dist_eq_one_iff_adj.mpr ((closedNeighborhoodGraph_adj G i _ _).mpr hu₀_adj)
    calc 1 = (closedNeighborhoodGraph G i).dist ⟨i, hi_mem⟩
          ⟨u₀, G.neighborSet_subset_closedNeighborSet i hu₀_adj⟩ := hd1.symm
      _ ≤ (closedNeighborhoodGraph G i).diam := dist_le_diam hed
  by_cases htop : openNeighborhoodGraph G i = ⊤
  · have hdiam_le_one : (closedNeighborhoodGraph G i).diam ≤ 1 := by
      have hed_le : (closedNeighborhoodGraph G i).ediam ≤ 1 := by
        refine ediam_le_of_edist_le fun x y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · have hadj : (closedNeighborhoodGraph G i).Adj x y := by
            rw [closedNeighborhoodGraph_adj]
            rcases (G.mem_closedNeighborSet i x.1).mp x.2 with hx0 | hxN <;>
              rcases (G.mem_closedNeighborSet i y.1).mp y.2 with hy0 | hyN
            · exact (hxy (Subtype.ext (hx0.trans hy0.symm))).elim
            · rw [hx0]; exact hyN
            · rw [hy0]; exact hxN.symm
            · have hne_sub : (⟨x.1, hxN⟩ : G.neighborSet i) ≠ ⟨y.1, hyN⟩ :=
                fun h ↦ hxy (Subtype.ext (congrArg (Subtype.val : G.neighborSet i → V) h))
              have htop_adj :
                  (⊤ : SimpleGraph (G.neighborSet i)).Adj ⟨x.1, hxN⟩ ⟨y.1, hyN⟩ := hne_sub
              rw [← htop, openNeighborhoodGraph_adj] at htop_adj
              exact htop_adj
          rw [edist_eq_one_iff_adj.mpr hadj]
      rw [diam]
      exact_mod_cast (ENat.toNat_le_of_le_natCast hed_le)
    have hdiam1 : (closedNeighborhoodGraph G i).diam = 1 := le_antisymm hdiam_le_one hdiam_ge_one
    simp [htop, hdiam1]
    norm_num
  · have hnot : ∃ a b : G.neighborSet i, a ≠ b ∧ ¬ (openNeighborhoodGraph G i).Adj a b := by
      by_contra hall
      push Not at hall
      apply htop
      ext a b
      simp only [top_adj]
      exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hall a b hne⟩
    obtain ⟨a, b, hab, hna⟩ := hnot
    have hdist2 : (closedNeighborhoodGraph G i).dist
        ⟨a.1, G.neighborSet_subset_closedNeighborSet i a.2⟩
        ⟨b.1, G.neighborSet_subset_closedNeighborSet i b.2⟩ = 2 := by
      have hed2 : (closedNeighborhoodGraph G i).edist
          ⟨a.1, G.neighborSet_subset_closedNeighborSet i a.2⟩
          ⟨b.1, G.neighborSet_subset_closedNeighborSet i b.2⟩ = 2 := by
        rw [edist_eq_two_iff]
        refine ⟨fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : G.closedNeighborSet i → V) h)),
          ?_, ⟨i, hi_mem⟩, ?_, ?_⟩
        · simpa [openNeighborhoodGraph_adj, closedNeighborhoodGraph_adj] using hna
        · exact (closedNeighborhoodGraph_adj G i _ _).mpr ((G.mem_neighborSet i a.1).mp a.2).symm
        · exact (closedNeighborhoodGraph_adj G i _ _).mpr ((G.mem_neighborSet i b.1).mp b.2).symm
      rw [SimpleGraph.dist, hed2]; rfl
    have hdiam_ge_two : 2 ≤ (closedNeighborhoodGraph G i).diam := by
      calc 2 = (closedNeighborhoodGraph G i).dist
            ⟨a.1, G.neighborSet_subset_closedNeighborSet i a.2⟩
            ⟨b.1, G.neighborSet_subset_closedNeighborSet i b.2⟩ := hdist2.symm
        _ ≤ (closedNeighborhoodGraph G i).diam := dist_le_diam hed
    have hdiam2 : (closedNeighborhoodGraph G i).diam = 2 := le_antisymm hdiam_le_two hdiam_ge_two
    rw [ite_eq_right_iff.mpr (fun h ↦ (htop h).elim), hdiam2]
    norm_num

private lemma closedNeighborhoodGraph_meanDist_ge_ambient [Fintype V] (G : SimpleGraph V)
    (i : V) [Fintype (G.closedNeighborSet i)] :
    closedNeighborhoodMeanDist G i ≤ (closedNeighborhoodGraph G i).meanDist := by
  classical
  have hdist_le : ∀ x y : G.closedNeighborSet i,
      G.dist x.1 y.1 ≤ (closedNeighborhoodGraph G i).dist x y := fun x y ↦ by
    have hconn := connected_closedNeighborhoodGraph G i
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    let hom : (closedNeighborhoodGraph G i) →g G :=
      ⟨Subtype.val, fun h ↦ (closedNeighborhoodGraph_adj G i _ _).mp h⟩
    exact (dist_le (p.map hom)).trans_eq (by rw [Walk.length_map, hp])
  have hequiv : (G.closedNeighborSet i) ≃ (closedNeighborhoodFinset G i) :=
    { toFun := fun x ↦ ⟨x.1, mem_closedNeighborhoodFinset.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, mem_closedNeighborhoodFinset.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_eq : (closedNeighborhoodFinset G i).card =
      Fintype.card (G.closedNeighborSet i) := by
    rw [← Fintype.card_coe (closedNeighborhoodFinset G i)]
    exact (Fintype.card_congr hequiv).symm
  rw [closedNeighborhoodMeanDist_def, subsetMeanDist_def,
    (closedNeighborhoodGraph G i).meanDist_eq_sum_univ_div, hcard_eq]
  refine div_le_div_of_nonneg_right ?_ (by
    cases h : Fintype.card (G.closedNeighborSet i) with
    | zero => simp
    | succ m => have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith)
  have hsum_eq : ∑ u ∈ closedNeighborhoodFinset G i, ∑ v ∈ closedNeighborhoodFinset G i,
        (G.dist u v : ℝ) =
      ∑ x : G.closedNeighborSet i, ∑ y : G.closedNeighborSet i, (G.dist x.1 y.1 : ℝ) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_closedNeighborhoodFinset.mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, mem_closedNeighborhoodFinset.mp hu⟩, Finset.mem_univ _, rfl⟩)
      fun x _ ↦ ?_
    refine Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ mem_closedNeighborhoodFinset.mpr y.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, mem_closedNeighborhoodFinset.mp hv⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsum_eq]
  exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    by exact_mod_cast hdist_le x y

private lemma closedNeighborhoodRadiality_center_eq_diam [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (hdeg : 1 ≤ G.degree i) :
    closedNeighborhoodRadiality G i ⟨i, G.self_mem_closedNeighborSet i⟩ =
      ((closedNeighborhoodGraph G i).diam : ℝ) := by
  classical
  let c : G.closedNeighborSet i := ⟨i, G.self_mem_closedNeighborSet i⟩
  have hequiv : (G.closedNeighborSet i) ≃ (closedNeighborhoodFinset G i) :=
    { toFun := fun x ↦ ⟨x.1, mem_closedNeighborhoodFinset.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, mem_closedNeighborhoodFinset.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : 2 ≤ Fintype.card (G.closedNeighborSet i) := by
    have hbij : Fintype.card (G.closedNeighborSet i) = (closedNeighborhoodFinset G i).card := by
      rw [← Fintype.card_coe (closedNeighborhoodFinset G i)]
      exact Fintype.card_congr hequiv
    rw [hbij, card_closedNeighborhoodFinset]
    omega
  rw [closedNeighborhoodRadiality_def G i c,
    (closedNeighborhoodGraph G i).radiality_eq_sum_erase c]
  have hpt : ∀ t ∈ Finset.univ.erase c,
      (((closedNeighborhoodGraph G i).diam : ℝ) + 1 -
        ((closedNeighborhoodGraph G i).dist c t : ℝ)) =
        ((closedNeighborhoodGraph G i).diam : ℝ) := fun t ht ↦ by
    have hne : t ≠ c := Finset.ne_of_mem_erase ht
    have hadj : (closedNeighborhoodGraph G i).Adj c t := by
      rw [closedNeighborhoodGraph_adj]
      rcases (G.mem_closedNeighborSet i t.1).mp t.2 with ht0 | hadjt
      · exact (hne (Subtype.ext ht0)).elim
      · exact hadjt
    rw [dist_eq_one_iff_adj.mpr hadj]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]
  have hn1 : ((Fintype.card (G.closedNeighborSet i) : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card (G.closedNeighborSet i) : ℝ) := by exact_mod_cast hcard
    linarith
  field_simp [hn1]

/-- **Theorem 3** (local clustering vs. neighborhood radiality): for any finite connected simple
graph `G` with `2 ≤ |V|`,
`C_{WS}(G) / 2 ≥ (1 / |V|) ∑_i (1 / d_i) ∑_{v ∈ N(i)} \overline{Rad}(v) - 2 +
#{N(i) complete} / |V|`. -/
theorem localClusteringCoeff_div_two_ge_radiality_bound [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) [DecidableRel G.Adj] :
    (∑ i : V, closedNeighborhoodAvgRadiality G i) / (Fintype.card V : ℝ) - 2 +
        (((@Finset.filter V (fun i : V ↦ openNeighborhoodGraph G i = ⊤)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
      G.localClusteringCoeff / 2 := by
  classical
  have hdeg_pos : ∀ i : V, 1 ≤ G.degree i := fun i ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwi⟩ := exists_ne i
    obtain ⟨p⟩ := hG i w
    rcases p with _ | ⟨hadj, _⟩
    · exact (hwi rfl).elim
    · rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset i _).mpr hadj⟩
  have hpt : ∀ i : V,
      closedNeighborhoodAvgRadiality G i - 2 +
          (if openNeighborhoodGraph G i = ⊤ then (1 : ℝ) else 0) ≤
        G.vertexClusteringCoeff i / 2 := fun i ↦ by
    have hdeg_i : 1 ≤ G.degree i := hdeg_pos i
    have hequivC : (G.closedNeighborSet i) ≃ (closedNeighborhoodFinset G i) :=
      { toFun := fun x ↦ ⟨x.1, mem_closedNeighborhoodFinset.mpr x.2⟩
        invFun := fun y ↦ ⟨y.1, mem_closedNeighborhoodFinset.mp y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcardC_eq : Fintype.card (G.closedNeighborSet i) = G.degree i + 1 := by
      have hbij : Fintype.card (G.closedNeighborSet i) = (closedNeighborhoodFinset G i).card := by
        rw [← Fintype.card_coe (closedNeighborhoodFinset G i)]
        exact Fintype.card_congr hequivC
      rw [hbij, card_closedNeighborhoodFinset]
    have hcardC : 2 ≤ Fintype.card (G.closedNeighborSet i) := by
      rw [hcardC_eq]
      exact Nat.add_le_add_right hdeg_i 1
    have hrad_id :=
      meanDist_eq_diam_add_one_sub_avg_radiality hcardC (closedNeighborhoodGraph G i)
    let c : G.closedNeighborSet i := ⟨i, G.self_mem_closedNeighborSet i⟩
    have hsplit : ∑ x : G.closedNeighborSet i, closedNeighborhoodRadiality G i x =
        closedNeighborhoodRadiality G i c +
          ∑ v : G.neighborSet i,
            closedNeighborhoodRadiality G i
              ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩ := by
      have her := (Finset.add_sum_erase Finset.univ
        (fun x : G.closedNeighborSet i ↦ closedNeighborhoodRadiality G i x)
        (Finset.mem_univ c)).symm
      rw [her]
      congr 1
      refine Finset.sum_bij
        (fun x hx ↦ ⟨x.1, by
          have hne : x ≠ c := Finset.ne_of_mem_erase hx
          rcases (G.mem_closedNeighborSet i x.1).mp x.2 with hx0 | hadj
          · exact (hne (Subtype.ext hx0)).elim
          · exact hadj⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.neighborSet i → V) h))
        (fun v _ ↦ ⟨⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have hval : v.1 = i := congrArg (Subtype.val : G.closedNeighborSet i → V) h
            have hadj : G.Adj i v.1 := (G.mem_neighborSet i v.1).mp v.2
            rw [hval] at hadj
            exact G.loopless.irrefl i hadj,
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hcardN : Fintype.card (G.neighborSet i) = G.degree i := by
      have hequivN : (G.neighborSet i) ≃ (openNeighborhoodFinset G i) :=
        { toFun := fun x ↦ ⟨x.1, mem_openNeighborhoodFinset.mpr x.2⟩
          invFun := fun y ↦ ⟨y.1, mem_openNeighborhoodFinset.mp y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      calc Fintype.card (G.neighborSet i)
          = Fintype.card (openNeighborhoodFinset G i) := Fintype.card_congr hequivN
        _ = (openNeighborhoodFinset G i).card := Fintype.card_coe _
        _ = G.degree i := card_openNeighborhoodFinset G i
    have havg_le : closedNeighborhoodAvgRadiality G i ≤
        ((closedNeighborhoodGraph G i).diam : ℝ) + 1 -
          (closedNeighborhoodGraph G i).meanDist := by
      rw [closedNeighborhoodAvgRadiality_def]
      have hcenter := closedNeighborhoodRadiality_center_eq_diam G i hdeg_i
      have hle_diam : ∀ x : G.closedNeighborSet i,
          closedNeighborhoodRadiality G i x ≤ ((closedNeighborhoodGraph G i).diam : ℝ) :=
        fun x ↦ by
          rw [closedNeighborhoodRadiality_def]
          exact (connected_closedNeighborhoodGraph G i).radiality_le_diam x
      have hcard_c_eq : (Fintype.card (G.closedNeighborSet i) : ℝ) = (G.degree i : ℝ) + 1 := by
        exact_mod_cast hcardC_eq
      have hsum_all_eq : ∑ x : G.closedNeighborSet i, (closedNeighborhoodGraph G i).radiality x =
          ∑ x : G.closedNeighborSet i, closedNeighborhoodRadiality G i x :=
        Finset.sum_congr rfl fun x _ ↦ (closedNeighborhoodRadiality_def G i x).symm
      have hd_pos : (0 : ℝ) < (G.degree i : ℝ) := by
        have h1 : (1 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg_i
        linarith
      have hrad_avg : (∑ x : G.closedNeighborSet i, closedNeighborhoodRadiality G i x) /
            ((G.degree i : ℝ) + 1) =
          ((closedNeighborhoodGraph G i).diam : ℝ) + 1 -
            (closedNeighborhoodGraph G i).meanDist := by
        rw [← hsum_all_eq, ← hcard_c_eq]
        linarith
      have hc_eq_avg : closedNeighborhoodRadiality G i c =
          ((closedNeighborhoodGraph G i).diam : ℝ) :=
        hcenter
      have hsum_rad_le : ∑ v : G.neighborSet i,
            closedNeighborhoodRadiality G i
              ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩ ≤
          (G.degree i : ℝ) * ((closedNeighborhoodGraph G i).diam : ℝ) := by
        have hle' : ∑ v : G.neighborSet i,
              closedNeighborhoodRadiality G i
                ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩ ≤
            ∑ _v : G.neighborSet i, ((closedNeighborhoodGraph G i).diam : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hle_diam _
        rw [Finset.sum_const, Finset.card_univ, hcardN, nsmul_eq_mul] at hle'
        exact hle'
      rw [hcardN]
      have hkey : (∑ v : G.neighborSet i,
            closedNeighborhoodRadiality G i
              ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩) * ((G.degree i : ℝ) + 1) ≤
          (G.degree i : ℝ) * (closedNeighborhoodRadiality G i c +
            ∑ v : G.neighborSet i,
              closedNeighborhoodRadiality G i
                ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩) := by
        nlinarith [hc_eq_avg, hsum_rad_le]
      rw [div_le_iff₀ hd_pos]
      calc ∑ v : G.neighborSet i,
            closedNeighborhoodRadiality G i
              ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩
          ≤ (G.degree i : ℝ) * ((closedNeighborhoodRadiality G i c +
              ∑ v : G.neighborSet i,
                closedNeighborhoodRadiality G i
                  ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩) /
                ((G.degree i : ℝ) + 1)) := by
            rw [mul_div_assoc', le_div_iff₀ (by linarith)]
            linarith
        _ = (G.degree i : ℝ) * (((closedNeighborhoodGraph G i).diam : ℝ) + 1 -
              (closedNeighborhoodGraph G i).meanDist) := by
            rw [← hsplit, hrad_avg]
        _ = (((closedNeighborhoodGraph G i).diam : ℝ) + 1 -
              (closedNeighborhoodGraph G i).meanDist) * (G.degree i : ℝ) := by ring
    have hmean_ge : closedNeighborhoodMeanDist G i ≤ (closedNeighborhoodGraph G i).meanDist :=
      closedNeighborhoodGraph_meanDist_ge_ambient G i
    have hdiam := diam_closedNeighborhoodGraph_eq G i hdeg_i
    have hcor1 := closedNeighborhoodMeanDist_ge_ratio_mul_openNeighborhoodMeanDist hG i
    by_cases hdeg2 : 2 ≤ G.degree i
    · have hhalf : 1 / 2 * openNeighborhoodMeanDist G i ≤ closedNeighborhoodMeanDist G i := by
        have hd2 : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdeg2
        have hopen0 : 0 ≤ openNeighborhoodMeanDist G i := G.subsetMeanDist_nonneg _
        have hratio : (1 / 2 : ℝ) ≤ (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        exact (mul_le_mul_of_nonneg_right hratio hopen0).trans hcor1
      have hlm1 := openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff G hdeg2
      linarith
    · have hdeg1 : G.degree i = 1 :=
        le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le hdeg2)) hdeg_i
      have hc0 : G.vertexClusteringCoeff i = 0 :=
        G.vertexClusteringCoeff_eq_zero_of_degree_le_one (le_of_eq hdeg1)
      have hopen0 : openNeighborhoodMeanDist G i = 0 := by
        rw [openNeighborhoodMeanDist_def]
        exact G.subsetMeanDist_of_card_le_one (by rw [card_openNeighborhoodFinset, hdeg1])
      have hclosed1 : closedNeighborhoodMeanDist G i = 1 := by
        rw [closedNeighborhoodMeanDist_eq G hdeg_i, hdeg1, hopen0]
        norm_num
      linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hsum_left : ∑ i : V, (closedNeighborhoodAvgRadiality G i - 2 +
        if openNeighborhoodGraph G i = ⊤ then (1 : ℝ) else 0) =
      (∑ i : V, closedNeighborhoodAvgRadiality G i) - 2 * (Fintype.card V : ℝ) +
        ((Finset.univ.filter fun i : V ↦ openNeighborhoodGraph G i = ⊤).card : ℝ) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_filter]
    simp [nsmul_eq_mul]
    ring
  have hsum_right : ∑ i : V, G.vertexClusteringCoeff i / 2 =
      (∑ i : V, G.vertexClusteringCoeff i) / 2 := (Finset.sum_div _ _ _).symm
  rw [hsum_left, hsum_right] at hsum
  rw [localClusteringCoeff_def]
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  calc (∑ i : V, closedNeighborhoodAvgRadiality G i) / (Fintype.card V : ℝ) - 2 +
        ((Finset.univ.filter fun i : V ↦ openNeighborhoodGraph G i = ⊤).card : ℝ) /
          (Fintype.card V : ℝ)
      = ((∑ i : V, closedNeighborhoodAvgRadiality G i) - 2 * (Fintype.card V : ℝ) +
          ((Finset.univ.filter fun i : V ↦ openNeighborhoodGraph G i = ⊤).card : ℝ)) /
          (Fintype.card V : ℝ) := by
        field_simp [hn_pos.ne']
    _ ≤ ((∑ i : V, G.vertexClusteringCoeff i) / 2) / (Fintype.card V : ℝ) := hdiv
    _ = ((∑ i : V, G.vertexClusteringCoeff i) / (Fintype.card V : ℝ)) / 2 := by ring

/-- Counterexample refuting the equality written in the proof of **Theorem 3** (`main.tex:231`):
at center vertex `1 : Fin 3` of `pathGraph 3`, `N(1) = {0, 2}` and `N'(1) ≃g pathGraph 3` have
`diam(N'(1)) = 2`, `L(N'(1)) = L_int(N'(1)) = 4 / 3`, and
`(1 / d_1) ∑_{v ∈ N(1)} \overline{Rad}(v) = 3 / 2 < 5 / 3 = diam(N'(1)) + 1 - L(N'(1))`. -/
theorem not_thm3_proof_equality_pathGraph_three :
    closedNeighborhoodAvgRadiality (pathGraph 3) 1 = 3 / 2 ∧
      ((closedNeighborhoodGraph (pathGraph 3) 1).diam : ℝ) = 2 ∧
      closedNeighborhoodMeanDist (pathGraph 3) 1 = 4 / 3 ∧
      @SimpleGraph.meanDist _ (closedNeighborhoodGraph (pathGraph 3) 1)
        (Fintype.ofFinite _) = 4 / 3 ∧
      closedNeighborhoodAvgRadiality (pathGraph 3) 1 <
        ((closedNeighborhoodGraph (pathGraph 3) 1).diam : ℝ) + 1 -
          closedNeighborhoodMeanDist (pathGraph 3) 1 := by
  have hmem_all : ∀ u : Fin 3, u ∈ (pathGraph 3).closedNeighborSet 1 := fun u ↦ by
    rw [mem_closedNeighborSet]
    fin_cases u <;> simp [pathGraph_adj]
  let e : closedNeighborhoodGraph (pathGraph 3) 1 ≃g pathGraph 3 :=
    { toFun := Subtype.val
      invFun := fun u ↦ ⟨u, hmem_all u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ closedNeighborhoodGraph_adj (pathGraph 3) 1 a b }
  have hdeg : (pathGraph 3).degree 1 = 2 := by decide
  have hnot_top : openNeighborhoodGraph (pathGraph 3) 1 ≠ ⊤ := by
    intro htop
    have h0 : (pathGraph 3).Adj 1 0 := by decide
    have h2 : (pathGraph 3).Adj 1 2 := by decide
    have hne : (⟨0, h0⟩ : (pathGraph 3).neighborSet 1) ≠ ⟨2, h2⟩ := by
      intro h
      have hv : (0 : Fin 3) = 2 := congrArg Subtype.val h
      exact absurd hv (by decide)
    have hadj_top :
        (⊤ : SimpleGraph ((pathGraph 3).neighborSet 1)).Adj ⟨0, h0⟩ ⟨2, h2⟩ := hne
    rw [← htop, openNeighborhoodGraph_adj] at hadj_top
    dsimp only at hadj_top
    exact absurd hadj_top (by decide)
  have hdiam_eq : ((closedNeighborhoodGraph (pathGraph 3) 1).diam : ℝ) = 2 := by
    classical
    have h := diam_closedNeighborhoodGraph_eq (pathGraph 3) 1 (by omega)
    rw [ite_eq_right_iff.mpr (fun ht ↦ (hnot_top ht).elim)] at h
    linarith
  have hno : ∀ u v : Fin 3,
      (pathGraph 3).Adj 1 u → (pathGraph 3).Adj 1 v → ¬ (pathGraph 3).Adj u v := by
    intro u v hu hv
    fin_cases u <;> fin_cases v <;> revert hu hv <;> decide
  have hopen : openNeighborhoodMeanDist (pathGraph 3) 1 = 2 := by
    have htri0 : (pathGraph 3).triangleCountAt 1 = 0 := by
      rw [triangleCountAt_def]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with h
      · exact (hno u w h.1.symm h.2.1 h.2.2.symm).elim
      · rfl
    have hc0 : (pathGraph 3).vertexClusteringCoeff 1 = 0 := by
      rw [vertexClusteringCoeff_def, htri0, Nat.cast_zero, zero_div]
    rw [openNeighborhoodMeanDist_eq_two_sub_vertexClusteringCoeff (pathGraph 3) (by omega), hc0,
      sub_zero]
  have hclosed_amb : closedNeighborhoodMeanDist (pathGraph 3) 1 = 4 / 3 := by
    rw [closedNeighborhoodMeanDist_eq_ratio_of_edgeless_openNeighborhood (pathGraph 3) (by omega)
      hno, hdeg, hopen]
    norm_num
  have hmean_path : (pathGraph 3).meanDist = 4 / 3 := by
    rw [meanDist_eq_sum_univ_div, Fintype.card_fin]
    have hnat : ∑ u : Fin 3, ∑ v : Fin 3, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = 8 := by
      decide
    have hcast : ((∑ u : Fin 3, ∑ v : Fin 3, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) :
        ℝ) = (8 : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    have hsum : ∑ u : Fin 3, ∑ v : Fin 3, ((pathGraph 3).dist u v : ℝ) = 8 := by
      simp_rw [dist_pathGraph]
      exact hcast
    rw [hsum]
    norm_num
  have hmean_int : @SimpleGraph.meanDist _ (closedNeighborhoodGraph (pathGraph 3) 1)
      (Fintype.ofFinite _) = 4 / 3 := by
    rw [(@Iso.meanDist_eq _ _ (Fintype.ofFinite _) _ _ _ e), hmean_path]
  have hdiam_path : (pathGraph 3).diam = 2 := by
    have hed : (pathGraph 3).ediam ≠ ⊤ :=
      connected_iff_ediam_ne_top.mp (connected_pathGraph_add_one 2)
    have hle : (pathGraph 3).diam ≤ 2 := by
      have hed_le : (pathGraph 3).ediam ≤ 2 := by
        refine ediam_le_of_edist_le fun u v ↦ ?_
        rw [edist_pathGraph]
        exact_mod_cast (by revert u v; decide :
          ∀ u v : Fin 3, Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 2) u v
      rw [diam]
      exact_mod_cast (ENat.toNat_le_of_le_natCast hed_le)
    have hge : 2 ≤ (pathGraph 3).diam := by
      have hd02 : (pathGraph 3).dist 0 2 = 2 := by rw [dist_pathGraph]; decide
      exact hd02.symm.trans_le (dist_le_diam hed)
    exact le_antisymm hle hge
  have hrad_end : ∀ v : Fin 3, (pathGraph 3).Adj 1 v → (pathGraph 3).radiality v = 3 / 2 := by
    intro v hv
    rw [(pathGraph 3).radiality_eq_diam_add_one_sub (by decide) v, hdiam_path, Fintype.card_fin]
    have hsum3 : ∀ v : Fin 3, (pathGraph 3).Adj 1 v →
        ∑ t : Fin 3, Int.natAbs ((v.val : ℤ) - (t.val : ℤ)) = 3 := by
      decide
    have hcast : ((∑ t : Fin 3, Int.natAbs ((v.val : ℤ) - (t.val : ℤ)) : ℕ) : ℝ) = (3 : ℝ) := by
      exact_mod_cast hsum3 v hv
    push_cast at hcast
    have hsum_v : ∑ t : Fin 3, ((pathGraph 3).dist v t : ℝ) = 3 := by
      simp_rw [dist_pathGraph]
      exact hcast
    rw [hsum_v]
    norm_num
  have hterm : ∀ v : (pathGraph 3).neighborSet 1,
      closedNeighborhoodRadiality (pathGraph 3) 1
        ⟨v.1, (pathGraph 3).neighborSet_subset_closedNeighborSet 1 v.2⟩ = 3 / 2 := fun v ↦ by
    classical
    rw [closedNeighborhoodRadiality_def]
    have hiso := e.radiality_eq
      ⟨v.1, (pathGraph 3).neighborSet_subset_closedNeighborSet 1 v.2⟩
    change (pathGraph 3).radiality v.1 =
      (closedNeighborhoodGraph (pathGraph 3) 1).radiality
        ⟨v.1, (pathGraph 3).neighborSet_subset_closedNeighborSet 1 v.2⟩ at hiso
    rw [← hiso]
    exact hrad_end v.1 (((pathGraph 3).mem_neighborSet 1 v.1).mp v.2)
  have havg : closedNeighborhoodAvgRadiality (pathGraph 3) 1 = 3 / 2 := by
    classical
    rw [closedNeighborhoodAvgRadiality_def]
    have hne : (Fintype.card ((pathGraph 3).neighborSet 1) : ℝ) ≠ 0 := by
      have h0 : (pathGraph 3).Adj 1 0 := by decide
      have : Nonempty ((pathGraph 3).neighborSet 1) := ⟨⟨0, h0⟩⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hne]
  refine ⟨havg, hdiam_eq, hclosed_amb, hmean_int, ?_⟩
  rw [havg, hdiam_eq, hclosed_amb]
  norm_num

end ClosenessAndRadiality

end Papers.arxiv_2412_03601
