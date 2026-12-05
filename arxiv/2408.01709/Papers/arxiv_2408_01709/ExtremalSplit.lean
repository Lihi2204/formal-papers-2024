/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs
public import Papers.arxiv_2408_01709.ExtremalGraphs
public import Papers.arxiv_2408_01709.TriangleBounds
public import Papers.arxiv_2408_01709.SpectralCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Even-Order Extremal Split Elimination for `arxiv-2408.01709`

Formalizes the Perron-vector part-sum bounds for even-order bipartite Turán graphs augmented by
internal edges in one part (`starTuranGraph_even_perron_sum_bounds` and its canonical instance
`starTuranGraph_even_perron_sum_bounds_canon`) and the even-order single-part theorem
(`extremal_even_one_part_empty`), which rules out having internal edges on both sides of a
balanced complete-between bipartition in an extremal graph via the double-eigenvector method,
all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Bipartition Neighborhood, Degree, and Spectral Helpers -/

section Helpers

variable {V : Type*}

private lemma adj_of_cutEdgeCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hcomp : G.cutEdgeCount S T = S.card * T.card)
    {u v : V} (hu : u ∈ S) (hv : v ∈ T) : G.Adj u v := by
  have hsum : ∑ x ∈ S, G.degreeIn T x = ∑ _x ∈ S, T.card := by
    rw [← G.cutEdgeCount_eq_sum_degreeIn_left S T, hcomp, Finset.sum_const, smul_eq_mul]
  have hdeg : G.degreeIn T u = T.card :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ G.degreeIn_le_card T x)).mp hsum u hu
  have hsub : G.neighborFinsetIn T u ⊆ T := G.neighborFinsetIn_subset T u
  have heq : G.neighborFinsetIn T u = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← G.degreeIn_def, hdeg])
  exact (G.mem_neighborFinsetIn.mp (heq.symm ▸ hv)).2

private lemma not_adj_of_induce_card_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX0 : (G.induce (X : Set V)).edgeFinset.card = 0)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) : ¬ G.Adj u v := by
  intro hadj
  have hmem : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (G.induce (X : Set V)).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact hadj
  have hemp : (G.induce (X : Set V)).edgeFinset = ∅ := Finset.card_eq_zero.mp hX0
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

private lemma degreeIn_le_card_edgeFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) {v : V} (hv : v ∈ X) :
    G.degreeIn X v ≤ (G.induce (X : Set V)).edgeFinset.card := by
  rw [G.degreeIn_eq_degree_induce hv, ← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card ((G.induce (X : Set V)).incidenceFinset_subset ⟨v, hv⟩)

private lemma sum_degreeIn_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ∑ v ∈ X, (G.degreeIn X v : ℝ) ^ 2 ≤
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) ^ 2 +
        ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
  have hnat : ∑ v ∈ X, G.degreeIn X v ^ 2 ≤
      (G.induce (X : Set V)).edgeFinset.card ^ 2 + (G.induce (X : Set V)).edgeFinset.card := by
    have hsum : ∑ v ∈ X, G.degreeIn X v ^ 2 =
        ∑ v : X, (G.induce (X : Set V)).degree v ^ 2 := by
      rw [← Finset.sum_coe_sort X (fun v ↦ G.degreeIn X v ^ 2)]
      refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
      rw [G.degreeIn_eq_degree_induce hv]
    rw [hsum]
    exact sum_degree_sq_le (G.induce (X : Set V))
  exact_mod_cast hnat

private lemma sum_neighborFinsetIn_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (f : V → ℝ) :
    ∑ u ∈ X, ∑ v ∈ G.neighborFinsetIn X u, f v = ∑ v ∈ X, (G.degreeIn X v : ℝ) * f v := by
  calc ∑ u ∈ X, ∑ v ∈ G.neighborFinsetIn X u, f v
      = ∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then f v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [G.neighborFinsetIn_def, Finset.sum_filter]
    _ = ∑ v ∈ X, ∑ u ∈ X, if G.Adj u v then f v else 0 := Finset.sum_comm
    _ = ∑ v ∈ X, ∑ u ∈ G.neighborFinsetIn X v, f v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [G.neighborFinsetIn_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [G.adj_comm]
    _ = ∑ v ∈ X, (G.degreeIn X v : ℝ) * f v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, G.degreeIn_def]

variable [Fintype V] [DecidableEq V]

private lemma neighborFinset_eq_union_of_completeBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcomp : G.cutEdgeCount S T = S.card * T.card) {v : V} (hv : v ∈ S) :
    G.neighborFinset v = T ∪ G.neighborFinsetIn S v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, G.mem_neighborFinsetIn]
  constructor
  · intro hadj
    rcases hST.mem_or_mem w with hwS | hwT
    · exact Or.inr ⟨hwS, hadj⟩
    · exact Or.inl hwT
  · rintro (hwT | ⟨_, hadj⟩)
    · exact adj_of_cutEdgeCount_eq hcomp hv hwT
    · exact hadj

private lemma neighborFinset_eq_other_of_degreeIn_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    {v : V} (hv : v ∈ S) (hd0 : G.degreeIn S v = 0) :
    G.neighborFinset v = T := by
  rw [neighborFinset_eq_union_of_completeBetween hST hcomp hv]
  have hemp : G.neighborFinsetIn S v = ∅ := by
    rw [G.degreeIn_def] at hd0
    exact Finset.card_eq_zero.mp hd0
  rw [hemp, Finset.union_empty]

private lemma connected_of_completeBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hcomp : G.cutEdgeCount S T = S.card * T.card) : G.Connected := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨t₀, ht₀⟩ := hTne
  have : Nonempty V := ⟨s₀⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  rcases hST.mem_or_mem u with huS | huT <;> rcases hST.mem_or_mem v with hvS | hvT
  · exact (adj_of_cutEdgeCount_eq hcomp huS ht₀).reachable.trans
      (adj_of_cutEdgeCount_eq hcomp hvS ht₀).symm.reachable
  · exact (adj_of_cutEdgeCount_eq hcomp huS hvT).reachable
  · exact (adj_of_cutEdgeCount_eq hcomp hvS huT).symm.reachable
  · exact (adj_of_cutEdgeCount_eq hcomp hs₀ huT).symm.reachable.trans
      (adj_of_cutEdgeCount_eq hcomp hs₀ hvT).reachable

private lemma half_lt_adjSpectralRadius_of_completeBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hS : S.card = Fintype.card V / 2) (hT : T.card = Fintype.card V / 2)
    (hpos : 0 < Fintype.card V / 2) (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hSpos : 0 < (G.induce (S : Set V)).edgeFinset.card) :
    (Fintype.card V : ℝ) / 2 < G.adjSpectralRadius := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun u v ↦ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨huS, huT⟩ | ⟨huT, huS⟩ <;>
          exact Finset.disjoint_left.mp hST.1 huS huT⟩ }
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hKcomp : K.cutEdgeCount S T = S.card * T.card := by
    rw [K.cutEdgeCount_eq_sum_degreeIn_left]
    have hdeg : ∀ u ∈ S, K.degreeIn T u = T.card := fun u hu ↦ by
      rw [K.degreeIn_def]
      have heq : K.neighborFinsetIn T u = T := by
        ext v
        simp only [K.mem_neighborFinsetIn, and_iff_left_iff_imp]
        intro hv
        exact Or.inl ⟨hu, hv⟩
      rw [heq]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hKconn : K.Connected := connected_of_completeBetween hST hSne hTne hKcomp
  have hK_le : K ≤ G := by
    intro u v huv
    rcases huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
    · exact adj_of_cutEdgeCount_eq hcomp huS hvT
    · exact (adj_of_cutEdgeCount_eq hcomp hvS huT).symm
  have hK_ne : K ≠ G := by
    intro hKG
    obtain ⟨e, he⟩ := Finset.card_pos.mp hSpos
    rcases e with ⟨u, v⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    have hadj : G.Adj u.1 v.1 := he
    rw [← hKG] at hadj
    rcases hadj with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
    · exact Finset.disjoint_left.mp hST.1 v.2 hvT
    · exact Finset.disjoint_left.mp hST.1 u.2 huT
  have hK_lt : K < G := lt_of_le_of_ne hK_le hK_ne
  have hK_eig : K.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      ((Fintype.card V / 2 : ℕ) : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext v
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases hST.mem_or_mem v with hvS | hvT
    · have hN : K.neighborFinset v = T := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨_, hwT⟩ | ⟨hvT, _⟩)
          · exact hwT
          · exact False.elim (Finset.disjoint_left.mp hST.1 hvS hvT)
        · intro hwT; exact Or.inl ⟨hvS, hwT⟩
      rw [hN, hT]
    · have hN : K.neighborFinset v = S := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨hvS, _⟩ | ⟨_, hwS⟩)
          · exact False.elim (Finset.disjoint_left.mp hST.1 hvS hvT)
          · exact hwS
        · intro hwS; exact Or.inr ⟨hvT, hwS⟩
      rw [hN, hS]
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨s₀, _⟩ := hSne
    intro h0
    have := congr_fun h0 s₀
    norm_num at this
  have hK_rad : ((Fintype.card V / 2 : ℕ) : ℝ) = K.adjSpectralRadius :=
    hKconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun _ ↦ by positivity) h1_ne hK_eig
  have hcard_even : Fintype.card V = 2 * (Fintype.card V / 2) := by
    have := hST.card_add_card
    omega
  have hhalf : (Fintype.card V : ℝ) / 2 = ((Fintype.card V / 2 : ℕ) : ℝ) := by
    have hcast : (Fintype.card V : ℝ) = 2 * ((Fintype.card V / 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard_even
    linarith
  rw [hhalf, hK_rad]
  exact hKconn.adjSpectralRadius_lt_of_lt_left hK_lt

private lemma eig_apply_of_completeBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    {x : V → ℝ} {lam : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = lam • x)
    {v : V} (hv : v ∈ S) :
    lam * x v = (∑ w ∈ T, x w) + ∑ w ∈ G.neighborFinsetIn S v, x w := by
  have hrow := congr_fun heig v
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  rw [← hrow, neighborFinset_eq_union_of_completeBetween hST hcomp hv]
  have hdisj : Disjoint T (G.neighborFinsetIn S v) :=
    hST.1.symm.mono_right (G.neighborFinsetIn_subset S v)
  rw [Finset.sum_union hdisj]

private lemma max_entry_le_of_completeBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) (hSne : S.Nonempty)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    {lam : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = lam • x)
    {q : ℕ} (hq : (G.induce (S : Set V)).edgeFinset.card ≤ q) (hlam_gt : (q : ℝ) < lam) :
    ∀ u ∈ S, x u ≤ (∑ w ∈ T, x w) / (lam - (q : ℝ)) := by
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := Finset.exists_max_image S x hSne
  have hdeg_le : (G.degreeIn S vstar : ℝ) ≤ (q : ℝ) := by
    have h1 : G.degreeIn S vstar ≤ (G.induce (S : Set V)).edgeFinset.card :=
      degreeIn_le_card_edgeFinset_induce G S hvstar_mem
    exact_mod_cast h1.trans hq
  have hsum_le : ∑ w ∈ G.neighborFinsetIn S vstar, x w ≤ (q : ℝ) * x vstar := by
    calc ∑ w ∈ G.neighborFinsetIn S vstar, x w
        ≤ ∑ _w ∈ G.neighborFinsetIn S vstar, x vstar :=
          Finset.sum_le_sum fun w hw ↦ hvstar_max w (G.neighborFinsetIn_subset S vstar hw)
      _ = (G.degreeIn S vstar : ℝ) * x vstar := by
          rw [Finset.sum_const, nsmul_eq_mul, G.degreeIn_def]
      _ ≤ (q : ℝ) * x vstar :=
          mul_le_mul_of_nonneg_right hdeg_le (hx_nn vstar)
  have heq := eig_apply_of_completeBetween hST hcomp heig hvstar_mem
  have hvstar_le : x vstar ≤ (∑ w ∈ T, x w) / (lam - (q : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  intro u hu
  exact (hvstar_max u hu).trans hvstar_le

end Helpers

/-! ### 2. Perron-Vector Part-Sum Bounds on Even-Order Augmented Turán Graphs -/

section PerronSumBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Perron-vector part-sum bounds for an even-order graph complete between two equal parts `S`
and `T`, independent on `T`, and with `q` edges inside `S` (`1 ≤ q`, `q + 1 ≤ |V| / 2`). -/
theorem starTuranGraph_even_perron_sum_bounds (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hS : S.card = Fintype.card V / 2) (hT : T.card = Fintype.card V / 2)
    {q : ℕ} (hq1 : 1 ≤ q) (hq : q + 1 ≤ Fintype.card V / 2)
    (hcomp : G'.cutEdgeCount S T = S.card * T.card)
    (hT0 : (G'.induce (T : Set V)).edgeFinset.card = 0)
    (hSq : (G'.induce (S : Set V)).edgeFinset.card = q)
    {y : V → ℝ} (hy_nn : ∀ v, 0 ≤ y v) (hy_ne : y ≠ 0)
    (heig : G'.adjMatrix ℝ *ᵥ y = G'.adjSpectralRadius • y) :
    let lam' := G'.adjSpectralRadius
    let yV := ∑ v : V, y v
    let yS := ∑ v ∈ S, y v
    let yT := ∑ v ∈ T, y v
    ((Fintype.card V : ℝ) / 2 < lam') ∧
    ((q : ℝ) < lam') ∧
    (yS = lam' * yV / (lam' + (T.card : ℝ))) ∧
    (lam' * yV / (lam' + (S.card : ℝ) + 2 * (q : ℝ) / (lam' - (q : ℝ))) ≤ yT) ∧
    (yT ≤ lam' * yV / (lam' + (S.card : ℝ) + 2 * (q : ℝ) / lam')) := by
  set lam' : ℝ := G'.adjSpectralRadius
  set yV : ℝ := ∑ v : V, y v
  set yS : ℝ := ∑ v ∈ S, y v
  set yT : ℝ := ∑ v ∈ T, y v
  have hpos_half : 0 < Fintype.card V / 2 := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hconn : G'.Connected := connected_of_completeBetween hST hSne hTne hcomp
  have hy_pos : ∀ v : V, 0 < y v :=
    hconn.pos_of_adjMatrix_mulVec_eq_smul hy_nn hy_ne heig
  have hyT_pos : 0 < yT := Finset.sum_pos (fun v _ ↦ hy_pos v) hTne
  have hyV_eq : yV = yS + yT := by
    change ∑ v : V, y v = (∑ v ∈ S, y v) + ∑ v ∈ T, y v
    rw [← Finset.sum_union hST.1, hST.2]
  have hhalf_lt : (Fintype.card V : ℝ) / 2 < lam' :=
    half_lt_adjSpectralRadius_of_completeBetween hST hS hT hpos_half hcomp (by omega)
  have hcard_even : Fintype.card V = 2 * (Fintype.card V / 2) := by
    have := hST.card_add_card; omega
  have hq_lt_half : (q : ℝ) < (Fintype.card V : ℝ) / 2 := by
    have h1 : 2 * q < Fintype.card V := by omega
    have h2 : (2 * q : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast h1
    linarith
  have hq_lt : (q : ℝ) < lam' := hq_lt_half.trans hhalf_lt
  have hlam'_pos : 0 < lam' := lt_of_le_of_lt (Nat.cast_nonneg q) hq_lt
  have hlam'_sub_pos : 0 < lam' - (q : ℝ) := by linarith
  -- Sum over T: lam' * yT = |T| * yS, hence yS = lam' * yV / (lam' + |T|)
  have hyT_eig : ∀ u ∈ T, lam' * y u = yS := fun u hu ↦ by
    have hd0 : G'.degreeIn T u = 0 := by
      have hle := degreeIn_le_card_edgeFinset_induce G' T hu
      omega
    have hrow := congr_fun heig u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow, neighborFinset_eq_other_of_degreeIn_zero hST.symm
      (by rw [G'.cutEdgeCount_comm, hcomp, mul_comm]) hu hd0]
  have hsumT : lam' * yT = (T.card : ℝ) * yS := by
    calc lam' * yT = ∑ u ∈ T, lam' * y u := by rw [Finset.mul_sum]
      _ = ∑ _u ∈ T, yS := Finset.sum_congr rfl hyT_eig
      _ = (T.card : ℝ) * yS := by rw [Finset.sum_const, nsmul_eq_mul]
  have hyS_eq : yS = lam' * yV / (lam' + (T.card : ℝ)) := by
    have hden_pos : 0 < lam' + (T.card : ℝ) :=
      add_pos_of_pos_of_nonneg hlam'_pos (Nat.cast_nonneg _)
    rw [eq_div_iff hden_pos.ne']
    calc yS * (lam' + (T.card : ℝ)) = lam' * yS + (T.card : ℝ) * yS := by ring
      _ = lam' * yS + lam' * yT := by rw [← hsumT]
      _ = lam' * yV := by rw [hyV_eq]; ring
  -- Sum over S: lam' * yS = |S| * yT + ∑_{u ∈ S} d_S(u) * y u
  have hsumS : lam' * yS = (S.card : ℝ) * yT + ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u := by
    calc lam' * yS = ∑ v ∈ S, lam' * y v := by rw [Finset.mul_sum]
      _ = ∑ v ∈ S, (yT + ∑ u ∈ G'.neighborFinsetIn S v, y u) :=
          Finset.sum_congr rfl fun v hv ↦ eig_apply_of_completeBetween hST hcomp heig hv
      _ = (∑ _v ∈ S, yT) + ∑ v ∈ S, ∑ u ∈ G'.neighborFinsetIn S v, y u :=
          Finset.sum_add_distrib
      _ = (S.card : ℝ) * yT + ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u := by
          rw [Finset.sum_const, nsmul_eq_mul, sum_neighborFinsetIn_right]
  have hsum_degS : ∑ u ∈ S, (G'.degreeIn S u : ℝ) = 2 * (q : ℝ) := by
    have hnat := G'.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
    rw [hSq] at hnat
    exact_mod_cast hnat
  -- Entrywise bounds on S: yT / lam' ≤ y u ≤ yT / (lam' - q)
  have hy_lo : ∀ u ∈ S, yT / lam' ≤ y u := fun u hu ↦ by
    rw [div_le_iff₀ hlam'_pos]
    have heq := eig_apply_of_completeBetween hST hcomp heig hu
    have hnn : 0 ≤ ∑ w ∈ G'.neighborFinsetIn S u, y w :=
      Finset.sum_nonneg fun w _ ↦ hy_nn w
    linarith
  have hy_hi : ∀ u ∈ S, y u ≤ yT / (lam' - (q : ℝ)) :=
    max_entry_le_of_completeBetween hST hSne hcomp hy_nn heig hSq.le hq_lt
  have hdeg_sum_lo : 2 * (q : ℝ) * (yT / lam') ≤ ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u := by
    calc 2 * (q : ℝ) * (yT / lam')
        = (∑ u ∈ S, (G'.degreeIn S u : ℝ)) * (yT / lam') := by rw [hsum_degS]
      _ = ∑ u ∈ S, (G'.degreeIn S u : ℝ) * (yT / lam') := by rw [Finset.sum_mul]
      _ ≤ ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u :=
          Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (hy_lo u hu) (Nat.cast_nonneg _)
  have hdeg_sum_hi : ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u ≤
      2 * (q : ℝ) * (yT / (lam' - (q : ℝ))) := by
    calc ∑ u ∈ S, (G'.degreeIn S u : ℝ) * y u
        ≤ ∑ u ∈ S, (G'.degreeIn S u : ℝ) * (yT / (lam' - (q : ℝ))) :=
          Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (hy_hi u hu) (Nat.cast_nonneg _)
      _ = (∑ u ∈ S, (G'.degreeIn S u : ℝ)) * (yT / (lam' - (q : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = 2 * (q : ℝ) * (yT / (lam' - (q : ℝ))) := by rw [hsum_degS]
  have hlamV : lam' * yV = lam' * yS + lam' * yT := by rw [hyV_eq]; ring
  have hyT_lo : lam' * yV / (lam' + (S.card : ℝ) + 2 * (q : ℝ) / (lam' - (q : ℝ))) ≤ yT := by
    have hden_pos : 0 < lam' + (S.card : ℝ) + 2 * (q : ℝ) / (lam' - (q : ℝ)) := by
      have h1 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ 2 * (q : ℝ) / (lam' - (q : ℝ)) :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlam'_sub_pos.le
      linarith
    rw [div_le_iff₀ hden_pos]
    have hmul : yT * (lam' + (S.card : ℝ) + 2 * (q : ℝ) / (lam' - (q : ℝ))) =
        lam' * yT + (S.card : ℝ) * yT + 2 * (q : ℝ) * (yT / (lam' - (q : ℝ))) := by ring
    linarith
  have hyT_hi : yT ≤ lam' * yV / (lam' + (S.card : ℝ) + 2 * (q : ℝ) / lam') := by
    have hden_pos : 0 < lam' + (S.card : ℝ) + 2 * (q : ℝ) / lam' := by
      have h1 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ 2 * (q : ℝ) / lam' :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlam'_pos.le
      linarith
    rw [le_div_iff₀ hden_pos]
    have hmul : yT * (lam' + (S.card : ℝ) + 2 * (q : ℝ) / lam') =
        lam' * yT + (S.card : ℝ) * yT + 2 * (q : ℝ) * (yT / lam') := by ring
    linarith
  exact ⟨hhalf_lt, hq_lt, hyS_eq, hyT_lo, hyT_hi⟩

/-- Concrete specialization of `starTuranGraph_even_perron_sum_bounds` to the canonical graph
`T_{n,2,q}` (`starTuranGraph n q`) with parts `evenPart n` and `oddPart n`. -/
theorem starTuranGraph_even_perron_sum_bounds_canon {n q : ℕ} (heven : Even n)
    (hq1 : 1 ≤ q) (hq : q + 1 ≤ n / 2)
    {y : Fin n → ℝ} (hy_nn : ∀ v, 0 ≤ y v) (hy_ne : y ≠ 0)
    (heig : (starTuranGraph n q).adjMatrix ℝ *ᵥ y =
      (starTuranGraph n q).adjSpectralRadius • y) :
    let lam' := (starTuranGraph n q).adjSpectralRadius
    let yV := ∑ v : Fin n, y v
    let yS := ∑ v ∈ evenPart n, y v
    let yT := ∑ v ∈ oddPart n, y v
    ((n : ℝ) / 2 < lam') ∧
    ((q : ℝ) < lam') ∧
    (yS = lam' * yV / (lam' + ((oddPart n).card : ℝ))) ∧
    (lam' * yV / (lam' + ((evenPart n).card : ℝ) + 2 * (q : ℝ) / (lam' - (q : ℝ))) ≤ yT) ∧
    (yT ≤ lam' * yV / (lam' + ((evenPart n).card : ℝ) + 2 * (q : ℝ) / lam')) := by
  have hST : IsBipartition (evenPart n) (oddPart n) := isBipartition_evenPart_oddPart n
  have hScard : (evenPart n).card = Fintype.card (Fin n) / 2 := by
    rw [card_evenPart, Fintype.card_fin]
    rcases heven with ⟨k, rfl⟩; omega
  have hTcard : (oddPart n).card = Fintype.card (Fin n) / 2 := by
    rw [card_oddPart, Fintype.card_fin]
  have hcomp : (starTuranGraph n q).cutEdgeCount (evenPart n) (oddPart n) =
      (evenPart n).card * (oddPart n).card := by
    rw [(starTuranGraph n q).cutEdgeCount_eq_sum_degreeIn_left]
    have hdeg : ∀ u ∈ evenPart n, (starTuranGraph n q).degreeIn (oddPart n) u =
        (oddPart n).card := fun u hu ↦ by
      rw [(starTuranGraph n q).degreeIn_def]
      have heq : (starTuranGraph n q).neighborFinsetIn (oddPart n) u = oddPart n := by
        ext v
        simp only [(starTuranGraph n q).mem_neighborFinsetIn, and_iff_left_iff_imp]
        intro hv
        rw [starTuranGraph_adj]
        left
        rw [mem_evenPart] at hu
        rw [mem_oddPart] at hv
        omega
      rw [heq]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hT0 : ((starTuranGraph n q).induce (oddPart n : Set (Fin n))).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ he
    rw [SimpleGraph.mem_edgeFinset] at he
    have hadj : (starTuranGraph n q).Adj u.1 v.1 := he
    rw [starTuranGraph_adj] at hadj
    have hu : u.1.1 % 2 = 1 := mem_oddPart.mp u.2
    have hv : v.1.1 % 2 = 1 := mem_oddPart.mp v.2
    rcases hadj with hne | ⟨hu0, _⟩ | ⟨hv0, _⟩ <;> omega
  have hSq : ((starTuranGraph n q).induce (evenPart n : Set (Fin n))).edgeFinset.card = q := by
    have hsplit := (starTuranGraph n q).cutEdgeCount_add_induce_eq_card_edgeFinset hST
    have hedge : (starTuranGraph n q).edgeFinset.card = n ^ 2 / 4 + q :=
      card_edgeFinset_starTuranGraph (by omega)
    have hprod := card_evenPart_mul_card_oddPart n
    omega
  have hres := starTuranGraph_even_perron_sum_bounds (starTuranGraph n q) hST hScard hTcard hq1
    (by simpa [Fintype.card_fin] using hq) hcomp hT0 hSq hy_nn hy_ne heig
  simpa [Fintype.card_fin] using hres

end PerronSumBounds

/-! ### 3. Even-Order Single-Part Extremal Theorem -/

section ExtremalSplit

private def starOnSubset {V : Type*} (S T : Finset V) (c : V) (L : Finset V)
    (hdisj : Disjoint S T) (hcL : c ∉ L) : SimpleGraph V where
  Adj u v :=
    ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) ∨
      ((u = c ∧ v ∈ L) ∨ (v = c ∧ u ∈ L))
  symm := ⟨fun _ _ h ↦ by rcases h with (h | h) | (h | h) <;> tauto⟩
  loopless := ⟨fun u h ↦ by
    rcases h with (⟨huS, huT⟩ | ⟨huT, huS⟩) | (⟨rfl, huL⟩ | ⟨rfl, huL⟩)
    · exact Finset.disjoint_left.mp hdisj huS huT
    · exact Finset.disjoint_left.mp hdisj huS huT
    · exact hcL huL
    · exact hcL huL⟩

private lemma extremal_even_algebraic_contradiction
    {n q q₁ q₂ lam lam' xS xT yS yT yV dot : ℝ}
    (hn_cast : 121 * q ^ 2 ≤ n) (hq_ge2 : 2 ≤ q) (hq1_ge1 : 1 ≤ q₁) (hq2_ge1 : 1 ≤ q₂)
    (hq_cast : q = q₁ + q₂) (hhalf_lt_lam' : n / 2 < lam') (hlam'_le : lam' ≤ lam)
    (hlam_lt : lam < n / 2 + q) (hxS_pos : 0 < xS) (hx_le : xS ≤ xT)
    (hyT_pos : 0 < yT) (hyV_pos : 0 < yV) (hdot_pos : 0 < dot)
    (hyS_eq : yS = lam' * yV / (lam' + n / 2))
    (hyT_lo : lam' * yV / (lam' + n / 2 + 2 * q / (lam' - q)) ≤ yT)
    (hcomb :
      (2 * q₂ + (q ^ 2 + q) / lam - (q₁ ^ 2 + q₁) / (lam - q)) * xT * yT -
        (2 * q₂ + (q₂ ^ 2 + q₂) / (lam - q)) * xS * yS ≤
          dot * (lam' - lam) * lam * lam') : False := by
  have hq_pos : 0 < q := by linarith
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    have : 2 * 2 ≤ q * q := mul_le_mul hq_ge2 hq_ge2 (by norm_num) hq_pos.le
    linarith [show q * q = q ^ 2 by ring]
  have hq_le_q2 : q ≤ q ^ 2 := by
    have : 1 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
    linarith [show q * q = q ^ 2 by ring]
  have hn_pos : 0 < n := by linarith
  have hhalf_sub_q_pos : 0 < n / 2 - q := by linarith
  have hlam'_sub_pos : 0 < lam' - q := by linarith
  have hlam_sub_pos : 0 < lam - q := by linarith
  have hlam'_pos : 0 < lam' := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hq1q2 : q - 1 ≤ q₁ * q₂ := by
    have hnn : 0 ≤ (q₁ - 1) * (q₂ - 1) := mul_nonneg (by linarith) (by linarith)
    have hident : q₁ * q₂ - (q - 1) = (q₁ - 1) * (q₂ - 1) := by rw [hq_cast]; ring
    linarith
  set c₁ : ℝ := 2 * q₂ + (q ^ 2 + q) / lam - (q₁ ^ 2 + q₁) / (lam - q)
  set c₂ : ℝ := 2 * q₂ + (q₂ ^ 2 + q₂) / (lam - q)
  have hc1_sub_c2 : 1 / (5 * n) < c₁ - c₂ := by
    have hdiff : c₁ - c₂ = (2 * q₁ * q₂ * lam - q ^ 3 - q ^ 2) / (lam * (lam - q)) := by
      change 2 * q₂ + (q ^ 2 + q) / lam - (q₁ ^ 2 + q₁) / (lam - q) -
          (2 * q₂ + (q₂ ^ 2 + q₂) / (lam - q)) = _
      have hne1 : lam ≠ 0 := hlam_pos.ne'
      have hne2 : lam - q ≠ 0 := hlam_sub_pos.ne'
      field_simp
      rw [hq_cast]; ring
    rw [hdiff, div_lt_div_iff₀ (by positivity) (mul_pos hlam_pos hlam_sub_pos)]
    have hnum_gt : (q - 1) * n - q ^ 3 - q ^ 2 < 2 * q₁ * q₂ * lam - q ^ 3 - q ^ 2 := by
      have h1 : (q - 1) * n < 2 * q₁ * q₂ * lam := by
        calc (q - 1) * n ≤ q₁ * q₂ * n := mul_le_mul_of_nonneg_right hq1q2 hn_pos.le
          _ = 2 * q₁ * q₂ * (n / 2) := by ring
          _ < 2 * q₁ * q₂ * lam := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      linarith
    have hden_lt : lam * (lam - q) < (n / 2 + q) * (n / 2) :=
      mul_lt_mul'' hlam_lt (by linarith) hlam_pos.le hlam_sub_pos.le
    have hmain : (n / 2 + q) * (n / 2) < 5 * n * ((q - 1) * n - q ^ 3 - q ^ 2) := by
      have hq3_le : 2 * (q ^ 3 + q ^ 2) ≤ (q - 1) * n := by
        have hlin : 2 * (q + 1) ≤ 121 * (q - 1) := by linarith
        calc 2 * (q ^ 3 + q ^ 2) = q ^ 2 * (2 * (q + 1)) := by ring
          _ ≤ q ^ 2 * (121 * (q - 1)) := mul_le_mul_of_nonneg_left hlin (sq_nonneg q)
          _ = (q - 1) * (121 * q ^ 2) := by ring
          _ ≤ (q - 1) * n := mul_le_mul_of_nonneg_left hn_cast (by linarith)
      have hbig : n / 2 ≤ (q - 1) * n - q ^ 3 - q ^ 2 := by
        have h1 : (q - 1) * n / 2 ≤ (q - 1) * n - q ^ 3 - q ^ 2 := by linarith
        have h2 : n ≤ (q - 1) * n := le_mul_of_one_le_left hn_pos.le (by linarith)
        linarith
      have hL : (n / 2 + q) * (n / 2) < n * n :=
        mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
      have hR : 5 * n * (n / 2) ≤ 5 * n * ((q - 1) * n - q ^ 3 - q ^ 2) :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
      have hn2 : 0 < n * n := mul_pos hn_pos hn_pos
      linarith
    have h5n : 5 * n * ((q - 1) * n - q ^ 3 - q ^ 2) <
        5 * n * (2 * q₁ * q₂ * lam - q ^ 3 - q ^ 2) :=
      mul_lt_mul_of_pos_left hnum_gt (by positivity)
    linarith
  have hc2_plus_lt : c₂ + 1 / (5 * n) < 2 * q - 1 := by
    have hq2_le : q₂ ≤ q - 1 := by linarith
    have h1 : (q₂ ^ 2 + q₂) / (lam - q) < 1 / 2 := by
      rw [div_lt_iff₀ hlam_sub_pos]
      have hq2_sq : q₂ ^ 2 ≤ q ^ 2 := by
        have : q₂ * q₂ ≤ q * q := mul_le_mul (by linarith) (by linarith) (by linarith) hq_pos.le
        linarith [show q₂ * q₂ = q₂ ^ 2 by ring, show q * q = q ^ 2 by ring]
      linarith
    have h2 : 1 / (5 * n) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    change 2 * q₂ + (q₂ ^ 2 + q₂) / (lam - q) + 1 / (5 * n) < 2 * q - 1
    linarith
  have hyS_gt : lam' * yV / (n + q) < yS := by
    rw [hyS_eq]
    exact div_lt_div_of_pos_left (mul_pos hlam'_pos hyV_pos) (by linarith) (by linarith)
  have hyS_sub_yT : yS - yT < 2 * q / (n ^ 2 * (n / 2 - q)) * (lam' * yV) := by
    have hA_gt : n < lam' + n / 2 := by linarith
    have hB_gt : n < lam' + n / 2 + 2 * q / (lam' - q) := by
      have : 0 < 2 * q / (lam' - q) := by positivity
      linarith
    have hsub_eq :
        lam' * yV / (lam' + n / 2) - lam' * yV / (lam' + n / 2 + 2 * q / (lam' - q)) =
        (2 * q / (lam' - q)) /
          ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q))) * (lam' * yV) := by
      have hneA : lam' + n / 2 ≠ 0 := by linarith
      have hneB : lam' + n / 2 + 2 * q / (lam' - q) ≠ 0 := by linarith
      have hneC : lam' - q ≠ 0 := hlam'_sub_pos.ne'
      field_simp
      ring
    have hle1 : yS - yT ≤
        (2 * q / (lam' - q)) /
          ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q))) * (lam' * yV) := by
      rw [← hsub_eq]
      linarith
    have hfrac_lt :
        (2 * q / (lam' - q)) /
          ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q))) <
        2 * q / (n ^ 2 * (n / 2 - q)) := by
      have hnum_lt : 2 * q / (lam' - q) < 2 * q / (n / 2 - q) :=
        div_lt_div_of_pos_left (by positivity) hhalf_sub_q_pos (by linarith)
      have hden_gt : n ^ 2 <
          (lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q)) := by
        rw [sq]
        exact mul_lt_mul'' hA_gt hB_gt hn_pos.le hn_pos.le
      have hden_pos : 0 < (lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q)) :=
        lt_trans (sq_pos_of_pos hn_pos) hden_gt
      have h1 : (2 * q / (lam' - q)) /
            ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q))) <
          (2 * q / (n / 2 - q)) / n ^ 2 := by
        calc (2 * q / (lam' - q)) /
              ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q)))
            < (2 * q / (n / 2 - q)) /
              ((lam' + n / 2) * (lam' + n / 2 + 2 * q / (lam' - q))) :=
              div_lt_div_of_pos_right hnum_lt hden_pos
          _ < (2 * q / (n / 2 - q)) / n ^ 2 :=
              div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hn_pos) hden_gt
      have h2 : (2 * q / (n / 2 - q)) / n ^ 2 = 2 * q / (n ^ 2 * (n / 2 - q)) := by
        rw [div_div, mul_comm (n / 2 - q) (n ^ 2)]
      linarith
    have hmul_lt := mul_lt_mul_of_pos_right hfrac_lt (mul_pos hlam'_pos hyV_pos)
    linarith
  have hc2_pos : 0 < c₂ := by
    change 0 < 2 * q₂ + (q₂ ^ 2 + q₂) / (lam - q)
    positivity
  have hfinal_gap :
      (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q))) < 1 / (5 * n * (n + q)) := by
    have hrew : (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q))) =
        (2 * q - 1) * (2 * q) / (n ^ 2 * (n / 2 - q)) := by ring
    rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h10q : 10 * q ≤ n := by linarith
    have hL1 : (2 * q - 1) * (2 * q) < 4 / 121 * n := by
      have : (2 * q - 1) * (2 * q) = 4 * q ^ 2 - 2 * q := by ring
      linarith
    have hL3 : 5 * n * (n + q) ≤ 55 / 10 * n ^ 2 := by
      have : n + q ≤ 11 / 10 * n := by linarith
      calc 5 * n * (n + q) ≤ 5 * n * (11 / 10 * n) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 55 / 10 * n ^ 2 := by ring
    have hLHS : (2 * q - 1) * (2 * q) * (5 * n * (n + q)) <
        (4 / 121 * n) * (55 / 10 * n ^ 2) := by
      calc (2 * q - 1) * (2 * q) * (5 * n * (n + q))
          < (4 / 121 * n) * (5 * n * (n + q)) :=
            mul_lt_mul_of_pos_right hL1 (by positivity)
        _ ≤ (4 / 121 * n) * (55 / 10 * n ^ 2) :=
            mul_le_mul_of_nonneg_left hL3 (by positivity)
    have hRHS : 2 / 5 * n ^ 3 ≤ 1 * (n ^ 2 * (n / 2 - q)) := by
      calc 2 / 5 * n ^ 3 = n ^ 2 * (2 / 5 * n) := by ring
        _ ≤ n ^ 2 * (n / 2 - q) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg n)
        _ = 1 * (n ^ 2 * (n / 2 - q)) := by ring
    have hcmp : (4 / 121 * n) * (55 / 10 * n ^ 2) < 2 / 5 * n ^ 3 := by
      have : (4 / 121 * n) * (55 / 10 * n ^ 2) = 2 / 11 * n ^ 3 := by ring
      have hn3 : 0 < n ^ 3 := pow_pos hn_pos 3
      linarith
    linarith
  have hrhs_pos : 0 < c₁ * xT * yT - c₂ * xS * yS := by
    have h1 : (c₂ + 1 / (5 * n)) * xS * yT - c₂ * xS * yS ≤ c₁ * xT * yT - c₂ * xS * yS := by
      have hc1_pos : 0 < c₁ := by
        have : 0 < 1 / (5 * n) := by positivity
        linarith
      have h1a : (c₂ + 1 / (5 * n)) * xS ≤ c₁ * xT :=
        calc (c₂ + 1 / (5 * n)) * xS ≤ c₁ * xS :=
              mul_le_mul_of_nonneg_right (by linarith) hxS_pos.le
          _ ≤ c₁ * xT := mul_le_mul_of_nonneg_left hx_le hc1_pos.le
      have h1b := mul_le_mul_of_nonneg_right h1a hyT_pos.le
      linarith
    have h2 : (c₂ + 1 / (5 * n)) * xS * yT - c₂ * xS * yS =
        1 / (5 * n) * xS * yS - (c₂ + 1 / (5 * n)) * xS * (yS - yT) := by ring
    have h3 : 1 / (5 * n * (n + q)) * xS * (lam' * yV) < 1 / (5 * n) * xS * yS := by
      have h3a : 1 / (5 * n) * (lam' * yV / (n + q)) < 1 / (5 * n) * yS :=
        mul_lt_mul_of_pos_left hyS_gt (by positivity)
      have h3b : 1 / (5 * n) * (lam' * yV / (n + q)) =
          1 / (5 * n * (n + q)) * (lam' * yV) := by
        have hne1 : 5 * n ≠ 0 := by positivity
        have hne2 : n + q ≠ 0 := by positivity
        field_simp
      have h3c : 1 / (5 * n * (n + q)) * (lam' * yV) * xS < 1 / (5 * n) * yS * xS :=
        mul_lt_mul_of_pos_right (by linarith) hxS_pos
      linarith
    have h4 : (c₂ + 1 / (5 * n)) * xS * (yS - yT) <
        (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q))) * xS * (lam' * yV) := by
      by_cases hyST : 0 ≤ yS - yT
      · have h4a : (c₂ + 1 / (5 * n)) * (yS - yT) <
            (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q)) * (lam' * yV)) := by
          have h4a1 : (c₂ + 1 / (5 * n)) * (yS - yT) ≤ (2 * q - 1) * (yS - yT) :=
            mul_le_mul_of_nonneg_right hc2_plus_lt.le hyST
          have h4a2 : (2 * q - 1) * (yS - yT) <
              (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q)) * (lam' * yV)) :=
            mul_lt_mul_of_pos_left hyS_sub_yT (by linarith)
          linarith
        have h4b := mul_lt_mul_of_pos_right h4a hxS_pos
        linarith
      · push Not at hyST
        have hl : (c₂ + 1 / (5 * n)) * xS * (yS - yT) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by positivity) hxS_pos) hyST
        have hr : 0 < (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q))) * xS * (lam' * yV) := by
          have : 0 < 2 * q - 1 := by linarith
          positivity
        linarith
    have h5 : 0 < (1 / (5 * n * (n + q)) -
        (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q)))) * xS * (lam' * yV) := by
      have : 0 < 1 / (5 * n * (n + q)) -
          (2 * q - 1) * (2 * q / (n ^ 2 * (n / 2 - q))) := by linarith
      positivity
    linarith
  have hlhs_nonpos : dot * (lam' - lam) * lam * lam' ≤ 0 := by
    have h1 : dot * (lam' - lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdot_pos.le (by linarith)
    have h2 : dot * (lam' - lam) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hlam_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg h2 hlam'_pos.le
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma star_on_subset_properties {S T : Finset V} (hST : IsBipartition S T)
    {c : V} {L : Finset V} (hcS : c ∈ S) (hLS : L ⊆ S) (hcL : c ∉ L)
    [DecidableRel (starOnSubset S T c L hST.1 hcL).Adj] :
    let G' := starOnSubset S T c L hST.1 hcL
    G'.cutEdgeCount S T = S.card * T.card ∧
    (G'.induce (T : Set V)).edgeFinset.card = 0 ∧
    (G'.induce (S : Set V)).edgeFinset.card = L.card ∧
    (G'.induce (S : Set V)).CliqueFree 3 ∧
    (∀ v ∈ S, G'.neighborFinsetIn S v = if v = c then L else if v ∈ L then {c} else ∅) ∧
    (∑ v ∈ S, (G'.degreeIn S v : ℝ) ^ 2 = (L.card : ℝ) ^ 2 + (L.card : ℝ)) := by
  intro G'
  have hcomp : G'.cutEdgeCount S T = S.card * T.card := by
    rw [G'.cutEdgeCount_eq_sum_degreeIn_left]
    have hdeg : ∀ u ∈ S, G'.degreeIn T u = T.card := fun u hu ↦ by
      rw [G'.degreeIn_def]
      have heq : G'.neighborFinsetIn T u = T := by
        ext v
        simp only [G'.mem_neighborFinsetIn, and_iff_left_iff_imp]
        intro hv
        exact Or.inl (Or.inl ⟨hu, hv⟩)
      rw [heq]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hT0 : (G'.induce (T : Set V)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ he
    rw [SimpleGraph.mem_edgeFinset] at he
    have hadj : G'.Adj u.1 v.1 := he
    rcases hadj with (⟨huS, _⟩ | ⟨_, hvS⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Finset.disjoint_left.mp hST.1 huS u.2
    · exact Finset.disjoint_left.mp hST.1 hvS v.2
    · exact Finset.disjoint_left.mp hST.1 hcS u.2
    · exact Finset.disjoint_left.mp hST.1 hcS v.2
  have hN : ∀ v ∈ S,
      G'.neighborFinsetIn S v = if v = c then L else if v ∈ L then {c} else ∅ := by
    intro v hv
    by_cases hvc : v = c
    · subst hvc
      simp only [↓reduceIte]
      ext w
      simp only [G'.mem_neighborFinsetIn]
      constructor
      · rintro ⟨hwS, hadj⟩
        rcases hadj with (⟨_, hwT⟩ | ⟨hcT, _⟩) | (⟨_, hwL⟩ | ⟨rfl, hcL'⟩)
        · exact False.elim (Finset.disjoint_left.mp hST.1 hwS hwT)
        · exact False.elim (Finset.disjoint_left.mp hST.1 hcS hcT)
        · exact hwL
        · exact False.elim (hcL hcL')
      · intro hwL
        exact ⟨hLS hwL, Or.inr (Or.inl ⟨rfl, hwL⟩)⟩
    · simp only [hvc, ↓reduceIte]
      by_cases hvL : v ∈ L
      · simp only [hvL, ↓reduceIte]
        ext w
        simp only [G'.mem_neighborFinsetIn, Finset.mem_singleton]
        constructor
        · rintro ⟨hwS, hadj⟩
          rcases hadj with (⟨_, hwT⟩ | ⟨hvT, _⟩) | (⟨hvc', _⟩ | ⟨rfl, _⟩)
          · exact False.elim (Finset.disjoint_left.mp hST.1 hwS hwT)
          · exact False.elim (Finset.disjoint_left.mp hST.1 hv hvT)
          · exact False.elim (hvc hvc')
          · rfl
        · rintro rfl
          exact ⟨hcS, Or.inr (Or.inr ⟨rfl, hvL⟩)⟩
      · simp only [hvL, ↓reduceIte]
        ext w
        simp only [G'.mem_neighborFinsetIn, Finset.notMem_empty, iff_false, not_and]
        intro hwS hadj
        rcases hadj with (⟨_, hwT⟩ | ⟨hvT, _⟩) | (⟨hvc', _⟩ | ⟨_, hvL'⟩)
        · exact Finset.disjoint_left.mp hST.1 hwS hwT
        · exact Finset.disjoint_left.mp hST.1 hv hvT
        · exact hvc hvc'
        · exact hvL hvL'
  have hdeg_eq : ∀ v ∈ S,
      G'.degreeIn S v = if v = c then L.card else if v ∈ L then 1 else 0 := by
    intro v hv
    rw [G'.degreeIn_def, hN v hv]
    split_ifs <;> simp
  have hsum_deg : ∑ v ∈ S, G'.degreeIn S v = 2 * L.card := by
    calc ∑ v ∈ S, G'.degreeIn S v
        = ∑ v ∈ S, (if v = c then L.card else if v ∈ L then 1 else 0) :=
          Finset.sum_congr rfl hdeg_eq
      _ = L.card + ∑ v ∈ S.erase c, (if v ∈ L then 1 else 0) := by
          rw [← Finset.add_sum_erase _ _ hcS]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp only [Finset.ne_of_mem_erase hv, ↓reduceIte]
      _ = L.card + L.card := by
          have hLsub : L ⊆ S.erase c := fun w hw ↦
            Finset.mem_erase.mpr ⟨fun hwc ↦ hcL (hwc ▸ hw), hLS hw⟩
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hLsub,
            Finset.sum_const, smul_eq_mul, mul_one]
      _ = 2 * L.card := by omega
  have hSq : (G'.induce (S : Set V)).edgeFinset.card = L.card := by
    have := G'.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
    omega
  have hsum_sq : ∑ v ∈ S, (G'.degreeIn S v : ℝ) ^ 2 = (L.card : ℝ) ^ 2 + (L.card : ℝ) := by
    have hnat : ∑ v ∈ S, G'.degreeIn S v ^ 2 = L.card ^ 2 + L.card := by
      calc ∑ v ∈ S, G'.degreeIn S v ^ 2
          = ∑ v ∈ S, (if v = c then L.card else if v ∈ L then 1 else 0) ^ 2 :=
            Finset.sum_congr rfl fun v hv ↦ by rw [hdeg_eq v hv]
        _ = L.card ^ 2 + ∑ v ∈ S.erase c, (if v ∈ L then 1 else 0) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ hcS]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            simp only [Finset.ne_of_mem_erase hv, ↓reduceIte]
        _ = L.card ^ 2 + ∑ v ∈ S.erase c, (if v ∈ L then 1 else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> norm_num
        _ = L.card ^ 2 + L.card := by
            have hLsub : L ⊆ S.erase c := fun w hw ↦
              Finset.mem_erase.mpr ⟨fun hwc ↦ hcL (hwc ▸ hw), hLS hw⟩
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hLsub,
              Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  have hcf : (G'.induce (S : Set V)).CliqueFree 3 := by
    intro t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.2
    have h1 : G'.Adj u.1 v.1 := ht.1 (by simp) (by simp) huv
    have h2 : G'.Adj u.1 w.1 := ht.1 (by simp) (by simp) huw
    have h3 : G'.Adj v.1 w.1 := ht.1 (by simp) (by simp) hvw
    have hstar : ∀ x y : S, G'.Adj x.1 y.1 → x.1 = c ∨ y.1 = c := by
      intro x y hxy
      rcases hxy with (⟨_, hyT⟩ | ⟨hxT, _⟩) | (⟨hxc, _⟩ | ⟨hyc, _⟩)
      · exact False.elim (Finset.disjoint_left.mp hST.1 y.2 hyT)
      · exact False.elim (Finset.disjoint_left.mp hST.1 x.2 hxT)
      · exact Or.inl hxc
      · exact Or.inr hyc
    rcases hstar u v h1 with huc | hvc
    · rcases hstar v w h3 with hvc' | hwc'
      · exact huv (Subtype.ext (huc.trans hvc'.symm))
      · exact huw (Subtype.ext (huc.trans hwc'.symm))
    · rcases hstar u w h2 with huc' | hwc'
      · exact huv (Subtype.ext (huc'.trans hvc.symm))
      · exact hvw (Subtype.ext (hvc.trans hwc'.symm))
  exact ⟨hcomp, hT0, hSq, hcf, hN, hsum_sq⟩

private lemma double_eigenvector_identity {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcompG : G.cutEdgeCount S T = S.card * T.card)
    (hcompG' : G'.cutEdgeCount S T = S.card * T.card)
    (hT0' : (G'.induce (T : Set V)).edgeFinset.card = 0)
    {x y : V → ℝ} {lam lam' : ℝ}
    (heigG : G.adjMatrix ℝ *ᵥ x = lam • x)
    (heigG' : G'.adjMatrix ℝ *ᵥ y = lam' • y) :
    (x ⬝ᵥ y) * (lam' - lam) =
      (∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v) -
      (∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v) -
      (∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v) := by
  have hG'_quad : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) =
      (∑ u ∈ S, x u) * (∑ v ∈ T, y v) + (∑ u ∈ T, x u) * (∑ v ∈ S, y v) +
        ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v := by
    have hdot : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) = ∑ u : V, x u * ∑ v ∈ G'.neighborFinset u, y v := by
      simp only [dotProduct, adjMatrix_mulVec_apply]
    rw [hdot, ← hST.2, Finset.sum_union hST.1]
    have hS_part : ∑ u ∈ S, x u * ∑ v ∈ G'.neighborFinset u, y v =
        (∑ u ∈ S, x u) * (∑ v ∈ T, y v) +
          ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v := by
      calc ∑ u ∈ S, x u * ∑ v ∈ G'.neighborFinset u, y v
          = ∑ u ∈ S, (x u * (∑ v ∈ T, y v) +
              ∑ v ∈ G'.neighborFinsetIn S u, x u * y v) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [neighborFinset_eq_union_of_completeBetween hST hcompG' hu,
              Finset.sum_union (hST.1.symm.mono_right (G'.neighborFinsetIn_subset S u)), mul_add]
            congr 1
            exact Finset.mul_sum _ _ _
        _ = (∑ u ∈ S, x u) * (∑ v ∈ T, y v) +
              ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hT_part : ∑ u ∈ T, x u * ∑ v ∈ G'.neighborFinset u, y v =
        (∑ u ∈ T, x u) * (∑ v ∈ S, y v) := by
      calc ∑ u ∈ T, x u * ∑ v ∈ G'.neighborFinset u, y v
          = ∑ u ∈ T, x u * ∑ v ∈ S, y v := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hd0 : G'.degreeIn T u = 0 := by
              have hle := degreeIn_le_card_edgeFinset_induce G' T hu; omega
            rw [neighborFinset_eq_other_of_degreeIn_zero hST.symm
              (by rw [G'.cutEdgeCount_comm, hcompG', mul_comm]) hu hd0]
        _ = (∑ u ∈ T, x u) * (∑ v ∈ S, y v) := by rw [← Finset.sum_mul]
    rw [hS_part, hT_part]
    ring
  have hG_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
      (∑ u ∈ S, x u) * (∑ v ∈ T, y v) + (∑ u ∈ T, x u) * (∑ v ∈ S, y v) +
        (∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v) +
        (∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v) := by
    have hdot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = ∑ u : V, x u * ∑ v ∈ G.neighborFinset u, y v := by
      simp only [dotProduct, adjMatrix_mulVec_apply]
    rw [hdot, ← hST.2, Finset.sum_union hST.1]
    have hS_part : ∑ u ∈ S, x u * ∑ v ∈ G.neighborFinset u, y v =
        (∑ u ∈ S, x u) * (∑ v ∈ T, y v) +
          ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v := by
      calc ∑ u ∈ S, x u * ∑ v ∈ G.neighborFinset u, y v
          = ∑ u ∈ S, (x u * (∑ v ∈ T, y v) +
              ∑ v ∈ G.neighborFinsetIn S u, x u * y v) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [neighborFinset_eq_union_of_completeBetween hST hcompG hu,
              Finset.sum_union (hST.1.symm.mono_right (G.neighborFinsetIn_subset S u)), mul_add]
            congr 1
            exact Finset.mul_sum _ _ _
        _ = (∑ u ∈ S, x u) * (∑ v ∈ T, y v) +
              ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hT_part : ∑ u ∈ T, x u * ∑ v ∈ G.neighborFinset u, y v =
        (∑ u ∈ T, x u) * (∑ v ∈ S, y v) +
          ∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v := by
      calc ∑ u ∈ T, x u * ∑ v ∈ G.neighborFinset u, y v
          = ∑ u ∈ T, (x u * (∑ v ∈ S, y v) +
              ∑ v ∈ G.neighborFinsetIn T u, x u * y v) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [neighborFinset_eq_union_of_completeBetween hST.symm
              (by rw [G.cutEdgeCount_comm, hcompG, mul_comm]) hu,
              Finset.sum_union (hST.1.mono_right (G.neighborFinsetIn_subset T u)), mul_add]
            congr 1
            exact Finset.mul_sum _ _ _
        _ = (∑ u ∈ T, x u) * (∑ v ∈ S, y v) +
              ∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hS_part, hT_part]
    ring
  have hsymm : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    calc x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = (x ᵥ* G.adjMatrix ℝ) ⬝ᵥ y := Matrix.dotProduct_mulVec x _ y
      _ = (x ᵥ* (G.adjMatrix ℝ)ᵀ) ⬝ᵥ y := by rw [(G.isSymm_adjMatrix (α := ℝ)).eq]
      _ = (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := dotProduct_comm _ _
  have h1 : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) = lam' * (x ⬝ᵥ y) := by
    rw [heigG', dotProduct_smul, smul_eq_mul]
  have h2 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = lam * (x ⬝ᵥ y) := by
    rw [heigG, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  linarith

private lemma term1_lower_bound (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hcompG' : G'.cutEdgeCount S T = S.card * T.card)
    {q : ℕ} (hSq' : (G'.induce (S : Set V)).edgeFinset.card = q)
    (hsum_sq' : ∑ v ∈ S, (G'.degreeIn S v : ℝ) ^ 2 = (q : ℝ) ^ 2 + (q : ℝ))
    (hdeg0 : ∀ u ∈ S, (G'.neighborFinsetIn S u).Nonempty → G.degreeIn S u = 0)
    {x y : V → ℝ} {lam lam' : ℝ}
    (hxT_pos : 0 < ∑ u ∈ T, x u) (hy_nn : ∀ v, 0 ≤ y v) (hyT_pos : 0 < ∑ v ∈ T, y v)
    (hlam'_pos : 0 < lam') (hlam'_le : lam' ≤ lam)
    (heig : G.adjMatrix ℝ *ᵥ x = lam • x) (heigG' : G'.adjMatrix ℝ *ᵥ y = lam' • y) :
    (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * (∑ u ∈ T, x u) * (∑ v ∈ T, y v) ≤
      lam * lam' * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v := by
  set xT : ℝ := ∑ u ∈ T, x u
  set yT : ℝ := ∑ v ∈ T, y v
  have hrew : lam * lam' * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v =
      xT * ∑ v ∈ S, (G'.degreeIn S v : ℝ) * (lam' * y v) := by
    calc lam * lam' * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v
        = ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, (lam * x u) * (lam' * y v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, xT * (lam' * y v) := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
          have hdu0 : G.degreeIn S u = 0 := hdeg0 u hu ⟨v, hv⟩
          have hrow := congr_fun heig u
          rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
          rw [← hrow, neighborFinset_eq_other_of_degreeIn_zero hST hcomp hu hdu0]
      _ = xT * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, lam' * y v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]
      _ = xT * ∑ v ∈ S, (G'.degreeIn S v : ℝ) * (lam' * y v) := by
          rw [sum_neighborFinsetIn_right]
  have hy_lo : ∀ u ∈ S, yT / lam' ≤ y u := fun u hu ↦ by
    rw [div_le_iff₀ hlam'_pos]
    have heq := eig_apply_of_completeBetween hST hcompG' heigG' hu
    have hnn : 0 ≤ ∑ w ∈ G'.neighborFinsetIn S u, y w :=
      Finset.sum_nonneg fun w _ ↦ hy_nn w
    linarith
  have hinner : (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam') * yT ≤
      ∑ v ∈ S, (G'.degreeIn S v : ℝ) * (lam' * y v) := by
    have hstep : ∀ v ∈ S,
        (G'.degreeIn S v : ℝ) * yT + (G'.degreeIn S v : ℝ) ^ 2 * (yT / lam') ≤
          (G'.degreeIn S v : ℝ) * (lam' * y v) := fun v hv ↦ by
      have heq := eig_apply_of_completeBetween hST hcompG' heigG' hv
      have hnb : (G'.degreeIn S v : ℝ) * (yT / lam') ≤
          ∑ w ∈ G'.neighborFinsetIn S v, y w := by
        calc (G'.degreeIn S v : ℝ) * (yT / lam')
            = ∑ _w ∈ G'.neighborFinsetIn S v, (yT / lam') := by
              rw [Finset.sum_const, nsmul_eq_mul, G'.degreeIn_def]
          _ ≤ ∑ w ∈ G'.neighborFinsetIn S v, y w :=
              Finset.sum_le_sum fun w hw ↦ hy_lo w (G'.neighborFinsetIn_subset S v hw)
      have hd_nn : (0 : ℝ) ≤ (G'.degreeIn S v : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_d : ∑ v ∈ S, (G'.degreeIn S v : ℝ) = 2 * (q : ℝ) := by
      have := G'.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
      rw [hSq'] at this; exact_mod_cast this
    calc (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam') * yT
        = (∑ v ∈ S, (G'.degreeIn S v : ℝ)) * yT +
            (∑ v ∈ S, (G'.degreeIn S v : ℝ) ^ 2) * (yT / lam') := by
          rw [hsum_d, hsum_sq']; ring
      _ = ∑ v ∈ S, ((G'.degreeIn S v : ℝ) * yT +
            (G'.degreeIn S v : ℝ) ^ 2 * (yT / lam')) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ ∑ v ∈ S, (G'.degreeIn S v : ℝ) * (lam' * y v) :=
          Finset.sum_le_sum hstep
  have hmono : ((q : ℝ) ^ 2 + (q : ℝ)) / lam ≤ ((q : ℝ) ^ 2 + (q : ℝ)) / lam' :=
    div_le_div_of_nonneg_left (by positivity) hlam'_pos hlam'_le
  have hle1 : (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * yT ≤
      (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam') * yT :=
    mul_le_mul_of_nonneg_right (by linarith) hyT_pos.le
  rw [hrew]
  calc (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * xT * yT
      = xT * ((2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * yT) := by ring
    _ ≤ xT * ∑ v ∈ S, (G'.degreeIn S v : ℝ) * (lam' * y v) :=
        mul_le_mul_of_nonneg_left (hle1.trans hinner) hxT_pos.le

private lemma term_upper_bound (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S T : Finset V} (hST : IsBipartition S T) (hSne : S.Nonempty)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hcompG' : G'.cutEdgeCount S T = S.card * T.card)
    {q : ℕ} (hq_le : (G.induce (S : Set V)).edgeFinset.card ≤ q)
    (hdeg0' : ∀ v ∈ S, 0 < G.degreeIn S v → G'.degreeIn S v = 0)
    {x y : V → ℝ} {lam lam' : ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hxT_nn : 0 ≤ ∑ u ∈ T, x u) (hyT_nn : 0 ≤ ∑ v ∈ T, y v)
    (hq_lt_lam : (q : ℝ) < lam)
    (heig : G.adjMatrix ℝ *ᵥ x = lam • x) (heigG' : G'.adjMatrix ℝ *ᵥ y = lam' • y) :
    lam * lam' * ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v ≤
      (2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        (((G.induce (S : Set V)).edgeFinset.card : ℝ) ^ 2 +
          ((G.induce (S : Set V)).edgeFinset.card : ℝ)) / (lam - (q : ℝ))) *
        (∑ u ∈ T, x u) * (∑ v ∈ T, y v) := by
  set qS : ℕ := (G.induce (S : Set V)).edgeFinset.card
  set xT : ℝ := ∑ u ∈ T, x u
  set yT : ℝ := ∑ v ∈ T, y v
  have hlam_sub_pos : 0 < lam - (q : ℝ) := by linarith
  have hrew : lam * lam' * ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v =
      yT * ∑ u ∈ S, (G.degreeIn S u : ℝ) * (lam * x u) := by
    calc lam * lam' * ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v
        = ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, (lam * x u) * (lam' * y v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, (lam * x u) * yT := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
          obtain ⟨hvS, huv⟩ := G.mem_neighborFinsetIn.mp hv
          have hdv_pos : 0 < G.degreeIn S v := by
            rw [G.degreeIn_def]
            exact Finset.card_pos.mpr ⟨u, G.mem_neighborFinsetIn.mpr ⟨hu, huv.symm⟩⟩
          have hdv'_zero : G'.degreeIn S v = 0 := hdeg0' v hvS hdv_pos
          have hrow := congr_fun heigG' v
          rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
          rw [← hrow, neighborFinset_eq_other_of_degreeIn_zero hST hcompG' hvS hdv'_zero]
      _ = yT * ∑ u ∈ S, (G.degreeIn S u : ℝ) * (lam * x u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, G.degreeIn_def]; ring
  have hx_hiS : ∀ w ∈ S, x w ≤ xT / (lam - (q : ℝ)) :=
    max_entry_le_of_completeBetween hST hSne hcomp hx_nn heig hq_le hq_lt_lam
  have hinner : ∑ u ∈ S, (G.degreeIn S u : ℝ) * (lam * x u) ≤
      (2 * (qS : ℝ) + ((qS : ℝ) ^ 2 + (qS : ℝ)) / (lam - (q : ℝ))) * xT := by
    have hstep : ∀ u ∈ S, (G.degreeIn S u : ℝ) * (lam * x u) ≤
        (G.degreeIn S u : ℝ) * xT +
          (G.degreeIn S u : ℝ) ^ 2 * (xT / (lam - (q : ℝ))) := fun u hu ↦ by
      have heq := eig_apply_of_completeBetween hST hcomp heig hu
      have hnb : ∑ w ∈ G.neighborFinsetIn S u, x w ≤
          (G.degreeIn S u : ℝ) * (xT / (lam - (q : ℝ))) := by
        calc ∑ w ∈ G.neighborFinsetIn S u, x w
            ≤ ∑ _w ∈ G.neighborFinsetIn S u, (xT / (lam - (q : ℝ))) :=
              Finset.sum_le_sum fun w hw ↦ hx_hiS w (G.neighborFinsetIn_subset S u hw)
          _ = (G.degreeIn S u : ℝ) * (xT / (lam - (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, G.degreeIn_def]
      have hd_nn : (0 : ℝ) ≤ (G.degreeIn S u : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_d : ∑ u ∈ S, (G.degreeIn S u : ℝ) = 2 * (qS : ℝ) := by
      exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
    have hsum_sq := sum_degreeIn_sq_le G S
    have hdiv_nn : 0 ≤ xT / (lam - (q : ℝ)) := div_nonneg hxT_nn hlam_sub_pos.le
    calc ∑ u ∈ S, (G.degreeIn S u : ℝ) * (lam * x u)
        ≤ ∑ u ∈ S, ((G.degreeIn S u : ℝ) * xT +
            (G.degreeIn S u : ℝ) ^ 2 * (xT / (lam - (q : ℝ)))) :=
          Finset.sum_le_sum hstep
      _ = (∑ u ∈ S, (G.degreeIn S u : ℝ)) * xT +
            (∑ u ∈ S, (G.degreeIn S u : ℝ) ^ 2) * (xT / (lam - (q : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 2 * (qS : ℝ) * xT +
            ((qS : ℝ) ^ 2 + (qS : ℝ)) * (xT / (lam - (q : ℝ))) := by
          rw [hsum_d]; nlinarith
      _ = (2 * (qS : ℝ) + ((qS : ℝ) ^ 2 + (qS : ℝ)) / (lam - (q : ℝ))) * xT := by ring
  rw [hrew]
  nlinarith

private lemma extremal_even_contradiction_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.triangleCount ≤ q * (Fintype.card V / 2) →
        G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {S T : Finset V} (hST : IsBipartition S T)
    (hS : S.card = Fintype.card V / 2) (hT : T.card = Fintype.card V / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card = q)
    (hq1_pos : 1 ≤ (G.induce (S : Set V)).edgeFinset.card)
    (hq2_pos : 1 ≤ (G.induce (T : Set V)).edgeFinset.card)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_le : ∑ u ∈ S, x u ≤ ∑ u ∈ T, x u) : False := by
  classical
  set n : ℕ := Fintype.card V
  set q₁ : ℕ := (G.induce (S : Set V)).edgeFinset.card
  set q₂ : ℕ := (G.induce (T : Set V)).edgeFinset.card
  set lam : ℝ := G.adjSpectralRadius
  set xS : ℝ := ∑ u ∈ S, x u
  set xT : ℝ := ∑ u ∈ T, x u
  have hq2 : 2 ≤ q := by omega
  have hq_sq_le_n : 121 * q ^ 2 ≤ n := by
    have h1 : 11 * (q : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
    have h2 : (11 * (q : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
    have h3 : ((121 * q ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hn_ge : 484 ≤ n := by nlinarith
  have hn_even : n = 2 * (n / 2) := by
    have := hST.card_add_card; omega
  have hn_half_cast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    have hcast : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn_even
    linarith
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Pick a star K_{1, q} on S \ U₁ where U₁ = {u ∈ S | d_S(u) > 0}
  let U₁ : Finset V := S.filter fun u ↦ 0 < G.degreeIn S u
  have hU₁_card : U₁.card ≤ 2 * q₁ := by
    calc U₁.card = ∑ _u ∈ U₁, 1 := by simp
      _ ≤ ∑ u ∈ U₁, G.degreeIn S u :=
          Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u ∈ S, G.degreeIn S u :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
      _ = 2 * q₁ := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
  have hdiff_card : q + 1 ≤ (S \ U₁).card := by
    have hsub : U₁ ⊆ S := Finset.filter_subset _ S
    rw [Finset.card_sdiff_of_subset hsub]
    have h3q : 3 * q + 1 ≤ n / 2 := by nlinarith
    omega
  obtain ⟨c, hc_diff⟩ := Finset.card_pos.mp (by omega : 0 < (S \ U₁).card)
  have hq_le_erase : q ≤ ((S \ U₁).erase c).card := by
    rw [Finset.card_erase_of_mem hc_diff]; omega
  obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hq_le_erase
  have hcS : c ∈ S := (Finset.mem_sdiff.mp hc_diff).1
  have hc_deg0 : G.degreeIn S c = 0 := by
    have hc_notU : c ∉ U₁ := (Finset.mem_sdiff.mp hc_diff).2
    simp only [U₁, Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hc_notU
    exact hc_notU hcS
  have hcL : c ∉ L := fun h ↦ (Finset.mem_erase.mp (hL_sub h)).1 rfl
  have hLS : L ⊆ S := fun w hw ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hL_sub hw)).2).1
  have hL_deg0 : ∀ w ∈ L, G.degreeIn S w = 0 := fun w hw ↦ by
    have hw_diff := (Finset.mem_erase.mp (hL_sub hw)).2
    have hw_notU : w ∉ U₁ := (Finset.mem_sdiff.mp hw_diff).2
    simp only [U₁, Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hw_notU
    exact hw_notU (Finset.mem_sdiff.mp hw_diff).1
  -- Construct G' with K_{1, q} on {c} ∪ L ⊆ S \ U₁
  set G' : SimpleGraph V := starOnSubset S T c L hST.1 hcL
  obtain ⟨hcompG', hT0', hSq', hcfS', hN', hsum_sq'⟩ :=
    star_on_subset_properties hST hcS hLS hcL
  rw [hL_card] at hSq' hsum_sq'
  have htriG' : G'.triangleCount ≤ q * (n / 2) := by
    rw [bipartition_triangleCount_eq_of_completeBetween G' hST hcompG', hSq', hT0', hT]
    have htS : (G'.induce (S : Set V)).triangleCount = 0 := by
      rw [SimpleGraph.triangleCount_def, Finset.card_eq_zero,
        SimpleGraph.cliqueFinset_eq_empty_iff]
      exact hcfS'
    have htT : (G'.induce (T : Set V)).triangleCount = 0 := by
      rw [SimpleGraph.triangleCount_def, Finset.card_eq_zero,
        SimpleGraph.cliqueFinset_eq_empty_iff]
      intro t ht
      obtain ⟨u, v, _, huv, _, _, rfl⟩ := Finset.card_eq_three.mp ht.2
      exact not_adj_of_induce_card_eq_zero hT0' u.2 v.2 (ht.1 (by simp) (by simp) huv)
    omega
  set lam' : ℝ := G'.adjSpectralRadius
  have hlam'_le : lam' ≤ lam := hmax G' htriG'
  have hconnG' : G'.Connected := connected_of_completeBetween hST hSne hTne hcompG'
  obtain ⟨y, hy_pos, _, heigG'⟩ := hconnG'.exists_pos_unit_eigenvector_adjSpectralRadius
  have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ (hy_pos v).le
  have hy_ne : y ≠ 0 := by
    obtain ⟨s₀, _⟩ := hSne
    intro h0; exact (hy_pos s₀).ne' (congr_fun h0 s₀)
  set yV : ℝ := ∑ v : V, y v
  set yS : ℝ := ∑ v ∈ S, y v
  set yT : ℝ := ∑ v ∈ T, y v
  have hperron := starTuranGraph_even_perron_sum_bounds G' hST hS hT (by omega)
    (by nlinarith) hcompG' hT0' hSq' hy_nn hy_ne heigG'
  obtain ⟨hhalf_lt_lam', hq_lt_lam', hyS_eq, hyT_lo, _⟩ := hperron
  -- Upper bound lam < n / 2 + q via maxDegree
  have hlam_lt : lam < (n : ℝ) / 2 + (q : ℝ) := by
    have hmax_le : G.maxDegree ≤ n / 2 + (q - 1) := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le G _ fun v ↦ ?_
      rw [← hST.degreeIn_add_degreeIn v]
      rcases hST.mem_or_mem v with hvS | hvT
      · have h1 : G.degreeIn S v ≤ q₁ := degreeIn_le_card_edgeFinset_induce G S hvS
        have h2 : G.degreeIn T v ≤ T.card := G.degreeIn_le_card T v
        omega
      · have h1 : G.degreeIn S v ≤ S.card := G.degreeIn_le_card S v
        have h2 : G.degreeIn T v ≤ q₂ := degreeIn_le_card_edgeFinset_induce G T hvT
        omega
    have hle : lam ≤ (G.maxDegree : ℝ) := adjSpectralRadius_le_maxDegree G
    have hcast : (G.maxDegree : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmax_le
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hq_lt_lam : (q : ℝ) < lam := lt_of_lt_of_le hq_lt_lam' hlam'_le
  have hlam'_pos : 0 < lam' := lt_of_le_of_lt (Nat.cast_nonneg q) hq_lt_lam'
  have hxS_pos : 0 < xS := Finset.sum_pos (fun v _ ↦ hx_pos v) hSne
  have hxT_pos : 0 < xT := Finset.sum_pos (fun v _ ↦ hx_pos v) hTne
  have hyS_pos : 0 < yS := Finset.sum_pos (fun v _ ↦ hy_pos v) hSne
  have hyT_pos : 0 < yT := Finset.sum_pos (fun v _ ↦ hy_pos v) hTne
  have hyV_pos : 0 < yV := Finset.sum_pos (fun v _ ↦ hy_pos v) ⟨c, Finset.mem_univ c⟩
  have hdot_pos : 0 < x ⬝ᵥ y :=
    Finset.sum_pos (fun v _ ↦ mul_pos (hx_pos v) (hy_pos v)) ⟨c, Finset.mem_univ c⟩
  -- Term 1, 2, 3 bounds via opaque helper lemmas
  have hterm1 : (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * xT * yT ≤
      lam * lam' * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v := by
    refine term1_lower_bound G G' hST hcomp hcompG' hSq' hsum_sq' ?_
      hxT_pos hy_nn hyT_pos hlam'_pos hlam'_le heig heigG'
    intro u hu ⟨v, hv⟩
    rw [hN' u hu] at hv
    by_cases huc : u = c
    · subst huc; exact hc_deg0
    · simp only [huc, ↓reduceIte] at hv
      by_cases huL : u ∈ L
      · exact hL_deg0 u huL
      · simp only [huL, ↓reduceIte] at hv; exact False.elim (Finset.notMem_empty _ hv)
  have hterm2 : lam * lam' * ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v ≤
      (2 * (q₁ : ℝ) + ((q₁ : ℝ) ^ 2 + (q₁ : ℝ)) / (lam - (q : ℝ))) * xT * yT := by
    refine term_upper_bound G G' hST hSne hcomp hcompG' (by omega) ?_
      (fun v ↦ (hx_pos v).le) hxT_pos.le hyT_pos.le hq_lt_lam heig heigG'
    intro v hvS hdv_pos
    have hv_ne_c : v ≠ c := fun h ↦ by subst h; omega
    have hv_notL : v ∉ L := fun h ↦ by have := hL_deg0 v h; omega
    rw [G'.degreeIn_def, hN' v hvS]
    simp only [hv_ne_c, hv_notL, ↓reduceIte, Finset.card_empty]
  have hterm3 : lam * lam' * ∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v ≤
      (2 * (q₂ : ℝ) + ((q₂ : ℝ) ^ 2 + (q₂ : ℝ)) / (lam - (q : ℝ))) * xS * yS := by
    refine term_upper_bound G G' hST.symm hTne
      (by rw [G.cutEdgeCount_comm, hcomp, mul_comm])
      (by rw [G'.cutEdgeCount_comm, hcompG', mul_comm]) (by omega) ?_
      (fun v ↦ (hx_pos v).le) hxS_pos.le hyS_pos.le hq_lt_lam heig heigG'
    intro v hvT _
    exact Nat.eq_zero_of_le_zero ((degreeIn_le_card_edgeFinset_induce G' T hvT).trans_eq hT0')
  -- Combine via double-eigenvector identity and close by pure real arithmetic
  have hq_cast : (q : ℝ) = (q₁ : ℝ) + (q₂ : ℝ) := by exact_mod_cast hind.symm
  have hcomb :
      (2 * (q₂ : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam -
          ((q₁ : ℝ) ^ 2 + (q₁ : ℝ)) / (lam - (q : ℝ))) * xT * yT -
        (2 * (q₂ : ℝ) + ((q₂ : ℝ) ^ 2 + (q₂ : ℝ)) / (lam - (q : ℝ))) * xS * yS ≤
          (x ⬝ᵥ y) * (lam' - lam) * lam * lam' := by
    have hid := double_eigenvector_identity hST hcomp hcompG' hT0' heig heigG'
    have hmul : (x ⬝ᵥ y) * (lam' - lam) * lam * lam' =
        lam * lam' * ∑ u ∈ S, ∑ v ∈ G'.neighborFinsetIn S u, x u * y v -
        lam * lam' * ∑ u ∈ S, ∑ v ∈ G.neighborFinsetIn S u, x u * y v -
        lam * lam' * ∑ u ∈ T, ∑ v ∈ G.neighborFinsetIn T u, x u * y v := by
      have := congr_arg (fun z ↦ lam * lam' * z) hid
      linarith
    have hcoeff :
        (2 * (q₂ : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam -
            ((q₁ : ℝ) ^ 2 + (q₁ : ℝ)) / (lam - (q : ℝ))) * xT * yT =
        (2 * (q : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) / lam) * xT * yT -
        (2 * (q₁ : ℝ) + ((q₁ : ℝ) ^ 2 + (q₁ : ℝ)) / (lam - (q : ℝ))) * xT * yT := by
      rw [hq_cast]; ring
    linarith
  have hS_cast : (S.card : ℝ) = (n : ℝ) / 2 := by rw [hS, hn_half_cast]
  have hT_cast : (T.card : ℝ) = (n : ℝ) / 2 := by rw [hT, hn_half_cast]
  rw [hT_cast] at hyS_eq
  rw [hS_cast] at hyT_lo
  exact extremal_even_algebraic_contradiction
    (by exact_mod_cast hq_sq_le_n) (by exact_mod_cast hq2)
    (by exact_mod_cast hq1_pos) (by exact_mod_cast hq2_pos)
    hq_cast hhalf_lt_lam' hlam'_le hlam_lt hxS_pos hx_le hyT_pos hyV_pos hdot_pos
    hyS_eq hyT_lo hcomb

/-- Even-order single-part theorem: if `G` maximizes the adjacency spectral radius among graphs on
`V` with at most `q * (|V| / 2)` triangles, `q ≤ √|V| / 11`, and `(S, T)` is a balanced
complete-between bipartition of `V` with `|S| = |T| = |V| / 2` and `e(S) + e(T) = q`, then all
internal edges lie in a single part (`e(S) = 0 ∨ e(T) = 0`). -/
theorem extremal_even_one_part_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.triangleCount ≤ q * (Fintype.card V / 2) →
        G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {S T : Finset V} (hST : IsBipartition S T)
    (hS : S.card = Fintype.card V / 2) (hT : T.card = Fintype.card V / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card = q) :
    (G.induce (S : Set V)).edgeFinset.card = 0 ∨
      (G.induce (T : Set V)).edgeFinset.card = 0 := by
  by_contra hboth
  push Not at hboth
  have hq1_pos : 1 ≤ (G.induce (S : Set V)).edgeFinset.card := Nat.pos_of_ne_zero hboth.1
  have hq2_pos : 1 ≤ (G.induce (T : Set V)).edgeFinset.card := Nat.pos_of_ne_zero hboth.2
  have hq_ge2 : 2 ≤ q := by omega
  have hn_ge : 484 ≤ Fintype.card V := by
    have h1 : 11 * (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by linarith
    have h2 : (11 * (q : ℝ)) ^ 2 ≤ (Real.sqrt (Fintype.card V : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h2
    have h3 : ((121 * q ^ 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by push_cast; linarith
    have h4 : 121 * q ^ 2 ≤ Fintype.card V := by exact_mod_cast h3
    nlinarith
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hconn : G.Connected := connected_of_completeBetween hST hSne hTne hcomp
  obtain ⟨x, hx_pos, _, heig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  rcases le_total (∑ u ∈ S, x u) (∑ u ∈ T, x u) with hST_le | hTS_le
  · exact extremal_even_contradiction_aux G hqn hmax hST hS hT hcomp hind
      hq1_pos hq2_pos hx_pos heig hST_le
  · exact extremal_even_contradiction_aux G hqn hmax hST.symm hT hS
      (by rw [G.cutEdgeCount_comm, hcomp, mul_comm]) (by omega)
      hq2_pos hq1_pos hx_pos heig hTS_le

end ExtremalSplit

end Papers.arxiv_2408_01709
