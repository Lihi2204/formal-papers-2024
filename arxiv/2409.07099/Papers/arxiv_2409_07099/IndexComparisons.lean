/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Hasan Barzegar, "New
   boundes for Sombor index of Graphs", arXiv:2409.07099, https://arxiv.org/abs/2409.07099.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons Between the Sombor Index and AG, GA, and SDD Indices

Formalization of the index-comparison inequalities in *New Boundes for Sombor Index of Graphs*
by Maryam Mohammadi and Hasan Barzegar (`arXiv:2409.07099`), comparing the Sombor index
`SimpleGraph.somborIndex` with the arithmetic-geometric index
`SimpleGraph.degreeTopologicalIndex agWeight`, the geometric-arithmetic index
`SimpleGraph.geometricArithmeticIndex`, and the symmetric division deg index
`SimpleGraph.symmetricDivisionDegIndex`.

All results are proved under standard Lean axioms. For the claimed upper bound
$SO(G) \le \sqrt{2}(n - 1) GA(G)$, which is false even for connected graphs with $\delta \ge 2$,
we prove explicit counterexamples on $K_{1,6}$ and $K_{2,14}$, a universal refutation, and the
sharp repaired upper bound in terms of $\delta$ and $\Delta$.
-/

public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2409_07099

section Helpers

private lemma adj_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) :
    (0 : ℝ) < (G.degree u : ℝ) ∧ (0 : ℝ) < (G.degree v : ℝ) := by
  have hu : 0 < G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  have hv : 0 < G.degree v := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
  exact ⟨Nat.cast_pos.mpr hu, Nat.cast_pos.mpr hv⟩

private lemma adj_one_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) :
    (1 : ℝ) ≤ (G.degree u : ℝ) ∧ (1 : ℝ) ≤ (G.degree v : ℝ) := by
  have hu : 1 ≤ G.degree u :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩)
  have hv : 1 ≤ G.degree v :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hv⟩

private lemma maxDegree_le_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] :
    (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  have hle : G.maxDegree + 1 ≤ Fintype.card V := by omega
  have hcast : ((G.maxDegree + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
  push_cast at hcast
  linarith

private lemma somborWeight_of_le_ag_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sqrt 2 * x * agWeight x y ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt 2 * y * agWeight x y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsq : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  have hag : agWeight x y = (x + y) / (2 * Real.sqrt (x * y)) := agWeight_def x y
  constructor
  · rw [hag]
    have hnn1 : 0 ≤ Real.sqrt 2 * x * ((x + y) / (2 * Real.sqrt (x * y))) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by positivity
    rw [← sq_le_sq₀ hnn1 hnn2, Real.sq_sqrt (by positivity)]
    have hmul : (Real.sqrt 2 * x * ((x + y) / (2 * Real.sqrt (x * y)))) ^ 2 =
        x * (x + y) ^ 2 / (2 * y) := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      field_simp [hx.ne', hy.ne']
    rw [hmul, div_le_iff₀ (by positivity)]
    have hdiff : (x ^ 2 + y ^ 2) * (2 * y) - x * (x + y) ^ 2 =
        (y - x) * (2 * y ^ 2 + x * y + x ^ 2) := by ring
    have hnonneg : 0 ≤ (y - x) * (2 * y ^ 2 + x * y + x ^ 2) := by
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith
  · rw [hag]
    have hnn1 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by positivity
    have hnn2 : 0 ≤ Real.sqrt 2 * y * ((x + y) / (2 * Real.sqrt (x * y))) := by positivity
    rw [← sq_le_sq₀ hnn1 hnn2, Real.sq_sqrt (by positivity)]
    have hmul : (Real.sqrt 2 * y * ((x + y) / (2 * Real.sqrt (x * y)))) ^ 2 =
        y * (x + y) ^ 2 / (2 * x) := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      field_simp [hx.ne', hy.ne']
    rw [hmul, le_div_iff₀ (by positivity)]
    have hdiff : y * (x + y) ^ 2 - (x ^ 2 + y ^ 2) * (2 * x) =
        (y - x) * (y ^ 2 + x * y + 2 * x ^ 2) := by ring
    have hnonneg : 0 ≤ (y - x) * (y ^ 2 + x * y + 2 * x ^ 2) := by
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith

private lemma somborWeight_of_le_sdd_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Real.sqrt 2 / 2) * x * sddWeight x y ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sqrt (x ^ 2 + y ^ 2) ≤ (Real.sqrt 2 / 2) * y * sddWeight x y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsdd : sddWeight x y = (x ^ 2 + y ^ 2) / (x * y) := sddWeight_def x y
  constructor
  · rw [hsdd]
    have hnn1 : 0 ≤ Real.sqrt 2 / 2 * x * ((x ^ 2 + y ^ 2) / (x * y)) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by positivity
    rw [← sq_le_sq₀ hnn1 hnn2, Real.sq_sqrt (by positivity)]
    have hmul : (Real.sqrt 2 / 2 * x * ((x ^ 2 + y ^ 2) / (x * y))) ^ 2 =
        (x ^ 2 + y ^ 2) ^ 2 / (2 * y ^ 2) := by
      rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hx.ne', hy.ne']
    rw [hmul, div_le_iff₀ (by positivity)]
    have hdiff : (x ^ 2 + y ^ 2) * (2 * y ^ 2) - (x ^ 2 + y ^ 2) ^ 2 =
        (x ^ 2 + y ^ 2) * (y - x) * (y + x) := by ring
    have hnonneg : 0 ≤ (x ^ 2 + y ^ 2) * (y - x) * (y + x) := by
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith
  · rw [hsdd]
    have hnn1 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by positivity
    have hnn2 : 0 ≤ Real.sqrt 2 / 2 * y * ((x ^ 2 + y ^ 2) / (x * y)) := by positivity
    rw [← sq_le_sq₀ hnn1 hnn2, Real.sq_sqrt (by positivity)]
    have hmul : (Real.sqrt 2 / 2 * y * ((x ^ 2 + y ^ 2) / (x * y))) ^ 2 =
        (x ^ 2 + y ^ 2) ^ 2 / (2 * x ^ 2) := by
      rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hx.ne', hy.ne']
    rw [hmul, le_div_iff₀ (by positivity)]
    have hdiff : (x ^ 2 + y ^ 2) ^ 2 - (x ^ 2 + y ^ 2) * (2 * x ^ 2) =
        (x ^ 2 + y ^ 2) * (y - x) * (y + x) := by ring
    have hnonneg : 0 ≤ (x ^ 2 + y ^ 2) * (y - x) * (y + x) := by
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith

private noncomputable def gaSomborRatioSq (x y : ℝ) : ℝ :=
  (x + y) ^ 2 * (x ^ 2 + y ^ 2) / (4 * x * y)

private lemma gaSomborRatioSq_le_right {x y Δ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyΔ : y ≤ Δ) :
    gaSomborRatioSq x y ≤ gaSomborRatioSq x Δ := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hΔ : 0 < Δ := lt_of_lt_of_le hy hyΔ
  dsimp only [gaSomborRatioSq]
  have hdiff :
      (x + Δ) ^ 2 * (x ^ 2 + Δ ^ 2) / (4 * x * Δ) -
        (x + y) ^ 2 * (x ^ 2 + y ^ 2) / (4 * x * y) =
      (Δ - y) *
        (x ^ 2 * (y * Δ - x ^ 2) + x ^ 2 * y * Δ + 2 * x * y * Δ * (Δ + y) +
          y * Δ * (Δ ^ 2 + Δ * y + y ^ 2)) / (4 * x * y * Δ) := by
    field_simp [hx.ne', hy.ne', hΔ.ne']
    ring
  have h1 : 0 ≤ Δ - y := sub_nonneg.mpr hyΔ
  have h2 : 0 ≤ y * Δ - x ^ 2 := by nlinarith
  have hnn :
      0 ≤ (Δ - y) *
        (x ^ 2 * (y * Δ - x ^ 2) + x ^ 2 * y * Δ + 2 * x * y * Δ * (Δ + y) +
          y * Δ * (Δ ^ 2 + Δ * y + y ^ 2)) / (4 * x * y * Δ) := by
    positivity
  linarith

private lemma gaSomborRatioSq_le_max_endpoints {δ x Δ : ℝ} (hδ : 0 < δ) (hδx : δ ≤ x)
    (hxΔ : x ≤ Δ) :
    gaSomborRatioSq x Δ ≤ max (gaSomborRatioSq Δ Δ) (gaSomborRatioSq δ Δ) := by
  have hx : 0 < x := lt_of_lt_of_le hδ hδx
  have hΔ : 0 < Δ := lt_of_lt_of_le hx hxΔ
  rcases eq_or_lt_of_le (le_trans hδx hxΔ) with rfl | hδΔ
  · have hx' : x = δ := le_antisymm hxΔ hδx
    subst hx'
    exact le_max_left _ _
  · have hcomb :
        (Δ - x) * gaSomborRatioSq δ Δ + (x - δ) * gaSomborRatioSq Δ Δ -
          (Δ - δ) * gaSomborRatioSq x Δ =
        (x - δ) * (Δ - x) * (Δ - δ) *
          (δ * x * (x + δ + 3 * Δ) + Δ ^ 3) / (4 * δ * x * Δ) := by
      dsimp only [gaSomborRatioSq]
      field_simp [hδ.ne', hx.ne', hΔ.ne']
      ring
    have h1 : 0 ≤ x - δ := sub_nonneg.mpr hδx
    have h2 : 0 ≤ Δ - x := sub_nonneg.mpr hxΔ
    have h3 : 0 < Δ - δ := sub_pos.mpr hδΔ
    have hnn :
        0 ≤ (x - δ) * (Δ - x) * (Δ - δ) *
          (δ * x * (x + δ + 3 * Δ) + Δ ^ 3) / (4 * δ * x * Δ) := by
      positivity
    set M := max (gaSomborRatioSq Δ Δ) (gaSomborRatioSq δ Δ)
    have hle1 : gaSomborRatioSq δ Δ ≤ M := le_max_right _ _
    have hle2 : gaSomborRatioSq Δ Δ ≤ M := le_max_left _ _
    have hmul : (Δ - δ) * gaSomborRatioSq x Δ ≤ (Δ - δ) * M := by nlinarith
    exact le_of_mul_le_mul_left hmul h3

private lemma somborWeight_le_max_mul_gaWeight {δ Δ x y : ℝ} (hδ : 0 < δ) (hδx : δ ≤ x)
    (hxΔ : x ≤ Δ) (hδy : δ ≤ y) (hyΔ : y ≤ Δ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤
      max (Real.sqrt 2 * Δ)
        ((δ + Δ) * Real.sqrt (δ ^ 2 + Δ ^ 2) / (2 * Real.sqrt (δ * Δ))) * gaWeight x y := by
  have hx : 0 < x := lt_of_lt_of_le hδ hδx
  have hy : 0 < y := lt_of_lt_of_le hδ hδy
  have hΔ : 0 < Δ := lt_of_lt_of_le hx hxΔ
  have hratio : gaSomborRatioSq x y ≤ max (gaSomborRatioSq Δ Δ) (gaSomborRatioSq δ Δ) := by
    rcases le_total x y with hxy | hyx
    · exact (gaSomborRatioSq_le_right hx hxy hyΔ).trans
        (gaSomborRatioSq_le_max_endpoints hδ hδx hxΔ)
    · have hcomm : gaSomborRatioSq x y = gaSomborRatioSq y x := by
        dsimp only [gaSomborRatioSq]
        ring
      rw [hcomm]
      exact (gaSomborRatioSq_le_right hy hyx hxΔ).trans
        (gaSomborRatioSq_le_max_endpoints hδ hδy hyΔ)
  set A : ℝ := Real.sqrt 2 * Δ
  set B : ℝ := (δ + Δ) * Real.sqrt (δ ^ 2 + Δ ^ 2) / (2 * Real.sqrt (δ * Δ))
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hA_sq : A ^ 2 = gaSomborRatioSq Δ Δ := by
    dsimp only [A, gaSomborRatioSq]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hΔ.ne']
    ring
  have hB_sq : B ^ 2 = gaSomborRatioSq δ Δ := by
    dsimp only [B, gaSomborRatioSq]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hδ.ne', hΔ.ne']
    ring
  have hC_sq : (max A B) ^ 2 = max (gaSomborRatioSq Δ Δ) (gaSomborRatioSq δ Δ) := by
    rw [← hA_sq, ← hB_sq]
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB, max_eq_right (pow_le_pow_left₀ hA_nonneg hAB 2)]
    · rw [max_eq_left hBA, max_eq_left (pow_le_pow_left₀ hB_nonneg hBA 2)]
  have hga_pos : 0 < gaWeight x y := gaWeight_pos hx hy
  have hsq_lhs : (Real.sqrt (x ^ 2 + y ^ 2) / gaWeight x y) ^ 2 = gaSomborRatioSq x y := by
    rw [gaWeight_def, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    dsimp only [gaSomborRatioSq]
    field_simp [hx.ne', hy.ne', (add_pos hx hy).ne']
    ring
  have hdiv_le : Real.sqrt (x ^ 2 + y ^ 2) / gaWeight x y ≤ max A B := by
    rw [← sq_le_sq₀ (by positivity) (le_max_of_le_left hA_nonneg), hsq_lhs, hC_sq]
    exact hratio
  exact (div_le_iff₀ hga_pos).mp hdiv_le

private lemma somborIndex_eq_of_isSemiregularBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (h : G.IsSemiregularBipartite r s) :
    G.somborIndex = (#G.edgeFinset : ℝ) * Real.sqrt ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) := by
  rw [G.somborIndex_def]
  exact h.edgeDegreeSum_eq _ (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])

private lemma completeBipartiteGraph_ga_sombor (p q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj] :
    (completeBipartiteGraph (Fin p) (Fin q)).geometricArithmeticIndex =
      ((p * q : ℕ) : ℝ) * (2 * Real.sqrt ((q : ℝ) * (p : ℝ)) / ((q : ℝ) + (p : ℝ))) ∧
    (completeBipartiteGraph (Fin p) (Fin q)).somborIndex =
      ((p * q : ℕ) : ℝ) * Real.sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
  have hsemi : (completeBipartiteGraph (Fin p) (Fin q)).IsSemiregularBipartite q p := by
    simpa only [Fintype.card_fin] using
      completeBipartiteGraph_isSemiregularBipartite (V := Fin p) (W := Fin q)
  have hE : (#(completeBipartiteGraph (Fin p) (Fin q)).edgeFinset : ℝ) = ((p * q : ℕ) : ℝ) := by
    have hc : #(completeBipartiteGraph (Fin p) (Fin q)).edgeFinset = p * q := by
      simpa only [Fintype.card_fin] using
        card_edgeFinset_completeBipartiteGraph (V := Fin p) (W := Fin q)
    exact_mod_cast hc
  constructor
  · rw [hsemi.geometricArithmeticIndex_eq, hE]
  · rw [somborIndex_eq_of_isSemiregularBipartite hsemi, hE]

private lemma completeBipartiteGraph_connected {V W : Type*} [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine ⟨fun x y ↦ ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl u' =>
      have h1 : (completeBipartiteGraph V W).Adj (Sum.inl u) (Sum.inr w₀) := Or.inl ⟨rfl, rfl⟩
      have h2 : (completeBipartiteGraph V W).Adj (Sum.inr w₀) (Sum.inl u') := Or.inr ⟨rfl, rfl⟩
      exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    | inr w =>
      exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  | inr w =>
    cases y with
    | inl u =>
      exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    | inr w' =>
      have h1 : (completeBipartiteGraph V W).Adj (Sum.inr w) (Sum.inl v₀) := Or.inr ⟨rfl, rfl⟩
      have h2 : (completeBipartiteGraph V W).Adj (Sum.inl v₀) (Sum.inr w') := Or.inl ⟨rfl, rfl⟩
      exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)

end Helpers

/-! ### Section 8: Arithmetic-geometric, geometric-arithmetic, and Sombor indices -/

section Section8

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The arithmetic-geometric index expressed as edge sums of square-root degree ratios and
arithmetic-to-geometric degree ratios. -/
theorem agIndex_eq_sum_sqrt_div :
    G.degreeTopologicalIndex agWeight =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) *
          (Real.sqrt ((G.degree u : ℝ) / (G.degree v : ℝ)) +
            Real.sqrt ((G.degree v : ℝ) / (G.degree u : ℝ))),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e ∧
    G.degreeTopologicalIndex agWeight =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) *
          (((G.degree u : ℝ) + (G.degree v : ℝ)) /
            Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))),
          fun u v ↦ by
            dsimp only
            rw [add_comm (G.degree u : ℝ), mul_comm (G.degree u : ℝ)]⟩ e := by
  have hbase : G.degreeTopologicalIndex agWeight =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ agWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ agWeight_comm _ _⟩ e := by
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm,
      G.edgeDegreeSum_def, G.edgeWeightSum_def]
  constructor
  · rw [hbase]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have ⟨hu, hv⟩ := adj_degree_pos (G.mem_edgeFinset.mp he)
      rw [agWeight_def, Real.sqrt_div hu.le, Real.sqrt_div hv.le, Real.sqrt_mul hu.le]
      have hsu : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      field_simp [hsu, hsv]
      rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  · rw [hbase]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      rw [agWeight_def]
      ring

/-- The geometric-arithmetic index expressed as a sum over the edges of `G`. -/
theorem geometricArithmeticIndex_eq_sum :
    G.geometricArithmeticIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ 2 * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) /
          ((G.degree u : ℝ) + (G.degree v : ℝ)),
          fun u v ↦ by
            dsimp only
            rw [mul_comm (G.degree u : ℝ), add_comm (G.degree u : ℝ)]⟩ e := by
  rw [G.geometricArithmeticIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, gaWeight_def]

/-- The geometric-arithmetic index is bounded above by the arithmetic-geometric index. -/
theorem geometricArithmeticIndex_le_agIndex :
    G.geometricArithmeticIndex ≤ G.degreeTopologicalIndex agWeight := by
  have hcard : (#G.edgeFinset : ℝ) ≤ G.degreeTopologicalIndex agWeight := by
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm]
    simpa only [mul_one] using G.card_mul_le_edgeDegreeSum
      (w := fun x y ↦ agWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ agWeight_comm _ _) (c := 1)
      (fun u v hadj ↦ by
        have ⟨hu, hv⟩ := adj_degree_pos hadj
        exact one_le_agWeight hu hv)
  exact G.geometricArithmeticIndex_le_card_edgeFinset.trans hcard

/-- The arithmetic-geometric index is bounded above by the Sombor index. -/
theorem agIndex_le_somborIndex : G.degreeTopologicalIndex agWeight ≤ G.somborIndex := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm, G.somborIndex_def]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
  have ⟨hu, hv⟩ := adj_one_le_degree hadj
  set x : ℝ := (G.degree u : ℝ)
  set y : ℝ := (G.degree v : ℝ)
  have hxy1 : (1 : ℝ) ≤ Real.sqrt (x * y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hstep1 : (x + y) / (2 * Real.sqrt (x * y)) ≤ (x + y) / 2 := by
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hstep2 : (x + y) / 2 ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity), div_pow]
    nlinarith [sq_nonneg (x - y)]
  rw [agWeight_def]
  exact hstep1.trans hstep2

/-- Sharp minimum- and maximum-degree comparison between the Sombor index and the
arithmetic-geometric index. -/
theorem theorem_8_2_maxDegree :
    Real.sqrt 2 * (G.minDegree : ℝ) * G.degreeTopologicalIndex agWeight ≤ G.somborIndex ∧
      G.somborIndex ≤ Real.sqrt 2 * (G.maxDegree : ℝ) * G.degreeTopologicalIndex agWeight := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm, G.somborIndex_def]
  constructor
  · rw [← G.edgeDegreeSum_mul_left (Real.sqrt 2 * (G.minDegree : ℝ))]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
    have ⟨hu, hv⟩ := adj_degree_pos hadj
    have hδu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast G.minDegree_le_degree u
    have hδv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast G.minDegree_le_degree v
    rcases le_total (G.degree u : ℝ) (G.degree v : ℝ) with huv | hvu
    · calc Real.sqrt 2 * (G.minDegree : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ)
          ≤ Real.sqrt 2 * (G.degree u : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hag : 0 ≤ agWeight (G.degree u : ℝ) (G.degree v : ℝ) := (agWeight_pos hu hv).le
            gcongr
        _ ≤ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) :=
            (somborWeight_of_le_ag_bounds hu huv).1
    · calc Real.sqrt 2 * (G.minDegree : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ)
          = Real.sqrt 2 * (G.minDegree : ℝ) * agWeight (G.degree v : ℝ) (G.degree u : ℝ) := by
            rw [agWeight_comm]
        _ ≤ Real.sqrt 2 * (G.degree v : ℝ) * agWeight (G.degree v : ℝ) (G.degree u : ℝ) := by
            have hag : 0 ≤ agWeight (G.degree v : ℝ) (G.degree u : ℝ) := (agWeight_pos hv hu).le
            gcongr
        _ ≤ Real.sqrt ((G.degree v : ℝ) ^ 2 + (G.degree u : ℝ) ^ 2) :=
            (somborWeight_of_le_ag_bounds hv hvu).1
        _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by rw [add_comm]
  · rw [← G.edgeDegreeSum_mul_left (Real.sqrt 2 * (G.maxDegree : ℝ))]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
    have ⟨hu, hv⟩ := adj_degree_pos hadj
    have huΔ : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree u
    have hvΔ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
    rcases le_total (G.degree u : ℝ) (G.degree v : ℝ) with huv | hvu
    · calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
          ≤ Real.sqrt 2 * (G.degree v : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
            (somborWeight_of_le_ag_bounds hu huv).2
        _ ≤ Real.sqrt 2 * (G.maxDegree : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hag : 0 ≤ agWeight (G.degree u : ℝ) (G.degree v : ℝ) := (agWeight_pos hu hv).le
            gcongr
    · calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
          = Real.sqrt ((G.degree v : ℝ) ^ 2 + (G.degree u : ℝ) ^ 2) := by rw [add_comm]
        _ ≤ Real.sqrt 2 * (G.degree u : ℝ) * agWeight (G.degree v : ℝ) (G.degree u : ℝ) :=
            (somborWeight_of_le_ag_bounds hv hvu).2
        _ = Real.sqrt 2 * (G.degree u : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            rw [agWeight_comm]
        _ ≤ Real.sqrt 2 * (G.maxDegree : ℝ) * agWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hag : 0 ≤ agWeight (G.degree u : ℝ) (G.degree v : ℝ) := (agWeight_pos hu hv).le
            gcongr

/-- Two-sided comparison between the Sombor index and the arithmetic-geometric index in terms
of the minimum degree and the vertex count. -/
theorem theorem_8_2 :
    Real.sqrt 2 * (G.minDegree : ℝ) * G.degreeTopologicalIndex agWeight ≤ G.somborIndex ∧
      G.somborIndex ≤
        Real.sqrt 2 * ((Fintype.card V : ℝ) - 1) * G.degreeTopologicalIndex agWeight := by
  refine ⟨(theorem_8_2_maxDegree G).1, ?_⟩
  by_cases hV : Nonempty V
  · have hΔ : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := maxDegree_le_card_sub_one
    have hag : 0 ≤ G.degreeTopologicalIndex agWeight :=
      G.geometricArithmeticIndex_nonneg.trans (geometricArithmeticIndex_le_agIndex G)
    exact (theorem_8_2_maxDegree G).2.trans (by gcongr)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hso : G.somborIndex = 0 := by
      rw [G.somborIndex_def]
      exact G.edgeDegreeSum_eq_zero_of_subsingleton _ _
    have hag : G.degreeTopologicalIndex agWeight = 0 := by
      rw [G.degreeTopologicalIndex_eq_edgeDegreeSum agWeight agWeight_comm]
      exact G.edgeDegreeSum_eq_zero_of_subsingleton _ _
    rw [hso, hag, mul_zero]

/-- On any finite graph with at least one edge, the geometric-arithmetic index is strictly less
than the Sombor index. -/
theorem theorem_8_3 (hne : G.edgeFinset.Nonempty) :
    G.geometricArithmeticIndex < G.somborIndex := by
  have h1 : G.geometricArithmeticIndex ≤ (#G.edgeFinset : ℝ) :=
    G.geometricArithmeticIndex_le_card_edgeFinset
  have h2 : (#G.edgeFinset : ℝ) * Real.sqrt 2 ≤ G.somborIndex := by
    rw [G.somborIndex_def]
    refine G.card_mul_le_edgeDegreeSum _ fun u v hadj ↦ ?_
    have ⟨hu, hv⟩ := adj_one_le_degree hadj
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Lower bound comparing the Sombor index with the geometric-arithmetic index via the minimum
degree. -/
theorem theorem_8_4_left :
    Real.sqrt 2 * (G.minDegree : ℝ) * G.geometricArithmeticIndex ≤ G.somborIndex := by
  calc Real.sqrt 2 * (G.minDegree : ℝ) * G.geometricArithmeticIndex
      ≤ Real.sqrt 2 * (G.minDegree : ℝ) * G.degreeTopologicalIndex agWeight := by
        have hle := geometricArithmeticIndex_le_agIndex G
        gcongr
    _ ≤ G.somborIndex := (theorem_8_2_maxDegree G).1

/-- Counterexample on $K_{1,6}$ showing that $SO(G) \le \sqrt{2}(n - 1) GA(G)$ fails in
general. -/
theorem theorem_8_4_right_refuted_K1_6
    (h : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 6)).Adj) :
    let _ := h
    Real.sqrt 2 * ((Fintype.card (Fin 1 ⊕ Fin 6) : ℝ) - 1) *
        (completeBipartiteGraph (Fin 1) (Fin 6)).geometricArithmeticIndex <
      (completeBipartiteGraph (Fin 1) (Fin 6)).somborIndex := by
  intro _
  have ⟨hGA, hSO⟩ := completeBipartiteGraph_ga_sombor 1 6
  have hcard : (Fintype.card (Fin 1 ⊕ Fin 6) : ℝ) = 7 := by norm_num
  rw [hcard, hGA, hSO]
  push_cast
  have hGA' : (6 : ℝ) * (2 * Real.sqrt (6 * 1) / (6 + 1)) = 12 * Real.sqrt 6 / 7 := by
    norm_num; ring
  have hSO' : (6 : ℝ) * Real.sqrt (6 ^ 2 + 1 ^ 2) = 6 * Real.sqrt 37 := by norm_num
  rw [hGA', hSO']
  have hnn : 0 ≤ Real.sqrt 2 * ((7 : ℝ) - 1) * (12 * Real.sqrt 6 / 7) := by positivity
  rw [← sq_lt_sq₀ hnn (by positivity)]
  rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Counterexample on $K_{2,14}$ showing that $SO(G) \le \sqrt{2}(n - 1) GA(G)$ fails even for
connected graphs with minimum degree at least $2$. -/
theorem theorem_8_4_right_refuted_K2_14
    (h : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 14)).Adj) :
    let _ := h
    (completeBipartiteGraph (Fin 2) (Fin 14)).Connected ∧
      2 ≤ (completeBipartiteGraph (Fin 2) (Fin 14)).minDegree ∧
      Real.sqrt 2 * ((Fintype.card (Fin 2 ⊕ Fin 14) : ℝ) - 1) *
          (completeBipartiteGraph (Fin 2) (Fin 14)).geometricArithmeticIndex <
        (completeBipartiteGraph (Fin 2) (Fin 14)).somborIndex := by
  intro _
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 14)).Connected :=
    completeBipartiteGraph_connected
  have hmin : 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 14)).minDegree := by
    obtain ⟨v, hv⟩ := (completeBipartiteGraph (Fin 2) (Fin 14)).exists_minimal_degree_vertex
    rw [hv]
    cases v with
    | inl u =>
      have hdeg := degree_completeBipartiteGraph_inl (V := Fin 2) (W := Fin 14) u
      rw [Fintype.card_fin] at hdeg
      omega
    | inr w =>
      have hdeg := degree_completeBipartiteGraph_inr (V := Fin 2) (W := Fin 14) w
      rw [Fintype.card_fin] at hdeg
      omega
  refine ⟨hconn, hmin, ?_⟩
  have ⟨hGA, hSO⟩ := completeBipartiteGraph_ga_sombor 2 14
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 14) : ℝ) = 16 := by norm_num
  rw [hcard, hGA, hSO]
  push_cast
  have hGA' : (28 : ℝ) * (2 * Real.sqrt (14 * 2) / (14 + 2)) = 7 * Real.sqrt 28 / 2 := by
    norm_num
    ring
  have hSO' : (28 : ℝ) * Real.sqrt (14 ^ 2 + 2 ^ 2) = 28 * Real.sqrt 200 := by norm_num
  rw [hGA', hSO']
  have hnn : 0 ≤ Real.sqrt 2 * ((16 : ℝ) - 1) * (7 * Real.sqrt 28 / 2) := by positivity
  rw [← sq_lt_sq₀ hnn (by positivity)]
  rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Universal refutation of the upper bound $SO(G) \le \sqrt{2}(n - 1) GA(G)$ on connected
finite graphs with minimum degree at least $2$. -/
theorem not_theorem_8_4_right :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 2 ≤ G.minDegree →
      G.somborIndex ≤ Real.sqrt 2 * ((n : ℝ) - 1) * G.geometricArithmeticIndex) := by
  classical
  intro hall
  let e : Fin 2 ⊕ Fin 14 ≃ Fin 16 :=
    (Fintype.equivFin (Fin 2 ⊕ Fin 14)).trans (finCongr (by simp))
  let K := completeBipartiteGraph (Fin 2) (Fin 14)
  let H : SimpleGraph (Fin 16) := K.comap e.symm
  let iso : K ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [H] }
  have ⟨hconnK, hminK, hltK⟩ := theorem_8_4_right_refuted_K2_14 (Classical.decRel _)
  have hconnH : H.Connected := iso.connected_iff.mp hconnK
  have hminH : 2 ≤ H.minDegree := by
    obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    rw [hv]
    have hdeg : K.degree (iso.symm v) = H.degree v := by simp
    rw [← hdeg]
    exact hminK.trans (K.minDegree_le_degree (iso.symm v))
  have hSO : K.somborIndex = H.somborIndex := iso.somborIndex_eq
  have hGA : K.geometricArithmeticIndex = H.geometricArithmeticIndex :=
    iso.geometricArithmeticIndex_eq
  have hle := hall 16 H hconnH hminH
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 14) : ℝ) = (16 : ℝ) := by norm_num
  rw [hcard, hSO, hGA] at hltK
  exact not_le_of_gt hltK hle

/-- Sharp repaired upper bound comparing the Sombor index with the geometric-arithmetic index
for any finite graph of positive minimum degree. -/
theorem theorem_8_4_right_repaired (hδ : 0 < G.minDegree) :
    G.somborIndex ≤
      max (Real.sqrt 2 * (G.maxDegree : ℝ))
        (((G.minDegree : ℝ) + (G.maxDegree : ℝ)) *
          Real.sqrt ((G.minDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) ^ 2) /
          (2 * Real.sqrt ((G.minDegree : ℝ) * (G.maxDegree : ℝ)))) *
        G.geometricArithmeticIndex := by
  set C : ℝ :=
    max (Real.sqrt 2 * (G.maxDegree : ℝ))
      (((G.minDegree : ℝ) + (G.maxDegree : ℝ)) *
        Real.sqrt ((G.minDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) ^ 2) /
        (2 * Real.sqrt ((G.minDegree : ℝ) * (G.maxDegree : ℝ))))
  rw [G.somborIndex_def, G.geometricArithmeticIndex_def, ← G.edgeDegreeSum_mul_left C]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
  have hδ' : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  have hδu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast G.minDegree_le_degree u
  have huΔ : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree u
  have hδv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast G.minDegree_le_degree v
  have hvΔ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
  exact somborWeight_le_max_mul_gaWeight hδ' hδu huΔ hδv hvΔ

end Section8

/-! ### Section 9: Symmetric division deg index and Sombor index -/

section Section9

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The symmetric division deg index expressed as edge sums of reciprocal degree ratios and
sum-of-squares-over-product ratios. -/
theorem symmetricDivisionDegIndex_eq_sum_div_add_div :
    G.symmetricDivisionDegIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) / (G.degree v : ℝ) +
          (G.degree v : ℝ) / (G.degree u : ℝ),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e ∧
    G.symmetricDivisionDegIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
          ((G.degree u : ℝ) * (G.degree v : ℝ)),
          fun _ _ ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e := by
  have hbase : G.symmetricDivisionDegIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ sddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ sddWeight_comm _ _⟩ e := by
    rw [G.symmetricDivisionDegIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  constructor
  · rw [hbase]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have ⟨hu, hv⟩ := adj_degree_pos (G.mem_edgeFinset.mp he)
      exact sddWeight_eq_div_add_div hu.ne' hv.ne'
  · rw [hbase]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, sddWeight_def]

/-- Sharp minimum- and maximum-degree comparison between the Sombor index and the symmetric
division deg index. -/
theorem theorem_9_2_maxDegree :
    (Real.sqrt 2 / 2) * (G.minDegree : ℝ) * G.symmetricDivisionDegIndex ≤ G.somborIndex ∧
      G.somborIndex ≤ (Real.sqrt 2 / 2) * (G.maxDegree : ℝ) * G.symmetricDivisionDegIndex := by
  rw [G.symmetricDivisionDegIndex_def, G.somborIndex_def]
  constructor
  · rw [← G.edgeDegreeSum_mul_left ((Real.sqrt 2 / 2) * (G.minDegree : ℝ))]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
    have ⟨hu, hv⟩ := adj_degree_pos hadj
    have hδu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast G.minDegree_le_degree u
    have hδv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast G.minDegree_le_degree v
    rcases le_total (G.degree u : ℝ) (G.degree v : ℝ) with huv | hvu
    · calc (Real.sqrt 2 / 2) * (G.minDegree : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ)
          ≤ (Real.sqrt 2 / 2) * (G.degree u : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hsdd : 0 ≤ sddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
              (sddWeight_pos hu hv).le
            gcongr
        _ ≤ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) :=
            (somborWeight_of_le_sdd_bounds hu huv).1
    · calc (Real.sqrt 2 / 2) * (G.minDegree : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ)
          = (Real.sqrt 2 / 2) * (G.minDegree : ℝ) *
            sddWeight (G.degree v : ℝ) (G.degree u : ℝ) := by
            rw [sddWeight_comm]
        _ ≤ (Real.sqrt 2 / 2) * (G.degree v : ℝ) *
            sddWeight (G.degree v : ℝ) (G.degree u : ℝ) := by
            have hsdd : 0 ≤ sddWeight (G.degree v : ℝ) (G.degree u : ℝ) :=
              (sddWeight_pos hv hu).le
            gcongr
        _ ≤ Real.sqrt ((G.degree v : ℝ) ^ 2 + (G.degree u : ℝ) ^ 2) :=
            (somborWeight_of_le_sdd_bounds hv hvu).1
        _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by rw [add_comm]
  · rw [← G.edgeDegreeSum_mul_left ((Real.sqrt 2 / 2) * (G.maxDegree : ℝ))]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v hadj ↦ ?_
    have ⟨hu, hv⟩ := adj_degree_pos hadj
    have huΔ : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree u
    have hvΔ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
    rcases le_total (G.degree u : ℝ) (G.degree v : ℝ) with huv | hvu
    · calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
          ≤ (Real.sqrt 2 / 2) * (G.degree v : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
            (somborWeight_of_le_sdd_bounds hu huv).2
        _ ≤ (Real.sqrt 2 / 2) * (G.maxDegree : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hsdd : 0 ≤ sddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
              (sddWeight_pos hu hv).le
            gcongr
    · calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
          = Real.sqrt ((G.degree v : ℝ) ^ 2 + (G.degree u : ℝ) ^ 2) := by rw [add_comm]
        _ ≤ (Real.sqrt 2 / 2) * (G.degree u : ℝ) *
            sddWeight (G.degree v : ℝ) (G.degree u : ℝ) :=
            (somborWeight_of_le_sdd_bounds hv hvu).2
        _ = (Real.sqrt 2 / 2) * (G.degree u : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            rw [sddWeight_comm]
        _ ≤ (Real.sqrt 2 / 2) * (G.maxDegree : ℝ) *
            sddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
            have hsdd : 0 ≤ sddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
              (sddWeight_pos hu hv).le
            gcongr

/-- Two-sided comparison between the Sombor index and the symmetric division deg index in terms
of the minimum degree and the vertex count. -/
theorem theorem_9_2 :
    (Real.sqrt 2 / 2) * (G.minDegree : ℝ) * G.symmetricDivisionDegIndex ≤ G.somborIndex ∧
      G.somborIndex ≤
        (Real.sqrt 2 / 2) * ((Fintype.card V : ℝ) - 1) * G.symmetricDivisionDegIndex := by
  refine ⟨(theorem_9_2_maxDegree G).1, ?_⟩
  by_cases hV : Nonempty V
  · have hΔ : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := maxDegree_le_card_sub_one
    have hsdd : 0 ≤ G.symmetricDivisionDegIndex := G.symmetricDivisionDegIndex_nonneg
    exact (theorem_9_2_maxDegree G).2.trans (by gcongr)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hso : G.somborIndex = 0 := by
      rw [G.somborIndex_def]
      exact G.edgeDegreeSum_eq_zero_of_subsingleton _ _
    have hsdd : G.symmetricDivisionDegIndex = 0 := by
      rw [G.symmetricDivisionDegIndex_def]
      exact G.edgeDegreeSum_eq_zero_of_subsingleton _ _
    rw [hso, hsdd, mul_zero]

end Section9

end Papers.arxiv_2409_07099

end
