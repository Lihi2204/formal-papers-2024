module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Bipartite Neighborhood Concentration and Vertex-Type Changing Lemmas

This module formalizes the bipartite neighborhood count `bipartiteNeighborCount`, exact
non-adjacent edge-product and exponential upper bounds, mutual independence and exact Bernoulli
laws under `SimpleGraph.inhomogeneousRandomMeasure`, exact expectation and variance,
non-asymptotic Chebyshev and multiplicative Chernoff tail bounds, and the asymptotic vertex-type
expansion lemmas `lemma_changing_vertex_type` (`n ^ (2 / 3)`) and `lemma_changing_vertex_type_2`
(`n`).

## Main declarations

* `bipartiteNeighborCount`, `inhomogeneousRandomMeasure_real_no_edge_between`,
  `inhomogeneousRandomMeasure_real_no_edge_between_le_exp`,
  `integral_bipartiteNeighborCount_inhomogeneousRandomMeasure`,
  `variance_bipartiteNeighborCount_inhomogeneousRandomMeasure`,
  `measureReal_abs_sub_bipartiteNeighborCount_ge_le`,
  `measureReal_bipartiteNeighborCount_le_one_sub_mul_le_exp`,
  `measureReal_bipartiteNeighborCount_ge_one_add_mul_le_exp_div_three`,
  `lemma_changing_vertex_type`, `lemma_changing_vertex_type_2`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* Lemma `\label{lemma: changing vertex type}`: `bipartiteNeighborCount`,
  `lemma_changing_vertex_type`.
* Lemma `\label{lemma: changing vertex type 2}`: `lemma_changing_vertex_type_2`.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

private lemma neg_sub_two_sq_le_log_one_sub {p : ℝ} (hp1 : p ≤ 1 / 2) :
    -p - 2 * p ^ 2 ≤ Real.log (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - p)⁻¹ - 1 = p + p ^ 2 / (1 - p) := by field_simp [h1p.ne']; ring
  have hle : p ^ 2 / (1 - p) ≤ 2 * p ^ 2 := by rw [div_le_iff₀ h1p]; nlinarith [sq_nonneg p]
  linarith

private lemma exp_le_one_add_add_sq_div_two_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    Real.exp w ≤ 1 + w + w ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have hmono : AntitoneOn f (Set.Iic (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (((continuous_const.add continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
        Real.continuous_exp |>.continuousOn)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Iic] at ht; rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp t]
  have hle := hmono (Set.mem_Iic.mpr hw) (Set.mem_Iic.mpr le_rfl) hw
  dsimp only [f] at hle; norm_num at hle; linarith

private lemma one_sub_pow_le_exp_neg_mul {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ Real.exp (-(k : ℝ) * p) := by
  calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) k
    _ = Real.exp (-(k : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma one_sub_mul_le_one_sub_pow {p : ℝ} (_hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) k

section ChangingVertexType

/-- Number of vertices `y ∈ W_s` adjacent in `G` to at least one vertex `x ∈ V_s`. -/
noncomputable def bipartiteNeighborCount {V : Type*} (V_s W_s : Finset V)
    (G : SimpleGraph V) : ℕ :=
  @Finset.card V (@Finset.filter V (fun y ↦ ∃ x ∈ V_s, G.Adj x y) (Classical.decPred _) W_s)

/-- Definitional unfolding of `bipartiteNeighborCount`. -/
theorem bipartiteNeighborCount_def {V : Type*} (V_s W_s : Finset V) (G : SimpleGraph V) :
    bipartiteNeighborCount V_s W_s G =
      @Finset.card V (@Finset.filter V (fun y ↦ ∃ x ∈ V_s, G.Adj x y)
        (Classical.decPred _) W_s) := rfl

private noncomputable def edgeStar {V : Type*} (V_s : Finset V) (y : V) : Finset (Sym2 V) :=
  @Finset.image V (Sym2 V) (Classical.decEq _) (fun x ↦ s(x, y)) V_s

private lemma mem_edgeStar_iff {V : Type*} {V_s : Finset V} {y : V} {e : Sym2 V} :
    e ∈ edgeStar V_s y ↔ ∃ x ∈ V_s, s(x, y) = e :=
  @Finset.mem_image V (Sym2 V) (Classical.decEq _) (fun x ↦ s(x, y)) V_s e

private lemma not_isDiag_of_mem_edgeStar {V : Type*} {V_s W_s : Finset V}
    (hdisj : Disjoint V_s W_s) {y : V} (hy : y ∈ W_s) {e : Sym2 V} (he : e ∈ edgeStar V_s y) :
    ¬ e.IsDiag := by
  obtain ⟨x, hx, rfl⟩ := mem_edgeStar_iff.mp he
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)

private lemma pairwiseDisjoint_edgeStar {V : Type*} {V_s W_s : Finset V}
    (hdisj : Disjoint V_s W_s) : Set.PairwiseDisjoint (W_s : Set V) (edgeStar V_s) := by
  intro y₁ _ y₂ hy₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨x₁, hx₁, rfl⟩ := mem_edgeStar_iff.mp he₁
  obtain ⟨x₂, _, heq⟩ := mem_edgeStar_iff.mp he₂
  rcases Sym2.eq_iff.mp heq.symm with ⟨_, rfl⟩ | ⟨h1, _⟩
  · exact hne rfl
  · exact (Finset.disjoint_left.mp hdisj hx₁ (h1 ▸ hy₂)).elim

private lemma prod_edgeStar {V : Type*} {V_s W_s : Finset V}
    (hdisj : Disjoint V_s W_s) {y : V} (hy : y ∈ W_s) (f : Sym2 V → ℝ) :
    ∏ e ∈ edgeStar V_s y, f e = ∏ x ∈ V_s, f s(x, y) := by
  let _ := Classical.decEq (Sym2 V)
  refine Finset.prod_image (f := f) (g := fun x ↦ s(x, y)) fun x₁ hx₁ x₂ _ heq ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hx, _⟩
  · exact hx
  · exact (Finset.disjoint_left.mp hdisj hx₁ (hx ▸ hy)).elim

private lemma measurableSet_exists_adj {V : Type*} (V_s : Finset V) (y : V) :
    MeasurableSet {G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y} := by
  have heq : {G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y} =
      ⋃ x ∈ V_s, {G : SimpleGraph V | G.Adj x y} := by ext G; simp
  rw [heq]
  exact Finset.measurableSet_biUnion V_s fun x _ ↦
    measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id x y)

/-- Expressing `bipartiteNeighborCount` as a sum of `ℝ`-valued indicators over `W_s`. -/
theorem bipartiteNeighborCount_eq_sum_indicator {V : Type*} (V_s W_s : Finset V)
    (G : SimpleGraph V) :
    (bipartiteNeighborCount V_s W_s G : ℝ) =
      ∑ y ∈ W_s, ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y}).indicator (fun _ ↦ (1 : ℝ)) G := by
  classical
  rw [bipartiteNeighborCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∃ x ∈ V_s, G.Adj x y <;> simp [hy]

/-- Measurability of `G ↦ (bipartiteNeighborCount V_s W_s G : ℝ)`. -/
@[fun_prop]
theorem measurable_bipartiteNeighborCount {V : Type*} (V_s W_s : Finset V) :
    Measurable (fun G : SimpleGraph V ↦ (bipartiteNeighborCount V_s W_s G : ℝ)) := by
  have hfun : (fun G : SimpleGraph V ↦ (bipartiteNeighborCount V_s W_s G : ℝ)) =
      fun G ↦ ∑ y ∈ W_s,
        ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y}).indicator (fun _ ↦ (1 : ℝ)) G :=
    funext (bipartiteNeighborCount_eq_sum_indicator V_s W_s)
  rw [hfun]
  exact Finset.measurable_sum _ fun y _ ↦
    measurable_const.indicator (measurableSet_exists_adj V_s y)

/-- Exact product formula for the probability that no edge joins `V_s` to `W_s` under
`SimpleGraph.inhomogeneousRandomMeasure V q` when `V_s` and `W_s` are disjoint. -/
theorem inhomogeneousRandomMeasure_real_no_edge_between {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | ∀ x ∈ V_s, ∀ y ∈ W_s, ¬ G.Adj x y} =
      ∏ y ∈ W_s, ∏ x ∈ V_s, (1 - (q s(x, y) : ℝ)) := by
  classical
  let B : Finset (Sym2 V) := W_s.biUnion (edgeStar V_s)
  have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨y, hy, hey⟩ := Finset.mem_biUnion.mp he
    exact not_isDiag_of_mem_edgeStar hdisj hy hey
  have hev : {G : SimpleGraph V | ∀ x ∈ V_s, ∀ y ∈ W_s, ¬ G.Adj x y} =
      {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        (∀ e ∈ B, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.mem_biUnion, mem_edgeStar_iff, true_and, B]
    constructor
    · intro hG e ⟨y, hy, x, hx, he⟩
      rw [← he, SimpleGraph.mem_edgeSet]; exact hG x hx y hy
    · intro hG x hx y hy hadj
      exact hG s(x, y) ⟨y, hy, x, hx, rfl⟩ (by rw [SimpleGraph.mem_edgeSet]; exact hadj)
  rw [hev, measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_cylinder q
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left B)]
  simp only [Finset.prod_empty, one_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (q e).2.2),
    Finset.prod_biUnion (pairwiseDisjoint_edgeStar hdisj)]
  exact Finset.prod_congr rfl fun y hy ↦ prod_edgeStar hdisj hy (fun e ↦ 1 - (q e : ℝ))

/-- **Exponential non-adjacent bound**: for disjoint `V_s W_s`,
`P(no edge between V_s and W_s) ≤ exp (-∑ y ∈ W_s, ∑ x ∈ V_s, q s(x, y))`. -/
theorem inhomogeneousRandomMeasure_real_no_edge_between_le_exp {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | ∀ x ∈ V_s, ∀ y ∈ W_s, ¬ G.Adj x y} ≤
      Real.exp (-(∑ y ∈ W_s, ∑ x ∈ V_s, (q s(x, y) : ℝ))) := by
  rw [inhomogeneousRandomMeasure_real_no_edge_between q hdisj]
  calc ∏ y ∈ W_s, ∏ x ∈ V_s, (1 - (q s(x, y) : ℝ))
      ≤ ∏ y ∈ W_s, ∏ x ∈ V_s, Real.exp (-(q s(x, y) : ℝ)) :=
        Finset.prod_le_prod₀
          (fun y _ ↦ Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (q s(x, y)).2.2)
          fun y _ ↦ Finset.prod_le_prod₀ (fun x _ ↦ sub_nonneg.mpr (q s(x, y)).2.2)
            fun x _ ↦ by linarith [Real.add_one_le_exp (-(q s(x, y) : ℝ))]
    _ = Real.exp (-(∑ y ∈ W_s, ∑ x ∈ V_s, (q s(x, y) : ℝ))) := by
        simp_rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Constant-probability specialization of `inhomogeneousRandomMeasure_real_no_edge_between_le_exp`.
-/
theorem inhomogeneousRandomMeasure_real_no_edge_between_const_le_exp {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    {p : ℝ} (hp : ∀ x ∈ V_s, ∀ y ∈ W_s, p ≤ (q s(x, y) : ℝ)) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | ∀ x ∈ V_s, ∀ y ∈ W_s, ¬ G.Adj x y} ≤
      Real.exp (-(V_s.card : ℝ) * (W_s.card : ℝ) * p) := by
  refine (inhomogeneousRandomMeasure_real_no_edge_between_le_exp q hdisj).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hsum : (V_s.card : ℝ) * (W_s.card : ℝ) * p ≤ ∑ y ∈ W_s, ∑ x ∈ V_s, (q s(x, y) : ℝ) := by
    calc (V_s.card : ℝ) * (W_s.card : ℝ) * p = ∑ _y ∈ W_s, ∑ _x ∈ V_s, p := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ W_s, ∑ x ∈ V_s, (q s(x, y) : ℝ) :=
          Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ hp x hx y hy
  linarith

/-- Mutual independence of the non-neighbor events `{G | ¬ ∃ x ∈ V_s, G.Adj x y}` for `y : W_s`
under `SimpleGraph.inhomogeneousRandomMeasure V q`. -/
theorem iIndepSet_not_exists_adj_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s) :
    iIndepSet (fun y : W_s ↦ {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1})
      (SimpleGraph.inhomogeneousRandomMeasure V q) := by
  classical
  have hmeas_c : ∀ y : W_s, MeasurableSet {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1} :=
    fun y ↦ by simpa [Set.compl_ofPred] using (measurableSet_exists_adj V_s y.1).compl
  refine (iIndepSet_iff_meas_biInter hmeas_c).mpr fun S ↦ ?_
  let S' : Finset V := S.image Subtype.val
  have hdisj' : Disjoint V_s S' := hdisj.mono_right fun v hv ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv; exact y.2
  have hinter : (⋂ y ∈ S, {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1}) =
      {G : SimpleGraph V | ∀ x ∈ V_s, ∀ y ∈ S', ¬ G.Adj x y} := by
    ext G
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_exists, not_and, Finset.mem_image,
      Subtype.exists, exists_and_right, exists_eq_right, S']
    exact ⟨fun h x hx y ⟨hyW, hyS⟩ ↦ h ⟨y, hyW⟩ hyS x hx, fun h y hyS x hx ↦ h x hx y.1 ⟨y.2, hyS⟩⟩
  have hsingle : ∀ y : W_s,
      SimpleGraph.inhomogeneousRandomMeasure V q {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1} =
        ENNReal.ofReal (∏ x ∈ V_s, (1 - (q s(x, y.1) : ℝ))) := fun y ↦ by
    have heq : {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1} =
        {G : SimpleGraph V | ∀ x ∈ V_s, ∀ z ∈ ({y.1} : Finset V), ¬ G.Adj x z} := by ext G; simp
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      inhomogeneousRandomMeasure_real_no_edge_between q
        (hdisj.mono_right (Finset.singleton_subset_iff.mpr y.2))]
    simp
  rw [hinter, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    inhomogeneousRandomMeasure_real_no_edge_between q hdisj']
  simp_rw [hsingle]
  have hprod_eq : ∏ y ∈ S', ∏ x ∈ V_s, (1 - (q s(x, y) : ℝ)) =
      ∏ y ∈ S, ∏ x ∈ V_s, (1 - (q s(x, y.1) : ℝ)) :=
    Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
  rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg]
  exact fun y _ ↦ Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (q s(x, y.1)).2.2

/-- Mutual independence of the neighbor indicators `y ↦ 1_{∃ x ∈ V_s, G.Adj x y}` (`y : W_s`)
under `SimpleGraph.inhomogeneousRandomMeasure V q`. -/
theorem iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s) :
    iIndepFun
      (fun y : W_s ↦
        ({G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ)))
      (SimpleGraph.inhomogeneousRandomMeasure V q) := by
  have hindep := (iIndepSet_not_exists_adj_inhomogeneousRandomMeasure q hdisj).iIndepFun_indicator
    (m := (inferInstance : MeasurableSpace ℝ))
  have hcomp := hindep.comp (fun _ (t : ℝ) ↦ 1 - t) (fun _ ↦ measurable_const.sub measurable_id)
  refine hcomp.congr fun y ↦ Filter.Eventually.of_forall fun G ↦ ?_
  change 1 - ({G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ)) G =
    ({G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ)) G
  classical
  by_cases hG : ∃ x ∈ V_s, G.Adj x y.1
  · have hG' : G ∉ {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1} := by simpa using hG
    rw [Set.indicator_of_notMem hG', Set.indicator_of_mem hG]; norm_num
  · have hG' : G ∈ {G : SimpleGraph V | ¬ ∃ x ∈ V_s, G.Adj x y.1} := by simpa using hG
    rw [Set.indicator_of_mem hG', Set.indicator_of_notMem hG]; norm_num

/-- Probability `1 - (1 - p) ^ m` in `unitInterval` that a vertex in `W_s` has a neighbor in `V_s`.
-/
def hitProb (m : ℕ) (p : unitInterval) : unitInterval :=
  ⟨1 - (1 - (p : ℝ)) ^ m,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) m)⟩

/-- Definitional unfolding of `hitProb`. -/
theorem hitProb_def (m : ℕ) (p : unitInterval) :
    (hitProb m p : ℝ) = 1 - (1 - (p : ℝ)) ^ m := rfl

/-- Exact Bernoulli `Ber(1, 0, hitProb V_s.card p)` law of `1_{∃ x ∈ V_s, G.Adj x y}`
when `q s(x, y) = p` for all `x ∈ V_s` and `y ∈ W_s`. -/
theorem hasLaw_indicator_exists_adj_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ)) {y : V}
    (hy : y ∈ W_s) :
    HasLaw (({G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y}).indicator (fun _ ↦ (1 : ℝ)))
      Ber((1 : ℝ), 0, hitProb V_s.card p) (SimpleGraph.inhomogeneousRandomMeasure V q) := by
  have hm := measurableSet_exists_adj V_s y
  have hlaw0 := ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
    (P := SimpleGraph.inhomogeneousRandomMeasure V q) hm.nullMeasurableSet
  have hp_eq : (SimpleGraph.inhomogeneousRandomMeasure V q).real
      {G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y} = (hitProb V_s.card p : ℝ) := by
    have hcompl : {G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y}ᶜ =
        {G : SimpleGraph V | ∀ x ∈ V_s, ∀ z ∈ ({y} : Finset V), ¬ G.Adj x z} := by ext G; simp
    have h1 := probReal_compl_eq_one_sub (μ := SimpleGraph.inhomogeneousRandomMeasure V q) hm
    rw [hcompl, inhomogeneousRandomMeasure_real_no_edge_between q
      (hdisj.mono_right (Finset.singleton_subset_iff.mpr hy))] at h1
    have hprod : ∏ z ∈ ({y} : Finset V), ∏ x ∈ V_s, (1 - (q s(x, z) : ℝ)) =
        (1 - (p : ℝ)) ^ V_s.card := by
      rw [Finset.prod_singleton]
      calc ∏ x ∈ V_s, (1 - (q s(x, y) : ℝ)) = ∏ _x ∈ V_s, (1 - (p : ℝ)) :=
            Finset.prod_congr rfl fun x hx ↦ by rw [hq x hx y hy]
        _ = (1 - (p : ℝ)) ^ V_s.card := Finset.prod_const _
    rw [hprod] at h1; rw [hitProb_def]; linarith
  have hsub : (⟨(SimpleGraph.inhomogeneousRandomMeasure V q).real
      {G : SimpleGraph V | ∃ x ∈ V_s, G.Adj x y}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ :
      unitInterval) = hitProb V_s.card p := Subtype.ext hp_eq
  rwa [hsub] at hlaw0

/-- Exact expectation `|W_s| * (1 - (1 - p) ^ |V_s|)` of `bipartiteNeighborCount V_s W_s` under
`SimpleGraph.inhomogeneousRandomMeasure V q`. -/
theorem integral_bipartiteNeighborCount_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ)) :
    ∫ G, (bipartiteNeighborCount V_s W_s G : ℝ)
        ∂(SimpleGraph.inhomogeneousRandomMeasure V q) =
      (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card) := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  have hint : ∀ y ∈ W_s, Integrable (fun G : SimpleGraph V ↦
      ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y}).indicator (fun _ ↦ (1 : ℝ)) G) μ :=
    fun y _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_exists_adj V_s y)
  have hint_sum := integral_finsetSum W_s hint
  simp only [← bipartiteNeighborCount_eq_sum_indicator] at hint_sum
  rw [hint_sum]
  have hterm : ∀ y ∈ W_s, ∫ G, ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y}).indicator
      (fun _ ↦ (1 : ℝ)) G ∂μ = 1 - (1 - (p : ℝ)) ^ V_s.card := fun y hy ↦ by
    rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (hasLaw_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj p hq hy), hitProb_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Exact variance `|W_s| * (1 - (1 - p) ^ |V_s|) * (1 - p) ^ |V_s|` of
`bipartiteNeighborCount V_s W_s` under `SimpleGraph.inhomogeneousRandomMeasure V q`. -/
theorem variance_bipartiteNeighborCount_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ)) :
    Var[fun G ↦ (bipartiteNeighborCount V_s W_s G : ℝ);
        SimpleGraph.inhomogeneousRandomMeasure V q] =
      (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card) * (1 - (p : ℝ)) ^ V_s.card := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let X : W_s → SimpleGraph V → ℝ := fun y ↦
    ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ))
  have hfun : (fun G ↦ (bipartiteNeighborCount V_s W_s G : ℝ)) = ∑ y : W_s, X y := by
    ext G
    rw [bipartiteNeighborCount_eq_sum_indicator, Finset.sum_apply, ← Finset.sum_coe_sort W_s]
  have hMem : ∀ y : W_s, MemLp (X y) 2 μ := fun y ↦
    MemLp.of_bound
      (measurable_const.indicator (measurableSet_exists_adj V_s y.1)).aestronglyMeasurable 1
      (Eventually.of_forall fun G ↦ by by_cases hG : ∃ x ∈ V_s, G.Adj x y.1 <;> simp [X, hG])
  have hIndep := iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj
  have hvar := IndepFun.variance_sum (s := (Finset.univ : Finset W_s)) (fun y _ ↦ hMem y)
    fun y₁ _ y₂ _ hne ↦ hIndep.indepFun hne
  change Var[∑ y : W_s, X y; μ] = ∑ y : W_s, Var[X y; μ] at hvar
  rw [hfun, hvar]
  have hterm : ∀ y : W_s, Var[X y; μ] =
      (1 - (1 - (p : ℝ)) ^ V_s.card) * (1 - (p : ℝ)) ^ V_s.card := fun y ↦ by
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
      (hasLaw_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj p hq y.2), hitProb_def]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

/-- Non-asymptotic Chebyshev bound for `bipartiteNeighborCount V_s W_s` under
`SimpleGraph.inhomogeneousRandomMeasure V q`. -/
theorem measureReal_abs_sub_bipartiteNeighborCount_ge_le {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ))
    {t : ℝ} (ht : 0 < t) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | t ≤ |(bipartiteNeighborCount V_s W_s G : ℝ) -
          (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card)|} ≤
      (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card) * (1 - (p : ℝ)) ^ V_s.card / t ^ 2 := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  have hMem : MemLp (fun G ↦ (bipartiteNeighborCount V_s W_s G : ℝ)) 2 μ :=
    MemLp.of_bound (measurable_bipartiteNeighborCount V_s W_s).aestronglyMeasurable
      (W_s.card : ℝ) (Eventually.of_forall fun G ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), bipartiteNeighborCount_def]
        exact Nat.cast_le.mpr
          (@Finset.card_filter_le V W_s (fun y ↦ ∃ x ∈ V_s, G.Adj x y) (Classical.decPred _)))
  have hcheb := meas_ge_le_variance_div_sq hMem ht
  rw [integral_bipartiteNeighborCount_inhomogeneousRandomMeasure q hdisj p hq,
    variance_bipartiteNeighborCount_inhomogeneousRandomMeasure q hdisj p hq] at hcheb
  rw [measureReal_def]
  have hnn : 0 ≤ (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card) * (1 - (p : ℝ)) ^ V_s.card /
      t ^ 2 := by
    have h1 : 0 ≤ 1 - (1 - (p : ℝ)) ^ V_s.card := (hitProb V_s.card p).2.1
    have h2 : 0 ≤ (1 - (p : ℝ)) ^ V_s.card := pow_nonneg (sub_nonneg.mpr p.2.2) _
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma bipartiteNeighborCount_chernoff_setup {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ)) :
    let μ := SimpleGraph.inhomogeneousRandomMeasure V q
    let X : W_s → SimpleGraph V → ℝ := fun y ↦
      ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ))
    (∀ y ∈ (Finset.univ : Finset W_s), AEMeasurable (X y) μ) ∧
      (∀ y ∈ (Finset.univ : Finset W_s), ∀ᵐ G ∂μ, X y G ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ G, ∑ y ∈ (Finset.univ : Finset W_s), X y G = (bipartiteNeighborCount V_s W_s G : ℝ)) ∧
      (∑ y ∈ (Finset.univ : Finset W_s), μ[X y] =
        (W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card)) := by
  refine ⟨fun y _ ↦ (measurable_const.indicator (measurableSet_exists_adj V_s y.1)).aemeasurable,
    fun y _ ↦ Eventually.of_forall fun G ↦ by by_cases hG : ∃ x ∈ V_s, G.Adj x y.1 <;> simp [hG],
    fun G ↦ ?_, ?_⟩
  · rw [Finset.sum_coe_sort W_s (fun y ↦
      ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y}).indicator (fun _ ↦ (1 : ℝ)) G),
      ← bipartiteNeighborCount_eq_sum_indicator]
  · have hterm : ∀ y : W_s, (SimpleGraph.inhomogeneousRandomMeasure V q)[fun G ↦
        ({G' : SimpleGraph V | ∃ x ∈ V_s, G'.Adj x y.1}).indicator (fun _ ↦ (1 : ℝ)) G] =
        1 - (1 - (p : ℝ)) ^ V_s.card := fun y ↦ by
      rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (hasLaw_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj p hq y.2), hitProb_def]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Non-asymptotic multiplicative Chernoff lower-tail bound for `bipartiteNeighborCount V_s W_s`
under `SimpleGraph.inhomogeneousRandomMeasure V q` (`0 ≤ ε`). -/
theorem measureReal_bipartiteNeighborCount_le_one_sub_mul_le_exp {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | (bipartiteNeighborCount V_s W_s G : ℝ) ≤
          (1 - ε) * ((W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card))} ≤
      Real.exp (-((W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card)) * ε ^ 2 / 2) := by
  obtain ⟨hX_meas, hX_01, hsum_X, hsum_int⟩ := bipartiteNeighborCount_chernoff_setup q hdisj p hq
  have hch := (iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj)
    |>.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 hε
  simp_rw [hsum_X, hsum_int] at hch
  exact hch

/-- Non-asymptotic multiplicative Chernoff upper-tail bound (`ε ^ 2 / 3`) for
`bipartiteNeighborCount V_s W_s` under `SimpleGraph.inhomogeneousRandomMeasure V q`
(`ε ∈ [0, 1]`). -/
theorem measureReal_bipartiteNeighborCount_ge_one_add_mul_le_exp_div_three {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {V_s W_s : Finset V} (hdisj : Disjoint V_s W_s)
    (p : unitInterval) (hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (p : ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | (1 + ε) * ((W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card)) ≤
          (bipartiteNeighborCount V_s W_s G : ℝ)} ≤
      Real.exp (-((W_s.card : ℝ) * (1 - (1 - (p : ℝ)) ^ V_s.card)) * ε ^ 2 / 3) := by
  obtain ⟨hX_meas, hX_01, hsum_X, hsum_int⟩ := bipartiteNeighborCount_chernoff_setup q hdisj p hq
  have hch := (iIndepFun_indicator_exists_adj_inhomogeneousRandomMeasure q hdisj)
    |>.measureReal_sum_ge_one_add_mul_le_exp_div_three hX_meas hX_01 hε0 hε1
  simp_rw [hsum_X, hsum_int] at hch
  exact hch

private lemma tendsto_p_of_div_c_div_n {p : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ ↦ p n / (c / n)) atTop (𝓝 1)) :
    Tendsto p atTop (𝓝 0) ∧ (∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcn : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ (p n / (c / n)) * (c / n)) atTop (𝓝 0) := by
    simpa using hp.mul hcn
  have hp_zero : Tendsto p atTop (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (div_ne_zero hc.ne' (Nat.cast_ne_zero.mpr hn.ne'))
  refine ⟨hp_zero, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hp_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hlo hhi
  have hcn_pos : 0 < c / (n : ℝ) := div_pos hc (Nat.cast_pos.mpr hn)
  have hmul_lo : (1 / 2 : ℝ) * (c / (n : ℝ)) < p n := (lt_div_iff₀ hcn_pos).mp hlo
  exact ⟨(mul_pos (by norm_num) hcn_pos).le.trans hmul_lo.le, (Set.mem_Iio.mp hhi).le⟩

private lemma asympSimInProb_of_chebyshev {U : ℕ → Type*} [∀ n, Fintype (U n)]
    {V_s W_s : ∀ n, Finset (U n)} {q : ∀ n, Sym2 (U n) → unitInterval}
    {p : ℕ → ℝ} {a : ℕ → ℝ}
    (hdisj : ∀ᶠ n in atTop, Disjoint (V_s n) (W_s n))
    (hq : ∀ᶠ n in atTop, ∀ x ∈ V_s n, ∀ y ∈ W_s n, (q n s(x, y) : ℝ) = p n)
    (hp_mem : ∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) 1)
    (ha_pos : ∀ᶠ n in atTop, 0 < a n) (ha_top : Tendsto a atTop atTop)
    (hE_sim : Tendsto (fun n ↦
      ((W_s n).card : ℝ) * (1 - (1 - p n) ^ (V_s n).card) / a n) atTop (𝓝 1)) :
    AsympSimInProb (fun n ↦ SimpleGraph.inhomogeneousRandomMeasure (U n) (q n))
      (fun n G ↦ (bipartiteNeighborCount (V_s n) (W_s n) G : ℝ)) a := by
  intro ε hε
  have hbound : Tendsto (fun n ↦ 4 / (ε ^ 2 * a n) *
      (((W_s n).card : ℝ) * (1 - (1 - p n) ^ (V_s n).card) / a n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (ha_top.const_mul_atTop (sq_pos_of_pos hε))).mul hE_sim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
    tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hdisj, hq, hp_mem, ha_pos,
    hE_sim.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with n hdn hqn hpn han hEn
  let E : ℝ := ((W_s n).card : ℝ) * (1 - (1 - p n) ^ (V_s n).card)
  let p_ui : unitInterval := ⟨p n, hpn⟩
  have hE_diff : |E / a n - 1| < ε / 2 := by simpa [Real.dist_eq, E] using hEn
  have hsub :
      {G : SimpleGraph (U n) |
        ε ≤ |(bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) / a n - 1|} ⊆
      {G : SimpleGraph (U n) |
        (ε / 2 * a n) ≤ |(bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) - E|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have htri := abs_sub_le ((bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) / a n) (E / a n) 1
    have h1 : ε / 2 ≤ |(bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) / a n - E / a n| := by
      linarith
    have h2 : |(bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) / a n - E / a n| =
        |(bipartiteNeighborCount (V_s n) (W_s n) G : ℝ) - E| / a n := by
      rw [← sub_div, abs_div, abs_of_pos han]
    rw [h2, le_div_iff₀ han] at h1; exact h1
  have hmono := measureReal_mono hsub
    (measure_ne_top (SimpleGraph.inhomogeneousRandomMeasure (U n) (q n)) _)
  have hcheb := measureReal_abs_sub_bipartiteNeighborCount_ge_le (q n) hdn p_ui hqn
    (mul_pos (half_pos hε) han)
  have hpow_le : (1 - (p_ui : ℝ)) ^ (V_s n).card ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr p_ui.2.2) (sub_le_self 1 p_ui.2.1)
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p_ui.2.2) (sub_le_self 1 p_ui.2.1)))
  refine hmono.trans (hcheb.trans ?_)
  calc E * (1 - (p_ui : ℝ)) ^ (V_s n).card / (ε / 2 * a n) ^ 2
      ≤ E / (ε / 2 * a n) ^ 2 := div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hpow_le hE_nn) (by positivity)
    _ = 4 / (ε ^ 2 * a n) * (E / a n) := by field_simp [hε.ne', han.ne']; ring

/-- **Lemma 3.5 (`lemma: changing vertex type`)**: if `|V_n| ~ β n ^ (2 / 3)`, `|W_n| ~ β' n`,
and `p_n ~ c / n` (`β, β', c > 0`), then
`bipartiteNeighborCount (V_s n) (W_s n) G ~ β β' c n ^ (2 / 3)` in probability. -/
theorem lemma_changing_vertex_type {U : ℕ → Type*} [∀ n, Fintype (U n)]
    (V_s W_s : ∀ n, Finset (U n)) (q : ∀ n, Sym2 (U n) → unitInterval) (p : ℕ → ℝ)
    {β β' c : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hc : 0 < c)
    (hdisj : ∀ᶠ n in atTop, Disjoint (V_s n) (W_s n))
    (hq : ∀ᶠ n in atTop, ∀ x ∈ V_s n, ∀ y ∈ W_s n, (q n s(x, y) : ℝ) = p n)
    (hV : Tendsto (fun n : ℕ ↦ ((V_s n).card : ℝ) / (β * (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 1))
    (hW : Tendsto (fun n : ℕ ↦ ((W_s n).card : ℝ) / (β' * n)) atTop (𝓝 1))
    (hp : Tendsto (fun n : ℕ ↦ p n / (c / n)) atTop (𝓝 1)) :
    AsympSimInProb (fun n ↦ SimpleGraph.inhomogeneousRandomMeasure (U n) (q n))
      (fun n G ↦ (bipartiteNeighborCount (V_s n) (W_s n) G : ℝ))
      (fun n ↦ β * β' * c * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨_, hp_half⟩ := tendsto_p_of_div_c_div_n hc hp
  have hp_mem : ∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hp_half] with n hn; exact ⟨hn.1, hn.2.trans (by norm_num)⟩
  have hp_pos : ∀ᶠ n in atTop, 0 < p n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpn
    have hcn : 0 < c / (n : ℝ) := div_pos hc (Nat.cast_pos.mpr hn)
    exact lt_trans (mul_pos (by norm_num) hcn) ((lt_div_iff₀ hcn).mp hpn)
  have ha_top : Tendsto (fun n : ℕ ↦ β * β' * c * (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < β * β' * c * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    positivity
  have hvp_zero : Tendsto (fun n : ℕ ↦ ((V_s n).card : ℝ) * p n) atTop (𝓝 0) := by
    have hn_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hr : (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn0]; congr 1; norm_num
      exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).congr' hr.symm
    have hprod := ((hV.mul hp).mul hn_neg).const_mul (β * c)
    rw [show β * c * (1 * 1 * 0) = 0 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp [hβ.ne', hc.ne', Nat.cast_ne_zero.mpr hn.ne',
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne']
  have hvp_pos : ∀ᶠ n in atTop, 0 < ((V_s n).card : ℝ) * p n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hp_pos,
      hV.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpn hVn
    have h1 : 0 < β * (n : ℝ) ^ (2 / 3 : ℝ) :=
      mul_pos hβ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    exact mul_pos (lt_trans (mul_pos (by norm_num) h1) ((lt_div_iff₀ h1).mp hVn)) hpn
  have hratio_one : Tendsto (fun n : ℕ ↦
      (1 - (1 - p n) ^ (V_s n).card) / (((V_s n).card : ℝ) * p n)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ 1 - ((V_s n).card : ℝ) * p n / 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hvp_zero.div_const 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hp_mem, hvp_pos] with n hpn hvp
      have h1 := one_sub_pow_le_exp_neg_mul hpn.2 (V_s n).card
      have h2 := exp_le_one_add_add_sq_div_two_of_nonpos
        (neg_nonpos.mpr hvp.le : -(((V_s n).card : ℝ) * p n) ≤ 0)
      rw [neg_mul] at h1; rw [neg_sq] at h2; rw [le_div_iff₀ hvp]
      linarith [show (1 - ((V_s n).card : ℝ) * p n / 2) * (((V_s n).card : ℝ) * p n) =
        ((V_s n).card : ℝ) * p n - (((V_s n).card : ℝ) * p n) ^ 2 / 2 by ring]
    · filter_upwards [hp_mem, hvp_pos] with n hpn hvp
      rw [div_le_one hvp]; linarith [one_sub_mul_le_one_sub_pow hpn.2 (V_s n).card]
  have hE_sim : Tendsto (fun n ↦
      ((W_s n).card : ℝ) * (1 - (1 - p n) ^ (V_s n).card) /
        (β * β' * c * (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 1) := by
    have hprod := ((hW.mul hV).mul hp).mul hratio_one
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hvp_pos] with n hn hvp
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hrpow : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    field_simp [hβ.ne', hβ'.ne', hc.ne', hnr, hrpow,
      left_ne_zero_of_mul hvp.ne', right_ne_zero_of_mul hvp.ne']
  exact asympSimInProb_of_chebyshev hdisj hq hp_mem ha_pos ha_top hE_sim

/-- **Lemma 3.6 (`lemma: changing vertex type 2`)**: if `|V_n| ~ β n`, `|W_n| ~ β' n`, and
`p_n ~ c / n` (`β, β', c > 0`), then `bipartiteNeighborCount (V_s n) (W_s n) G ~
β' n (1 - exp (-β c))` in probability. -/
theorem lemma_changing_vertex_type_2 {U : ℕ → Type*} [∀ n, Fintype (U n)]
    (V_s W_s : ∀ n, Finset (U n)) (q : ∀ n, Sym2 (U n) → unitInterval) (p : ℕ → ℝ)
    {β β' c : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (hc : 0 < c)
    (hdisj : ∀ᶠ n in atTop, Disjoint (V_s n) (W_s n))
    (hq : ∀ᶠ n in atTop, ∀ x ∈ V_s n, ∀ y ∈ W_s n, (q n s(x, y) : ℝ) = p n)
    (hV : Tendsto (fun n : ℕ ↦ ((V_s n).card : ℝ) / (β * n)) atTop (𝓝 1))
    (hW : Tendsto (fun n : ℕ ↦ ((W_s n).card : ℝ) / (β' * n)) atTop (𝓝 1))
    (hp : Tendsto (fun n : ℕ ↦ p n / (c / n)) atTop (𝓝 1)) :
    AsympSimInProb (fun n ↦ SimpleGraph.inhomogeneousRandomMeasure (U n) (q n))
      (fun n G ↦ (bipartiteNeighborCount (V_s n) (W_s n) G : ℝ))
      (fun n ↦ β' * n * (1 - Real.exp (-(β * c)))) := by
  obtain ⟨hp_zero, hp_half⟩ := tendsto_p_of_div_c_div_n hc hp
  have hp_mem : ∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hp_half] with n hn; exact ⟨hn.1, hn.2.trans (by norm_num)⟩
  have hvp_lim : Tendsto (fun n : ℕ ↦ ((V_s n).card : ℝ) * p n) atTop (𝓝 (β * c)) := by
    have hmul := (hV.mul hp).const_mul (β * c)
    rw [mul_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp [hβ.ne', hc.ne', Nat.cast_ne_zero.mpr hn.ne']
  have hv_log :
      Tendsto (fun n : ℕ ↦ ((V_s n).card : ℝ) * Real.log (1 - p n)) atTop (𝓝 (-(β * c))) := by
    have hlo : Tendsto (fun n : ℕ ↦ -(((V_s n).card : ℝ) * p n) -
        2 * (((V_s n).card : ℝ) * p n) * p n) atTop (𝓝 (-(β * c))) := by
      simpa using hvp_lim.neg.sub ((hvp_lim.const_mul 2).mul hp_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hvp_lim.neg ?_ ?_
    · filter_upwards [hp_half] with n hpn
      linarith [mul_le_mul_of_nonneg_left (neg_sub_two_sq_le_log_one_sub hpn.2)
        (Nat.cast_nonneg (V_s n).card)]
    · filter_upwards [hp_half] with n hpn
      have hlog : Real.log (1 - p n) ≤ -p n := by
        simpa using Real.log_le_sub_one_of_pos (by linarith [hpn.2] : 0 < 1 - p n)
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (V_s n).card)]
  have hpow_lim :
      Tendsto (fun n : ℕ ↦ (1 - p n) ^ (V_s n).card) atTop (𝓝 (Real.exp (-(β * c)))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hv_log).congr' ?_
    filter_upwards [hp_half] with n hpn
    have h1p : 0 < 1 - p n := by linarith [hpn.2]
    rw [Function.comp_apply, ← Real.rpow_natCast, Real.rpow_def_of_pos h1p, mul_comm]
  have hconst_pos : 0 < 1 - Real.exp (-(β * c)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hc)))
  have ha_top : Tendsto (fun n : ℕ ↦ β' * n * (1 - Real.exp (-(β * c)))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop (mul_pos hβ' hconst_pos)).congr
      fun n ↦ by ring
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < β' * n * (1 - Real.exp (-(β * c))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hE_sim : Tendsto (fun n ↦
      ((W_s n).card : ℝ) * (1 - (1 - p n) ^ (V_s n).card) /
        (β' * n * (1 - Real.exp (-(β * c))))) atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ (1 - (1 - p n) ^ (V_s n).card) /
        (1 - Real.exp (-(β * c)))) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_lim).div_const
        (1 - Real.exp (-(β * c)))
      rwa [div_self hconst_pos.ne'] at h
    have hprod := hW.mul hratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp [hβ'.ne', Nat.cast_ne_zero.mpr hn.ne', hconst_pos.ne']
  exact asympSimInProb_of_chebyshev hdisj hq hp_mem ha_pos ha_top hE_sim

end ChangingVertexType

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete bipartite neighbor-count witness on `sampleTwoTypeParams.Vertex 2`. -/
theorem exists_nontrivial_bipartiteNeighborCount_witness :
    let i0 : Fin sampleTwoTypeParams.m := ⟨0, sampleTwoTypeParams.hm⟩
    let i1 : Fin sampleTwoTypeParams.m := ⟨1, by decide⟩
    let V_s := sampleTwoTypeParams.typeSet 2 i0
    let W_s := sampleTwoTypeParams.typeSet 2 i1
    let μ := sampleTwoTypeParams.measure (fun _ ↦ 1 / 2) 2
    Disjoint V_s W_s ∧
      (∫ G, (bipartiteNeighborCount V_s W_s G : ℝ) ∂μ = 3) ∧
      (μ.real {G | (bipartiteNeighborCount V_s W_s G : ℝ) ≤ (1 - 1 / 2) * 3} ≤
        Real.exp (-3 * (1 / 2 : ℝ) ^ 2 / 2)) := by
  let i0 : Fin sampleTwoTypeParams.m := ⟨0, sampleTwoTypeParams.hm⟩
  let i1 : Fin sampleTwoTypeParams.m := ⟨1, by decide⟩
  let V_s := sampleTwoTypeParams.typeSet 2 i0
  let W_s := sampleTwoTypeParams.typeSet 2 i1
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q := sampleTwoTypeParams.edgeProb (1 / 2) 2
  have hne : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h; norm_num [i0, i1] at hv
  have hdisj : Disjoint V_s W_s := sampleTwoTypeParams.disjoint_typeSet 2 hne
  have hq : ∀ x ∈ V_s, ∀ y ∈ W_s, (q s(x, y) : ℝ) = (half : ℝ) := by
    intro x hx y hy
    rw [GraphModelParams.mem_typeSet_iff] at hx hy
    have hcx : sampleTwoTypeParams.c x.type y.type = 1 := by
      rw [hx, hy]; rfl
    simp only [q, GraphModelParams.edgeProb_mk, hcx, one_mul]
    rw [clampedProb_eq_of_mem_Icc (by norm_num)]
  have hVcard : V_s.card = 2 := by
    rw [GraphModelParams.card_typeSet, GraphModelParams.typeCard_def]
    have ha0 : sampleTwoTypeParams.a i0 = 1 := rfl
    rw [ha0]; norm_num
  have hWcard : W_s.card = 4 := by
    rw [GraphModelParams.card_typeSet, GraphModelParams.typeCard_def]
    have ha1 : sampleTwoTypeParams.a ⟨1, by decide⟩ = 2 := rfl
    rw [ha1]; norm_num
  have hint := integral_bipartiteNeighborCount_inhomogeneousRandomMeasure q hdisj half hq
  have hch := measureReal_bipartiteNeighborCount_le_one_sub_mul_le_exp q hdisj half hq
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hval : (W_s.card : ℝ) * (1 - (1 - (half : ℝ)) ^ V_s.card) = 3 := by
    rw [hVcard, hWcard]; norm_num [half]
  rw [hval] at hint hch
  exact ⟨hdisj, hint, hch⟩

end Witnesses

end Papers.arxiv_2411_02898
