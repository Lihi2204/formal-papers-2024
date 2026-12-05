module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Expectation.HHD

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Expected Graph Edge-Flow Moments and Asymptotic Preliminaries

This module proves the Trait-Performance Theorem on arbitrary finite graphs and complete graphs
(`expected_edgeFlow_norm_sq_eq`, `expected_edgeFlowCyclic_norm_sq_le`,
`expected_edgeFlow_complete_formulas`, `expected_edgeFlowCyclic_finThree_formula`,
`expected_edgeFlowTransitive_ge_of_adj`), together with HHD variational identities
(`hhd_variational_identity`, `hhd_variational_le`) and asymptotic rate/variance helpers
(including `variance_le_integral_sq`) for Theorem 1 (`arXiv:2402.06005v1`,
`main.tex:179, 197-226, 1062-1109`).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

section TraitPerformanceTheorem

private lemma integral_pair_eq {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {u v : V} (huv : u ≠ v)
    {g : Ω × Ω → ℝ} (hg : AEStronglyMeasurable g (π.prod π)) :
    ∫ X : V → Ω, g (X u, X v) ∂(Measure.pi fun _ : V ↦ π) = ∫ z : Ω × Ω, g z ∂(π.prod π) := by
  have hmp := measurePreserving_pair_of_ne π huv
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg).symm

private lemma integral_triple_prod_eq_var {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∫ X : V → Ω, f (X u) (X v) * f (X u) (X w) ∂(Measure.pi fun _ : V ↦ π) =
      variance (hhdMarginalRating π f) π := by
  have hm3 : AEStronglyMeasurable (fun p : Fin 3 → Ω ↦ f (p 0) (p 1) * f (p 0) (p 2))
      (Measure.pi fun _ : Fin 3 ↦ π) :=
    ((hf_mem.comp_measurePreserving
      (measurePreserving_pair_of_ne (V := Fin 3) π (by decide : (0 : Fin 3) ≠ 1))).integrable_mul
      (hf_mem.comp_measurePreserving
      (measurePreserving_pair_of_ne (V := Fin 3) π
        (by decide : (0 : Fin 3) ≠ 2)))).aestronglyMeasurable
  have hmp := measurePreserving_triple_of_ne π huv huw hvw
  have hmap : ∫ X : V → Ω, f (X u) (X v) * f (X u) (X w) ∂(Measure.pi fun _ : V ↦ π) =
      ∫ p : Fin 3 → Ω, f (p 0) (p 1) * f (p 0) (p 2) ∂(Measure.pi fun _ : Fin 3 ↦ π) := by
    rw [← hmp.map_eq] at hm3 ⊢; exact (integral_map hmp.measurable.aemeasurable hm3).symm
  exact hmap.trans (advantageCorrelation_num_eq_variance hf_skew hf_mem)

lemma competitiveEdgeFlow_integrable_norm_sq {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    Integrable (fun X : V → Ω ↦ ‖competitiveEdgeFlow G X f‖ ^ 2) (Measure.pi fun _ : V ↦ π) := by
  rw [show (fun X : V → Ω ↦ ‖competitiveEdgeFlow G X f‖ ^ 2) = fun X ↦
      ∑ d : G.Dart, f (X d.fst) (X d.snd) ^ 2 from funext fun X ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [competitiveEdgeFlow_apply, Real.norm_eq_abs]]
  exact integrable_finsetSum _ fun d _ ↦
    (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π d.adj.ne)).integrable_sq

private lemma edgeFlow_proj_integrable_norm_sq {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π))
    (S : Submodule ℝ (EuclideanSpace ℝ G.Dart)) :
    Integrable (fun X : V → Ω ↦ ‖S.starProjection (competitiveEdgeFlow G X f)‖ ^ 2)
      (Measure.pi fun _ : V ↦ π) := by
  classical
  have hmeas : AEStronglyMeasurable (fun X : V → Ω ↦ competitiveEdgeFlow G X f)
      (Measure.pi fun _ : V ↦ π) := by
    rw [show (fun X : V → Ω ↦ competitiveEdgeFlow G X f) = fun X ↦
        ∑ d : G.Dart, f (X d.fst) (X d.snd) • (WithLp.toLp 2 (Pi.single d (1 : ℝ))) from by
      ext X d; simp [competitiveEdgeFlow_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun d _ ↦
      (hf_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_pair_of_ne π d.adj.ne).quasiMeasurePreserving).smul_const _
  exact Integrable.mono' (competitiveEdgeFlow_integrable_norm_sq G π hf_mem)
    ((by fun_prop : Continuous fun F : EuclideanSpace ℝ G.Dart ↦
      ‖S.starProjection F‖ ^ 2).comp_aestronglyMeasurable hmeas)
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le _) 2)

lemma edgeFlowCyclic_integrable_norm_sq {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (_hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    Integrable (fun X : V → Ω ↦ ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2)
      (Measure.pi fun _ : V ↦ π) := by
  simpa [G.edgeFlowCyclic_def] using
    edgeFlow_proj_integrable_norm_sq G π hf_mem G.edgeFlowCyclicSubspace

lemma edgeFlowTransitive_integrable_norm_sq {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (_hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    Integrable (fun X : V → Ω ↦ ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2)
      (Measure.pi fun _ : V ↦ π) := by
  simpa [G.edgeFlowTransitive_def] using
    edgeFlow_proj_integrable_norm_sq G π hf_mem G.edgeFlowTransitiveSubspace

/-- Expected squared norm of the competitive edge flow on an arbitrary finite graph `G`. -/
theorem expected_edgeFlow_norm_sq_eq {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ X : V → Ω, ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ : V ↦ π) =
      (Fintype.card G.Dart : ℝ) *
        ∫ p : Fin 2 → Ω, f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  rw [show (fun X : V → Ω ↦ ‖competitiveEdgeFlow G X f‖ ^ 2) = fun X ↦
      ∑ d : G.Dart, f (X d.fst) (X d.snd) ^ 2 from funext fun X ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [competitiveEdgeFlow_apply, Real.norm_eq_abs],
    integral_finsetSum (f := fun (d : G.Dart) (X : V → Ω) ↦ f (X d.fst) (X d.snd) ^ 2)
      Finset.univ fun d _ ↦
      (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π d.adj.ne)).integrable_sq]
  simp_rw [show ∀ d : G.Dart, ∫ X : V → Ω, f (X d.fst) (X d.snd) ^ 2 ∂(Measure.pi fun _ : V ↦ π) =
      ∫ p : Fin 2 → Ω, f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ π) from fun d ↦
    (integral_pair_eq π d.adj.ne hf_mem.integrable_sq.aestronglyMeasurable).trans
      (integral_finTwo_eq_prod π (fun x y ↦ f x y ^ 2)).symm]; simp

/-- Universal upper bound on expected cyclic edge-flow energy for any finite graph `G`:
`E[‖F_c‖^2] ≤ |D(G)| * E[h(X, Y)^2]`. -/
theorem expected_edgeFlowCyclic_norm_sq_le {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ X : V → Ω, ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2
        ∂(Measure.pi fun _ : V ↦ π) ≤
      (Fintype.card G.Dart : ℝ) *
        ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  have hh_mem := hhdCyclicResidual_memLp hf_mem
  have hpt : ∀ X : V → Ω, ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ≤
      ‖competitiveEdgeFlow G X (hhdCyclicResidual π f)‖ ^ 2 := fun X ↦ by
    let R := G.edgeFlowCoboundary (fun v ↦ -hhdMarginalRating π f (X v))
    let H := competitiveEdgeFlow G X (hhdCyclicResidual π f)
    have hR0 : G.edgeFlowCyclic R = 0 :=
      G.edgeFlowCyclic_eq_of_mem_subspace ((G.mem_edgeFlowTransitiveSubspace_iff).mpr ⟨_, rfl⟩)
        G.edgeFlowCyclicSubspace.zero_mem (add_zero R).symm
    rw [show G.edgeFlowCyclic (competitiveEdgeFlow G X f) = G.edgeFlowCyclic H by
      rw [show competitiveEdgeFlow G X f = R + H from by
        ext d; simp [competitiveEdgeFlow_apply, R, H, edgeFlowCoboundary_apply,
          hhdCyclicResidual_def]; ring,
        G.edgeFlowCyclic_def, map_add, ← G.edgeFlowCyclic_def, ← G.edgeFlowCyclic_def,
        hR0, zero_add]]
    exact G.norm_sq_edgeFlowCyclic_le (competitiveEdgeFlow_mem_edgeFlowSpace G X
      (hhdCyclicResidual_isSkewSymmetric hf_skew))
  exact (integral_mono (edgeFlowCyclic_integrable_norm_sq G π hf_skew hf_mem)
    (competitiveEdgeFlow_integrable_norm_sq G π hh_mem) hpt).trans_eq
    (expected_edgeFlow_norm_sq_eq G π hh_mem)

private def topDartEquiv (V : Type*) : (⊤ : SimpleGraph V).Dart ≃ {p : V × V // p.1 ≠ p.2} where
  toFun d := ⟨(d.fst, d.snd), d.adj.ne⟩; invFun p := ⟨p.1, p.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by cases p; rfl

private lemma norm_sq_edgeFlowCoboundary_top_of_sum_zero {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {r : V → ℝ} (hr : ∑ v : V, r v = 0) :
    ‖(⊤ : SimpleGraph V).edgeFlowCoboundary r‖ ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ v : V, r v ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_equiv (topDartEquiv V) _
      (fun p : {p : V × V // p.1 ≠ p.2} ↦ (r p.1.2 - r p.1.1) ^ 2) fun d ↦ by
    simp [topDartEquiv, edgeFlowCoboundary_apply, Real.norm_eq_abs, sq_abs],
    ← Finset.sum_subtype (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)) (by simp)
      (fun p : V × V ↦ (r p.2 - r p.1) ^ 2), Finset.sum_filter]
  have hz : ∑ v : V, ∑ w : V, 2 * (r v * r w) = 0 := by
    simp_rw [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero, mul_zero]
  simp_rw [show ∀ v w : V, (if v ≠ w then (r w - r v) ^ 2 else 0) = (r w - r v) ^ 2 from
    fun v w ↦ by split_ifs with h <;> [rfl; rw [not_not.mp h, sub_self, sq, zero_mul]],
    Fintype.sum_prod_type, show ∀ v w : V, (r w - r v) ^ 2 = r w ^ 2 + r v ^ 2 - 2 * (r v * r w)
      from fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz,
    sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [← Finset.mul_sum]; ring

private lemma card_dart_top {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (Fintype.card (⊤ : SimpleGraph V).Dart : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  have hdiag : Fintype.card {p : V × V // p.1 = p.2} = Fintype.card V :=
    Fintype.card_congr ⟨fun p ↦ p.1.1, fun v ↦ ⟨(v, v), rfl⟩,
      fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h), fun _ ↦ rfl⟩
  rw [Fintype.card_congr (topDartEquiv V),
    Fintype.card_subtype_compl (fun p : V × V ↦ p.1 = p.2), Fintype.card_prod, hdiag,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring

private lemma sum_dart_fst_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (g : V → ℝ) :
    (∑ d : G.Dart, if d.fst = u then g d.snd else 0) = ∑ v ∈ G.neighborFinset u, g v := by
  rw [← Finset.sum_filter]; exact Finset.sum_bij (fun d _ ↦ d.snd)
    (fun d hd ↦ by simpa [(Finset.mem_filter.mp hd).2] using d.adj)
    (fun _ hd₁ _ hd₂ heq ↦ by
      ext <;> [exact (Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm;
        exact heq])
    (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Exact Trait-Performance Theorem formulas on the complete graph `⊤ : SimpleGraph V`. -/
theorem expected_edgeFlow_complete_formulas {V Ω : Type*} [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    let G : SimpleGraph V := ⊤; let μ := Measure.pi fun _ : V ↦ π
    let σr := variance (hhdMarginalRating π f) π
    let eh := ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ π)
    (∫ X : V → Ω, ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * eh) ∧
    (∫ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ =
      2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * σr +
        2 * ((Fintype.card V : ℝ) - 1) * eh) := by
  classical
  intro G μ σr eh; let n : ℕ := Fintype.card V; have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hef := hhd_variance_decomposition hf_skew hf_mem
  have hFt_pt : ∀ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 =
      2 * (n : ℝ) * ∑ v : V, (-(n : ℝ)⁻¹ * ∑ w ∈ Finset.univ.erase v, f (X v) (X w)) ^ 2 :=
    fun X ↦ by
    have hmem := competitiveEdgeFlow_mem_edgeFlowSpace G X hf_skew
    rw [edgeFlowTransitive_top_eq_coboundary hmem,
      norm_sq_edgeFlowCoboundary_top_of_sum_zero (sum_completeAvgRating_eq_zero hmem)]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [completeAvgRating_def, edgeFlowDivergence_apply, show (∑ d : G.Dart,
        if d.fst = v then (competitiveEdgeFlow G X f).ofLp d else 0) =
        ∑ w ∈ Finset.univ.erase v, f (X v) (X w) from (Finset.sum_congr rfl fun d _ ↦ by
          by_cases h : d.fst = v <;> simp [h, competitiveEdgeFlow_apply]).trans
        ((sum_dart_fst_eq G v (fun w ↦ f (X v) (X w))).trans
          (Finset.sum_congr (by ext w; simp [G, ne_comm]) fun _ _ ↦ rfl))]
  have hint_wu : ∀ v : V, ∀ w ∈ Finset.univ.erase v, ∀ u ∈ Finset.univ.erase v,
      Integrable (fun X : V → Ω ↦ f (X v) (X w) * f (X v) (X u)) μ := fun v w hw u hu ↦
    (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π
      (Finset.mem_erase.mp hw).1.symm)).integrable_mul
      (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π
        (Finset.mem_erase.mp hu).1.symm))
  have hFt_eq : ∫ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ =
      2 * (n : ℝ) * ((n : ℝ) - 1) * σr + 2 * ((n : ℝ) - 1) * eh := by
    simp_rw [hFt_pt, show ∀ X : V → Ω, ∀ v : V,
        (-(n : ℝ)⁻¹ * ∑ w ∈ Finset.univ.erase v, f (X v) (X w)) ^ 2 = ((n : ℝ)⁻¹) ^ 2 *
          ∑ w ∈ Finset.univ.erase v, ∑ u ∈ Finset.univ.erase v, f (X v) (X w) * f (X v) (X u) from
      fun _ _ ↦ by rw [mul_pow, neg_sq, sq (∑ w ∈ _, _), Finset.sum_mul_sum]]
    rw [integral_const_mul, integral_finsetSum _ fun v _ ↦ (integrable_finsetSum _ fun w hw ↦
      integrable_finsetSum _ fun u hu ↦ hint_wu v w hw u hu).const_mul _]
    have hsum_v : ∀ v : V, ∫ X : V → Ω, ((n : ℝ)⁻¹) ^ 2 *
        ∑ w ∈ Finset.univ.erase v, ∑ u ∈ Finset.univ.erase v, f (X v) (X w) * f (X v) (X u) ∂μ =
        ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) * σr + ((n : ℝ) - 1) * eh) := fun v ↦ by
      rw [integral_const_mul, integral_finsetSum _ fun w hw ↦
        integrable_finsetSum _ fun u hu ↦ hint_wu v w hw u hu]; congr 1
      have hcard : (Finset.univ.erase v).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hinner : ∀ w ∈ Finset.univ.erase v,
          ∫ X : V → Ω, ∑ u ∈ Finset.univ.erase v, f (X v) (X w) * f (X v) (X u) ∂μ =
          (2 * σr + eh) + ((n : ℝ) - 2) * σr := fun w hw ↦ by
        rw [integral_finsetSum _ fun u hu ↦ hint_wu v w hw u hu, ← Finset.add_sum_erase _ _ hw]
        rw [Finset.mem_erase] at hw
        have hdiag : ∫ X : V → Ω, f (X v) (X w) * f (X v) (X w) ∂μ = 2 * σr + eh := by
          simp_rw [← sq]
          exact (integral_pair_eq π hw.1.symm hf_mem.integrable_sq.aestronglyMeasurable).trans
            ((integral_finTwo_eq_prod π (fun x y ↦ f x y ^ 2)).symm.trans hef)
        have hoff : ∀ u ∈ (Finset.univ.erase v).erase w,
            ∫ X : V → Ω, f (X v) (X w) * f (X v) (X u) ∂μ = σr := fun u hu ↦
          integral_triple_prod_eq_var π hf_skew hf_mem hw.1.symm
            (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1.symm
            (Ne.symm (Finset.mem_erase.mp hu).1)
        have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨w, Finset.mem_erase.mpr hw⟩; omega
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr hw), hcard, Nat.sub_sub, nsmul_eq_mul,
          Nat.cast_sub hn2]; norm_num
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul,
        Nat.cast_pred hn_pos]; ring
    simp_rw [hsum_v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_ne]; ring
  have hF_sum : ∫ X : V → Ω, ‖competitiveEdgeFlow G X f‖ ^ 2 ∂μ =
      ∫ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ +
        ∫ X : V → Ω, ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ := by
    rw [← integral_add (edgeFlowTransitive_integrable_norm_sq G π hf_skew hf_mem)
      (edgeFlowCyclic_integrable_norm_sq G π hf_skew hf_mem)]
    exact integral_congr_ae (Eventually.of_forall fun X ↦
      G.norm_sq_eq_edgeFlowTransitive_add_edgeFlowCyclic
        (competitiveEdgeFlow_mem_edgeFlowSpace G X hf_skew))
  have hF_val : ∫ X : V → Ω, ‖competitiveEdgeFlow G X f‖ ^ 2 ∂μ =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * σr + eh) := by
    rw [expected_edgeFlow_norm_sq_eq G π hf_mem, card_dart_top, hef]
  exact ⟨by linarith, hFt_eq⟩

/-- Exact triangle (`V = Fin 3`) cyclic edge-flow energy formula: `E[‖F_c‖^2] = 2 * E[h^2]`. -/
theorem expected_edgeFlowCyclic_finThree_formula {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) :
    ∫ X : Fin 3 → Ω,
        ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic (competitiveEdgeFlow ⊤ X f)‖ ^ 2
          ∂(Measure.pi fun _ : Fin 3 ↦ π) =
      2 * ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  simpa [Fintype.card_fin] using
    ((expected_edgeFlow_complete_formulas (V := Fin 3) π hf_skew hf_mem).1).trans (by norm_num)

/-- Lower bound on expected transitive edge-flow energy for any graph `G` containing an edge
`G.Adj u w`: `(2 * G.degree u) * Var[r(X)] ≤ E[‖F_t‖^2]`. -/
theorem expected_edgeFlowTransitive_ge_of_adj {V Ω : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {u w : V} (huw : G.Adj u w) :
    (2 * (G.degree u : ℝ)) * variance (hhdMarginalRating π f) π ≤
      ∫ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2
        ∂(Measure.pi fun _ : V ↦ π) := by
  classical
  let μ := Measure.pi fun _ : V ↦ π; let cob := G.edgeFlowCoboundary (Pi.single u (1 : ℝ))
  let σr := variance (hhdMarginalRating π f) π
  have hcob_norm : ‖cob‖ ^ 2 = 2 * (G.degree u : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsym : ∑ d : G.Dart, (if d.snd = u then (1 : ℝ) else 0) =
        ∑ d : G.Dart, (if d.fst = u then (1 : ℝ) else 0) :=
      Fintype.sum_equiv (Function.Involutive.toPerm Dart.symm Dart.symm_involutive) _ _ fun _ ↦ rfl
    simp_rw [show ∀ d : G.Dart, ‖cob d‖ ^ 2 =
        (if d.fst = u then (1 : ℝ) else 0) + (if d.snd = u then (1 : ℝ) else 0) from fun d ↦ by
      simp only [cob, edgeFlowCoboundary_apply, Pi.single_apply, Real.norm_eq_abs, sq_abs]
      by_cases h1 : d.fst = u <;> by_cases h2 : d.snd = u
      · exact absurd (h1.trans h2.symm) d.adj.ne
      all_goals simp [h1, h2], Finset.sum_add_distrib, hsym,
      sum_dart_fst_eq G u (fun _ ↦ (1 : ℝ)), Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one]; ring
  have hinner_eq : ∀ X : V → Ω, ⟪competitiveEdgeFlow G X f, cob⟫_ℝ =
      -2 * ∑ v ∈ G.neighborFinset u, f (X u) (X v) := fun X ↦ by
    rw [PiLp.inner_apply]
    have hsym : ∑ d : G.Dart, (if d.snd = u then f (X d.fst) (X d.snd) else 0) =
        -∑ d : G.Dart, (if d.fst = u then f (X d.fst) (X d.snd) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Function.Involutive.toPerm Dart.symm Dart.symm_involutive) _ _
        fun d ↦ ?_
      change (if d.snd = u then f (X d.fst) (X d.snd) else 0) =
        -(if d.snd = u then f (X d.snd) (X d.fst) else 0)
      split_ifs <;> [exact hf_skew.neg_swap (X d.snd) (X d.fst); ring]
    have hfst : ∑ d : G.Dart, (if d.fst = u then f (X d.fst) (X d.snd) else 0) =
        ∑ v ∈ G.neighborFinset u, f (X u) (X v) :=
      (Finset.sum_congr rfl fun d _ ↦ by by_cases h : d.fst = u <;> simp [h]).trans
        (sum_dart_fst_eq G u (fun v ↦ f (X u) (X v)))
    simp_rw [show ∀ d : G.Dart, ⟪competitiveEdgeFlow G X f d, cob d⟫_ℝ =
        (if d.snd = u then f (X d.fst) (X d.snd) else 0) -
          (if d.fst = u then f (X d.fst) (X d.snd) else 0) from fun d ↦ by
      simp only [cob, competitiveEdgeFlow_apply, edgeFlowCoboundary_apply, Pi.single_apply]
      change ((if d.snd = u then (1 : ℝ) else 0) - (if d.fst = u then 1 else 0)) *
        f (X d.fst) (X d.snd) = _; split_ifs <;> ring,
      Finset.sum_sub_distrib, hsym, hfst]; ring
  have hcs : ∀ X : V → Ω, ⟪competitiveEdgeFlow G X f, cob⟫_ℝ ^ 2 ≤
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 * (2 * (G.degree u : ℝ)) := fun X ↦ by
    have hc_mem := G.edgeFlowCyclic_mem (competitiveEdgeFlow G X f)
    rw [G.edgeFlowCyclicSubspace_def, Submodule.mem_inf, Submodule.mem_orthogonal] at hc_mem
    have horth : ⟪G.edgeFlowCyclic (competitiveEdgeFlow G X f), cob⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (hc_mem.1 cob
        ((G.mem_edgeFlowTransitiveSubspace_iff).mpr ⟨_, rfl⟩))
    have heq_in : ⟪competitiveEdgeFlow G X f, cob⟫_ℝ =
        ⟪G.edgeFlowTransitive (competitiveEdgeFlow G X f), cob⟫_ℝ := by
      conv_lhs => rw [← G.edgeFlowTransitive_add_edgeFlowCyclic
        (competitiveEdgeFlow_mem_edgeFlowSpace G X hf_skew)]
      rw [inner_add_left, horth, add_zero]
    rw [heq_in, ← sq_abs, ← hcob_norm]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq (by ring)
  have hint_vv' : ∀ v ∈ G.neighborFinset u, ∀ v' ∈ G.neighborFinset u,
      Integrable (fun X : V → Ω ↦ f (X u) (X v) * f (X u) (X v')) μ := fun v hv v' hv' ↦
    (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π
      (G.ne_of_adj ((G.mem_neighborFinset u v).mp hv)))).integrable_mul
      (hf_mem.comp_measurePreserving (measurePreserving_pair_of_ne π
        (G.ne_of_adj ((G.mem_neighborFinset u v').mp hv'))))
  have h_in_sq : (fun X : V → Ω ↦ ⟪competitiveEdgeFlow G X f, cob⟫_ℝ ^ 2) = fun X ↦
      4 * ∑ v ∈ G.neighborFinset u, ∑ v' ∈ G.neighborFinset u, f (X u) (X v) * f (X u) (X v') :=
    funext fun X ↦ by rw [hinner_eq, mul_pow, sq (∑ v ∈ _, _), Finset.sum_mul_sum]; ring
  have hlb_sum : (2 * (G.degree u : ℝ)) * ((2 * (G.degree u : ℝ)) * σr) ≤
      ∫ X : V → Ω, ⟪competitiveEdgeFlow G X f, cob⟫_ℝ ^ 2 ∂μ := by
    rw [h_in_sq, integral_const_mul, integral_finsetSum _ fun v hv ↦
      integrable_finsetSum _ fun v' hv' ↦ hint_vv' v hv v' hv']
    have hconst := fun x : ℝ ↦ (Finset.sum_const (s := G.neighborFinset u) x).trans
      (by rw [G.card_neighborFinset_eq_degree, nsmul_eq_mul])
    have hterm : ∀ v ∈ G.neighborFinset u, ∀ v' ∈ G.neighborFinset u,
        σr ≤ ∫ X : V → Ω, f (X u) (X v) * f (X u) (X v') ∂μ := fun v hv v' hv' ↦ by
      have huv := G.ne_of_adj ((G.mem_neighborFinset u v).mp hv)
      have huv' := G.ne_of_adj ((G.mem_neighborFinset u v').mp hv')
      by_cases heqv : v' = v
      · subst heqv; simp_rw [← sq]
        have hdiag := (integral_pair_eq π huv hf_mem.integrable_sq.aestronglyMeasurable).trans
          ((integral_finTwo_eq_prod π (fun x y ↦ f x y ^ 2)).symm.trans
            (hhd_variance_decomposition hf_skew hf_mem))
        dsimp only [Function.uncurry_apply_pair] at hdiag
        linarith [integral_nonneg (μ := Measure.pi fun _ : Fin 2 ↦ π)
          (fun p ↦ sq_nonneg (hhdCyclicResidual π f (p 0) (p 1))),
          variance_nonneg (hhdMarginalRating π f) π]
      · exact le_of_eq (integral_triple_prod_eq_var π hf_skew hf_mem huv huv' (Ne.symm heqv)).symm
    have hsum_le : (G.degree u : ℝ) * ((G.degree u : ℝ) * σr) ≤
        ∑ v ∈ G.neighborFinset u, ∫ X : V → Ω, ∑ v' ∈ G.neighborFinset u,
          f (X u) (X v) * f (X u) (X v') ∂μ := by
      rw [← hconst ((G.degree u : ℝ) * σr)]; refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [← hconst σr, integral_finsetSum _ fun v' hv' ↦ hint_vv' v hv v' hv']
      exact Finset.sum_le_sum fun v' hv' ↦ hterm v hv v' hv'
    linarith
  have hdeg_pos : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr
    (by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, by simpa using huw⟩)
  have hint_in : Integrable (fun X : V → Ω ↦ ⟪competitiveEdgeFlow G X f, cob⟫_ℝ ^ 2) μ := by
    rw [h_in_sq]; exact (integrable_finsetSum _ fun v hv ↦ integrable_finsetSum _ fun v' hv' ↦
      hint_vv' v hv v' hv').const_mul 4
  have hub_int : ∫ X : V → Ω, ⟪competitiveEdgeFlow G X f, cob⟫_ℝ ^ 2 ∂μ ≤
      (∫ X : V → Ω, ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂μ) *
        (2 * (G.degree u : ℝ)) :=
    (integral_mono hint_in ((edgeFlowTransitive_integrable_norm_sq G π hf_skew
      hf_mem).mul_const _) hcs).trans_eq (integral_mul_const _ _)
  nlinarith

end TraitPerformanceTheorem

section AsymptoticAndVariationalHelpers

private lemma tendsto_nhdsWithin_pow_zero {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun κ : ℝ ↦ κ ^ n) (𝓝[>] 0) (𝓝 0) :=
  ((continuous_pow n).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [hn])

private lemma eventually_nhdsWithin_pow_pos (n : ℕ) : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ^ n :=
  eventually_mem_nhdsWithin.mono fun _ hκ ↦ pow_pos hκ n

lemma decaysAtLeastAs_pow {n : ℕ} (hn : n ≠ 0) :
    DecaysAtLeastAs (fun κ : ℝ ↦ κ ^ n) (fun κ : ℝ ↦ κ ^ n) :=
  (decaysAtLeastAs_def _ _).mpr ⟨tendsto_nhdsWithin_pow_zero hn, eventually_nhdsWithin_pow_pos n,
    1, one_pos, eventually_mem_nhdsWithin.mono fun κ hκ ↦ by
      rw [abs_of_pos (pow_pos hκ n), one_mul]⟩

lemma decaysAtLeastAs_congr {g₁ g₂ h : ℝ → ℝ} (hg : DecaysAtLeastAs g₁ h)
    (heq : g₁ =ᶠ[𝓝[>] 0] g₂) : DecaysAtLeastAs g₂ h := by
  rw [decaysAtLeastAs_def] at hg ⊢; rcases hg with ⟨ht, hp, C, hC, hb⟩
  exact ⟨ht, hp, C, hC, by filter_upwards [hb, heq] with κ hκ h12; rwa [← h12]⟩

lemma decaysAtLeastAs_tendsto_zero {g h : ℝ → ℝ} (hg : DecaysAtLeastAs g h) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [decaysAtLeastAs_def] at hg; rcases hg with ⟨ht, _, C, _, hb⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (hb.mono fun _ hκ ↦ by simpa [Real.norm_eq_abs] using hκ)
    (by simpa using ht.const_mul C))

lemma decaysAtLeastAs_const_mul {c : ℝ} {g h : ℝ → ℝ} (hg : DecaysAtLeastAs g h) :
    DecaysAtLeastAs (fun κ ↦ c * g κ) h := by
  rw [decaysAtLeastAs_def] at hg ⊢; rcases hg with ⟨ht, hp, C, hC, hb⟩
  refine ⟨ht, hp, max 1 (|c| * C), by positivity, (hp.and hb).mono fun κ ⟨hpos, hκ⟩ ↦ ?_⟩
  rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hκ (abs_nonneg c),
    mul_le_mul_of_nonneg_right (le_max_right 1 (|c| * C)) hpos.le]

lemma decaysAtLeastAs_add {g₁ g₂ h : ℝ → ℝ} (hg₁ : DecaysAtLeastAs g₁ h)
    (hg₂ : DecaysAtLeastAs g₂ h) : DecaysAtLeastAs (fun κ ↦ g₁ κ + g₂ κ) h := by
  rw [decaysAtLeastAs_def] at hg₁ hg₂ ⊢
  rcases hg₁ with ⟨ht, hp, C₁, _, hb₁⟩; rcases hg₂ with ⟨_, _, C₂, _, hb₂⟩
  exact ⟨ht, hp, C₁ + C₂, by linarith,
    (hb₁.and hb₂).mono fun _ ⟨h₁, h₂⟩ ↦ (abs_add_le _ _).trans (by linarith)⟩

lemma decaysAtLeastAs_of_eventually_nonneg_le {g₁ g₂ h : ℝ → ℝ}
    (hle : ∀ᶠ κ in 𝓝[>] 0, 0 ≤ g₁ κ ∧ g₁ κ ≤ g₂ κ) (hg₂ : DecaysAtLeastAs g₂ h) :
    DecaysAtLeastAs g₁ h := by
  rw [decaysAtLeastAs_def] at hg₂ ⊢; rcases hg₂ with ⟨ht, hp, C, hC, hb⟩
  exact ⟨ht, hp, C, hC, (hle.and hb).mono fun κ ⟨⟨h0, h12⟩, h2b⟩ ↦ by
    rw [abs_of_nonneg h0]; exact h12.trans (h2b.trans' (le_abs_self _))⟩

lemma decaysFasterThan_congr {g₁ g₂ h : ℝ → ℝ} (hg : DecaysFasterThan g₁ h)
    (heq : g₁ =ᶠ[𝓝[>] 0] g₂) : DecaysFasterThan g₂ h := by
  rw [decaysFasterThan_def] at hg ⊢
  exact ⟨hg.1, hg.2.1, hg.2.2.congr' (heq.mono fun κ hκ ↦ by simp [hκ])⟩

lemma decaysFasterThan_of_eventually_nonneg_le {g₁ g₂ h : ℝ → ℝ}
    (hle : ∀ᶠ κ in 𝓝[>] 0, 0 ≤ g₁ κ ∧ g₁ κ ≤ g₂ κ) (hg₂ : DecaysFasterThan g₂ h) :
    DecaysFasterThan g₁ h := by
  rw [decaysFasterThan_def] at hg₂ ⊢
  refine ⟨hg₂.1, hg₂.2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg₂.2.2
    (hg₂.2.1.mono fun _ hpos ↦ div_nonneg (abs_nonneg _) hpos.le) ((hle.and hg₂.2.1).mono
      fun κ ⟨⟨h0, h12⟩, hpos⟩ ↦ by rw [abs_of_nonneg h0]
                                   exact div_le_div_of_nonneg_right (h12.trans (le_abs_self _))
                                     hpos.le)⟩

lemma decaysFasterThan_pow_two_of_pow_four {g : ℝ → ℝ}
    (hg : DecaysFasterThan g (fun κ ↦ κ ^ (4 : ℕ))) :
    DecaysFasterThan g (fun κ ↦ κ ^ (2 : ℕ)) := by
  rw [decaysFasterThan_def] at hg ⊢
  exact ⟨tendsto_nhdsWithin_pow_zero (by decide), eventually_nhdsWithin_pow_pos 2,
    (by simpa using hg.2.2.mul (tendsto_nhdsWithin_pow_zero (by decide : (2 : ℕ) ≠ 0)) :
      Tendsto (fun κ : ℝ ↦ (|g κ| / κ ^ (4 : ℕ)) * κ ^ (2 : ℕ)) (𝓝[>] 0) (𝓝 0)).congr'
    (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by field_simp [hκ.ne'])⟩

lemma decaysFasterThan_pow_two_of_decaysAtLeastAs_pow_four {g : ℝ → ℝ}
    (hg : DecaysAtLeastAs g (fun κ ↦ κ ^ (4 : ℕ))) :
    DecaysFasterThan g (fun κ ↦ κ ^ (2 : ℕ)) := by
  rw [decaysAtLeastAs_def] at hg; rcases hg with ⟨_, _, C, _, hb⟩; rw [decaysFasterThan_def]
  exact ⟨tendsto_nhdsWithin_pow_zero (by decide), eventually_nhdsWithin_pow_pos 2,
    squeeze_zero' (g := fun κ ↦ C * κ ^ 2)
      (Eventually.of_forall fun κ ↦ div_nonneg (abs_nonneg _) (sq_nonneg κ))
      ((eventually_mem_nhdsWithin.and hb).mono fun κ ⟨(hκ : 0 < κ), hle⟩ ↦ by
        rw [div_le_iff₀ (pow_pos hκ 2)]; exact hle.trans_eq (by ring))
      (by simpa using (tendsto_nhdsWithin_pow_zero (by decide : (2 : ℕ) ≠ 0)).const_mul C)⟩

lemma decaysFasterThan_add {g₁ g₂ h : ℝ → ℝ} (hg₁ : DecaysFasterThan g₁ h)
    (hg₂ : DecaysFasterThan g₂ h) : DecaysFasterThan (fun κ ↦ g₁ κ + g₂ κ) h := by
  rw [decaysFasterThan_def] at hg₁ hg₂ ⊢
  exact ⟨hg₁.1, hg₁.2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hg₁.2.2.add hg₂.2.2) (hg₁.2.1.mono fun _ hpos ↦ div_nonneg (abs_nonneg _)
      hpos.le) (hg₁.2.1.mono fun κ hpos ↦ by
        rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) hpos.le)⟩

lemma decaysFasterThan_const_mul {c : ℝ} {g h : ℝ → ℝ} (hg : DecaysFasterThan g h) :
    DecaysFasterThan (fun κ ↦ c * g κ) h := by
  rw [decaysFasterThan_def] at hg ⊢
  exact ⟨hg.1, hg.2.1, (by simpa using (tendsto_const_nhds (x := |c|)).mul hg.2.2 :
    Tendsto (fun κ : ℝ ↦ |c| * (|g κ| / h κ)) (𝓝[>] 0) (𝓝 0)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [abs_mul, mul_div_assoc])⟩

lemma decaysFasterThan_rpow_four_fifths_pow {R : ℝ → ℝ}
    (hR : DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5))) :
    DecaysFasterThan (fun κ ↦ R κ ^ 6) (fun κ ↦ κ ^ (4 : ℕ)) := by
  have h0 := hR.tendsto_zero; rw [decaysFasterThan_def] at hR ⊢
  refine ⟨tendsto_nhdsWithin_pow_zero (by decide), eventually_nhdsWithin_pow_pos 4,
    (by simpa using (hR.2.2.pow 5).mul h0.abs :
      Tendsto (fun κ : ℝ ↦ (|R κ| / κ ^ ((4 : ℝ) / 5)) ^ 5 * |R κ|) (𝓝[>] 0) (𝓝 0)).congr'
    (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)⟩
  have h5 : (κ ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) = κ ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hκ.le]; norm_num
  dsimp only; rw [abs_pow, div_pow, h5]; ring

lemma decaysFasterThan_rpow_four_fifths_pow_four {R : ℝ → ℝ}
    (hR : DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5))) :
    DecaysFasterThan (fun κ ↦ R κ ^ 4) (fun κ ↦ κ ^ (2 : ℕ)) := by
  have h0 := hR.tendsto_zero; rw [decaysFasterThan_def] at hR ⊢
  have h25 : Tendsto (fun κ : ℝ ↦ κ ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 5)).tendsto
      (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
  refine ⟨tendsto_nhdsWithin_pow_zero (by decide), eventually_nhdsWithin_pow_pos 2,
    (by simpa using ((hR.2.2.pow 3).mul h0.abs).mul h25 :
      Tendsto (fun κ : ℝ ↦ ((|R κ| / κ ^ ((4 : ℝ) / 5)) ^ 3 * |R κ|) * κ ^ ((2 : ℝ) / 5))
        (𝓝[>] 0) (𝓝 0)).congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)⟩
  have hmul : (κ ^ ((4 : ℝ) / 5)) ^ (3 : ℕ) = κ ^ (2 : ℕ) * κ ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hκ.le, ← Real.rpow_natCast κ 2,
      ← Real.rpow_add hκ]; norm_num
  dsimp only; rw [abs_pow, div_pow, hmul]
  field_simp [(Real.rpow_pos_of_pos hκ _).ne', (pow_pos hκ 2).ne']

lemma decaysFasterThan_id_rpow_four_fifths :
    DecaysFasterThan (fun κ : ℝ ↦ κ) (fun κ : ℝ ↦ κ ^ ((4 : ℝ) / 5)) := by
  rw [decaysFasterThan_def]
  have ht : ∀ r : ℝ, 0 < r → Tendsto (fun κ : ℝ ↦ κ ^ r) (𝓝[>] 0) (𝓝 0) := fun r hr ↦ by
    simpa [Real.zero_rpow hr.ne'] using
      ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨ht _ (by norm_num), eventually_mem_nhdsWithin.mono fun _ hκ ↦
    Real.rpow_pos_of_pos hκ _, (ht _ (by norm_num : (0 : ℝ) < 1 / 5)).congr'
    (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)⟩
  dsimp only; rw [abs_of_pos hκ, eq_div_iff (Real.rpow_pos_of_pos hκ _).ne', ← Real.rpow_add hκ]
  norm_num

lemma decaysExactRate_of_sub_decaysFasterThan {g g₀ h : ℝ → ℝ}
    (hg₀ : DecaysExactRate g₀ h) (hdiff : DecaysFasterThan (fun κ ↦ g κ - g₀ κ) h) :
    DecaysExactRate g h := by
  rw [decaysExactRate_def] at hg₀ ⊢; rw [decaysFasterThan_def] at hdiff
  rcases hg₀ with ⟨ht, hp, c, C, hc, _, hb⟩
  have hsmall : ∀ᶠ κ in 𝓝[>] 0, |g κ - g₀ κ| ≤ (c / 2) * h κ :=
    (hp.and (hdiff.2.2.eventually (gt_mem_nhds (half_pos hc)))).mono fun κ ⟨hpos, hdiv⟩ ↦
      ((div_mul_cancel₀ _ hpos.ne').symm).trans_le (mul_le_mul_of_nonneg_right hdiv.le hpos.le)
  refine ⟨ht, hp, c / 2, C + c / 2, half_pos hc, by linarith, (hb.and hsmall).mono fun κ
    ⟨⟨hlo, hhi⟩, hs⟩ ↦ ?_⟩
  have h1 : |g₀ κ| ≤ |g κ| + |g κ - g₀ κ| := by
    simpa [abs_sub_comm] using abs_add_le (g κ) (g₀ κ - g κ)
  have h2 : |g κ| ≤ |g₀ κ| + |g κ - g₀ κ| := by simpa using abs_add_le (g₀ κ) (g κ - g₀ κ)
  exact ⟨by linarith, by linarith⟩

lemma decaysExactRate_not_of_decaysFasterThan {g h : ℝ → ℝ}
    (hg : DecaysFasterThan g h) : ¬ DecaysExactRate g h := fun hex ↦ by
  rw [decaysFasterThan_def] at hg; rw [decaysExactRate_def] at hex
  rcases hex with ⟨_, hp, c, _, hc, _, hb⟩
  obtain ⟨κ, hpos, ⟨hlo, _⟩, hlt⟩ := (hp.and (hb.and (hg.2.2.eventually (gt_mem_nhds hc)))).exists
  linarith [(le_div_iff₀ hpos).mpr hlo]

lemma decaysFasterThan_integral_norm_sq_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : ℝ → Measure α} {a b : ℝ → α → E} {h : ℝ → ℝ}
    (ha : ∀ᶠ κ in 𝓝[>] 0, MemLp (a κ) 2 (μ κ)) (hb : ∀ᶠ κ in 𝓝[>] 0, MemLp (b κ) 2 (μ κ))
    (hb_rate : DecaysAtLeastAs (fun κ ↦ ∫ x, ‖b κ x‖ ^ 2 ∂(μ κ)) h)
    (hdiff : DecaysFasterThan (fun κ ↦ ∫ x, ‖a κ x - b κ x‖ ^ 2 ∂(μ κ)) h) :
    DecaysFasterThan (fun κ ↦ ∫ x, ‖a κ x‖ ^ 2 ∂(μ κ) - ∫ x, ‖b κ x‖ ^ 2 ∂(μ κ)) h := by
  rw [decaysAtLeastAs_def] at hb_rate; rcases hb_rate with ⟨ht, hp, C, hC, hC_bd⟩
  rw [decaysFasterThan_def] at hdiff ⊢; refine ⟨ht, hp, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  let δ : ℝ := η / (2 * C); have hδ : 0 < δ := div_pos hη (by positivity)
  have hsmall := hdiff.2.2.eventually (gt_mem_nhds (div_pos (half_pos hη)
    (by positivity : 0 < δ⁻¹ + 1)))
  filter_upwards [ha, hb, hp, hC_bd, hsmall] with κ haκ hbκ hpos hbd hs
  have hint_a := (memLp_two_iff_integrable_sq_norm haκ.aestronglyMeasurable).mp haκ
  have hint_b := (memLp_two_iff_integrable_sq_norm hbκ.aestronglyMeasurable).mp hbκ
  have hint_d : Integrable (fun x ↦ ‖a κ x - b κ x‖ ^ 2) (μ κ) :=
    (memLp_two_iff_integrable_sq_norm (haκ.sub hbκ).aestronglyMeasurable).mp (haκ.sub hbκ)
  have hpt : ∀ x, |‖a κ x‖ ^ 2 - ‖b κ x‖ ^ 2| ≤
      δ * ‖b κ x‖ ^ 2 + (δ⁻¹ + 1) * ‖a κ x - b κ x‖ ^ 2 := fun x ↦ by
    have hsq : |‖a κ x‖ ^ 2 - ‖b κ x‖ ^ 2| = |‖a κ x‖ - ‖b κ x‖| * (‖a κ x‖ + ‖b κ x‖) := by
      rw [show ‖a κ x‖ ^ 2 - ‖b κ x‖ ^ 2 = (‖a κ x‖ - ‖b κ x‖) * (‖a κ x‖ + ‖b κ x‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have htri : ‖a κ x‖ ≤ ‖b κ x‖ + ‖a κ x - b κ x‖ := by
      simpa using norm_add_le (b κ x) (a κ x - b κ x)
    have h1 : |‖a κ x‖ ^ 2 - ‖b κ x‖ ^ 2| ≤ ‖a κ x - b κ x‖ * (2 * ‖b κ x‖ + ‖a κ x - b κ x‖) :=
      hsq ▸ mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    have h2 : 2 * ‖b κ x‖ * ‖a κ x - b κ x‖ ≤ δ * ‖b κ x‖ ^ 2 + δ⁻¹ * ‖a κ x - b κ x‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hδ]; field_simp [hδ.ne']
      nlinarith [sq_nonneg (δ * ‖b κ x‖ - ‖a κ x - b κ x‖)]
    linarith
  have hint_le : |∫ x, ‖a κ x‖ ^ 2 ∂(μ κ) - ∫ x, ‖b κ x‖ ^ 2 ∂(μ κ)| ≤
      δ * ∫ x, ‖b κ x‖ ^ 2 ∂(μ κ) + (δ⁻¹ + 1) * ∫ x, ‖a κ x - b κ x‖ ^ 2 ∂(μ κ) := by
    rw [← integral_sub hint_a hint_b, ← Real.norm_eq_abs]
    have hint_rhs : Integrable (fun x ↦ δ * ‖b κ x‖ ^ 2 + (δ⁻¹ + 1) * ‖a κ x - b κ x‖ ^ 2)
        (μ κ) := (hint_b.const_mul δ).add (hint_d.const_mul _)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_a.sub hint_b).norm
      hint_rhs fun x ↦ hpt x).trans_eq ?_)
    rw [integral_add (hint_b.const_mul δ) (hint_d.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hbd hs
  have hdiv_le : |∫ x, ‖a κ x‖ ^ 2 ∂(μ κ) - ∫ x, ‖b κ x‖ ^ 2 ∂(μ κ)| / h κ ≤
      δ * C + (δ⁻¹ + 1) * ((∫ x, ‖a κ x - b κ x‖ ^ 2 ∂(μ κ)) / h κ) := by
    rw [div_le_iff₀ hpos]
    exact (hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left hbd hδ.le) le_rfl)).trans_eq
      (by field_simp [hpos.ne'])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hpos.le)]
  have h1 : δ * C = η / 2 := by simp only [δ]; field_simp [hC.ne']
  linarith [(lt_div_iff₀' (by positivity : 0 < δ⁻¹ + 1)).mp hs]

lemma decaysFasterThan_variance_sub_of_sub {Ω : Type*} [MeasurableSpace Ω]
    {π : ℝ → Measure Ω} (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {a b : ℝ → Ω → ℝ} {h : ℝ → ℝ}
    (ha : ∀ᶠ κ in 𝓝[>] 0, MemLp (a κ) 2 (π κ)) (hb : ∀ᶠ κ in 𝓝[>] 0, MemLp (b κ) 2 (π κ))
    (hb_rate : DecaysAtLeastAs (fun κ ↦ variance (b κ) (π κ)) h)
    (hdiff : DecaysFasterThan (fun κ ↦ variance (fun x ↦ a κ x - b κ x) (π κ)) h) :
    DecaysFasterThan (fun κ ↦ variance (a κ) (π κ) - variance (b κ) (π κ)) h := by
  let ac : ℝ → Ω → ℝ := fun κ x ↦ a κ x - ∫ y, a κ y ∂(π κ)
  let bc : ℝ → Ω → ℝ := fun κ x ↦ b κ x - ∫ y, b κ y ∂(π κ)
  have hac : ∀ᶠ κ in 𝓝[>] 0, MemLp (ac κ) 2 (π κ) := (eventually_mem_nhdsWithin.and ha).mono
    fun κ ⟨hκ, haκ⟩ ↦ let _ := hprob κ hκ; haκ.sub (memLp_const _)
  have hbc : ∀ᶠ κ in 𝓝[>] 0, MemLp (bc κ) 2 (π κ) := (eventually_mem_nhdsWithin.and hb).mono
    fun κ ⟨hκ, hbκ⟩ ↦ let _ := hprob κ hκ; hbκ.sub (memLp_const _)
  have heq_a : (fun κ ↦ ∫ x, ‖ac κ x‖ ^ 2 ∂(π κ)) =ᶠ[𝓝[>] 0] fun κ ↦ variance (a κ) (π κ) :=
    ha.mono fun κ haκ ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]; exact (variance_eq_integral haκ.aemeasurable).symm
  have heq_b : (fun κ ↦ ∫ x, ‖bc κ x‖ ^ 2 ∂(π κ)) =ᶠ[𝓝[>] 0] fun κ ↦ variance (b κ) (π κ) :=
    hb.mono fun κ hbκ ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]; exact (variance_eq_integral hbκ.aemeasurable).symm
  have heq_d : (fun κ ↦ variance (fun x ↦ a κ x - b κ x) (π κ)) =ᶠ[𝓝[>] 0]
      fun κ ↦ ∫ x, ‖ac κ x - bc κ x‖ ^ 2 ∂(π κ) :=
    (eventually_mem_nhdsWithin.and (ha.and hb)).mono fun κ ⟨hκ, haκ, hbκ⟩ ↦ by
      have := hprob κ hκ
      have hd : ∀ x, ac κ x - bc κ x = (a κ x - b κ x) - ∫ y, (a κ y - b κ y) ∂(π κ) := fun x ↦ by
        simp only [ac, bc]
        rw [integral_sub (haκ.integrable one_le_two) (hbκ.integrable one_le_two)]; ring
      simp_rw [Real.norm_eq_abs, sq_abs, hd]; exact variance_eq_integral (haκ.sub hbκ).aemeasurable
  exact decaysFasterThan_congr (decaysFasterThan_integral_norm_sq_sub hac hbc
    (decaysAtLeastAs_congr hb_rate (heq_b.mono fun _ h ↦ h.symm))
    (decaysFasterThan_congr hdiff heq_d))
    ((heq_a.and heq_b).mono fun κ ⟨ha1, hb1⟩ ↦ by dsimp only at ha1 hb1 ⊢; rw [ha1, hb1])

lemma decaysFasterThan_ratio_sub {N₁ N₂ D₁ D₂ hN hD : ℝ → ℝ}
    (hN_pos : ∀ᶠ κ in 𝓝[>] 0, 0 < hN κ) (hD_pos : ∀ᶠ κ in 𝓝[>] 0, 0 < hD κ)
    (hN_diff : DecaysFasterThan (fun κ ↦ N₁ κ - N₂ κ) hN) (hN₂ : DecaysAtLeastAs N₂ hN)
    (hD_diff : DecaysFasterThan (fun κ ↦ D₁ κ - D₂ κ) hD)
    (hc : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, c * hD κ ≤ D₁ κ ∧ c * hD κ ≤ D₂ κ) :
    Tendsto (fun κ ↦ (N₁ κ / D₁ κ - N₂ κ / D₂ κ) / (hN κ / hD κ)) (𝓝[>] 0) (𝓝 0) := by
  rcases hc with ⟨c, hc_pos, hD_lb⟩; rw [decaysAtLeastAs_def] at hN₂
  rcases hN₂ with ⟨_, _, C, _, hN₂_bd⟩; rw [decaysFasterThan_def] at hN_diff hD_diff
  have ht1 : Tendsto (fun κ ↦ ((N₁ κ - N₂ κ) / hN κ) / (D₁ κ / hD κ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hN_diff.2.2.mul_const c⁻¹)
    filter_upwards [hN_pos, hD_pos, hD_lb] with κ hNp hDp ⟨h1, _⟩
    have hd1 : c ≤ D₁ κ / hD κ := (le_div_iff₀ hDp).mpr h1
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, abs_of_pos (hc_pos.trans_le hd1), abs_div,
      abs_of_pos hNp]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos hd1) (div_nonneg (abs_nonneg _) hNp.le)
  have ht2 : Tendsto (fun κ ↦ (N₂ κ / hN κ) * ((D₂ κ - D₁ κ) / hD κ) /
      ((D₁ κ / hD κ) * (D₂ κ / hD κ))) (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun κ ↦ (|N₂ κ| / hN κ) * (|D₁ κ - D₂ κ| / hD κ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := C)).mul hD_diff.2.2)
      filter_upwards [hN_pos, hD_pos, hN₂_bd] with κ hNp hDp hN2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hNp.le),
        abs_of_nonneg (div_nonneg (abs_nonneg _) hDp.le)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hNp).mpr hN2)
        (div_nonneg (abs_nonneg _) hDp.le)
    refine squeeze_zero_norm' ?_ (by simpa using hnum.mul_const (c ^ 2)⁻¹)
    filter_upwards [hN_pos, hD_pos, hD_lb] with κ hNp hDp ⟨h1, h2⟩
    have hcp : c ^ 2 ≤ (D₁ κ / hD κ) * (D₂ κ / hD κ) := by
      nlinarith only [hc_pos, (le_div_iff₀ hDp).mpr h1, (le_div_iff₀ hDp).mpr h2]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_div, abs_div, abs_div, abs_div,
      abs_sub_comm (D₂ κ) (D₁ κ), abs_of_pos hNp, abs_of_pos hDp,
      abs_of_pos ((mul_pos hc_pos hDp).trans_le h1),
      abs_of_pos ((mul_pos hc_pos hDp).trans_le h2), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hc_pos) hcp) (by positivity)
  have hsum : Tendsto (fun κ ↦ ((N₁ κ - N₂ κ) / hN κ) / (D₁ κ / hD κ) +
      (N₂ κ / hN κ) * ((D₂ κ - D₁ κ) / hD κ) / ((D₁ κ / hD κ) * (D₂ κ / hD κ)))
      (𝓝[>] 0) (𝓝 0) := by simpa using ht1.add ht2
  refine hsum.congr' ?_
  filter_upwards [hN_pos, hD_pos, hD_lb] with κ hNp hDp ⟨h1, h2⟩
  field_simp [hNp.ne', hDp.ne', ((mul_pos hc_pos hDp).trans_le h1).ne',
    ((mul_pos hc_pos hDp).trans_le h2).ne']; ring

/-- Variational HHD orthogonality identity for subtracting any potential difference
`u(x) - u(y)`. -/
theorem hhd_variational_identity {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {u : Ω → ℝ} (hu : MemLp u 2 π) :
    let φ : Ω → Ω → ℝ := fun x y ↦ f x y - (u x - u y)
    ∫ p : Fin 2 → Ω, φ (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ π) =
      2 * variance (fun x ↦ hhdMarginalRating π f x - (u x - ∫ y, u y ∂π)) π +
        ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  intro φ
  have hφ_skew : IsSkewSymmetric φ := isSkewSymmetric_iff.mpr fun x y ↦ by
    simp only [φ, hf_skew.neg_swap x y]; ring
  have hdecomp := hhd_variance_decomposition hφ_skew (hf_mem.sub (memLp_sub_prod π hu))
  have hr_ae : hhdMarginalRating π φ =ᵐ[π]
      fun x ↦ hhdMarginalRating π f x - (u x - ∫ y, u y ∂π) := by
    have hf_int := hf_mem.integrable one_le_two; have hu_int := hu.integrable one_le_two
    filter_upwards [hf_int.prod_right_ae] with x hfx
    rw [hhdMarginalRating_def, hhdMarginalRating_def]; simp only [φ]
    rw [integral_sub (f := fun y ↦ f x y) (g := fun y ↦ u x - u y) hfx
        ((integrable_const (u x)).sub hu_int),
      integral_sub (f := fun _ ↦ u x) (integrable_const _) hu_int,
      integral_const, probReal_univ, one_smul]
  have hh_ae : (fun p : Fin 2 → Ω ↦ hhdCyclicResidual π φ (p 0) (p 1) ^ 2) =ᵐ[Measure.pi fun _ ↦ π]
      (fun p : Fin 2 → Ω ↦ hhdCyclicResidual π f (p 0) (p 1) ^ 2) := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 2 ↦ π) 0).quasiMeasurePreserving.ae hr_ae,
      (measurePreserving_eval (fun _ : Fin 2 ↦ π) 1).quasiMeasurePreserving.ae hr_ae] with p hp0 hp1
    simp only [hhdCyclicResidual_def, φ] at hp0 hp1 ⊢; rw [hp0, hp1]; ring
  rw [hdecomp, variance_congr hr_ae, integral_congr_ae hh_ae]

/-- Variational optimality of the HHD cyclic residual: `E[h^2] ≤ E[(f - (u(X) - u(Y)))^2]`. -/
theorem hhd_variational_le {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf_skew : IsSkewSymmetric f)
    (hf_mem : MemLp (Function.uncurry f) 2 (π.prod π)) {u : Ω → ℝ} (hu : MemLp u 2 π) :
    ∫ p : Fin 2 → Ω, hhdCyclicResidual π f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ π) ≤
      ∫ p : Fin 2 → Ω, (f (p 0) (p 1) - (u (p 0) - u (p 1))) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ π) := by
  have hv := variance_nonneg (fun x ↦ hhdMarginalRating π f x - (u x - ∫ y, u y ∂π)) π
  linarith [hhd_variational_identity hf_skew hf_mem hu]

lemma eventually_nonneg_of_tail_prob {α : Type*} [MeasurableSpace α]
    {π : ℝ → Measure α} {R : ℝ → ℝ} {d : α → ℝ} (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    (hp : DecaysFasterThan (fun κ ↦ (π κ {x | R κ < d x}).toReal) (fun κ ↦ κ ^ (4 : ℕ)))
    (hd : ∀ x, 0 ≤ d x) : ∀ᶠ κ in 𝓝[>] 0, 0 ≤ R κ := by
  rw [decaysFasterThan_def] at hp
  filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    hp.2.2.eventually (gt_mem_nhds zero_lt_one)] with κ (hκ : 0 < κ) hκ_mem hlt
  by_contra hneg; push Not at hneg; have := hprob κ hκ
  have huniv : {x | R κ < d x} = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ hneg.trans_le (hd x)
  have h1 : (π κ {x | R κ < d x}).toReal = 1 := by simp [huniv, measure_univ]
  rw [h1, abs_one, one_div, inv_lt_one_iff₀] at hlt
  rcases hlt with hbad | hbad <;>
    [exact absurd hbad (not_le_of_gt (pow_pos hκ 4));
      linarith [pow_lt_one₀ hκ.le hκ_mem.2 (by decide : 4 ≠ 0)]]

lemma frobenius_inner_cov_lower_bound {T : ℕ}
    {π : Measure (EuclideanSpace ℝ (Fin T))} [IsProbabilityMeasure π] (hπ : MemLp id 2 π)
    {z : EuclideanSpace ℝ (Fin T)} (hmean : ∫ y, y ∂π = z) (Hxy : Matrix (Fin T) (Fin T) ℝ)
    {c κ : ℝ} (hc : 0 ≤ c)
    (hlb : ∀ v, c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix π).toEuclideanLin v⟫_ℝ) :
    c ^ 2 * κ ^ 4 * ‖Hxy‖ ^ 2 ≤ ⟪Hxy * TauCeti.covMatrix π, TauCeti.covMatrix π * Hxy⟫_ℝ := by
  rw [← integral_quad_cyclic_eq_frobenius_inner hπ hmean Hxy]
  have hc2 := hπ.sub (memLp_const z)
  have hsq2 : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hc2.aestronglyMeasurable).mp hc2
  have hsq_int : Integrable (fun q : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
      ⟪q.1 - z, Hxy.toEuclideanLin (q.2 - z)⟫_ℝ ^ 2) (π.prod π) := by
    refine Integrable.mono' ((hsq2.mul_prod hsq2).const_mul (‖Hxy‖ ^ 2)) (by fun_prop)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_inner_toEuclideanLin_le Hxy _ _) 2).trans_eq
      (by ring)
  rw [integral_finTwo_eq_iter π (fun x y ↦ ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ ^ 2) hsq_int]
  have hinner : ∀ x, c * κ ^ 2 * ‖Hxyᵀ.toEuclideanLin (x - z)‖ ^ 2 ≤
      ∫ y, ⟪x - z, Hxy.toEuclideanLin (y - z)⟫_ℝ ^ 2 ∂π := fun x ↦ by
    simp_rw [inner_toEuclideanLin_eq_transpose Hxy (x - z)]
    rw [integral_inner_covMatrix_apply hπ hmean _]; exact hlb _
  have hnorm_sum : ∀ x, ‖Hxyᵀ.toEuclideanLin (x - z)‖ ^ 2 =
      ∑ i : Fin T, ⟪Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)), x - z⟫_ℝ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Hxyᵀ.toEuclideanLin (x - z)) i = ⟪EuclideanSpace.single i (1 : ℝ),
        Hxyᵀ.toEuclideanLin (x - z)⟫_ℝ := by rw [PiLp.inner_apply]; simp
    rw [Real.norm_eq_abs, sq_abs, hi, inner_toEuclideanLin_eq_transpose Hxyᵀ,
      Matrix.transpose_transpose, real_inner_comm]
  have hint_t : ∀ i : Fin T, Integrable (fun x ↦
      ⟪Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)), x - z⟫_ℝ ^ 2) π := fun i ↦ by
    let v := Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))
    refine Integrable.mono' (hsq2.const_mul (‖v‖ ^ 2)) (by fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (x - z)) 2).trans_eq (by ring)
  have hint_rhs : Integrable (fun x ↦ c * κ ^ 2 * ‖Hxyᵀ.toEuclideanLin (x - z)‖ ^ 2) π := by
    simp_rw [hnorm_sum]; exact (integrable_finsetSum _ fun i _ ↦ hint_t i).const_mul _
  have heval : ∫ x, c * κ ^ 2 * ‖Hxyᵀ.toEuclideanLin (x - z)‖ ^ 2 ∂π =
      c * κ ^ 2 * ∑ i : Fin T, ⟪Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)),
        (TauCeti.covMatrix π).toEuclideanLin
          (Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))⟫_ℝ := by
    simp_rw [hnorm_sum]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_t i]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_inner_covMatrix_apply hπ hmean _
  have hcols : ∑ i : Fin T,
      ‖Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = ‖Hxy‖ ^ 2 := by
    rw [frobenius_norm_sq_real, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  calc c ^ 2 * κ ^ 4 * ‖Hxy‖ ^ 2
      = c * κ ^ 2 * ∑ i : Fin T, c * κ ^ 2 *
          ‖Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
        rw [← Finset.mul_sum, hcols]; ring
    _ ≤ c * κ ^ 2 * ∑ i : Fin T, ⟪Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)),
          (TauCeti.covMatrix π).toEuclideanLin
            (Hxy.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))⟫_ℝ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlb _) (mul_nonneg hc (sq_nonneg κ))
    _ = ∫ x, c * κ ^ 2 * ‖Hxyᵀ.toEuclideanLin (x - z)‖ ^ 2 ∂π := heval.symm
    _ ≤ _ := integral_mono hint_rhs hsq_int.integral_prod_left hinner

lemma variance_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {u : Ω → ℝ} (hu : MemLp u 2 π) : variance u π ≤ ∫ x, u x ^ 2 ∂π := by
  rw [variance_eq_sub hu]; simp only [Pi.pow_apply]; linarith only [sq_nonneg (∫ x, u x ∂π)]

lemma variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {a b : Ω → ℝ} (ha : MemLp a 2 π) (hb : MemLp b 2 π) :
    variance (fun x ↦ a x - b x) π ≤ 2 * variance a π + 2 * variance b π := by
  have hac := ha.sub (memLp_const (∫ y, a y ∂π)); have hbc := hb.sub (memLp_const (∫ y, b y ∂π))
  rw [show variance (fun x ↦ a x - b x) π =
      variance (fun x ↦ (a x - ∫ y, a y ∂π) - (b x - ∫ y, b y ∂π)) π from by
    rw [show (fun x ↦ (a x - ∫ y, a y ∂π) - (b x - ∫ y, b y ∂π)) =
        fun x ↦ a x - b x - (∫ y, a y ∂π - ∫ y, b y ∂π) from funext fun _ ↦ by ring,
      variance_sub_const (X := fun x ↦ a x - b x) (ha.sub hb).aestronglyMeasurable _]]
  have h1 : Integrable (fun x ↦ 2 * (a x - ∫ y, a y ∂π) ^ 2) π := hac.integrable_sq.const_mul 2
  have h2 : Integrable (fun x ↦ 2 * (b x - ∫ y, b y ∂π) ^ 2) π := hbc.integrable_sq.const_mul 2
  have h12 : Integrable (fun x ↦ 2 * (a x - ∫ y, a y ∂π) ^ 2 + 2 * (b x - ∫ y, b y ∂π) ^ 2) π :=
    h1.add h2
  refine (variance_le_integral_sq (hac.sub hbc)).trans ((integral_mono (hac.sub hbc).integrable_sq
    h12 fun x ↦ by dsimp only [Pi.sub_apply]
                   nlinarith only [sq_nonneg ((a x - ∫ y, a y ∂π) + (b x - ∫ y, b y ∂π))]).trans ?_)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    ← variance_eq_integral ha.aemeasurable, ← variance_eq_integral hb.aemeasurable]

lemma integral_ball_split_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (π : Measure E) [IsProbabilityMeasure π] (z : E) (R : ℝ)
    {F G : E × E → ℝ} (hF : Integrable (fun q ↦ F q ^ 2) (π.prod π)) (hG : Integrable G (π.prod π))
    (c₀ c₁ : ℝ) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hin : ∀ x ∈ Metric.closedBall z R, ∀ y ∈ Metric.closedBall z R, F (x, y) ^ 2 ≤ c₀ + G (x, y))
    (hout : ∀ q : E × E, ¬(q.1 ∈ Metric.closedBall z R ∧ q.2 ∈ Metric.closedBall z R) →
      F q ^ 2 ≤ c₁ + G q) :
    ∫ q : E × E, F q ^ 2 ∂(π.prod π) ≤
      c₀ + ∫ q : E × E, G q ∂(π.prod π) + 2 * c₁ * (π {x | R < ‖x - z‖}).toReal := by
  let S : Set E := Metric.closedBall z R
  have hSc_eq : Sᶜ = {x | R < ‖x - z‖} := by ext x; simp [S, Metric.mem_closedBall, dist_eq_norm]
  have hSc_meas : MeasurableSet Sᶜ := measurableSet_closedBall.compl
  have hi : Integrable (Sᶜ.indicator (fun _ ↦ (1 : ℝ))) π :=
    (integrable_const (1 : ℝ)).indicator hSc_meas
  have hind : Integrable (fun q : E × E ↦ c₁ * (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1 +
      Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2)) (π.prod π) :=
    ((hi.comp_fst π).add (hi.comp_snd π)).const_mul c₁
  have hdom : Integrable (fun q : E × E ↦ (c₀ + G q) + c₁ * (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1 +
      Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2)) (π.prod π) := ((integrable_const c₀).add hG).add hind
  have hpt : ∀ q : E × E, F q ^ 2 ≤ (c₀ + G q) + c₁ * (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1 +
      Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2) := fun q ↦ by
    have hnn := mul_nonneg hc₁ (add_nonneg
      (Set.indicator_nonneg (s := Sᶜ) (fun (_ : E) _ ↦ zero_le_one) q.1)
      (Set.indicator_nonneg (s := Sᶜ) (fun (_ : E) _ ↦ zero_le_one) q.2))
    by_cases hq : q.1 ∈ S ∧ q.2 ∈ S
    · linarith only [hin q.1 hq.1 q.2 hq.2, hnn]
    · have hind1 : 1 ≤ Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1 +
          Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2 := by
        rw [not_and_or] at hq; rcases hq with h1 | h2
        · linarith only [Set.indicator_of_mem (Set.mem_compl h1) (fun _ ↦ (1 : ℝ)),
            Set.indicator_nonneg (s := Sᶜ) (fun (_ : E) _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) q.2]
        · linarith only [Set.indicator_of_mem (Set.mem_compl h2) (fun _ ↦ (1 : ℝ)),
            Set.indicator_nonneg (s := Sᶜ) (fun (_ : E) _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) q.1]
      linarith only [hout q hq, mul_le_mul_of_nonneg_left hind1 hc₁, hc₀]
  refine (integral_mono hF hdom hpt).trans ?_
  have hfst : ∫ q : E × E, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1 ∂(π.prod π) =
      (π {x | R < ‖x - z‖}).toReal := by
    rw [integral_prod (fun q : E × E ↦ Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.1) (hi.comp_fst π)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_indicator hSc_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hSc_eq]
  have hsnd : ∫ q : E × E, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2 ∂(π.prod π) =
      (π {x | R < ‖x - z‖}).toReal := by
    rw [integral_prod_symm (fun q : E × E ↦ Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q.2) (hi.comp_snd π)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_indicator hSc_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hSc_eq]
  rw [integral_add (f := fun q ↦ c₀ + G q) ((integrable_const c₀).add hG) hind,
    integral_add (f := fun _ ↦ c₀) (integrable_const c₀) hG, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_add (hi.comp_fst π) (hi.comp_snd π), hfst, hsnd]
  ring_nf; rfl

lemma quad_err_closedBall {T : ℕ} {f g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    {z : EuclideanSpace ℝ (Fin T)} {r M R : ℝ} (hM : 0 ≤ M) (hR : R < r)
    (hb : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      |f x y - g x y| ≤ M * (‖x - z‖ + ‖y - z‖) ^ 3)
    {x y : EuclideanSpace ℝ (Fin T)} (hx : x ∈ Metric.closedBall z R)
    (hy : y ∈ Metric.closedBall z R) : |f x y - g x y| ≤ 8 * M * R ^ 3 := by
  have hx' : ‖x - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  refine (hb x (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hx', hR]))
    y (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hy', hR]))).trans ?_
  have h3 := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by linarith only [hx', hy'] : ‖x - z‖ + ‖y - z‖ ≤ 2 * R) 3
  nlinarith only [hM, h3]

lemma decaysAtLeastAs_edgeFlow_of_pair {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    {B : ℝ} (hB_bd : ∀ x y, |f x y| ≤ B) {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) {h : ℝ → ℝ}
    (hpair : DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h) :
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h ∧
    DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h := by
  have hF : DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h :=
    decaysAtLeastAs_of_eventually_nonneg_le
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ let _ := hprob κ hκ
        ⟨integral_nonneg fun _ ↦ sq_nonneg _,
          (expected_edgeFlow_norm_sq_eq G (π κ) (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)).le⟩)
      (decaysAtLeastAs_const_mul (c := (Fintype.card G.Dart : ℝ)) hpair)
  refine ⟨hF, decaysAtLeastAs_of_eventually_nonneg_le ?_ hF⟩
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have := hprob κ hκ; have hm := memLp_uncurry_of_bound (π κ) hf_meas B hB_bd
  exact ⟨integral_nonneg fun _ ↦ sq_nonneg _, integral_mono
    (edgeFlowTransitive_integrable_norm_sq G (π κ) hf_skew hm)
    (competitiveEdgeFlow_integrable_norm_sq G (π κ) hm) fun X ↦
      G.norm_sq_edgeFlowTransitive_le (competitiveEdgeFlow_mem_edgeFlowSpace G X hf_skew)⟩

lemma exactRate_edgeFlowCyclic_iff_Hxy_ne {T : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hGtop : G = ⊤) (hV : 3 ≤ Fintype.card V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    {B : ℝ} (hB_bd : ∀ x y, |f x y| ≤ B) {z : EuclideanSpace ℝ (Fin T)}
    {Hxy : Matrix (Fin T) (Fin T) ℝ} {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hπ_prob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) (hπ_mem2 : ∀ κ, 0 < κ → MemLp id 2 (π κ))
    (hπ_mean : ∀ κ, 0 < κ → ∫ x, x ∂(π κ) = z) (hcov : HasQuadraticCovBound π)
    (hc_cov : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ)
    (hcyc_err : DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ))) :
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
      (fun κ ↦ κ ^ (4 : ℕ)) ↔ Hxy ≠ 0 := by
  classical
  subst hGtop; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let K : ℝ := ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2)
  have hK_pos : 0 < K := by
    have h3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    nlinarith
  have hfc_eq : (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖(⊤ : SimpleGraph V).edgeFlowCyclic (competitiveEdgeFlow ⊤ X f)‖ ^ 2
        ∂(Measure.pi fun _ ↦ π κ)) =ᶠ[𝓝[>] 0]
      fun κ ↦ K * ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T), hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2
        ∂(Measure.pi fun _ ↦ π κ) :=
    eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
      have := hπ_prob κ hκ; simpa [K] using (expected_edgeFlow_complete_formulas (V := V) (π κ)
        hf_skew (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)).1
  constructor
  · intro hex h0; subst h0
    exact decaysExactRate_not_of_decaysFasterThan (decaysFasterThan_congr
      (decaysFasterThan_const_mul (c := K) (by simpa using hcyc_err))
      (hfc_eq.mono fun _ h ↦ h.symm)) hex
  · intro hne; rcases hc_cov with ⟨c, hc_pos, hcov_lb⟩
    rw [hasQuadraticCovBound_def, decaysAtLeastAs_def] at hcov; rcases hcov with ⟨_, _, C, hC, hbd⟩
    have hfrob_exact : DecaysExactRate (fun κ ↦ ⟪Hxy * TauCeti.covMatrix (π κ),
        TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) := by
      have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0); rw [decaysAtLeastAs_def] at hp4
      rw [decaysExactRate_def]
      refine ⟨hp4.1, hp4.2.1, c ^ 2 * ‖Hxy‖ ^ 2, max (c ^ 2 * ‖Hxy‖ ^ 2) (C ^ 2 * ‖Hxy‖ ^ 2),
        mul_pos (sq_pos_of_pos hc_pos) (sq_pos_of_pos (norm_pos_iff.mpr hne)), le_max_left _ _, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin, hcov_lb, hbd] with κ (hκ : 0 < κ) hlb hub
      have := hπ_prob κ hκ
      have hlo := frobenius_inner_cov_lower_bound (hπ_mem2 κ hκ) (hπ_mean κ hκ) Hxy hc_pos.le hlb
      rw [abs_of_nonneg (norm_nonneg _)] at hub
      have h4 : ‖TauCeti.covMatrix (π κ)‖ ^ 2 ≤ C ^ 2 * κ ^ 4 := by
        nlinarith only [mul_le_mul hub hub (norm_nonneg _) (mul_nonneg hC.le (sq_nonneg κ))]
      have hhi : ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ ≤
          C ^ 2 * ‖Hxy‖ ^ 2 * κ ^ 4 := (frob_inner_cov_le_norm Hxy (TauCeti.covMatrix (π κ))).trans
        ((mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans_eq (by ring))
      rw [abs_of_nonneg ((mul_nonneg (mul_nonneg (sq_nonneg c) (pow_nonneg hκ.le 4))
        (sq_nonneg ‖Hxy‖)).trans hlo)]
      exact ⟨by linarith only [hlo],
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hκ.le 4))⟩
    have hh_exact := decaysExactRate_of_sub_decaysFasterThan hfrob_exact hcyc_err
    rw [decaysExactRate_def] at hh_exact ⊢; rcases hh_exact with ⟨ht, hp', c', C', hc', hcC, hb'⟩
    refine ⟨ht, hp', K * c', K * C', mul_pos hK_pos hc', mul_le_mul_of_nonneg_left hcC hK_pos.le,
      ?_⟩
    filter_upwards [hfc_eq, hb'] with κ hfeq ⟨hlo, hhi⟩
    rw [hfeq, abs_mul, abs_of_pos hK_pos]; exact ⟨by nlinarith, by nlinarith⟩

lemma exactRates_of_var_rating {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    {B : ℝ} (hB_bd : ∀ x y, |f x y| ≤ B) {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hπ_prob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ))
    {h : ℝ → ℝ} (hr_rate : DecaysExactRate (fun κ ↦ variance (hhdMarginalRating (π κ) f) (π κ)) h)
    (hf_ub : DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h)
    (hF_ub : DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h)
    (hFt_ub : DecaysAtLeastAs (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h) :
    DecaysExactRate (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h ∧
    DecaysExactRate (fun κ ↦ ∫ X : V → EuclideanSpace ℝ (Fin T),
      ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) h := by
  obtain ⟨u, w, huw⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  have hdeg : (1 : ℝ) ≤ G.degree u := by
    exact_mod_cast (show 0 < G.degree u by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, by simpa using huw⟩)
  rw [decaysExactRate_def] at hr_rate; rcases hr_rate with ⟨ht, hp, c_r, _, hc_r, _, hrb⟩
  have exact_of : ∀ (E : ℝ → ℝ), DecaysAtLeastAs E h →
      (∀ᶠ κ in 𝓝[>] 0, 2 * variance (hhdMarginalRating (π κ) f) (π κ) ≤ E κ) →
      DecaysExactRate E h := fun E hE hlb ↦ by
    rw [decaysAtLeastAs_def] at hE; rcases hE with ⟨_, _, C, hC, hEb⟩; rw [decaysExactRate_def]
    refine ⟨ht, hp, 2 * c_r, max (2 * c_r) C, by linarith only [hc_r], le_max_left _ _, ?_⟩
    filter_upwards [hp, hrb, hlb, hEb] with κ hpos ⟨hlo, _⟩ h2r hhi
    rw [abs_of_nonneg (variance_nonneg _ _)] at hlo
    have hE_pos : 0 ≤ E κ := (mul_nonneg (by norm_num) (mul_nonneg hc_r.le hpos.le)).trans
      ((by linarith only [hlo] : 2 * (c_r * h κ) ≤ 2 * variance _ _).trans h2r)
    rw [abs_of_nonneg hE_pos]
    exact ⟨by linarith only [hlo, h2r],
      ((le_abs_self (E κ)).trans hhi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)⟩
  have hFt_lb : ∀ᶠ κ in 𝓝[>] 0, 2 * variance (hhdMarginalRating (π κ) f) (π κ) ≤
      ∫ X : V → EuclideanSpace ℝ (Fin T),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ) :=
    eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
      have := hπ_prob κ hκ
      have h1 := expected_edgeFlowTransitive_ge_of_adj G (π κ) hf_skew
        (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd) huw
      have h2 : 2 * variance (hhdMarginalRating (π κ) f) (π κ) ≤
          (2 * (G.degree u : ℝ)) * variance (hhdMarginalRating (π κ) f) (π κ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hdeg]) (variance_nonneg _ _)
      linarith only [h1, h2]
  refine ⟨exact_of _ hf_ub (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ by
      have := hπ_prob κ hκ
      rw [hhd_variance_decomposition hf_skew (memLp_uncurry_of_bound (π κ) hf_meas B hB_bd)]
      linarith only [integral_nonneg (μ := Measure.pi fun _ : Fin 2 ↦ π κ)
        (fun p ↦ sq_nonneg (hhdCyclicResidual (π κ) f (p 0) (p 1)))]),
    exact_of _ hF_ub ((eventually_mem_nhdsWithin.and hFt_lb).mono fun κ ⟨hκ, hlb⟩ ↦ by
      have := hπ_prob κ hκ; have hm := memLp_uncurry_of_bound (π κ) hf_meas B hB_bd
      exact hlb.trans (integral_mono (edgeFlowTransitive_integrable_norm_sq G (π κ) hf_skew hm)
        (competitiveEdgeFlow_integrable_norm_sq G (π κ) hm) fun X ↦
        G.norm_sq_edgeFlowTransitive_le (competitiveEdgeFlow_mem_edgeFlowSpace G X hf_skew))),
    exact_of _ hFt_ub hFt_lb⟩

lemma exactRate_epsilon_diff {T : ℕ}
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hπ_prob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ)) (hπ_mem2 : ∀ κ, 0 < κ → MemLp id 2 (π κ))
    (hπ4 : ∀ κ, 0 < κ → MemLp id 4 (π κ)) (hπ_mean : ∀ κ, 0 < κ → ∫ x, x ∂(π κ) = z)
    {hD : ℝ → ℝ} (hD_pos : ∀ᶠ κ in 𝓝[>] 0, 0 < hD κ)
    (hh_ub : DecaysAtLeastAs (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)))
    (hcyc_err : DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
      hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
      ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)))
    (hr_rate : DecaysExactRate (fun κ ↦ variance (hhdMarginalRating (π κ) f) (π κ)) hD)
    (hr₂_rate : DecaysExactRate (fun κ ↦ variance (fun x ↦
      ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) (π κ)) hD)
    (hr_diff : DecaysFasterThan (fun κ ↦ variance (hhdMarginalRating (π κ) f) (π κ) -
      variance (fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ)
        (π κ)) hD) :
    Tendsto (fun κ ↦ (momentRatioEpsilon (π κ) f -
      momentRatioEpsilon (π κ) (localQuadraticModel z g Hxx Hxy)) / (κ ^ (4 : ℕ) / hD κ))
      (𝓝[>] 0) (𝓝 0) := by
  let r₂ : EuclideanSpace ℝ (Fin T) → ℝ :=
    fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
  have hfrob_eq : (fun κ ↦ ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) =
      fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
        hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) + (-1 : ℝ) *
        ((∫ p : Fin 2 → EuclideanSpace ℝ (Fin T),
          hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
        ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) := funext fun _ ↦ by ring
  have hfrob_ub : DecaysAtLeastAs (fun κ ↦ ⟪Hxy * TauCeti.covMatrix (π κ),
      TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) :=
    hfrob_eq ▸ decaysAtLeastAs_add hh_ub (decaysAtLeastAs_const_mul hcyc_err.decaysAtLeastAs)
  rw [decaysExactRate_def] at hr_rate hr₂_rate
  rcases hr_rate with ⟨_, _, c₁, _, _, _, hb₁⟩; rcases hr₂_rate with ⟨_, _, c₂, _, _, _, hb₂⟩
  have hc_den : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, c * hD κ ≤ 2 * variance (hhdMarginalRating (π κ) f) (π κ) ∧
      c * hD κ ≤ 2 * variance r₂ (π κ) := by
    refine ⟨2 * min c₁ c₂, by positivity, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, hD_pos, hb₁, hb₂] with κ (hκ : 0 < κ) hDp h1 h2
    have := hπ_prob κ hκ; rw [abs_of_nonneg (variance_nonneg _ _)] at h1 h2
    exact ⟨by nlinarith only [min_le_left c₁ c₂, hDp, h1],
      by nlinarith only [min_le_right c₁ c₂, hDp, h2]⟩
  have hrat := decaysFasterThan_ratio_sub
    (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ pow_pos hκ 4) hD_pos
    hcyc_err hfrob_ub (decaysFasterThan_congr (decaysFasterThan_const_mul (c := 2) hr_diff)
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)) hc_den
  refine hrat.congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)
  have := hπ_prob κ hκ
  have hfq := lemma1_quadratic_centered (hπ_mem2 κ hκ) (hπ_mean κ hκ) g hHxx hHxy
  have hv_eq : variance (hhdMarginalRating (π κ) (localQuadraticModel z g Hxx Hxy)) (π κ) =
      variance r₂ (π κ) := by
    rw [show hhdMarginalRating (π κ) (localQuadraticModel z g Hxx Hxy) =
      fun x ↦ r₂ x - ∫ y, r₂ y ∂(π κ) from funext hfq.2.1]
    exact variance_sub_const ((memLp_inner_sub (hπ_mem2 κ hκ) g z).add
      (memLp_quadForm_sub (hπ4 κ hκ) z Hxx)).aestronglyMeasurable _
  simp only [momentRatioEpsilon_def, hfq.2.2.2, hv_eq]

end AsymptoticAndVariationalHelpers

end Papers.arxiv_2402_06005
