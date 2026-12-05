module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2407_11667.LimitTheorems

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Section 6.4 Finite-Degree Collapse Resolution and Quadrangle Asymptotics

This module formalizes Section 6.4 (`(6.15)–(6.27)`) of `arXiv:2407.11667` under standard Lean
axioms:
- **Expectation asymptotics (`(6.17)–(6.18)`)** in `IsFiniteDegreeTriangleRegime`.
- **Theorem 6.4 (`(6.20)`)**: joint almost-sure convergence of `avgVertexDegree` to `δ V_0 / 2` and
  divergence of `weightedTriangleCount N 0` to `+∞` on `Measure.infinitePi` along power-law
  sequences `R_N = δ N^σ, c_N = N^{1 - σ}` (`0 < σ < 1`).
- **Logarithmic collapse-resolution remark** (`R_N = δ log N, c_N = N / log N`): convergence in
  probability of `avgVertexDegree` to `δ V_0 / 2` and divergence in probability of triangles.
- **Quadrangles (`(6.25)–(6.27)`)**: expectation asymptotic `(6.26)`, counterexamples to
  literal `(6.25)` (on `K₃`) and literal `(6.27)` (empty exponent region), and the repaired
  separation theorem (`3 α + 2 β ≥ 2 ∧ 4 α + 3 β < 3`, witnessed at `α = 1 / 2, β = 1 / 4`).

## Source correspondence

`LTWT-06-26.tex`, Section 6.4 (`(6.15)–(6.27)`), Theorem 6.4.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Finite-Degree Regime and Almost-Sure Convergence (`(6.15)–(6.24)`, Theorem 6.4) -/

/-- Every `IsFiniteDegreeTriangleRegime` is automatically an `IsSparseTriangleRegime`
(`c^2 R / N^2 = (c R / N)^2 / R → δ^2 * 0 = 0`, line 3354). -/
theorem IsFiniteDegreeTriangleRegime.isSparseTriangleRegime {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {c R : ι → ℝ} {δ : ℝ} (hreg : IsFiniteDegreeTriangleRegime l n c R δ) :
    IsSparseTriangleRegime l n c R := by
  refine ⟨hreg.1, ?_⟩
  have hlim : Tendsto (fun i ↦
      (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ 2 / R i) l (𝓝 0) :=
    (hreg.2.pow 2).div_atTop hreg.1.2.2.1
  refine hlim.congr' ?_
  filter_upwards [hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hRi
  have hR0 : R i ≠ 0 := (zero_lt_one.trans_le hRi).ne'
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  field_simp [hR0, hN0]

/-- **Equation `(6.17)`**: in `IsFiniteDegreeTriangleRegime l n c R δ`, the expected half average
vertex degree `E[avgVertexDegree]` converges to `δ * profileIntegral ψ / 2`. -/
theorem tendsto_integral_avgVertexDegree_finiteDegree {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsFiniteDegreeTriangleRegime l n c R δ) :
    Tendsto (fun i ↦ ∫ G, avgVertexDegree (n i) (R i) ψ G
      ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (δ * profileIntegral ψ / 2)) := by
  have hwalk := tendsto_cumulant_openWalkCount_zero_dilute (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
    hψ (s := δ) ⟨hreg.1, hreg.2⟩
  have hV0 : diluteWalkCumulantLimitZero (profileIntegral ψ) 1 1 δ = profileIntegral ψ := by
    have hEq0 : diluteWalkCumulantLimit (fun _ ↦ profileIntegral ψ) 1 1 δ =
        diluteWalkCumulantLimit (fun _ ↦ profileIntegral ψ) 1 1 0 := by
      rw [diluteWalkCumulantLimit_def, diluteWalkCumulantLimit_def]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hT : D.IsTreeDiagram := (Finset.mem_filter.mp hD).2
      have hE1 : 1 ≤ D.graph.edgeFinset.card := D.one_le_edgeCard le_rfl le_rfl
      have hE_le : D.graph.edgeFinset.card ≤ 1 * (1 - 1) + 1 :=
        D.edgeCard_le_max le_rfl le_rfl (D.isTreeDiagram_iff.mp hT).1
      rw [show D.graph.edgeFinset.card - 1 = 0 by omega, pow_zero, pow_zero]
    rw [diluteWalkCumulantLimitZero_def, hEq0, diluteWalkCumulantLimit_zero_right le_rfl le_rfl,
      show (1 - 1 : ℕ) = 0 from rfl, pow_zero, one_mul]
  rw [hV0] at hwalk
  have hprod := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hreg.2).mul hwalk
  rw [show (1 / 2 : ℝ) * δ * profileIntegral ψ = δ * profileIntegral ψ / 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  simp_rw [avgVertexDegree_def]
  rw [integral_const_mul,
    cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_of_finite _ _)]
  field_simp [hci0.ne', hR0.ne', hN0]

/-- **Equation `(6.18)`**: in `IsFiniteDegreeTriangleRegime l n c R δ`, the expected unweighted
triangle count satisfies `(N^2 / (c^3 R^2)) E[T_{N,c,R}] → H̃^{(0, 3)} / 6`. -/
theorem tendsto_integral_weightedTriangleCount_zero_finiteDegree {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsFiniteDegreeTriangleRegime l n c R δ) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 3 * R i ^ 2)) *
        ∫ G, weightedTriangleCount (n i) 0 (R i) ψ G
          ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1)) := by
  refine (tendsto_cumulant_weightedTriangleCount_sparse (by omega : 1 ≤ 1) le_rfl hψ (Or.inl rfl)
    hreg.isSparseTriangleRegime).congr fun i ↦ ?_
  rw [cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_of_finite _ _)]

/-- Power-law concentration sequence `c(N) = (2 N + 1)^{1 - σ}` for Theorem 6.4 (`(6.15)`). -/
noncomputable def finiteDegreeConc (σ : ℝ) (N : ℕ) : ℝ :=
  ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ)

/-- Power-law interaction radius `R(N) = δ (2 N + 1)^σ` for Theorem 6.4 (`(6.15)`). -/
noncomputable def finiteDegreeRadius (δ σ : ℝ) (N : ℕ) : ℝ :=
  δ * ((Fintype.card (Vertex N) : ℝ)) ^ σ

/-- For `0 < δ` and `0 < σ < 1`, `(id, finiteDegreeConc σ, finiteDegreeRadius δ σ)` satisfies
`IsFiniteDegreeTriangleRegime atTop id ... δ`. -/
theorem isFiniteDegreeTriangleRegime_pow {δ σ : ℝ} (hδ : 0 < δ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsFiniteDegreeTriangleRegime atTop id (finiteDegreeConc σ) (finiteDegreeRadius δ σ) δ := by
  have hN : Tendsto (fun N : ℕ ↦ (Fintype.card (Vertex N) : ℝ)) atTop atTop := by
    simp_rw [vertexCard_real]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have h1s : 0 < 1 - σ := sub_pos.mpr hσ1
  have hc : Tendsto (finiteDegreeConc σ) atTop atTop :=
    (tendsto_rpow_atTop h1s).comp hN
  have hR : Tendsto (finiteDegreeRadius δ σ) atTop atTop :=
    ((tendsto_rpow_atTop hσ0).comp hN).const_mul_atTop hδ
  have hRN : Tendsto (fun N : ℕ ↦
      finiteDegreeRadius δ σ N / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun N : ℕ ↦ δ * ((Fintype.card (Vertex N) : ℝ)) ^ (σ - 1))
        atTop (𝓝 (δ * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ)).comp hN
        |>.congr fun N ↦ by dsimp [Function.comp]; rw [show -(1 - σ) = σ - 1 by ring])
    rw [mul_zero] at hneg
    refine hneg.congr fun N ↦ ?_
    unfold finiteDegreeRadius
    have hN_pos := vertexCard_pos N
    rw [mul_div_assoc, ← Real.rpow_sub_one hN_pos.ne']
  have hcN : Tendsto (fun N : ℕ ↦
      finiteDegreeConc σ N / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun N : ℕ ↦ ((Fintype.card (Vertex N) : ℝ)) ^ (-σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hσ0).comp hN
    refine hneg.congr fun N ↦ ?_
    unfold finiteDegreeConc
    have hN_pos := vertexCard_pos N
    rw [← Real.rpow_sub_one hN_pos.ne', show 1 - σ - 1 = -σ by ring]
  have hprod : Tendsto (fun N : ℕ ↦
      finiteDegreeConc σ N * finiteDegreeRadius δ σ N / (Fintype.card (Vertex N) : ℝ))
      atTop (𝓝 δ) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    unfold finiteDegreeConc finiteDegreeRadius
    have hN_pos := vertexCard_pos N
    have hadd : ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
        ((Fintype.card (Vertex N) : ℝ)) ^ σ = (Fintype.card (Vertex N) : ℝ) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    refine (calc ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
          (δ * ((Fintype.card (Vertex N) : ℝ)) ^ σ) / (Fintype.card (Vertex N) : ℝ)
        = δ * (((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
            ((Fintype.card (Vertex N) : ℝ)) ^ σ) / (Fintype.card (Vertex N) : ℝ) := by ring
      _ = δ := by rw [hadd, mul_div_cancel_right₀ δ hN_pos.ne']).symm
  exact ⟨⟨tendsto_id, hc, hR, hRN, hcN⟩, hprod⟩

private lemma ae_infinitePi_eventually_notMem
    (μ : ∀ N : ℕ, Measure (SimpleGraph (Vertex N))) [∀ N, IsProbabilityMeasure (μ N)]
    (A : ∀ N : ℕ, Set (SimpleGraph (Vertex N)))
    (hsum : Summable (fun N : ℕ ↦ (μ N).real (A N))) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N in atTop, ω N ∉ A N := by
  let B : ℕ → Set (∀ N : ℕ, SimpleGraph (Vertex N)) := fun N ↦ (Function.eval N) ⁻¹' (A N)
  have hB_meas : ∀ N : ℕ, Measure.infinitePi μ (B N) = ENNReal.ofReal ((μ N).real (A N)) :=
    fun N ↦ by
      have hmp := (measurePreserving_eval_infinitePi μ N).measure_preimage
        (MeasurableSet.of_discrete (s := A N)).nullMeasurableSet
      rw [hmp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hne_top : (∑' N : ℕ, Measure.infinitePi μ (B N)) ≠ ⊤ := by
    simp_rw [hB_meas]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  exact ae_eventually_notMem hne_top

private lemma summable_inv_vertexCard_sq :
    Summable (fun N : ℕ ↦ 1 / (Fintype.card (Vertex N) : ℝ) ^ 2) := by
  have hshift : Summable (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hshift
  have hle : ((N + 1 : ℕ) : ℝ) ≤ (Fintype.card (Vertex N) : ℝ) := by
    rw [vertexCard_real]; push_cast; linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

/-- **Theorem 6.4 (`(6.20)`)**: on the infinite product probability space
`Measure.infinitePi (fun N : ℕ ↦ erdosRenyiRadiusMeasure N (finiteDegreeConc σ N)
(finiteDegreeRadius δ σ N) ψ)` (`0 < δ`, `0 < σ < 1`), almost surely as `N → ∞`:
1. `avgVertexDegree N (finiteDegreeRadius δ σ N) ψ (ω N) → δ * profileIntegral ψ / 2`, and
2. `weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ (ω N) → +∞`. -/
theorem ae_tendsto_avgVertexDegree_and_triangleCount_pow {δ σ : ℝ} (hδ : 0 < δ)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    let μ : ∀ N : ℕ, Measure (SimpleGraph (Vertex N)) := fun N ↦
      erdosRenyiRadiusMeasure N (finiteDegreeConc σ N) (finiteDegreeRadius δ σ N) ψ
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun N : ℕ ↦ avgVertexDegree N (finiteDegreeRadius δ σ N) ψ (ω N))
        atTop (𝓝 (δ * profileIntegral ψ / 2)) ∧
      Tendsto (fun N : ℕ ↦ weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ (ω N))
        atTop atTop := by
  intro μ
  have hreg := isFiniteDegreeTriangleRegime_pow hδ hσ0 hσ1
  have h1_ae : ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun N : ℕ ↦ avgVertexDegree N (finiteDegreeRadius δ σ N) ψ (ω N))
        atTop (𝓝 (δ * profileIntegral ψ / 2)) := by
    let bY : ℕ → ℝ := fun N ↦ finiteDegreeConc σ N * finiteDegreeRadius δ σ N
    have hbY_eq : ∀ N : ℕ, bY N = δ * (Fintype.card (Vertex N) : ℝ) := fun N ↦ by
      dsimp [bY, finiteDegreeConc, finiteDegreeRadius]
      have hN_pos := vertexCard_pos N
      calc ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
            (δ * ((Fintype.card (Vertex N) : ℝ)) ^ σ)
          = δ * (((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
              ((Fintype.card (Vertex N) : ℝ)) ^ σ) := by ring
        _ = δ * (Fintype.card (Vertex N) : ℝ) := by
            rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have hbY_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ bY N :=
      (tendsto_c_mul_R_atTop hreg.1) (eventually_ge_atTop 1)
    have hcumY : ∀ k ∈ Finset.Icc 2 4, ∀ᶠ N : ℕ in atTop,
        |cumulant (openWalkCount N 1 0 (finiteDegreeRadius δ σ N) ψ) k (μ N)| ≤
          (|diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ| + 1) * bY N := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
      have hlim := (tendsto_cumulant_openWalkCount_zero_dilute (k := k) (q := 1)
        hk1 le_rfl hψ ⟨hreg.1, hreg.2⟩).abs
      filter_upwards [hlim.eventually (gt_mem_nhds
        (lt_add_one |(diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ)|)),
        hbY_ge1] with N hN hbN
      have hb_pos : 0 < bY N := zero_lt_one.trans_le hbN
      dsimp only [id] at hN
      rw [abs_mul, abs_inv, abs_of_pos hb_pos, inv_mul_lt_iff₀ hb_pos, mul_comm (bY N)] at hN
      exact hN.le
    obtain ⟨K, hK, htail⟩ := eventually_prob_abs_sub_mean_ge_le_of_cumulant_le (μ := μ)
      (X := fun N ↦ openWalkCount N 1 0 (finiteDegreeRadius δ σ N) ψ) (b := bY)
      (C := fun k ↦ |diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ| + 1) 2
      (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
      hbY_ge1 hcumY
    have hmean := tendsto_integral_avgVertexDegree_finiteDegree hψ hreg
    have hall : ∀ m : ℕ, ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N in atTop,
        |avgVertexDegree N (finiteDegreeRadius δ σ N) ψ (ω N) - δ * profileIntegral ψ / 2| <
          1 / ((m : ℝ) + 1) := fun m ↦ by
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by dsimp [ε]; positivity
      let A : ∀ N : ℕ, Set (SimpleGraph (Vertex N)) := fun N ↦
        {G | ε ≤ |avgVertexDegree N (finiteDegreeRadius δ σ N) ψ G - δ * profileIntegral ψ / 2|}
      have hA_sum : Summable (fun N : ℕ ↦ (μ N).real (A N)) := by
        have hev_le : ∀ᶠ N : ℕ in atTop,
            (μ N).real (A N) ≤
              (K * δ ^ 2 / (ε ^ 4)) * (1 / (Fintype.card (Vertex N) : ℝ) ^ 2) := by
          filter_upwards [htail, (Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε))]
            with N hN_tail hN_mean
          rw [Real.dist_eq] at hN_mean
          have hN_pos := vertexCard_pos N
          have hsub : A N ⊆ {G | ε * (Fintype.card (Vertex N) : ℝ) ≤
              |openWalkCount N 1 0 (finiteDegreeRadius δ σ N) ψ G -
                ∫ G', openWalkCount N 1 0 (finiteDegreeRadius δ σ N) ψ G' ∂(μ N)|} :=
            fun G hG ↦ by
              have hhalf : ε / 2 ≤ |avgVertexDegree N (finiteDegreeRadius δ σ N) ψ G -
                  ∫ G', avgVertexDegree N (finiteDegreeRadius δ σ N) ψ G' ∂(μ N)| := by
                have htri := abs_sub_le
                  (avgVertexDegree N (finiteDegreeRadius δ σ N) ψ G)
                  (∫ G', avgVertexDegree N (finiteDegreeRadius δ σ N) ψ G' ∂(μ N))
                  (δ * profileIntegral ψ / 2)
                change ε ≤ _ at hG
                dsimp only [μ, id] at hN_mean htri ⊢
                linarith
              simp only [avgVertexDegree_def, integral_const_mul, ← mul_sub, abs_mul,
                abs_of_pos (by positivity : 0 < 1 / (2 * (Fintype.card (Vertex N) : ℝ)))] at hhalf
              change ε * (Fintype.card (Vertex N) : ℝ) ≤ _
              have hmul := mul_le_mul_of_nonneg_left hhalf
                (by positivity : 0 ≤ 2 * (Fintype.card (Vertex N) : ℝ))
              field_simp [hN_pos.ne'] at hmul ⊢
              linarith
          calc (μ N).real (A N)
              ≤ (μ N).real {G | ε * (Fintype.card (Vertex N) : ℝ) ≤ _} := measureReal_mono hsub
            _ ≤ K * (bY N) ^ 2 / (ε * (Fintype.card (Vertex N) : ℝ)) ^ (2 * 2) :=
                hN_tail (mul_pos hε hN_pos)
            _ = (K * δ ^ 2 / ε ^ 4) * (1 / (Fintype.card (Vertex N) : ℝ) ^ 2) := by
                rw [hbY_eq N]; field_simp [hε.ne', hN_pos.ne']; ring
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_le
        rw [← summable_nat_add_iff N₀]
        exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
          (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k))
          ((summable_nat_add_iff N₀).mpr (summable_inv_vertexCard_sq.mul_left _))
      filter_upwards [ae_infinitePi_eventually_notMem μ A hA_sum] with ω hω
      exact hω.mono fun N hN ↦ lt_of_not_ge hN
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
      have hm1 : 1 / ε < (m : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hm1 |>.trans_eq (mul_comm _ _))
    exact (hω m).mono fun N hN ↦ by rw [Real.dist_eq]; exact hN.trans hm_lt
  have h2_ae : ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun N : ℕ ↦ weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ (ω N))
        atTop atTop := by
    let bT : ℕ → ℝ := fun N ↦
      (finiteDegreeConc σ N) ^ 3 * (finiteDegreeRadius δ σ N) ^ 2 /
        (Fintype.card (Vertex N) : ℝ) ^ 2
    have h1s : 0 < 1 - σ := sub_pos.mpr hσ1
    have hbT_eq : ∀ N : ℕ, bT N = δ ^ 2 * ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) := fun N ↦ by
      dsimp [bT, finiteDegreeConc, finiteDegreeRadius]
      have hN_pos := vertexCard_pos N
      have hrp : (((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ)) ^ 3 *
          (((Fintype.card (Vertex N) : ℝ)) ^ σ) ^ 2 =
          ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) *
            (Fintype.card (Vertex N) : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_add hN_pos, ← Real.rpow_natCast (Fintype.card (Vertex N) : ℝ) 2,
          ← Real.rpow_add hN_pos]
        congr 1; norm_num; ring
      calc (((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ)) ^ 3 *
            (δ * ((Fintype.card (Vertex N) : ℝ)) ^ σ) ^ 2 /
            (Fintype.card (Vertex N) : ℝ) ^ 2
          = δ ^ 2 * ((((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ)) ^ 3 *
              (((Fintype.card (Vertex N) : ℝ)) ^ σ) ^ 2) /
              (Fintype.card (Vertex N) : ℝ) ^ 2 := by ring
        _ = δ ^ 2 * ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) := by
            rw [hrp]; field_simp [hN_pos.ne']
    have hbT_atTop : Tendsto bT atTop atTop := by
      rw [show bT = fun N ↦ δ ^ 2 * ((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ) from funext hbT_eq]
      have hN : Tendsto (fun N : ℕ ↦ (Fintype.card (Vertex N) : ℝ)) atTop atTop := by
        simp_rw [vertexCard_real]
        exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
      exact ((tendsto_rpow_atTop h1s).comp hN).const_mul_atTop (sq_pos_of_pos hδ)
    have hbT_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ bT N := hbT_atTop (eventually_ge_atTop 1)
    set p : ℕ := ⌈2 / (1 - σ)⌉₊ + 1
    have hp_ge2 : (2 : ℝ) ≤ (1 - σ) * (p : ℝ) := by
      have hceil : 2 / (1 - σ) ≤ (⌈2 / (1 - σ)⌉₊ : ℝ) := Nat.le_ceil _
      have hp_cast : (⌈2 / (1 - σ)⌉₊ : ℝ) ≤ (p : ℝ) := by
        dsimp [p]; exact_mod_cast Nat.le_succ _
      have h2 := (div_le_iff₀ h1s).mp (hceil.trans hp_cast)
      linarith
    have hcumT : ∀ k ∈ Finset.Icc 2 (2 * p), ∀ᶠ N : ℕ in atTop,
        |cumulant (weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ) k (μ N)| ≤
          (|(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k| + 1) * bT N := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
      have hlim := (tendsto_cumulant_weightedTriangleCount_sparse (k := k)
        hk1 le_rfl hψ (Or.inl rfl)
        hreg.isSparseTriangleRegime).abs
      filter_upwards [hlim.eventually (gt_mem_nhds
        (lt_add_one |(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k|)), hbT_ge1] with N hN hbN
      have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
      have hinv : (Fintype.card (Vertex N) : ℝ) ^ 2 /
          ((finiteDegreeConc σ N) ^ 3 * (finiteDegreeRadius δ σ N) ^ 2) = (bT N)⁻¹ := by
        dsimp [bT]; rw [inv_div]
      dsimp only [id] at hN
      rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hb_pos), inv_mul_lt_iff₀ hb_pos,
        mul_comm (bT N)] at hN
      exact hN.le
    obtain ⟨K, hK, htail⟩ := eventually_prob_abs_sub_mean_ge_le_of_cumulant_le (μ := μ)
      (X := fun N ↦ weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ) (b := bT)
      (C := fun k ↦ |(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k| + 1) p
      (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
      hbT_ge1 hcumT
    set γ : ℝ := (1 / 18 : ℝ) * triangleFourierIntegral 0 ψ 1
    have hγ_pos : 0 < γ :=
      mul_pos (by positivity) (triangleFourierIntegral_pos hψ le_rfl (Or.inl rfl))
    have hmeanT := tendsto_integral_weightedTriangleCount_zero_finiteDegree hψ hreg
    have hev_mean : ∀ᶠ N : ℕ in atTop,
        2 * γ * bT N ≤ ∫ G, weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G ∂(μ N) := by
      have hgt : 2 * γ < (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 := by
        have h3 : (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 = 3 * γ := by dsimp [γ]; ring
        linarith
      filter_upwards [hmeanT.eventually (lt_mem_nhds hgt), hbT_ge1] with N hN hbN
      have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
      have hrew : ((Fintype.card (Vertex N) : ℝ) ^ 2 /
          ((finiteDegreeConc σ N) ^ 3 * (finiteDegreeRadius δ σ N) ^ 2)) = (bT N)⁻¹ := by
        dsimp [bT]; rw [inv_div]
      dsimp only [id] at hN
      change (((Fintype.card (Vertex N) : ℝ) ^ 2 / _) * _) > 2 * γ at hN
      rw [gt_iff_lt, hrew, lt_inv_mul_iff₀ hb_pos] at hN
      dsimp only [μ]
      linarith
    let A : ∀ N : ℕ, Set (SimpleGraph (Vertex N)) := fun N ↦
      {G | weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G < γ * bT N}
    have hA_sum : Summable (fun N : ℕ ↦ (μ N).real (A N)) := by
      have hev_le : ∀ᶠ N : ℕ in atTop,
          (μ N).real (A N) ≤
            (K / (γ ^ (2 * p) * δ ^ (2 * p))) * (1 / (Fintype.card (Vertex N) : ℝ) ^ 2) := by
        filter_upwards [htail, hev_mean, hbT_ge1] with N hN_tail hN_mean hbN
        have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
        have hsub : A N ⊆ {G | γ * bT N ≤
            |weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G -
              ∫ G', weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G' ∂(μ N)|} :=
          fun G hG ↦ by
            change _ < γ * bT N at hG
            have hneg : γ * bT N ≤
                -(weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G -
                  ∫ G', weightedTriangleCount N 0 (finiteDegreeRadius δ σ N) ψ G' ∂(μ N)) := by
              linarith
            exact hneg.trans (neg_le_abs _)
        have hN_ge1 : (1 : ℝ) ≤ (Fintype.card (Vertex N) : ℝ) := by
          rw [vertexCard_real]; linarith [Nat.cast_nonneg (α := ℝ) N]
        have hrpow_ge : (Fintype.card (Vertex N) : ℝ) ^ 2 ≤
            (((Fintype.card (Vertex N) : ℝ)) ^ (1 - σ)) ^ p := by
          rw [← Real.rpow_natCast (Fintype.card (Vertex N) : ℝ) 2,
            ← Real.rpow_natCast _ p, ← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hp_ge2
        have hbT_pow_ge : δ ^ (2 * p) * (Fintype.card (Vertex N) : ℝ) ^ 2 ≤ (bT N) ^ p := by
          rw [hbT_eq N, mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
        calc (μ N).real (A N)
            ≤ (μ N).real {G | γ * bT N ≤ _} := measureReal_mono hsub
          _ ≤ K * (bT N) ^ p / (γ * bT N) ^ (2 * p) := hN_tail (mul_pos hγ_pos hb_pos)
          _ = (K / γ ^ (2 * p)) * (1 / (bT N) ^ p) := by
              rw [mul_pow, mul_comm 2 p, pow_mul (bT N) p 2, sq (bT N ^ p)]
              field_simp [hγ_pos.ne', hb_pos.ne']
          _ ≤ (K / γ ^ (2 * p)) *
                (1 / (δ ^ (2 * p) * (Fintype.card (Vertex N) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (one_div_le_one_div_of_le (by positivity) hbT_pow_ge) (by positivity)
          _ = (K / (γ ^ (2 * p) * δ ^ (2 * p))) *
                (1 / (Fintype.card (Vertex N) : ℝ) ^ 2) := by ring
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_le
      rw [← summable_nat_add_iff N₀]
      exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k))
        ((summable_nat_add_iff N₀).mpr (summable_inv_vertexCard_sq.mul_left _))
    filter_upwards [ae_infinitePi_eventually_notMem μ A hA_sum] with ω hω
    exact tendsto_atTop_mono' atTop
      (hω.mono fun N hN ↦ le_of_not_gt hN) (hbT_atTop.const_mul_atTop hγ_pos)
  filter_upwards [h1_ae, h2_ae] with ω h1 h2 using ⟨h1, h2⟩

/-- Logarithmic collapse-resolution remark (Section 6.4, lines 3426–3428): for `0 < δ`,
`R'(N) = δ log(2 N + 1)` and `c'(N) = (2 N + 1) / log(2 N + 1)` satisfy
`IsFiniteDegreeTriangleRegime`, so `avgVertexDegree` converges in probability to `δ V_0 / 2` while
`weightedTriangleCount N 0` diverges in probability (`∀ M, P(T_N ≤ M) → 0` at rate `N / log N`). -/
theorem isFiniteDegreeTriangleRegime_and_prob_log {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    let c' : ℕ → ℝ := fun N ↦
      (Fintype.card (Vertex N) : ℝ) / Real.log (Fintype.card (Vertex N) : ℝ)
    let R' : ℕ → ℝ := fun N ↦ δ * Real.log (Fintype.card (Vertex N) : ℝ)
    let μ : ∀ N : ℕ, Measure (SimpleGraph (Vertex N)) := fun N ↦
      erdosRenyiRadiusMeasure N (c' N) (R' N) ψ
    IsFiniteDegreeTriangleRegime atTop id c' R' δ ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ (μ N).real
        {G | ε ≤ |avgVertexDegree N (R' N) ψ G - δ * profileIntegral ψ / 2|})
        atTop (𝓝 0)) ∧
    (∀ M : ℝ,
      Tendsto (fun N : ℕ ↦ (μ N).real {G | weightedTriangleCount N 0 (R' N) ψ G ≤ M})
        atTop (𝓝 0)) := by
  intro c' R' μ
  have hN : Tendsto (fun N : ℕ ↦ (Fintype.card (Vertex N) : ℝ)) atTop atTop := by
    simp_rw [vertexCard_real]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (Fintype.card (Vertex N) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN
  have hlog_div : Tendsto (fun N : ℕ ↦
      Real.log (Fintype.card (Vertex N) : ℝ) / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp hN
  have hc' : Tendsto c' atTop atTop := by
    have hpos : ∀ᶠ N : ℕ in atTop,
        0 < Real.log (Fintype.card (Vertex N) : ℝ) / (Fintype.card (Vertex N) : ℝ) := by
      filter_upwards [hN (eventually_gt_atTop 1)] with N hN1
      exact div_pos (Real.log_pos hN1) (zero_lt_one.trans hN1)
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hlog_div hpos)).congr fun N ↦ by dsimp [c']; rw [inv_div]
  have hR' : Tendsto R' atTop atTop := hlog.const_mul_atTop hδ
  have hRN' : Tendsto (fun N : ℕ ↦ R' N / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 0) := by
    simpa [R', mul_div_assoc] using hlog_div.const_mul δ
  have hcN' : Tendsto (fun N : ℕ ↦ c' N / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 0) := by
    refine hlog.inv_tendsto_atTop.congr' ?_
    filter_upwards [hN (eventually_gt_atTop 1)] with N hN1
    dsimp [c']; have hN0 : (Fintype.card (Vertex N) : ℝ) ≠ 0 := (zero_lt_one.trans hN1).ne'
    field_simp [hN0]
  have hprod' : Tendsto (fun N : ℕ ↦ c' N * R' N / (Fintype.card (Vertex N) : ℝ)) atTop (𝓝 δ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN (eventually_gt_atTop 1)] with N hN1
    dsimp [c', R']
    have hlog0 : Real.log (Fintype.card (Vertex N) : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
    have hN0 : (Fintype.card (Vertex N) : ℝ) ≠ 0 := (zero_lt_one.trans hN1).ne'
    field_simp [hlog0, hN0]
  have hreg : IsFiniteDegreeTriangleRegime atTop id c' R' δ :=
    ⟨⟨tendsto_id, hc', hR', hRN', hcN'⟩, hprod'⟩
  refine ⟨hreg, fun ε hε ↦ ?_, fun M ↦ ?_⟩
  · let bY : ℕ → ℝ := fun N ↦ c' N * R' N
    have hbY_atTop : Tendsto bY atTop atTop := tendsto_c_mul_R_atTop hreg.1
    have hbY_ge1 : ∀ᶠ N in atTop, 1 ≤ bY N := hbY_atTop (eventually_ge_atTop 1)
    have hcumY : ∀ k ∈ Finset.Icc 2 2, ∀ᶠ N in atTop,
        |cumulant (openWalkCount N 1 0 (R' N) ψ) k (μ N)| ≤
          (|diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ| + 1) * bY N := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
      have hlim := (tendsto_cumulant_openWalkCount_zero_dilute (k := k) (q := 1)
        hk1 le_rfl hψ ⟨hreg.1, hreg.2⟩).abs
      filter_upwards [hlim.eventually (gt_mem_nhds
        (lt_add_one |diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ|)),
        hbY_ge1] with N hN hbN
      have hb_pos : 0 < bY N := zero_lt_one.trans_le hbN
      dsimp only [id] at hN
      rw [abs_mul, abs_inv, abs_of_pos hb_pos, inv_mul_lt_iff₀ hb_pos, mul_comm (bY N)] at hN
      exact hN.le
    obtain ⟨K, _, htail⟩ := eventually_prob_abs_sub_mean_ge_le_of_cumulant_le (μ := μ)
      (X := fun N ↦ openWalkCount N 1 0 (R' N) ψ) (b := bY)
      (C := fun k ↦ |diluteWalkCumulantLimitZero (profileIntegral ψ) k 1 δ| + 1) 1
      (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
      hbY_ge1 hcumY
    have hmean := tendsto_integral_avgVertexDegree_finiteDegree hψ hreg
    have hdom : Tendsto (fun N : ℕ ↦
        K * (bY N / (Fintype.card (Vertex N) : ℝ)) /
          (ε ^ 2 * (Fintype.card (Vertex N) : ℝ))) atTop (𝓝 0) :=
      (hprod'.const_mul K).div_atTop (hN.const_mul_atTop (sq_pos_of_pos hε))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [htail, (Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε))]
      with N hN_tail hN_mean
    rw [Real.norm_of_nonneg measureReal_nonneg]
    rw [Real.dist_eq] at hN_mean
    have hN_pos := vertexCard_pos N
    have hsub : {G | ε ≤ |avgVertexDegree N (R' N) ψ G - δ * profileIntegral ψ / 2|} ⊆
        {G | ε * (Fintype.card (Vertex N) : ℝ) ≤
          |openWalkCount N 1 0 (R' N) ψ G -
            ∫ G', openWalkCount N 1 0 (R' N) ψ G' ∂(μ N)|} := fun G hG ↦ by
      have hhalf : ε / 2 ≤ |avgVertexDegree N (R' N) ψ G -
          ∫ G', avgVertexDegree N (R' N) ψ G' ∂(μ N)| := by
        have htri := abs_sub_le (avgVertexDegree N (R' N) ψ G)
          (∫ G', avgVertexDegree N (R' N) ψ G' ∂(μ N)) (δ * profileIntegral ψ / 2)
        change ε ≤ _ at hG
        dsimp only [μ, id] at hN_mean htri ⊢
        linarith
      simp only [avgVertexDegree_def, integral_const_mul, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (2 * (Fintype.card (Vertex N) : ℝ)))] at hhalf
      change ε * (Fintype.card (Vertex N) : ℝ) ≤ _
      have hmul := mul_le_mul_of_nonneg_left hhalf
        (by positivity : 0 ≤ 2 * (Fintype.card (Vertex N) : ℝ))
      field_simp [hN_pos.ne'] at hmul ⊢
      linarith
    calc (μ N).real {G | ε ≤ |avgVertexDegree N (R' N) ψ G - δ * profileIntegral ψ / 2|}
        ≤ (μ N).real {G | ε * (Fintype.card (Vertex N) : ℝ) ≤ _} := measureReal_mono hsub
      _ ≤ K * (bY N) ^ 1 / (ε * (Fintype.card (Vertex N) : ℝ)) ^ (2 * 1) :=
          hN_tail (mul_pos hε hN_pos)
      _ = K * (bY N / (Fintype.card (Vertex N) : ℝ)) /
            (ε ^ 2 * (Fintype.card (Vertex N) : ℝ)) := by
          field_simp [hε.ne', hN_pos.ne']; ring
  · let bT : ℕ → ℝ := fun N ↦ (c' N) ^ 3 * (R' N) ^ 2 / (Fintype.card (Vertex N) : ℝ) ^ 2
    have hbT_atTop : Tendsto bT atTop atTop := by
      refine (hc'.const_mul_atTop (sq_pos_of_pos hδ)).congr' ?_
      filter_upwards [hN (eventually_gt_atTop 1)] with N hN1
      dsimp [bT, c', R']
      have hlog0 : Real.log (Fintype.card (Vertex N) : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
      have hN0 : (Fintype.card (Vertex N) : ℝ) ≠ 0 := (zero_lt_one.trans hN1).ne'
      field_simp [hlog0, hN0]
    have hbT_ge1 : ∀ᶠ N in atTop, 1 ≤ bT N := hbT_atTop (eventually_ge_atTop 1)
    have hcumT : ∀ k ∈ Finset.Icc 2 2, ∀ᶠ N in atTop,
        |cumulant (weightedTriangleCount N 0 (R' N) ψ) k (μ N)| ≤
          (|(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k| + 1) * bT N := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
      have hlim := (tendsto_cumulant_weightedTriangleCount_sparse (k := k)
        hk1 le_rfl hψ (Or.inl rfl)
        hreg.isSparseTriangleRegime).abs
      filter_upwards [hlim.eventually (gt_mem_nhds
        (lt_add_one |(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k|)), hbT_ge1] with N hN hbN
      have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
      have hinv : (Fintype.card (Vertex N) : ℝ) ^ 2 / ((c' N) ^ 3 * (R' N) ^ 2) = (bT N)⁻¹ := by
        dsimp [bT]; rw [inv_div]
      dsimp only [id] at hN
      rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hb_pos), inv_mul_lt_iff₀ hb_pos,
        mul_comm (bT N)] at hN
      exact hN.le
    obtain ⟨K, _, htail⟩ := eventually_prob_abs_sub_mean_ge_le_of_cumulant_le (μ := μ)
      (X := fun N ↦ weightedTriangleCount N 0 (R' N) ψ) (b := bT)
      (C := fun k ↦ |(1 / 6 : ℝ) * triangleFourierIntegral 0 ψ k| + 1) 1
      (Eventually.of_forall fun _ ↦ zero_mem_interior_integrableExpSet_of_finite _ _)
      hbT_ge1 hcumT
    set γ : ℝ := (1 / 18 : ℝ) * triangleFourierIntegral 0 ψ 1
    have hγ_pos : 0 < γ :=
      mul_pos (by positivity) (triangleFourierIntegral_pos hψ le_rfl (Or.inl rfl))
    have hmeanT := tendsto_integral_weightedTriangleCount_zero_finiteDegree hψ hreg
    have hev_mean : ∀ᶠ N in atTop,
        2 * γ * bT N ≤ ∫ G, weightedTriangleCount N 0 (R' N) ψ G ∂(μ N) := by
      have hgt : 2 * γ < (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 := by
        have h3 : (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 = 3 * γ := by dsimp [γ]; ring
        linarith
      filter_upwards [hmeanT.eventually (lt_mem_nhds hgt), hbT_ge1] with N hN hbN
      have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
      have hrew : ((Fintype.card (Vertex N) : ℝ) ^ 2 / ((c' N) ^ 3 * (R' N) ^ 2)) = (bT N)⁻¹ := by
        dsimp [bT]; rw [inv_div]
      dsimp only [id] at hN
      change (((Fintype.card (Vertex N) : ℝ) ^ 2 / _) * _) > 2 * γ at hN
      rw [gt_iff_lt, hrew, lt_inv_mul_iff₀ hb_pos] at hN
      dsimp only [μ]
      linarith
    have hdom : Tendsto (fun N : ℕ ↦ (K / γ ^ 2) * (bT N)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hbT_atTop.inv_tendsto_atTop
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [htail, hev_mean, hbT_ge1,
      (hbT_atTop.const_mul_atTop hγ_pos) (eventually_gt_atTop M)] with N hN_tail hN_mean hbN hM
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hb_pos : 0 < bT N := zero_lt_one.trans_le hbN
    have hsub : {G | weightedTriangleCount N 0 (R' N) ψ G ≤ M} ⊆
        {G | γ * bT N ≤ |weightedTriangleCount N 0 (R' N) ψ G -
          ∫ G', weightedTriangleCount N 0 (R' N) ψ G' ∂(μ N)|} := fun G hG ↦ by
      change _ ≤ M at hG
      have hlt : M < γ * bT N := hM
      have hneg : γ * bT N ≤
          -(weightedTriangleCount N 0 (R' N) ψ G -
            ∫ G', weightedTriangleCount N 0 (R' N) ψ G' ∂(μ N)) := by
        linarith
      exact hneg.trans (neg_le_abs _)
    calc (μ N).real {G | weightedTriangleCount N 0 (R' N) ψ G ≤ M}
        ≤ (μ N).real {G | γ * bT N ≤ _} := measureReal_mono hsub
      _ ≤ K * (bT N) ^ 1 / (γ * bT N) ^ (2 * 1) := hN_tail (mul_pos hγ_pos hb_pos)
      _ = (K / γ ^ 2) * (bT N)⁻¹ := by
          rw [pow_one, mul_one, mul_pow]; field_simp [hγ_pos.ne', hb_pos.ne']

/-! ### 2. Quadrangle Asymptotics (`(6.25)–(6.27)`) and Discrepancy Witnesses -/

/-- **Equation `(6.26)`**: in any `IsLargeRadiusLimit l n c R`, the expected quadrangle count
satisfies `(N^3 / (c^4 R^3)) E[S_{N,c,R}] → (1 / 8) H̃^{(0, 4)}`. -/
theorem tendsto_integral_quadrangleCount_div {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) ^ 3 / (c i ^ 4 * R i ^ 3)) *
        ∫ G, quadrangleCount (n i) (R i) ψ G
          ∂(erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((1 / 8 : ℝ) * quadrangleFourierIntegral ψ)) := by
  have hc4 : (SimpleGraph.cycleGraph 4).Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    have h0 : ∀ w : Fin 4, (SimpleGraph.cycleGraph 4).Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (G := SimpleGraph.cycleGraph 4) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide) : (SimpleGraph.cycleGraph 4).Reachable 1 2)
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h0 u).symm.trans (h0 v)
  have hriem := tendsto_connectedGraph_embedding_sum_div (SimpleGraph.cycleGraph 4) hc4 hψ
    (fun _ ↦ 0) (fun _ _ ↦ Or.inl rfl) hreg.1 hreg.2.2.1
    (tendsto_div_nat_of_div_vertexCard hreg.1 hreg.2.2.2.1)
  rw [graphSpatialIntegral_quadrangle hψ, ← quadrangleFourierIntegral_eq_spatial hψ] at hriem
  have hc_pos : ∀ᶠ i in l, 0 < c i := hreg.2.1 (eventually_gt_atTop 0)
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hreg.2.2.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hedges : (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(0, 3)} := by
    ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide
  have h1 : s(0, 1) ∉ ({s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h2 : s(1, 2) ∉ ({s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h3 : s(2, 3) ∉ ({s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  refine (hriem.const_mul (1 / 8 : ℝ)).congr' ?_
  filter_upwards [hc_pos, hc_le, hreg.2.2.1 (eventually_ge_atTop 1)] with i hci hciN hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  rw [integral_quadrangleCount_eq_sum_embeddings hci0.le hciN (R i) hψ.even,
    ← Finset.mul_sum, ← vertexCard_real (n i)]
  have hsum_eq : (∑ s : Fin 4 ↪ Set.Icc (-(n i : ℤ)) (n i),
      ∏ e ∈ (SimpleGraph.cycleGraph 4).edgeFinset,
        sym2EdgeKernel 0 ψ 0 (R i) (fun v ↦ (s v : ℤ)) e) =
      ∑ s : Fin 4 ↪ Vertex (n i),
        (edgeKernel 0 ψ 0 (|((s 0 : ℝ) - (s 1 : ℝ))| / R i) *
          edgeKernel 0 ψ 0 (|((s 1 : ℝ) - (s 2 : ℝ))| / R i) *
          edgeKernel 0 ψ 0 (|((s 2 : ℝ) - (s 3 : ℝ))| / R i) *
          edgeKernel 0 ψ 0 (|((s 3 : ℝ) - (s 0 : ℝ))| / R i)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hedges, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]
    simp only [sym2EdgeKernel_mk]
    rw [abs_sub_comm ((s 0 : ℝ)) ((s 3 : ℝ))]; ring
  rw [hsum_eq]
  field_simp [hci0.ne', hR0.ne', hN0]

/-- Literal printed expression `(6.25)` with adjacent inequality condition `i₁ ≠ i₄ ∧ i₂ ≠ i₃`
instead of diagonal `i₁ ≠ i₃ ∧ i₂ ≠ i₄`. -/
noncomputable def printedQuadrangleCount (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  (1 / 8 : ℝ) * ∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n, ∑ i₄ : Vertex n,
    if i₁ ≠ i₄ ∧ i₂ ≠ i₃ then
      weightedAdjMatrix n 0 R ψ G i₁ i₂ * weightedAdjMatrix n 0 R ψ G i₂ i₃ *
        weightedAdjMatrix n 0 R ψ G i₃ i₄ * weightedAdjMatrix n 0 R ψ G i₄ i₁
    else 0

/-- **Counterexample to Literal `(6.25)` on `K₃`**: on the 3-vertex complete graph
`(⊤ : SimpleGraph (Vertex 1))` (which contains `0` 4-cycles), `quadrangleCount` vanishes while
`printedQuadrangleCount` evaluates to `9 / 4 ≠ 0`. -/
theorem printedQuadrangleCount_completeGraph_one_ne (R : ℝ) (ψ : ℝ → ℝ) :
    quadrangleCount 1 R ψ (⊤ : SimpleGraph (Vertex 1)) = 0 ∧
      printedQuadrangleCount 1 R ψ (⊤ : SimpleGraph (Vertex 1)) = 9 / 4 := by
  classical
  constructor
  · rw [quadrangleCount_def]
    have hsum0 : (∑ i₁ : Vertex 1, ∑ i₂ : Vertex 1, ∑ i₃ : Vertex 1, ∑ i₄ : Vertex 1,
        if i₁ ≠ i₃ ∧ i₂ ≠ i₄ then
          weightedAdjMatrix 1 0 R ψ (⊤ : SimpleGraph (Vertex 1)) i₁ i₂ *
            weightedAdjMatrix 1 0 R ψ (⊤ : SimpleGraph (Vertex 1)) i₂ i₃ *
            weightedAdjMatrix 1 0 R ψ (⊤ : SimpleGraph (Vertex 1)) i₃ i₄ *
            weightedAdjMatrix 1 0 R ψ (⊤ : SimpleGraph (Vertex 1)) i₄ i₁
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
        Finset.sum_eq_zero fun i₃ _ ↦ Finset.sum_eq_zero fun i₄ _ ↦ ?_
      simp only [weightedAdjMatrix_zero_eq_adjMatrix, SimpleGraph.adjMatrix_apply,
        SimpleGraph.top_adj]
      by_cases h13 : i₁ ≠ i₃ <;> by_cases h24 : i₂ ≠ i₄ <;>
        by_cases h12 : i₁ ≠ i₂ <;> by_cases h23 : i₂ ≠ i₃ <;>
        by_cases h34 : i₃ ≠ i₄ <;> by_cases h41 : i₄ ≠ i₁
      · exfalso
        have hcard4 : ({i₁, i₂, i₃, i₄} : Finset (Vertex 1)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, h41.symm]),
            Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
        have hle : ({i₁, i₂, i₃, i₄} : Finset (Vertex 1)).card ≤ Fintype.card (Vertex 1) :=
          Finset.card_le_univ _
        rw [hcard4, vertexCard 1] at hle
        omega
      all_goals simp [h13, h24, h12, h23, h34, h41]
    rw [hsum0, mul_zero]
  · unfold printedQuadrangleCount
    simp only [weightedAdjMatrix_zero_eq_adjMatrix, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj]
    let eV : Fin 3 ≃ Vertex 1 :=
      { toFun := fun i ↦ match i with
          | 0 => ⟨-1, by decide⟩
          | 1 => ⟨0, by decide⟩
          | 2 => ⟨1, by decide⟩
        invFun := fun v ↦
          if v.1 = -1 then 0 else if v.1 = 0 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨v, hv⟩ ↦ by
          rcases Set.mem_Icc.mp hv with ⟨h1, h2⟩
          ext; dsimp
          by_cases hv1 : v = -1
          · simp [hv1]
          · by_cases hv0 : v = 0
            · simp [hv0]
            · have hv2 : v = 1 := by omega
              simp [hv2] }
    have h4 : (∑ i₁ : Vertex 1, ∑ i₂ : Vertex 1, ∑ i₃ : Vertex 1, ∑ i₄ : Vertex 1,
        if i₁ ≠ i₄ ∧ i₂ ≠ i₃ then
          (if i₁ ≠ i₂ then (1 : ℝ) else 0) * (if i₂ ≠ i₃ then (1 : ℝ) else 0) *
            (if i₃ ≠ i₄ then (1 : ℝ) else 0) * (if i₄ ≠ i₁ then (1 : ℝ) else 0)
        else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          if a ≠ d ∧ b ≠ c ∧ a ≠ b ∧ c ≠ d then (1 : ℝ) else 0 := by
      rw [← eV.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← eV.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← eV.sum_comp]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← eV.sum_comp]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [eV.injective.ne_iff]
      by_cases had : a ≠ d <;> by_cases hbc : b ≠ c <;>
        by_cases hab : a ≠ b <;> by_cases hcd : c ≠ d <;>
        simp [had, hbc, hab, hcd, ne_comm]
    rw [h4]
    have hval_nat : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        if a ≠ d ∧ b ≠ c ∧ a ≠ b ∧ c ≠ d then (1 : ℕ) else 0) = 18 := by decide
    have hval := congrArg (Nat.cast (R := ℝ)) hval_nat
    push_cast at hval
    rw [hval]; norm_num

/-- **Counterexample to Literal `(6.27)`**: the printed exponent region
`0 < α ∧ 0 < β ∧ 3 α + 2 β ≥ 3 ∧ 4 α + 3 β < 1` is empty. -/
theorem not_exists_pos_printed_quadrangle_separation :
    ¬ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 3 * α + 2 * β ≥ 3 ∧ 4 * α + 3 * β < 1 := by
  rintro ⟨α, β, hα, hβ, htri, hquad⟩
  linarith

/-- **Repaired `(6.27)` Triangle-Quadrangle Separation Theorem**: the repaired exponent region
`0 < α < 1`, `0 < β < 1`, `3 α + 2 β ≥ 2`, `4 α + 3 β < 3` is non-empty (witnessed e.g. by
`α = 1 / 2, β = 1 / 4`), and for every `(α, β)` in this region, along `c_k = N_k^α, R_k = N_k^β`:
1. `(id, c, R)` satisfies `IsLargeRadiusLimit`,
2. the expected average vertex degree vanishes (`E[avgVertexDegree] → 0`),
3. the expected quadrangle count vanishes (`E[quadrangleCount] → 0`), while
4. the expected triangle count stays bounded away from `0` (`∃ c₀ > 0, ∀ᶠ k, c₀ ≤ E[T]`). -/
theorem exists_triangle_quadrangle_separation_regime {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧
      3 * (1 / 2 : ℝ) + 2 * (1 / 4 : ℝ) ≥ 2 ∧ 4 * (1 / 2 : ℝ) + 3 * (1 / 4 : ℝ) < 3) ∧
    ∀ ⦃α β : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 →
      3 * α + 2 * β ≥ 2 → 4 * α + 3 * β < 3 →
      let c : ℕ → ℝ := fun k ↦ (Fintype.card (Vertex k) : ℝ) ^ α
      let R : ℕ → ℝ := fun k ↦ (Fintype.card (Vertex k) : ℝ) ^ β
      IsLargeRadiusLimit atTop id c R ∧
      Tendsto (fun k : ℕ ↦ ∫ G, avgVertexDegree k (R k) ψ G
        ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ∫ G, quadrangleCount k (R k) ψ G
        ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ)) atTop (𝓝 0) ∧
      ∃ c₀ > 0, ∀ᶠ k : ℕ in atTop,
        c₀ ≤ ∫ G, weightedTriangleCount k 0 (R k) ψ G
          ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ) := by
  refine ⟨by norm_num, fun α β hα0 hα1 hβ0 hβ1 htri hquad ↦ ?_⟩
  intro c R
  have hN : Tendsto (fun k : ℕ ↦ (Fintype.card (Vertex k) : ℝ)) atTop atTop := by
    simp_rw [vertexCard_real]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hc : Tendsto c atTop atTop := (tendsto_rpow_atTop hα0).comp hN
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop hβ0).comp hN
  have hRN : Tendsto (fun k : ℕ ↦ R k / (Fintype.card (Vertex k) : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp hN).congr fun k ↦ ?_
    dsimp [R, Function.comp]
    rw [← Real.rpow_sub_one (vertexCard_pos k).ne', show -(1 - β) = β - 1 by ring]
  have hcN : Tendsto (fun k : ℕ ↦ c k / (Fintype.card (Vertex k) : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hN).congr fun k ↦ ?_
    dsimp [c, Function.comp]
    rw [← Real.rpow_sub_one (vertexCard_pos k).ne', show -(1 - α) = α - 1 by ring]
  have hlarge : IsLargeRadiusLimit atTop id c R := ⟨tendsto_id, hc, hR, hRN, hcN⟩
  have hab_lt1 : α + β < 1 := by linarith
  have hcR_div : Tendsto (fun k : ℕ ↦ c k * R k / (Fintype.card (Vertex k) : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab_lt1)).comp hN).congr fun k ↦ ?_
    dsimp [c, R, Function.comp]
    have hN_pos := vertexCard_pos k
    rw [← Real.rpow_add hN_pos, ← Real.rpow_sub_one hN_pos.ne',
      show -(1 - (α + β)) = α + β - 1 by ring]
  have hdeg0 := tendsto_integral_avgVertexDegree_finiteDegree hψ (δ := 0) ⟨hlarge, hcR_div⟩
  rw [zero_mul, zero_div] at hdeg0
  have hquad_norm := tendsto_integral_quadrangleCount_div hψ hlarge
  have hquad_scale : Tendsto (fun k : ℕ ↦
      (c k) ^ 4 * (R k) ^ 3 / (Fintype.card (Vertex k) : ℝ) ^ 3) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by linarith : 0 < 3 - (4 * α + 3 * β))).comp hN).congr
      fun k ↦ ?_
    dsimp [c, R, Function.comp]
    have hN_pos := vertexCard_pos k
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
    congr 1; norm_num; ring
  have hquad0 : Tendsto (fun k : ℕ ↦ ∫ G, quadrangleCount k (R k) ψ G
      ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ)) atTop (𝓝 0) := by
    have hprod := hquad_scale.mul hquad_norm
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hc (eventually_gt_atTop 0), hR (eventually_gt_atTop 0)] with k hck hRk
    have hc0 : c k ≠ 0 := hck.ne'
    have hR0 : R k ≠ 0 := hRk.ne'
    have hN0 := vertexCard_ne_zero k
    dsimp only [id]
    field_simp [hc0, hR0, hN0]
  have hsp_tri : IsSparseTriangleRegime atTop id c R := by
    refine ⟨hlarge, ?_⟩
    have h2ab : 2 * α + β < 2 := by linarith
    refine ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - (2 * α + β))).comp hN).congr fun k ↦ ?_
    dsimp [c, R, Function.comp]
    have hN_pos := vertexCard_pos k
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
    congr 1; norm_num; ring
  have htri_norm : Tendsto (fun k : ℕ ↦
      ((Fintype.card (Vertex k) : ℝ) ^ 2 / ((c k) ^ 3 * (R k) ^ 2)) *
        ∫ G, weightedTriangleCount k 0 (R k) ψ G
          ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ))
      atTop (𝓝 ((1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1)) :=
    (tendsto_cumulant_weightedTriangleCount_sparse (by omega : 1 ≤ 1) le_rfl hψ
      (Or.inl rfl) hsp_tri).congr fun k ↦ by
      dsimp only [id]
      rw [cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_of_finite _ _)]
  set c₀ : ℝ := (1 / 12 : ℝ) * triangleFourierIntegral 0 ψ 1
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by positivity) (triangleFourierIntegral_pos hψ le_rfl (Or.inl rfl))
  have hgt : c₀ < (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 := by
    have h2 : (1 / 6 : ℝ) * triangleFourierIntegral 0 ψ 1 = 2 * c₀ := by dsimp [c₀]; ring
    linarith
  refine ⟨hlarge, hdeg0, hquad0, c₀, hc₀_pos, ?_⟩
  filter_upwards [htri_norm.eventually (lt_mem_nhds hgt), hc (eventually_gt_atTop 0),
    hR (eventually_gt_atTop 0)] with k hk_lim hck hRk
  have hscale_ge1 : 1 ≤ (c k) ^ 3 * (R k) ^ 2 / (Fintype.card (Vertex k) : ℝ) ^ 2 := by
    dsimp [c, R]
    have hN_pos := vertexCard_pos k
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card (Vertex k) : ℝ) := by
      rw [vertexCard_real]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrp : (((Fintype.card (Vertex k) : ℝ)) ^ α) ^ 3 *
        (((Fintype.card (Vertex k) : ℝ)) ^ β) ^ 2 /
        (Fintype.card (Vertex k) : ℝ) ^ 2 =
        ((Fintype.card (Vertex k) : ℝ)) ^ (3 * α + 2 * β - 2) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
      congr 1; norm_num; ring
    rw [hrp]
    exact Real.one_le_rpow hN_ge1 (by linarith)
  have hpos_scale : 0 < (c k) ^ 3 * (R k) ^ 2 / (Fintype.card (Vertex k) : ℝ) ^ 2 :=
    zero_lt_one.trans_le hscale_ge1
  have hm := mul_le_mul_of_nonneg_left hk_lim.le hpos_scale.le
  have hcancel : ((c k) ^ 3 * (R k) ^ 2 / (Fintype.card (Vertex k) : ℝ) ^ 2) *
      (((Fintype.card (Vertex k) : ℝ) ^ 2 / ((c k) ^ 3 * (R k) ^ 2)) *
        ∫ G, weightedTriangleCount k 0 (R k) ψ G
          ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ)) =
      ∫ G, weightedTriangleCount k 0 (R k) ψ G
        ∂(erdosRenyiRadiusMeasure k (c k) (R k) ψ) := by
    have hc0 : c k ≠ 0 := hck.ne'
    have hR0 : R k ≠ 0 := hRk.ne'
    have hN0 := vertexCard_ne_zero k
    field_simp [hc0, hR0, hN0]
  rw [hcancel] at hm
  nlinarith

end Papers.arxiv_2407_11667
