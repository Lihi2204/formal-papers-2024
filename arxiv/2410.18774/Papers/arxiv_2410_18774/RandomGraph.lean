module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2410_18774.Algorithms
public import Papers.arxiv_2410_18774.Assumptions

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Connected-Graph Spectral Instantiations, Bernoulli Networks, and Uniform Stopping Laws

This module instantiates the standing network spectral-gap and random-topology variance assumptions
of `arXiv:2410.18774` on arbitrary connected finite simple graphs and Bernoulli random-network
models, derives exact complete-graph Laplacian eigenvalues (`a(K_n) = λ_max(K_n) = n`), constructs
a non-degenerate heterogeneous joint satisfiability witness on `K_n`, and provides the uniform
random-stopping expectation identity on `ProbabilityTheory.uniformOn Set.univ` used by the
main convergence theorems under standard Lean axioms.

## Main declarations

- **Connected-graph spectral gap and Bernoulli random-network instantiations**:
  `hasSpectralGap_graphIncidence_of_connected`, `bernoulliBoolMeasure`,
  `integrable_bernoulliBoolMeasure`, `integral_bernoulliBoolMeasure`, `uniformBoolMask`,
  `isRandomMask_uniformBoolMask`, `expectedMask_bernoulliBoolMeasure_uniformBoolMask`,
  `hasSpectralGap_bernoulliBoolMeasure`, `hasBoundedGraphVar_bernoulliBoolMeasure`.
- **Exact complete-graph Laplacian spectrum and joint intended-domain witness**:
  `lapMatrix_top_eq_smul_centeringProj`, `connected_top_fin`, `algebraicConnectivity_top_fin`,
  `maxLapEigenvalue_top_fin`, `hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure`,
  `exists_joint_assumptions_top_bernoulli`.
- **Uniform random-stopping expectation and asynchronous Bernoulli-gated gradients**:
  `integral_uniformOn_univ_fin`, `asyncStocGrad`, `hasBoundedGradVar_asyncStocGrad`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 2.1 (line 452) and Appendix A: `asyncStocGrad`,
  `hasBoundedGradVar_asyncStocGrad`.
- Section 3: `hasSpectralGap_graphIncidence_of_connected`,
  `hasSpectralGap_bernoulliBoolMeasure`, `hasBoundedGraphVar_bernoulliBoolMeasure`,
  `hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure`,
  `exists_joint_assumptions_top_bernoulli`, `integral_uniformOn_univ_fin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Connected-Graph Spectral Instantiation and Bernoulli Random Networks -/

/-- General connected-graph instantiation of `HasSpectralGap`: for any connected simple graph
`G : SimpleGraph (Fin n)` (`2 ≤ n`), orientation `D` of `G`, and diagonal weights `r` bounded in
`[r_min, r_max]` (`0 < r_min ≤ r_max`) on all oriented arcs of `D`, `graphIncidence D d` and
`maskDiag r` satisfy `HasSpectralGap` with parameters `(r_min * a(G), r_max * λ_max(G), a(G),
λ_max(G))`. -/
theorem hasSpectralGap_graphIncidence_of_connected {n d : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {D : Digraph (Fin n)} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {r_min r_max : ℝ} (hr_pos : 0 < r_min) (hr_le : r_min ≤ r_max)
    {r : (Fin n × Fin n) × Fin d → ℝ}
    (hr : ∀ (e : Fin n × Fin n) (k : Fin d), D.Adj e.1 e.2 → r_min ≤ r (e, k) ∧ r (e, k) ≤ r_max) :
    HasSpectralGap (r_min * G.algebraicConnectivity) (r_max * G.maxLapEigenvalue)
      G.algebraicConnectivity G.maxLapEigenvalue (graphIncidence D d) (maskDiag r) := by
  classical
  have hnt : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hn_pos : 0 < n := by omega
  have halg_pos : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have halg_le : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    G.algebraicConnectivity_le_maxLapEigenvalue
  let A := graphIncidence D d
  have hsymm_AA : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm_ARA : (Aᵀ * maskDiag r * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_maskDiag r).eq, Matrix.mul_assoc]
  have hgram_sandwich : ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
      G.algebraicConnectivity *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x ∧
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x ≤
          G.maxLapEigenvalue *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
    intro x; let x' := (consensusMat n d).toEuclideanLin x
    have hK_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x =
        ∑ k : Fin d, (fun i ↦ x' (i, k)) ⬝ᵥ (fun i ↦ x' (i, k)) := by
      rw [← norm_sq_toEuclideanLin_consensusMat, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [dotProduct, sq, Real.norm_eq_abs, x']
    have hAA_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x =
        ∑ k : Fin d, (fun i ↦ x' (i, k)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ x' (i, k)) := by
      have hAx : A.toEuclideanLin x = A.toEuclideanLin x' := by
        dsimp only [x', A]; rw [← toEuclideanLin_mul, graphIncidence_mul_consensusMat]
      rw [matWeightedNormSq_transpose_mul, hAx, ← matWeightedNormSq_transpose_mul,
        graphIncidence_transpose_mul_self hD, weightedNormSq_lapMatrix_kronecker]
    have hmean0 : ∀ k : Fin d, ∑ i : Fin n, x' (i, k) = 0 := fun k ↦ by
      have h0 : netAvg x' k = 0 := by
        dsimp only [x']; rw [netAvg_toEuclideanLin_consensusMat]; rfl
      rw [netAvg_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne'))
    rw [hK_eq, hAA_eq, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k _ ↦ (hG.lapMatrix_rayleigh_sandwich (hmean0 k)).2.1,
      Finset.sum_le_sum fun k _ ↦ (hG.lapMatrix_rayleigh_sandwich (hmean0 k)).2.2⟩
  have hweight_sandwich : ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
      r_min * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * maskDiag r * A)).weightedNormSq x ∧
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * maskDiag r * A)).weightedNormSq x ≤
          r_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x := by
    intro x; let y := A.toEuclideanLin x
    have hAA_sum : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq x =
        ∑ p : (Fin n × Fin n) × Fin d, (y p) ^ 2 := by
      rw [matWeightedNormSq_transpose_mul, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hARA_sum : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * maskDiag r * A)).weightedNormSq x =
        ∑ p : (Fin n × Fin n) × Fin d, r p * (y p) ^ 2 := by
      rw [matWeightedNormSq_eq_inner, Matrix.mul_assoc, toEuclideanLin_mul,
        inner_toEuclideanLin_right, Matrix.transpose_transpose, toEuclideanLin_mul,
        PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_maskDiag_apply]; dsimp only [y]; ring
    rw [hAA_sum, hARA_sum, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun ⟨e, k⟩ _ ↦ ?_, Finset.sum_le_sum fun ⟨e, k⟩ _ ↦ ?_⟩ <;>
      by_cases hadj : D.Adj e.1 e.2
    · exact mul_le_mul_of_nonneg_right (hr e k hadj).1 (sq_nonneg _)
    · have h0 : y (e, k) = 0 := by
        dsimp only [y, A]; rw [toEuclideanLin_graphIncidence_apply]; simp [hadj]
      rw [h0]; simp
    · exact mul_le_mul_of_nonneg_right (hr e k hadj).2 (sq_nonneg _)
    · have h0 : y (e, k) = 0 := by
        dsimp only [y, A]; rw [toEuclideanLin_graphIncidence_apply]; simp [hadj]
      rw [h0]; simp
  refine ⟨mul_pos hr_pos halg_pos,
    mul_le_mul hr_le halg_le halg_pos.le (hr_pos.le.trans hr_le), halg_pos, halg_le, ?_, ?_, ?_, ?_⟩
  · rw [matrix_le_iff_matWeightedNormSq_le ((isSymm_consensusMat n d).smul _) hsymm_ARA]
    intro x; rw [matWeightedNormSq_smul_mat, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hgram_sandwich x).1 hr_pos.le).trans (hweight_sandwich x).1
  · rw [matrix_le_iff_matWeightedNormSq_le hsymm_ARA ((isSymm_consensusMat n d).smul _)]
    intro x; rw [matWeightedNormSq_smul_mat, mul_assoc]
    exact (hweight_sandwich x).2.trans
      (mul_le_mul_of_nonneg_left (hgram_sandwich x).2 (hr_pos.le.trans hr_le))
  · rw [matrix_le_iff_matWeightedNormSq_le ((isSymm_consensusMat n d).smul _) hsymm_AA]
    intro x; rw [matWeightedNormSq_smul_mat]; exact (hgram_sandwich x).1
  · rw [matrix_le_iff_matWeightedNormSq_le hsymm_AA ((isSymm_consensusMat n d).smul _)]
    intro x; rw [matWeightedNormSq_smul_mat]; exact (hgram_sandwich x).2

/-- Bernoulli probability measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
def bernoulliBoolMeasure (p : ℝ≥0) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, NNReal.coe_le_coe.mpr hp1⟩

/-- Definitional unfolding of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ≥0) (hp1 : p ≤ 1) :
    bernoulliBoolMeasure p hp1 =
      ProbabilityTheory.bernoulliMeasure true false
        ⟨(p : ℝ), p.coe_nonneg, NNReal.coe_le_coe.mpr hp1⟩ := rfl

/-- `bernoulliBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliBoolMeasure (p : ℝ≥0) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p hp1) := by
  rw [bernoulliBoolMeasure_def]; infer_instance

/-- Integrability of any map on `Bool` under `bernoulliBoolMeasure`. -/
theorem integrable_bernoulliBoolMeasure {F : Type*} [NormedAddCommGroup F]
    (p : ℝ≥0) (hp1 : p ≤ 1) (g : Bool → F) : Integrable g (bernoulliBoolMeasure p hp1) :=
  ProbabilityTheory.integrable_bernoulliMeasure true false _ g

/-- Closed-form Bochner integral under `bernoulliBoolMeasure p hp1`. -/
theorem integral_bernoulliBoolMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (p : ℝ≥0) (hp1 : p ≤ 1) (g : Bool → F) :
    ∫ b, g b ∂(bernoulliBoolMeasure p hp1) = (p : ℝ) • g true + (1 - (p : ℝ)) • g false :=
  ProbabilityTheory.integral_bernoulliMeasure true false _ g

/-- All-or-nothing binary network activation mask on `Bool`: `1` on `true` and `0` on `false`. -/
def uniformBoolMask {ι : Type*} : Bool → ι → ℝ := fun b _ ↦ if b then 1 else 0

/-- Definitional unfolding of `uniformBoolMask`. -/
theorem uniformBoolMask_def {ι : Type*} :
    uniformBoolMask (ι := ι) = fun b _ ↦ if b then 1 else 0 := rfl

/-- Pointwise evaluation of `uniformBoolMask`. -/
@[simp, grind =] theorem uniformBoolMask_apply {ι : Type*} (b : Bool) (i : ι) :
    uniformBoolMask b i = if b then 1 else 0 := rfl

/-- `uniformBoolMask` satisfies `IsRandomMask`. -/
theorem isRandomMask_uniformBoolMask {ι : Type*} : IsRandomMask (uniformBoolMask (ι := ι)) :=
  ⟨Measurable.of_discrete, fun b _ ↦ by cases b <;> simp [uniformBoolMask]⟩

/-- Expected selection matrix of `uniformBoolMask` under `bernoulliBoolMeasure p hp1`. -/
theorem expectedMask_bernoulliBoolMeasure_uniformBoolMask {ι : Type*} [DecidableEq ι]
    (p : ℝ≥0) (hp1 : p ≤ 1) :
    expectedMask (bernoulliBoolMeasure p hp1) (uniformBoolMask (ι := ι)) =
      maskDiag fun _ ↦ (p : ℝ) := by
  ext i j; simp [integral_bernoulliBoolMeasure, uniformBoolMask]

/-- Any connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) under Bernoulli network activation with
`0 < p ≤ 1` satisfies `HasSpectralGap` with `(p * a(G), p * λ_max(G), a(G), λ_max(G))`. -/
theorem hasSpectralGap_bernoulliBoolMeasure {n d : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (D : Digraph (Fin n)) [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSpectralGap ((p : ℝ) * G.algebraicConnectivity) ((p : ℝ) * G.maxLapEigenvalue)
      G.algebraicConnectivity G.maxLapEigenvalue (graphIncidence D d)
      (expectedMask (bernoulliBoolMeasure p hp1) uniformBoolMask) := by
  rw [expectedMask_bernoulliBoolMeasure_uniformBoolMask]
  exact hasSpectralGap_graphIncidence_of_connected hn hG hD (NNReal.coe_pos.mpr hp0) le_rfl
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- Any finite simple graph `G : SimpleGraph (Fin n)` under Bernoulli network activation (`p ≤ 1`)
satisfies `HasBoundedGraphVar` with $\sigma_A = \sqrt{p(1 - p)}\,\lambda_{\max}(G)$. -/
theorem hasBoundedGraphVar_bernoulliBoolMeasure {n d : ℕ}
    (G : SimpleGraph (Fin n)) (D : Digraph (Fin n)) [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    (p : ℝ≥0) (hp1 : p ≤ 1) :
    HasBoundedGraphVar (bernoulliBoolMeasure p hp1) uniformBoolMask (graphIncidence D d)
      (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * G.maxLapEigenvalue) := by
  classical
  have hp0 : 0 ≤ (p : ℝ) := p.coe_nonneg
  have hp1' : (p : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hp1
  let A := graphIncidence D d
  refine ⟨isRandomMask_uniformBoolMask, mul_nonneg (Real.sqrt_nonneg _) G.maxLapEigenvalue_nonneg,
    fun x ↦ ?_⟩
  rw [integral_bernoulliBoolMeasure, expectedMask_bernoulliBoolMeasure_uniformBoolMask]
  have hARA : Aᵀ * maskDiag (fun _ ↦ (p : ℝ)) * A = (p : ℝ) • (Aᵀ * A) := by
    have hdiag : (maskDiag fun _ : (Fin n × Fin n) × Fin d ↦ (p : ℝ)) = (p : ℝ) • 1 := by
      ext i j; simp [maskDiag_apply, Matrix.one_apply]
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have htrue : (randIncidence A (uniformBoolMask true))ᵀ * A -
      Aᵀ * maskDiag (fun _ ↦ (p : ℝ)) * A = (1 - (p : ℝ)) • (Aᵀ * A) := by
    have h1 : randIncidence A (uniformBoolMask true) = A := by ext q r; simp
    rw [h1, hARA, sub_smul, one_smul]
  have hfalse : (randIncidence A (uniformBoolMask false))ᵀ * A -
      Aᵀ * maskDiag (fun _ ↦ (p : ℝ)) * A = (-(p : ℝ)) • (Aᵀ * A) := by
    have h0 : randIncidence A (uniformBoolMask false) = 0 := by ext q r; simp
    rw [h0, Matrix.transpose_zero, Matrix.zero_mul, hARA, zero_sub, neg_smul]
  rw [htrue, hfalse, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    norm_smul, norm_smul]
  simp only [smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hp_var : (p : ℝ) * ((1 - (p : ℝ)) ^ 2 * ‖(Aᵀ * A).toEuclideanLin x‖ ^ 2) +
      (1 - (p : ℝ)) * ((-(p : ℝ)) ^ 2 * ‖(Aᵀ * A).toEuclideanLin x‖ ^ 2) =
      (p : ℝ) * (1 - (p : ℝ)) * ‖(Aᵀ * A).toEuclideanLin x‖ ^ 2 := by ring
  rw [hp_var]
  have hnorm_lap : ‖(Aᵀ * A).toEuclideanLin x‖ ^ 2 ≤
      G.maxLapEigenvalue ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
    let x' := (consensusMat n d).toEuclideanLin x
    have hAx' : A.toEuclideanLin x' = A.toEuclideanLin x := by
      dsimp only [x', A]; rw [← toEuclideanLin_mul, graphIncidence_mul_consensusMat]
    have hAx : (Aᵀ * A).toEuclideanLin x =
        (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x' := by
      rw [toEuclideanLin_mul, ← hAx', ← toEuclideanLin_mul, graphIncidence_transpose_mul_self hD]
    rw [hAx, ← norm_sq_toEuclideanLin_consensusMat, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp_rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_kronecker_one_apply]
    exact G.sum_sq_lapMatrix_mulVec_le (fun j ↦ x' (j, k))
  rw [Real.sq_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1'))]
  nlinarith [hnorm_lap, mul_nonneg hp0 (sub_nonneg.mpr hp1')]

/-! ### 2. Complete-Graph Spectrum and Joint Intended-Domain Satisfiability Witness -/

/-- Exact combinatorial Laplacian identity `(⊤ : SimpleGraph (Fin n)).lapMatrix ℝ =
(n : ℝ) • Matrix.centeringProj (Fin n)`. -/
theorem lapMatrix_top_eq_smul_centeringProj (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ = (n : ℝ) • Matrix.centeringProj (Fin n) := by
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    ext i j
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.centeringProj_apply,
      Fintype.card_fin, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
        SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero]
      have hdeg : (⊤ : SimpleGraph (Fin n)).degree i = n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
          ext v; simp [eq_comm]
        rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [hdeg, Nat.cast_sub hpos, Nat.cast_one]; field_simp [hne]
    · simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hij,
        SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq, hij, not_false_eq_true, ↓reduceIte,
        zero_sub]
      field_simp [hne]

/-- For `1 ≤ n`, the complete graph `(⊤ : SimpleGraph (Fin n))` is connected. -/
theorem connected_top_fin {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun u v ↦ if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u else
    SimpleGraph.Adj.reachable huv⟩

/-- Exact algebraic connectivity of the complete graph `K_n` (`2 ≤ n`):
`(⊤ : SimpleGraph (Fin n)).algebraicConnectivity = (n : ℝ)`. -/
theorem algebraicConnectivity_top_fin {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).algebraicConnectivity = (n : ℝ) := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨u, hu1, hu0, heig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph (Fin n))
  rw [lapMatrix_top_eq_smul_centeringProj n, Matrix.smul_mulVec,
    Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero (Fin n) hu0] at heig
  have hdot := congrArg (u ⬝ᵥ ·) heig
  have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
  simpa [dotProduct_smul, smul_eq_mul, huu] using hdot.symm

/-- Exact maximum Laplacian eigenvalue of the complete graph `K_n` (`2 ≤ n`):
`(⊤ : SimpleGraph (Fin n)).maxLapEigenvalue = (n : ℝ)`. -/
theorem maxLapEigenvalue_top_fin {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).maxLapEigenvalue = (n : ℝ) := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hn_ne : n ≠ 0 := by omega
  refine le_antisymm ?_ ?_
  · have hpos : 0 < Fintype.card (Fin n) := by simp; omega
    let hH := (⊤ : SimpleGraph (Fin n)).isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let i₀ : Fin n := e ⟨0, hpos⟩
    let y : Fin n → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs] using hnorm
    have hymax : y ⬝ᵥ ((⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ y) =
        (⊤ : SimpleGraph (Fin n)).maxLapEigenvalue := by
      rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
        SimpleGraph.maxLapEigenvalue_def]
      simp [hn_ne, Matrix.IsHermitian.eigenvalues, i₀, e]
    rw [← hymax, lapMatrix_top_eq_smul_centeringProj n, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hproj := Matrix.dotProduct_centeringProj_mulVec_le (Fin n) y
    rw [hy1] at hproj; nlinarith
  · rw [← algebraicConnectivity_top_fin hn]
    exact (⊤ : SimpleGraph (Fin n)).algebraicConnectivity_le_maxLapEigenvalue

/-- Complete-graph Bernoulli network theorem (`2 ≤ n`, `0 < p ≤ 1`): exact spectral parameters
`ρ_min = ρ_max = p * n`, `bar_ρ_min = bar_ρ_max = n`, and graph variance parameter
`σ_A = √(p * (1 - p)) * n`. -/
theorem hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure {n d : ℕ} (hn : 2 ≤ n)
    (D : Digraph (Fin n)) [DecidableRel D.Adj] (hD : D.IsOrientationOf ⊤)
    {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSpectralGap ((p : ℝ) * (n : ℝ)) ((p : ℝ) * (n : ℝ)) (n : ℝ) (n : ℝ)
      (graphIncidence D d) (expectedMask (bernoulliBoolMeasure p hp1) uniformBoolMask) ∧
    HasBoundedGraphVar (bernoulliBoolMeasure p hp1) uniformBoolMask (graphIncidence D d)
      (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * (n : ℝ)) := by
  have hspec := hasSpectralGap_bernoulliBoolMeasure (d := d) hn
    (connected_top_fin (by omega)) D hD hp0 hp1
  have hvar := hasBoundedGraphVar_bernoulliBoolMeasure (d := d) (⊤ : SimpleGraph (Fin n)) D hD p hp1
  rw [algebraicConnectivity_top_fin hn, maxLapEigenvalue_top_fin hn] at hspec
  rw [maxLapEigenvalue_top_fin hn] at hvar
  exact ⟨hspec, hvar⟩

/-- Non-degenerate intended-domain joint satisfiability witness: for any `2 ≤ n` and `0 < d`,
there exist concrete heterogeneous local quadratic objectives ($f_i \ne f_j$ for $i \ne j$),
unbiased non-deterministic per-agent stochastic gradients ($\sigma_i = 1 > 0$), and a random
Bernoulli complete-graph topology ($p = 1/2$, $\sigma_A = n / 2 > 0$) jointly satisfying
`IsSmoothLowerBounded`, `HasSpectralGap`, `HasBoundedGradVar`, `HasBoundedGraphVar`,
`TauCeti.IsPolyakLojasiewicz`, and `HasSampleSmoothness`. -/
theorem exists_joint_assumptions_top_bernoulli {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    ∃ (D : Digraph (Fin n)) (_ : DecidableRel D.Adj)
      (P_i : Fin n → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (P_i i))
      (P_a : Measure Bool) (_ : IsProbabilityMeasure P_a)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stocGrad : Fin n → EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
      (σ : Fin n → ℝ) (μ f_star σ_A : ℝ),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin d), f ⟨0, by omega⟩ x₀ ≠ f ⟨1, by omega⟩ x₀) ∧
      (∀ i, 0 < σ i) ∧ 0 < σ_A ∧
      IsSmoothLowerBounded 1 f_star f gradf ∧
      HasSpectralGap ((n : ℝ) / 2) ((n : ℝ) / 2) (n : ℝ) (n : ℝ)
        (graphIncidence D d) (expectedMask P_a uniformBoolMask) ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      HasBoundedGraphVar P_a uniformBoolMask (graphIncidence D d) σ_A ∧
      TauCeti.IsPolyakLojasiewicz μ f_star (globalObj f) (globalGrad gradf) ∧
      HasSampleSmoothness P_i 1 stocGrad := by
  let half : ℝ≥0 := 1 / 2
  have hhalf_coe : (half : ℝ) = 1 / 2 := by push_cast [half]; norm_num
  have hhalf_pos : 0 < half := by norm_num [half]
  have hhalf_le : half ≤ 1 := by norm_num [half]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P0 : Measure Bool := bernoulliBoolMeasure half hhalf_le
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
  let w : Fin n → ℝ := fun i ↦ ((i.val : ℝ) + 1) / (n : ℝ)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ div_pos (by positivity) hn_pos
  have hw_le : ∀ i, w i ≤ 1 := fun i ↦ (div_le_one hn_pos).mpr (by
    have := i.isLt; exact_mod_cast (by omega : i.val + 1 ≤ n))
  let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ w i * (‖x‖ ^ 2 / 2)
  let gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦ w i • x
  let stocGrad : Fin n → EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d) :=
    fun i x b ↦ w i • x + (if b then (1 : ℝ) else -1) • e0
  let μ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, w i
  have hμ_pos : 0 < μ := mul_pos (inv_pos.mpr hn_pos)
    (Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  refine ⟨completeOrientation n, inferInstance, fun _ ↦ P0, fun _ ↦ inferInstance, P0,
    inferInstance, f, gradf, stocGrad, fun _ ↦ 1, μ, 0, (n : ℝ) / 2,
    isOrientationOf_completeOrientation n, ⟨e0, ?_⟩, fun _ ↦ zero_lt_one, by positivity,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [f, w]; rw [he0_norm]; intro heq
    have hne : ((0 : ℝ) + 1) / (n : ℝ) * (1 / 2) ≠ ((1 : ℝ) + 1) / (n : ℝ) * (1 / 2) := by
      intro h; field_simp [hn_pos.ne'] at h; linarith
    exact hne (by simpa using heq)
  · refine ⟨fun i ↦ ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩,
      fun i x ↦ mul_nonneg (hw_pos i).le (by positivity)⟩
    · exact ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul (w i)).congr_fderiv
        (by rw [map_smul]; rfl)
    · dsimp only [gradf]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_pos i).le]
      exact mul_le_mul_of_nonneg_right (hw_le i) (norm_nonneg _)
  · obtain ⟨hspec, _⟩ :=
      hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure (d := d) hn
        (completeOrientation n) (isOrientationOf_completeOrientation n) hhalf_pos hhalf_le
    rwa [hhalf_coe, show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring] at hspec
  · refine ⟨fun i ↦ ?_, fun _ _ ↦ integrable_bernoulliBoolMeasure half hhalf_le _,
      fun i z ↦ ?_, fun _ _ ↦ integrable_bernoulliBoolMeasure half hhalf_le _,
      fun _ ↦ zero_le_one, fun i z ↦ ?_⟩
    · exact (measurable_fst.const_smul (w i)).add
        ((Measurable.of_discrete (f := fun b : Bool ↦ (if b then (1 : ℝ) else -1) • e0)).comp
          measurable_snd)
    · dsimp only [P0, stocGrad, gradf]; rw [integral_bernoulliBoolMeasure, hhalf_coe]
      ext k; simp; ring
    · dsimp only [P0, stocGrad, gradf]; rw [integral_bernoulliBoolMeasure, hhalf_coe]
      simp [add_sub_cancel_left, he0_norm]
  · obtain ⟨_, hvar⟩ :=
      hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure (d := d) hn
        (completeOrientation n) (isOrientationOf_completeOrientation n) hhalf_pos hhalf_le
    have hsig : Real.sqrt ((half : ℝ) * (1 - (half : ℝ))) * (n : ℝ) = (n : ℝ) / 2 := by
      rw [hhalf_coe, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; ring
    rwa [hsig] at hvar
  · refine ⟨hμ_pos, fun x ↦ ?_⟩
    have hobj : globalObj f x = μ * (‖x‖ ^ 2 / 2) := by
      rw [globalObj_def]; dsimp only [f, μ]; rw [← Finset.sum_mul, mul_assoc]
    have hgrad : globalGrad gradf x = μ • x := by
      rw [globalGrad_def]; dsimp only [gradf, μ]; rw [← Finset.sum_smul, smul_smul]
    rw [hobj, hgrad, norm_smul, Real.norm_of_nonneg hμ_pos.le, mul_pow]
    exact ⟨mul_nonneg hμ_pos.le (by positivity), by linarith⟩
  · refine ⟨zero_le_one, fun _ _ _ ↦ integrable_bernoulliBoolMeasure half hhalf_le _,
      fun i x y ↦ ?_⟩
    dsimp only [P0, stocGrad]; rw [integral_bernoulliBoolMeasure, hhalf_coe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs1 : (w i • x + (1 : ℝ) • e0) - (w i • y + (1 : ℝ) • e0) = w i • (x - y) := by
      rw [smul_sub]; abel
    have hs2 : (w i • x + (-1 : ℝ) • e0) - (w i • y + (-1 : ℝ) • e0) = w i • (x - y) := by
      rw [smul_sub]; abel
    rw [hs1, hs2, norm_smul, Real.norm_of_nonneg (hw_pos i).le, mul_pow]
    simp only [smul_eq_mul]
    have hw_sq : w i ^ 2 ≤ 1 := by nlinarith [hw_pos i, hw_le i]
    have hmul_sq := mul_le_mul_of_nonneg_right hw_sq (sq_nonneg ‖x - y‖)
    linarith

/-! ### 3. Uniform Random-Stopping Law and Asynchronous Bernoulli-Gated Gradients -/

/-- Bochner integral under the uniform stopping law `ProbabilityTheory.uniformOn Set.univ` on
`Fin T` equals the empirical time average `(T : ℝ)⁻¹ • ∑ t : Fin T, g t`. -/
theorem integral_uniformOn_univ_fin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T : ℕ) (g : Fin T → F) :
    ∫ t : Fin T, g t ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))) =
      (T : ℝ)⁻¹ • ∑ t : Fin T, g t := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.real, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton' (MeasurableSet.singleton t),
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]

/-- Asynchronous Bernoulli-gated stochastic gradient estimator
$\tilde{\mathbf{g}}_i(\mathbf{z}; (b_i, \xi_i)) := (b_i \cdot \bar{b}_i)\, \nabla f_i(\mathbf{z};
\xi_i)$ modeling asynchronous local gradient computation where `b_i : Bool` activates with
probability $p_i = 1 / \bar{b}_i$. -/
def asyncStocGrad {d : ℕ} {Ξ : Type*} (bar_b : ℝ)
    (stocGrad_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (ω : Bool × Ξ) : EuclideanSpace ℝ (Fin d) :=
  if ω.1 then bar_b • stocGrad_i z ω.2 else 0

/-- Definitional unfolding of `asyncStocGrad`. -/
theorem asyncStocGrad_def {d : ℕ} {Ξ : Type*} (bar_b : ℝ)
    (stocGrad_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (ω : Bool × Ξ) :
    asyncStocGrad bar_b stocGrad_i z ω = if ω.1 then bar_b • stocGrad_i z ω.2 else 0 := rfl

/-- Pointwise evaluation of `asyncStocGrad`. -/
@[simp, grind =] theorem asyncStocGrad_apply {d : ℕ} {Ξ : Type*} (bar_b : ℝ)
    (stocGrad_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (ω : Bool × Ξ) :
    asyncStocGrad bar_b stocGrad_i z ω = if ω.1 then bar_b • stocGrad_i z ω.2 else 0 := rfl

private theorem asyncStocGrad_err_integrable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {gradf_i : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hm : Measurable (Function.uncurry stocGrad_i))
    (hint_sq : ∀ z, Integrable (fun ξ ↦ ‖stocGrad_i z ξ - gradf_i z‖ ^ 2) P)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : Bool × Ξ ↦ ‖asyncStocGrad ((p : ℝ)⁻¹) stocGrad_i z ω - gradf_i z‖ ^ 2)
      ((bernoulliBoolMeasure p hp1).prod P) := by
  have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp0
  have hp_inv_ge1 : 1 ≤ (p : ℝ)⁻¹ := (one_le_inv₀ hp_pos).mpr (NNReal.coe_le_coe.mpr hp1)
  have hnorm_int : Integrable (fun ξ : Ξ ↦ ‖stocGrad_i z ξ‖ ^ 2) P := by
    have hmeas_xi : Measurable (fun ξ : Ξ ↦ stocGrad_i z ξ) :=
      hm.comp (measurable_const.prodMk measurable_id)
    refine (((hint_sq z).const_mul 2).add (integrable_const (2 * ‖gradf_i z‖ ^ 2))).mono'
      (((continuous_pow 2).comp continuous_norm).measurable.comp hmeas_xi).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_add_le (stocGrad_i z ξ - gradf_i z) (gradf_i z)
    rw [sub_add_cancel] at htri
    nlinarith [sq_nonneg (‖stocGrad_i z ξ - gradf_i z‖ - ‖gradf_i z‖),
      norm_nonneg (stocGrad_i z ξ), norm_nonneg (stocGrad_i z ξ - gradf_i z),
      norm_nonneg (gradf_i z)]
  have hprod_int : Integrable (fun ω : Bool × Ξ ↦
      (if ω.1 then (((p : ℝ)⁻¹) ^ 2 : ℝ) else 1) * (‖stocGrad_i z ω.2‖ ^ 2 + ‖gradf_i z‖ ^ 2))
      ((bernoulliBoolMeasure p hp1).prod P) :=
    ((integrable_bernoulliBoolMeasure p hp1
      (fun b : Bool ↦ if b then (((p : ℝ)⁻¹) ^ 2 : ℝ) else 1)).mul_prod
      (hnorm_int.add (integrable_const (‖gradf_i z‖ ^ 2)))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmeas_err : Measurable (fun ω : Bool × Ξ ↦
      ‖asyncStocGrad ((p : ℝ)⁻¹) stocGrad_i z ω - gradf_i z‖ ^ 2) := by
    have hst : Measurable (fun ω : Bool × Ξ ↦ ((p : ℝ)⁻¹) • stocGrad_i z ω.2) := by
      have hbase : Measurable (fun ω : Bool × Ξ ↦ stocGrad_i z ω.2) :=
        hm.comp (measurable_const.prodMk measurable_snd)
      exact hbase.const_smul ((p : ℝ)⁻¹)
    exact ((continuous_pow 2).comp continuous_norm).measurable.comp
      ((Measurable.ite (measurable_fst (MeasurableSet.singleton true)) hst measurable_const).sub
        measurable_const)
  refine (hprod_int.const_mul 2).mono' hmeas_err.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨b, ξ⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, asyncStocGrad_apply, zero_sub, norm_neg, one_mul]
    nlinarith [sq_nonneg ‖stocGrad_i z ξ‖, sq_nonneg ‖gradf_i z‖]
  · simp only [↓reduceIte, asyncStocGrad_apply]
    have htri := norm_sub_le (((p : ℝ)⁻¹) • stocGrad_i z ξ) (gradf_i z)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
    have h1 : 1 ≤ ((p : ℝ)⁻¹) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (((p : ℝ)⁻¹) * ‖stocGrad_i z ξ‖ - ‖gradf_i z‖),
      sq_nonneg ‖gradf_i z‖, norm_nonneg (stocGrad_i z ξ), norm_nonneg (gradf_i z),
      norm_nonneg (((p : ℝ)⁻¹) • stocGrad_i z ξ - gradf_i z)]

/-- Under `HasBoundedGradVar` and bounded deterministic local gradients `‖gradf i z‖ ≤ G i`, the
asynchronous Bernoulli-gated estimator `asyncStocGrad ((p i : ℝ)⁻¹) (stocGrad i)` on the product
law `(bernoulliBoolMeasure (p i) (hp1 i)).prod (P_i i)` (`0 < p i ≤ 1`) is unbiased for `gradf`
and satisfies `HasBoundedGradVar` with variance bound
`σ_async i = √(((p i : ℝ)⁻¹) * σ i ^ 2 + ((p i : ℝ)⁻¹ - 1) * G i ^ 2)`. -/
theorem hasBoundedGradVar_asyncStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {p : Fin n → ℝ≥0} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ G : Fin n → ℝ} (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hG_nonneg : ∀ i, 0 ≤ G i) (hG : ∀ i z, ‖gradf i z‖ ≤ G i) :
    HasBoundedGradVar
      (fun i ↦ (bernoulliBoolMeasure (p i) (hp1 i)).prod (P_i i))
      gradf
      (fun i ↦ asyncStocGrad ((p i : ℝ)⁻¹) (stocGrad i))
      (fun i ↦ Real.sqrt (((p i : ℝ)⁻¹) * σ i ^ 2 + (((p i : ℝ)⁻¹) - 1) * G i ^ 2)) := by
  rw [hasBoundedGradVar_def] at hvar ⊢
  rcases hvar with ⟨hm, hint, hunb, hint_sq, _, hvar_le⟩
  refine ⟨fun i ↦ ?_, fun i z ↦ ?_, fun i z ↦ ?_,
    fun i z ↦ asyncStocGrad_err_integrable (hp0 i) (hp1 i) (hm i) (hint_sq i) z,
    fun i ↦ Real.sqrt_nonneg _, fun i z ↦ ?_⟩
  · have hcond : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Bool × Ξ_i i) ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    have hbase : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Bool × Ξ_i i) ↦
        stocGrad i q.1 q.2.2) :=
      (hm i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact Measurable.ite (hcond (MeasurableSet.singleton true))
      (hbase.const_smul ((p i : ℝ)⁻¹)) measurable_const
  · have h1 : Integrable (fun ξ : Ξ_i i ↦ stocGrad i z ξ) (P_i i) := hint i z
    have h2 : Integrable (fun b : Bool ↦ if b then ((p i : ℝ)⁻¹) else (0 : ℝ))
        (bernoulliBoolMeasure (p i) (hp1 i)) :=
      integrable_bernoulliBoolMeasure (p i) (hp1 i) _
    exact (h2.smul_prod h1).congr (Filter.Eventually.of_forall fun ⟨b, ξ⟩ ↦ by cases b <;> simp)
  · have hp_ne : (p i : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp0 i)).ne'
    let g_b : Bool → ℝ := fun b ↦ if b then ((p i : ℝ)⁻¹) else (0 : ℝ)
    have h_eq : (fun ω : Bool × Ξ_i i ↦ asyncStocGrad ((p i : ℝ)⁻¹) (stocGrad i) z ω) =
        fun ω ↦ g_b ω.1 • stocGrad i z ω.2 := by
      ext ⟨b, ξ⟩; cases b <;> simp [g_b]
    rw [h_eq, integral_prod_smul g_b (stocGrad i z), integral_bernoulliBoolMeasure, hunb i z]
    simp [g_b, hp_ne]
  · have hp_pos : 0 < (p i : ℝ) := NNReal.coe_pos.mpr (hp0 i)
    have hp_le1 : (p i : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hp1 i)
    have hp_inv_ge1 : 1 ≤ (p i : ℝ)⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le1
    have hnonneg_rhs : 0 ≤ ((p i : ℝ)⁻¹) * σ i ^ 2 + (((p i : ℝ)⁻¹) - 1) * G i ^ 2 :=
      add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hp_inv_ge1) (sq_nonneg _))
    rw [Real.sq_sqrt hnonneg_rhs,
      integral_prod _ (asyncStocGrad_err_integrable (hp0 i) (hp1 i) (hm i) (hint_sq i) z),
      integral_bernoulliBoolMeasure]
    simp only [asyncStocGrad_apply, ↓reduceIte, Bool.false_eq_true, zero_sub, norm_neg,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have htrue_expand : ∀ ξ : Ξ_i i,
        ‖((p i : ℝ)⁻¹) • stocGrad i z ξ - gradf i z‖ ^ 2 =
          ((p i : ℝ)⁻¹) ^ 2 * ‖stocGrad i z ξ - gradf i z‖ ^ 2 +
            (((p i : ℝ)⁻¹) - 1) ^ 2 * ‖gradf i z‖ ^ 2 +
            2 * ((p i : ℝ)⁻¹) * (((p i : ℝ)⁻¹) - 1) *
              inner ℝ (stocGrad i z ξ - gradf i z) (gradf i z) := by
      intro ξ
      have hsplit : ((p i : ℝ)⁻¹) • stocGrad i z ξ - gradf i z =
          ((p i : ℝ)⁻¹) • (stocGrad i z ξ - gradf i z) + (((p i : ℝ)⁻¹) - 1) • gradf i z := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hsplit, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (sub_nonneg.mpr hp_inv_ge1)]
      ring
    simp_rw [htrue_expand]
    have hint_diff : Integrable (fun ξ : Ξ_i i ↦ stocGrad i z ξ - gradf i z) (P_i i) :=
      (hint i z).sub (integrable_const _)
    have hint_inner : Integrable (fun ξ : Ξ_i i ↦
        2 * ((p i : ℝ)⁻¹) * (((p i : ℝ)⁻¹) - 1) *
          inner ℝ (stocGrad i z ξ - gradf i z) (gradf i z)) (P_i i) := by
      let hclm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (gradf i z)
      have h1 : Integrable (fun ξ : Ξ_i i ↦ inner ℝ (gradf i z) (stocGrad i z ξ - gradf i z))
          (P_i i) := hclm.integrable_comp hint_diff
      exact (h1.congr (Filter.Eventually.of_forall fun ξ ↦ real_inner_comm _ _)).const_mul _
    have hint_part1 : Integrable (fun ξ : Ξ_i i ↦
        ((p i : ℝ)⁻¹) ^ 2 * ‖stocGrad i z ξ - gradf i z‖ ^ 2 +
          (((p i : ℝ)⁻¹) - 1) ^ 2 * ‖gradf i z‖ ^ 2) (P_i i) :=
      ((hint_sq i z).const_mul _).add (integrable_const _)
    rw [integral_add hint_part1 hint_inner,
      integral_add ((hint_sq i z).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hinner_zero : ∫ ξ, inner ℝ (stocGrad i z ξ - gradf i z) (gradf i z) ∂(P_i i) = 0 := by
      let hclm : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (gradf i z)
      have hcomm : (fun ξ : Ξ_i i ↦ inner ℝ (stocGrad i z ξ - gradf i z) (gradf i z)) =
          fun ξ ↦ hclm (stocGrad i z ξ - gradf i z) := by
        ext ξ; exact real_inner_comm _ _
      rw [hcomm, hclm.integral_comp_comm hint_diff, integral_sub (hint i z) (integrable_const _),
        hunb i z, integral_const, probReal_univ, one_smul, sub_self, map_zero]
    rw [hinner_zero, mul_zero, add_zero]
    have hAlg : (p i : ℝ) * (((p i : ℝ)⁻¹) ^ 2 *
          ∫ ξ, ‖stocGrad i z ξ - gradf i z‖ ^ 2 ∂(P_i i) +
          (((p i : ℝ)⁻¹) - 1) ^ 2 * ‖gradf i z‖ ^ 2) +
        (1 - (p i : ℝ)) * ‖gradf i z‖ ^ 2 =
        ((p i : ℝ)⁻¹) * ∫ ξ, ‖stocGrad i z ξ - gradf i z‖ ^ 2 ∂(P_i i) +
          (((p i : ℝ)⁻¹) - 1) * ‖gradf i z‖ ^ 2 := by
      field_simp [hp_pos.ne']; ring
    rw [hAlg]
    have hG_sq : ‖gradf i z‖ ^ 2 ≤ G i ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (gradf i z), hG_nonneg i]) (hG i z)
    nlinarith [hvar_le i z, sub_nonneg.mpr hp_inv_ge1]

end Papers.arxiv_2410_18774

end
