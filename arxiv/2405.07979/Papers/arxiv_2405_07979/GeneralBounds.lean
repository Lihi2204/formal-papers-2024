module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2405_07979.ClusterDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bias Decomposition, Column-Space Unbiasedness, and General Variance Bounds

General design-based bias and variance theory for the `β`-order pseudoinverse estimator `tteHat`
and its cluster-reduced counterpart `clusterTteHat`:

1. **Exact bias formula and column-space unbiasedness**: Exact bias decomposition `bias_tteHat_eq`
   splitting `E[tteHat] - TTE` into the low-order rank-deficiency term on `nbhdSubsets G β i` and
   the higher-order misspecification term on `nbhdSubsetsGt G β βStar i`, together with general
   column-space unbiasedness `unbiased_tteHat_of_thetaVec_mem_col` and
   `unbiased_tteHat_of_le_of_thetaVec_mem_col`.
2. **General unit and estimator variance bounds**: Neighborhood-restriction independence transfer
   `indepFun_unitEst_of_indepFun_nbhdRestrict`, second-moment and Cauchy–Schwarz bounds
   `variance_unitEst_le_integral_sq`, `integral_unitEst_sq_le`, and `abs_covariance_unitEst_le`,
   additive and multiplicative tightness inequalities `integral_sq_sub_sq_le_variance_unitEst` and
   `mul_gammaParam_sq_le_integral_unitEst_sq`, Bienaymé expansion
   `variance_tteHat_eq_sum_covariance`, and general variance bounds
   `variance_tteHat_le_of_covariance_nonpos`, `variance_tteHat_le`, and
   `variance_tteHat_le_pos_cov_le_not_indep`.
3. **Cluster-reduced variance bounds**: Cluster quadratic form identity
   `psiVec_pinv_clusterDesignMatrix_eq_integral_sq` and cluster-level variance bounds
   `variance_clusterTteHat_le_of_covariance_nonpos`, `variance_clusterTteHat_le`, and
   `variance_clusterTteHat_le_pos_cov`.

## Main declarations

* `Papers.arxiv_2405_07979.bias_tteHat_eq`,
  `Papers.arxiv_2405_07979.unbiased_tteHat_of_thetaVec_mem_col`,
  `Papers.arxiv_2405_07979.unbiased_tteHat_of_le_of_thetaVec_mem_col`
* `Papers.arxiv_2405_07979.indepFun_unitEst_of_indepFun_nbhdRestrict`,
  `Papers.arxiv_2405_07979.variance_unitEst_le_integral_sq`,
  `Papers.arxiv_2405_07979.integral_unitEst_sq_le`,
  `Papers.arxiv_2405_07979.abs_covariance_unitEst_le`,
  `Papers.arxiv_2405_07979.integral_sq_sub_sq_le_variance_unitEst`,
  `Papers.arxiv_2405_07979.mul_gammaParam_sq_le_integral_unitEst_sq`
* `Papers.arxiv_2405_07979.variance_tteHat_eq_sum_covariance`,
  `Papers.arxiv_2405_07979.variance_tteHat_le_of_covariance_nonpos`,
  `Papers.arxiv_2405_07979.variance_tteHat_le`,
  `Papers.arxiv_2405_07979.variance_tteHat_le_pos_cov_le_not_indep`
* `Papers.arxiv_2405_07979.psiVec_pinv_clusterDesignMatrix_eq_integral_sq`,
  `Papers.arxiv_2405_07979.clusterGammaParam_nonneg`,
  `Papers.arxiv_2405_07979.clusterGammaParam_sq`,
  `Papers.arxiv_2405_07979.variance_clusterTteHat_le_of_covariance_nonpos`,
  `Papers.arxiv_2405_07979.variance_clusterTteHat_le`,
  `Papers.arxiv_2405_07979.variance_clusterTteHat_le_pos_cov`

## Source correspondence

* `4_bias.tex` (`arXiv:2405.07979v1`): `thm:bias_bound_general`,
  `eq:tte_bias_exact` (`bias_tteHat_eq`), `cor:gcr_unbiased`
  (`unbiased_tteHat_of_thetaVec_mem_col`, `unbiased_tteHat_of_le_of_thetaVec_mem_col`).
* `5_variance.tex` (`arXiv:2405.07979v1`): `thm:tte_var_bound`,
  `eq:tte_var_bound`, `eq:tte_var`, `eq:tte_var_ub`, `eq:B_bound` (`variance_tteHat_le`,
  `variance_tteHat_le_pos_cov_le_not_indep`, `variance_tteHat_le_of_covariance_nonpos`), and
  Remark 2 (`integral_sq_sub_sq_le_variance_unitEst`, `mul_gammaParam_sq_le_integral_unitEst_sq`).
* `a2_CRD.tex` (`arXiv:2405.07979v1`): `eq:tte_var_bound_W`
  (`variance_clusterTteHat_le_of_covariance_nonpos`, `variance_clusterTteHat_le`,
  `variance_clusterTteHat_le_pos_cov`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

private lemma memLp_of_fintype {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma integral_dotProduct_mul_dotProduct {Ω ι₁ ι₂ : Type*} [Finite Ω] [Fintype ι₁]
    [Fintype ι₂] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (u : ι₁ → ℝ) (v : ι₂ → ℝ) (f : Ω → ι₁ → ℝ) (g : Ω → ι₂ → ℝ) :
    ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ =
      u ⬝ᵥ ((Matrix.of fun a b ↦ ∫ ω, f ω a * g ω b ∂μ) *ᵥ v) := by
  have hpull : (∑ a : ι₁, ∑ b : ι₂, u a * v b * ∫ ω, f ω a * g ω b ∂μ) =
      ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ := by
    simp_rw [← integral_const_mul]
    have hsum : ∀ a : ι₁,
        (∑ b : ι₂, ∫ ω, (u a * v b) * (f ω a * g ω b) ∂μ) =
          ∫ ω, ∑ b : ι₂, (u a * v b) * (f ω a * g ω b) ∂μ :=
      fun _ ↦ (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm
    simp_rw [hsum, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hpull]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_covariance_le_of_sq_le {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    {B γX γY : ℝ} (hB0 : 0 ≤ B) (hγX : 0 ≤ γX) (hγY : 0 ≤ γY)
    (hX : ∫ ω, (X ω) ^ 2 ∂μ ≤ B ^ 2 * γX ^ 2) (hY : ∫ ω, (Y ω) ^ 2 ∂μ ≤ B ^ 2 * γY ^ 2) :
    |covariance X Y μ| ≤ B ^ 2 * (γX * γY) := by
  have hsd : ∀ {Z : Ω → ℝ} {γ : ℝ}, 0 ≤ γ → (∫ ω, (Z ω) ^ 2 ∂μ ≤ B ^ 2 * γ ^ 2) →
      Real.sqrt (variance Z μ) ≤ B * γ := fun {Z γ} hγ hZ ↦ by
    have hle := (variance_le_expectation_sq (measurable_of_finite Z).aestronglyMeasurable).trans hZ
    rw [show B ^ 2 * γ ^ 2 = (B * γ) ^ 2 by ring] at hle
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (mul_nonneg hB0 hγ))
  calc
    |covariance X Y μ|
        ≤ Real.sqrt (variance X μ) * Real.sqrt (variance Y μ) :=
          abs_covariance_le_sqrt_variance_mul (memLp_of_fintype X 2) (memLp_of_fintype Y 2)
    _ ≤ (B * γX) * (B * γY) :=
          mul_le_mul (hsd hγX hX) (hsd hγY hY) (Real.sqrt_nonneg _) (mul_nonneg hB0 hγX)
    _ = B ^ 2 * (γX * γY) := by ring

private lemma variance_inv_card_sum_le_of_cov_nonpos {V Ω : Type*} [Fintype V] [Finite Ω]
    {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : V → Ω → ℝ) {B : ℝ} (γ : V → ℝ)
    (hcov_le : ∀ i j, |covariance (X i) (X j) μ| ≤ B ^ 2 * (γ i * γ j))
    (D : V → V → Prop) [DecidableRel D]
    (hD : ∀ i j, ¬ D i j → covariance (X i) (X j) μ ≤ 0) :
    variance (fun ω ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, X i ω) μ ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2),
          γ p.1 * γ p.2 := by
  have hsum_fn : (fun ω ↦ ∑ i : V, X i ω) = ∑ i : V, X i := by ext ω; simp
  rw [variance_const_mul, hsum_fn, variance_sum fun i ↦ memLp_of_fintype (X i) 2,
    ← Finset.sum_product']
  let S := (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)
  have hsplit : (∑ p ∈ S, covariance (X p.1) (X p.2) μ) ≤
      B ^ 2 * ∑ p ∈ S.filter (fun p : V × V ↦ D p.1 p.2), γ p.1 * γ p.2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S (fun p : V × V ↦ D p.1 p.2)]
    have hneg : (∑ p ∈ S.filter (fun p : V × V ↦ ¬ D p.1 p.2),
        covariance (X p.1) (X p.2) μ) ≤ 0 :=
      Finset.sum_nonpos fun p hp ↦ hD p.1 p.2 (Finset.mem_filter.mp hp).2
    have hpos : (∑ p ∈ S.filter (fun p : V × V ↦ D p.1 p.2), covariance (X p.1) (X p.2) μ) ≤
        ∑ p ∈ S.filter (fun p : V × V ↦ D p.1 p.2), B ^ 2 * (γ p.1 * γ p.2) :=
      Finset.sum_le_sum fun p _ ↦ (le_abs_self _).trans (hcov_le p.1 p.2)
    linarith
  calc
    (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ p ∈ S, covariance (X p.1) (X p.2) μ
        ≤ (Fintype.card V : ℝ)⁻¹ ^ 2 *
            (B ^ 2 * ∑ p ∈ S.filter (fun p : V × V ↦ D p.1 p.2), γ p.1 * γ p.2) :=
          mul_le_mul_of_nonneg_left hsplit (sq_nonneg _)
    _ = B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ S.filter (fun p : V × V ↦ D p.1 p.2), γ p.1 * γ p.2 := by
          rw [inv_pow, div_eq_mul_inv]; ring

/-! ### Exact Bias Decomposition and General Column-Space Unbiasedness -/

section Bias

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under neighborhood interference and `β*`-order interactions, for any practitioner-chosen
order `β` and finite measure `μ`, the exact bias of `tteHat G Y μ β` decomposes into the design
rank-deficiency term on `nbhdSubsets G β i` and the higher-order misspecification term on
`nbhdSubsetsGt G β βStar i`. -/
theorem bias_tteHat_eq {G : Digraph V} [DecidableRel G.Adj] {Y : V → (V → Bool) → ℝ}
    {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar) :
    (∫ z, tteHat G Y μ β z ∂μ) - totalTreatmentEffect Y =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
        (cVec G Y β i ⬝ᵥ
            ((designMatrix G μ β i * (designMatrix G μ β i).pinv - 1) *ᵥ thetaVec G β i) +
          cVecGt G Y β βStar i ⬝ᵥ
            (crossDesignMatrix G μ β βStar i *ᵥ
              ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) - 1)) := by
  simp_rw [tteHat_def]
  rw [totalTreatmentEffect_def, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u := (designMatrix G μ β i).pinv *ᵥ thetaVec G β i
  have hexp : ∫ z, unitEst G Y μ β i z ∂μ =
      cVec G Y β i ⬝ᵥ ((designMatrix G μ β i * (designMatrix G μ β i).pinv) *ᵥ thetaVec G β i) +
        cVecGt G Y β βStar i ⬝ᵥ (crossDesignMatrix G μ β βStar i *ᵥ u) := by
    have hfun : (fun z ↦ unitEst G Y μ β i z) =
        fun z ↦ (cVec G Y β i ⬝ᵥ zTilde G β i z) * (u ⬝ᵥ zTilde G β i z) +
          (cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i z) * (u ⬝ᵥ zTilde G β i z) := by
      ext z
      rw [unitEst_eq_outcome_mul_dotProduct, outcome_eq_dotProduct_add_gt hNI hLow i z, add_mul]
    rw [hfun, integral_add Integrable.of_finite Integrable.of_finite,
      integral_dotProduct_mul_dotProduct, integral_dotProduct_mul_dotProduct,
      ← designMatrix_def, ← crossDesignMatrix_def, Matrix.mulVec_mulVec]
  have htte_i : Y i allTreat - Y i allControl =
      cVec G Y β i ⬝ᵥ thetaVec G β i + cVecGt G Y β βStar i ⬝ᵥ 1 := by
    rw [outcome_eq_dotProduct_add_gt (β := β) hNI hLow i allTreat,
      outcome_eq_dotProduct_add_gt (β := β) hNI hLow i allControl]
    have hdiff : (cVec G Y β i ⬝ᵥ zTilde G β i allTreat +
          cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i allTreat) -
        (cVec G Y β i ⬝ᵥ zTilde G β i allControl +
          cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i allControl) =
        cVec G Y β i ⬝ᵥ (zTilde G β i allTreat - zTilde G β i allControl) +
          cVecGt G Y β βStar i ⬝ᵥ
            (zTildeGt G β βStar i allTreat - zTildeGt G β βStar i allControl) := by
      rw [dotProduct_sub, dotProduct_sub]; ring
    rw [hdiff]
    congr 1
    · congr 1; ext S
      simp only [Pi.sub_apply, zTilde_apply, thetaVec_apply]
      by_cases hS0 : S.1 = ∅
      · simp [hS0]
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS0,
          Finset.prod_eq_one fun _ _ ↦ by simp, Finset.prod_eq_zero hj (by simp), sub_zero]
    · congr 1; ext S
      simp only [Pi.sub_apply, zTildeGt_apply, Pi.one_apply]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (Nat.zero_le β |>.trans_lt (mem_nbhdSubsetsGt_iff.mp S.2).2.1)
      rw [Finset.prod_eq_one fun _ _ ↦ by simp, Finset.prod_eq_zero hj (by simp), sub_zero]
  rw [hexp, htte_i, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
  dsimp only [u]; ring

/-- When outcomes have `β`-order interactions and `thetaVec G β i` lies in the column space of
`designMatrix G μ β i` for every unit `i`, `tteHat G Y μ β` is unbiased for
`totalTreatmentEffect Y`. -/
theorem unbiased_tteHat_of_thetaVec_mem_col {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β)
    (hCol : ∀ i, ∃ v, designMatrix G μ β i *ᵥ v = thetaVec G β i) :
    ∫ z, tteHat G Y μ β z ∂μ = totalTreatmentEffect Y := by
  rw [← sub_eq_zero, bias_tteHat_eq hNI hLow]
  suffices hsum : (∑ i : V,
      (cVec G Y β i ⬝ᵥ
          ((designMatrix G μ β i * (designMatrix G μ β i).pinv - 1) *ᵥ thetaVec G β i) +
        cVecGt G Y β β i ⬝ᵥ
          (crossDesignMatrix G μ β β i *ᵥ
            ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) - 1))) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨v, hv⟩ := hCol i
  have h1 : (designMatrix G μ β i * (designMatrix G μ β i).pinv - 1) *ᵥ thetaVec G β i = 0 := by
    rw [← hv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_pinv_mul_self, sub_self]
  have h2 : cVecGt G Y β β i ⬝ᵥ
      (crossDesignMatrix G μ β β i *ᵥ
        ((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) - 1) = 0 := by
    simp only [dotProduct, Finset.univ_eq_attach]
    exact Finset.sum_eq_zero fun S _ ↦
      False.elim (Finset.notMem_empty S.1 (nbhdSubsetsGt_eq_empty_of_le G (le_refl β) i ▸ S.2))
  rw [h1, dotProduct_zero, h2, add_zero]

/-- Two-parameter column-space unbiasedness condition: when ground-truth outcomes satisfy
`β*`-order interactions with `β* ≤ β` and `thetaVec G β i` lies in the column space of
`designMatrix G μ β i` for every `i`, `tteHat G Y μ β` is unbiased for `totalTreatmentEffect Y`. -/
theorem unbiased_tteHat_of_le_of_thetaVec_mem_col {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hβ : βStar ≤ β) (hCol : ∀ i, ∃ v, designMatrix G μ β i *ᵥ v = thetaVec G β i) :
    ∫ z, tteHat G Y μ β z ∂μ = totalTreatmentEffect Y :=
  unbiased_tteHat_of_thetaVec_mem_col hNI (hLow.mono hβ) hCol

end Bias

/-! ### General Unit and Estimator Variance Bounds -/

section VarianceGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]

private def nbhdExtend (G : Digraph V) [DecidableRel G.Adj] (i : V)
    (w : inNbhd G i → Bool) : V → Bool :=
  fun k ↦ if hk : k ∈ inNbhd G i then w ⟨k, hk⟩ else false

/-- Under neighborhood interference, independence of neighborhood restrictions `nbhdRestrict G i`
and `nbhdRestrict G j` implies independence of `unitEst G Y μ β i` and `unitEst G Y μ β j`. -/
theorem indepFun_unitEst_of_indepFun_nbhdRestrict {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {μ : Measure (V → Bool)}
    (hNI : HasNeighborhoodInterference G Y) (β : ℕ) {i j : V}
    (hIndep : IndepFun (nbhdRestrict G i) (nbhdRestrict G j) μ) :
    IndepFun (unitEst G Y μ β i) (unitEst G Y μ β j) μ := by
  have hcomp : ∀ k : V, unitEst G Y μ β k =
      (fun w : inNbhd G k → Bool ↦ unitEst G Y μ β k (nbhdExtend G k w)) ∘ nbhdRestrict G k := by
    intro k; ext z
    simp only [Function.comp_apply, unitEst_eq_outcome_mul_dotProduct]
    have hY := (hasNeighborhoodInterference_iff.mp hNI) k z
      (nbhdExtend G k (nbhdRestrict G k z)) fun m hm ↦ by simp [nbhdExtend, hm]
    have hzt : zTilde G β k z = zTilde G β k (nbhdExtend G k (nbhdRestrict G k z)) := by
      ext S; simp only [zTilde_apply]
      exact Finset.prod_congr rfl fun m hm ↦ by
        simp [nbhdExtend, (mem_nbhdSubsets_iff.mp S.2).1 hm]
    rw [hY, hzt]
  rw [hcomp i, hcomp j]
  exact hIndep.comp (measurable_of_finite _) (measurable_of_finite _)

/-- Second-moment upper bound on the variance of a unit estimator `unitEst G Y μ β i`. -/
theorem variance_unitEst_le_integral_sq (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ]
    (β : ℕ) (i : V) :
    variance (unitEst G Y μ β i) μ ≤ ∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ :=
  variance_le_expectation_sq (measurable_of_finite _).aestronglyMeasurable

/-- Bounded-outcomes second-moment bound `∫ (unitEst G Y μ β i z)^2 ∂μ ≤ B^2 * gammaParam^2`. -/
theorem integral_unitEst_sq_le {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (hB : HasBoundedOutcomes Y B) (β : ℕ) (i : V) :
    ∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ ≤ B ^ 2 * gammaParam G μ β i ^ 2 := by
  rw [gammaParam_sq, thetaVec_pinv_designMatrix_eq_integral_sq, ← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
  rw [unitEst_eq_outcome_mul_dotProduct, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hasBoundedOutcomes_iff.mp hB i z) 2

/-- Cauchy–Schwarz and bounded-outcomes covariance bound for `unitEst`. -/
theorem abs_covariance_unitEst_le {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} (μ : Measure (V → Bool)) [IsProbabilityMeasure μ]
    (hB : HasBoundedOutcomes Y B) (β : ℕ) (i j : V) :
    |covariance (unitEst G Y μ β i) (unitEst G Y μ β j) μ| ≤
      B ^ 2 * (gammaParam G μ β i * gammaParam G μ β j) :=
  abs_covariance_le_of_sq_le ((abs_nonneg _).trans (hasBoundedOutcomes_iff.mp hB i allControl))
    (gammaParam_nonneg G μ β i) (gammaParam_nonneg G μ β j)
    (integral_unitEst_sq_le μ hB β i) (integral_unitEst_sq_le μ hB β j)

/-- Additive tightness of the second-moment bound on `variance (unitEst G Y μ β i) μ`: when
outcomes lie in `[0, B]`, satisfy neighborhood interference and `β`-order interactions, and
`thetaVec G β i` lies in the column space of `designMatrix G μ β i`, the variance differs from the
second moment by at most `B ^ 2`. -/
theorem integral_sq_sub_sq_le_variance_unitEst {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} {μ : Measure (V → Bool)} [IsProbabilityMeasure μ] {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) {i : V}
    (hCol : ∃ v, designMatrix G μ β i *ᵥ v = thetaVec G β i)
    (hRange : ∀ z, 0 ≤ Y i z ∧ Y i z ≤ B) :
    (∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ) - B ^ 2 ≤ variance (unitEst G Y μ β i) μ := by
  obtain ⟨v, hv⟩ := hCol
  have hmean : ∫ z, unitEst G Y μ β i z ∂μ = Y i allTreat - Y i allControl := by
    have hfun : (fun z ↦ unitEst G Y μ β i z) = fun z ↦
        (cVec G Y β i ⬝ᵥ zTilde G β i z) *
          (((designMatrix G μ β i).pinv *ᵥ thetaVec G β i) ⬝ᵥ zTilde G β i z) := by
      ext z
      rw [unitEst_eq_outcome_mul_dotProduct, outcome_eq_dotProduct_zTilde hNI hLow i z,
        dotProduct_comm (zTilde G β i z)]
    rw [hfun, integral_dotProduct_mul_dotProduct, ← designMatrix_def, ← hv, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, hv,
      outcome_eq_dotProduct_zTilde hNI hLow i allTreat,
      outcome_eq_dotProduct_zTilde hNI hLow i allControl, ← sub_dotProduct, dotProduct_comm]
    congr 1; ext S
    simp only [Pi.sub_apply, zTilde_apply, thetaVec_apply]
    by_cases hS0 : S.1 = ∅
    · simp [hS0]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS0,
        Finset.prod_eq_one fun _ _ ↦ by simp, Finset.prod_eq_zero hj (by simp), sub_zero]
  rw [variance_eq_sub (memLp_of_fintype _ 2), hmean]
  have habs : |Y i allTreat - Y i allControl| ≤ B :=
    abs_le.mpr ⟨by linarith [(hRange allTreat).1, (hRange allControl).2],
      by linarith [(hRange allTreat).2, (hRange allControl).1]⟩
  have hsq : (Y i allTreat - Y i allControl) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  change (∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ) - B ^ 2 ≤
    (∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ) - (Y i allTreat - Y i allControl) ^ 2
  linarith

/-- Multiplicative tightness of the second-moment bound on `unitEst`: if `0 ≤ b` and
`b ≤ |Y i z|` for all `z`, then `b ^ 2 * gammaParam G μ β i ^ 2 ≤ ∫ (unitEst G Y μ β i z)^2 ∂μ`. -/
theorem mul_gammaParam_sq_le_integral_unitEst_sq {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {b : ℝ} (μ : Measure (V → Bool)) [IsFiniteMeasure μ]
    (hb0 : 0 ≤ b) {i : V} (hb : ∀ z, b ≤ |Y i z|) (β : ℕ) :
    b ^ 2 * gammaParam G μ β i ^ 2 ≤ ∫ z, (unitEst G Y μ β i z) ^ 2 ∂μ := by
  rw [gammaParam_sq, thetaVec_pinv_designMatrix_eq_integral_sq, ← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun z ↦ ?_
  rw [unitEst_eq_outcome_mul_dotProduct, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (Y i z)]
  exact pow_le_pow_left₀ hb0 (hb z) 2

/-- Bienaymé variance decomposition of `tteHat G Y μ β` into pairwise covariances of `unitEst`. -/
theorem variance_tteHat_eq_sum_covariance (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (μ : Measure (V → Bool)) [IsFiniteMeasure μ] (β : ℕ) :
    variance (tteHat G Y μ β) μ =
      (Fintype.card V : ℝ)⁻¹ ^ 2 *
        ∑ i : V, ∑ j : V, covariance (unitEst G Y μ β i) (unitEst G Y μ β j) μ := by
  have hsum_fn : (fun z ↦ ∑ i : V, unitEst G Y μ β i z) = ∑ i : V, unitEst G Y μ β i := by
    ext z; simp
  rw [funext (tteHat_def G Y μ β), variance_const_mul, hsum_fn,
    variance_sum fun i ↦ memLp_of_fintype (unitEst G Y μ β i) 2]

/-- General nonpositive-covariance upper bound on `variance (tteHat G Y μ β) μ`: whenever
`|Y i z| ≤ B` and `covariance (unitEst_i) (unitEst_j) ≤ 0` outside `D`, the variance is bounded by
`(B^2 / |V|^2) * ∑_{D i j} γ_i γ_j`. -/
theorem variance_tteHat_le_of_covariance_nonpos {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hB : HasBoundedOutcomes Y B) (β : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hD : ∀ i j, ¬ D i j → covariance (unitEst G Y μ β i) (unitEst G Y μ β j) μ ≤ 0) :
    variance (tteHat G Y μ β) μ ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2),
          gammaParam G μ β p.1 * gammaParam G μ β p.2 := by
  rw [funext (tteHat_def G Y μ β)]
  exact variance_inv_card_sum_le_of_cov_nonpos (unitEst G Y μ β) (gammaParam G μ β)
    (abs_covariance_unitEst_le μ hB β) D hD

/-- Under neighborhood interference and `|Y i z| ≤ B`, for any dependency relation
`D : V → V → Prop` such that `¬ D i j` implies `IndepFun (nbhdRestrict G i) (nbhdRestrict G j) μ`,
`variance (tteHat G Y μ β) μ ≤ (B^2 / |V|^2) * ∑_{D i j} γ_i γ_j`. -/
theorem variance_tteHat_le {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hNI : HasNeighborhoodInterference G Y) (hB : HasBoundedOutcomes Y B) (β : ℕ)
    (D : V → V → Prop) [DecidableRel D]
    (hD : ∀ i j, ¬ D i j → IndepFun (nbhdRestrict G i) (nbhdRestrict G j) μ) :
    variance (tteHat G Y μ β) μ ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2),
          gammaParam G μ β p.1 * gammaParam G μ β p.2 :=
  variance_tteHat_le_of_covariance_nonpos hB β D fun i j hnot ↦ by
    rw [(indepFun_unitEst_of_indepFun_nbhdRestrict hNI β (hD i j hnot)).covariance_eq_zero
      (memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]

/-- Two-step inequality chain bounding `variance (tteHat G Y μ β) μ` first over pairs with
strictly positive unit-estimator covariance and then over pairs with dependent neighborhood
treatment restrictions `¬ IndepFun (nbhdRestrict G i) (nbhdRestrict G j) μ`. -/
theorem variance_tteHat_le_pos_cov_le_not_indep {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {B : ℝ} {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hNI : HasNeighborhoodInterference G Y) (hB : HasBoundedOutcomes Y B) (β : ℕ) :
    variance (tteHat G Y μ β) μ ≤
        B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ @Finset.filter (V × V)
              (fun p ↦ 0 < covariance (unitEst G Y μ β p.1) (unitEst G Y μ β p.2) μ)
              (Classical.decPred _) (Finset.univ ×ˢ Finset.univ),
            gammaParam G μ β p.1 * gammaParam G μ β p.2 ∧
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ @Finset.filter (V × V)
              (fun p ↦ 0 < covariance (unitEst G Y μ β p.1) (unitEst G Y μ β p.2) μ)
              (Classical.decPred _) (Finset.univ ×ˢ Finset.univ),
            gammaParam G μ β p.1 * gammaParam G μ β p.2 ≤
        B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ @Finset.filter (V × V)
              (fun p ↦ ¬ IndepFun (nbhdRestrict G p.1) (nbhdRestrict G p.2) μ)
              (Classical.decPred _) (Finset.univ ×ˢ Finset.univ),
            gammaParam G μ β p.1 * gammaParam G μ β p.2 := by
  refine ⟨?_, ?_⟩
  · classical
    have h1 := variance_tteHat_le_of_covariance_nonpos hB β
      (fun i j ↦ 0 < covariance (unitEst G Y μ β i) (unitEst G Y μ β j) μ)
      (fun _ _ h ↦ le_of_not_gt h)
    rwa [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h1
  · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg B) (sq_nonneg _))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      mul_nonneg (gammaParam_nonneg G μ β p.1) (gammaParam_nonneg G μ β p.2)
    intro p hp
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hp
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨hp.1, fun hind ↦ ?_⟩
    have hcov0 := (indepFun_unitEst_of_indepFun_nbhdRestrict hNI β hind).covariance_eq_zero
      (memLp_of_fintype _ 2) (memLp_of_fintype _ 2)
    linarith [hp.2]

/-! ### Cluster-Reduced Variance Bounds -/

/-- Cluster-level quadratic form identity `ψᵀ W† ψ = ∫ ⟨W† ψ, w̃_i^β⟩^2 ∂ν`. -/
theorem psiVec_pinv_clusterDesignMatrix_eq_integral_sq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    [IsFiniteMeasure ν] (β : ℕ) (i : V) :
    psiVec G C β i ⬝ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) =
      ∫ w, (((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) ⬝ᵥ
        wTilde G C β i w) ^ 2 ∂ν := by
  let u := (clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i
  simp_rw [sq]
  rw [integral_dotProduct_mul_dotProduct, ← clusterDesignMatrix_def]
  calc
    psiVec G C β i ⬝ᵥ u
        = psiVec G C β i ⬝ᵥ
            ((clusterDesignMatrix G C ν β i).pinv *ᵥ (clusterDesignMatrix G C ν β i *ᵥ u)) := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]
    _ = u ⬝ᵥ (clusterDesignMatrix G C ν β i *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            transpose_pinv_clusterDesignMatrix]

/-- Nonnegativity of the cluster-level quadratic form `ψᵀ W† ψ`. -/
theorem psiVec_pinv_clusterDesignMatrix_nonneg (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    [IsFiniteMeasure ν] (β : ℕ) (i : V) :
    0 ≤ psiVec G C β i ⬝ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) := by
  rw [psiVec_pinv_clusterDesignMatrix_eq_integral_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem clusterGammaParam_nonneg (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) :
    0 ≤ clusterGammaParam G C ν β i := by
  rw [clusterGammaParam_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem clusterGammaParam_sq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    [IsFiniteMeasure ν] (β : ℕ) (i : V) :
    clusterGammaParam G C ν β i ^ 2 =
      psiVec G C β i ⬝ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) := by
  rw [clusterGammaParam_def]
  exact Real.sq_sqrt (psiVec_pinv_clusterDesignMatrix_nonneg G C ν β i)

/-- Bounded-outcomes second-moment bound for `clusterUnitEst`. -/
theorem integral_clusterUnitEst_sq_le {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B : ℝ}
    (ν : Measure (C.parts → Bool)) [IsFiniteMeasure ν] (hB : HasBoundedOutcomes Y B)
    (β : ℕ) (i : V) :
    ∫ w, (clusterUnitEst G C Y ν β i w) ^ 2 ∂ν ≤ B ^ 2 * clusterGammaParam G C ν β i ^ 2 := by
  rw [clusterGammaParam_sq, psiVec_pinv_clusterDesignMatrix_eq_integral_sq, ← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun w ↦ ?_
  rw [clusterUnitEst_def, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hasBoundedOutcomes_iff.mp hB i (clusterToUnit C w)) 2

/-- Cauchy–Schwarz and bounded-outcomes covariance bound for `clusterUnitEst`. -/
theorem abs_covariance_clusterUnitEst_le {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B : ℝ}
    (ν : Measure (C.parts → Bool)) [IsProbabilityMeasure ν] (hB : HasBoundedOutcomes Y B)
    (β : ℕ) (i j : V) :
    |covariance (clusterUnitEst G C Y ν β i) (clusterUnitEst G C Y ν β j) ν| ≤
      B ^ 2 * (clusterGammaParam G C ν β i * clusterGammaParam G C ν β j) :=
  abs_covariance_le_of_sq_le ((abs_nonneg _).trans (hasBoundedOutcomes_iff.mp hB i allControl))
    (clusterGammaParam_nonneg G C ν β i) (clusterGammaParam_nonneg G C ν β j)
    (integral_clusterUnitEst_sq_le C ν hB β i) (integral_clusterUnitEst_sq_le C ν hB β j)

/-- Cluster-reduced variance bound under nonpositive off-relation covariances. -/
theorem variance_clusterTteHat_le_of_covariance_nonpos {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {B : ℝ}
    {ν : Measure (C.parts → Bool)} [IsProbabilityMeasure ν] (hB : HasBoundedOutcomes Y B)
    (β : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hD : ∀ i j, ¬ D i j →
      covariance (clusterUnitEst G C Y ν β i) (clusterUnitEst G C Y ν β j) ν ≤ 0) :
    variance (clusterTteHat G C Y ν β) ν ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2),
          clusterGammaParam G C ν β p.1 * clusterGammaParam G C ν β p.2 := by
  rw [funext (clusterTteHat_def G C Y ν β)]
  exact variance_inv_card_sum_le_of_cov_nonpos (clusterUnitEst G C Y ν β)
    (clusterGammaParam G C ν β) (abs_covariance_clusterUnitEst_le C ν hB β) D hD

/-- Cluster-reduced variance bound under independence of `clusterUnitEst` outside `D`. -/
theorem variance_clusterTteHat_le {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {B : ℝ}
    {ν : Measure (C.parts → Bool)} [IsProbabilityMeasure ν] (hB : HasBoundedOutcomes Y B)
    (β : ℕ) (D : V → V → Prop) [DecidableRel D]
    (hD : ∀ i j, ¬ D i j →
      IndepFun (clusterUnitEst G C Y ν β i) (clusterUnitEst G C Y ν β j) ν) :
    variance (clusterTteHat G C Y ν β) ν ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2),
          clusterGammaParam G C ν β p.1 * clusterGammaParam G C ν β p.2 :=
  variance_clusterTteHat_le_of_covariance_nonpos hB β D fun i j hnot ↦ by
    rw [(hD i j hnot).covariance_eq_zero (memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]

/-- Positive-covariance form of the cluster-reduced variance bound for `clusterTteHat`. -/
theorem variance_clusterTteHat_le_pos_cov {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {B : ℝ}
    {ν : Measure (C.parts → Bool)} [IsProbabilityMeasure ν] (hB : HasBoundedOutcomes Y B)
    (β : ℕ) :
    variance (clusterTteHat G C Y ν β) ν ≤
      B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ @Finset.filter (V × V)
            (fun p ↦ 0 < covariance (clusterUnitEst G C Y ν β p.1) (clusterUnitEst G C Y ν β p.2) ν)
            (Classical.decPred _) (Finset.univ ×ˢ Finset.univ),
          clusterGammaParam G C ν β p.1 * clusterGammaParam G C ν β p.2 := by
  classical
  have h := variance_clusterTteHat_le_of_covariance_nonpos hB β
    (fun i j ↦ 0 < covariance (clusterUnitEst G C Y ν β i) (clusterUnitEst G C Y ν β j) ν)
    fun _ _ h ↦ le_of_not_gt h
  rwa [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h

end VarianceGeneral

end Papers.arxiv_2405_07979
