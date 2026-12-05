module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2Minimax
public import Papers.arxiv_2401_16250.GeneralTheorem4

/-!
# Adaptive Discrepancy Principle, Quadrature Residuals, and Multiscale Algorithm 1

This module formalizes Section `\ref{adap}` (Adaptivity), the a priori balancing rule
`\eqref{apriorimo}`, and Algorithm 1 (`\label{algorithm1}`, "Discrepancy principle + dimension
reduction") from Griebel and Jahn (2025), `arXiv:2401.16250`:

1. **Spectral tail residuals and discrepancy principle (`\eqref{dp}`)**: `spectralTailResidualSq`,
   `discrepancyCutoff`, monotonicity and minimality properties, `deriv2DiscrepancyThreshold`, and
   `generalDiscrepancyThreshold`.
2. **`deriv2` exact residual and expected averaged data error (`\eqref{adap:e1}`)**:
   `integral_norm_sq_fineGridBlockAverage_noisyData_sub`, `deriv2BlockAvgBiasSq_le_div_coarse`,
   `deriv2_expected_averaged_data_error_le`, `deriv2_residual_sq_eq_spectralTailResidualSq`,
   `deriv2_residual_discrepancyCutoff_le`, and `lt_deriv2_residual_of_lt_discrepancyCutoff`.
3. **General kernel quadrature residual bound (`\eqref{eq:resi}`)**: `unnormEvalOp`,
   `general_quadrature_substituted_identity`, `general_quadrature_residual_coord_le`,
   `general_quadrature_residual_coord_rpow_le`, `general_quadrature_residual_zero`, and
   `general_quadrature_residual_norm_le`.
4. **A priori balancing rule (`\eqref{apriorimo}`)**: `aPrioriBalancingBlockSize`,
   `aPrioriBalancing_iff`, and `aPrioriBalancing_eq`.
5. **Multiscale Algorithm 1 (`\label{algorithm1}`)**: `multiscaleBlockSize`,
   `multiscaleCoarseDim`, `multiscaleDiscrepancyLoop`, `multiscaleDiscrepancyStep`, termination
   and first-local-maximum invariants, `multiscaleDeriv2Estimator`, and
   `multiscaleGeneralEstimator`.

## Main declarations

- `spectralTailResidualSq`, `discrepancyCutoff`, `deriv2DiscrepancyThreshold`,
  `generalDiscrepancyThreshold`
- `integral_norm_sq_fineGridBlockAverage_noisyData_sub`, `deriv2BlockAvgBiasSq_le_div_coarse`,
  `deriv2_expected_averaged_data_error_le`, `deriv2_residual_sq_eq_spectralTailResidualSq`
- `unnormEvalOp`, `general_quadrature_substituted_identity`,
  `general_quadrature_residual_coord_le`, `general_quadrature_residual_norm_le`
- `aPrioriBalancingBlockSize`, `aPrioriBalancing_iff`, `aPrioriBalancing_eq`
- `multiscaleBlockSize`, `multiscaleCoarseDim`, `multiscaleDiscrepancyStep`,
  `multiscaleDiscrepancyStep_le`, `multiscaleDiscrepancyStep_monotone_before`,
  `multiscaleDiscrepancyStep_stop_or_max`, `multiscaleDiscrepancyStep_is_first_local_max`,
  `multiscaleDeriv2Estimator`, `multiscaleGeneralEstimator`

## Source correspondence

- `\label{adap}`, `\eqref{adap:e1}`: `integral_norm_sq_fineGridBlockAverage_noisyData_sub`,
  `deriv2BlockAvgBiasSq_le_div_coarse`, `deriv2_expected_averaged_data_error_le`
- `coarse.tex` L454–462: `deriv2_residual_sq_eq_spectralTailResidualSq`,
  `deriv2_residual_discrepancyCutoff_le`, `lt_deriv2_residual_of_lt_discrepancyCutoff`
- `\eqref{eq:resi}` (`coarse.tex` L465–486): `unnormEvalOp`,
  `general_quadrature_substituted_identity`, `general_quadrature_residual_coord_le`,
  `general_quadrature_residual_coord_rpow_le`, `general_quadrature_residual_norm_le`
- `\eqref{dp}` (`coarse.tex` L488–499): `spectralTailResidualSq`, `discrepancyCutoff`,
  `deriv2DiscrepancyThreshold`, `generalDiscrepancyThreshold`
- `\eqref{apriorimo}` (`coarse.tex` L514–519): `aPrioriBalancingBlockSize`,
  `aPrioriBalancing_iff`, `aPrioriBalancing_eq`
- `\label{algorithm1}` (`coarse.tex` L576–594): `multiscaleBlockSize`, `multiscaleCoarseDim`,
  `multiscaleDiscrepancyLoop`, `multiscaleDiscrepancyStep`, `multiscaleDeriv2Estimator`,
  `multiscaleGeneralEstimator`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Spectral Tail Residuals and General Discrepancy Principle (`\eqref{dp}`) -/

section DiscrepancyPrinciple

private def orthonormalBasisOfOrthonormal {m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  OrthonormalBasis.mk hu <| by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]

private lemma norm_sum_smul_sq_of_orthonormal {m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (s : Finset (Fin m)) (c : Fin m → ℝ) :
    ‖∑ j ∈ s, c j • u j‖ ^ 2 = ∑ j ∈ s, c j ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have horth : ⟪c a • u a, ∑ j ∈ s, c j • u j⟫_ℝ = 0 := by
        rw [inner_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_left, inner_smul_right,
          hu.inner_eq_zero (ne_of_mem_of_not_mem hj ha).symm]; simp
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, horth, mul_zero,
        add_zero, ih, norm_smul, hu.norm_eq_one a, mul_one, Real.norm_eq_abs, sq_abs]

/-- Spectral tail squared residual `∑_{j ≥ k} ⟪y, u_j⟫²` for a family `u : Fin m → ℝ^m`. -/
def spectralTailResidualSq {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), ⟪y, u j⟫_ℝ ^ 2
theorem spectralTailResidualSq_def {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    spectralTailResidualSq u y k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), ⟪y, u j⟫_ℝ ^ 2 := by rfl
theorem spectralTailResidualSq_nonneg {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) : 0 ≤ spectralTailResidualSq u y k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `spectralTailResidualSq u y k` is antitone in the truncation index `k`. -/
theorem spectralTailResidualSq_antitone {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    spectralTailResidualSq u y k₂ ≤ spectralTailResidualSq u y k₁ := by
  rw [spectralTailResidualSq_def, spectralTailResidualSq_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk.trans (Finset.mem_filter.mp hj).2⟩

/-- For `m ≤ k`, the spectral tail residual vanishes identically. -/
theorem spectralTailResidualSq_of_ge {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : m ≤ k) :
    spectralTailResidualSq u y k = 0 := by
  rw [spectralTailResidualSq_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j.1 < m := j.isLt; have hge : k ≤ j.1 := (Finset.mem_filter.mp hj).2; omega

@[simp] theorem spectralTailResidualSq_self {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : spectralTailResidualSq u y m = 0 :=
  spectralTailResidualSq_of_ge u y le_rfl

/-- Exact Euclidean projection residual identity for any orthonormal family
`u : Fin m → EuclideanSpace ℝ (Fin m)`. -/
theorem norm_sub_orthonormal_proj_sq {m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ‖(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), ⟪y, u j⟫_ℝ • u j) - y‖ ^ 2 =
      spectralTailResidualSq u y k := by
  let b := orthonormalBasisOfOrthonormal hu
  have hcoe : ∀ j : Fin m, b j = u j := fun j ↦ congrFun (OrthonormalBasis.coe_mk hu _) j
  have hy_expand : y = ∑ j : Fin m, ⟪y, u j⟫_ℝ • u j :=
    (b.sum_repr' y).symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [hcoe j, real_inner_comm])
  have hsplit : y =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), ⟪y, u j⟫_ℝ • u j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), ⟪y, u j⟫_ℝ • u j) := by
    conv_lhs => rw [hy_expand]
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j : Fin m ↦ j.1 < k) (f := fun j ↦ ⟪y, u j⟫_ℝ • u j)).symm
    simpa only [not_lt] using h
  have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), ⟪y, u j⟫_ℝ • u j) - y =
      -(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), ⟪y, u j⟫_ℝ • u j) := by
    nth_rw 2 [hsplit]; abel
  rw [hsub, norm_neg, norm_sum_smul_sq_of_orthonormal hu, spectralTailResidualSq_def]

theorem norm_sub_orthonormal_proj {m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ‖(∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), ⟪y, u j⟫_ℝ • u j) - y‖ =
      Real.sqrt (spectralTailResidualSq u y k) := by
  rw [← norm_sub_orthonormal_proj_sq hu y k, Real.sqrt_sq (norm_nonneg _)]

/-- At `k = 0`, the spectral tail squared residual equals `‖y‖²` for any orthonormal family. -/
theorem spectralTailResidualSq_zero_of_orthonormal {m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    (hu : Orthonormal ℝ u) (y : EuclideanSpace ℝ (Fin m)) :
    spectralTailResidualSq u y 0 = ‖y‖ ^ 2 := by
  have h := norm_sub_orthonormal_proj_sq hu y 0
  simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_sub, norm_neg] at h
  exact h.symm

/-- Existence witness ensuring `discrepancyCutoff` is well-defined: at `k = m`, the tail residual
vanishes and hence lies below `threshold ^ 2`. -/
theorem exists_spectralTailResidualSq_le_sq {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (threshold : ℝ) :
    ∃ k : ℕ, spectralTailResidualSq u y k ≤ threshold ^ 2 :=
  ⟨m, by rw [spectralTailResidualSq_self]; exact sq_nonneg threshold⟩

/-- Discrepancy principle truncation index (`\eqref{dp}`): the least `k ≥ 0` such that
`spectralTailResidualSq u y k ≤ threshold ^ 2` (equivalently
`√(spectralTailResidualSq u y k) ≤ threshold` whenever `0 ≤ threshold`). -/
def discrepancyCutoff {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (threshold : ℝ) : ℕ :=
  Nat.find (exists_spectralTailResidualSq_le_sq u y threshold)
theorem discrepancyCutoff_def {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (threshold : ℝ) :
    discrepancyCutoff u y threshold =
      Nat.find (exists_spectralTailResidualSq_le_sq u y threshold) := by rfl

/-- The discrepancy cutoff never exceeds the discretization dimension `m`. -/
theorem discrepancyCutoff_le {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (threshold : ℝ) :
    discrepancyCutoff u y threshold ≤ m := by
  rw [discrepancyCutoff_def]
  exact Nat.find_min' _ (by rw [spectralTailResidualSq_self]; exact sq_nonneg threshold)

theorem spectralTailResidualSq_discrepancyCutoff_le {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (threshold : ℝ) :
    spectralTailResidualSq u y (discrepancyCutoff u y threshold) ≤ threshold ^ 2 := by
  rw [discrepancyCutoff_def]
  exact Nat.find_spec (exists_spectralTailResidualSq_le_sq u y threshold)

/-- At `k = discrepancyCutoff u y threshold`, the spectral tail residual meets `threshold`. -/
theorem spectralTailResidual_discrepancyCutoff_le {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {threshold : ℝ} (ht : 0 ≤ threshold) :
    Real.sqrt (spectralTailResidualSq u y (discrepancyCutoff u y threshold)) ≤ threshold :=
  Real.sqrt_le_iff.mpr ⟨ht, spectralTailResidualSq_discrepancyCutoff_le u y threshold⟩

/-- Every index strictly below `discrepancyCutoff u y threshold` has residual strictly above
`threshold`. -/
theorem lt_spectralTailResidual_of_lt_discrepancyCutoff {m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) {threshold : ℝ}
    (ht : 0 ≤ threshold) {k : ℕ} (hk : k < discrepancyCutoff u y threshold) :
    threshold < Real.sqrt (spectralTailResidualSq u y k) := by
  rw [discrepancyCutoff_def] at hk
  have hgt : threshold ^ 2 < spectralTailResidualSq u y k :=
    lt_of_not_ge (Nat.find_min (exists_spectralTailResidualSq_le_sq u y threshold) hk)
  exact (Real.sqrt_sq ht).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg threshold) hgt)

/-- Minimality characterization: any `k` meeting `threshold` bounds `discrepancyCutoff` above. -/
theorem discrepancyCutoff_le_of_le {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {threshold : ℝ} {k : ℕ}
    (hk : Real.sqrt (spectralTailResidualSq u y k) ≤ threshold) :
    discrepancyCutoff u y threshold ≤ k := by
  rw [discrepancyCutoff_def]; exact Nat.find_min' _ (Real.sqrt_le_iff.mp hk).2

/-- Larger nonnegative thresholds produce smaller discrepancy cutoffs. -/
theorem discrepancyCutoff_antitone_threshold {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    discrepancyCutoff u y t₂ ≤ discrepancyCutoff u y t₁ := by
  rw [discrepancyCutoff_def]
  exact Nat.find_min' _ ((spectralTailResidualSq_discrepancyCutoff_le u y t₁).trans
    (pow_le_pow_left₀ ht₁ hle 2))

/-- Discrepancy threshold `τ √(‖g'‖² / m_o + (m_o / o) δ²)` for `deriv2` (`coarse.tex` L462). -/
def deriv2DiscrepancyThreshold (τ normG' δ : ℝ) (m_o o : ℕ) : ℝ :=
  τ * Real.sqrt (normG' ^ 2 / (m_o : ℝ) + ((m_o : ℝ) / (o : ℝ)) * δ ^ 2)
theorem deriv2DiscrepancyThreshold_def (τ normG' δ : ℝ) (m_o o : ℕ) :
    deriv2DiscrepancyThreshold τ normG' δ m_o o =
      τ * Real.sqrt (normG' ^ 2 / (m_o : ℝ) + ((m_o : ℝ) / (o : ℝ)) * δ ^ 2) := by rfl
theorem deriv2DiscrepancyThreshold_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (normG' δ : ℝ) (m_o o : ℕ) :
    0 ≤ deriv2DiscrepancyThreshold τ normG' δ m_o o := by
  rw [deriv2DiscrepancyThreshold_def]; positivity

/-- Discrepancy threshold `τ √(‖g''‖_∞² / (9 * 64 * m_o³) + (m_o / o) δ²)` for general `C²`
kernels on the midpoint grid (`coarse.tex` L495–498). -/
def generalDiscrepancyThreshold (τ normG'' δ : ℝ) (m_o o : ℕ) : ℝ :=
  τ * Real.sqrt (normG'' ^ 2 / (9 * 64 * (m_o : ℝ) ^ 3) + ((m_o : ℝ) / (o : ℝ)) * δ ^ 2)
theorem generalDiscrepancyThreshold_def (τ normG'' δ : ℝ) (m_o o : ℕ) :
    generalDiscrepancyThreshold τ normG'' δ m_o o =
      τ * Real.sqrt (normG'' ^ 2 / (9 * 64 * (m_o : ℝ) ^ 3) + ((m_o : ℝ) / (o : ℝ)) * δ ^ 2) :=
  by rfl
theorem generalDiscrepancyThreshold_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (normG'' δ : ℝ) (m_o o : ℕ) :
    0 ≤ generalDiscrepancyThreshold τ normG'' δ m_o o := by
  rw [generalDiscrepancyThreshold_def]; positivity

end DiscrepancyPrinciple

/-! ### `deriv2` Exact Residual and Expected Averaged Data Error (`\eqref{adap:e1}`) -/

section Deriv2Adaptivity

private lemma isStandardWhiteNoise_reindex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) {Z : Fin m₂ → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    IsStandardWhiteNoise μ (fun l ↦ Z (e l)) := by
  rw [isStandardWhiteNoise_iff]
  exact ⟨fun l ↦ hZ.memLp (e l), fun l ↦ hZ.integral_eq_zero (e l),
    fun l ↦ hZ.integral_sq_eq_one (e l),
    fun _ _ hne ↦ hZ.integral_mul_eq_zero (e.injective.ne hne)⟩

/-- Expected squared Euclidean data error identity (`\eqref{adap:e1}`) for `fineGridBlockAverage`
when `1 ≤ o` and `o ∣ m`. -/
theorem integral_norm_sq_fineGridBlockAverage_noisyData_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m)
    (g : Fin m → ℝ) (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z)
    (gCoarse : EuclideanSpace ℝ (Fin (m / o))) :
    ∫ ω, ‖fineGridBlockAverage m o (noisyData g δ Z ω) - gCoarse‖ ^ 2 ∂μ =
      (((m / o : ℕ) : ℝ) / (o : ℝ)) * δ ^ 2 +
        ‖fineGridBlockAverage m o (WithLp.toLp 2 g) - gCoarse‖ ^ 2 := by
  have hm_eq : (m / o) * o = m := Nat.div_mul_cancel hdvd
  let e : Fin ((m / o) * o) ≃ Fin m := finCongr hm_eq
  let Z' : Fin ((m / o) * o) → Ω → ℝ := fun l ↦ Z (e l)
  let g' : Fin ((m / o) * o) → ℝ := fun l ↦ g (e l)
  have hZ' : IsStandardWhiteNoise μ Z' := isStandardWhiteNoise_reindex e hZ
  have havg_noisy : ∀ ω, fineGridBlockAverage m o (noisyData g δ Z ω) =
      blockAverage (noisyData g' δ Z' ω) := fun ω ↦ by
    ext i; rw [fineGridBlockAverage_apply, blockAverage_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [noisyData_apply, g', Z', e, finCongr_apply, Fin.cast_mk, blockIndex_def]
  have havg_det : fineGridBlockAverage m o (WithLp.toLp 2 g) =
      blockAverage (WithLp.toLp 2 g') := by
    ext i; rw [fineGridBlockAverage_apply, blockAverage_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g', e, finCongr_apply, Fin.cast_mk, blockIndex_def]
  simp_rw [havg_noisy, havg_det]
  exact integral_norm_sq_blockAverage_noisyData_sub ho g' δ hZ' gCoarse

/-- Coarse-grid bias bound `‖ḡ_{m_o} - g_{m_o}‖² ≤ ‖g'‖² / m_o` for `deriv2` (`coarse.tex` L458,
L514), obtained from `deriv2BlockAvgBiasSq_le` via `o / (m + 1) ≤ 1 / (m / o)`. -/
theorem deriv2BlockAvgBiasSq_le_div_coarse {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (hom : o ≤ m)
    (f : Lp ℝ 2 unitIccMeasure) :
    ‖fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
        deriv2SemiDiscreteOp (m / o) f‖ ^ 2 ≤
      (∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2) / ((m / o : ℕ) : ℝ) := by
  have hm_eq : (m / o) * o = m := Nat.div_mul_cancel hdvd
  have hmo_pos : 0 < m / o := Nat.div_pos hom ho
  have hratio : (o : ℝ) / (m + 1 : ℝ) ≤ 1 / ((m / o : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hmo_pos), one_mul]
    have hnat : o * (m / o) ≤ m + 1 := by rw [mul_comm, hm_eq]; exact Nat.le_succ m
    exact_mod_cast hnat
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  calc ‖fineGridBlockAverage m o (WithLp.toLp 2 (deriv2ExactData m f)) -
          deriv2SemiDiscreteOp (m / o) f‖ ^ 2
      ≤ ((o : ℝ) / (m + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 :=
        deriv2BlockAvgBiasSq_le ho hdvd f
    _ ≤ (1 / ((m / o : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio hint_nn
    _ = (∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2) / ((m / o : ℕ) : ℝ) := by ring

/-- Expected squared averaged data error bound (`coarse.tex` L514):
`𝔼‖ḡ^δ_{m_o} - g_{m_o}‖² ≤ ‖g'‖² / m_o + (m_o / o) δ²`. -/
theorem deriv2_expected_averaged_data_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (hom : o ≤ m)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ∫ ω, ‖fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω) -
        deriv2SemiDiscreteOp (m / o) f‖ ^ 2 ∂μ ≤
      (∫ x in (0 : ℝ)..1, (deriv2IntegralDeriv f x) ^ 2) / ((m / o : ℕ) : ℝ) +
        (((m / o : ℕ) : ℝ) / (o : ℝ)) * δ ^ 2 := by
  rw [integral_norm_sq_fineGridBlockAverage_noisyData_sub ho hdvd (deriv2ExactData m f) δ hZ]
  linarith [deriv2BlockAvgBiasSq_le_div_coarse ho hdvd hom f]

/-- Applying `deriv2SemiDiscreteOp m_o` to `deriv2SpectralCutoff k m_o y` yields the spectral
projection of `y` onto the first `k` discrete sine basis vectors. -/
theorem deriv2SemiDiscreteOp_deriv2SpectralCutoff (k m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) :
    deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k m_o y) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k),
        ⟪y, discreteSinVec m_o j⟫_ℝ • discreteSinVec m_o j := by
  rw [deriv2SpectralCutoff_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, deriv2SemiDiscreteOp_apply_v, smul_smul,
    div_mul_cancel₀ _ (deriv2DiscreteSigma_pos m_o j).ne']

/-- Exact `deriv2` squared residual identity (`coarse.tex` L454):
`‖K_{m_o} f_{k, m_o} - y‖² = ∑_{j ≥ k} ⟪y, u_{j, m_o}⟫²`. -/
theorem deriv2_residual_sq_eq_spectralTailResidualSq (k m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) :
    ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k m_o y) - y‖ ^ 2 =
      spectralTailResidualSq (discreteSinVec m_o) y k := by
  rw [deriv2SemiDiscreteOp_deriv2SpectralCutoff]
  exact norm_sub_orthonormal_proj_sq (orthonormal_discreteSinVec m_o) y k

/-- Exact `deriv2` residual norm identity (`coarse.tex` L454). -/
theorem deriv2_residual_eq_sqrt_spectralTailResidualSq (k m_o : ℕ)
    (y : EuclideanSpace ℝ (Fin m_o)) :
    ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k m_o y) - y‖ =
      Real.sqrt (spectralTailResidualSq (discreteSinVec m_o) y k) := by
  rw [← deriv2_residual_sq_eq_spectralTailResidualSq k m_o y, Real.sqrt_sq (norm_nonneg _)]

/-- The `deriv2` residual squared norm is antitone in the truncation level `k`. -/
theorem deriv2_residual_sq_antitone (m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k₂ m_o y) - y‖ ^ 2 ≤
      ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k₁ m_o y) - y‖ ^ 2 := by
  rw [deriv2_residual_sq_eq_spectralTailResidualSq, deriv2_residual_sq_eq_spectralTailResidualSq]
  exact spectralTailResidualSq_antitone (discreteSinVec m_o) y hk

/-- At `k = m_o`, the `deriv2` residual vanishes identically (`coarse.tex` L455). -/
@[simp] theorem deriv2_residual_self (m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) :
    ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff m_o m_o y) - y‖ = 0 := by
  rw [deriv2_residual_eq_sqrt_spectralTailResidualSq, spectralTailResidualSq_self, Real.sqrt_zero]

/-- Exact squared residual formula for the block-averaged `deriv2` estimator (`coarse.tex` L454). -/
theorem deriv2AveragedEstimator_residual_sq_eq {Ω : Type*} (o k m : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    ‖deriv2SemiDiscreteOp (m / o) (deriv2AveragedEstimator o k m f δ Z ω) -
        fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω)‖ ^ 2 =
      spectralTailResidualSq (discreteSinVec (m / o))
        (fineGridBlockAverage m o (noisyData (deriv2ExactData m f) δ Z ω)) k := by
  rw [deriv2AveragedEstimator_def]; exact deriv2_residual_sq_eq_spectralTailResidualSq k (m / o) _

/-- At `k = discrepancyCutoff (discreteSinVec m_o) y threshold`, the exact `deriv2` residual meets
`threshold` (`coarse.tex` L462). -/
theorem deriv2_residual_discrepancyCutoff_le (m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o))
    {threshold : ℝ} (ht : 0 ≤ threshold) :
    ‖deriv2SemiDiscreteOp m_o
        (deriv2SpectralCutoff (discrepancyCutoff (discreteSinVec m_o) y threshold) m_o y) - y‖ ≤
      threshold := by
  rw [deriv2_residual_eq_sqrt_spectralTailResidualSq]
  exact spectralTailResidual_discrepancyCutoff_le (discreteSinVec m_o) y ht

/-- Every `k < discrepancyCutoff (discreteSinVec m_o) y threshold` has exact `deriv2` residual
strictly greater than `threshold`, showing that the `deriv2` discrepancy cutoff (`coarse.tex` L462)
and the spectral discrepancy cutoff (`\eqref{dp}`) coincide identically. -/
theorem lt_deriv2_residual_of_lt_discrepancyCutoff (m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o))
    {threshold : ℝ} (ht : 0 ≤ threshold) {k : ℕ}
    (hk : k < discrepancyCutoff (discreteSinVec m_o) y threshold) :
    threshold < ‖deriv2SemiDiscreteOp m_o (deriv2SpectralCutoff k m_o y) - y‖ := by
  rw [deriv2_residual_eq_sqrt_spectralTailResidualSq]
  exact lt_spectralTailResidual_of_lt_discrepancyCutoff (discreteSinVec m_o) y ht hk

end Deriv2Adaptivity

/-! ### General Kernel Quadrature Residual Bound (`\eqref{eq:resi}`) -/

section GeneralQuadratureResidual

/-- Unnormalized midpoint collocation evaluation operator
`f ↦ (∫_0^1 κ(ξ_{i, m_o}, y) f(y) dy)_{i=0}^{m_o - 1}` (`√m_o • normSemiDiscreteOp`). -/
def unnormEvalOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m_o : ℕ) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m_o) :=
  Real.sqrt (m_o : ℝ) • normSemiDiscreteOp κ hκ m_o
theorem unnormEvalOp_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m_o : ℕ) :
    unnormEvalOp κ hκ m_o = Real.sqrt (m_o : ℝ) • normSemiDiscreteOp κ hκ m_o := by rfl
@[simp] theorem unnormEvalOp_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m_o : ℕ) (f : Lp ℝ 2 unitIccMeasure) (i : Fin m_o) :
    unnormEvalOp κ hκ m_o f i = ∫ y in (0 : ℝ)..1, κ (midpointGrid m_o i) y * f y := by
  rw [unnormEvalOp_def, smul_apply, sqrt_smul_normSemiDiscreteOp_apply]

private lemma euclideanSpace_sum_apply {ι : Type*} {m_o : ℕ} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin m_o)) (i : Fin m_o) :
    (∑ j ∈ s, v j) i = ∑ j ∈ s, v j i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma unnormEvalOp_kernelRowSlice_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m_o : ℕ) (t i : Fin m_o) :
    unnormEvalOp κ hκ m_o (kernelRowSlice κ hκ m_o t) i =
      ∫ y in (0 : ℝ)..1, κ (midpointGrid m_o t) y * κ (midpointGrid m_o i) y := by
  rw [unnormEvalOp_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae ((coeFn_kernelRowSlice κ hκ m_o t).mono fun y hy ↦ by
    dsimp only; rw [hy, mul_comm])

/-- Exact coordinatewise expansion of `unnormEvalOp` applied to `generalSpectralCutoff`
(`coarse.tex` L466–467). -/
theorem unnormEvalOp_generalSpectralCutoff_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) (i : Fin m_o) :
    unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ k m_o y) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k),
        (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          ∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
            ∫ z in (0 : ℝ)..1, κ (midpointGrid m_o t) z * κ (midpointGrid m_o i) z := by
  rw [generalSpectralCutoff_eq_sum_kernelRowSlice, map_sum, euclideanSpace_sum_apply]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, unnormEvalOp_kernelRowSlice_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact quadrature-substituted identity (`coarse.tex` L471–472): replacing the continuous
row-slice inner product by composite midpoint quadrature collapses the double sum to the spectral
projection coordinate `∑_{j < k} ⟪y, w_j⟫ (w_j)_i` whenever `σ̃_j ≠ 0` on the retained modes. -/
theorem general_quadrature_substituted_identity (κ : ℝ → ℝ → ℝ) {m_o : ℕ} (hm_o : 1 ≤ m_o)
    (k : ℕ) (hσ : ∀ j : Fin m_o, j.1 < k → quadSingVal κ m_o j.1 ≠ 0)
    (y : EuclideanSpace ℝ (Fin m_o)) (i : Fin m_o) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k),
      (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
        ∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
          ((1 / (m_o : ℝ)) *
            ∑ s : Fin m_o, κ (midpointGrid m_o t) (midpointGrid m_o s) *
              κ (midpointGrid m_o i) (midpointGrid m_o s)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k),
        ⟪y, quadLeftSingVec κ m_o j⟫_ℝ * quadLeftSingVec κ m_o j i := by
  have hm_ne : (m_o : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hσ_ne : quadSingVal κ m_o j.1 ≠ 0 := hσ j (Finset.mem_filter.mp hj).2
  have hinner_t : ∀ s : Fin m_o,
      ∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
          ((1 / (m_o : ℝ)) * κ (midpointGrid m_o t) (midpointGrid m_o s)) =
        quadSingVal κ m_o j.1 * quadRightSingVec κ m_o j s := fun s ↦ by
    have hmul := congrFun (quadratureMatrix_transpose_mulVec_left κ m_o j) s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, quadratureMatrix_apply,
      Pi.smul_apply, smul_eq_mul] at hmul
    exact (Finset.sum_congr rfl fun t _ ↦ by ring).trans hmul
  have houter_s :
      ∑ s : Fin m_o, ((1 / (m_o : ℝ)) * κ (midpointGrid m_o i) (midpointGrid m_o s)) *
          quadRightSingVec κ m_o j s =
        quadSingVal κ m_o j.1 * quadLeftSingVec κ m_o j i := by
    have hmul := congrFun (quadratureMatrix_mulVec_right κ m_o j) i
    simpa only [Matrix.mulVec, dotProduct, quadratureMatrix_apply, Pi.smul_apply,
      smul_eq_mul] using hmul
  have hswap :
      ∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
          ((1 / (m_o : ℝ)) *
            ∑ s : Fin m_o, κ (midpointGrid m_o t) (midpointGrid m_o s) *
              κ (midpointGrid m_o i) (midpointGrid m_o s)) =
        ∑ s : Fin m_o,
          (∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
            ((1 / (m_o : ℝ)) * κ (midpointGrid m_o t) (midpointGrid m_o s))) *
            κ (midpointGrid m_o i) (midpointGrid m_o s) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hdouble :
      ∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
          ((1 / (m_o : ℝ)) *
            ∑ s : Fin m_o, κ (midpointGrid m_o t) (midpointGrid m_o s) *
              κ (midpointGrid m_o i) (midpointGrid m_o s)) =
        ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2) * quadLeftSingVec κ m_o j i := by
    rw [hswap]; simp_rw [hinner_t]
    calc ∑ s : Fin m_o, (quadSingVal κ m_o j.1 * quadRightSingVec κ m_o j s) *
            κ (midpointGrid m_o i) (midpointGrid m_o s)
        = ((m_o : ℝ) * quadSingVal κ m_o j.1) *
            ∑ s : Fin m_o, ((1 / (m_o : ℝ)) * κ (midpointGrid m_o i) (midpointGrid m_o s)) *
              quadRightSingVec κ m_o j s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; field_simp [hm_ne]
      _ = ((m_o : ℝ) * quadSingVal κ m_o j.1) *
            (quadSingVal κ m_o j.1 * quadLeftSingVec κ m_o j i) := by rw [houter_s]
      _ = ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2) * quadLeftSingVec κ m_o j i := by ring
  rw [hdouble]; field_simp [hm_ne, hσ_ne]

private lemma sum_abs_le_sqrt_card_mul_norm {m_o : ℕ} (w : EuclideanSpace ℝ (Fin m_o))
    (hw : ‖w‖ = 1) : ∑ t : Fin m_o, |w t| ≤ Real.sqrt (m_o : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ t : Fin m_o, |w t|) ^ 2
      ≤ (Fintype.card (Fin m_o) : ℝ) * ∑ t : Fin m_o, |w t| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (m_o : ℝ) * ‖w‖ ^ 2 := by
        rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq]
        exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [Real.norm_eq_abs])
    _ = (m_o : ℝ) := by rw [hw, one_pow, mul_one]

private lemma sum_filter_abs_inner_le {m_o k : ℕ} (hkm : k ≤ m_o)
    {u : Fin m_o → EuclideanSpace ℝ (Fin m_o)} (hu : Orthonormal ℝ u)
    (y : EuclideanSpace ℝ (Fin m_o)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k), |⟪y, u j⟫_ℝ| ≤
      Real.sqrt (k : ℝ) * ‖y‖ := by
  let s := Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k)
  have hcard : s.card = k := by
    have hbij : s.card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, (Finset.mem_range.mp hn).trans_le hkm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hbessel : ∑ j ∈ s, ⟪y, u j⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
    calc ∑ j ∈ s, ⟪y, u j⟫_ℝ ^ 2
        ≤ ∑ j : Fin m_o, ⟪y, u j⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = ‖y‖ ^ 2 := by
          have h0 := spectralTailResidualSq_zero_of_orthonormal hu y
          rw [spectralTailResidualSq_def] at h0
          simpa only [Nat.zero_le, Finset.filter_true] using h0
  have hsq : (∑ j ∈ s, |⟪y, u j⟫_ℝ|) ^ 2 ≤ (Real.sqrt (k : ℝ) * ‖y‖) ^ 2 := by
    calc (∑ j ∈ s, |⟪y, u j⟫_ℝ|) ^ 2
        ≤ (s.card : ℝ) * ∑ j ∈ s, |⟪y, u j⟫_ℝ| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (k : ℝ) * ∑ j ∈ s, ⟪y, u j⟫_ℝ ^ 2 := by
          rw [hcard]; exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ sq_abs _)
      _ ≤ (k : ℝ) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (Nat.cast_nonneg k)
      _ = (Real.sqrt (k : ℝ) * ‖y‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    two_ne_zero).mp hsq

/-- Coordinatewise quadrature residual bound (`coarse.tex` L476–479) for `k₀ + 1` retained modes
below the spectral cutoff. -/
theorem general_quadrature_residual_coord_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m_o k₀ : ℕ} (hm_o : 1 ≤ m_o)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m_o k₀)
    (y : EuclideanSpace ℝ (Fin m_o)) (i : Fin m_o) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    |unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ (k₀ + 1) m_o y) i -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k₀ + 1),
          ⟪y, quadLeftSingVec κ m_o j⟫_ℝ * quadLeftSingVec κ m_o j i| ≤
      C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ /
        (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2) := by
  intro σ
  have hm_pos : (0 : ℝ) < m_o := Nat.cast_pos.mpr hm_o
  have hsqrt_pos : 0 < Real.sqrt (m_o : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hC := hκ.nonneg
  have hσk_pos : 0 < σ k₀ := ((belowSpectralCutoff_iff _ _ _ _).mp hcut k₀ le_rfl).1
  have hkm : k₀ + 1 ≤ m_o := Nat.succ_le_of_lt (lt_of_belowSpectralCutoff hκ hm_o hcut)
  have hσ_ne : ∀ j : Fin m_o, j.1 < k₀ + 1 → quadSingVal κ m_o j.1 ≠ 0 := fun j hj ↦
    (quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm_o
      (belowSpectralCutoff_mono (Nat.lt_succ_iff.mp hj) hcut)).ne'
  rw [unnormEvalOp_generalSpectralCutoff_apply,
    ← general_quadrature_substituted_identity κ hm_o (k₀ + 1) hσ_ne y i,
    ← Finset.sum_sub_distrib]
  let s := Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k₀ + 1)
  let E : Fin m_o → ℝ := fun t ↦
    (∫ z in (0 : ℝ)..1, κ (midpointGrid m_o t) z * κ (midpointGrid m_o i) z) -
      (1 / (m_o : ℝ)) * ∑ r : Fin m_o, κ (midpointGrid m_o t) (midpointGrid m_o r) *
        κ (midpointGrid m_o i) (midpointGrid m_o r)
  have hE_le : ∀ t : Fin m_o, |E t| ≤ C_K ^ 2 / (6 * (m_o : ℝ) ^ 2) := fun t ↦
    (abs_integral_sub_midpoint_mul_le hm_o
      (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m_o t))
      (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m_o i))
      (fun z hz ↦ hκ.abs_le _ (midpointGrid_mem_Icc m_o t) z (Set.Ioo_subset_Icc_self hz))
      (fun z hz ↦ hκ.abs_deriv_snd_le _ (midpointGrid_mem_Icc m_o t) z hz)
      (fun z hz ↦ hκ.abs_iteratedDeriv_snd_le _ (midpointGrid_mem_Icc m_o t) z hz)
      (fun z hz ↦ hκ.abs_le _ (midpointGrid_mem_Icc m_o i) z (Set.Ioo_subset_Icc_self hz))
      (fun z hz ↦ hκ.abs_deriv_snd_le _ (midpointGrid_mem_Icc m_o i) z hz)
      (fun z hz ↦ hκ.abs_iteratedDeriv_snd_le _ (midpointGrid_mem_Icc m_o i) z hz)).trans_eq
        (by ring)
  have hterm_eq : ∀ j ∈ s,
      (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          (∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
            ∫ z in (0 : ℝ)..1, κ (midpointGrid m_o t) z * κ (midpointGrid m_o i) z) -
        (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          (∑ t : Fin m_o, quadLeftSingVec κ m_o j t *
            ((1 / (m_o : ℝ)) * ∑ r : Fin m_o, κ (midpointGrid m_o t) (midpointGrid m_o r) *
              κ (midpointGrid m_o i) (midpointGrid m_o r))) =
        (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          ∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t := fun j _ ↦ by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ (mul_sub _ _ _).symm)
  rw [Finset.sum_congr rfl hterm_eq]
  have hinv_le : ∀ j ∈ s, 1 / quadSingVal κ m_o j.1 ^ 2 ≤ 2 / σ k₀ ^ 2 := fun j hj ↦ by
    have hj_le : j.1 ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2
    have hcj := belowSpectralCutoff_mono hj_le hcut
    have hqt := sq_quadratureSingularValue_gt_half_sq hκ hm_o hcj
    have hqt_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm_o hcj
    have hsq_le : σ k₀ ^ 2 ≤ σ j.1 ^ 2 := pow_le_pow_left₀ hσk_pos.le
      (NNReal.coe_le_coe.mpr ((fredholmOp κ hκ).antitone_singularValue hj_le)) 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hqt_pos) (sq_pos_of_pos hσk_pos)]; linarith
  have hterm_abs : ∀ j ∈ s,
      |(⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          ∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t| ≤
        (C_K ^ 2 / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)) *
          |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| := fun j hj ↦ by
    have hqt_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm_o
      (belowSpectralCutoff_mono (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2) hcut)
    have hinner_abs : |∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t| ≤
        Real.sqrt (m_o : ℝ) * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2)) := by
      calc |∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t|
          ≤ ∑ t : Fin m_o, |quadLeftSingVec κ m_o j t * E t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin m_o, |quadLeftSingVec κ m_o j t| * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE_le t) (abs_nonneg _)
        _ = (∑ t : Fin m_o, |quadLeftSingVec κ m_o j t|) * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Real.sqrt (m_o : ℝ) * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_le_sqrt_card_mul_norm _ ((orthonormal_quadLeftSingVec κ m_o).norm_eq_one j))
              (by positivity)
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hm_pos (sq_pos_of_pos hqt_pos))]
    calc (|⟪y, quadLeftSingVec κ m_o j⟫_ℝ| / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
            |∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t|
        ≤ (|⟪y, quadLeftSingVec κ m_o j⟫_ℝ| * (1 / quadSingVal κ m_o j.1 ^ 2) / (m_o : ℝ)) *
            (Real.sqrt (m_o : ℝ) * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2))) := by
          rw [show |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2) =
            |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| * (1 / quadSingVal κ m_o j.1 ^ 2) / (m_o : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hinner_abs (by positivity)
      _ ≤ (|⟪y, quadLeftSingVec κ m_o j⟫_ℝ| * (2 / σ k₀ ^ 2) / (m_o : ℝ)) *
            (Real.sqrt (m_o : ℝ) * (C_K ^ 2 / (6 * (m_o : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hinv_le j hj) (abs_nonneg _)) hm_pos.le) (by positivity)
      _ = (C_K ^ 2 / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)) *
            |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| := by
          have hsq : Real.sqrt (m_o : ℝ) ^ 2 = (m_o : ℝ) := Real.sq_sqrt hm_pos.le
          field_simp [hm_pos.ne', hsqrt_pos.ne', hσk_pos.ne']; rw [hsq]; ring
  calc |∑ j ∈ s, (⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          ∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t|
      ≤ ∑ j ∈ s, |(⟪y, quadLeftSingVec κ m_o j⟫_ℝ / ((m_o : ℝ) * quadSingVal κ m_o j.1 ^ 2)) *
          ∑ t : Fin m_o, quadLeftSingVec κ m_o j t * E t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (C_K ^ 2 / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)) *
          |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| := Finset.sum_le_sum hterm_abs
    _ = (C_K ^ 2 / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)) *
          ∑ j ∈ s, |⟪y, quadLeftSingVec κ m_o j⟫_ℝ| := (Finset.mul_sum _ _ _).symm
    _ ≤ (C_K ^ 2 / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)) *
          (Real.sqrt ((k₀ + 1 : ℕ) : ℝ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (sum_filter_abs_inner_le hkm (orthonormal_quadLeftSingVec κ m_o) y) (by positivity)
    _ = C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ /
          (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2) := by push_cast; ring

/-- Equivalent real-power form of the coordinatewise quadrature residual bound (`coarse.tex` L479)
with denominator `3 * m_o ^ (5 / 2) * σ_{k₀}²`. -/
theorem general_quadrature_residual_coord_rpow_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m_o k₀ : ℕ} (hm_o : 1 ≤ m_o)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m_o k₀)
    (y : EuclideanSpace ℝ (Fin m_o)) (i : Fin m_o) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    |unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ (k₀ + 1) m_o y) i -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k₀ + 1),
          ⟪y, quadLeftSingVec κ m_o j⟫_ℝ * quadLeftSingVec κ m_o j i| ≤
      C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ /
        (3 * (m_o : ℝ) ^ ((5 : ℝ) / 2) * σ k₀ ^ 2) := by
  have hm_pos : (0 : ℝ) < m_o := Nat.cast_pos.mpr hm_o
  have hrpow : (m_o : ℝ) ^ ((5 : ℝ) / 2) = (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) := by
    rw [show ((5 : ℝ) / 2) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hm_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hrpow, ← mul_assoc 3]; exact general_quadrature_residual_coord_le κ hκ hm_o hcut y i

/-- At `k = 0`, the general estimator vanishes and the residual norm equals the spectral tail
residual norm with zero quadrature error. -/
theorem general_quadrature_residual_zero (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m_o : ℕ) (y : EuclideanSpace ℝ (Fin m_o)) :
    ‖unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ 0 m_o y) - y‖ =
      Real.sqrt (spectralTailResidualSq (quadLeftSingVec κ m_o) y 0) := by
  rw [generalSpectralCutoff_zero, map_zero, zero_sub, norm_neg,
    spectralTailResidualSq_zero_of_orthonormal (orthonormal_quadLeftSingVec κ m_o),
    Real.sqrt_sq (norm_nonneg y)]

/-- Full `ℓ²` residual norm bound (`\eqref{eq:resi}`, `coarse.tex` L483–485) for the general
quadrature spectral cut-off estimator below the spectral cutoff. -/
theorem general_quadrature_residual_norm_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m_o k₀ : ℕ} (hm_o : 1 ≤ m_o)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m_o k₀)
    (y : EuclideanSpace ℝ (Fin m_o)) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ (k₀ + 1) m_o y) - y‖ ≤
      Real.sqrt (spectralTailResidualSq (quadLeftSingVec κ m_o) y (k₀ + 1)) +
        C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * σ k₀ ^ 2 * (m_o : ℝ) ^ 2) := by
  intro σ
  have hm_pos : (0 : ℝ) < m_o := Nat.cast_pos.mpr hm_o
  have hsqrt_pos : 0 < Real.sqrt (m_o : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hC := hκ.nonneg
  have hσk_pos : 0 < σ k₀ := ((belowSpectralCutoff_iff _ _ _ _).mp hcut k₀ le_rfl).1
  let u := unnormEvalOp κ hκ m_o (generalSpectralCutoff κ hκ (k₀ + 1) m_o y)
  let p : EuclideanSpace ℝ (Fin m_o) :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k₀ + 1),
      ⟪y, quadLeftSingVec κ m_o j⟫_ℝ • quadLeftSingVec κ m_o j
  have hp_norm : ‖p - y‖ =
      Real.sqrt (spectralTailResidualSq (quadLeftSingVec κ m_o) y (k₀ + 1)) :=
    norm_sub_orthonormal_proj (orthonormal_quadLeftSingVec κ m_o) y (k₀ + 1)
  have hp_apply : ∀ i : Fin m_o, p i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m_o ↦ j.1 < k₀ + 1),
        ⟪y, quadLeftSingVec κ m_o j⟫_ℝ * quadLeftSingVec κ m_o j i := fun i ↦ by
    dsimp only [p]; rw [euclideanSpace_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
  let B : ℝ :=
    C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * (m_o : ℝ) ^ 2 * Real.sqrt (m_o : ℝ) * σ k₀ ^ 2)
  have hup_sq : ‖u - p‖ ^ 2 ≤
      (C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * σ k₀ ^ 2 * (m_o : ℝ) ^ 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m_o, ‖(u - p) i‖ ^ 2
        ≤ ∑ _i : Fin m_o, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, hp_apply i]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (general_quadrature_residual_coord_le κ hκ hm_o hcut y i) 2
      _ = (m_o : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * σ k₀ ^ 2 * (m_o : ℝ) ^ 2)) ^ 2 := by
          dsimp only [B]; have hsq : Real.sqrt (m_o : ℝ) ^ 2 = (m_o : ℝ) := Real.sq_sqrt hm_pos.le
          field_simp [hm_pos.ne', hsqrt_pos.ne', hσk_pos.ne']; rw [hsq]; ring
  have hup_le : ‖u - p‖ ≤
      C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * σ k₀ ^ 2 * (m_o : ℝ) ^ 2) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hup_sq
  calc ‖u - y‖ = ‖(p - y) + (u - p)‖ := by congr 1; abel
    _ ≤ ‖p - y‖ + ‖u - p‖ := norm_add_le _ _
    _ ≤ Real.sqrt (spectralTailResidualSq (quadLeftSingVec κ m_o) y (k₀ + 1)) +
          C_K ^ 2 * Real.sqrt (k₀ + 1 : ℝ) * ‖y‖ / (3 * σ k₀ ^ 2 * (m_o : ℝ) ^ 2) := by
        rw [hp_norm]; exact add_le_add le_rfl hup_le

end GeneralQuadratureResidual

/-! ### A Priori Balancing Rule (`\eqref{apriorimo}`) -/

section APrioriBalancing

/-- A priori balancing block size `o = (m² δ² / ‖g'‖²)^(1/3)` (`\eqref{apriorimo}`,
`coarse.tex` L517–519) equalizing `‖g'‖² / m_o` and `(m_o / o) δ²` when `m_o = m / o`. -/
def aPrioriBalancingBlockSize (m normG' δ : ℝ) : ℝ :=
  (m ^ 2 * δ ^ 2 / normG' ^ 2) ^ ((1 : ℝ) / 3)
theorem aPrioriBalancingBlockSize_def (m normG' δ : ℝ) :
    aPrioriBalancingBlockSize m normG' δ = (m ^ 2 * δ ^ 2 / normG' ^ 2) ^ ((1 : ℝ) / 3) := by rfl
theorem aPrioriBalancingBlockSize_pos {m normG' δ : ℝ} (hm : 0 < m) (hg' : 0 < normG')
    (hδ : 0 < δ) : 0 < aPrioriBalancingBlockSize m normG' δ := by
  rw [aPrioriBalancingBlockSize_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Equivalence (`\eqref{apriorimo}`): for positive `m, o, ‖g'‖, δ`, the bias bound
`‖g'‖² / (m / o)` balances the variance `((m / o) / o) δ²` if and only if
`o = (m² δ² / ‖g'‖²)^(1/3)`. -/
theorem aPrioriBalancing_iff {m o normG' δ : ℝ} (hm : 0 < m) (ho : 0 < o) (hg' : 0 < normG')
    (hδ : 0 < δ) :
    normG' ^ 2 / (m / o) = ((m / o) / o) * δ ^ 2 ↔
      o = aPrioriBalancingBlockSize m normG' δ := by
  have hbase_pos : 0 < m ^ 2 * δ ^ 2 / normG' ^ 2 := by positivity
  have hcube : normG' ^ 2 / (m / o) = ((m / o) / o) * δ ^ 2 ↔
      o ^ 3 = m ^ 2 * δ ^ 2 / normG' ^ 2 :=
    ⟨fun h ↦ by field_simp [hm.ne', ho.ne', hg'.ne'] at h ⊢; linarith,
     fun h ↦ by field_simp [hm.ne', ho.ne', hg'.ne'] at h ⊢; linarith⟩
  rw [hcube, aPrioriBalancingBlockSize_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc o = (o ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast o 3, ← Real.rpow_mul ho.le]; norm_num
      _ = (m ^ 2 * δ ^ 2 / normG' ^ 2) ^ ((1 : ℝ) / 3) := by rw [h]
  · rw [h, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]; norm_num

/-- At `o = aPrioriBalancingBlockSize m normG' δ` and `m_o = m / o`, the bias and variance
contributions in `coarse.tex` L514 are equal. -/
theorem aPrioriBalancing_eq {m normG' δ : ℝ} (hm : 0 < m) (hg' : 0 < normG') (hδ : 0 < δ) :
    let o := aPrioriBalancingBlockSize m normG' δ
    let m_o := m / o
    normG' ^ 2 / m_o = (m_o / o) * δ ^ 2 :=
  (aPrioriBalancing_iff hm (aPrioriBalancingBlockSize_pos hm hg' hδ) hg' hδ).mpr rfl

end APrioriBalancing

/-! ### Multiscale Discrepancy Principle: Algorithm 1 (`\label{algorithm1}`) -/

section Algorithm1

/-- Block size `o_i = a ^ (n - n₀ - i)` at scale step `i` of Algorithm 1 (`coarse.tex` L581). -/
def multiscaleBlockSize (a n n₀ i : ℕ) : ℕ := a ^ (n - n₀ - i)
theorem multiscaleBlockSize_def (a n n₀ i : ℕ) :
    multiscaleBlockSize a n n₀ i = a ^ (n - n₀ - i) := by rfl

/-- Coarse discretization dimension `m_{o_i} = a ^ (n₀ + i)` at scale step `i` of Algorithm 1. -/
def multiscaleCoarseDim (a n₀ i : ℕ) : ℕ := a ^ (n₀ + i)
theorem multiscaleCoarseDim_def (a n₀ i : ℕ) :
    multiscaleCoarseDim a n₀ i = a ^ (n₀ + i) := by rfl

theorem multiscaleBlockSize_pos {a : ℕ} (ha : 1 ≤ a) (n n₀ i : ℕ) :
    1 ≤ multiscaleBlockSize a n n₀ i := by
  rw [multiscaleBlockSize_def]; exact Nat.one_le_pow _ _ ha

theorem multiscaleBlockSize_dvd (a n n₀ i : ℕ) : multiscaleBlockSize a n n₀ i ∣ a ^ n := by
  rw [multiscaleBlockSize_def]; exact pow_dvd_pow a (by omega)

theorem multiscaleCoarseDim_mul_blockSize (a : ℕ) {n n₀ i : ℕ} (hn : n₀ ≤ n) (hi : i ≤ n - n₀) :
    multiscaleCoarseDim a n₀ i * multiscaleBlockSize a n n₀ i = a ^ n := by
  rw [multiscaleCoarseDim_def, multiscaleBlockSize_def, ← pow_add]
  exact congrArg (a ^ ·) (by omega)

theorem div_multiscaleBlockSize_eq {a : ℕ} (ha : 1 ≤ a) {n n₀ i : ℕ} (hn : n₀ ≤ n)
    (hi : i ≤ n - n₀) :
    a ^ n / multiscaleBlockSize a n n₀ i = multiscaleCoarseDim a n₀ i := by
  rw [← multiscaleCoarseDim_mul_blockSize a hn hi]
  exact Nat.mul_div_cancel _ (multiscaleBlockSize_pos ha n n₀ i)

theorem multiscaleBlockSize_succ {a : ℕ} (ha : 1 ≤ a) {n n₀ i : ℕ} (hi : i < n - n₀) :
    multiscaleBlockSize a n n₀ (i + 1) = multiscaleBlockSize a n n₀ i / a := by
  rw [multiscaleBlockSize_def, multiscaleBlockSize_def,
    show n - n₀ - i = (n - n₀ - (i + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ ha]

@[simp] theorem multiscaleBlockSize_end (a n n₀ : ℕ) :
    multiscaleBlockSize a n n₀ (n - n₀) = 1 := by
  rw [multiscaleBlockSize_def, Nat.sub_self, pow_zero]

theorem multiscaleCoarseDim_end (a : ℕ) {n n₀ : ℕ} (hn : n₀ ≤ n) :
    multiscaleCoarseDim a n₀ (n - n₀) = a ^ n := by
  rw [multiscaleCoarseDim_def, Nat.add_sub_cancel' hn]

/-- Structurally recursive `while`-loop kernel for Algorithm 1 (`\label{algorithm1}`,
`coarse.tex` L584–591): starting at scale index `i` with `rem` refinement steps remaining,
advance `i ↦ i + 1` while `k_dp i ≤ k_dp (i + 1)` and stop at the first strict decrease or at
the finest scale `i + rem`. -/
def multiscaleDiscrepancyLoop (k_dp : ℕ → ℕ) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, rem + 1 =>
      if k_dp i ≤ k_dp (i + 1) then multiscaleDiscrepancyLoop k_dp (i + 1) rem else i

/-- Scale index `i* ∈ {0, ..., steps}` chosen by Algorithm 1 (`\label{algorithm1}`) given the
discrepancy cutoff schedule `k_dp : ℕ → ℕ` across `steps = n - n₀` refinement steps. -/
def multiscaleDiscrepancyStep (steps : ℕ) (k_dp : ℕ → ℕ) : ℕ :=
  multiscaleDiscrepancyLoop k_dp 0 steps
theorem multiscaleDiscrepancyStep_def (steps : ℕ) (k_dp : ℕ → ℕ) :
    multiscaleDiscrepancyStep steps k_dp = multiscaleDiscrepancyLoop k_dp 0 steps := by rfl

private lemma multiscaleDiscrepancyLoop_bounds (k_dp : ℕ → ℕ) (i rem : ℕ) :
    i ≤ multiscaleDiscrepancyLoop k_dp i rem ∧ multiscaleDiscrepancyLoop k_dp i rem ≤ i + rem := by
  induction rem generalizing i with
  | zero => simp [multiscaleDiscrepancyLoop]
  | succ rem ih =>
      simp only [multiscaleDiscrepancyLoop]; split_ifs
      · obtain ⟨h1, h2⟩ := ih (i + 1); omega
      · omega

/-- Termination bound: Algorithm 1 always terminates within `steps = n - n₀` iterations. -/
theorem multiscaleDiscrepancyStep_le (steps : ℕ) (k_dp : ℕ → ℕ) :
    multiscaleDiscrepancyStep steps k_dp ≤ steps := by
  rw [multiscaleDiscrepancyStep_def]
  simpa only [zero_add] using (multiscaleDiscrepancyLoop_bounds k_dp 0 steps).2

private lemma multiscaleDiscrepancyLoop_monotone_before (k_dp : ℕ → ℕ) (i rem : ℕ) :
    ∀ j, i ≤ j → j < multiscaleDiscrepancyLoop k_dp i rem → k_dp j ≤ k_dp (j + 1) := by
  induction rem generalizing i with
  | zero => intro j hij hlt; simp only [multiscaleDiscrepancyLoop] at hlt; omega
  | succ rem ih =>
      intro j hij hlt; simp only [multiscaleDiscrepancyLoop] at hlt; split_ifs at hlt with hstep
      · rcases eq_or_lt_of_le hij with rfl | hgt
        · exact hstep
        · exact ih (i + 1) j hgt hlt
      · omega

/-- Loop invariant: `k_dp` is nondecreasing on every step strictly prior to the selected index. -/
theorem multiscaleDiscrepancyStep_monotone_before (steps : ℕ) (k_dp : ℕ → ℕ) {j : ℕ}
    (hj : j < multiscaleDiscrepancyStep steps k_dp) : k_dp j ≤ k_dp (j + 1) :=
  multiscaleDiscrepancyLoop_monotone_before k_dp 0 steps j (Nat.zero_le j) hj

private lemma multiscaleDiscrepancyLoop_stop_or_max (k_dp : ℕ → ℕ) (i rem : ℕ) :
    multiscaleDiscrepancyLoop k_dp i rem = i + rem ∨
      k_dp (multiscaleDiscrepancyLoop k_dp i rem + 1) <
        k_dp (multiscaleDiscrepancyLoop k_dp i rem) := by
  induction rem generalizing i with
  | zero => left; simp [multiscaleDiscrepancyLoop]
  | succ rem ih =>
      simp only [multiscaleDiscrepancyLoop]; split_ifs with hstep
      · rcases ih (i + 1) with hmax | hdec
        · left; omega
        · right; exact hdec
      · right; omega

/-- Exact stopping condition of Algorithm 1: either the finest resolution `steps` is reached, or
a strict decrease `k_dp (i* + 1) < k_dp i*` is detected immediately after `i*`. -/
theorem multiscaleDiscrepancyStep_stop_or_max (steps : ℕ) (k_dp : ℕ → ℕ) :
    multiscaleDiscrepancyStep steps k_dp = steps ∨
      k_dp (multiscaleDiscrepancyStep steps k_dp + 1) <
        k_dp (multiscaleDiscrepancyStep steps k_dp) := by
  rw [multiscaleDiscrepancyStep_def]
  simpa only [zero_add] using multiscaleDiscrepancyLoop_stop_or_max k_dp 0 steps

/-- First-local-maximum property of Algorithm 1: the selected scale `i*` maximizes `k_dp` over
`{0, ..., min (i* + 1) steps}` (and in particular over `{0, ..., i*}`). -/
theorem multiscaleDiscrepancyStep_is_first_local_max (steps : ℕ) (k_dp : ℕ → ℕ) {j : ℕ}
    (hj : j ≤ min (multiscaleDiscrepancyStep steps k_dp + 1) steps) :
    k_dp j ≤ k_dp (multiscaleDiscrepancyStep steps k_dp) := by
  set iStar := multiscaleDiscrepancyStep steps k_dp
  have hprefix : ∀ r ≤ iStar, k_dp r ≤ k_dp iStar := fun r hr ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    induction d generalizing r with
    | zero => rw [add_zero] at hd; rw [hd]
    | succ d ih =>
        exact (multiscaleDiscrepancyStep_monotone_before steps k_dp (by omega)).trans
          (ih (r + 1) (by omega) (by omega))
  rcases le_or_gt j iStar with hle | hgt
  · exact hprefix j hle
  · have hj_eq : j = iStar + 1 := by have h1 := hj.trans (min_le_left _ _); omega
    have hi_lt : iStar < steps := by have h2 := hj.trans (min_le_right _ _); omega
    rcases multiscaleDiscrepancyStep_stop_or_max steps k_dp with hmax | hdec
    · exact absurd hmax hi_lt.ne
    · rw [hj_eq]; exact hdec.le

/-- If `k_dp` is nondecreasing across all `steps` refinement steps, Algorithm 1 advances all the
way to the finest scale `steps`. -/
theorem multiscaleDiscrepancyStep_eq_steps_of_monotone (steps : ℕ) (k_dp : ℕ → ℕ)
    (hmono : ∀ j < steps, k_dp j ≤ k_dp (j + 1)) :
    multiscaleDiscrepancyStep steps k_dp = steps := by
  by_contra hne
  have hlt : multiscaleDiscrepancyStep steps k_dp < steps :=
    lt_of_le_of_ne (multiscaleDiscrepancyStep_le steps k_dp) hne
  rcases multiscaleDiscrepancyStep_stop_or_max steps k_dp with hmax | hdec
  · exact hne hmax
  · exact not_le_of_gt hdec (hmono _ hlt)

/-- Discrepancy cutoff schedule `k^δ_{dp}(m_{o_i})` for `deriv2` across Algorithm 1 scales. -/
def deriv2ScaleCutoff (a n n₀ : ℕ) (τ normG' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) (i : ℕ) : ℕ :=
  let o := multiscaleBlockSize a n n₀ i
  let m_o := a ^ n / o
  discrepancyCutoff (discreteSinVec m_o) (fineGridBlockAverage (a ^ n) o gNoisy)
    (deriv2DiscrepancyThreshold τ normG' δ m_o o)
theorem deriv2ScaleCutoff_def (a n n₀ : ℕ) (τ normG' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) (i : ℕ) :
    deriv2ScaleCutoff a n n₀ τ normG' δ gNoisy i =
      let o := multiscaleBlockSize a n n₀ i
      let m_o := a ^ n / o
      discrepancyCutoff (discreteSinVec m_o) (fineGridBlockAverage (a ^ n) o gNoisy)
        (deriv2DiscrepancyThreshold τ normG' δ m_o o) := by rfl

/-- Scale index `i*` selected by Algorithm 1 for `deriv2`. -/
def multiscaleDeriv2Step (a n n₀ : ℕ) (τ normG' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) : ℕ :=
  multiscaleDiscrepancyStep (n - n₀) (deriv2ScaleCutoff a n n₀ τ normG' δ gNoisy)
theorem multiscaleDeriv2Step_def (a n n₀ : ℕ) (τ normG' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) :
    multiscaleDeriv2Step a n n₀ τ normG' δ gNoisy =
      multiscaleDiscrepancyStep (n - n₀) (deriv2ScaleCutoff a n n₀ τ normG' δ gNoisy) := by rfl

/-- Full adaptive multiscale estimator `\overline{f}^\delta_{k^\delta_{dp}, m_{o_{i*}}}` returned
by Algorithm 1 (`\label{algorithm1}`, Line 14) for `deriv2`. -/
def multiscaleDeriv2Estimator {Ω : Type*} (a n n₀ : ℕ) (τ normG' : ℝ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    Lp ℝ 2 unitIccMeasure :=
  let gNoisy := noisyData (deriv2ExactData (a ^ n) f) δ Z ω
  let i := multiscaleDeriv2Step a n n₀ τ normG' δ gNoisy
  deriv2AveragedEstimator (multiscaleBlockSize a n n₀ i)
    (deriv2ScaleCutoff a n n₀ τ normG' δ gNoisy i) (a ^ n) f δ Z ω
theorem multiscaleDeriv2Estimator_def {Ω : Type*} (a n n₀ : ℕ) (τ normG' : ℝ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    multiscaleDeriv2Estimator a n n₀ τ normG' f δ Z ω =
      let gNoisy := noisyData (deriv2ExactData (a ^ n) f) δ Z ω
      let i := multiscaleDeriv2Step a n n₀ τ normG' δ gNoisy
      deriv2AveragedEstimator (multiscaleBlockSize a n n₀ i)
        (deriv2ScaleCutoff a n n₀ τ normG' δ gNoisy i) (a ^ n) f δ Z ω := by rfl

/-- The adaptive estimator `multiscaleDeriv2Estimator` satisfies the exact `deriv2` discrepancy
criterion at its selected scale `i*`. -/
theorem multiscaleDeriv2Estimator_residual_le {Ω : Type*} (a n n₀ : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (normG' : ℝ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    let gNoisy := noisyData (deriv2ExactData (a ^ n) f) δ Z ω
    let i := multiscaleDeriv2Step a n n₀ τ normG' δ gNoisy
    let o := multiscaleBlockSize a n n₀ i
    let m_o := a ^ n / o
    ‖deriv2SemiDiscreteOp m_o (multiscaleDeriv2Estimator a n n₀ τ normG' f δ Z ω) -
        fineGridBlockAverage (a ^ n) o gNoisy‖ ≤
      deriv2DiscrepancyThreshold τ normG' δ m_o o := by
  intro gNoisy i o m_o
  rw [multiscaleDeriv2Estimator_def]; dsimp only
  rw [deriv2AveragedEstimator_def, deriv2ScaleCutoff_def]
  exact deriv2_residual_discrepancyCutoff_le m_o (fineGridBlockAverage (a ^ n) o gNoisy)
    (deriv2DiscrepancyThreshold_nonneg hτ normG' δ m_o o)

/-- Discrepancy cutoff schedule `k^δ_{dp}(m_{o_i})` for a general `C²` kernel `κ` across
Algorithm 1 scales using the `C²` systematic-error threshold (`coarse.tex` L495–498). -/
def generalScaleCutoff (κ : ℝ → ℝ → ℝ) (a n n₀ : ℕ) (τ normG'' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) (i : ℕ) : ℕ :=
  let o := multiscaleBlockSize a n n₀ i
  let m_o := a ^ n / o
  discrepancyCutoff (quadLeftSingVec κ m_o) (fineGridBlockAverage (a ^ n) o gNoisy)
    (generalDiscrepancyThreshold τ normG'' δ m_o o)
theorem generalScaleCutoff_def (κ : ℝ → ℝ → ℝ) (a n n₀ : ℕ) (τ normG'' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) (i : ℕ) :
    generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy i =
      let o := multiscaleBlockSize a n n₀ i
      let m_o := a ^ n / o
      discrepancyCutoff (quadLeftSingVec κ m_o) (fineGridBlockAverage (a ^ n) o gNoisy)
        (generalDiscrepancyThreshold τ normG'' δ m_o o) := by rfl

/-- Scale index `i*` selected by Algorithm 1 for a general `C²` kernel `κ`. -/
def multiscaleGeneralStep (κ : ℝ → ℝ → ℝ) (a n n₀ : ℕ) (τ normG'' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) : ℕ :=
  multiscaleDiscrepancyStep (n - n₀) (generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy)
theorem multiscaleGeneralStep_def (κ : ℝ → ℝ → ℝ) (a n n₀ : ℕ) (τ normG'' δ : ℝ)
    (gNoisy : EuclideanSpace ℝ (Fin (a ^ n))) :
    multiscaleGeneralStep κ a n n₀ τ normG'' δ gNoisy =
      multiscaleDiscrepancyStep (n - n₀) (generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy) := by
  rfl

/-- Full adaptive multiscale estimator `\overline{\tilde{f}}^\delta_{k^\delta_{dp}, m_{o_{i*}}}`
returned by Algorithm 1 (`\label{algorithm1}`, Line 14) for a general `C²` kernel `κ`. -/
def multiscaleGeneralEstimator {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (a n n₀ : ℕ) (τ normG'' : ℝ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    Lp ℝ 2 unitIccMeasure :=
  let gNoisy := noisyData (generalExactData κ hκ (a ^ n) f) δ Z ω
  let i := multiscaleGeneralStep κ a n n₀ τ normG'' δ gNoisy
  generalAveragedEstimator κ hκ (multiscaleBlockSize a n n₀ i)
    (generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy i) (a ^ n) f δ Z ω
theorem multiscaleGeneralEstimator_def {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (a n n₀ : ℕ) (τ normG'' : ℝ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    multiscaleGeneralEstimator κ hκ a n n₀ τ normG'' f δ Z ω =
      let gNoisy := noisyData (generalExactData κ hκ (a ^ n) f) δ Z ω
      let i := multiscaleGeneralStep κ a n n₀ τ normG'' δ gNoisy
      generalAveragedEstimator κ hκ (multiscaleBlockSize a n n₀ i)
        (generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy i) (a ^ n) f δ Z ω := by rfl

/-- The spectral tail residual of `multiscaleGeneralEstimator` at its selected scale `i*` meets
the general discrepancy threshold (`\eqref{dp}`). -/
theorem multiscaleGeneralEstimator_spectralTailResidual_le {Ω : Type*} (κ : ℝ → ℝ → ℝ)
    {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (a n n₀ : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (normG'' : ℝ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin (a ^ n) → Ω → ℝ) (ω : Ω) :
    let gNoisy := noisyData (generalExactData κ hκ (a ^ n) f) δ Z ω
    let i := multiscaleGeneralStep κ a n n₀ τ normG'' δ gNoisy
    let o := multiscaleBlockSize a n n₀ i
    let m_o := a ^ n / o
    let k := generalScaleCutoff κ a n n₀ τ normG'' δ gNoisy i
    Real.sqrt (spectralTailResidualSq (quadLeftSingVec κ m_o)
        (fineGridBlockAverage (a ^ n) o gNoisy) k) ≤
      generalDiscrepancyThreshold τ normG'' δ m_o o := by
  intro gNoisy i o m_o k
  dsimp only [k]; rw [generalScaleCutoff_def]
  exact spectralTailResidual_discrepancyCutoff_le (quadLeftSingVec κ m_o)
    (fineGridBlockAverage (a ^ n) o gNoisy) (generalDiscrepancyThreshold_nonneg hτ normG'' δ m_o o)

end Algorithm1

end Papers.arxiv_2401_16250
