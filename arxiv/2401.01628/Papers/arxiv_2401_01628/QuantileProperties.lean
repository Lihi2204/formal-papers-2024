module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2401_01628.Defs
public import Papers.arxiv_2401_01628.SingularKernels
public import Papers.arxiv_2401_01628.UnivariateKTransform
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Quantile Properties, Zoom-In Densities, and MM Algorithm

Formalizes Sections 1, 2, 4, and Appendix A of Chakroborty, Iyer, and Trindade (`arXiv:2401.01628`)
under standard Lean axioms.

## Main declarations

- Univariate & canonical bridges: `symmetricQuantile_eq_genInvCdf`, `symmetricQuantile_cdf_eq`,
  `symmetricQuantile_le_iff`, `monotoneOn_symmetricQuantile`, `uniformCdf_quantile_witness`,
  `cdf_withDensity_eq_setIntegral_Iic`, `kTransform_one_eq_signedCdf_cdf`,
  `isMinOn_kFunction1D_iff`, `quantile_half_isMinOn_kFunction1D`.
- Equivariance: `kFunction_map_linearIsometryEquiv`, `kTransform_map_linearIsometryEquiv`,
  `geomQuantileObj_map_linearIsometryEquiv`, `isMinOn_geomQuantileObj_map_linearIsometryEquiv`,
  `kFunction_map_add_right`, `kTransform_map_add_right`, `geomQuantileObj_map_add_right`,
  `isMinOn_geomQuantileObj_map_add_right`, `empiricalGeomQuantileObj_linearIsometryEquiv`,
  `empiricalGeomQuantileObj_add_right`, `isMinOn_empiricalGeomQuantileObj_linearIsometryEquiv`,
  `isMinOn_empiricalGeomQuantileObj_add_right`, `exists_isMinOn_empiricalGeomQuantileObj`.
- Coercivity, K-transform & duality: `lipschitzWith_kFunction`, `continuous_geomQuantileObj`,
  `convexOn_geomQuantileObj`, `kFunction_linear_lower_bound`, `geomQuantileObj_linear_lower_bound`,
  `kConjugate_ne_bot`, `kConjugate_ne_top_of_norm_lt_one`, `kConjugate_eq_top_of_one_lt_norm`,
  `kConjugate_eq_neg_iInf_geomQuantileObj`, `fenchelConjugate_kConjugate_eq`,
  `tendsto_geomQuantileObj_cocompact`, `exists_isMinOn_geomQuantileObj`,
  `existsUnique_isMinOn_geomQuantileObj`, `kConjugate_eq_of_kTransform_eq`,
  `mem_subdifferential_kFunction_iff`, `subdifferential_kConjugate_iff_kTransform_eq`,
  `subdifferential_kConjugate_iff_forall_toReal_le`, `hasFDerivAt_geomQuantileObj`,
  `hasGradientAt_geomQuantileObj`, `isMinOn_geomQuantileObj_iff_kTransform_eq`,
  `norm_kTransform_lt_one`, `kTransform_injective`, `bijOn_kTransform`,
  `kTransform_one_eq_signedCdf`, `hessianOpKFunction_symm`, `hessianOpKFunction_pos_definite`.
- Zoom-in & MM: `isBoundedPdf_unitDiskUniformDensity`, `gradient_kFunction_unitDiskUniformDensity`,
  `isBoundedPdf_multivariateGaussianPDFReal`, `isBoundedPdf_bananaDensity`,
  `integrable_mmSurrogate_integrand`, `mmSurrogate_eq_add_norm_sq`, `hasFDerivAt_mmSurrogate`,
  `hasGradientAt_mmSurrogate`, `gradient_mmSurrogate_mmUpdate`, `isMinOn_mmSurrogate_mmUpdate`,
  `geomQuantileObj_mmUpdate_le`, `geomQuantileObj_mmUpdate_le_pdf`.

## Source correspondence

- `Main.tex`: Secs. 1–2 (193–214, 251, 269, 314–322, 342,
  458–470), Sec. 3 (`Main.tex:1214`), Sec. 4 (735–770, `\ref{eq:main equation}`), Appendix A
  (895–907, `\ref{eqn: MM 1.2}`).

## Formalization notes

None here; see `Defs.lean` and `Papers/arxiv_2401_01628/README.md#formalization-notes` for Section 3
poly-Laplacian constant discrepancies.
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology InnerProductSpace BigOperators Gradient

private lemma integrable_unitDir {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖⁻¹ • (s - x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h : ‖s - x‖ = 0 <;> simp [h]

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma pdfMeasure_ae_ne {d : ℕ} (hd : 1 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (s : EuclideanSpace ℝ (Fin d)) : ∀ᵐ x ∂(pdfMeasure d ρ), x ≠ s :=
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ae_iff.mpr (by rw [pdfMeasure_def]; simp [withDensity_absolutelyContinuous volume _
    (measure_singleton s)])

/-! ### Section 1: Univariate Quantiles and Signed CDFs -/

/-- The symmetric quantile `Q̄(s)` coincides with `ProbabilityTheory.genInvCdf F ((s + 1) / 2)`
(`Main.tex:194, 213`). -/
theorem symmetricQuantile_eq_genInvCdf (F : ℝ → ℝ) (s : ℝ) :
    symmetricQuantile F s = ProbabilityTheory.genInvCdf F ((s + 1) / 2) := by
  rw [symmetricQuantile_def, ProbabilityTheory.genInvCdf_apply, ProbabilityTheory.genInvCdf_apply]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, signedCdf_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `symmetricQuantile (ProbabilityTheory.cdf μ) s` coincides with `μ.quantile ((s + 1) / 2)`. -/
theorem symmetricQuantile_cdf_eq (μ : Measure ℝ) (s : ℝ) :
    symmetricQuantile (ProbabilityTheory.cdf μ) s = μ.quantile ((s + 1) / 2) := by
  rw [symmetricQuantile_eq_genInvCdf, ProbabilityTheory.genInvCdf_cdf]

/-- Galois connection for `symmetricQuantile` on `(-1, 1)` (`Main.tex:213`). -/
theorem symmetricQuantile_le_iff {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1) 1) (x : ℝ) :
    symmetricQuantile F s ≤ x ↔ s ≤ signedCdf F x := by
  rw [symmetricQuantile_eq_genInvCdf,
    hF.genInvCdf_le_iff (by linarith [hs.1]) (by linarith [hs.2]), signedCdf_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Monotonicity of `symmetricQuantile F` on `(-1, 1)` (`Main.tex:213`). -/
theorem monotoneOn_symmetricQuantile {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F) :
    MonotoneOn (symmetricQuantile F) (Set.Ioo (-1) 1) := by
  intro s₁ hs₁ s₂ hs₂ h
  rw [symmetricQuantile_eq_genInvCdf, symmetricQuantile_eq_genInvCdf]
  exact hF.monotoneOn_genInvCdf ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ (by linarith)

/-- Non-vacuity witness: the uniform CDF on `[0, 1]`. -/
theorem uniformCdf_quantile_witness :
    let F : ℝ → ℝ := fun x ↦ min (max x 0) 1
    ProbabilityTheory.IsCdf F ∧ Continuous F ∧
      (∀ s ∈ Set.Ioo 0 1, ProbabilityTheory.genInvCdf F s = s) ∧
      (∀ s ∈ Set.Ioo (-1) 1, symmetricQuantile F s = (s + 1) / 2) := by
  intro F
  have hm : Monotone F := fun _ _ h ↦ min_le_min_right 1 (max_le_max_right 0 h)
  have hc : Continuous F := (continuous_id.max continuous_const).min continuous_const
  have hb : Tendsto F atBot (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_le_atBot 0] with x hx; simp [F, max_eq_right hx])
  have ht : Tendsto F atTop (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with x hx
    simp [F, max_eq_left (by linarith : 0 ≤ x), min_eq_right hx])
  have hF : ProbabilityTheory.IsCdf F :=
    ⟨hm, fun _ ↦ hc.continuousWithinAt, hb, ht⟩
  have hq : ∀ s ∈ Set.Ioo 0 1, ProbabilityTheory.genInvCdf F s = s := fun s hs ↦ le_antisymm
    ((hF.genInvCdf_le_iff hs.1 hs.2).mpr (by simp [F, max_eq_left hs.1.le, min_eq_left hs.2.le]))
    (by
      rw [ProbabilityTheory.genInvCdf_apply]
      refine le_csInf (hF.nonempty_setOf_le hs.2) fun x hx ↦ ?_
      rcases le_or_gt x 0 with hx0 | hx0
      · linarith [hs.1, (hx.trans (min_le_left _ _)).trans_eq (max_eq_right hx0)]
      · linarith [(hx.trans (min_le_left _ _)).trans_eq (max_eq_left hx0.le)])
  exact ⟨hF, hc, hq, fun s hs ↦ by
    rw [symmetricQuantile_eq_genInvCdf]; exact hq _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-! ### Section 1: Rotational and Translation Equivariance -/

/-- Orthogonal / rotational invariance of `kFunction`. -/
theorem kFunction_map_linearIsometryEquiv {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : kFunction (Measure.map Q μ) (Q s) = kFunction μ s := by
  rw [kFunction_def, kFunction_def, integral_map Q.continuous.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp; rw [← Q.map_sub, Q.norm_map, Q.norm_map])

/-- Rotational equivariance of `kTransform`. -/
theorem kTransform_map_linearIsometryEquiv {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : kTransform (Measure.map Q μ) (Q s) = Q (kTransform μ s) := by
  rw [kTransform_def, kTransform_def,
    integral_map Q.continuous.measurable.aemeasurable (by fun_prop)]
  change _ = Q.toContinuousLinearMap (∫ x, ‖s - x‖⁻¹ • (s - x) ∂μ)
  rw [← Q.toContinuousLinearMap.integral_comp_comm (integrable_unitDir μ s)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← Q.map_sub, Q.norm_map]; simp)

/-- Rotational invariance of `geomQuantileObj`. -/
theorem geomQuantileObj_map_linearIsometryEquiv {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) :
    geomQuantileObj (Measure.map Q μ) (Q v) (Q s) = geomQuantileObj μ v s := by
  have := isProb_map (μ := μ) Q.continuous.measurable
  rw [geomQuantileObj_eq_kFunction_sub, geomQuantileObj_eq_kFunction_sub,
    kFunction_map_linearIsometryEquiv, Q.inner_map_map]

/-- Rotational equivariance of geometric quantile minimizers (`Main.tex:269, 342`). -/
theorem isMinOn_geomQuantileObj_map_linearIsometryEquiv {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (geomQuantileObj (Measure.map Q μ) (Q v)) Set.univ (Q s) ↔
      IsMinOn (geomQuantileObj μ v) Set.univ s :=
  ⟨fun h y _ ↦ by simpa [geomQuantileObj_map_linearIsometryEquiv] using h (Set.mem_univ (Q y)),
   fun h y _ ↦ by obtain ⟨x, rfl⟩ := Q.surjective y
                  simpa [geomQuantileObj_map_linearIsometryEquiv] using h (Set.mem_univ x)⟩

/-- Translation formula for `kFunction`. -/
theorem kFunction_map_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (a s : EuclideanSpace ℝ (Fin d)) :
    kFunction (Measure.map (fun x ↦ x + a) μ) (s + a) = kFunction μ s - kFunction μ (-a) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a) :=
    (continuous_id.add continuous_const).measurable
  rw [kFunction_def, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin d), ‖x + a - (s + a)‖ - ‖x + a‖ =
    (‖x - s‖ - ‖x‖) - (‖x - (-a)‖ - ‖x‖) from fun x ↦ by
      rw [add_sub_add_right_eq_sub, sub_neg_eq_add]; ring]
  rw [integral_sub (integrable_kFunction_integrand μ s) (integrable_kFunction_integrand μ (-a)),
    ← kFunction_def, ← kFunction_def]

/-- Translation invariance of `kTransform`. -/
theorem kTransform_map_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (a s : EuclideanSpace ℝ (Fin d)) :
    kTransform (Measure.map (fun x ↦ x + a) μ) (s + a) = kTransform μ s := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + a) :=
    (continuous_id.add continuous_const).measurable
  rw [kTransform_def, kTransform_def, integral_map hm.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [add_sub_add_right_eq_sub])

/-- Translation formula for `geomQuantileObj`. -/
theorem geomQuantileObj_map_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (a v s : EuclideanSpace ℝ (Fin d)) :
    geomQuantileObj (Measure.map (fun x ↦ x + a) μ) v (s + a) =
      geomQuantileObj μ v s - geomQuantileObj μ v (-a) := by
  have := isProb_map (μ := μ)
    ((continuous_id.add continuous_const : Continuous fun x ↦ x + a).measurable)
  rw [geomQuantileObj_eq_kFunction_sub, geomQuantileObj_eq_kFunction_sub,
    geomQuantileObj_eq_kFunction_sub, kFunction_map_add_right, inner_add_right, inner_neg_right]
  ring

/-- Translation equivariance of geometric quantile minimizers (`Main.tex:269`). -/
theorem isMinOn_geomQuantileObj_map_add_right {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (a v s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (geomQuantileObj (Measure.map (fun x ↦ x + a) μ) v) Set.univ (s + a) ↔
      IsMinOn (geomQuantileObj μ v) Set.univ s := by
  refine ⟨fun h y _ ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy : geomQuantileObj (Measure.map (fun x ↦ x + a) μ) v (s + a) ≤
        geomQuantileObj (Measure.map (fun x ↦ x + a) μ) v (y + a) := h (Set.mem_univ (y + a))
    rw [geomQuantileObj_map_add_right, geomQuantileObj_map_add_right] at hy
    change geomQuantileObj μ v s ≤ geomQuantileObj μ v y; linarith
  · have hy : geomQuantileObj μ v s ≤ geomQuantileObj μ v (y - a) := h (Set.mem_univ (y - a))
    have h2 := geomQuantileObj_map_add_right μ a v (y - a); rw [sub_add_cancel] at h2
    have h1 := geomQuantileObj_map_add_right μ a v s
    change geomQuantileObj _ v (s + a) ≤ geomQuantileObj _ v y; linarith

/-- Rotational invariance of `empiricalGeomQuantileObj`. -/
theorem empiricalGeomQuantileObj_linearIsometryEquiv {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) :
    empiricalGeomQuantileObj (fun i ↦ Q (x i)) (Q v) (Q s) = empiricalGeomQuantileObj x v s := by
  simp only [empiricalGeomQuantileObj_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Q.map_sub, Q.norm_map, Q.norm_map, Q.inner_map_map, Q.inner_map_map]

/-- Translation shift formula for `empiricalGeomQuantileObj`. -/
theorem empiricalGeomQuantileObj_add_right {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a v s : EuclideanSpace ℝ (Fin d)) :
    empiricalGeomQuantileObj (fun i ↦ x i + a) v (s + a) =
      empiricalGeomQuantileObj x v s - empiricalGeomQuantileObj x v (-a) := by
  simp only [empiricalGeomQuantileObj_def, add_sub_add_right_eq_sub, sub_neg_eq_add]
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sub_right, inner_add_right]; ring

/-- Rotational equivariance of empirical geometric quantile minimizers (`Main.tex:342`). -/
theorem isMinOn_empiricalGeomQuantileObj_linearIsometryEquiv {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (empiricalGeomQuantileObj (fun i ↦ Q (x i)) (Q v)) Set.univ (Q s) ↔
      IsMinOn (empiricalGeomQuantileObj x v) Set.univ s :=
  ⟨fun h y _ ↦ by
      simpa [empiricalGeomQuantileObj_linearIsometryEquiv] using h (Set.mem_univ (Q y)),
   fun h y _ ↦ by
      obtain ⟨u, rfl⟩ := Q.surjective y
      simpa [empiricalGeomQuantileObj_linearIsometryEquiv] using h (Set.mem_univ u)⟩

/-- Translation equivariance of empirical geometric quantile minimizers (`Main.tex:342`). -/
theorem isMinOn_empiricalGeomQuantileObj_add_right {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a v s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (empiricalGeomQuantileObj (fun i ↦ x i + a) v) Set.univ (s + a) ↔
      IsMinOn (empiricalGeomQuantileObj x v) Set.univ s := by
  refine ⟨fun h y _ ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy : empiricalGeomQuantileObj (fun i ↦ x i + a) v (s + a) ≤
        empiricalGeomQuantileObj (fun i ↦ x i + a) v (y + a) := h (Set.mem_univ (y + a))
    rw [empiricalGeomQuantileObj_add_right, empiricalGeomQuantileObj_add_right] at hy
    change empiricalGeomQuantileObj x v s ≤ empiricalGeomQuantileObj x v y
    linarith
  · have hy : empiricalGeomQuantileObj x v s ≤ empiricalGeomQuantileObj x v (y - a) :=
      h (Set.mem_univ (y - a))
    have h2 := empiricalGeomQuantileObj_add_right x a v (y - a)
    rw [sub_add_cancel] at h2
    have h1 := empiricalGeomQuantileObj_add_right x a v s
    change empiricalGeomQuantileObj (fun i ↦ x i + a) v (s + a) ≤
      empiricalGeomQuantileObj (fun i ↦ x i + a) v y
    linarith

/-! ### Section 2: Coercivity, Fenchel Conjugate, Minimizers, and K-Transform Range -/

/-- The K-function is `1`-Lipschitz on `ℝ^d` for any probability measure. -/
theorem lipschitzWith_kFunction {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : LipschitzWith 1 (kFunction μ) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← Real.norm_eq_abs, kFunction_def, kFunction_def,
    ← integral_sub (integrable_kFunction_integrand μ s₁) (integrable_kFunction_integrand μ s₂)]
  refine (norm_integral_le_integral_norm _).trans (le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (dist s₁ s₂))
    (ae_of_all _ fun x ↦ ?_)) (by simp))
  dsimp only
  rw [show (‖x - s₁‖ - ‖x‖) - (‖x - s₂‖ - ‖x‖) = ‖x - s₁‖ - ‖x - s₂‖ by ring, Real.norm_eq_abs]
  simpa [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm] using
    abs_norm_sub_norm_le (x - s₁) (x - s₂)

/-- Continuity of `geomQuantileObj μ v` for any probability measure `μ`. -/
theorem continuous_geomQuantileObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v : EuclideanSpace ℝ (Fin d)) : Continuous (geomQuantileObj μ v) := by
  rw [show geomQuantileObj μ v = fun s ↦ kFunction μ s - ⟪v, s⟫_ℝ from
    funext (geomQuantileObj_eq_kFunction_sub μ v)]
  exact (lipschitzWith_kFunction μ).continuous.sub (continuous_const.inner continuous_id)

/-- Convexity of `geomQuantileObj μ v` for any probability measure `μ`. -/
theorem convexOn_geomQuantileObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (geomQuantileObj μ v) := by
  rw [show geomQuantileObj μ v = fun s ↦ kFunction μ s + ⟪-v, s⟫_ℝ from funext fun s ↦ by
    rw [geomQuantileObj_eq_kFunction_sub, inner_neg_left, sub_eq_add_neg]]
  exact (convexOn_kFunction μ).add ⟨convex_univ, fun s _ t _ a b _ _ _ ↦ by
    simp [smul_eq_mul, inner_add_right, real_inner_smul_right]⟩

private lemma exists_closedBall_measureReal_gt {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ 1 - ε < μ.real (Metric.closedBall 0 R) := by
  have hiU : (⋃ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) = Set.univ := by
    ext x; simp
  have ht1 : Tendsto (fun n : ℕ ↦ μ (Metric.closedBall 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, hiU, measure_univ] using tendsto_measure_iUnion_atTop (μ := μ)
      fun _ _ hmn _ hx ↦ mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hx).trans (Nat.cast_le.mpr hmn))
  have ht2 : Tendsto (fun n : ℕ ↦ μ.real (Metric.closedBall 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Measure.real_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht1
  obtain ⟨n, hn⟩ := (ht2.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).exists
  exact ⟨(n : ℝ), Nat.cast_nonneg n, hn⟩

/-- Coercive linear lower bound for `kFunction μ`. -/
theorem kFunction_linear_lower_bound {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : EuclideanSpace ℝ (Fin d), (1 - 2 * ε) * ‖s‖ - 2 * R ≤ kFunction μ s := by
  obtain ⟨R, hR0, hBR⟩ := exists_closedBall_measureReal_gt μ hε; refine ⟨R, hR0, fun s ↦ ?_⟩
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hint := integrable_kFunction_integrand μ s
  have hB : (‖s‖ - 2 * R) * μ.real B ≤ ∫ x in B, (‖x - s‖ - ‖x‖) ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_closedBall
      fun x hx ↦ by linarith [mem_closedBall_zero_iff.mp hx,
        (by simpa [sub_sub_cancel] using norm_sub_le x (x - s) : ‖s‖ ≤ ‖x‖ + ‖x - s‖)]
  have hBc : (-‖s‖) * μ.real Bᶜ ≤ ∫ x in Bᶜ, (‖x - s‖ - ‖x‖) ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_closedBall.compl
      fun x _ ↦ by
        linarith [(by simpa [sub_add_cancel] using norm_add_le (x - s) s : ‖x‖ ≤ ‖x - s‖ + ‖s‖)]
  have hsum : μ.real B + μ.real Bᶜ = 1 := by
    rw [measureReal_compl measurableSet_closedBall]; simp [B]
  have hB_le : μ.real B ≤ 1 := by linarith [measureReal_nonneg (μ := μ) (s := Bᶜ)]
  calc (1 - 2 * ε) * ‖s‖ - 2 * R ≤ (μ.real B - μ.real Bᶜ) * ‖s‖ - 2 * R * μ.real B := by
        nlinarith [norm_nonneg s, hR0, hB_le, hsum, hBR]
    _ = (‖s‖ - 2 * R) * μ.real B + (-‖s‖) * μ.real Bᶜ := by ring
    _ ≤ (∫ x in B, (‖x - s‖ - ‖x‖) ∂μ) + (∫ x in Bᶜ, (‖x - s‖ - ‖x‖) ∂μ) := add_le_add hB hBc
    _ = kFunction μ s := by rw [kFunction_def, integral_add_compl measurableSet_closedBall hint]

/-- Coercive linear lower bound for `geomQuantileObj μ v` when `‖v‖ < 1`. -/
theorem geomQuantileObj_linear_lower_bound {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ s : EuclideanSpace ℝ (Fin d), ((1 - ‖v‖) / 2) * ‖s‖ - 2 * R ≤ geomQuantileObj μ v s := by
  obtain ⟨R, hR0, hbound⟩ := kFunction_linear_lower_bound μ (by linarith : 0 < (1 - ‖v‖) / 4)
  refine ⟨R, hR0, fun s ↦ ?_⟩; rw [geomQuantileObj_eq_kFunction_sub]
  have hcs : ⟪v, s⟫_ℝ ≤ ‖v‖ * ‖s‖ := (le_abs_self _).trans (abs_real_inner_le_norm v s)
  have hk := hbound s; rw [show 1 - 2 * ((1 - ‖v‖) / 4) = (1 + ‖v‖) / 2 by ring] at hk; linarith

/-- `kConjugate μ v ≠ ⊥` for any measure `μ` and `v`. -/
theorem kConjugate_ne_bot {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : kConjugate μ v ≠ ⊥ := by
  rw [kConjugate_def]
  exact TauCeti.fenchelConjugate_coe_ne_bot (kFunction μ) v

/-- For `‖v‖ < 1`, the Fenchel conjugate `kConjugate μ v` is finite (`≠ ⊤`) (`Main.tex:460-462`). -/
theorem kConjugate_ne_top_of_norm_lt_one {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    kConjugate μ v ≠ ⊤ := by
  obtain ⟨R, _, hbound⟩ := geomQuantileObj_linear_lower_bound μ hv
  have hle : kConjugate μ v ≤ ((2 * R : ℝ) : EReal) := by
    rw [kConjugate_def]
    refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin d))) fun s ↦ ?_
    have hs := hbound s
    rw [geomQuantileObj_eq_kFunction_sub] at hs
    have hcs : 0 ≤ ((1 - ‖v‖) / 2) * ‖s‖ := mul_nonneg (by linarith) (norm_nonneg s)
    change ((⟪s, v⟫_ℝ : ℝ) : EReal) - (kFunction μ s : EReal) ≤ ((2 * R : ℝ) : EReal)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm]
    linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Outside the closed unit ball (`1 < ‖v‖`), `kConjugate μ v = ⊤` (`Main.tex:460-462`). -/
theorem kConjugate_eq_top_of_one_lt_norm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : 1 < ‖v‖) :
    kConjugate μ v = ⊤ := by
  by_contra hne
  let M : ℝ := (kConjugate μ v).toReal
  have hcoe : (M : EReal) = kConjugate μ v := EReal.coe_toReal hne (kConjugate_ne_bot μ v)
  have hv0 : 0 < ‖v‖ := zero_lt_one.trans hv
  have hv1 : 0 < ‖v‖ - 1 := sub_pos.mpr hv
  let t : ℝ := (max 0 M + 1) / (‖v‖ * (‖v‖ - 1))
  have ht : 0 ≤ t := div_nonneg (by positivity) (mul_nonneg hv0.le hv1.le)
  let s : EuclideanSpace ℝ (Fin d) := t • v
  have hk_le : kFunction μ s ≤ ‖s‖ := by
    have hdist := (lipschitzWith_kFunction μ).dist_le_mul s 0
    simp only [NNReal.coe_one, one_mul, kFunction_zero, dist_zero_right] at hdist
    exact (le_abs_self _).trans hdist
  have hval : M < ⟪s, v⟫_ℝ - kFunction μ s := by
    have hnorm_s : ‖s‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht]
    have hinner : ⟪s, v⟫_ℝ = t * (‖v‖ * ‖v‖) := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
    have hmul : t * (‖v‖ * (‖v‖ - 1)) = max 0 M + 1 :=
      div_mul_cancel₀ _ (mul_ne_zero hv0.ne' hv1.ne')
    have hgt : max 0 M < ⟪s, v⟫_ℝ - ‖s‖ := by
      rw [hinner, hnorm_s, show t * (‖v‖ * ‖v‖) - t * ‖v‖ = t * (‖v‖ * (‖v‖ - 1)) by ring, hmul]
      linarith
    exact (le_max_right 0 M).trans_lt (hgt.trans_le (sub_le_sub_left hk_le _))
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (kFunction μ z : EReal)) s v
  rw [← kConjugate_def, ← hcoe] at hsub
  change ((⟪s, v⟫_ℝ : ℝ) : EReal) - (kFunction μ s : EReal) ≤ (M : EReal) at hsub
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
  linarith

/-- `kConjugate μ v = (-(⨅ s, geomQuantileObj μ v s) : ℝ)` in `EReal` for `‖v‖ < 1`
(`Main.tex:314-315`). -/
theorem kConjugate_eq_neg_iInf_geomQuantileObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    kConjugate μ v =
      ((-(⨅ s : EuclideanSpace ℝ (Fin d), geomQuantileObj μ v s) : ℝ) : EReal) := by
  obtain ⟨R, _, hbound⟩ := geomQuantileObj_linear_lower_bound μ hv
  have hbi : BddBelow (Set.range fun s ↦ geomQuantileObj μ v s) := ⟨-2 * R, by
    rintro _ ⟨s, rfl⟩
    have hs := hbound s
    have hcs : 0 ≤ ((1 - ‖v‖) / 2) * ‖s‖ := mul_nonneg (by linarith) (norm_nonneg s)
    dsimp only
    linarith⟩
  refine le_antisymm ?_ ?_
  · rw [kConjugate_def]
    refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin d))) fun s ↦ ?_
    change ((⟪s, v⟫_ℝ : ℝ) : EReal) - (kFunction μ s : EReal) ≤ _
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hi := ciInf_le hbi s
    rw [geomQuantileObj_eq_kFunction_sub, real_inner_comm] at hi
    linarith
  · have hcoe : ((kConjugate μ v).toReal : EReal) = kConjugate μ v :=
      EReal.coe_toReal (kConjugate_ne_top_of_norm_lt_one μ hv) (kConjugate_ne_bot μ v)
    rw [← hcoe, EReal.coe_le_coe_iff, neg_le]
    refine le_ciInf fun s ↦ ?_
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (kFunction μ z : EReal)) s v
    rw [← kConjugate_def, ← hcoe] at hsub
    change ((⟪s, v⟫_ℝ : ℝ) : EReal) - (kFunction μ s : EReal) ≤ _ at hsub
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    rw [geomQuantileObj_eq_kFunction_sub, real_inner_comm]
    linarith

/-- Fenchel–Moreau biconjugation `(f_μ^*)^* = f_μ` (`Main.tex:314, 461–466`). -/
theorem fenchelConjugate_kConjugate_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (kConjugate μ) s =
      (kFunction μ s : EReal) := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      (kFunction μ p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using (convexOn_kFunction μ).convex_epigraph
  have hlsc : LowerSemicontinuous (fun z ↦ (kFunction μ z : EReal)) :=
    (continuous_coe_real_ereal.comp (lipschitzWith_kFunction μ).continuous).lowerSemicontinuous
  have hfun : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (kFunction μ z : EReal))) = fun z ↦ (kFunction μ z : EReal) :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi hlsc (fun _ ↦ EReal.coe_ne_bot _)
  rw [show kConjugate μ = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (kFunction μ z : EReal)) from funext (kConjugate_def μ)]
  exact congrFun hfun s

/-- Coercivity: for `‖v‖ < 1`, `geomQuantileObj μ v s → +∞` along `cocompact`. -/
theorem tendsto_geomQuantileObj_cocompact {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    Tendsto (geomQuantileObj μ v) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  obtain ⟨R, _, hbound⟩ := geomQuantileObj_linear_lower_bound μ hv
  exact tendsto_atTop_mono (fun s ↦ by rw [← sub_eq_add_neg]; exact hbound s)
    ((tendsto_norm_cocompact_atTop.const_mul_atTop
      (by linarith : 0 < (1 - ‖v‖) / 2)).atTop_add tendsto_const_nhds)

/-- Existence of a geometric quantile minimizer for any probability measure `μ` and `‖v‖ < 1`. -/
theorem exists_isMinOn_geomQuantileObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    ∃ s : EuclideanSpace ℝ (Fin d), IsMinOn (geomQuantileObj μ v) Set.univ s := by
  obtain ⟨R, _, hbound⟩ := geomQuantileObj_linear_lower_bound μ hv
  let R₀ : ℝ := (4 * R + 2) / (1 - ‖v‖)
  have hR₀ : 0 ≤ R₀ := div_nonneg (by linarith [hbound 0]) (by linarith)
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR₀⟩ (continuous_geomQuantileObj μ v).continuousOn
  refine ⟨s₀, fun s _ ↦ ?_⟩
  by_cases hs : s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀
  · exact hs₀ hs
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs
    have h0 : geomQuantileObj μ v s₀ ≤ 0 := by
      simpa [geomQuantileObj_eq_kFunction_sub] using hs₀ (Metric.mem_closedBall_self hR₀)
    have hmul := mul_lt_mul_of_pos_left hs (by linarith : 0 < (1 - ‖v‖) / 2)
    have hval : ((1 - ‖v‖) / 2) * R₀ = 2 * R + 1 := by
      dsimp [R₀]; field_simp [show 1 - ‖v‖ ≠ 0 by linarith]; ring
    change geomQuantileObj μ v s₀ ≤ geomQuantileObj μ v s; linarith [hbound s]

/-- Existence of an empirical geometric quantile minimizer for `n > 0` and `‖v‖ < 1`. -/
theorem exists_isMinOn_empiricalGeomQuantileObj {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    ∃ s : EuclideanSpace ℝ (Fin d), IsMinOn (empiricalGeomQuantileObj x v) Set.univ s := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (n : ENNReal)⁻¹ • Measure.sum (fun i : Fin n ↦ Measure.dirac (x i))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnt : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
    simp [μ, ENNReal.inv_mul_cancel hn0 hnt]
  have heq : ∀ s : EuclideanSpace ℝ (Fin d),
      geomQuantileObj μ v s = empiricalGeomQuantileObj x v s := fun s ↦ by
    have hint : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - s‖ + ⟪v, y - s⟫_ℝ - ‖y‖ - ⟪v, y⟫_ℝ)
        (Measure.sum (fun i : Fin n ↦ Measure.dirac (x i))) :=
      integrable_sum_measure (fun i ↦ integrable_dirac (by simp)) Summable.of_finite
    rw [geomQuantileObj_def, empiricalGeomQuantileObj_def, integral_smul_measure,
      integral_sum_measure hint]
    simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_dirac _ (x i)]
  obtain ⟨s, hs⟩ := exists_isMinOn_geomQuantileObj μ hv
  exact ⟨s, fun y _ ↦ by simpa only [← heq] using hs (Set.mem_univ y)⟩

private lemma isMinOn_univ_of_convexOn_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {s : E} (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) s) : IsMinOn f Set.univ s := by
  intro y _
  have hg : HasDerivAt (fun t : ℝ ↦ s + t • (y - s)) (y - s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - s)).const_add s
  have hline : HasDerivAt (fun t : ℝ ↦ f (s + t • (y - s))) (0 : ℝ) 0 := by
    simpa [Function.comp_def] using (by simpa using hf : HasFDerivAt f (0 : E →L[ℝ] ℝ)
      (s + (0 : ℝ) • (y - s))).comp_hasDerivAt 0 hg
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (s + t • (y - s)) - f s) ≤ f y - f s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hct := hconv.2 (Set.mem_univ s) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • s + t • y = s + t • (y - s) by rw [sub_smul, one_smul, smul_sub]; abel,
      smul_eq_mul, smul_eq_mul] at hct
    calc t⁻¹ * (f (s + t • (y - s)) - f s) ≤ t⁻¹ * (t * (f y - f s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
      _ = f y - f s := by field_simp [ht.1.ne']
  have h0le := le_of_tendsto (by simpa [smul_eq_mul] using hline.tendsto_slope_zero_right) hle
  change f s ≤ f y; linarith

/-- Fréchet derivative of `geomQuantileObj (pdfMeasure d ρ) v` at `s`. -/
theorem hasFDerivAt_geomQuantileObj {d : ℕ} (hd : 1 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (v s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (geomQuantileObj (pdfMeasure d ρ) v)
      (innerSL ℝ (kTransform (pdfMeasure d ρ) s - v)) s := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  rw [show geomQuantileObj (pdfMeasure d ρ) v = fun t ↦ kFunction (pdfMeasure d ρ) t - ⟪v, t⟫_ℝ
    from funext (geomQuantileObj_eq_kFunction_sub (pdfMeasure d ρ) v)]
  exact ((hasFDerivAt_kFunction hd hρ s).sub (innerSL ℝ v).hasFDerivAt).congr_fderiv
    (by ext w; simp [innerSL_apply_apply])

/-- Gradient of `geomQuantileObj (pdfMeasure d ρ) v` at `s`. -/
theorem hasGradientAt_geomQuantileObj {d : ℕ} (hd : 1 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (v s : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (geomQuantileObj (pdfMeasure d ρ) v) (kTransform (pdfMeasure d ρ) s - v) s :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_geomQuantileObj hd hρ v s)

/-- First-order optimality characterization of geometric quantiles (`d ≥ 1`). -/
theorem isMinOn_geomQuantileObj_iff_kTransform_eq {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) (v s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (geomQuantileObj (pdfMeasure d ρ) v) Set.univ s ↔
      kTransform (pdfMeasure d ρ) s = v := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  refine ⟨fun hmin ↦ sub_eq_zero.mp (ext_inner_right ℝ fun z ↦ ?_), fun hT ↦
    isMinOn_univ_of_convexOn_hasFDerivAt_zero (convexOn_geomQuantileObj (pdfMeasure d ρ) v)
      (by simpa [hT] using hasFDerivAt_geomQuantileObj hd hρ v s)⟩
  simpa [innerSL_apply_apply, inner_sub_left] using DFunLike.congr_fun
    ((hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasFDerivAt_geomQuantileObj hd hρ v s)) z

private lemma contradiction_of_ae_affine_line {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ) (s dir : EuclideanSpace ℝ (Fin d))
    (hae : ∀ᵐ x ∂(pdfMeasure d ρ), ∃ t : ℝ, x = s + t • dir) : False := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {dir}
  have htop : L ≠ ⊤ := fun h ↦ by
    have hd1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ 1 :=
      (by rw [h, finrank_top] : Module.finrank ℝ _ = Module.finrank ℝ L).trans_le
        ((finrank_span_le_card ({dir} : Set _)).trans (by simp))
    rw [finrank_euclideanSpace_fin] at hd1; omega
  have hvol : volume {x : EuclideanSpace ℝ (Fin d) | ∃ t : ℝ, x = s + t • dir} = 0 := by
    refine measure_mono_null
      (t := (fun x : EuclideanSpace ℝ (Fin d) ↦ x - s) ⁻¹' (L : Set (EuclideanSpace ℝ (Fin d))))
      ?_ ?_
    · rintro x ⟨t, hx⟩; rw [hx]; change (s + t • dir) - s ∈ L; rw [add_sub_cancel_left]
      exact Submodule.smul_mem L t (Submodule.subset_span (Set.mem_singleton dir))
    · rw [(measurePreserving_sub_right
            (volume : Measure (EuclideanSpace ℝ (Fin d))) s).measure_preimage
          L.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet,
        Measure.addHaar_submodule volume L htop]
  exact zero_ne_one
    ((by rw [pdfMeasure_def]; exact withDensity_absolutelyContinuous volume _ hvol :
        pdfMeasure d ρ {y | ∃ t : ℝ, y = s + t • dir} = 0).symm.trans
      (by rw [← measure_univ (μ := pdfMeasure d ρ)]
          exact measure_congr (Filter.eventuallyEqSet_univ.mpr hae)))

/-- Strict open-unit-ball range of `kTransform` in dimension `d ≥ 2` (`Main.tex:458-459`). -/
theorem norm_kTransform_lt_one {d : ℕ} (hd : 2 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (s : EuclideanSpace ℝ (Fin d)) :
    ‖kTransform (pdfMeasure d ρ) s‖ < 1 := by
  let μ := pdfMeasure d ρ; have : IsProbabilityMeasure μ := hρ.isProbabilityMeasure
  let T := kTransform μ s; by_contra hlt
  have hnorm1 : ‖T‖ = 1 := le_antisymm (norm_kTransform_le_one μ s) (not_lt.mp hlt)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖s - x‖⁻¹ • (s - x)
  have hint_g := integrable_unitDir μ s
  have hnorm_g : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    dsimp [g]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    by_cases h : ‖s - x‖ = 0 <;> simp [h]
  have hint_Tg : Integrable (fun x ↦ ⟪T, g x⟫_ℝ) μ := (innerSL ℝ T).integrable_comp hint_g
  have hnonneg : ∀ x, 0 ≤ 1 - ⟪T, g x⟫_ℝ := fun x ↦ by
    have hle : ‖T‖ * ‖g x‖ ≤ 1 := by rw [hnorm1, one_mul]; exact hnorm_g x
    linarith [(le_abs_self ⟪T, g x⟫_ℝ).trans ((abs_real_inner_le_norm T (g x)).trans hle)]
  have hint_zero : ∫ x, (1 - ⟪T, g x⟫_ℝ) ∂μ = 0 := by
    have hc := (innerSL ℝ T).integral_comp_comm hint_g; simp only [innerSL_apply_apply] at hc
    have hTT : 1 = ∫ x, ⟪T, g x⟫_ℝ ∂μ := by
      rw [hc, ← kTransform_def]; change 1 = ⟪T, T⟫_ℝ
      rw [real_inner_self_eq_norm_sq, hnorm1, one_pow]
    rw [integral_sub (integrable_const 1) hint_Tg, integral_const]; simp [← hTT]
  refine contradiction_of_ae_affine_line hd hρ s T ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg)
    ((integrable_const 1).sub hint_Tg)).mp hint_zero] with x hx
  have h1 : ⟪T, g x⟫_ℝ = 1 := by simp only [Pi.zero_apply] at hx; linarith
  have hgx : g x = T := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by
    rw [norm_sub_sq_real, real_inner_comm, h1, hnorm1]; nlinarith [hnorm_g x, norm_nonneg (g x)])
    (sq_nonneg _))))
  have hsx : s ≠ x := fun heq ↦ by
    have hg0 : g x = 0 := by simp [g, heq]
    rw [hg0] at hgx; simp [← hgx] at hnorm1
  refine ⟨-‖s - x‖, ?_⟩
  have hmul : s - x = ‖s - x‖ • T := by
    rw [← hgx]; dsimp [g]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsx)), one_smul]
  rw [neg_smul, ← hmul]; abel

private lemma inner_unitDir_sub_unitDir {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hw : w ≠ 0) :
    ⟪‖u‖⁻¹ • u - ‖w‖⁻¹ • w, u - w⟫_ℝ = (‖u‖⁻¹ + ‖w‖⁻¹) * (‖u‖ * ‖w‖ - ⟪u, w⟫_ℝ) := by
  have hn1 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu; have hn2 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm u w]
  field_simp [hn1, hn2]; ring

/-- Global injectivity of `kTransform (pdfMeasure d ρ)` in dimension `d ≥ 2`. -/
theorem kTransform_injective {d : ℕ} (hd : 2 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) : Function.Injective (kTransform (pdfMeasure d ρ)) := by
  let μ := pdfMeasure d ρ; have : IsProbabilityMeasure μ := hρ.isProbabilityMeasure
  intro s₁ s₂ hT; by_contra hne
  let g₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖s₁ - x‖⁻¹ • (s₁ - x)
  let g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖s₂ - x‖⁻¹ • (s₂ - x)
  have hint1 := integrable_unitDir μ s₁; have hint2 := integrable_unitDir μ s₂
  have hint12 : Integrable (fun x ↦ g₁ x - g₂ x) μ :=
    (hint1.sub hint2).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, g₁, g₂])
  have hint_in : Integrable (fun x ↦ ⟪g₁ x - g₂ x, s₁ - s₂⟫_ℝ) μ :=
    ((innerSL ℝ (s₁ - s₂)).integrable_comp hint12).congr
      (ae_of_all _ fun x ↦ by simp only [innerSL_apply_apply]; exact real_inner_comm _ _)
  have hint_zero : ∫ x, ⟪g₁ x - g₂ x, s₁ - s₂⟫_ℝ ∂μ = 0 := by
    have hc := (innerSL ℝ (s₁ - s₂)).integral_comp_comm hint12
    simp only [innerSL_apply_apply] at hc
    have hcongr : (∫ x, ⟪g₁ x - g₂ x, s₁ - s₂⟫_ℝ ∂μ) = ∫ x, ⟪s₁ - s₂, g₁ x - g₂ x⟫_ℝ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    have hsub : (∫ x, g₁ x - g₂ x ∂μ) = (∫ x, g₁ x ∂μ) - ∫ x, g₂ x ∂μ := by
      rw [show (fun x ↦ g₁ x - g₂ x) =
          (fun x ↦ ‖s₁ - x‖⁻¹ • (s₁ - x)) - fun x ↦ ‖s₂ - x‖⁻¹ • (s₂ - x) from
        funext fun _ ↦ by simp only [Pi.sub_apply, g₁, g₂]]
      exact integral_sub hint1 hint2
    rw [hcongr, hc, hsub, ← kTransform_def, ← kTransform_def, hT, sub_self, inner_zero_right]
  have hnonneg : ∀ x, 0 ≤ ⟪g₁ x - g₂ x, s₁ - s₂⟫_ℝ := fun x ↦ by
    have hs₁₂ : s₁ - s₂ = (s₁ - x) - (s₂ - x) := by abel
    by_cases h1 : s₁ - x = 0
    · rw [show g₁ x = 0 by simp [g₁, h1], zero_sub, inner_neg_left, hs₁₂, h1, zero_sub,
        inner_neg_right, neg_neg]
      dsimp [g₂]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
    · by_cases h2 : s₂ - x = 0
      · rw [show g₂ x = 0 by simp [g₂, h2], sub_zero, hs₁₂, h2, sub_zero]
        dsimp [g₁]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
      · rw [hs₁₂, inner_unitDir_sub_unitDir h1 h2]
        exact mul_nonneg (by positivity)
          (sub_nonneg.mpr ((le_abs_self _).trans (abs_real_inner_le_norm _ _)))
  refine contradiction_of_ae_affine_line hd hρ s₁ (s₁ - s₂) ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg) hint_in).mp hint_zero,
    pdfMeasure_ae_ne (by omega) s₁, pdfMeasure_ae_ne (by omega) s₂] with x hx0 hx1 hx2
  have h1 : s₁ - x ≠ 0 := sub_ne_zero.mpr hx1.symm; have h2 : s₂ - x ≠ 0 := sub_ne_zero.mpr hx2.symm
  have hs₁₂ : s₁ - s₂ = (s₁ - x) - (s₂ - x) := by abel
  rw [hs₁₂, inner_unitDir_sub_unitDir h1 h2] at hx0
  have hcs1 : ⟪s₁ - x, s₂ - x⟫_ℝ = ‖s₁ - x‖ * ‖s₂ - x‖ :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (by positivity))).symm
  have hpar : ‖s₁ - x‖ • (s₂ - x) = ‖s₂ - x‖ • (s₁ - x) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
        abs_norm, real_inner_smul_left, real_inner_smul_right, real_inner_comm, hcs1]; ring)))
  have hcomb : (‖s₁ - x‖ - ‖s₂ - x‖) • (s₁ - x) = ‖s₁ - x‖ • (s₁ - s₂) := by
    rw [sub_smul, ← hpar, ← smul_sub, ← hs₁₂]
  have hdiff_ne : ‖s₁ - x‖ - ‖s₂ - x‖ ≠ 0 := fun heq ↦ by
    rw [heq, zero_smul] at hcomb
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hcomb.symm).resolve_left (norm_ne_zero_iff.mpr h1)))
  refine ⟨-(‖s₁ - x‖ / (‖s₁ - x‖ - ‖s₂ - x‖)), ?_⟩
  have hxs : s₁ - x = (‖s₁ - x‖ / (‖s₁ - x‖ - ‖s₂ - x‖)) • (s₁ - s₂) := by
    rw [div_eq_inv_mul, ← smul_smul, ← hcomb, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
  rw [neg_smul, ← hxs]; abel

/-- Bijectivity of `kTransform (pdfMeasure d ρ)` between `ℝ^d` and `Metric.ball 0 1` for
`d ≥ 2` (`Main.tex:458-459`). -/
theorem bijOn_kTransform {d : ℕ} (hd : 2 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) :
    Set.BijOn (kTransform (pdfMeasure d ρ)) Set.univ (Metric.ball 0 1) := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  refine ⟨fun s _ ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using norm_kTransform_lt_one hd hρ s,
    (kTransform_injective hd hρ).injOn, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  obtain ⟨s, hs⟩ := exists_isMinOn_geomQuantileObj (pdfMeasure d ρ) hv
  exact ⟨s, Set.mem_univ s, (isMinOn_geomQuantileObj_iff_kTransform_eq (by omega) hρ v s).mp hs⟩

/-- In `d = 1`, the K-transform equals the signed CDF (`Main.tex:468-470`). -/
theorem kTransform_one_eq_signedCdf {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1)
    (s : ℝ) :
    kTransform (pdfMeasure 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0)))
      (EuclideanSpace.single 0 s) =
      EuclideanSpace.single 0 (signedCdf (fun t ↦ ∫ x in Set.Iic t, ρ x) s) := by
  have hpdf := isBoundedPdf_one_of_real hmeas hnonneg hbdd hint
  let μ := pdfMeasure 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0))
  have hline : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t)
      (EuclideanSpace.single (0 : Fin 1) 1) s := by
    rw [show (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
        fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from by ext t i; fin_cases i; simp]
    simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcomp : HasDerivAt (kFunction1D ρ) ((kTransform μ (EuclideanSpace.single 0 s)) 0) s := by
    rw [show kFunction1D ρ = fun t ↦ kFunction μ (EuclideanSpace.single 0 t) from
      funext (kFunction1D_eq_kFunction hmeas hnonneg hbdd hint)]
    simpa [Function.comp_def, innerSL_apply_apply, EuclideanSpace.inner_single_right] using
      (hasFDerivAt_kFunction le_rfl hpdf (EuclideanSpace.single 0 s)).comp_hasDerivAt s hline
  ext i; fin_cases i
  simpa using (hcomp.deriv.symm.trans (deriv_kFunction1D hnonneg hbdd hint s)).trans
    (signedCdf_def (fun t ↦ ∫ x in Set.Iic t, ρ x) s).symm

/-! ### Section 4: Zoom-In Densities (`unitDiskUniformDensity` and `bananaDensity`) -/

/-- The uniform density `π⁻¹ 𝟏_{B_1(0)}` on the unit disk in `ℝ^2` is a bounded PDF. -/
theorem isBoundedPdf_unitDiskUniformDensity : IsBoundedPdf 2 unitDiskUniformDensity where
  aestronglyMeasurable := by
    rw [show unitDiskUniformDensity = Set.indicator (Metric.ball 0 1) (fun _ ↦ Real.pi⁻¹) from
      funext unitDiskUniformDensity_def]
    exact aestronglyMeasurable_const.indicator measurableSet_ball
  nonneg := ae_of_all _ fun x ↦ by
    rw [unitDiskUniformDensity_def]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  bdd := ⟨Real.pi⁻¹, by positivity, ae_of_all _ fun x ↦ by
    rw [unitDiskUniformDensity_def]; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; positivity⟩
  integral_eq_one := by
    rw [show unitDiskUniformDensity = Set.indicator (Metric.ball 0 1) (fun _ ↦ Real.pi⁻¹) from
      funext unitDiskUniformDensity_def, integral_indicator measurableSet_ball, setIntegral_const,
      smul_eq_mul, Measure.real_def, EuclideanSpace.volume_ball_fin_two 0 1]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]

/-- **Equation `\ref{eq:main equation}`** (`Main.tex:740`): gradient of `kFunction` on `B_1(0)`. -/
theorem gradient_kFunction_unitDiskUniformDensity (s : EuclideanSpace ℝ (Fin 2)) :
    ∇ (kFunction (pdfMeasure 2 unitDiskUniformDensity)) s =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖s - x‖⁻¹ • (s - x) ∂(pdfMeasure 2 unitDiskUniformDensity) := by
  have hzero : (pdfMeasure 2 unitDiskUniformDensity)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
    rw [pdfMeasure_def, withDensity_apply _ measurableSet_ball.compl,
      setLIntegral_congr_fun measurableSet_ball.compl fun x hx ↦ by
        rw [unitDiskUniformDensity_def, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]]; simp
  rw [gradient_kFunction (by omega) isBoundedPdf_unitDiskUniformDensity s, kTransform_def,
    ← setIntegral_univ (f := fun x ↦ ‖s - x‖⁻¹ • (s - x))
      (μ := pdfMeasure 2 unitDiskUniformDensity), ← setIntegral_congr_set (ae_eq_univ.mpr hzero)]

private lemma fin2_sum_sq_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_contra hle
  have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Any multivariate Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal m S` with
positive definite covariance matrix `S` is a bounded PDF (`Main.tex:479-481, 748-770`). -/
theorem isBoundedPdf_multivariateGaussianPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsBoundedPdf d (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hnonneg : ∀ x, 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal m S x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
  have hlin : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) = 1 := by
    have hwd :
        (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ = 1 := by
      rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, measure_univ]
    simpa [withDensity_apply _ MeasurableSet.univ, TauCeti.Probability.multivariateGaussianPDF_def]
      using hwd
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume :=
    ⟨hmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (by
      simp_rw [Real.eNorm_of_nonneg (hnonneg _)]; rw [hlin]; exact ENNReal.one_lt_top)⟩
  refine ⟨hmeas.aestronglyMeasurable, ae_of_all _ hnonneg,
    ⟨(2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2),
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _),
      ae_of_all _
        (PaperLib.Statistics.Multivariate.multivariateGaussianPDFReal_le hS m)⟩, ?_⟩
  rw [← ENNReal.ofReal_eq_one, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), hlin]

private lemma isBoundedPdf_convexComb3 {d : ℕ} {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) {ρ₁ ρ₂ ρ₃ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsBoundedPdf d ρ₁) (h₂ : IsBoundedPdf d ρ₂) (h₃ : IsBoundedPdf d ρ₃) :
    IsBoundedPdf d (fun x ↦ w₁ * ρ₁ x + w₂ * ρ₂ x + w₃ * ρ₃ x) := by
  have h1 := h₁.integrable.const_mul w₁; have h2 := h₂.integrable.const_mul w₂
  have h3 := h₃.integrable.const_mul w₃
  refine ⟨((h₁.aestronglyMeasurable.const_mul w₁).add (h₂.aestronglyMeasurable.const_mul w₂)).add
    (h₃.aestronglyMeasurable.const_mul w₃), ?_, ?_, ?_⟩
  · filter_upwards [h₁.nonneg, h₂.nonneg, h₃.nonneg] with x hx₁ hx₂ hx₃; nlinarith
  · obtain ⟨M₁, _, hM₁⟩ := h₁.bdd; obtain ⟨M₂, _, hM₂⟩ := h₂.bdd; obtain ⟨M₃, _, hM₃⟩ := h₃.bdd
    exact ⟨w₁ * M₁ + w₂ * M₂ + w₃ * M₃, by nlinarith, by
      filter_upwards [hM₁, hM₂, hM₃] with x hx₁ hx₂ hx₃; nlinarith⟩
  · have h12 : Integrable (fun x ↦ w₁ * ρ₁ x + w₂ * ρ₂ x) volume :=
      (h1.add h2).congr (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply])
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul, h₁.integral_eq_one, h₂.integral_eq_one, h₃.integral_eq_one]; linarith

/-- The Section 4 banana-shaped three-component bivariate Gaussian mixture density is a bounded
PDF (`Main.tex:748-770`). -/
theorem isBoundedPdf_bananaDensity : IsBoundedPdf 2 bananaDensity := by
  let m₁ : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
  let m₂ : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let m₃ : EuclideanSpace ℝ (Fin 2) := !₂[0, -(5 / 2 : ℝ)]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (-4 : ℝ)
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (4 : ℝ)
  let S₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (4 : ℝ) else if i = 1 ∧ j = 1 then (1 : ℝ) else 0
  have hS₁ : S₁.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁]) fun x hx ↦ ?_
    have hpos := fin2_sum_sq_pos_of_ne_zero hx
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₁]
    linarith [sq_nonneg (x 0 - x 1)]
  have hS₂ : S₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]) fun x hx ↦ ?_
    have hpos := fin2_sum_sq_pos_of_ne_zero hx
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₂]
    linarith [sq_nonneg (x 0 + x 1)]
  have hS₃ : S₃.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [S₃]) fun x hx ↦ ?_
    have hpos := fin2_sum_sq_pos_of_ne_zero hx
    simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₃]
    linarith [sq_nonneg (x 0)]
  rw [show bananaDensity = fun x ↦
      (3 / 8 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m₁ S₁ x +
      (3 / 8 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ x +
      (1 / 4 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal m₃ S₃ x
      from funext fun x ↦ by
    rw [bananaDensity_def, PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal_apply,
      Fin.sum_univ_three]
    dsimp only [m₁, m₂, m₃, S₁, S₂, S₃]
    simp [add_assoc]]
  exact isBoundedPdf_convexComb3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isBoundedPdf_multivariateGaussianPDFReal m₁ hS₁)
    (isBoundedPdf_multivariateGaussianPDFReal m₂ hS₂)
    (isBoundedPdf_multivariateGaussianPDFReal m₃ hS₃)

/-! ### Appendix A: MM Algorithm Surrogate, Gradient, Optimality, and Descent -/

private lemma pos_integral_inv_norm_sub {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s₀ : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) : 0 < ∫ x, ‖s₀ - x‖⁻¹ ∂μ := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ ‖s₀ - x‖⁻¹ := ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun heq ↦ ?_
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hne, (integral_eq_zero_iff_of_nonneg_ae hn hint).mp heq.symm] with x hx hi
    exact (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm))).ne' hi
  exact hfalse.exists.elim fun _ h ↦ h

private lemma integrable_inv_norm_sub_smul {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s₀ : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s₀ - x‖⁻¹ • x) μ := by
  refine ((hint.const_mul ‖s₀‖).add (integrable_const (1 : ℝ))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  have hx : ‖x‖ ≤ ‖s₀‖ + ‖s₀ - x‖ := by simpa [sub_sub_cancel] using norm_sub_le s₀ (s₀ - x)
  calc ‖s₀ - x‖⁻¹ * ‖x‖ ≤ ‖s₀ - x‖⁻¹ * (‖s₀‖ + ‖s₀ - x‖) :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ‖s₀‖ * ‖s₀ - x‖⁻¹ + 1 := by
        rw [mul_add, mul_comm (‖s₀ - x‖⁻¹)]; gcongr
        by_cases h : ‖s₀ - x‖ = 0 <;> simp [h]

private lemma integral_inv_norm_sub_smul_sub {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    (∫ x, ‖s₀ - x‖⁻¹ • (s - x) ∂μ) - v = (∫ x, ‖s₀ - x‖⁻¹ ∂μ) • (s - mmUpdate μ v s₀) := by
  have hwpos := pos_integral_inv_norm_sub μ s₀ hne hint
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s₀ - x‖⁻¹ • (s - x)) =
      fun x ↦ ‖s₀ - x‖⁻¹ • s - ‖s₀ - x‖⁻¹ • x from funext fun x ↦ smul_sub _ _ _,
    integral_sub (hint.smul_const s) (integrable_inv_norm_sub_smul μ s₀ hint),
    integral_smul_const, smul_sub, mmUpdate_def, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
  module

private lemma mmSurrogate_integrand_ae_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    (fun x ↦ ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) =ᵐ[μ]
      (fun x ↦ ‖s₀ - x‖⁻¹ * ‖s - s₀‖ ^ 2 + 2 * ⟪s - s₀, ‖s₀ - x‖⁻¹ • (s₀ - x)⟫_ℝ +
        2 * (‖s₀ - x‖ - ‖x‖)) ∧ Integrable (fun x ↦ ‖s₀ - x‖⁻¹ * ‖s - s₀‖ ^ 2) μ ∧
    Integrable (fun x ↦ 2 * ⟪s - s₀, ‖s₀ - x‖⁻¹ • (s₀ - x)⟫_ℝ) μ ∧
    Integrable (fun x ↦ 2 * (‖s₀ - x‖ - ‖x‖)) μ := by
  refine ⟨?_, hint.mul_const _, (((innerSL ℝ (s - s₀)).integrable_comp
      (integrable_unitDir μ s₀)).congr (ae_of_all _ fun _ ↦ rfl)).const_mul 2,
    ((integrable_kFunction_integrand μ s₀).const_mul 2).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [norm_sub_rev])⟩
  filter_upwards [hne] with x hx
  have hpos : ‖s₀ - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
  rw [show s - x = (s - s₀) + (s₀ - x) from by abel, norm_add_sq_real, real_inner_smul_right]
  field_simp [hpos]; ring

/-- Integrability of the MM surrogate integrand (`Main.tex:896`) without finite moments. -/
theorem integrable_mmSurrogate_integrand {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    Integrable (fun x ↦ ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) μ :=
  let ⟨hae, h1, h2, h3⟩ := mmSurrogate_integrand_ae_eq μ s₀ s hne hint
  ((h1.add h2).add h3).congr hae.symm

/-- Exact quadratic expansion of `mmSurrogate μ v s₀` around `mmUpdate μ v s₀`. -/
theorem mmSurrogate_eq_add_norm_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    mmSurrogate μ v s₀ s = mmSurrogate μ v s₀ (mmUpdate μ v s₀) +
      (1 / 2 : ℝ) * (∫ x, ‖s₀ - x‖⁻¹ ∂μ) * ‖s - mmUpdate μ v s₀‖ ^ 2 := by
  let w : ℝ := ∫ x, ‖s₀ - x‖⁻¹ ∂μ
  have hbase : ∀ y : EuclideanSpace ℝ (Fin d), mmSurrogate μ v s₀ y =
      (kFunction μ s₀ - ⟪s₀, v⟫_ℝ) + ⟪kTransform μ s₀ - v, y - s₀⟫_ℝ +
        (1 / 2 : ℝ) * w * ‖y - s₀‖ ^ 2 := fun y ↦ by
    obtain ⟨hae, h1, h2, h3⟩ := mmSurrogate_integrand_ae_eq μ s₀ y hne hint
    have h12 : Integrable (fun x ↦ ‖s₀ - x‖⁻¹ * ‖y - s₀‖ ^ 2 +
        2 * ⟪y - s₀, ‖s₀ - x‖⁻¹ • (s₀ - x)⟫_ℝ) μ := h1.add h2
    have h_in : ∫ x, ⟪y - s₀, ‖s₀ - x‖⁻¹ • (s₀ - x)⟫_ℝ ∂μ = ⟪y - s₀, kTransform μ s₀⟫_ℝ := by
      have hcomm := (innerSL ℝ (y - s₀)).integral_comp_comm (integrable_unitDir μ s₀)
      simp only [innerSL_apply_apply] at hcomm; rw [kTransform_def]; exact hcomm
    have hk : ∫ x, (‖s₀ - x‖ - ‖x‖) ∂μ = kFunction μ s₀ := by
      rw [kFunction_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp; rw [norm_sub_rev])
    have hcross : ⟪kTransform μ s₀ - v, y - s₀⟫_ℝ =
        ⟪y - s₀, kTransform μ s₀⟫_ℝ - ⟪y, v⟫_ℝ + ⟪s₀, v⟫_ℝ := by
      rw [real_inner_comm (y - s₀), inner_sub_right, inner_sub_left y s₀ v]; ring
    rw [mmSurrogate_def, integral_congr_ae hae, integral_add h12 h3, integral_add h1 h2,
      integral_mul_const, integral_const_mul, integral_const_mul, h_in, hk, hcross]
    dsimp [w]; ring
  have hT_sub : kTransform μ s₀ - v = -w • (mmUpdate μ v s₀ - s₀) := by
    rw [kTransform_def, integral_inv_norm_sub_smul_sub μ v s₀ s₀ hne hint, neg_smul, ← smul_neg,
      neg_sub]
  have hnorm_id : ‖s - mmUpdate μ v s₀‖ ^ 2 =
      ‖s - s₀‖ ^ 2 - 2 * ⟪mmUpdate μ v s₀ - s₀, s - s₀⟫_ℝ + ‖mmUpdate μ v s₀ - s₀‖ ^ 2 := by
    rw [show s - mmUpdate μ v s₀ = (s - s₀) - (mmUpdate μ v s₀ - s₀) from by abel,
      norm_sub_sq_real, real_inner_comm (s - s₀)]
  rw [hbase s, hbase (mmUpdate μ v s₀), hT_sub, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hnorm_id]; ring

/-- Fréchet derivative of `mmSurrogate μ v s₀` at `s` (`Main.tex:900-902`). -/
theorem hasFDerivAt_mmSurrogate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    HasFDerivAt (mmSurrogate μ v s₀) (innerSL ℝ (∫ x, ‖s₀ - x‖⁻¹ • (s - x) ∂μ - v)) s := by
  let w : ℝ := ∫ x, ‖s₀ - x‖⁻¹ ∂μ; let s₁ := mmUpdate μ v s₀
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - s₁‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (s - s₁)) s := by
    convert (hasStrictFDerivAt_norm_sq (s - s₁)).hasFDerivAt.comp s
      ((hasFDerivAt_id s).sub_const s₁) using 1
    · funext y; rfl
    · ext z; simp [ContinuousLinearMap.comp_id]
  rw [show mmSurrogate μ v s₀ = fun y ↦ mmSurrogate μ v s₀ s₁ + (1 / 2 : ℝ) * w * ‖y - s₁‖ ^ 2 from
    funext (mmSurrogate_eq_add_norm_sq μ v s₀ · hne hint)]
  refine ((h0.const_mul ((1 / 2 : ℝ) * w)).const_add (mmSurrogate μ v s₀ s₁)).congr_fderiv
    (by ext z; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        rw [integral_inv_norm_sub_smul_sub μ v s₀ s hne hint, real_inner_smul_left]
        dsimp [w]; ring)

/-- Gradient of `mmSurrogate μ v s₀` at `s` (`Main.tex:900-902`). -/
theorem hasGradientAt_mmSurrogate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    HasGradientAt (mmSurrogate μ v s₀) (∫ x, ‖s₀ - x‖⁻¹ • (s - x) ∂μ - v) s :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_mmSurrogate μ v s₀ s hne hint)

/-- Zero gradient at `mmUpdate μ v s₀` (`Main.tex:901-907`). -/
theorem gradient_mmSurrogate_mmUpdate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) : ∇ (mmSurrogate μ v s₀) (mmUpdate μ v s₀) = 0 := by
  rw [(hasGradientAt_mmSurrogate μ v s₀ (mmUpdate μ v s₀) hne hint).gradient,
    integral_inv_norm_sub_smul_sub μ v s₀ (mmUpdate μ v s₀) hne hint, sub_self, smul_zero]

/-- Global minimization of `mmSurrogate μ v s₀` at `mmUpdate μ v s₀`. -/
theorem isMinOn_mmSurrogate_mmUpdate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    IsMinOn (mmSurrogate μ v s₀) Set.univ (mmUpdate μ v s₀) := fun s _ ↦ by
  change mmSurrogate μ v s₀ (mmUpdate μ v s₀) ≤ mmSurrogate μ v s₀ s
  rw [mmSurrogate_eq_add_norm_sq μ v s₀ s hne hint]
  have hw := pos_integral_inv_norm_sub μ s₀ hne hint
  linarith [show 0 ≤ (1 / 2 : ℝ) * (∫ x, ‖s₀ - x‖⁻¹ ∂μ) * ‖s - mmUpdate μ v s₀‖ ^ 2 by positivity]

/-- Monotone MM descent inequality (`Main.tex:895-907`). -/
theorem geomQuantileObj_mmUpdate_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) μ) :
    geomQuantileObj μ v (mmUpdate μ v s₀) ≤ geomQuantileObj μ v s₀ := by
  let s₁ := mmUpdate μ v s₀
  calc geomQuantileObj μ v s₁ = kFunction μ s₁ - ⟪s₁, v⟫_ℝ := by
        rw [geomQuantileObj_eq_kFunction_sub, real_inner_comm]
    _ ≤ mmSurrogate μ v s₀ s₁ := kFunction_sub_inner_le_mmSurrogate μ v s₀ s₁ hne
        (integrable_mmSurrogate_integrand μ s₀ s₁ hne hint)
    _ ≤ mmSurrogate μ v s₀ s₀ := isMinOn_mmSurrogate_mmUpdate μ v s₀ hne hint (Set.mem_univ s₀)
    _ = geomQuantileObj μ v s₀ := by
        rw [mmSurrogate_self μ v s₀ hne, geomQuantileObj_eq_kFunction_sub, real_inner_comm]

/-- Monotone MM descent for any bounded PDF in dimension `d ≥ 2`. -/
theorem geomQuantileObj_mmUpdate_le_pdf {d : ℕ} (hd : 2 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (v s₀ : EuclideanSpace ℝ (Fin d)) :
    geomQuantileObj (pdfMeasure d ρ) v (mmUpdate (pdfMeasure d ρ) v s₀) ≤
      geomQuantileObj (pdfMeasure d ρ) v s₀ := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  have hint : Integrable (fun x ↦ ‖s₀ - x‖⁻¹) (pdfMeasure d ρ) := by
    have hk : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ρ x • ‖s₀ - x‖⁻¹) volume :=
      (integrable_singularKernel (by omega : 1 ≤ d) hρ (k := 1) (by omega : 1 ≤ d - 1) s₀).congr
        (ae_of_all _ fun x ↦ by simp [mul_comm])
    rw [pdfMeasure_def, show (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
        volume.withDensity fun x ↦ ((Real.toNNReal (ρ x) : NNReal) : ENNReal) from by
          refine withDensity_congr_ae ?_
          filter_upwards [hρ.nonneg] with x hx
          rw [ENNReal.ofReal_eq_coe_nnreal hx]; congr 1; ext; simp [Real.coe_toNNReal _ hx],
      integrable_withDensity_iff_integrable_smul₀
        hρ.aestronglyMeasurable.aemeasurable.real_toNNReal]
    exact hk.congr (by
      filter_upwards [hρ.nonneg] with x hx; rw [NNReal.smul_def, Real.coe_toNNReal _ hx])
  exact geomQuantileObj_mmUpdate_le (pdfMeasure d ρ) v s₀ (pdfMeasure_ae_ne (by omega) s₀) hint

/-! ### Canonical `cdf` / `Measure.quantile` Bridges, Conjugate Duality, and Hessian Positivity -/

/-- For a univariate probability density `ρ : ℝ → ℝ`, the Mathlib CDF of
`volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))` at `t` equals `∫ x in Set.Iic t, ρ x`. -/
theorem cdf_withDensity_eq_setIntegral_Iic {ρ : ℝ → ℝ}
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hint : ∫ x, ρ x = 1) (t : ℝ) :
    ProbabilityTheory.cdf (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) t =
      ∫ x in Set.Iic t, ρ x := by
  have hρ_int : Integrable ρ volume := by
    by_contra hnot
    linarith [integral_undef hnot]
  let μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hprob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int hnonneg, hint, ENNReal.ofReal_one]
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (ae_restrict_of_ae hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hnonneg))]

/-- In `d = 1`, the K-transform equals `signedCdf (ProbabilityTheory.cdf μ₁)` (`Main.tex:468`). -/
theorem kTransform_one_eq_signedCdf_cdf {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1)
    (s : ℝ) :
    kTransform (pdfMeasure 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0)))
        (EuclideanSpace.single 0 s) =
      EuclideanSpace.single 0 (signedCdf
        (ProbabilityTheory.cdf (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))) s) := by
  rw [kTransform_one_eq_signedCdf hmeas hnonneg hbdd hint s]
  congr 2
  ext t
  exact (cdf_withDensity_eq_setIntegral_Iic hnonneg hint t).symm

/-- For a univariate bounded PDF `ρ`, `s` minimizes `kFunction1D ρ` iff `∫_{(-∞, s]} ρ = 1 / 2`
(`Main.tex:251`). -/
theorem isMinOn_kFunction1D_iff {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1)
    (s : ℝ) :
    IsMinOn (kFunction1D ρ) Set.univ s ↔ ∫ x in Set.Iic s, ρ x = 1 / 2 := by
  let μ := pdfMeasure 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ρ (x 0))
  have hpdf := isBoundedPdf_one_of_real hmeas hnonneg hbdd hint
  have : IsProbabilityMeasure μ := hpdf.isProbabilityMeasure
  have hk_eq : ∀ t : ℝ,
      kFunction1D ρ t = geomQuantileObj μ 0 (EuclideanSpace.single (0 : Fin 1) t) := fun t ↦ by
    rw [kFunction1D_eq_kFunction hmeas hnonneg hbdd hint t,
      geomQuantileObj_eq_kFunction_sub, inner_zero_left, sub_zero]
  have hsurj : ∀ y : EuclideanSpace ℝ (Fin 1), ∃ t : ℝ, EuclideanSpace.single 0 t = y := fun y ↦
    ⟨y 0, by ext i; fin_cases i; simp⟩
  have hmin_iff : IsMinOn (kFunction1D ρ) Set.univ s ↔
      IsMinOn (geomQuantileObj μ 0) Set.univ (EuclideanSpace.single (0 : Fin 1) s) := by
    refine ⟨fun h y _ ↦ ?_, fun h t _ ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := hsurj y
      change geomQuantileObj μ 0 (EuclideanSpace.single (0 : Fin 1) s) ≤
        geomQuantileObj μ 0 (EuclideanSpace.single (0 : Fin 1) t)
      rw [← hk_eq s, ← hk_eq t]
      exact h (Set.mem_univ t)
    · change kFunction1D ρ s ≤ kFunction1D ρ t
      rw [hk_eq s, hk_eq t]
      exact h (Set.mem_univ _)
  rw [hmin_iff, isMinOn_geomQuantileObj_iff_kTransform_eq le_rfl hpdf 0 _,
    kTransform_one_eq_signedCdf hmeas hnonneg hbdd hint s]
  have h0_iff :
      EuclideanSpace.single (0 : Fin 1) (signedCdf (fun t ↦ ∫ x in Set.Iic t, ρ x) s) = 0 ↔
        signedCdf (fun t ↦ ∫ x in Set.Iic t, ρ x) s = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
  rw [h0_iff, signedCdf_def]
  constructor <;> intro h <;> linarith

/-- The canonical `1/2`-quantile of the density measure minimizes `kFunction1D ρ`
(`Main.tex:251`). -/
theorem quantile_half_isMinOn_kFunction1D {ρ : ℝ → ℝ} (hmeas : AEStronglyMeasurable ρ volume)
    (hnonneg : ∀ᵐ x, 0 ≤ ρ x) (hbdd : ∃ M, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M) (hint : ∫ x, ρ x = 1) :
    let μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    IsMinOn (kFunction1D ρ) Set.univ (μ₁.quantile (1 / 2)) := by
  intro μ₁
  have hρ_int : Integrable ρ volume := by
    by_contra hnot
    linarith [integral_undef hnot]
  have hprob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int hnonneg, hint, ENNReal.ofReal_one]
  have hatom : μ₁ {μ₁.quantile (1 / 2)} = 0 :=
    withDensity_absolutelyContinuous volume _ (measure_singleton _)
  have hcdf := MeasureTheory.Measure.cdf_quantile' μ₁ (by norm_num) (by norm_num) hatom
  rw [cdf_withDensity_eq_setIntegral_Iic hnonneg hint] at hcdf
  exact (isMinOn_kFunction1D_iff hmeas hnonneg hbdd hint _).mpr hcdf

/-- Unique existence of the geometric quantile minimizer for `‖v‖ < 1` in dimension `d ≥ 2`. -/
theorem existsUnique_isMinOn_geomQuantileObj {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    ∃! s : EuclideanSpace ℝ (Fin d), IsMinOn (geomQuantileObj (pdfMeasure d ρ) v) Set.univ s := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  obtain ⟨s, hs⟩ := exists_isMinOn_geomQuantileObj (pdfMeasure d ρ) hv
  refine ⟨s, hs, fun t ht ↦ kTransform_injective hd hρ ?_⟩
  rw [(isMinOn_geomQuantileObj_iff_kTransform_eq (by omega) hρ v t).mp ht,
    (isMinOn_geomQuantileObj_iff_kTransform_eq (by omega) hρ v s).mp hs]

/-- Value of the Fenchel conjugate `kConjugate` at `v = kTransform (pdfMeasure d ρ) s`
(`Main.tex:460-467`). -/
theorem kConjugate_eq_of_kTransform_eq {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {v s : EuclideanSpace ℝ (Fin d)} (hs : kTransform (pdfMeasure d ρ) s = v) :
    kConjugate (pdfMeasure d ρ) v =
      ((⟪s, v⟫_ℝ - kFunction (pdfMeasure d ρ) s : ℝ) : EReal) := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  subst hs
  rw [kConjugate_def]
  exact TauCeti.fenchelConjugate_coe_grad_eq (convexOn_kFunction (pdfMeasure d ρ))
    (hasFDerivAt_kFunction hd hρ s)

/-- Characterization of the subdifferential `∂ f_μ(s) = {T_μ(s)}` (`Main.tex:463-466`). -/
theorem mem_subdifferential_kFunction_iff {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (v s : EuclideanSpace ℝ (Fin d)) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (kFunction (pdfMeasure d ρ) z : EReal)) s ↔
      v = kTransform (pdfMeasure d ρ) s := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    (convexOn_kFunction (pdfMeasure d ρ)) (hasFDerivAt_kFunction hd hρ s)

/-- Rockafellar–Fenchel subdifferential duality `∂ f_μ^* = (∂ f_μ)^{-1}`
(`Main.tex:322, 463-466`). -/
theorem subdifferential_kConjugate_iff_kTransform_eq {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (v s : EuclideanSpace ℝ (Fin d)) :
    s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (kConjugate (pdfMeasure d ρ)) v ↔
      kTransform (pdfMeasure d ρ) s = v := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  rw [show kConjugate (pdfMeasure d ρ) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (kFunction (pdfMeasure d ρ) z : EReal)) from
      funext (kConjugate_def (pdfMeasure d ρ))]
  exact TauCeti.mem_subdifferential_fenchelConjugate_coe_iff (convexOn_kFunction (pdfMeasure d ρ))
    (hasFDerivAt_kFunction hd hρ s)

/-- Finite-locus variational inequality form of `subdifferential_kConjugate_iff_kTransform_eq` for
`‖v‖ < 1`. -/
theorem subdifferential_kConjugate_iff_forall_toReal_le {d : ℕ} (hd : 1 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) (s : EuclideanSpace ℝ (Fin d)) :
    (∀ w : EuclideanSpace ℝ (Fin d), kConjugate (pdfMeasure d ρ) w ≠ ⊤ →
      (kConjugate (pdfMeasure d ρ) v).toReal + ⟪s, w - v⟫_ℝ ≤
        (kConjugate (pdfMeasure d ρ) w).toReal) ↔
      kTransform (pdfMeasure d ρ) s = v := by
  have : IsProbabilityMeasure (pdfMeasure d ρ) := hρ.isProbabilityMeasure
  rw [← subdifferential_kConjugate_iff_kTransform_eq hd hρ v s,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (EuclideanSpace ℝ (Fin d)))
      (kConjugate_ne_bot (pdfMeasure d ρ))
      (kConjugate_ne_top_of_norm_lt_one (pdfMeasure d ρ) hv)]
  refine forall_congr' fun w ↦ forall_congr' fun _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Symmetry of the K-function Hessian `hessianOpKFunction ρ s` (`Main.tex:1214`). -/
theorem hessianOpKFunction_symm {d : ℕ} (hd : 3 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (s v w : EuclideanSpace ℝ (Fin d)) :
    hessianOpKFunction ρ s v w = hessianOpKFunction ρ s w v := by
  rw [hessianOpKFunction_apply hd hρ s v w, hessianOpKFunction_apply hd hρ s w v]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [real_inner_comm v w]
  ring

/-- Strict positive definiteness of the K-function Hessian `hessianOpKFunction ρ s` in dimension
`d ≥ 3` (`Main.tex:1214`). -/
theorem hessianOpKFunction_pos_definite {d : ℕ} (hd : 3 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsBoundedPdf d ρ)
    (s : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < hessianOpKFunction ρ s v v := by
  rw [hessianOpKFunction_apply hd hρ s v v]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ) * ρ x
  change 0 < ∫ x, g x
  have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin d), s ≠ x := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with x hx hsx
    exact hx (Set.mem_singleton_iff.mpr hsx.symm)
  have hnonneg : ∀ᵐ x : EuclideanSpace ℝ (Fin d), 0 ≤ g x := by
    filter_upwards [hae_ne, hρ.nonneg] with x hsx hx0
    have hn : 0 < ‖s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsx)
    have hcs : ⟪s - x, v⟫_ℝ ^ 2 ≤ ‖s - x‖ ^ 2 * ‖v‖ ^ 2 := by
      have habs : |⟪s - x, v⟫_ℝ| ≤ ‖s - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have hsq : |⟪s - x, v⟫_ℝ| ^ 2 ≤ (‖s - x‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      linarith [show (‖s - x‖ * ‖v‖) ^ 2 = ‖s - x‖ ^ 2 * ‖v‖ ^ 2 by ring]
    have hterm : 0 ≤ ‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq,
        show ‖s - x‖⁻¹ * ‖v‖ ^ 2 = (‖s - x‖ ^ 3)⁻¹ * (‖s - x‖ ^ 2 * ‖v‖ ^ 2) by
          field_simp [hn.ne'],
        show (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ =
          (‖s - x‖ ^ 3)⁻¹ * (⟪s - x, v⟫_ℝ ^ 2) by ring,
        ← mul_sub]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hn.le _)) (sub_nonneg.mpr hcs)
    exact mul_nonneg hterm hx0
  have hint_g : Integrable g volume := by
    have hmeas_g : AEStronglyMeasurable g volume := by
      have hm1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖s - x‖⁻¹) volume :=
        (continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable
      have hm3 : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖s - x‖ ^ 3)⁻¹) volume :=
        ((continuous_const.sub continuous_id).norm.measurable.pow_const
          3).inv.aestronglyMeasurable
      have hin : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪s - x, v⟫_ℝ) :=
        Continuous.inner (continuous_const.sub continuous_id) continuous_const
      exact ((hm1.mul aestronglyMeasurable_const).sub
        ((hm3.mul hin.aestronglyMeasurable).mul hin.aestronglyMeasurable)).mul
        hρ.aestronglyMeasurable
    refine ((integrable_singularKernel (by omega) hρ (k := 1) (by omega) s).const_mul
      (2 * ‖v‖ ^ 2)).mono' hmeas_g ?_
    filter_upwards [hae_ne, hρ.nonneg] with x hsx hx0
    have hn : 0 < ‖s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsx)
    have hcs : ⟪s - x, v⟫_ℝ ^ 2 ≤ ‖s - x‖ ^ 2 * ‖v‖ ^ 2 := by
      have habs : |⟪s - x, v⟫_ℝ| ≤ ‖s - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have hsq : |⟪s - x, v⟫_ℝ| ^ 2 ≤ (‖s - x‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      linarith [show (‖s - x‖ * ‖v‖) ^ 2 = ‖s - x‖ ^ 2 * ‖v‖ ^ 2 by ring]
    have hle : |‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ| ≤
        2 * ‖v‖ ^ 2 * ‖s - x‖⁻¹ := by
      rw [real_inner_self_eq_norm_sq]
      calc |‖s - x‖⁻¹ * ‖v‖ ^ 2 - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ|
          ≤ |‖s - x‖⁻¹ * ‖v‖ ^ 2| + |(‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ| :=
            abs_sub _ _
        _ ≤ ‖s - x‖⁻¹ * ‖v‖ ^ 2 + (‖s - x‖ ^ 3)⁻¹ * (‖s - x‖ ^ 2 * ‖v‖ ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn.le) (sq_nonneg _))]
            · rw [mul_assoc, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hn.le _)),
                ← sq, abs_sq]
              exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg hn.le _))
        _ = 2 * ‖v‖ ^ 2 * ‖s - x‖⁻¹ := by field_simp [hn.ne']; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0, pow_one]
    calc |‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ| * ρ x
        ≤ (2 * ‖v‖ ^ 2 * ‖s - x‖⁻¹) * ρ x := mul_le_mul_of_nonneg_right hle hx0
      _ = 2 * ‖v‖ ^ 2 * (‖s - x‖⁻¹ * ρ x) := by ring
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun heq ↦ ?_
  have hg_zero_vol : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_g).mp heq.symm
  let μ := pdfMeasure d ρ
  have : IsProbabilityMeasure μ := hρ.isProbabilityMeasure
  have hg_zero_μ : g =ᵐ[μ] 0 := by
    dsimp [μ]
    rw [pdfMeasure_def]
    exact withDensity_absolutelyContinuous volume _ hg_zero_vol
  let ρ' : EuclideanSpace ℝ (Fin d) → ℝ := hρ.aestronglyMeasurable.mk ρ
  have hρ_eq : ρ =ᵐ[volume] ρ' := hρ.aestronglyMeasurable.ae_eq_mk
  have hρ_eq_μ : ρ =ᵐ[μ] ρ' := by
    dsimp [μ]
    rw [pdfMeasure_def]
    exact withDensity_absolutelyContinuous volume _ hρ_eq
  let ind : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if ρ x ≤ 0 then 1 else 0
  let ind' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if ρ' x ≤ 0 then 1 else 0
  have hind'_meas : Measurable ind' :=
    Measurable.ite (measurableSet_le hρ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      measurable_const) measurable_const measurable_const
  have hind_ae : ind =ᵐ[μ] ind' := by
    filter_upwards [hρ_eq_μ] with x hx
    simp [ind, ind', hx]
  have hind_int : Integrable ind μ :=
    (integrable_const (1 : ℝ)).mono' (hind'_meas.aestronglyMeasurable.congr hind_ae.symm)
      (ae_of_all _ fun x ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_int_zero : ∫ x, ind x ∂μ = 0 := by
    rw [hρ.integral_pdfMeasure]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hρ.nonneg] with x hx
    dsimp [ind]
    split_ifs with hx0
    · have : ρ x = 0 := le_antisymm hx0 hx
      simp [this]
    · simp
  have hind_zero_μ : ind =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ by dsimp [ind]; split_ifs <;> norm_num)
      hind_int).mp hind_int_zero
  have hρ_pos_μ : ∀ᵐ x ∂μ, 0 < ρ x := by
    filter_upwards [hind_zero_μ] with x hx
    dsimp [ind] at hx
    by_contra hle
    push Not at hle
    simp [hle] at hx
  refine contradiction_of_ae_affine_line (by omega) hρ s v ?_
  filter_upwards [hg_zero_μ, hρ_pos_μ, pdfMeasure_ae_ne (by omega) s] with x hx0 hxpos hxs
  have hsx : s ≠ x := hxs.symm
  have hn : 0 < ‖s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsx)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hzero_term : ‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ = 0 :=
    (mul_eq_zero.mp hx0).resolve_right hxpos.ne'
  have hcs_eq : ⟪s - x, v⟫_ℝ ^ 2 = (‖s - x‖ * ‖v‖) ^ 2 := by
    have h1 : (‖s - x‖ ^ 3)⁻¹ * (‖s - x‖ ^ 2 * ‖v‖ ^ 2 - ⟪s - x, v⟫_ℝ ^ 2) = 0 := by
      calc (‖s - x‖ ^ 3)⁻¹ * (‖s - x‖ ^ 2 * ‖v‖ ^ 2 - ⟪s - x, v⟫_ℝ ^ 2)
          = ‖s - x‖⁻¹ * ⟪v, v⟫_ℝ - (‖s - x‖ ^ 3)⁻¹ * ⟪s - x, v⟫_ℝ * ⟪s - x, v⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq]; field_simp [hn.ne']
        _ = 0 := hzero_term
    have h2 : ‖s - x‖ ^ 2 * ‖v‖ ^ 2 - ⟪s - x, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (pow_ne_zero _ hn.ne'))
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcs_eq with hpos | hneg
  · have hpar : ‖v‖ • (s - x) - ‖s - x‖ • v = 0 := by
      refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
        abs_norm, real_inner_smul_left, real_inner_smul_right, hpos]
      ring
    refine ⟨-(‖s - x‖ / ‖v‖), ?_⟩
    have h1 : ‖v‖ • (s - x) = ‖s - x‖ • v := sub_eq_zero.mp hpar
    have h2 : s - x = (‖s - x‖ / ‖v‖) • v := by
      calc s - x = (‖v‖⁻¹ * ‖v‖) • (s - x) := by rw [inv_mul_cancel₀ hv_pos.ne', one_smul]
        _ = ‖v‖⁻¹ • (‖v‖ • (s - x)) := by rw [mul_smul]
        _ = ‖v‖⁻¹ • (‖s - x‖ • v) := by rw [h1]
        _ = (‖s - x‖ / ‖v‖) • v := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    rw [neg_smul, ← h2]
    abel
  · have hpar : ‖v‖ • (s - x) + ‖s - x‖ • v = 0 := by
      refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
        abs_norm, real_inner_smul_left, real_inner_smul_right, hneg]
      ring
    let t : ℝ := ‖s - x‖ / ‖v‖
    refine ⟨t, ?_⟩
    have h1 : ‖v‖ • (s - x) = -(‖s - x‖ • v) := eq_neg_of_add_eq_zero_left hpar
    have h2 : s - x = -(t • v) := by
      calc s - x = (‖v‖⁻¹ * ‖v‖) • (s - x) := by rw [inv_mul_cancel₀ hv_pos.ne', one_smul]
        _ = ‖v‖⁻¹ • (‖v‖ • (s - x)) := by rw [mul_smul]
        _ = ‖v‖⁻¹ • (-(‖s - x‖ • v)) := by rw [h1]
        _ = -(t • v) := by
          dsimp [t]; rw [smul_neg, smul_smul, div_eq_inv_mul, mul_comm]
    calc x = s - (s - x) := by abel
      _ = s + t • v := by rw [h2, sub_neg_eq_add]

end Papers.arxiv_2401_01628
