module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v1), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import Papers.arxiv_2405_06528.RateDistortion
public import Papers.arxiv_2405_06528.GaussianChannelExt

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Gaussian Rate-Distortion Equality, Reverse Waterfilling, and Full Theorem II.1

This module completes the vector rate-distortion theory of `arXiv:2405.06528v1` (with compiled
IEEEtran equation numbers `(1)–(54)`):

1. **Converse of Lemma III.1 and Appendix A (`\label{th:worst_case_rdf_vector}`, Eq. `(6)`,
   `\eqref{eq:rdf_ineq_app_b_last}` Eq. `(39)`)**:
   - `gaussianRDF_le_sourceRDF_of_posDef`,
     `sourceRDF_multivariateGaussian_eq_gaussianRDF_of_posDef` ($S \succ 0$, $D > 0$),
   - `sourceRDF_multivariateGaussian_eq_gaussianRDF` ($S \succeq 0$, $D > 0$).
2. **Upper semicontinuity, full Theorem II.1, and Gaussian attainment (`\label{th:main}`,
   `\eqref{eq:main}` Eq. `(7)`, `proof.tex:60-63`, `preliminaries.tex:76`)**:
   - `gaussianRDF_ne_top`, `upperSemicontinuousOn_gaussianRDF`,
   - `dualCompoundRDF_multivariateGaussian_eq`, `exists_gaussian_attains_dualCompoundRDF`.
3. **Reverse-waterfilling eigenvalue characterization (`\cite[Thm. 10.3.3]{tc}`,
   `preliminaries.tex:63`)**:
   - `gaussianRDF_eq_reverseWaterfilling` ($S \succeq 0$, $0 < D < \mathrm{tr}(S)$).
4. **Section II.A Scalar Case equalities (`preliminaries.tex:116-123`, Eqs. `(11)–(13)`)**:
   - `dualCompoundRDF_fin_one_eq`, `primalCompoundRDF_fin_one_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι]

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### 1. Positive-definite equality in Lemma III.1 (`\label{th:worst_case_rdf_vector}`) -/

section PosDefEquality

variable [DecidableEq ι]

omit [DecidableEq ι] in
private lemma memLp_snd_of_memLp_fst_sub_sq {ρ : Measure (V ι × V ι)}
    (hρ₁ : MemLp Prod.fst 2 ρ) (hint : Integrable (fun z : V ι × V ι ↦ ‖z.1 - z.2‖ ^ 2) ρ) :
    MemLp Prod.snd 2 ρ := by
  have hsub : MemLp (fun z : V ι × V ι ↦ z.1 - z.2) 2 ρ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hint
  have heq : (Prod.snd : V ι × V ι → V ι) = fun z ↦ z.1 - (z.1 - z.2) := funext fun _ ↦ by simp
  rw [heq]; exact hρ₁.sub hsub

private lemma ennreal_le_of_forall_pos_ofReal_add {a b : ℝ≥0∞} (hinf : b ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have hfin : a ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hinf, ENNReal.ofReal_ne_top⟩) (h 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hinf]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  let ε : ℝ := (a.toReal - b.toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle := h ε hε
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hinf,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
    ENNReal.ofReal_le_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])] at hle
  dsimp [ε] at hle; linarith

private lemma tendsto_neg_half_mul_log_one_sub (c : ℝ) :
    Tendsto (fun η : ℝ ↦ -(2⁻¹ * c * Real.log (1 - η))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : ContinuousAt (fun η : ℝ ↦ Real.log (1 - η)) 0 :=
    (Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
      (continuous_const.sub continuous_id).continuousAt
  have hneg : ContinuousAt (fun η : ℝ ↦ -(2⁻¹ * c * Real.log (1 - η))) 0 :=
    (hlog.const_mul (2⁻¹ * c)).neg
  simpa using hneg.tendsto.mono_left nhdsWithin_le_nhds

/-- **Converse of Lemma III.1 (`\label{th:worst_case_rdf_vector}`, Eq. `(6)`,
`\eqref{eq:rdf_ineq_app_b_last}` Eq. `(39)`) for $S \succ 0$**: for any positive-definite
covariance matrix $S \succ 0$ and distortion $D > 0$,
`gaussianRDF S D ≤ sourceRDF (multivariateGaussian 0 S) D`. -/
theorem gaussianRDF_le_sourceRDF_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : ℝ}
    (hD : 0 < D) :
    gaussianRDF S D ≤ sourceRDF (multivariateGaussian 0 S) D := by
  rw [sourceRDF_eq_sInf_measure]; refine le_sInf ?_
  rintro v ⟨ρ, _, hfst, hint, hdist, rfl⟩
  by_cases hinf : mutualInfo ρ = ∞
  · rw [hinf]; exact le_top
  have hρ₁ : MemLp Prod.fst 2 ρ := (memLp_map_measure_iff aestronglyMeasurable_id
    measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hfst]; exact IsGaussian.memLp_two_id)
  have hρ₂ : MemLp Prod.snd 2 ρ := memLp_snd_of_memLp_fst_sub_sq hρ₁ hint
  have hS_cov : (TauCeti.covMatrix ρ.fst).PosDef := by
    rwa [hfst, covMatrix_multivariateGaussian 0 hS.posSemidef]
  let d : ℝ := Fintype.card ι
  have hlim : Tendsto (fun δ : ℝ ↦ -(2⁻¹ * d * Real.log (D / (D + d * δ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv : ContinuousAt (fun δ : ℝ ↦ D / (D + d * δ)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simp [hD.ne'])
    have hneg : ContinuousAt (fun δ : ℝ ↦ -(2⁻¹ * d * Real.log (D / (D + d * δ)))) 0 :=
      (((Real.continuousAt_log (by simp [hD.ne'])).comp hdiv).const_mul (2⁻¹ * d)).neg
    simpa [hD.ne'] using hneg.tendsto.mono_left nhdsWithin_le_nhds
  refine ennreal_le_of_forall_pos_ofReal_add hinf fun ε hε ↦ ?_
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  let η := multivariateGaussian (0 : V ι) (δ • (1 : Matrix ι ι ℝ))
  let ρ_δ := (ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))
  let SY := TauCeti.covMatrix ρ_δ.snd
  let C := crossCovMatrix ρ_δ Prod.fst Prod.snd
  let B := C * SY⁻¹
  let SE := TauCeti.covMatrix (ρ_δ.map fun z ↦ z.1 - B.toEuclideanLin z.2)
  have hres := lmmse_residual_posDef_and_trace hρ₁ hρ₂ hS_cov hδ_pos
  dsimp only at hres
  obtain ⟨_, hfst_δ, hδ₁, hδ₂, hmi_le, _, _, _, hSE_pd, hdiff_psd, htr_δ⟩ := hres
  change ρ_δ.fst = ρ.fst at hfst_δ
  change (TauCeti.covMatrix ρ.fst - SE).PosSemidef at hdiff_psd
  rw [hfst] at hfst_δ hdiff_psd
  rw [covMatrix_multivariateGaussian 0 hS.posSemidef] at hdiff_psd
  let t : ℝ := D / (D + d * δ)
  have ht_den : 0 < D + d * δ := by positivity
  have ht0 : 0 < t := div_pos hD ht_den
  have ht1 : t ≤ 1 :=
    (div_le_one ht_den).mpr (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hδ_pos.le])
  have hdiff_t : (S - t • SE).PosSemidef := by
    rw [show S - t • SE = (S - SE) + (1 - t) • SE by ext i j; simp; ring]
    exact hdiff_psd.add (hSE_pd.posSemidef.smul (sub_nonneg.mpr ht1))
  have htr_t : (t • SE).trace ≤ D := by
    rw [Matrix.trace_smul, smul_eq_mul]
    calc t * SE.trace ≤ t * (D + d * δ) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ = D := div_mul_cancel₀ D ht_den.ne'
  have hgauss := gaussianRDF_le_of_posSemidef_sub hS (hSE_pd.smul ht0) hdiff_t htr_t
  have hlog_t : 2⁻¹ * Real.log (S.det / (t • SE).det) =
      2⁻¹ * Real.log (S.det / SE.det) + -(2⁻¹ * d * Real.log t) := by
    rw [Matrix.det_smul, mul_comm (t ^ Fintype.card ι), div_mul_eq_div_div,
      Real.log_div (div_pos hS.det_pos hSE_pd.det_pos).ne' (pow_pos ht0 _).ne', Real.log_pow]
    dsimp [d]; ring
  have hmi_lb := ofReal_half_log_det_div_le_mutualInfo_of_residual hδ₁ hδ₂ hS hfst_δ B hSE_pd
  dsimp only at hmi_lb
  calc gaussianRDF S D
      ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / (t • SE).det)) := hgauss
    _ = ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det) + -(2⁻¹ * d * Real.log t)) := by
        rw [hlog_t]
    _ ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) +
          ENNReal.ofReal (-(2⁻¹ * d * Real.log t)) := ENNReal.ofReal_add_le
    _ ≤ mutualInfo ρ_δ + ENNReal.ofReal ε := add_le_add hmi_lb (ENNReal.ofReal_le_ofReal hδ_lt.le)
    _ ≤ mutualInfo ρ + ENNReal.ofReal ε := add_le_add hmi_le le_rfl

/-- **Full equality in Lemma III.1 (`\label{th:worst_case_rdf_vector}`, Eq. `(6)`,
`\eqref{eq:rdf_ineq_app_b_last}` Eq. `(39)`) for $S \succ 0$**: for any positive-definite
covariance matrix $S \succ 0$ and distortion $D > 0$,
`sourceRDF (multivariateGaussian 0 S) D = gaussianRDF S D`. -/
theorem sourceRDF_multivariateGaussian_eq_gaussianRDF_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {D : ℝ} (hD : 0 < D) :
    sourceRDF (multivariateGaussian 0 S) D = gaussianRDF S D := by
  apply le_antisymm
  · have h := sourceRDF_le_gaussianRDF (P₀ := multivariateGaussian 0 S) IsGaussian.memLp_two_id D
    rwa [covMatrix_multivariateGaussian 0 hS.posSemidef] at h
  · exact gaussianRDF_le_sourceRDF_of_posDef hS hD

end PosDefEquality

/-! ### 2. Orthogonal invariance and general positive-semidefinite Lemma III.1 -/

section PosSemidefEquality

variable [DecidableEq ι]

private lemma spectral_decomp_orthogonal {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      S = U * Matrix.diagonal hS.isHermitian.eigenvalues * Uᵀ := by
  let u := hS.isHermitian.eigenvectorUnitary
  refine ⟨u, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      u.2.2
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      u.2.1
  · simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian.spectral_theorem

private lemma norm_sq_toEuclideanLin_of_transpose_mul {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (x : V ι) : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hadj : Uᵀ.toEuclideanLin = LinearMap.adjoint U.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial U,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← LinearMap.adjoint_inner_left, ← hadj]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma sourceRDF_conj_le {S U : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1) (D : ℝ) :
    sourceRDF (multivariateGaussian 0 S) D ≤ sourceRDF (multivariateGaussian 0 (U * S * Uᵀ)) D := by
  have hUSU : (U * S * Uᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same U
  rw [sourceRDF_eq_sInf_measure, sourceRDF_eq_sInf_measure]
  refine le_sInf ?_
  rintro v ⟨ρ, _, hfst, hint, hdist, rfl⟩
  let ψ : V ι → V ι := Uᵀ.toEuclideanLin
  have hψ_meas : Measurable ψ := by fun_prop
  have hfst' : (ρ.map (Prod.map ψ ψ)).fst = multivariateGaussian 0 S := by
    rw [Measure.fst, Measure.map_map measurable_fst (hψ_meas.prodMap hψ_meas),
      show Prod.fst ∘ Prod.map ψ ψ = ψ ∘ Prod.fst from rfl,
      ← Measure.map_map hψ_meas measurable_fst, ← Measure.fst, hfst]
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι) hUSU Uᵀ 0
    simp only [map_zero, add_zero, Matrix.transpose_transpose] at hmap
    have hcov : Uᵀ * (U * S * Uᵀ) * U = S := by
      calc Uᵀ * (U * S * Uᵀ) * U = (Uᵀ * U) * S * (Uᵀ * U) := by noncomm_ring
        _ = S := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
    rwa [hcov] at hmap
  have hnorm_eq : ∀ z : V ι × V ι, ‖ψ z.1 - ψ z.2‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
    rw [← map_sub]
    exact norm_sq_toEuclideanLin_of_transpose_mul
      (by simpa only [Matrix.transpose_transpose] using hU₁) (z.1 - z.2)
  have hint' : Integrable (fun w : V ι × V ι ↦ ‖w.1 - w.2‖ ^ 2) (ρ.map (Prod.map ψ ψ)) := by
    rw [integrable_map_measure (by fun_prop) (hψ_meas.prodMap hψ_meas).aemeasurable]
    exact hint.congr (.of_forall fun z ↦ by simp [hnorm_eq z])
  have hdist' : ∫ w, ‖w.1 - w.2‖ ^ 2 ∂(ρ.map (Prod.map ψ ψ)) ≤ D := by
    rw [integral_map (hψ_meas.prodMap hψ_meas).aemeasurable (by fun_prop)]
    exact (integral_congr_ae (.of_forall fun z ↦ hnorm_eq z)).symm ▸ hdist
  exact le_trans (sInf_le ⟨ρ.map (Prod.map ψ ψ), inferInstance, hfst', hint', hdist', rfl⟩)
    (mutualInfo_map_prodMap_le ρ hψ_meas hψ_meas)

private lemma gaussianRDF_conj_le {S U : Matrix ι ι ℝ} (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1)
    (D : ℝ) :
    gaussianRDF (U * S * Uᵀ) D ≤ gaussianRDF S D := by
  rw [gaussianRDF_def, gaussianRDF_def]
  refine le_sInf ?_
  rintro v ⟨A, SZ, hSZ, htr, rfl⟩
  have hdetU_sq : U.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hU₁
  let A' := U * A * Uᵀ; let SZ' := U * SZ * Uᵀ
  have hSZ'_psd : SZ'.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSZ.posSemidef.mul_mul_conjTranspose_same U
  have hSZ'_det : SZ'.det = SZ.det := by
    simp only [SZ', Matrix.det_mul, Matrix.det_transpose]
    calc U.det * SZ.det * U.det = SZ.det * (U.det * U.det) := by ring
      _ = SZ.det := by rw [hdetU_sq, mul_one]
  have hSZ'_pd : SZ'.PosDef :=
    hSZ'_psd.posDef_iff_det_ne_zero.mpr (hSZ'_det ▸ hSZ.det_pos.ne')
  have hA'_sub : A' - 1 = U * (A - 1) * Uᵀ := by
    dsimp [A']
    calc U * A * Uᵀ - 1 = U * A * Uᵀ - U * Uᵀ := by rw [hU₁]
      _ = U * (A - 1) * Uᵀ := by noncomm_ring
  have hdist_eq : (A' - 1) * (U * S * Uᵀ) * (A' - 1)ᵀ + SZ' =
      U * ((A - 1) * S * (A - 1)ᵀ + SZ) * Uᵀ := by
    have h1 : U * (A - 1) * Uᵀ * (U * S * Uᵀ) * (U * (A - 1) * Uᵀ)ᵀ =
        U * ((A - 1) * (Uᵀ * U) * S * (Uᵀ * U) * (A - 1)ᵀ) * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]; noncomm_ring
    rw [hA'_sub, h1, hU₂, Matrix.mul_one, Matrix.mul_one]; dsimp [SZ']; noncomm_ring
  have htr' : ((A' - 1) * (U * S * Uᵀ) * (A' - 1)ᵀ + SZ').trace ≤ D := by
    rw [hdist_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]; exact htr
  have hnum_eq : A' * (U * S * Uᵀ) * A'ᵀ + SZ' = U * (A * S * Aᵀ + SZ) * Uᵀ := by
    have h1 : A' * (U * S * Uᵀ) * A'ᵀ = U * (A * (Uᵀ * U) * S * (Uᵀ * U) * Aᵀ) * Uᵀ := by
      dsimp [A']; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      noncomm_ring
    rw [h1, hU₂, Matrix.mul_one, Matrix.mul_one]; dsimp [SZ']; noncomm_ring
  have hdet_eq : (A' * (U * S * Uᵀ) * A'ᵀ + SZ').det / SZ'.det =
      (A * S * Aᵀ + SZ).det / SZ.det := by
    rw [hnum_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hSZ'_det]
    rw [show U.det * (A * S * Aᵀ + SZ).det * U.det =
      (A * S * Aᵀ + SZ).det * (U.det * U.det) by ring, hdetU_sq, mul_one]
  rw [← hdet_eq]
  exact sInf_le ⟨A', SZ', hSZ'_pd, htr', rfl⟩

omit [DecidableEq ι] in
private lemma posDef_fromBlocks_zero {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose]
    have hAt : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hBt : Bᵀ = B := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
    simp only [hAt, hBt, Matrix.transpose_zero]
  · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
    have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have h2 := hB.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    simp only [star_trivial, dotProduct, Function.comp_apply] at h1 h2 ⊢
    rcases Function.ne_iff.mp hz with ⟨i | i, hi⟩
    · refine add_pos_of_pos_of_nonneg ?_ h2
      have hne : (z ∘ Sum.inl) ≠ 0 := Function.ne_iff.mpr ⟨i, hi⟩
      simpa only [star_trivial, RCLike.re_to_real, dotProduct, Function.comp_apply] using
        hA.re_dotProduct_pos hne
    · refine add_pos_of_nonneg_of_pos h1 ?_
      have hne : (z ∘ Sum.inr) ≠ 0 := Function.ne_iff.mpr ⟨i, hi⟩
      simpa only [star_trivial, RCLike.re_to_real, dotProduct, Function.comp_apply] using
        hB.re_dotProduct_pos hne

omit [DecidableEq ι] in
private lemma trace_pos_of_posDef [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    : 0 < M.trace := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℝ)) (by simpa using congrFun h0 i₀)
  have hd : 0 < M i₀ i₀ := by
    have h := hM.re_dotProduct_pos hne
    simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using h
  exact Finset.sum_pos' (fun _ _ ↦ hM.posSemidef.diag_nonneg) ⟨i₀, Finset.mem_univ i₀, hd⟩

private lemma gaussianRDF_diagonal_le_sourceRDF {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) {D : ℝ}
    (hD : 0 < D) :
    gaussianRDF (Matrix.diagonal ev) D ≤
      sourceRDF (multivariateGaussian 0 (Matrix.diagonal ev)) D := by
  let S := Matrix.diagonal ev
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal hev
  by_cases hne : IsEmpty {i : ι // 0 < ev i}
  · have hev0 : ∀ i, ev i = 0 := fun i ↦ le_antisymm (not_lt.mp fun h ↦ hne.false ⟨i, h⟩) (hev i)
    have hS0 : Matrix.diagonal ev = 0 := by ext i j; simp [Matrix.diagonal, hev0]
    rw [hS0]
    let SZ : Matrix ι ι ℝ := (D / ((Fintype.card ι : ℝ) + 1)) • 1
    have hSZ : SZ.PosDef := Matrix.PosDef.one.smul (by positivity)
    have htr : (((1 : Matrix ι ι ℝ) - 1) * (0 : Matrix ι ι ℝ) *
        ((1 : Matrix ι ι ℝ) - 1)ᵀ + SZ).trace ≤ D := by
      simp only [sub_self, Matrix.zero_mul, zero_add, SZ, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul]
      have hd : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc D / ((Fintype.card ι : ℝ) + 1) * (Fintype.card ι : ℝ)
          = D * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by ring
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left hd hD.le
        _ = D := mul_one D
    have hle := gaussianRDF_le (S := (0 : Matrix ι ι ℝ)) 1 hSZ htr
    simp only [Matrix.zero_mul, zero_add,
      div_self hSZ.det_pos.ne', Real.log_one, mul_zero, ENNReal.ofReal_zero] at hle
    exact hle.trans zero_le
  rw [not_isEmpty_iff] at hne
  let ιP := {i : ι // 0 < ev i}
  let ιZ := {i : ι // ¬ (0 < ev i)}
  let SP : Matrix ιP ιP ℝ := Matrix.diagonal (fun i ↦ ev i.1)
  have hSP : SP.PosDef := Matrix.PosDef.diagonal fun i ↦ i.2
  have hpos_le : gaussianRDF SP D ≤ sourceRDF (multivariateGaussian 0 S) D := by
    refine (gaussianRDF_le_sourceRDF_of_posDef hSP hD).trans ?_
    rw [sourceRDF_eq_sInf_measure, sourceRDF_eq_sInf_measure]
    refine le_sInf ?_
    rintro v ⟨ρ, _, hfst, hint, hdist, rfl⟩
    let πP : V ι → V ιP := fun x ↦ WithLp.toLp 2 (fun i : ιP ↦ x i.1)
    have hπ_meas : Measurable πP := by fun_prop
    have hfstP : (ρ.map (Prod.map πP πP)).fst = multivariateGaussian 0 SP := by
      rw [Measure.fst, Measure.map_map measurable_fst (hπ_meas.prodMap hπ_meas),
        show Prod.fst ∘ Prod.map πP πP = πP ∘ Prod.fst from rfl,
        ← Measure.map_map hπ_meas measurable_fst, ← Measure.fst, hfst,
        TauCeti.Probability.map_comp_multivariateGaussian 0 hS Subtype.val]
      congr 1; ext i j; simp [S, SP, Matrix.diagonal, Subtype.coe_inj]
    have hnorm_le : ∀ z : V ι × V ι, ‖πP z.1 - πP z.2‖ ^ 2 ≤ ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, πP, PiLp.sub_apply]
      calc ∑ i : ιP, (z.1 i.1 - z.2 i.1) ^ 2
          = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < ev i), (z.1 i - z.2 i) ^ 2 :=
            (Finset.sum_subtype _ (fun _ ↦ by simp) (fun i ↦ (z.1 i - z.2 i) ^ 2)).symm
        _ ≤ ∑ i : ι, (z.1 i - z.2 i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hint' : Integrable (fun z : V ι × V ι ↦ ‖πP z.1 - πP z.2‖ ^ 2) ρ :=
      hint.mono' (by fun_prop) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hnorm_le z)
    have hintP : Integrable (fun w : V ιP × V ιP ↦ ‖w.1 - w.2‖ ^ 2) (ρ.map (Prod.map πP πP)) :=
      (integrable_map_measure (by fun_prop) (hπ_meas.prodMap hπ_meas).aemeasurable).mpr hint'
    have hdistP : ∫ w, ‖w.1 - w.2‖ ^ 2 ∂(ρ.map (Prod.map πP πP)) ≤ D := by
      rw [integral_map (hπ_meas.prodMap hπ_meas).aemeasurable (by fun_prop)]
      exact (integral_mono hint' hint hnorm_le).trans hdist
    exact le_trans (sInf_le ⟨ρ.map (Prod.map πP πP), inferInstance, hfstP, hintP, hdistP, rfl⟩)
      (mutualInfo_map_prodMap_le ρ hπ_meas hπ_meas)
  refine le_trans ?_ hpos_le
  rw [gaussianRDF_def]; refine le_sInf ?_
  rintro v ⟨AP, SZP, hSZP, htrP, rfl⟩
  have hSZP_tr : 0 < SZP.trace := trace_pos_of_posDef hSZP
  refine ennreal_le_of_forall_pos_ofReal_add ENNReal.ofReal_ne_top fun ε hε ↦ ?_
  have hlim := tendsto_neg_half_mul_log_one_sub (Fintype.card ιP : ℝ)
  obtain ⟨η, ⟨hη_lt, hη1⟩, hη_pos⟩ :=
    (((hlim.eventually (gt_mem_nhds hε)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and
      self_mem_nhdsWithin).exists
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  let δ : ℝ := η * SZP.trace / ((Fintype.card ιZ : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let e : ιP ⊕ ιZ ≃ ι := Equiv.sumCompl (fun i : ι ↦ 0 < ev i)
  let A : Matrix ι ι ℝ := Matrix.reindex e e (Matrix.fromBlocks AP 0 0 0)
  let SZ : Matrix ι ι ℝ := Matrix.reindex e e (Matrix.fromBlocks ((1 - η) • SZP) 0 0 (δ • 1))
  have hS_blk : S = Matrix.reindex e e (Matrix.fromBlocks SP 0 0 0) := by
    ext i j; simp only [S, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal]
    rcases hx : e.symm i with iP | iZ <;> rcases hy : e.symm j with jP | jZ
    · have hi : e (Sum.inl iP) = i := by rw [← hx, Equiv.apply_symm_apply]
      have hj : e (Sum.inl jP) = j := by rw [← hy, Equiv.apply_symm_apply]
      subst hi; subst hj; simp [SP, Matrix.diagonal, e, Equiv.sumCompl, Subtype.coe_inj]
    · have hi : e (Sum.inl iP) = i := by rw [← hx, Equiv.apply_symm_apply]
      have hj : e (Sum.inr jZ) = j := by rw [← hy, Equiv.apply_symm_apply]
      subst hi; subst hj; simp
    · have hi : e (Sum.inr iZ) = i := by rw [← hx, Equiv.apply_symm_apply]
      have hj : e (Sum.inl jP) = j := by rw [← hy, Equiv.apply_symm_apply]
      subst hi; subst hj; simp
    · have hi : e (Sum.inr iZ) = i := by rw [← hx, Equiv.apply_symm_apply]
      have hj : e (Sum.inr jZ) = j := by rw [← hy, Equiv.apply_symm_apply]
      subst hi; subst hj
      simp [e, Equiv.sumCompl, le_antisymm (not_lt.mp iZ.2) (hev _)]
  have hSZ_pd : SZ.PosDef :=
    (posDef_fromBlocks_zero (hSZP.smul h1η) (Matrix.PosDef.one.smul hδ)).submatrix
      e.symm.injective
  have h1_blk : (1 : Matrix ι ι ℝ) = Matrix.reindex e e (Matrix.fromBlocks 1 0 0 1) := by
    rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hre_sub : ∀ X Y : Matrix (ιP ⊕ ιZ) (ιP ⊕ ιZ) ℝ,
      Matrix.reindex e e X - Matrix.reindex e e Y = Matrix.reindex e e (X - Y) :=
    fun _ _ ↦ by ext i j; rfl
  have hre_add : ∀ X Y : Matrix (ιP ⊕ ιZ) (ιP ⊕ ιZ) ℝ,
      Matrix.reindex e e X + Matrix.reindex e e Y = Matrix.reindex e e (X + Y) :=
    fun _ _ ↦ by ext i j; rfl
  have hre_tr : ∀ X : Matrix (ιP ⊕ ιZ) (ιP ⊕ ιZ) ℝ,
      (Matrix.reindex e e X)ᵀ = Matrix.reindex e e Xᵀ :=
    fun _ ↦ by ext i j; rfl
  have hre_mul : ∀ X Y : Matrix (ιP ⊕ ιZ) (ιP ⊕ ιZ) ℝ,
      Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) :=
    fun X Y ↦ ((Matrix.reindexAlgEquiv ℝ ℝ e).map_mul X Y).symm
  have hre_trace : ∀ X : Matrix (ιP ⊕ ιZ) (ιP ⊕ ιZ) ℝ,
      (Matrix.reindex e e X).trace = X.trace := fun X ↦ by
    simpa [Matrix.trace, Matrix.diag, Matrix.reindex_apply] using
      Equiv.sum_comp e.symm (fun k ↦ X k k)
  have hdist_blk : (A - 1) * S * (A - 1)ᵀ + SZ = Matrix.reindex e e
      (Matrix.fromBlocks ((AP - 1) * SP * (AP - 1)ᵀ + (1 - η) • SZP) 0 0 (δ • 1)) := by
    dsimp only [A, SZ]
    rw [hS_blk, h1_blk, hre_sub, hre_tr, hre_mul, hre_mul, hre_add]
    congr 1
    have hsub1 : Matrix.fromBlocks AP (0 : Matrix ιP ιZ ℝ) 0 (0 : Matrix ιZ ιZ ℝ) -
        Matrix.fromBlocks 1 0 0 1 = Matrix.fromBlocks (AP - 1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [hsub1, Matrix.fromBlocks_transpose]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have htr : ((A - 1) * S * (A - 1)ᵀ + SZ).trace ≤ D := by
    rw [hdist_blk, hre_trace]
    have htr_fb : (Matrix.fromBlocks ((AP - 1) * SP * (AP - 1)ᵀ + (1 - η) • SZP)
        (0 : Matrix ιP ιZ ℝ) 0 (δ • 1)).trace =
        ((AP - 1) * SP * (AP - 1)ᵀ + (1 - η) • SZP).trace + (δ • (1 : Matrix ιZ ιZ ℝ)).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr_fb, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    rw [Matrix.trace_add] at htrP
    have hpad : δ * (Fintype.card ιZ : ℝ) ≤ η * SZP.trace := by
      dsimp [δ]
      have hd : (Fintype.card ιZ : ℝ) / ((Fintype.card ιZ : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc η * SZP.trace / ((Fintype.card ιZ : ℝ) + 1) * (Fintype.card ιZ : ℝ)
          = (η * SZP.trace) * ((Fintype.card ιZ : ℝ) / ((Fintype.card ιZ : ℝ) + 1)) := by ring
        _ ≤ (η * SZP.trace) * 1 := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = η * SZP.trace := mul_one _
    linarith
  have hnum_blk : A * S * Aᵀ + SZ =
      Matrix.reindex e e (Matrix.fromBlocks (AP * SP * APᵀ + (1 - η) • SZP) 0 0 (δ • 1)) := by
    dsimp only [A, SZ]
    rw [hS_blk, hre_tr, hre_mul, hre_mul, hre_add]
    congr 1; simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have hdet_ratio : (A * S * Aᵀ + SZ).det / SZ.det =
      (AP * SP * APᵀ + (1 - η) • SZP).det / ((1 - η) • SZP).det := by
    rw [hnum_blk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    dsimp only [SZ]; rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    exact mul_div_mul_right _ _ (Matrix.PosDef.one.smul hδ).det_pos.ne'
  have hnum_le : (AP * SP * APᵀ + (1 - η) • SZP).det ≤ (AP * SP * APᵀ + SZP).det := by
    refine (posDef_mul_posSemidef_mul_transpose_add AP hSP.posSemidef
      (hSZP.smul h1η)).posSemidef.det_le_det ?_
    rw [Matrix.le_iff, show (AP * SP * APᵀ + SZP) - (AP * SP * APᵀ + (1 - η) • SZP) = η • SZP by
      ext i j; simp; ring]
    exact hSZP.posSemidef.smul hη_pos.le
  have hlog_le : 2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det) ≤
      2⁻¹ * Real.log ((AP * SP * APᵀ + SZP).det / SZP.det) +
        -(2⁻¹ * (Fintype.card ιP : ℝ) * Real.log (1 - η)) := by
    rw [hdet_ratio]
    have hSZ_eta_pos : 0 < ((1 - η) • SZP).det := (hSZP.smul h1η).det_pos
    have h1 : (AP * SP * APᵀ + (1 - η) • SZP).det / ((1 - η) • SZP).det ≤
        (AP * SP * APᵀ + SZP).det / ((1 - η) ^ Fintype.card ιP * SZP.det) := by
      rw [← Matrix.det_smul SZP (1 - η)]
      exact div_le_div_of_nonneg_right hnum_le hSZ_eta_pos.le
    have hpos1 : 0 < (AP * SP * APᵀ + (1 - η) • SZP).det / ((1 - η) • SZP).det :=
      div_pos (posDef_mul_posSemidef_mul_transpose_add AP hSP.posSemidef
        (hSZP.smul h1η)).det_pos hSZ_eta_pos
    have h2 : 2⁻¹ * Real.log ((AP * SP * APᵀ + (1 - η) • SZP).det / ((1 - η) • SZP).det) ≤
        2⁻¹ * Real.log ((AP * SP * APᵀ + SZP).det / ((1 - η) ^ Fintype.card ιP * SZP.det)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 h1) (by positivity)
    have h3 : Real.log ((AP * SP * APᵀ + SZP).det / ((1 - η) ^ Fintype.card ιP * SZP.det)) =
        Real.log ((AP * SP * APᵀ + SZP).det / SZP.det) -
          (Fintype.card ιP : ℝ) * Real.log (1 - η) := by
      have hnum_pos : 0 < (AP * SP * APᵀ + SZP).det :=
        (posDef_mul_posSemidef_mul_transpose_add AP hSP.posSemidef hSZP).det_pos
      rw [mul_comm ((1 - η) ^ Fintype.card ιP) SZP.det, div_mul_eq_div_div,
        Real.log_div (div_pos hnum_pos hSZP.det_pos).ne' (pow_pos h1η _).ne', Real.log_pow]
    rw [h3] at h2; linarith
  calc gaussianRDF S D
      ≤ ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det)) :=
        gaussianRDF_le A hSZ_pd htr
    _ ≤ ENNReal.ofReal (2⁻¹ * Real.log ((AP * SP * APᵀ + SZP).det / SZP.det) +
          -(2⁻¹ * (Fintype.card ιP : ℝ) * Real.log (1 - η))) :=
        ENNReal.ofReal_le_ofReal hlog_le
    _ ≤ ENNReal.ofReal (2⁻¹ * Real.log ((AP * SP * APᵀ + SZP).det / SZP.det)) +
          ENNReal.ofReal (-(2⁻¹ * (Fintype.card ιP : ℝ) * Real.log (1 - η))) :=
        ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (2⁻¹ * Real.log ((AP * SP * APᵀ + SZP).det / SZP.det)) +
          ENNReal.ofReal ε := add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη_lt.le)

/-- **Full equality in Lemma III.1 (`\label{th:worst_case_rdf_vector}`, Eq. `(6)`,
`\eqref{eq:rdf_ineq_app_b_last}` Eq. `(39)`) for $S \succeq 0$**: for any positive-semidefinite
covariance matrix $S \succeq 0$ and distortion $D > 0$,
`sourceRDF (multivariateGaussian 0 S) D = gaussianRDF S D`. -/
theorem sourceRDF_multivariateGaussian_eq_gaussianRDF {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {D : ℝ} (hD : 0 < D) :
    sourceRDF (multivariateGaussian 0 S) D = gaussianRDF S D := by
  apply le_antisymm
  · have h := sourceRDF_le_gaussianRDF (P₀ := multivariateGaussian 0 S) IsGaussian.memLp_two_id D
    rwa [covMatrix_multivariateGaussian 0 hS] at h
  · obtain ⟨U, hU₁, hU₂, hS_eq⟩ := spectral_decomp_orthogonal hS
    let ev := hS.isHermitian.eigenvalues
    rw [hS_eq]
    calc gaussianRDF (U * Matrix.diagonal ev * Uᵀ) D
        ≤ gaussianRDF (Matrix.diagonal ev) D := gaussianRDF_conj_le hU₁ hU₂ D
      _ ≤ sourceRDF (multivariateGaussian 0 (Matrix.diagonal ev)) D :=
          gaussianRDF_diagonal_le_sourceRDF hS.eigenvalues_nonneg hD
      _ ≤ sourceRDF (multivariateGaussian 0 (U * Matrix.diagonal ev * Uᵀ)) D :=
          sourceRDF_conj_le (Matrix.PosSemidef.diagonal hS.eigenvalues_nonneg) hU₁ hU₂ D

end PosSemidefEquality

/-! ### 3. Upper semicontinuity, full Theorem II.1, and Gaussian attainment -/

section TheoremII1

variable [DecidableEq ι]

/-- For every positive-semidefinite covariance matrix $S \succeq 0$ and distortion $D > 0$,
`gaussianRDF S D ≠ ⊤`. -/
theorem gaussianRDF_ne_top {S : Matrix ι ι ℝ} (_hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    gaussianRDF S D ≠ ⊤ := by
  let SZ : Matrix ι ι ℝ := (D / ((Fintype.card ι : ℝ) + 1)) • 1
  have hSZ : SZ.PosDef := Matrix.PosDef.one.smul (by positivity)
  have htr : (((1 : Matrix ι ι ℝ) - 1) * S * ((1 : Matrix ι ι ℝ) - 1)ᵀ + SZ).trace ≤ D := by
    simp only [sub_self, Matrix.zero_mul, zero_add, SZ, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    have hd : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc D / ((Fintype.card ι : ℝ) + 1) * (Fintype.card ι : ℝ)
        = D * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left hd hD.le
      _ = D := mul_one D
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (gaussianRDF_le 1 hSZ htr)

/-- For any fixed distortion $D > 0$, $S \mapsto R_{\mathcal{N}(0, S)}(D)$ is upper
semicontinuous on the positive-semidefinite cone $\{S \succeq 0\}$. -/
theorem upperSemicontinuousOn_gaussianRDF {D : ℝ} (hD : 0 < D) :
    UpperSemicontinuousOn (fun S : Matrix ι ι ℝ ↦ gaussianRDF S D) {S | S.PosSemidef} := by
  intro S₀ hS₀ c hc
  dsimp only at hc
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact eventually_nhdsWithin_of_forall fun S hS ↦
      lt_top_iff_ne_top.mpr (gaussianRDF_ne_top hS hD)
  rw [gaussianRDF_def] at hc
  rcases sInf_lt_iff.mp hc with ⟨v, ⟨A, SZ, hSZ, htr, rfl⟩, hv⟩
  by_cases hne : IsEmpty ι
  · refine Eventually.of_forall fun S ↦ ?_
    have htr_S : ((A - 1) * S * (A - 1)ᵀ + SZ).trace ≤ D := by
      simp only [Matrix.trace, Matrix.diag, Finset.univ_eq_empty, Finset.sum_empty]; exact hD.le
    have hdet_S : (A * S * Aᵀ + SZ).det / SZ.det = (A * S₀ * Aᵀ + SZ).det / SZ.det := by
      simp [Matrix.det_isEmpty]
    exact (gaussianRDF_le A hSZ htr_S).trans_lt (by rwa [hdet_S])
  rw [not_isEmpty_iff] at hne
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos (zero_le.trans_lt hv).ne' hc_top
  let v₀ : ℝ := 2⁻¹ * Real.log ((A * S₀ * Aᵀ + SZ).det / SZ.det)
  have hv₀_lt : v₀ < c.toReal := by
    rw [← ENNReal.ofReal_toReal hc_top] at hv
    exact (ENNReal.ofReal_lt_ofReal_iff hc_real_pos).mp hv
  have hSZ_tr : 0 < SZ.trace := trace_pos_of_posDef hSZ
  have hlim := tendsto_neg_half_mul_log_one_sub (Fintype.card ι : ℝ)
  obtain ⟨η, ⟨hη_lt, hη1⟩, hη_pos⟩ :=
    (((hlim.eventually (gt_mem_nhds (sub_pos.mpr hv₀_lt))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and
      self_mem_nhdsWithin).exists
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  let SZ' : Matrix ι ι ℝ := (1 - η) • SZ
  have hSZ' : SZ'.PosDef := hSZ.smul h1η
  have htr₀_lt : ((A - 1) * S₀ * (A - 1)ᵀ + SZ').trace < D := by
    dsimp [SZ']; rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_add] at htr; nlinarith
  have hv₀'_lt : 2⁻¹ * Real.log ((A * S₀ * Aᵀ + SZ').det / SZ'.det) < c.toReal := by
    have hASA₀ : (A * S₀ * Aᵀ + SZ').PosDef := posDef_mul_posSemidef_mul_transpose_add A hS₀ hSZ'
    have hASA₀_full : (A * S₀ * Aᵀ + SZ).PosDef :=
      posDef_mul_posSemidef_mul_transpose_add A hS₀ hSZ
    have hnum_le : (A * S₀ * Aᵀ + SZ').det ≤ (A * S₀ * Aᵀ + SZ).det := by
      refine hASA₀.posSemidef.det_le_det ?_
      rw [Matrix.le_iff, show (A * S₀ * Aᵀ + SZ) - (A * S₀ * Aᵀ + SZ') = η • SZ by
        dsimp [SZ']; ext i j; simp; ring]
      exact hSZ.posSemidef.smul hη_pos.le
    have hdiv_le : (A * S₀ * Aᵀ + SZ').det / SZ'.det ≤
        (A * S₀ * Aᵀ + SZ).det / ((1 - η) ^ Fintype.card ι * SZ.det) := by
      rw [← Matrix.det_smul SZ (1 - η)]
      exact div_le_div_of_nonneg_right hnum_le hSZ'.det_pos.le
    have hlog1 : 2⁻¹ * Real.log ((A * S₀ * Aᵀ + SZ').det / SZ'.det) ≤
        2⁻¹ * Real.log ((A * S₀ * Aᵀ + SZ).det / ((1 - η) ^ Fintype.card ι * SZ.det)) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hASA₀.det_pos hSZ'.det_pos) hdiv_le) (by positivity)
    have hlog2 : Real.log ((A * S₀ * Aᵀ + SZ).det / ((1 - η) ^ Fintype.card ι * SZ.det)) =
        Real.log ((A * S₀ * Aᵀ + SZ).det / SZ.det) -
          (Fintype.card ι : ℝ) * Real.log (1 - η) := by
      rw [mul_comm ((1 - η) ^ Fintype.card ι) SZ.det, div_mul_eq_div_div,
        Real.log_div (div_pos hASA₀_full.det_pos hSZ.det_pos).ne' (pow_pos h1η _).ne',
        Real.log_pow]
    rw [hlog2, mul_sub] at hlog1
    change 2⁻¹ * Real.log ((A * S₀ * Aᵀ + SZ').det / SZ'.det) ≤
      v₀ - 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (1 - η)) at hlog1
    linarith
  have hcont_tr : Continuous (fun S : Matrix ι ι ℝ ↦ ((A - 1) * S * (A - 1)ᵀ + SZ').trace) := by
    unfold Matrix.trace Matrix.diag; fun_prop
  have hcont_det : Continuous (fun S : Matrix ι ι ℝ ↦ (A * S * Aᵀ + SZ').det) :=
    Continuous.matrix_det (by fun_prop)
  have hASA₀_det : (A * S₀ * Aᵀ + SZ').det ≠ 0 :=
    (posDef_mul_posSemidef_mul_transpose_add A hS₀ hSZ').det_pos.ne'
  have hcont_val : ContinuousAt
      (fun S : Matrix ι ι ℝ ↦ 2⁻¹ * Real.log ((A * S * Aᵀ + SZ').det / SZ'.det)) S₀ :=
    ((hcont_det.continuousAt.div_const SZ'.det).log
      (div_ne_zero hASA₀_det hSZ'.det_pos.ne')).const_mul _
  have hev_tr := hcont_tr.continuousAt.eventually_lt tendsto_const_nhds htr₀_lt
  have hev_val := hcont_val.eventually_lt tendsto_const_nhds hv₀'_lt
  filter_upwards [(hev_tr.and hev_val).filter_mono nhdsWithin_le_nhds] with S ⟨htr_S, hval_S⟩
  calc gaussianRDF S D
      ≤ ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ').det / SZ'.det)) :=
        gaussianRDF_le A hSZ' htr_S.le
    _ < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hc_real_pos).mpr hval_S
    _ = c := ENNReal.ofReal_toReal hc_top

/-- **Full Theorem II.1 (`\label{th:main}`, `\eqref{eq:main}`, Eq. `(7)`, `proof.tex:60-63`)**:
for a centered Gaussian nominal distribution $P_\circ = \mathcal{N}(0, S_\circ)$
($S_\circ \succeq 0$), $\varepsilon > 0$, $r \ge 0$, and $D > 0$, the dual compound
rate-distortion function equals the Bures–Wasserstein supremum of Gaussian rate-distortion
functions:
$$R_{\mathcal{N}(0, S_\circ)}(D, r) =
  \sup_{\substack{S \succeq 0 \colon \\ \mathrm{BW}(S, S_\circ) \le r}}
  R_{\mathcal{N}(0, S)}(D).$$ -/
theorem dualCompoundRDF_multivariateGaussian_eq {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    {ε r D : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (hD : 0 < D) :
    dualCompoundRDF (multivariateGaussian 0 S₀) ε r D =
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ r),
        gaussianRDF S D := by
  apply le_antisymm
  · exact dualCompoundRDF_multivariateGaussian_le hS₀ hε hr D
  · refine iSup₂_le fun S hS ↦ iSup_le fun hbw ↦ ?_
    rw [← sourceRDF_multivariateGaussian_eq_gaussianRDF hS hD]
    have hW := gaussian_mem_wassersteinBall_of_buresWasserstein_le hS hS₀ hbw
    have hmem : MemLp id (ENNReal.ofReal (2 + ε)) (multivariateGaussian 0 S) :=
      IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top
    exact le_iSup₂_of_le (multivariateGaussian 0 S) inferInstance (le_iSup₂_of_le hmem hW le_rfl)

/-- **Gaussian Attainment in Theorem II.1 (`\label{th:main}`, `preliminaries.tex:76`)**:
for a centered Gaussian nominal distribution $P_\circ = \mathcal{N}(0, S_\circ)$
($S_\circ \succeq 0$), $\varepsilon > 0$, $r \ge 0$, and $D > 0$, there exists a worst-case
covariance matrix $S \succeq 0$ in the Bures–Wasserstein ball $\mathrm{BW}(S, S_\circ) \le r$
such that the Gaussian source $\mathcal{N}(0, S)$ attains `dualCompoundRDF`:
$$R_{\mathcal{N}(0, S_\circ)}(D, r) = R_{\mathcal{N}(0, S)}(D).$$ -/
theorem exists_gaussian_attains_dualCompoundRDF {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    {ε r D : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (hD : 0 < D) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ buresWasserstein S S₀ ≤ r ∧
      dualCompoundRDF (multivariateGaussian 0 S₀) ε r D =
        sourceRDF (multivariateGaussian 0 S) D := by
  let K : Set (Matrix ι ι ℝ) := {S : Matrix ι ι ℝ | S.PosSemidef ∧ buresWasserstein S S₀ ≤ r}
  have hK_cpt : IsCompact K := isCompact_buresWasserstein_ball hS₀ r
  have hK_ne : K.Nonempty := ⟨S₀, hS₀, by simpa [buresWasserstein_self hS₀] using hr⟩
  have husc_real : UpperSemicontinuousOn (fun S : Matrix ι ι ℝ ↦ (gaussianRDF S D).toReal) K := by
    intro S hS c hc
    dsimp only at hc
    have hfin : gaussianRDF S D ≠ ⊤ := gaussianRDF_ne_top hS.1 hD
    have hc_pos : 0 < c := ENNReal.toReal_nonneg.trans_lt hc
    have hlt_enn : gaussianRDF S D < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hc
    have hev := upperSemicontinuousOn_gaussianRDF hD S hS.1 (ENNReal.ofReal c) hlt_enn
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun _ h ↦ And.left h)] with S' hS'
    exact ENNReal.toReal_lt_of_lt_ofReal hS'
  obtain ⟨S, hS_mem, hmax⟩ := husc_real.exists_isMaxOn hK_ne hK_cpt
  refine ⟨S, hS_mem.1, hS_mem.2, ?_⟩
  rw [dualCompoundRDF_multivariateGaussian_eq hS₀ hε hr hD,
    sourceRDF_multivariateGaussian_eq_gaussianRDF hS_mem.1 hD]
  apply le_antisymm
  · refine iSup₂_le fun S' hS' ↦ iSup_le fun hbw' ↦ ?_
    rw [← ENNReal.ofReal_toReal (gaussianRDF_ne_top hS_mem.1 hD),
      ← ENNReal.ofReal_toReal (gaussianRDF_ne_top hS' hD)]
    exact ENNReal.ofReal_le_ofReal (hmax ⟨hS', hbw'⟩)
  · exact le_iSup₂_of_le S hS_mem.1 (le_iSup_of_le hS_mem.2 le_rfl)

end TheoremII1

/-! ### 4. Reverse-waterfilling eigenvalue characterization (`\cite[Thm. 10.3.3]{tc}`) -/

section ReverseWaterfilling

variable [DecidableEq ι]

private lemma reverseWaterfilling_pointwise {lam θ d : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hd : 0 < d) :
    2⁻¹ * max 0 (Real.log (lam / θ)) + (2 * θ)⁻¹ * (min lam θ - d) ≤
      2⁻¹ * max 0 (Real.log (lam / d)) := by
  by_cases h1 : lam ≤ θ
  · have hlog0 : Real.log (lam / θ) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hθ).mpr h1)
    rw [max_eq_left hlog0, min_eq_left h1]
    by_cases hd_le : lam ≤ d
    · have hmin : (2 * θ)⁻¹ * (lam - d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd_le)
      have hmax : 0 ≤ 2⁻¹ * max 0 (Real.log (lam / d)) :=
        mul_nonneg (by positivity) (le_max_left _ _)
      linarith
    · have hdl : d < lam := not_le.mp hd_le
      have hlog_pos : 0 ≤ Real.log (lam / d) := Real.log_nonneg ((one_le_div hd).mpr hdl.le)
      rw [max_eq_right hlog_pos]
      have hlog_ineq : Real.log (d / lam) ≤ d / lam - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hd hlam)
      have hrev : Real.log (lam / d) = -Real.log (d / lam) := by
        rw [Real.log_div hlam.ne' hd.ne', Real.log_div hd.ne' hlam.ne']; ring
      have hfrac : (lam - d) / θ ≤ (lam - d) / lam :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hdl.le) hlam h1
      have hid : 1 - d / lam = (lam - d) / lam := by field_simp
      rw [hrev]; nlinarith [show (2 * θ)⁻¹ * (lam - d) = 2⁻¹ * ((lam - d) / θ) by ring]
  · have hθl : θ < lam := not_le.mp h1
    have hlog_pos : 0 ≤ Real.log (lam / θ) := Real.log_nonneg ((one_le_div hθ).mpr hθl.le)
    rw [max_eq_right hlog_pos, min_eq_right hθl.le]
    by_cases hdl : d < lam
    · have hlogd : 0 ≤ Real.log (lam / d) := Real.log_nonneg ((one_le_div hd).mpr hdl.le)
      rw [max_eq_right hlogd]
      have hdiff_log : Real.log (lam / d) - Real.log (lam / θ) = -Real.log (d / θ) := by
        rw [Real.log_div hlam.ne' hd.ne', Real.log_div hlam.ne' hθ.ne',
          Real.log_div hd.ne' hθ.ne']; ring
      have hlog_ineq : Real.log (d / θ) ≤ d / θ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hd hθ)
      have hid : (2 * θ)⁻¹ * (θ - d) = 2⁻¹ * (1 - d / θ) := by field_simp
      linarith
    · have hld : lam ≤ d := not_lt.mp hdl
      have hmax : 0 ≤ 2⁻¹ * max 0 (Real.log (lam / d)) :=
        mul_nonneg (by positivity) (le_max_left _ _)
      have hlog_ineq : Real.log (lam / θ) ≤ lam / θ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlam hθ)
      have hsub : (2 * θ)⁻¹ * (θ - d) ≤ (2 * θ)⁻¹ * (θ - lam) := by gcongr
      have hid : (2 * θ)⁻¹ * (θ - lam) = 2⁻¹ * (1 - lam / θ) := by field_simp
      linarith

private lemma map_ofLp_multivariateGaussian_diagonal {ev : ι → ℝ} (hev : ∀ i, 0 ≤ ev i) :
    (multivariateGaussian (0 : V ι) (Matrix.diagonal ev)).map WithLp.ofLp =
      Measure.pi (fun i ↦ gaussianReal 0 ⟨ev i, hev i⟩) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (ev i))
  have hL : L * 1 * Lᵀ = Matrix.diagonal ev := by
    ext i j
    simp only [L, Matrix.mul_one, Matrix.diagonal_transpose]
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hev i)]
    · simp [hij]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι)
    Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hL] at hmap
  rw [← hmap, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  have hm_L : Measurable (fun x : V ι ↦ L.toEuclideanLin x) := by fun_prop
  rw [Measure.map_map (by fun_prop) hm_L,
    Measure.map_map ((by fun_prop : Measurable WithLp.ofLp).comp hm_L) (by fun_prop)]
  have hfun : ((WithLp.ofLp ∘ fun x : V ι ↦ L.toEuclideanLin x) ∘ WithLp.toLp 2) =
      fun x : ι → ℝ ↦ fun i ↦ Real.sqrt (ev i) * x i := by
    funext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, L, Matrix.diagonal]
  have hzero0 : (fun i : ι ↦ gaussianReal ((0 : V ι) i) 1) =
      fun _ : ι ↦ gaussianReal (0 : ℝ) 1 := by funext i; simp
  rw [hfun, hzero0]
  have hpi : (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
      (fun x : ι → ℝ ↦ fun i ↦ Real.sqrt (ev i) * x i) =
      Measure.pi fun i ↦ (gaussianReal (0 : ℝ) 1).map (Real.sqrt (ev i) * ·) :=
    @MeasureTheory.Measure.pi_map_pi ι _ _ (fun _ ↦ ℝ) _ (fun _ ↦ gaussianReal 0 1) _
      (fun i x ↦ Real.sqrt (ev i) * x) _ (fun i ↦ (measurable_const_mul _).aemeasurable)
  rw [hpi]; congr 1; funext i
  exact TauCeti.Probability.gaussianReal_zero_one_map_const_mul (Real.sqrt (ev i))
    (Real.sq_sqrt (hev i))

private lemma gaussianReal_map_toLp_fin_one {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal (0 : ℝ) ⟨v, hv⟩).map (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) =
      multivariateGaussian (0 : V (Fin 1)) (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hpi1 : (Measure.pi fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) =
      (gaussianReal (0 : ℝ) 1).map (fun x (_ : Fin 1) ↦ x) := by
    refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (.univ_pi hs),
      show (fun x (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi s = s 0 by ext x; simp, Fin.prod_univ_one]
  have hm1 : multivariateGaussian (0 : V (Fin 1)) 1 =
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1).map (WithLp.toLp 2) := by
    simpa only [PiLp.zero_apply] using TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0
  have haff := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : V (Fin 1))
    Matrix.PosSemidef.one (0 : V (Fin 1)) (Real.sqrt v)
  simp only [smul_zero, add_zero, zero_add, Real.sq_sqrt hv] at haff
  rw [← haff, hm1, hpi1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    ← TauCeti.Probability.gaussianReal_zero_one_map_const_mul (Real.sqrt v) (v := ⟨v, hv⟩)
      (Real.sq_sqrt hv),
    Measure.map_map (by fun_prop) (measurable_const_mul _)]
  congr 1

/-- **Reverse-waterfilling eigenvalue characterization (`\cite[Thm. 10.3.3]{tc}`,
`preliminaries.tex:63`)**: for any positive-semidefinite covariance matrix $S \succeq 0$ and
distortion $0 < D < \mathrm{tr}(S)$, there exists a water level $\theta > 0$ satisfying
$\sum_i \min(\lambda_i(S), \theta) = D$ such that
$$R_{\mathcal{N}(0, S)}(D) =
  \mathrm{ENNReal.ofReal}\!\left(\sum_{i} \frac{1}{2}
    \max\!\left(0, \log \frac{\lambda_i(S)}{\theta}\right)\right).$$ -/
theorem gaussianRDF_eq_reverseWaterfilling {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ}
    (hD : 0 < D) (hS_gt : D < S.trace) :
    ∃ θ : ℝ, 0 < θ ∧
      (∑ i : ι, min (hS.isHermitian.eigenvalues i) θ = D) ∧
      gaussianRDF S D =
        ENNReal.ofReal (∑ i : ι, 2⁻¹ * max 0 (Real.log (hS.isHermitian.eigenvalues i / θ))) := by
  let ev := hS.isHermitian.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hS.eigenvalues_nonneg
  have htr_sum : ∑ i : ι, ev i = S.trace := by
    simpa only [ev, RCLike.ofReal_real_eq_id, id_eq] using
      hS.isHermitian.trace_eq_sum_eigenvalues.symm
  let φ : ℝ → ℝ := fun θ ↦ ∑ i : ι, min (ev i) θ
  have hφ_cont : Continuous φ :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.min continuous_id
  have hφ0 : φ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ min_eq_right (hev i)
  have hφS : φ S.trace = S.trace := by
    have hle : ∀ i : ι, ev i ≤ S.trace := fun i ↦ by
      rw [← htr_sum]; exact Finset.single_le_sum (fun j _ ↦ hev j) (Finset.mem_univ i)
    calc φ S.trace = ∑ i : ι, ev i := Finset.sum_congr rfl fun i _ ↦ min_eq_left (hle i)
      _ = S.trace := htr_sum
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc (hD.le.trans hS_gt.le) hφ_cont.continuousOn
    (by rw [hφ0, hφS]; exact ⟨hD.le, hS_gt.le⟩)
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le hθ_Icc.1 with rfl | hpos
    · exfalso; linarith [hφ0, hθ_eq]
    · exact hpos
  refine ⟨θ, hθ_pos, hθ_eq, ?_⟩
  obtain ⟨U, hU₁, hU₂, hS_eq⟩ := spectral_decomp_orthogonal hS
  have hdiag_eq : gaussianRDF S D = gaussianRDF (Matrix.diagonal ev) D := by
    apply le_antisymm
    · rw [hS_eq]; exact gaussianRDF_conj_le hU₁ hU₂ D
    · have hD_eq : Matrix.diagonal ev = Uᵀ * S * U := by
        rw [hS_eq]
        calc Matrix.diagonal ev = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by
              rw [hU₂, Matrix.one_mul, Matrix.mul_one]
          _ = Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U := by noncomm_ring
      rw [hD_eq]
      exact gaussianRDF_conj_le (by simpa only [Matrix.transpose_transpose] using hU₂)
        (by simpa only [Matrix.transpose_transpose] using hU₁) D
  rw [hdiag_eq]
  apply le_antisymm
  · let ι₁ := {i : ι // θ < ev i}
    have hne₁ : Nonempty ι₁ := by
      rw [← not_isEmpty_iff]; intro h0
      have hle : ∀ i, ev i ≤ θ := fun i ↦ not_lt.mp fun h ↦ h0.false ⟨i, h⟩
      have hsum : ∑ i : ι, min (ev i) θ = ∑ i : ι, ev i :=
        Finset.sum_congr rfl fun i _ ↦ min_eq_left (hle i)
      linarith [hθ_eq, hsum, htr_sum, hS_gt]
    refine ennreal_le_of_forall_pos_ofReal_add ENNReal.ofReal_ne_top fun ε hε ↦ ?_
    have hlim := tendsto_neg_half_mul_log_one_sub (Fintype.card ι₁ : ℝ)
    obtain ⟨η, ⟨hη_lt, hη1⟩, hη_pos⟩ :=
      (((hlim.eventually (gt_mem_nhds hε)).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and
        self_mem_nhdsWithin).exists
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    let δ : ℝ := η * θ * (Fintype.card ι₁ : ℝ) / ((Fintype.card ι : ℝ) + 1)
    have hδ : 0 < δ := by
      have : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos; positivity
    let a : ι → ℝ := fun i ↦ if θ < ev i then 1 - (1 - η) * θ / ev i else 0
    let z : ι → ℝ := fun i ↦ if θ < ev i then ((1 - η) * θ) * (1 - (1 - η) * θ / ev i) else δ
    have hz_pos : ∀ i, 0 < z i := fun i ↦ by
      dsimp [z]; split_ifs with hi
      · have hfrac : (1 - η) * θ / ev i < 1 := (div_lt_one (hθ_pos.trans hi)).mpr (by nlinarith)
        exact mul_pos (mul_pos h1η hθ_pos) (sub_pos.mpr hfrac)
      · exact hδ
    let A : Matrix ι ι ℝ := Matrix.diagonal a; let SZ : Matrix ι ι ℝ := Matrix.diagonal z
    have hSZ : SZ.PosDef := Matrix.PosDef.diagonal hz_pos
    have htr_le : ((A - 1) * Matrix.diagonal ev * (A - 1)ᵀ + SZ).trace ≤ D := by
      have hdiag_eq' : (A - 1) * Matrix.diagonal ev * (A - 1)ᵀ + SZ =
          Matrix.diagonal (fun i ↦ (a i - 1) ^ 2 * ev i + z i) := by
        have hAm1 : A - 1 = Matrix.diagonal (fun i ↦ a i - 1) := by
          ext i j; by_cases h : i = j <;> simp [A, h]
        rw [hAm1, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
        congr 1; funext i; ring
      rw [hdiag_eq', Matrix.trace_diagonal]
      have hpt : ∀ i : ι, (a i - 1) ^ 2 * ev i + z i ≤
          min (ev i) θ + if θ < ev i then -(η * θ) else δ := fun i ↦ by
        dsimp [a, z]; split_ifs with hi
        · rw [min_eq_right hi.le]
          have hev_pos : 0 < ev i := hθ_pos.trans hi
          rw [show (1 - (1 - η) * θ / ev i - 1) ^ 2 * ev i +
              (1 - η) * θ * (1 - (1 - η) * θ / ev i) = (1 - η) * θ by field_simp; ring]
          linarith
        · rw [min_eq_left (not_lt.mp hi)]; ring_nf; rfl
      calc ∑ i : ι, ((a i - 1) ^ 2 * ev i + z i)
          ≤ ∑ i : ι, (min (ev i) θ + if θ < ev i then -(η * θ) else δ) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (∑ i : ι, min (ev i) θ) + (∑ i : ι, if θ < ev i then -(η * θ) else 0) +
              (∑ i : ι, if θ < ev i then 0 else δ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ ≤ D - η * θ * (Fintype.card ι₁ : ℝ) + (Fintype.card ι : ℝ) * δ := by
            have h1 : ∑ i : ι, (if θ < ev i then -(η * θ) else (0 : ℝ)) =
                -(η * θ * (Fintype.card ι₁ : ℝ)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                ← Fintype.card_subtype]; ring
            have h2 : ∑ i : ι, (if θ < ev i then (0 : ℝ) else δ) ≤ (Fintype.card ι : ℝ) * δ :=
              calc ∑ i : ι, (if θ < ev i then (0 : ℝ) else δ)
                  ≤ ∑ _ : ι, δ := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> linarith
                _ = (Fintype.card ι : ℝ) * δ := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            linarith [hθ_eq]
        _ ≤ D := by
            dsimp [δ]
            have hcard : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            have : (Fintype.card ι : ℝ) * (η * θ * (Fintype.card ι₁ : ℝ) /
                ((Fintype.card ι : ℝ) + 1)) ≤ η * θ * (Fintype.card ι₁ : ℝ) := by
              calc _ = (η * θ * (Fintype.card ι₁ : ℝ)) *
                    ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by ring
                _ ≤ (η * θ * (Fintype.card ι₁ : ℝ)) * 1 :=
                    mul_le_mul_of_nonneg_left hcard (by positivity)
                _ = η * θ * (Fintype.card ι₁ : ℝ) := mul_one _
            linarith
    have hnum_eq : A * Matrix.diagonal ev * Aᵀ + SZ =
        Matrix.diagonal (fun i ↦ a i ^ 2 * ev i + z i) := by
      dsimp only [A, SZ]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
      congr 1; funext i; ring
    have hdet_eq : (A * Matrix.diagonal ev * Aᵀ + SZ).det / SZ.det =
        ∏ i : ι, ((a i ^ 2 * ev i + z i) / z i) := by
      rw [hnum_eq, Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_div_distrib]
    have hratio : ∀ i : ι, (a i ^ 2 * ev i + z i) / z i =
        if θ < ev i then (ev i / θ) * (1 - η)⁻¹ else 1 := fun i ↦ by
      dsimp [a, z]; split_ifs with hi
      · have hev_pos : 0 < ev i := hθ_pos.trans hi
        have hne_sub : 1 - (1 - η) * θ / ev i ≠ 0 :=
          (sub_pos.mpr ((div_lt_one hev_pos).mpr (by nlinarith))).ne'
        have hnum : (1 - (1 - η) * θ / ev i) ^ 2 * ev i +
            (1 - η) * θ * (1 - (1 - η) * θ / ev i) = ev i * (1 - (1 - η) * θ / ev i) := by
          field_simp; ring
        rw [hnum, mul_div_mul_right _ _ hne_sub]
        field_simp
      · simp [hδ.ne']
    have hlog_eq : 2⁻¹ * Real.log ((A * Matrix.diagonal ev * Aᵀ + SZ).det / SZ.det) =
        (∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ))) +
          -(2⁻¹ * (Fintype.card ι₁ : ℝ) * Real.log (1 - η)) := by
      rw [hdet_eq, Real.log_prod fun i _ ↦ ?_]
      · have hterm : ∀ i : ι, Real.log ((a i ^ 2 * ev i + z i) / z i) =
            max 0 (Real.log (ev i / θ)) + if θ < ev i then -Real.log (1 - η) else 0 := fun i ↦ by
          rw [hratio i]; split_ifs with hi
          · rw [max_eq_right (Real.log_nonneg ((one_le_div hθ_pos).mpr hi.le)),
              Real.log_mul (div_pos (hθ_pos.trans hi) hθ_pos).ne' (inv_ne_zero h1η.ne'),
              Real.log_inv]
          · rw [max_eq_left (Real.log_nonpos (div_nonneg (hev i) hθ_pos.le)
              ((div_le_one hθ_pos).mpr (not_lt.mp hi))), Real.log_one, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, ← Fintype.card_subtype]; ring
      · rw [hratio i]; split_ifs with hi
        · exact (mul_pos (div_pos (hθ_pos.trans hi) hθ_pos) (inv_pos.mpr h1η)).ne'
        · exact one_ne_zero
    calc gaussianRDF (Matrix.diagonal ev) D
        ≤ ENNReal.ofReal (2⁻¹ * Real.log ((A * Matrix.diagonal ev * Aᵀ + SZ).det / SZ.det)) :=
          gaussianRDF_le A hSZ htr_le
      _ = ENNReal.ofReal ((∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ))) +
            -(2⁻¹ * (Fintype.card ι₁ : ℝ) * Real.log (1 - η))) := by rw [hlog_eq]
      _ ≤ ENNReal.ofReal (∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ))) +
            ENNReal.ofReal (-(2⁻¹ * (Fintype.card ι₁ : ℝ) * Real.log (1 - η))) :=
          ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ))) + ENNReal.ofReal ε :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη_lt.le)
  · have hdiag_psd : (Matrix.diagonal ev).PosSemidef := Matrix.PosSemidef.diagonal hev
    rw [← sourceRDF_multivariateGaussian_eq_gaussianRDF hdiag_psd hD, sourceRDF_eq_sInf_measure]
    refine le_sInf ?_
    rintro v ⟨ρ, _, hfst, hint, hdist, rfl⟩
    let μ : ι → Measure ℝ := fun i ↦ gaussianReal 0 ⟨ev i, hev i⟩
    have : ∀ i : ι, IsProbabilityMeasure (μ i) := fun i ↦
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨ev i, hev i⟩
    let πM : Measure ((ι → ℝ) × (ι → ℝ)) := ρ.map (Prod.map WithLp.ofLp WithLp.ofLp)
    have hπ_meas : Measurable
        (Prod.map (WithLp.ofLp : V ι → ι → ℝ) (WithLp.ofLp : V ι → ι → ℝ)) := by fun_prop
    have hπ_fst : πM.fst = Measure.pi μ := by
      rw [Measure.fst, Measure.map_map measurable_fst hπ_meas,
        show Prod.fst ∘ Prod.map WithLp.ofLp WithLp.ofLp = WithLp.ofLp ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, hfst,
        map_ofLp_multivariateGaussian_diagonal hev]
    have hsum_mi : ∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) ≤ mutualInfo ρ :=
      (InformationTheory.RateDistortion.sum_mutualInfo_map_eval_le μ πM hπ_fst).trans
        (mutualInfo_map_prodMap_le ρ (by fun_prop) (by fun_prop))
    let d : ι → ℝ := fun i ↦ ∫ z : V ι × V ι, (z.1 i - z.2 i) ^ 2 ∂ρ
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hint_coord : ∀ i, Integrable (fun z : V ι × V ι ↦ (z.1 i - z.2 i) ^ 2) ρ := fun i ↦ by
      refine hint.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      exact Finset.single_le_sum (f := fun j ↦ (z.1 j - z.2 j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hd_sum : ∑ i : ι, d i ≤ D := by
      have heq : ∑ i : ι, d i = ∫ z : V ι × V ι, ‖z.1 - z.2‖ ^ 2 ∂ρ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint_coord i]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only; rw [PiLp.norm_sq_eq_of_L2]; simp [PiLp.sub_apply]
      linarith
    have hcoord_lb : ∀ i : ι, 0 < ev i → ∀ δ : ℝ, 0 < δ → d i ≤ δ →
        ENNReal.ofReal (scalarGaussianRDF (ev i) δ) ≤
          mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) := by
      intro i hi δ hδ hdi
      let emb : ℝ → V (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
      have hemb_meas : Measurable emb := by fun_prop
      let ρ_i := (πM.map fun p ↦ (p.1 i, p.2 i)).map (Prod.map emb emb)
      have hm_eval : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2 i)) := by fun_prop
      have hρ_i_eq : ρ_i = ρ.map (fun z : V ι × V ι ↦ (emb (z.1 i), emb (z.2 i))) := by
        dsimp [ρ_i, πM]
        rw [Measure.map_map (hemb_meas.prodMap hemb_meas) hm_eval, Measure.map_map
          ((hemb_meas.prodMap hemb_meas).comp hm_eval) hπ_meas]
        rfl
      have hfst_i : ρ_i.fst =
          multivariateGaussian 0 (((Real.sqrt (ev i)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
        rw [Measure.fst, Measure.map_map measurable_fst (hemb_meas.prodMap hemb_meas),
          show Prod.fst ∘ Prod.map emb emb = emb ∘ Prod.fst from rfl,
          ← Measure.map_map hemb_meas measurable_fst, ← Measure.fst,
          Measure.fst, Measure.map_map measurable_fst hm_eval,
          show Prod.fst ∘ (fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 i, p.2 i)) =
            Function.eval i ∘ Prod.fst from rfl,
          ← Measure.map_map (measurable_pi_apply i) measurable_fst, ← Measure.fst, hπ_fst,
          (measurePreserving_eval μ i).map_eq, Real.sq_sqrt hi.le]
        exact gaussianReal_map_toLp_fin_one (hev i)
      have hnorm_i : ∀ z : V ι × V ι, ‖emb (z.1 i) - emb (z.2 i)‖ ^ 2 = (z.1 i - z.2 i) ^ 2 :=
        fun z ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp [emb, PiLp.sub_apply]
      have hint_i : Integrable (fun w : V (Fin 1) × V (Fin 1) ↦ ‖w.1 - w.2‖ ^ 2) ρ_i := by
        rw [hρ_i_eq, integrable_map_measure (by fun_prop) (by fun_prop)]
        exact (hint_coord i).congr (.of_forall fun z ↦ by simp [hnorm_i z])
      have hdist_i : ∫ w, ‖w.1 - w.2‖ ^ 2 ∂ρ_i ≤ δ := by
        rw [hρ_i_eq, integral_map (by fun_prop) (by fun_prop)]
        exact (integral_congr_ae (.of_forall fun z ↦ hnorm_i z)).trans_le hdi
      have hsrc : ENNReal.ofReal (scalarGaussianRDF (ev i) δ) ≤
          sourceRDF (multivariateGaussian 0
            (((Real.sqrt (ev i)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) δ := by
        rw [sourceRDF_multivariateGaussian_eq_gaussianRDF_of_posDef
          (Matrix.PosDef.one.smul (sq_pos_of_pos (Real.sqrt_pos.mpr hi))) hδ,
          gaussianRDF_fin_one (Real.sqrt_pos.mpr hi) hδ, Real.sq_sqrt hi.le]
      refine hsrc.trans (le_trans ?_ (mutualInfo_map_prodMap_le _ hemb_meas hemb_meas))
      rw [sourceRDF_eq_sInf_measure]
      exact sInf_le ⟨ρ_i, inferInstance, hfst_i, hint_i, hdist_i, rfl⟩
    by_cases hzero : ∃ i : ι, 0 < ev i ∧ d i = 0
    · obtain ⟨i₀, hi₀, hd₀⟩ := hzero
      have htop_i : mutualInfo (πM.map fun p ↦ (p.1 i₀, p.2 i₀)) = ∞ := by
        by_contra hfin
        let m := (mutualInfo (πM.map fun p ↦ (p.1 i₀, p.2 i₀))).toReal
        let δ' : ℝ := ev i₀ * Real.exp (-2 * (m + 1))
        have hδ' : 0 < δ' := mul_pos hi₀ (Real.exp_pos _)
        have hlb := hcoord_lb i₀ hi₀ δ' hδ' (hd₀.le.trans hδ'.le)
        have hval : scalarGaussianRDF (ev i₀) δ' = m + 1 := by
          rw [scalarGaussianRDF_def]
          have hdiv : ev i₀ / δ' = Real.exp (2 * (m + 1)) := by
            dsimp [δ']
            rw [div_mul_eq_div_div, div_self hi₀.ne', one_div, ← Real.exp_neg]; ring_nf
          rw [hdiv, Real.log_exp, max_eq_right (by linarith [ENNReal.toReal_nonneg (a :=
            mutualInfo (πM.map fun p ↦ (p.1 i₀, p.2 i₀)))])]
          ring
        rw [hval, ← ENNReal.ofReal_toReal hfin,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hlb
        dsimp [m] at hlb; linarith
      have htop_sum : ∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) = ∞ :=
        top_unique (htop_i ▸ Finset.single_le_sum
          (f := fun i ↦ mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
      rw [htop_sum, top_le_iff] at hsum_mi
      rw [hsum_mi]; exact le_top
    · push Not at hzero
      by_cases hinf_sum : ∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) = ∞
      · rw [hinf_sum, top_le_iff] at hsum_mi; rw [hsum_mi]; exact le_top
      have hfin_i : ∀ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) ≠ ∞ := fun i h ↦
        hinf_sum (top_unique (h ▸ Finset.single_le_sum
          (f := fun j ↦ mutualInfo (πM.map fun p ↦ (p.1 j, p.2 j)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)))
      let S_pos := Finset.univ.filter (fun i : ι ↦ 0 < ev i)
      have hsum_zero_ev : ∀ i ∉ S_pos, min (ev i) θ = 0 ∧
          2⁻¹ * max 0 (Real.log (ev i / θ)) = 0 := fun i hi ↦ by
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have hev0 : ev i = 0 := le_antisymm hi (hev i)
        simp [hev0, hθ_pos.le]
      have hD_pos : D = ∑ i ∈ S_pos, min (ev i) θ := by
        rw [← hθ_eq]; dsimp only [φ]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < ev i)]
        have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < ev i), min (ev i) θ = 0 :=
          Finset.sum_eq_zero fun i hi ↦ (hsum_zero_ev i (by
            simpa [S_pos] using (Finset.mem_filter.mp hi).2)).1
        linarith
      have hrate_pos : ∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ)) =
          ∑ i ∈ S_pos, 2⁻¹ * max 0 (Real.log (ev i / θ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < ev i)]
        have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < ev i),
            2⁻¹ * max 0 (Real.log (ev i / θ)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ (hsum_zero_ev i (by
            simpa [S_pos] using (Finset.mem_filter.mp hi).2)).2
        linarith
      have hd_pos_sum : ∑ i ∈ S_pos, d i ≤ ∑ i ∈ S_pos, min (ev i) θ := by
        rw [← hD_pos]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ hd_nonneg i).trans hd_sum
      have hpt_real : ∀ i ∈ S_pos,
          2⁻¹ * max 0 (Real.log (ev i / θ)) + (2 * θ)⁻¹ * (min (ev i) θ - d i) ≤
            (mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal := fun i hi ↦ by
        have hev_i : 0 < ev i := (Finset.mem_filter.mp hi).2
        have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nonneg i) (Ne.symm (hzero i hev_i))
        have hpw := reverseWaterfilling_pointwise hev_i hθ_pos hdi_pos
        have hmi_lb := hcoord_lb i hev_i (d i) hdi_pos le_rfl
        have hreal := ENNReal.toReal_mono (hfin_i i) hmi_lb
        rw [ENNReal.toReal_ofReal (scalarGaussianRDF_nonneg _ _), scalarGaussianRDF_def] at hreal
        exact hpw.trans hreal
      have hsum_real : ∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ)) ≤
          (∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal := by
        rw [hrate_pos]
        have h1 : 0 ≤ (2 * θ)⁻¹ * ∑ i ∈ S_pos, (min (ev i) θ - d i) :=
          mul_nonneg (by positivity) (by rw [Finset.sum_sub_distrib]; linarith)
        have h2 : ∑ i ∈ S_pos, (2⁻¹ * max 0 (Real.log (ev i / θ)) +
              (2 * θ)⁻¹ * (min (ev i) θ - d i)) ≤
            ∑ i ∈ S_pos, (mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal :=
          Finset.sum_le_sum hpt_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 * θ)⁻¹)] at h2
        have h3 : ∑ i ∈ S_pos, (mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal ≤
            ∑ i : ι, (mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            ENNReal.toReal_nonneg
        rw [ENNReal.toReal_sum fun i _ ↦ hfin_i i]
        linarith
      calc ENNReal.ofReal (∑ i : ι, 2⁻¹ * max 0 (Real.log (ev i / θ)))
          ≤ ENNReal.ofReal ((∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i))).toReal) :=
            ENNReal.ofReal_le_ofReal hsum_real
        _ = ∑ i : ι, mutualInfo (πM.map fun p ↦ (p.1 i, p.2 i)) :=
            ENNReal.ofReal_toReal hinf_sum
        _ ≤ mutualInfo ρ := hsum_mi

end ReverseWaterfilling

/-! ### 5. Scalar Case full equalities (`preliminaries.tex:116-123`, Eqs. `(11)–(13)`) -/

section ScalarEquality

/-- **Scalar Dual Compound RDF Closed Form (`\eqref{eq:rdfscalar_sup0}`–`\eqref{eq:rdfscalar}`,
Eqs. `(11)–(13)`, `preliminaries.tex:116-121`)**: on `Fin 1`, for Gaussian nominal center
$P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ with $\sigma_\circ > 0$, $\varepsilon > 0$,
$r \ge 0$, and $D > 0$,
$$R_{\mathcal{N}(0, \sigma_\circ^2 I_1)}(D, r) =
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}\right).$$ -/
theorem dualCompoundRDF_fin_one_eq {σ₀ ε r D : ℝ} (hσ₀ : 0 < σ₀) (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : 0 < D) :
    dualCompoundRDF (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ε r D =
      ENNReal.ofReal (scalarGaussianRDF ((σ₀ + r) ^ 2) D) := by
  have hS₀ : ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ₀)
  apply le_antisymm
  · exact dualCompoundRDF_fin_one_le hσ₀ ε hr hD
  · rw [dualCompoundRDF_multivariateGaussian_eq hS₀ hε hr hD]
    have hσ_pos : 0 < σ₀ + r := by linarith
    let S : Matrix (Fin 1) (Fin 1) ℝ := ((σ₀ + r) ^ 2) • 1
    have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg _)
    have hbw : buresWasserstein S ((σ₀ ^ 2) • 1) ≤ r := by
      dsimp [S]
      rw [buresWasserstein_fin_one hσ_pos.le hσ₀.le, add_sub_cancel_left, abs_of_nonneg hr]
    rw [← gaussianRDF_fin_one hσ_pos hD]
    exact le_iSup₂_of_le S hS (le_iSup_of_le hbw le_rfl)

/-- **Scalar Primal (Min-Max) Compound RDF Closed Form (`\eqref{eq:wcrdf}`,
Eqs. `(11)–(13)`, `preliminaries.tex:116-123`)**: on `Fin 1`, for Gaussian nominal center
$P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ with $\sigma_\circ > 0$, $\varepsilon > 0$,
$r \ge 0$, and $D > 0$, the primal compound RDF equals the dual compound RDF:
$$R_{\mathcal{N}(0, \sigma_\circ^2 I_1)}^{\mathrm{primal}}(D, r) =
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}\right).$$ -/
theorem primalCompoundRDF_fin_one_eq {σ₀ ε r D : ℝ} (hσ₀ : 0 < σ₀) (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : 0 < D) :
    primalCompoundRDF (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ε r D =
      ENNReal.ofReal (scalarGaussianRDF ((σ₀ + r) ^ 2) D) := by
  apply le_antisymm
  · let P₀ := multivariateGaussian (0 : V (Fin 1)) ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hS₀ : ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ₀)
    have hmom_bound : ∀ (P_X : Measure (V (Fin 1))) [IsProbabilityMeasure P_X],
        TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal r →
        MemLp id 2 P_X ∧ (∫ x, ‖x‖ ^ 2 ∂P_X) ≤ (σ₀ + r) ^ 2 := by
      intro P_X hPX hW
      have hX : MemLp id 2 P_X := memLp_two_of_wassersteinEDist_le IsGaussian.memLp_two_id hW
      refine ⟨hX, ?_⟩
      have hgel := buresWasserstein_sq_add_norm_sub_sq_le_wassersteinEDist_sq hX
        (IsGaussian.memLp_two_id (μ := P₀))
      have hW_sq : (TauCeti.wassersteinEDist 2 P_X P₀).toReal ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hr hW) 2
      rw [covMatrix_multivariateGaussian 0 hS₀, integral_id_multivariateGaussian, zero_sub,
        norm_neg] at hgel
      let S_X := TauCeti.covMatrix P_X
      have hSX : S_X.PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
      let σ : ℝ := Real.sqrt (S_X 0 0)
      have hσ : 0 ≤ σ := Real.sqrt_nonneg _
      have hSX_eq : S_X = (σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; simp [σ, Real.sq_sqrt (hSX.diag_nonneg (i := 0))]
      have hbw_eq : buresWasserstein S_X ((σ₀ ^ 2) • 1) = |σ - σ₀| := by
        rw [hSX_eq, buresWasserstein_fin_one hσ hσ₀.le]
      have htr_eq : S_X.trace = σ ^ 2 := by rw [hSX_eq]; simp
      have hsq_sum : (σ - σ₀) ^ 2 + ‖∫ x, x ∂P_X‖ ^ 2 ≤ r ^ 2 := by
        rw [hbw_eq, sq_abs] at hgel; linarith
      have hσ_sub : |σ - σ₀| ≤ r := by
        rw [← Real.sqrt_sq hr, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖∫ x, x ∂P_X‖])
      have hσ_le : σ ≤ σ₀ + |σ - σ₀| := by linarith [le_abs_self (σ - σ₀)]
      have hnorm_sq : ∫ x, ‖x‖ ^ 2 ∂P_X = σ ^ 2 + ‖∫ x, x ∂P_X‖ ^ 2 := by
        rw [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq hX, htr_eq]
      rw [hnorm_sq]
      have hstep1 : σ ^ 2 ≤ (σ₀ + |σ - σ₀|) ^ 2 := by nlinarith [hσ, abs_nonneg (σ - σ₀)]
      nlinarith [hσ₀, abs_nonneg (σ - σ₀), hσ_sub]
    by_cases hcase : (σ₀ + r) ^ 2 ≤ D
    · rw [scalarGaussianRDF_eq_zero_of_le (sq_pos_of_pos (by linarith)) hcase, ENNReal.ofReal_zero]
      let κ : Kernel (V (Fin 1)) (V (Fin 1)) := Kernel.const _ (Measure.dirac 0)
      refine le_trans (sInf_le ⟨κ, inferInstance, ?_, rfl⟩) ?_
      · intro P_X hPX _ hW
        obtain ⟨hX, hmom⟩ := hmom_bound P_X hW
        have hcomp : P_X ⊗ₘ κ = P_X.prod (Measure.dirac 0) := Measure.compProd_const
        have hint : Integrable (fun z : V (Fin 1) × V (Fin 1) ↦ ‖z.1 - z.2‖ ^ 2)
            (P_X ⊗ₘ κ) := by
          rw [hcomp, integrable_prod_iff (by fun_prop)]
          refine ⟨.of_forall fun x ↦ integrable_dirac (by simp), ?_⟩
          simpa only [integral_dirac, sub_zero, norm_of_nonneg (sq_nonneg _), id_eq] using
            hX.norm.integrable_sq
        refine ⟨hint, ?_⟩
        rw [hcomp, integral_prod _ (by rwa [← hcomp])]
        simp only [integral_dirac, sub_zero]
        exact hmom.trans hcase
      · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun _ _ ↦ ?_
        rw [channelMutualInfo_const]
    · have hgt : D < (σ₀ + r) ^ 2 := not_le.mp hcase
      let smax : ℝ := (σ₀ + r) ^ 2; let α : ℝ := 1 - D / smax
      have hsmax_pos : 0 < smax := sq_pos_of_pos (by linarith)
      have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hsmax_pos).mpr hgt)
      let A : Matrix (Fin 1) (Fin 1) ℝ := α • 1
      let SZ : Matrix (Fin 1) (Fin 1) ℝ := (D * α) • 1
      have hSZ : SZ.PosDef := Matrix.PosDef.one.smul (mul_pos hD hα_pos)
      let κ := additiveChannelKernel A (multivariateGaussian (0 : V (Fin 1)) SZ)
      rw [scalarGaussianRDF_eq_of_le hD hgt.le]
      refine le_trans (sInf_le ⟨κ, inferInstance, ?_, rfl⟩) ?_
      · intro P_X hPX _ hW
        obtain ⟨hX, hmom⟩ := hmom_bound P_X hW
        have hcomp : P_X ⊗ₘ κ =
            additiveChannelJoint A P_X (multivariateGaussian (0 : V (Fin 1)) SZ) :=
          compProd_additiveChannelKernel_eq_additiveChannelJoint A P_X _
        have hmem_z : MemLp (fun z : V (Fin 1) × V (Fin 1) ↦ z.1 - z.2) 2 (P_X ⊗ₘ κ) := by
          rw [hcomp, additiveChannelJoint_def]
          have hfst_p : MemLp (Prod.fst : V (Fin 1) × V (Fin 1) → _) 2
              (P_X.prod (multivariateGaussian 0 SZ)) :=
            hX.comp_measurePreserving measurePreserving_fst
          have hsnd_p : MemLp (Prod.snd : V (Fin 1) × V (Fin 1) → _) 2
              (P_X.prod (multivariateGaussian 0 SZ)) :=
            IsGaussian.memLp_two_id.comp_measurePreserving measurePreserving_snd
          have h1 : MemLp (Prod.fst : V (Fin 1) × V (Fin 1) → _) 2
              ((P_X.prod (multivariateGaussian 0 SZ)).map
                fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2)) :=
            (memLp_map_measure_iff measurable_fst.aestronglyMeasurable (by fun_prop)).mpr hfst_p
          have h2 : MemLp (Prod.snd : V (Fin 1) × V (Fin 1) → _) 2
              ((P_X.prod (multivariateGaussian 0 SZ)).map
                fun p ↦ (p.1, A.toEuclideanLin p.1 + p.2)) :=
            (memLp_map_measure_iff measurable_snd.aestronglyMeasurable (by fun_prop)).mpr
              ((A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst_p).add hsnd_p)
          exact h1.sub h2
        have hint : Integrable (fun z : V (Fin 1) × V (Fin 1) ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) :=
          hmem_z.norm.integrable_sq
        refine ⟨hint, ?_⟩
        rw [hcomp, additiveChannelJoint_def, integral_map (by fun_prop) (by fun_prop)]
        have hpt_eq : ∀ p : V (Fin 1) × V (Fin 1),
            ‖p.1 - (A.toEuclideanLin p.1 + p.2)‖ ^ 2 =
              ‖(D / smax) • p.1 - p.2‖ ^ 2 := fun p ↦ by
          congr 2; ext i; simp [A, α, Matrix.toEuclideanLin]; ring
        simp_rw [hpt_eq]
        have hint_p : Integrable (fun p : V (Fin 1) × V (Fin 1) ↦ ‖(D / smax) • p.1 - p.2‖ ^ 2)
            (P_X.prod (multivariateGaussian 0 SZ)) := by
          rw [hcomp, additiveChannelJoint_def] at hint
          have h0 := (integrable_map_measure (by fun_prop : AEStronglyMeasurable
            (fun z : V (Fin 1) × V (Fin 1) ↦ ‖z.1 - z.2‖ ^ 2) _) (by fun_prop)).mp hint
          exact h0.congr (.of_forall fun p ↦ by simp [hpt_eq p])
        rw [integral_prod _ hint_p]
        have hinner_w : ∀ x : V (Fin 1),
            ∫ w, ‖(D / smax) • x - w‖ ^ 2 ∂(multivariateGaussian 0 SZ) =
              (D / smax) ^ 2 * ‖x‖ ^ 2 + D * α := fun x ↦ by
          have hrev : (fun w : V (Fin 1) ↦ ‖(D / smax) • x - w‖ ^ 2) =
              fun w ↦ ‖w - (D / smax) • x‖ ^ 2 := funext fun w ↦ by rw [norm_sub_rev]
          rw [hrev, TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
              IsGaussian.memLp_two_id ((D / smax) • x),
            integral_id_multivariateGaussian, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, covMatrix_multivariateGaussian 0 hSZ.posSemidef]
          dsimp [SZ]; simp [add_comm]
        simp_rw [hinner_w]
        have hint_x : Integrable (fun x : V (Fin 1) ↦ (D / smax) ^ 2 * ‖x‖ ^ 2) P_X :=
          (hX.norm.integrable_sq).const_mul _
        rw [integral_add hint_x (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        have hle1 : (D / smax) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂P_X + D * α ≤
            (D / smax) ^ 2 * smax + D * α := by gcongr
        have hid : (D / smax) ^ 2 * smax + D * α = D := by dsimp [α]; field_simp; ring
        linarith
      · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun _ hW ↦ ?_
        obtain ⟨hX, hmom⟩ := hmom_bound P_X hW
        have hSX : (TauCeti.covMatrix P_X).PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
        have hdc := additiveChannelMutualInfo_le_multivariateGaussian A hX hSZ
        change channelMutualInfo P_X κ ≤ _
        change channelMutualInfo P_X (additiveChannelKernel A (multivariateGaussian 0 SZ)) ≤
          _ at hdc
        refine hdc.trans ?_
        rw [additiveChannelMutualInfo_multivariateGaussian A 0 hSX hSZ]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos (posDef_mul_posSemidef_mul_transpose_add A hSX hSZ).det_pos
            hSZ.det_pos) ?_) (by positivity))
        have htr_SX : (TauCeti.covMatrix P_X).trace ≤ smax :=
          (trace_covMatrix_le_integral_norm_sq hX).trans hmom
        have hs_le : TauCeti.covMatrix P_X 0 0 ≤ smax := by simpa [Matrix.trace] using htr_SX
        have hdet_eq : (A * TauCeti.covMatrix P_X * Aᵀ + SZ).det / SZ.det =
            (α ^ 2 * TauCeti.covMatrix P_X 0 0 + D * α) / (D * α) := by simp [A, SZ]; ring
        rw [hdet_eq]
        have hDA : 0 < D * α := mul_pos hD hα_pos
        have hsub : smax - D ≠ 0 := sub_ne_zero.mpr hgt.ne'
        calc (α ^ 2 * TauCeti.covMatrix P_X 0 0 + D * α) / (D * α)
            ≤ (α ^ 2 * smax + D * α) / (D * α) := by gcongr
          _ = smax / D := by dsimp [α]; field_simp [hsub]; ring
  · rw [← dualCompoundRDF_fin_one_eq hσ₀ hε hr hD]
    exact dualCompoundRDF_le_primalCompoundRDF _ ε r D

end ScalarEquality

/-! ### 5. Equivalence with canonical `InformationTheory.RateDistortion.rateDistortion` -/

/-- For any probability measure $P_X$ on `EuclideanSpace ℝ ι` and distortion level $D \ge 0$,
`sourceRDF P_X D` coincides with the canonical rate-distortion function
`InformationTheory.RateDistortion.rateDistortion` under the squared Euclidean distortion
$(x, y) \mapsto \|x - y\|^2$. -/
theorem sourceRDF_eq_rateDistortion (P_X : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure P_X] {D : ℝ} (hD : 0 ≤ D) :
    sourceRDF P_X D =
      InformationTheory.RateDistortion.rateDistortion P_X (fun x y ↦ ‖x - y‖ ^ 2) D := by
  apply le_antisymm
  · rw [sourceRDF_eq_sInf_measure, InformationTheory.RateDistortion.rateDistortion_def]
    refine le_iInf fun ρ ↦ le_iInf fun _ ↦ le_iInf fun hfst ↦ le_iInf fun hdist ↦ ?_
    rw [InformationTheory.RateDistortion.expectedDistortion_def] at hdist
    have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
        ρ := by
      refine ⟨by fun_prop, (hasFiniteIntegral_iff_eNorm).mpr ?_⟩
      have hconv : (∫⁻ z, ‖‖z.1 - z.2‖ ^ 2‖ₑ ∂ρ) = ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂ρ :=
        lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
      rw [hconv]
      exact lt_of_le_of_lt hdist ENNReal.ofReal_lt_top
    have hdist' : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ ≤ D := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)] at hdist
      exact (ENNReal.ofReal_le_ofReal_iff hD).mp hdist
    exact sInf_le ⟨ρ, inferInstance, hfst, hint, hdist', rfl⟩
  · rw [sourceRDF_eq_sInf_measure]
    refine le_sInf ?_
    rintro v ⟨ρ, _, hfst, hint, hdist, rfl⟩
    refine InformationTheory.RateDistortion.rateDistortion_le_of_coupling ρ hfst ?_
    rw [InformationTheory.RateDistortion.expectedDistortion_def,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hdist

end Papers.arxiv_2405_06528

end
