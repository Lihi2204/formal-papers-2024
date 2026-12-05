module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongze Cai, Hansheng Jiang, Xiaocheng Li,
   "Out-of-distribution Robust Optimization", arXiv:2410.14899v1,
   https://arxiv.org/abs/2410.14899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.arxiv_2410_14899.Defs

/-!
# Density Ratio Estimation via Probabilistic Classification and Kernel Mean Matching

Probabilistic classification odds-ratio identities for covariate shift and Reproducing Kernel
Hilbert Space (RKHS) cross-covariance, conditional embedding, and Kernel Mean Matching (KMM)
derivations for label shift.

## Main declarations

- `Papers.arxiv_2410_14899.oracleClassProb`,
  `Papers.arxiv_2410_14899.oracleClassProb_odds_eq_ratio`,
  `Papers.arxiv_2410_14899.equalPriorPool_posterior_eq`,
  `Papers.arxiv_2410_14899.classifierOddsEst`: equal-prior domain-classification Bayes posterior
  and density-ratio odds formula under covariate shift.
- `Papers.arxiv_2410_14899.rkhsFeature`,
  `Papers.arxiv_2410_14899.rkhsScalarKernel`,
  `Papers.arxiv_2410_14899.rkhsMeanEmbed`,
  `Papers.arxiv_2410_14899.IsCharacteristicRKHS`: RKHS feature map, reproducing properties, and
  kernel mean embedding on `Mathlib`'s `RKHS ℝ F Z ℝ` class.
- `Papers.arxiv_2410_14899.rkhsCrossCov`,
  `Papers.arxiv_2410_14899.inner_rkhsCrossCov`,
  `Papers.arxiv_2410_14899.rkhsCrossCov_adjoint_symm`: RKHS cross-covariance operator
  `A_{Z, C}`, exact covariance identity, and adjoint symmetry.
- `Papers.arxiv_2410_14899.rkhsCrossCov_diag_condExp_eq`,
  `Papers.arxiv_2410_14899.rkhsCondEmbed_apply_feature`,
  `Papers.arxiv_2410_14899.condEmbed_rkhsMeanEmbed_compProd`: conditional expectation operator
  identity `A_{C, C}[E[f(Z) | C = ·]] = A_{C, Z}[f]`, conditional embedding theorem
  `U_{Z|C}[ψ[c]] = μ_F[P_{z|c}]`, and marginal / label-shift invariance
  `U_{Z|C}[μ_G[Q_c]] = μ_F[Q_z]`.
- `Papers.arxiv_2410_14899.empMeanEmbed`,
  `Papers.arxiv_2410_14899.centeringMatrix`,
  `Papers.arxiv_2410_14899.empCrossCov_eq_centeringMatrix`,
  `Papers.arxiv_2410_14899.empCondEmbed_feature_interp`,
  `Papers.arxiv_2410_14899.empKMMLoss`: empirical RKHS estimators, centering-matrix identity,
  Gram-inverse feature interpolation, and empirical KMM squared-norm objective.

## Source correspondence

From `main.tex` (`arXiv:2410.14899v1`):
- Section 3.3 Covariate Shift (`main.tex:411-420`): `oracleClassProb`,
  `oracleClassProb_odds_eq_ratio`, `equalPriorPool_posterior_eq`, `classifierOddsEst`,
  `classifierOddsEst_oracle_eq_densityRatio`.
- Section 3.3 Label Shift & Appendix B.1 (`main.tex:422-426, 666-677`): `rkhsFeature`,
  `rkhsScalarKernel`, `inner_rkhsFeature`, `inner_rkhsFeature_self`, `rkhsMeanEmbed`,
  `inner_rkhsMeanEmbed`, `IsCharacteristicRKHS`.
- Appendix B.2 & Section 3.3 (`main.tex:427-434, 679-713`):
  `rkhsCrossCov`, `inner_rkhsCrossCov`, `rkhsCrossCov_adjoint_symm`,
  `rkhsCrossCov_diag_condExp_eq`, `rkhsCondEmbed`, `rkhsCondEmbed_apply_feature`,
  `condEmbed_rkhsMeanEmbed_compProd`.
- Appendix B.3 & Section 3.3 (`main.tex:436-441, 714-725`): `empMeanEmbed`, `kernelGramMatrix`,
  `centeringMatrix`, `empCrossCov`, `empCrossCov_eq_centeringMatrix`, `empCondEmbed`,
  `empCondEmbed_feature_interp`, `empKMMLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14899

open MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. Covariate-Shift Probabilistic Classification and Bayes Odds Identity -/

section CovariateShiftClassification

/-- Equal-prior Bayes posterior probability `π*(z) = q(z) / (q(z) + p(z))` that a covariate `z`
drawn from an equal-weight mixture of training density `p` (`L = 0`) and test density `q` (`L = 1`)
originates from the test distribution. -/
noncomputable def oracleClassProb {Z : Type*} (p q : Z → ℝ) (z : Z) : ℝ :=
  q z / (q z + p z)

lemma oracleClassProb_apply {Z : Type*} (p q : Z → ℝ) (z : Z) :
    oracleClassProb p q z = q z / (q z + p z) := by rfl

/-- Complementary posterior probability `1 - π*(z) = p(z) / (q(z) + p(z))` whenever `q(z) + p(z)`
is nonzero. -/
theorem one_sub_oracleClassProb {Z : Type*} {p q : Z → ℝ} {z : Z} (hsum : q z + p z ≠ 0) :
    1 - oracleClassProb p q z = p z / (q z + p z) := by
  rw [oracleClassProb_apply, sub_div' hsum]
  ring_nf

/-- Bounds `0 ≤ π*(z) < 1` when `p(z) > 0` and `q(z) ≥ 0`. -/
theorem oracleClassProb_mem_Ico {Z : Type*} {p q : Z → ℝ} {z : Z}
    (hp : 0 < p z) (hq : 0 ≤ q z) :
    oracleClassProb p q z ∈ Ico (0 : ℝ) 1 := by
  have hsum : 0 < q z + p z := by linarith
  rw [oracleClassProb_apply]
  exact ⟨div_nonneg hq hsum.le, (div_lt_one hsum).mpr (by linarith)⟩

/-- Exact Bayes odds-ratio identity `π*(z) / (1 - π*(z)) = q(z) / p(z)` for equal-prior domain
classification. -/
theorem oracleClassProb_odds_eq_ratio {Z : Type*} {p q : Z → ℝ} {z : Z}
    (hp : 0 < p z) (hq : 0 ≤ q z) :
    oracleClassProb p q z / (1 - oracleClassProb p q z) = q z / p z := by
  have hsum : q z + p z ≠ 0 := by linarith
  rw [one_sub_oracleClassProb hsum, oracleClassProb_apply,
    div_div_div_cancel_right₀ hsum]

/-- Measure-theoretic Bayes verification on `Bool × Z`: under the equal-prior joint distribution
`J = (1/2) • (δ_false ⊗ P_z) + (1/2) • (δ_true ⊗ Q_z)` with densities `p, q` w.r.t. `μ`, the mass
of `{true} ×ˢ B` equals `∫⁻ z in B, π*(z) · ((p(z) + q(z)) / 2) dμ`, confirming that `π*` is the
Radon-Nikodym conditional probability `ℙ(L = 1 | z)`. -/
theorem equalPriorPool_posterior_eq {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {p q : Z → ℝ} (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 ≤ q z)
    (hpm : Measurable p) (hqm : Measurable q)
    (hP_prob : IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (p z))))
    (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z ↦ ENNReal.ofReal (q z))))
    {B : Set Z} (hB : MeasurableSet B) :
    let Pz := μ.withDensity (fun z ↦ ENNReal.ofReal (p z))
    let Qz := μ.withDensity (fun z ↦ ENNReal.ofReal (q z))
    let J : Measure (Bool × Z) :=
      (ENNReal.ofReal (1 / 2) • ((Measure.dirac false).prod Pz)) +
        (ENNReal.ofReal (1 / 2) • ((Measure.dirac true).prod Qz))
    J ({true} ×ˢ B) =
      ∫⁻ z in B, ENNReal.ofReal (oracleClassProb p q z * ((p z + q z) / 2)) ∂μ := by
  intro Pz Qz J
  have : IsProbabilityMeasure Pz := hP_prob
  have : IsProbabilityMeasure Qz := hQ_prob
  have _ := hpm
  have _ := hqm
  have hFalse : (Measure.dirac false : Measure Bool) {true} = 0 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    simp
  have hTrue : (Measure.dirac true : Measure Bool) {true} = 1 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    simp
  have hApply : J ({true} ×ˢ B) =
      ENNReal.ofReal (1 / 2) * ((Measure.dirac false).prod Pz) ({true} ×ˢ B) +
        ENNReal.ofReal (1 / 2) * ((Measure.dirac true).prod Qz) ({true} ×ˢ B) := by rfl
  rw [hApply, Measure.prod_prod, Measure.prod_prod, hFalse, hTrue,
    zero_mul, mul_zero, zero_add, one_mul,
    withDensity_apply _ hB, ← lintegral_const_mul _ hqm.ennreal_ofReal]
  refine setLIntegral_congr_fun hB fun z _ ↦ ?_
  have hsum : 0 < q z + p z := add_pos_of_nonneg_of_pos (hq z) (hp z)
  rw [← ENNReal.ofReal_mul (by norm_num), oracleClassProb_apply]
  congr 1
  field_simp [hsum.ne']
  ring

/-- Plug-in odds-ratio density-ratio estimator `ŵ(c, z) = p̂(z) / (1 - p̂(z))` built from a learned
domain classifier `p̂ : Z → ℝ`. -/
noncomputable def classifierOddsEst {C Z : Type*} (pHat : Z → ℝ) (x : C × Z) : ℝ :=
  pHat x.2 / (1 - pHat x.2)

lemma classifierOddsEst_apply {C Z : Type*} (pHat : Z → ℝ) (x : C × Z) :
    classifierOddsEst pHat x = pHat x.2 / (1 - pHat x.2) := by rfl

/-- Under covariate shift `q(c, z) / p(c, z) = q_z(z) / p_z(z)`, plugging the oracle classifier
`π* = oracleClassProb p_z q_z` into `classifierOddsEst` recovers the exact joint density ratio. -/
theorem classifierOddsEst_oracle_eq_densityRatio {C Z : Type*}
    {pJoint qJoint : C × Z → ℝ} {pZ qZ : Z → ℝ}
    (hpZ : ∀ z, 0 < pZ z) (hqZ : ∀ z, 0 ≤ qZ z)
    (hShift : ∀ x : C × Z, densityRatio qJoint pJoint x = qZ x.2 / pZ x.2) :
    ∀ x : C × Z, classifierOddsEst (oracleClassProb pZ qZ) x = densityRatio qJoint pJoint x := by
  intro x
  rw [classifierOddsEst_apply, oracleClassProb_odds_eq_ratio (hpZ x.2) (hqZ x.2), hShift x]

/-- When a domain classifier `p̂` is uniformly bounded in `[ε, 1 - ε]` with `0 < ε < 1 / 2`, the
plug-in odds estimator `classifierOddsEst p̂` satisfies `IsUniformlyBoundedRatio` with positive
bounds `ε / (1 - ε)` and `(1 - ε) / ε`. -/
theorem isUniformlyBoundedRatio_classifierOddsEst {C Z : Type*} {pHat : Z → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hbdd : ∀ z, ε ≤ pHat z ∧ pHat z ≤ 1 - ε) :
    IsUniformlyBoundedRatio (ε / (1 - ε)) ((1 - ε) / ε) (classifierOddsEst (C := C) pHat) := by
  have h1ε : 0 < 1 - ε := by linarith
  refine isUniformlyBoundedRatio_iff.mpr ⟨div_pos hε0 h1ε, div_pos h1ε hε0, fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbdd x.2
  have hden_pos : 0 < 1 - pHat x.2 := by linarith
  rw [classifierOddsEst_apply]
  constructor
  · rw [div_le_div_iff₀ h1ε hden_pos]
    nlinarith
  · rw [div_le_div_iff₀ hden_pos hε0]
    nlinarith

end CovariateShiftClassification

/-! ### 2. RKHS Feature Maps, Reproducing Property, and Kernel Mean Embeddings -/

section RKHSEmbedding

/-- Feature map `φ[z] = κ(z, ·) ∈ F` of a real scalar-valued RKHS `(F, Z)`. -/
noncomputable def rkhsFeature (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] (z : Z) : F :=
  RKHS.kerFun F z 1

lemma rkhsFeature_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] (z : Z) :
    rkhsFeature F z = RKHS.kerFun F z 1 := by rfl

/-- Scalar reproducing kernel `κ(z, z') = (RKHS.kernel F z z') 1` of a real scalar-valued RKHS. -/
noncomputable def rkhsScalarKernel (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] (z z' : Z) : ℝ :=
  RKHS.kernel F z z' 1

lemma rkhsScalarKernel_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] (z z' : Z) :
    rkhsScalarKernel F z z' = RKHS.kernel F z z' 1 := by rfl

/-- Reproducing property `⟪f, φ[z]⟫_F = f(z)` for every `f ∈ F` and `z ∈ Z`. -/
@[simp]
theorem inner_rkhsFeature {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] (f : F) (z : Z) :
    ⟪f, rkhsFeature F z⟫_ℝ = f z := by
  simp [rkhsFeature_def]

/-- Left-hand reproducing property `⟪φ[z], f⟫_F = f(z)`. -/
@[simp]
theorem rkhsFeature_inner {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] (z : Z) (f : F) :
    ⟪rkhsFeature F z, f⟫_ℝ = f z := by
  rw [real_inner_comm, inner_rkhsFeature]

/-- Evaluation of the feature map `φ[z]` at `z'` equals `κ(z', z)`. -/
theorem rkhsFeature_apply {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] (z z' : Z) :
    rkhsFeature F z z' = rkhsScalarKernel F z' z := by
  rw [rkhsFeature_def, rkhsScalarKernel_def, RKHS.kerFun_apply]

/-- Symmetry `κ(z, z') = κ(z', z)` and feature inner-product identity
`⟪φ[z], φ[z']⟫_F = κ(z, z')`. -/
theorem rkhsScalarKernel_symm {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] (z z' : Z) :
    rkhsScalarKernel F z z' = rkhsScalarKernel F z' z := by
  have h1 : rkhsScalarKernel F z z' = ⟪rkhsFeature F z', rkhsFeature F z⟫_ℝ := by
    simp [rkhsScalarKernel_def, rkhsFeature_def]
  have h2 : rkhsScalarKernel F z' z = ⟪rkhsFeature F z, rkhsFeature F z'⟫_ℝ := by
    simp [rkhsScalarKernel_def, rkhsFeature_def]
  rw [h1, h2, real_inner_comm]

/-- Feature inner-product identity `⟪φ[z], φ[z']⟫_F = κ(z, z')`. -/
theorem inner_rkhsFeature_self {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] (z z' : Z) :
    ⟪rkhsFeature F z, rkhsFeature F z'⟫_ℝ = rkhsScalarKernel F z z' := by
  rw [inner_rkhsFeature, rkhsFeature_apply, rkhsScalarKernel_symm]

/-- Kernel mean embedding `μ_F[P_z] = ∫ z, φ[z] dP_z` mapping a measure on `Z` into `F`. -/
noncomputable def rkhsMeanEmbed (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] [MeasurableSpace Z] (μ : Measure Z) : F :=
  ∫ z, rkhsFeature F z ∂μ

lemma rkhsMeanEmbed_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Z : Type*} [RKHS ℝ F Z ℝ] [MeasurableSpace Z] (μ : Measure Z) :
    rkhsMeanEmbed F μ = ∫ z, rkhsFeature F z ∂μ := by rfl

/-- Integrability of the feature map `φ` under `μ` implies `μ`-integrability of `f ∘ g` whenever
`φ ∘ g` is `μ`-integrable, for every `f ∈ F`. -/
theorem integrable_eval_of_integrable_rkhsFeature {F Z Ω : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F Z ℝ] [MeasurableSpace Ω]
    {μ : Measure Ω} {ψ : Ω → Z} (hInt : Integrable (fun ω ↦ rkhsFeature F (ψ ω)) μ) (f : F) :
    Integrable (fun ω ↦ f (ψ ω)) μ := by
  have hEq : (fun ω ↦ f (ψ ω)) = fun ω ↦ (innerSL ℝ f) (rkhsFeature F (ψ ω)) := by
    ext ω
    simp [inner_rkhsFeature]
  rw [hEq]
  exact (innerSL ℝ f).integrable_comp hInt

/-- Reproducing expectation property `⟪f, μ_F[μ]⟫_F = ∫ z, f(z) dμ` whenever `φ` is Bochner
integrable under `μ`. -/
theorem inner_rkhsMeanEmbed {F Z : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [RKHS ℝ F Z ℝ] [MeasurableSpace Z] {μ : Measure Z}
    (hInt : Integrable (rkhsFeature F) μ) (f : F) :
    ⟪f, rkhsMeanEmbed F μ⟫_ℝ = ∫ z, f z ∂μ := by
  rw [rkhsMeanEmbed_def]
  have hComm := (innerSL ℝ f).integral_comp_comm hInt
  simpa [inner_rkhsFeature] using hComm.symm

/-- A real RKHS `(F, Z)` is characteristic if `rkhsMeanEmbed F` is injective on probability
measures for which `rkhsFeature F` is Bochner integrable. -/
def IsCharacteristicRKHS (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Z : Type*) [RKHS ℝ F Z ℝ] [MeasurableSpace Z] : Prop :=
  ∀ ⦃P₁ P₂ : Measure Z⦄, IsProbabilityMeasure P₁ → IsProbabilityMeasure P₂ →
    Integrable (rkhsFeature F) P₁ → Integrable (rkhsFeature F) P₂ →
    rkhsMeanEmbed F P₁ = rkhsMeanEmbed F P₂ → P₁ = P₂

lemma isCharacteristicRKHS_iff (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Z : Type*) [RKHS ℝ F Z ℝ] [MeasurableSpace Z] :
    IsCharacteristicRKHS F Z ↔
      ∀ ⦃P₁ P₂ : Measure Z⦄, IsProbabilityMeasure P₁ → IsProbabilityMeasure P₂ →
        Integrable (rkhsFeature F) P₁ → Integrable (rkhsFeature F) P₂ →
        rkhsMeanEmbed F P₁ = rkhsMeanEmbed F P₂ → P₁ = P₂ := by rfl

end RKHSEmbedding

/-! ### 3. Cross-Covariance Operator, Conditional Embedding, and Label-Shift Invariance -/

section CrossCovarianceAndKMM

/-- Action of the RKHS cross-covariance operator `A_{Z, C}[g] = E[g(C) φ[Z]] - E[g(C)] E[φ[Z]]`
associated with a joint distribution `P` on `Z × C`. -/
noncomputable def rkhsCrossCov (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (P : Measure (Z × C)) (g : G) : F :=
  (∫ p, g p.2 • rkhsFeature F p.1 ∂P) - (∫ p, g p.2 ∂P) • (∫ p, rkhsFeature F p.1 ∂P)

lemma rkhsCrossCov_def (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (P : Measure (Z × C)) (g : G) :
    rkhsCrossCov F G P g =
      (∫ p, g p.2 • rkhsFeature F p.1 ∂P) -
        (∫ p, g p.2 ∂P) • (∫ p, rkhsFeature F p.1 ∂P) := by rfl

/-- Exact covariance identity `⟪f, A_{Z, C}[g]⟫_F = E[f(Z) g(C)] - E[f(Z)] E[g(C)]` for all
`f ∈ F` and `g ∈ G`. -/
theorem inner_rkhsCrossCov {F G Z C : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    {P : Measure (Z × C)} {g : G}
    (hIntF : Integrable (fun p : Z × C ↦ rkhsFeature F p.1) P)
    (hIntSMul : Integrable (fun p : Z × C ↦ g p.2 • rkhsFeature F p.1) P)
    (f : F) :
    ⟪f, rkhsCrossCov F G P g⟫_ℝ =
      (∫ p, f p.1 * g p.2 ∂P) - (∫ p, f p.1 ∂P) * (∫ p, g p.2 ∂P) := by
  rw [rkhsCrossCov_def, inner_sub_right, real_inner_smul_right]
  have h1 := (innerSL ℝ f).integral_comp_comm hIntSMul
  have h2 := (innerSL ℝ f).integral_comp_comm hIntF
  have hTerm1 : ⟪f, ∫ p, g p.2 • rkhsFeature F p.1 ∂P⟫_ℝ = ∫ p, f p.1 * g p.2 ∂P := by
    change (innerSL ℝ f) (∫ p, g p.2 • rkhsFeature F p.1 ∂P) = _
    rw [← h1]
    exact integral_congr_ae (ae_of_all P fun p ↦ by simp [inner_rkhsFeature, mul_comm])
  have hTerm2 : ⟪f, ∫ p, rkhsFeature F p.1 ∂P⟫_ℝ = ∫ p, f p.1 ∂P := by
    simpa [inner_rkhsFeature] using h2.symm
  rw [hTerm1, hTerm2, mul_comm (∫ p, g p.2 ∂P)]

/-- Adjoint symmetry `⟪A_{C, Z}[f], g⟫_G = ⟪f, A_{Z, C}[g]⟫_F` between `rkhsCrossCov G F` on the
swapped joint distribution `P.map Prod.swap` and `rkhsCrossCov F G` on `P`. -/
theorem rkhsCrossCov_adjoint_symm {F G Z C : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    {P : Measure (Z × C)} {f : F} {g : G}
    (hIntF : Integrable (fun p : Z × C ↦ rkhsFeature F p.1) P)
    (hIntG : Integrable (fun q : C × Z ↦ rkhsFeature G q.1) (P.map Prod.swap))
    (hIntSMulF : Integrable (fun p : Z × C ↦ g p.2 • rkhsFeature F p.1) P)
    (hIntSMulG : Integrable (fun q : C × Z ↦ f q.2 • rkhsFeature G q.1) (P.map Prod.swap)) :
    ⟪rkhsCrossCov G F (P.map Prod.swap) f, g⟫_ℝ = ⟪f, rkhsCrossCov F G P g⟫_ℝ := by
  rw [real_inner_comm, inner_rkhsCrossCov hIntG hIntSMulG g, inner_rkhsCrossCov hIntF hIntSMulF f]
  have hSwapEmb : MeasurableEmbedding (Prod.swap : Z × C → C × Z) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [hSwapEmb.integral_map, hSwapEmb.integral_map, hSwapEmb.integral_map]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hComm : (∫ x, g x.2 * f x.1 ∂P) = ∫ x, f x.1 * g x.2 ∂P :=
    integral_congr_ae (ae_of_all P fun x ↦ mul_comm _ _)
  rw [hComm, mul_comm (∫ x, g x.2 ∂P)]

/-- Self-adjointness `⟪g₁, A_{C, C}[g₂]⟫_G = ⟪A_{C, C}[g₁], g₂⟫_G` of the marginal auto-covariance
operator `A_{C, C}` defined on the diagonal law `P_c.map (fun c ↦ (c, c))`. -/
theorem rkhsCrossCov_diag_selfAdjoint {G C : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ G C ℝ] [MeasurableSpace C] {Pc : Measure C} {g₁ g₂ : G}
    (hIntG : Integrable (fun q : C × C ↦ rkhsFeature G q.1) (Pc.map fun c ↦ (c, c)))
    (hInt1 : Integrable (fun q : C × C ↦ g₁ q.2 • rkhsFeature G q.1) (Pc.map fun c ↦ (c, c)))
    (hInt2 : Integrable (fun q : C × C ↦ g₂ q.2 • rkhsFeature G q.1) (Pc.map fun c ↦ (c, c))) :
    ⟪g₁, rkhsCrossCov G G (Pc.map fun c ↦ (c, c)) g₂⟫_ℝ =
      ⟪rkhsCrossCov G G (Pc.map fun c ↦ (c, c)) g₁, g₂⟫_ℝ := by
  have hSwapDiag : (Pc.map fun c ↦ (c, c)).map Prod.swap = Pc.map fun c ↦ (c, c) := by
    have hmDiag : Measurable (fun c : C ↦ (c, c)) := measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_swap hmDiag]
    rfl
  simpa [hSwapDiag] using
    (rkhsCrossCov_adjoint_symm (P := Pc.map fun c ↦ (c, c))
      hIntG (hSwapDiag.symm ▸ hIntG) hInt2 (hSwapDiag.symm ▸ hInt1)).symm

/-- Conditional expectation operator identity `A_{C, C}[m_f] = A_{C, Z}[f]`: when the joint law of
`(C, Z)` is `Pc ⊗ₘ κ` for a Markov kernel `κ : Kernel C Z` and `m_f ∈ G` represents the conditional
expectation `c ↦ ∫ z, f z ∂(κ c)`, the diagonal auto-covariance of `m_f` equals the cross-covariance
of `f`. -/
theorem rkhsCrossCov_diag_condExp_eq {F G Z C : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (Pc : Measure C) [SFinite Pc] (κ : Kernel C Z) [IsMarkovKernel κ]
    {f : F} {mf : G} (hmf : ∀ c, mf c = ∫ z, f z ∂(κ c))
    (hIntG_diag : Integrable (fun q : C × C ↦ rkhsFeature G q.1) (Pc.map fun c ↦ (c, c)))
    (hIntMF_diag : Integrable (fun q : C × C ↦ mf q.2 • rkhsFeature G q.1)
      (Pc.map fun c ↦ (c, c)))
    (hIntG_cz : Integrable (fun q : C × Z ↦ rkhsFeature G q.1) (Pc ⊗ₘ κ))
    (hIntF_cz : Integrable (fun q : C × Z ↦ f q.2 • rkhsFeature G q.1) (Pc ⊗ₘ κ))
    (hIntF_scalar : Integrable (fun q : C × Z ↦ f q.2) (Pc ⊗ₘ κ))
    (hIntGF_prod : ∀ g : G, Integrable (fun q : C × Z ↦ g q.1 * f q.2) (Pc ⊗ₘ κ)) :
    rkhsCrossCov G G (Pc.map fun c ↦ (c, c)) mf = rkhsCrossCov G F (Pc ⊗ₘ κ) f := by
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [inner_rkhsCrossCov hIntG_diag hIntMF_diag g, inner_rkhsCrossCov hIntG_cz hIntF_cz g]
  have hmDiag : Measurable (fun c : C ↦ (c, c)) := measurable_id.prodMk measurable_id
  have hgDiag := integrable_eval_of_integrable_rkhsFeature hIntG_diag g
  have hmfDiag1 := integrable_eval_of_integrable_rkhsFeature hIntG_diag mf
  have hmfSwap : (∫ q : C × C, mf q.2 ∂(Pc.map fun c ↦ (c, c))) =
      ∫ q : C × C, mf q.1 ∂(Pc.map fun c ↦ (c, c)) := by
    have hSwapDiag : (Pc.map fun c ↦ (c, c)) = (Pc.map fun c ↦ (c, c)).map Prod.swap := by
      rw [Measure.map_map measurable_swap hmDiag]
      rfl
    conv_lhs => rw [hSwapDiag]
    exact MeasurableEquiv.prodComm.measurableEmbedding.integral_map (fun q : C × C ↦ mf q.2)
  have hgmf_int : Integrable (fun q : C × C ↦ g q.1 * mf q.2) (Pc.map fun c ↦ (c, c)) := by
    have hEq : (fun q : C × C ↦ g q.1 * mf q.2) =
        fun q : C × C ↦ (innerSL ℝ g) (mf q.2 • rkhsFeature G q.1) := by
      ext q
      simp [inner_rkhsFeature, mul_comm]
    rw [hEq]
    exact (innerSL ℝ g).integrable_comp hIntMF_diag
  rw [hmfSwap,
    integral_map hmDiag.aemeasurable hgmf_int.aestronglyMeasurable,
    integral_map hmDiag.aemeasurable hgDiag.aestronglyMeasurable,
    integral_map hmDiag.aemeasurable hmfDiag1.aestronglyMeasurable,
    Measure.integral_compProd (hIntGF_prod g),
    Measure.integral_compProd (integrable_eval_of_integrable_rkhsFeature hIntG_cz g),
    Measure.integral_compProd hIntF_scalar]
  have hTerm1 : (∫ c, g c * mf c ∂Pc) = ∫ c, ∫ z, g c * f z ∂(κ c) ∂Pc := by
    refine integral_congr_ae (ae_of_all Pc fun c ↦ ?_)
    dsimp only
    rw [integral_const_mul, hmf c]
  have hTerm2 : (∫ c, g c ∂Pc) = ∫ c, ∫ _ : Z, g c ∂(κ c) ∂Pc := by
    refine integral_congr_ae (ae_of_all Pc fun c ↦ ?_)
    simp
  have hTerm3 : (∫ c, mf c ∂Pc) = ∫ c, ∫ z, f z ∂(κ c) ∂Pc :=
    integral_congr_ae (ae_of_all Pc fun c ↦ hmf c)
  rw [hTerm1, hTerm2, hTerm3]

/-- Conditional embedding operator `U_{Z|C} = A_{Z, C} ∘ A_{C, C}^{-1}` defined from a joint law
`P : Measure (Z × C)` and an inverse map `accInv : G → G` for `A_{C, C}`. -/
noncomputable def rkhsCondEmbed (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (P : Measure (Z × C)) (accInv : G → G) (g : G) : F :=
  rkhsCrossCov F G P (accInv g)

lemma rkhsCondEmbed_def (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (P : Measure (Z × C)) (accInv : G → G) (g : G) :
    rkhsCondEmbed F G P accInv g = rkhsCrossCov F G P (accInv g) := by rfl

/-- Conditional embedding theorem `U_{Z|C}[ψ[c]] = μ_F[P_{z|c}]`: when the joint law of `(Z, C)` is
`P = (Pc ⊗ₘ κ).map Prod.swap`, `accInv` is a right inverse of `A_{C, C}`, and conditional
expectations `c' ↦ ∫ z, f z ∂(κ c')` lie in `G` with the required Bochner integrability, `U_{Z|C}`
maps every feature vector `ψ[c]` to the kernel mean embedding of the conditional law `κ c`. -/
theorem rkhsCondEmbed_apply_feature {F G Z C : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (Pc : Measure C) [SFinite Pc] (κ : Kernel C Z) [IsMarkovKernel κ]
    (accInv : G → G)
    (hRightInv : ∀ h : G,
      rkhsCrossCov G G (Pc.map fun c ↦ (c, c)) (accInv h) = h)
    (c : C)
    (hIntKc : Integrable (rkhsFeature F) (κ c))
    (hIntF : Integrable (fun p : Z × C ↦ rkhsFeature F p.1) ((Pc ⊗ₘ κ).map Prod.swap))
    (hIntG_cz : Integrable (fun q : C × Z ↦ rkhsFeature G q.1) (Pc ⊗ₘ κ))
    (hIntG_diag : Integrable (fun q : C × C ↦ rkhsFeature G q.1) (Pc.map fun c' ↦ (c', c')))
    (hIntAcc_P : Integrable
      (fun p : Z × C ↦ (accInv (rkhsFeature G c)) p.2 • rkhsFeature F p.1)
      ((Pc ⊗ₘ κ).map Prod.swap))
    (hIntAcc_diag : Integrable
      (fun q : C × C ↦ (accInv (rkhsFeature G c)) q.2 • rkhsFeature G q.1)
      (Pc.map fun c' ↦ (c', c')))
    (hCondInG : ∀ f : F, ∃ mf : G, (∀ c', mf c' = ∫ z, f z ∂(κ c')) ∧
      Integrable (fun q : C × C ↦ mf q.2 • rkhsFeature G q.1) (Pc.map fun c' ↦ (c', c')) ∧
      Integrable (fun q : C × Z ↦ f q.2 • rkhsFeature G q.1) (Pc ⊗ₘ κ) ∧
      Integrable (fun q : C × Z ↦ f q.2) (Pc ⊗ₘ κ) ∧
      (∀ g : G, Integrable (fun q : C × Z ↦ g q.1 * f q.2) (Pc ⊗ₘ κ))) :
    rkhsCondEmbed F G ((Pc ⊗ₘ κ).map Prod.swap) accInv (rkhsFeature G c) =
      rkhsMeanEmbed F (κ c) := by
  let P : Measure (Z × C) := (Pc ⊗ₘ κ).map Prod.swap
  have hSwapP : P.map Prod.swap = Pc ⊗ₘ κ := by
    dsimp only [P]
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  refine ext_inner_left ℝ fun f ↦ ?_
  obtain ⟨mf, hmf, hIntMF_diag, hIntF_cz, hIntF_scalar, hIntGF_prod⟩ := hCondInG f
  rw [rkhsCondEmbed_def]
  have hAdj := rkhsCrossCov_adjoint_symm (P := P) (f := f) (g := accInv (rkhsFeature G c))
    hIntF (hSwapP.symm ▸ hIntG_cz) hIntAcc_P (hSwapP.symm ▸ hIntF_cz)
  rw [hSwapP] at hAdj
  rw [← hAdj,
    ← rkhsCrossCov_diag_condExp_eq Pc κ hmf hIntG_diag hIntMF_diag hIntG_cz hIntF_cz
      hIntF_scalar hIntGF_prod,
    ← rkhsCrossCov_diag_selfAdjoint hIntG_diag hIntMF_diag hIntAcc_diag,
    hRightInv (rkhsFeature G c), inner_rkhsFeature, hmf c,
    ← inner_rkhsMeanEmbed hIntKc f]

/-- Marginal and label-shift conditional embedding identity `U_{Z|C}[μ_G[Qc]] = μ_F[Qz]`: if a
continuous linear operator `U : G →L[ℝ] F` maps `ψ[c]` to `μ_F[κ c]` for every `c ∈ C`, then for
any marginal measure `Qc` on `C` (including both the training marginal `Pc` and any label-shifted
test marginal `Qc`), `U (μ_G[Qc])` equals the kernel mean embedding of the induced covariate
marginal `Qz = (Qc ⊗ₘ κ).map Prod.snd`. -/
theorem condEmbed_rkhsMeanEmbed_compProd {F G Z C : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] [MeasurableSpace Z] [MeasurableSpace C]
    (U : G →L[ℝ] F) (Qc : Measure C) [SFinite Qc] (κ : Kernel C Z) [IsSFiniteKernel κ]
    (hCond : ∀ c : C, U (rkhsFeature G c) = rkhsMeanEmbed F (κ c))
    (hIntG : Integrable (rkhsFeature G) Qc)
    (hIntF_joint : Integrable (fun q : C × Z ↦ rkhsFeature F q.2) (Qc ⊗ₘ κ))
    (hmF_snd : AEStronglyMeasurable (rkhsFeature F) ((Qc ⊗ₘ κ).map Prod.snd)) :
    U (rkhsMeanEmbed G Qc) = rkhsMeanEmbed F ((Qc ⊗ₘ κ).map Prod.snd) := by
  rw [rkhsMeanEmbed_def, ← U.integral_comp_comm hIntG]
  simp_rw [hCond, rkhsMeanEmbed_def]
  rw [← Measure.integral_compProd hIntF_joint,
    ← integral_map measurable_snd.aemeasurable hmF_snd]

end CrossCovarianceAndKMM

/-! ### 4. Empirical RKHS Estimators, Centering Matrix, and KMM Objective -/

section EmpiricalEstimators

/-- Empirical kernel mean embedding `(1 / N) ∑_{i=1}^N φ[x_i]` on a finite sample `Fin N → X`. -/
noncomputable def empMeanEmbed (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {X : Type*} [RKHS ℝ F X ℝ] {N : ℕ} (sample : Fin N → X) : F :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, rkhsFeature F (sample i)

lemma empMeanEmbed_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {X : Type*} [RKHS ℝ F X ℝ] {N : ℕ} (sample : Fin N → X) :
    empMeanEmbed F sample = ((N : ℝ)⁻¹) • ∑ i : Fin N, rkhsFeature F (sample i) := by rfl

/-- Empirical kernel Gram matrix `K_{i, j} = κ(x_i, x_j)` on a sample `Fin N → X`. -/
noncomputable def kernelGramMatrix (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {X : Type*} [RKHS ℝ F X ℝ] {N : ℕ}
    (sample : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ rkhsScalarKernel F (sample i) (sample j)

lemma kernelGramMatrix_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {X : Type*} [RKHS ℝ F X ℝ] {N : ℕ}
    (sample : Fin N → X) (i j : Fin N) :
    kernelGramMatrix F sample i j = rkhsScalarKernel F (sample i) (sample j) := by rfl

/-- Positive semidefiniteness of the empirical kernel Gram matrix `kernelGramMatrix F sample`. -/
theorem posSemidef_kernelGramMatrix (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {X : Type*} [RKHS ℝ F X ℝ] {N : ℕ} (sample : Fin N → X) :
    (kernelGramMatrix F sample).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [kernelGramMatrix_apply, rkhsScalarKernel_symm]
  · have hEq : star v ⬝ᵥ kernelGramMatrix F sample *ᵥ v =
        ‖∑ i : Fin N, v i • rkhsFeature F (sample i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsFeature_self]
      ring
    rw [hEq]
    exact sq_nonneg _

/-- Sample centering matrix `I_N - (1 / N) 1 1^⊤ ∈ ℝ^{N × N}`. -/
noncomputable def centeringMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - ((N : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

lemma centeringMatrix_def (N : ℕ) :
    centeringMatrix N = 1 - ((N : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

/-- Action `(centeringMatrix N *ᵥ v)_i = v_i - (1 / N) ∑_j v_j` of the centering matrix. -/
theorem centeringMatrix_mulVec_apply {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    (centeringMatrix N *ᵥ v) i = v i - ((N : ℝ)⁻¹) * ∑ j : Fin N, v j := by
  rw [centeringMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Idempotence `centeringMatrix N * centeringMatrix N = centeringMatrix N` for `0 < N`. -/
theorem centeringMatrix_mul_self {N : ℕ} (hN : 0 < N) :
    centeringMatrix N * centeringMatrix N = centeringMatrix N := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (N : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  rw [centeringMatrix_def]
  change (1 - (N : ℝ)⁻¹ • J) * (1 - (N : ℝ)⁻¹ • J) = 1 - (N : ℝ)⁻¹ • J
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_smul_comm, hJJ, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hNR]
  ring

/-- Empirical cross-covariance operator
`Â_{Z, C}[g] = (1 / N) ∑_{i=1}^N (g(c_i) - ĝ) • (φ[z_i] - μ̂_F)`. -/
noncomputable def empCrossCov (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ}
    (zSample : Fin N → Z) (cSample : Fin N → C) (g : G) : F :=
  let gMean : ℝ := ((N : ℝ)⁻¹) * ∑ j : Fin N, g (cSample j)
  ((N : ℝ)⁻¹) • ∑ i : Fin N,
    (g (cSample i) - gMean) • (rkhsFeature F (zSample i) - empMeanEmbed F zSample)

lemma empCrossCov_def (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ}
    (zSample : Fin N → Z) (cSample : Fin N → C) (g : G) :
    empCrossCov F G zSample cSample g =
      ((N : ℝ)⁻¹) • ∑ i : Fin N,
        (g (cSample i) - ((N : ℝ)⁻¹) * ∑ j : Fin N, g (cSample j)) •
          (rkhsFeature F (zSample i) - empMeanEmbed F zSample) := by rfl

/-- Algebraic centering-matrix identity `(1 / N) (Φ - μ̂_F 1^⊤)(Ψ - μ̂_G 1^⊤)^⊤ =
(1 / N) Φ (I - (1 / N) 1 1^⊤) Ψ^⊤` applied to any `g ∈ G` for `0 < N`. -/
theorem empCrossCov_eq_centeringMatrix (F G : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ} (hN : 0 < N)
    (zSample : Fin N → Z) (cSample : Fin N → C) (g : G) :
    empCrossCov F G zSample cSample g =
      ((N : ℝ)⁻¹) • ∑ i : Fin N,
        ((centeringMatrix N *ᵥ fun j ↦ g (cSample j)) i) • rkhsFeature F (zSample i) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empCrossCov_def]
  congr 1
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hZeroSum : ∑ i : Fin N,
      (g (cSample i) - ((N : ℝ)⁻¹) * ∑ j : Fin N, g (cSample j)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNR, one_mul, sub_self]
  rw [hZeroSum, zero_smul, sub_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centeringMatrix_mulVec_apply]

/-- Empirical conditional embedding operator `Û_{Z|C}[g] = Φ H^{-1} Ψ^⊤[g]` parameterized by an
inverse (or regularized inverse) matrix `Hinv` of the cost Gram matrix `H`. -/
noncomputable def empCondEmbed (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ}
    (zSample : Fin N → Z) (cSample : Fin N → C) (Hinv : Matrix (Fin N) (Fin N) ℝ) (g : G) : F :=
  ∑ i : Fin N, ((Hinv *ᵥ fun j ↦ ⟪rkhsFeature G (cSample j), g⟫_ℝ) i) •
    rkhsFeature F (zSample i)

lemma empCondEmbed_def (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ}
    (zSample : Fin N → Z) (cSample : Fin N → C) (Hinv : Matrix (Fin N) (Fin N) ℝ) (g : G) :
    empCondEmbed F G zSample cSample Hinv g =
      ∑ i : Fin N, ((Hinv *ᵥ fun j ↦ ⟪rkhsFeature G (cSample j), g⟫_ℝ) i) •
        rkhsFeature F (zSample i) := by rfl

/-- Exact feature interpolation `Û_{Z|C}[ψ[c_k]] = φ[z_k]` when `Hinv` is a left inverse of the
cost Gram matrix `H = kernelGramMatrix G cSample`. -/
theorem empCondEmbed_feature_interp {F G Z C : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N : ℕ}
    (zSample : Fin N → Z) (cSample : Fin N → C) {Hinv : Matrix (Fin N) (Fin N) ℝ}
    (hInv : Hinv * kernelGramMatrix G cSample = 1) (k : Fin N) :
    empCondEmbed F G zSample cSample Hinv (rkhsFeature G (cSample k)) =
      rkhsFeature F (zSample k) := by
  rw [empCondEmbed_def]
  have hCol : (fun j : Fin N ↦ ⟪rkhsFeature G (cSample j), rkhsFeature G (cSample k)⟫_ℝ) =
      fun j : Fin N ↦ kernelGramMatrix G cSample j k := by
    ext j
    rw [inner_rkhsFeature_self, kernelGramMatrix_apply]
  have hMul : ∀ i : Fin N,
      (Hinv *ᵥ fun j ↦ kernelGramMatrix G cSample j k) i = (1 : Matrix (Fin N) (Fin N) ℝ) i k := by
    intro i
    rw [← hInv, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [hCol, hMul, Matrix.one_apply]
  simp

/-- Empirical Kernel Mean Matching (KMM) squared-norm objective
`‖Û_{Z|C}((1 / N) ∑_{i=1}^N w(c_i, z_i) ψ[c_i]) - (1 / M) ∑_{j=1}^M φ[z'_j]‖_F^2` for estimating
the density ratio `w` under label shift. -/
noncomputable def empKMMLoss (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N M : ℕ}
    (Uhat : G → F) (zcTrain : Fin N → C × Z) (zTest : Fin M → Z) (w : C × Z → ℝ) : ℝ :=
  ‖Uhat (((N : ℝ)⁻¹) • ∑ i : Fin N, w (zcTrain i) • rkhsFeature G (zcTrain i).1) -
      empMeanEmbed F zTest‖ ^ 2

lemma empKMMLoss_def (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z C : Type*} [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N M : ℕ}
    (Uhat : G → F) (zcTrain : Fin N → C × Z) (zTest : Fin M → Z) (w : C × Z → ℝ) :
    empKMMLoss F G Uhat zcTrain zTest w =
      ‖Uhat (((N : ℝ)⁻¹) • ∑ i : Fin N, w (zcTrain i) • rkhsFeature G (zcTrain i).1) -
          empMeanEmbed F zTest‖ ^ 2 := by rfl

/-- Nonnegativity of `empKMMLoss` and exact characterization of zero KMM loss. -/
theorem empKMMLoss_nonneg_and_eq_zero_iff {F G Z C : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ F Z ℝ] [RKHS ℝ G C ℝ] {N M : ℕ}
    (Uhat : G → F) (zcTrain : Fin N → C × Z) (zTest : Fin M → Z) (w : C × Z → ℝ) :
    0 ≤ empKMMLoss F G Uhat zcTrain zTest w ∧
      (empKMMLoss F G Uhat zcTrain zTest w = 0 ↔
        Uhat (((N : ℝ)⁻¹) • ∑ i : Fin N, w (zcTrain i) • rkhsFeature G (zcTrain i).1) =
          empMeanEmbed F zTest) := by
  rw [empKMMLoss_def]
  refine ⟨sq_nonneg _, ?_⟩
  rw [sq_eq_zero_iff, norm_sub_eq_zero_iff]

end EmpiricalEstimators

end Papers.arxiv_2410_14899
