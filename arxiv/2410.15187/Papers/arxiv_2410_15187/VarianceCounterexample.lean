module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.VarianceConvergence
public import Papers.arxiv_2410_15187.SimInnovations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexample for Missing `(2π)^{m-1} / m!` Prefactor (`arXiv:2410.15187v1`)

Defines the unscaled asymptotic covariance layer `asympCovLayerRaw` and variance `asympVarRaw`
literally matching `\eqref{eq:asymp-var}` (omitting the `(2π)^{m-1}/m!` combinatorial prefactor)
and proves `prop2_missing_factor_counterexample`: for standard Gaussian white noise `X_t ~ N(0, 1)`
(`k = 1`, `g ≡ 1`), `X` satisfies all standing assumptions of Proposition 2, `asympVar X P g = 8π²`,
`T * Var[Re M̂_g(f_1)] → 8π²`, yet `asympVarRaw X P g = 8π ≠ 8π²`, under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open TauCeti.Probability

section VarianceCounterexample

/-- Literal `\eqref{eq:asymp-var}` layer omitting the `(2π)^{m-1} / m!` prefactor. -/
noncomputable def asympCovLayerRaw {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) (m : ℕ) (hm : 1 ≤ m) : ℂ :=
  ∑ A ∈ validPartitionMatrices m (k₁ + 1),
  ∑ B ∈ validPartitionMatrices m (k₂ + 1),
    if hA : IsBinaryPartitionMatrix A then
      ∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
      ∂(torusMeasure (k₁ + 1 - m + k₂))
    else 0

theorem asympCovLayerRaw_def {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    asympCovLayerRaw X P g₁ g₂ m hm =
      ∑ A ∈ validPartitionMatrices m (k₁ + 1),
      ∑ B ∈ validPartitionMatrices m (k₂ + 1),
        if hA : IsBinaryPartitionMatrix A then
          ∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
          ∂(torusMeasure (k₁ + 1 - m + k₂))
        else 0 := rfl

/-- Literal `\eqref{eq:asymp-var}` asymptotic variance without the `(2π)^{m-1} / m!` prefactor. -/
noncomputable def asympVarRaw {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 (k + 1),
    if hm : 1 ≤ m then asympCovLayerRaw X P g g m hm else 0).re

theorem asympVarRaw_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : (Fin k → ℝ) → ℂ) :
    asympVarRaw X P g = (∑ m ∈ Finset.Icc 1 (k + 1),
      if hm : 1 ≤ m then asympCovLayerRaw X P g g m hm else 0).re := rfl

/-- Bi-infinite product standard Gaussian measure `⊗_{t ∈ ℤ} N(0, 1)` on `ℤ → ℝ`. -/
noncomputable def gaussianWhiteNoiseSeq : Measure (ℤ → ℝ) :=
  iidSeqMeasure (gaussianReal 0 1)

theorem gaussianWhiteNoiseSeq_def :
    gaussianWhiteNoiseSeq = iidSeqMeasure (gaussianReal 0 1) := rfl

/-- Standard Gaussian white-noise linear process `X_t = ∑ ψ_j ε_{t-j}` (`ψ = δ_0`). -/
noncomputable def gaussianWhiteNoise : ℤ → (ℤ → ℝ) → ℝ :=
  twoSidedLinearProcess rademacherFilter coordInnov

theorem gaussianWhiteNoise_def :
    gaussianWhiteNoise = twoSidedLinearProcess rademacherFilter coordInnov := rfl

private lemma isProbabilityMeasure_gaussianWhiteNoiseSeq :
    IsProbabilityMeasure gaussianWhiteNoiseSeq := by
  rw [gaussianWhiteNoiseSeq]; exact isProbabilityMeasure_iidSeqMeasure

private lemma memLp_coordInnov_gaussian (p : ℕ) :
    MemLp (coordInnov 0) (p : ℝ≥0∞) gaussianWhiteNoiseSeq := by
  have := isProbabilityMeasure_gaussianWhiteNoiseSeq
  exact (identDistrib_coordInnov_zero (μ := gaussianReal 0 1)).symm.memLp_snd
    (memLp_id_gaussianReal p)

private lemma diagCumulant_id_gaussianReal_one :
    diagCumulant 1 id (gaussianReal 0 1) = 0 := by
  rw [diagCumulant_one]; simp

private lemma diagCumulant_id_gaussianReal_two :
    diagCumulant 2 id (gaussianReal 0 1) = 1 := by
  rw [diagCumulant_two]
  simp only [id_eq, TauCeti.Probability.integral_sq_gaussianReal, integral_id_gaussianReal]
  norm_num

private lemma diagCumulant_id_gaussianReal_three :
    diagCumulant 3 id (gaussianReal 0 1) = 0 := by
  have h3 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  rw [diagCumulant_three_eq]
  simp only [id_eq, h3, integral_id_gaussianReal]; ring

private lemma diagCumulant_id_gaussianReal_four :
    diagCumulant 4 id (gaussianReal 0 1) = 0 := by
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [diagCumulant_four_of_integral_eq_zero (by simp : ∫ x, id x ∂gaussianReal 0 1 = 0)]
  simp only [id_eq, h4, TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma polyspectralDensity_gaussianWhiteNoise {k : ℕ} (θ : Fin k → ℝ) :
    polyspectralDensity gaussianWhiteNoise gaussianWhiteNoiseSeq θ =
      (diagCumulant (k + 1) id (gaussianReal 0 1) : ℂ) := by
  have : IsProbabilityMeasure (iidSeqMeasure (gaussianReal 0 1)) :=
    isProbabilityMeasure_iidSeqMeasure
  have hid := identDistrib_coordInnov_zero (μ := gaussianReal 0 1)
  have heq : diagCumulant (k + 1) (coordInnov 0) (iidSeqMeasure (gaussianReal 0 1)) =
      diagCumulant (k + 1) id (gaussianReal 0 1) := diagCumulant_eq_of_identDistrib hid (k + 1)
  have hmem : MemLp (coordInnov 0) ((k + 1 : ℕ) : ℝ≥0∞) (iidSeqMeasure (gaussianReal 0 1)) :=
    memLp_coordInnov_gaussian (k + 1)
  rw [gaussianWhiteNoise, gaussianWhiteNoiseSeq,
    polyspectralDensity_twoSidedLinearProcess isTwoSidedIID_coordInnov
      hmem summable_abs_rademacherFilter θ,
    heq]
  simp [filterTransferFun_rademacherFilter]

private lemma card_pairRowBlock_eq {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (j : Fin m) :
    (pairRowBlock A B j).card = (rowSupport A j).card + (rowSupport B j).card := by
  let e : rowSupport A j ⊕ rowSupport B j ≃ pairRowBlock A B j :=
    { toFun := Sum.elim (fun c ↦ ⟨Sum.inl c.1, inl_mem_pairRowBlock.mpr (mem_rowSupport.mp c.2)⟩)
        (fun d ↦ ⟨Sum.inr d.1, inr_mem_pairRowBlock.mpr (mem_rowSupport.mp d.2)⟩)
      invFun := fun x ↦ match x with
        | ⟨Sum.inl c, hx⟩ => Sum.inl ⟨c, mem_rowSupport.mpr (inl_mem_pairRowBlock.mp hx)⟩
        | ⟨Sum.inr d, hx⟩ => Sum.inr ⟨d, mem_rowSupport.mpr (inr_mem_pairRowBlock.mp hx)⟩
      left_inv := by rintro (⟨c, hc⟩ | ⟨d, hd⟩) <;> rfl
      right_inv := by rintro ⟨(c | d), hx⟩ <;> rfl }
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e.symm

private lemma blockPolyspectrumProd_gaussian_m1
    {A B : Matrix (Fin 1) (Fin 2) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (θ ω : Fin 1 → ℝ) :
    blockPolyspectrumProd gaussianWhiteNoise gaussianWhiteNoiseSeq A B θ ω = 0 := by
  have hcA : rowSupport A 0 = Finset.univ := by
    ext j; simp only [mem_rowSupport, Finset.mem_univ, iff_true]
    simpa using hA.2.2 j
  have hcB : rowSupport B 0 = Finset.univ := by
    ext j; simp only [mem_rowSupport, Finset.mem_univ, iff_true]
    simpa using hB.2.2 j
  have hcard : (pairRowBlock A B 0).card = 4 := by
    rw [card_pairRowBlock_eq, hcA, hcB, card_univ, Fintype.card_fin]
  rw [blockPolyspectrumProd_def]
  refine prod_eq_zero (mem_univ (0 : Fin 1)) ?_
  rw [polyspectralDensity_gaussianWhiteNoise]
  have h4 : (pairRowBlock A B 0).card - 1 + 1 = 4 := by rw [hcard]
  rw [h4, diagCumulant_id_gaussianReal_four, Complex.ofReal_zero]

private lemma rowSupport_card_eq_one_two_two {A : Matrix (Fin 2) (Fin 2) ℕ}
    (hA : IsBinaryPartitionMatrix A) (j : Fin 2) : (rowSupport A j).card = 1 := by
  have hs := sum_row_sum_eq hA
  simp_rw [← card_rowSupport hA] at hs
  rw [Fin.sum_univ_two] at hs
  have h0 := one_le_card.mpr (rowSupport_nonempty hA 0)
  have h1 := one_le_card.mpr (rowSupport_nonempty hA 1)
  fin_cases j
  · change (rowSupport A 0).card = 1; omega
  · change (rowSupport A 1).card = 1; omega

private lemma blockPolyspectrumProd_gaussian_m2
    {A B : Matrix (Fin 2) (Fin 2) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (θ ω : Fin 1 → ℝ) :
    blockPolyspectrumProd gaussianWhiteNoise gaussianWhiteNoiseSeq A B θ ω = 1 := by
  rw [blockPolyspectrumProd_def]
  refine prod_eq_one fun j _ ↦ ?_
  have hcard : (pairRowBlock A B j).card = 2 := by
    rw [card_pairRowBlock_eq, rowSupport_card_eq_one_two_two hA j,
      rowSupport_card_eq_one_two_two hB j]
  rw [polyspectralDensity_gaussianWhiteNoise]
  have h2 : (pairRowBlock A B j).card - 1 + 1 = 2 := by rw [hcard]
  rw [h2, diagCumulant_id_gaussianReal_two, Complex.ofReal_one]

private def permMat2 (σ : Equiv.Perm (Fin 2)) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

private lemma card_validPartitionMatrices_two_two :
    (validPartitionMatrices 2 2).card = 2 := by
  have hperm_mem (σ : Equiv.Perm (Fin 2)) : permMat2 σ ∈ validPartitionMatrices 2 2 := by
    rw [mem_validPartitionMatrices]
    refine ⟨fun i j ↦ by dsimp [permMat2]; split_ifs <;> simp,
      fun i ↦ ⟨σ i, by simp [permMat2]⟩, fun j ↦ ?_⟩
    simp only [permMat2, Matrix.of_apply, show ∀ i, (σ i = j ↔ i = σ.symm j) from fun i ↦
      (Equiv.eq_symm_apply σ).symm, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hperm_inj : Function.Injective permMat2 := fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ by
    have h1 := congrFun (congrFun h i) (σ₁ i)
    simp only [permMat2, Matrix.of_apply, ↓reduceIte] at h1
    exact (by_contra fun hne ↦ by simp [hne] at h1 : σ₂ i = σ₁ i).symm
  have hperm_surj : ∀ A ∈ validPartitionMatrices 2 2, ∃ σ, permMat2 σ = A := fun A hA ↦ by
    have hAb := mem_validPartitionMatrices.mp hA
    let e := Equiv.ofBijective (colOwner hAb)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨colOwner_surjective hAb, rfl⟩)
    refine ⟨e.symm, Matrix.ext fun i j ↦ ?_⟩
    have hij : e.symm i = j ↔ A i j = 1 := by
      rw [Equiv.symm_apply_eq]; exact eq_colOwner_iff hAb
    rcases hAb.1 i j with h0 | h1 <;> [simp [permMat2, hij, h0]; simp [permMat2, hij, h1]]
  have heq : validPartitionMatrices 2 2 = Finset.univ.image permMat2 := by
    ext A; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hA ↦ hperm_surj A hA, fun ⟨σ, hσ⟩ ↦ hσ ▸ hperm_mem σ⟩
  rw [heq, Finset.card_image_of_injective _ hperm_inj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  decide

private lemma asympCovLayerRaw_gaussian_one :
    asympCovLayerRaw gaussianWhiteNoise gaussianWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 1 le_rfl = 0 := by
  rw [asympCovLayerRaw_def]
  refine sum_eq_zero fun A hA ↦ sum_eq_zero fun B hB ↦ ?_
  have hAb := mem_validPartitionMatrices.mp hA
  have hBb := mem_validPartitionMatrices.mp hB
  simp only [hAb, ↓reduceDIte]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ ?_
  rw [blockPolyspectrumProd_gaussian_m1 hAb hBb, mul_zero]

private lemma asympCovLayerRaw_gaussian_two :
    asympCovLayerRaw gaussianWhiteNoise gaussianWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 2 (by omega) =
      (8 * Real.pi : ℂ) := by
  rw [asympCovLayerRaw_def]
  have hterm : ∀ A ∈ validPartitionMatrices 2 2, ∀ B ∈ validPartitionMatrices 2 2,
      (if hA : IsBinaryPartitionMatrix A then
        ∫ z in torusBox (1 + 1 - 2 + 1),
          (1 : ℂ) * conj (1 : ℂ) *
            blockPolyspectrumProd gaussianWhiteNoise gaussianWhiteNoiseSeq A B
              (constrainedTheta (by omega : 1 ≤ 2) hA B z) (constrainedOmega z)
        ∂(torusMeasure (1 + 1 - 2 + 1)) else 0) = (2 * Real.pi : ℂ) := by
    intro A hA B hB
    have hAb := mem_validPartitionMatrices.mp hA
    have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, ↓reduceDIte]
    have hcongr : ∫ z in torusBox (1 + 1 - 2 + 1),
          (1 : ℂ) * conj (1 : ℂ) *
            blockPolyspectrumProd gaussianWhiteNoise gaussianWhiteNoiseSeq A B
              (constrainedTheta (by omega : 1 ≤ 2) hAb B z) (constrainedOmega z)
          ∂(torusMeasure (1 + 1 - 2 + 1)) =
        ∫ _ in torusBox 1, (1 : ℂ) ∂(torusMeasure 1) := by
      refine setIntegral_congr_fun (measurableSet_torusBox 1) fun z _ ↦ ?_
      rw [blockPolyspectrumProd_gaussian_m2 hAb hBb]; simp
    rw [hcongr, setIntegral_const, Complex.real_smul, mul_one,
      torusMeasure_torusBox_real 1, pow_one]; push_cast; ring
  rw [Finset.sum_congr rfl fun A hA ↦ (Finset.sum_congr rfl fun B hB ↦ hterm A hA B hB),
    Finset.sum_congr rfl fun A hA ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, card_validPartitionMatrices_two_two],
    Finset.sum_const, nsmul_eq_mul, card_validPartitionMatrices_two_two]
  push_cast; ring

private lemma asympVarRaw_gaussian :
    asympVarRaw gaussianWhiteNoise gaussianWhiteNoiseSeq (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) =
      8 * Real.pi := by
  rw [asympVarRaw_def, show Finset.Icc 1 (1 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    dite_eq_left (by omega : 1 ≤ 1), dite_eq_left (by omega : 1 ≤ 2),
    asympCovLayerRaw_gaussian_one, asympCovLayerRaw_gaussian_two, zero_add]
  norm_cast

private lemma asympVar_gaussian :
    asympVar gaussianWhiteNoise gaussianWhiteNoiseSeq (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) =
      8 * Real.pi ^ 2 := by
  rw [asympVar_def, asympCov_def, show min (1 + 1) (1 + 1) = 2 by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    dite_eq_left (by omega : 1 ≤ 1), dite_eq_left (by omega : 1 ≤ 2),
    asympCovLayer_def, asympCovLayer_def]
  have h1 : asympCovLayerRaw gaussianWhiteNoise gaussianWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 1 le_rfl = 0 :=
    asympCovLayerRaw_gaussian_one
  have h2 : asympCovLayerRaw gaussianWhiteNoise gaussianWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) 2 (by omega) =
      (8 * Real.pi : ℂ) := asympCovLayerRaw_gaussian_two
  rw [asympCovLayerRaw_def] at h1 h2
  rw [h1, h2, mul_zero, zero_add]
  norm_num [Nat.factorial]; ring_nf

/-- **Proposition 2 / `\eqref{eq:asymp-var}` counterexample**:
For standard Gaussian white noise `X_t ~ N(0, 1)` (`k = 1`, `g ≡ 1`), `X` and `g` satisfy every
hypothesis of Proposition 2 (`IsZeroMean`, all-order `IsMomentStationaryUpTo`, all-order
`HasAssumptionA`, `IsHermitianWeight`, `IsBoundedOnTorus`, `IsAEContinuousOnTorus`,
`HasDiscretizationRate`), and `(T : ℝ) * Var[Re M̂_g(f_1)] → 8π²`, whereas the literal
`\eqref{eq:asymp-var}` formula without `(2π)^{m-1}/m!` equals `8π ≠ 8π²`. -/
theorem prop2_missing_factor_counterexample :
    let X := gaussianWhiteNoise
    let P := gaussianWhiteNoiseSeq
    let g : (Fin 1 → ℝ) → ℂ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
    IsZeroMean X P ∧
    (∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r X P) ∧
    (∀ r : ℕ, 2 ≤ r → HasAssumptionA r X P) ∧
    IsHermitianWeight g ∧
    IsBoundedOnTorus g ∧
    IsAEContinuousOnTorus g ∧
    HasDiscretizationRate g ∧
    asympVar X P g = 8 * Real.pi ^ 2 ∧
    asympVarRaw X P g = 8 * Real.pi ∧
    asympVar X P g ≠ asympVarRaw X P g ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P])
      atTop (𝓝 (asympVar X P g)) := by
  dsimp only
  have hP := isProbabilityMeasure_gaussianWhiteNoiseSeq
  have hPi : IsProbabilityMeasure (iidSeqMeasure (gaussianReal 0 1)) :=
    isProbabilityMeasure_iidSeqMeasure
  have hstat : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r gaussianWhiteNoise gaussianWhiteNoiseSeq :=
    fun r hr ↦ isMomentStationaryUpTo_twoSidedLinearProcess hr isTwoSidedIID_coordInnov
      (memLp_coordInnov_gaussian r) summable_abs_rademacherFilter
  have hzm : IsZeroMean gaussianWhiteNoise gaussianWhiteNoiseSeq := by
    refine IsZeroMean.of_isMomentStationaryUpTo le_rfl (hstat 1 le_rfl) ?_
    have hmem1 : MemLp (coordInnov 0) 1 (iidSeqMeasure (gaussianReal 0 1)) := by
      have hm := memLp_coordInnov_gaussian 1
      rw [gaussianWhiteNoiseSeq] at hm
      simpa using hm
    rw [gaussianWhiteNoise, gaussianWhiteNoiseSeq,
      integral_twoSidedLinearProcess isTwoSidedIID_coordInnov hmem1 summable_abs_rademacherFilter]
    have h0 : ∫ ω, coordInnov 0 ω ∂iidSeqMeasure (gaussianReal 0 1) = 0 := by
      have hid := identDistrib_coordInnov_zero (μ := gaussianReal 0 1)
      have hi := integral_map hid.aemeasurable_fst measurable_id.aestronglyMeasurable
      have hmap : (iidSeqMeasure (gaussianReal 0 1)).map (coordInnov 0) = gaussianReal 0 1 := by
        simpa [Measure.map_id] using hid.map_eq
      simpa [hmap] using hi.symm
    simp [h0]
  have hh : ∀ r : ℕ, 2 ≤ r → HasAssumptionA r gaussianWhiteNoise gaussianWhiteNoiseSeq := by
    intro r hr
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    rw [hasAssumptionA_succ_iff, gaussianWhiteNoiseSeq]
    exact hasCumulantFirstMoment_twoSidedLinearProcess isTwoSidedIID_coordInnov
      (memLp_coordInnov_gaussian (m + 1)) summable_rademacherFilter_int_abs
  have hg_reg := hasDiscretizationRate_of_lipschitz (k := 1)
    (g := fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) (B := 1) (L := 0) le_rfl
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  have hg_herm : IsHermitianWeight (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) := fun _ ↦ by simp
  have hvar_ne : asympVar gaussianWhiteNoise gaussianWhiteNoiseSeq
      (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) ≠
      asympVarRaw gaussianWhiteNoise gaussianWhiteNoiseSeq (fun _ : Fin 1 → ℝ ↦ (1 : ℂ)) := by
    rw [asympVar_gaussian, asympVarRaw_gaussian]
    nlinarith [Real.pi_gt_three]
  exact ⟨hP, hzm, hstat, hh, hg_herm, hg_reg.1, hg_reg.2.1, hg_reg.2.2,
    asympVar_gaussian, asympVarRaw_gaussian, hvar_ne,
    prop2_variance_tendsto (k := 1) le_rfl hzm (hstat 4 (by omega))
      (fun r hr₁ _ ↦ hh r hr₁) hg_herm hg_reg.1 hg_reg.2.1⟩

end VarianceCounterexample

end Papers.arxiv_2410_15187
