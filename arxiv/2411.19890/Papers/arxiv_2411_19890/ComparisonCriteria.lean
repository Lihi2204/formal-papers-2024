module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Defs
public import PaperLib.InformationTheory.QuantumChannel.BkmMetric
public import PaperLib.InformationTheory.QuantumChannel.DataProcessing

import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum

/-!
# BKM Metric and CP-Order Comparison Criteria (`arXiv:2411.19890v3`, Section 4.1–4.2)

Formalization of the relative comparison criteria between quantum channels from Section 4.1–4.2
of `arXiv:2411.19890v3`:
- `relativeEntropy_comparison_iff_bkmMetric`, `relativeEntropy_twoSided_iff_bkmMetric`:
  equivalence between two-channel relative entropy comparison and BKM metric comparison on
  traceless Hermitian tangent directions (`Final.tex:479-510`, Lemma 4.1).
- `le_relExpansionCoeff_of_bkmMetric`, `le_relExpansionCoeff_iff_bkmMetric`,
  `relContractionCoeff_le_of_bkmMetric`, `relContractionCoeff_le_iff_bkmMetric`: bridges from BKM
  metric bounds to `relExpansionCoeff` and `relContractionCoeff`.
- `bkmMetric_le_of_le_smul`, `inv_mul_bkmMetric_le_of_le_smul`: Loewner comparison for the BKM
  metric (`Final.tex:515-521`, Lemma 4.2, citing [GR22, Lemma 2.1]).
- `cpLE_twoSided_iff_choiMatrix_le`: CP-order equivalence with Choi-matrix ordering
  (`Final.tex:527-532`).
- `pauliZ`, `pauliZChannel`, `pauliZChannel_inner_eq`, `pauliZChannel_inner_neg`,
  `exists_isCompletelyPositive_not_hsPosSemidef`: counterexample showing complete positivity does
  not imply Hilbert-Schmidt positive semidefiniteness (`Final.tex:563-566`).
- `bkmMetric_comparison_dephasing`: BKM metric lower bound for convex mixtures with a degradable
  component (`Final.tex:570-607`, Lemma 4.3).

## Source correspondence

- `Final.tex:479-510`: `relativeEntropy_comparison_iff_bkmMetric`,
  `relativeEntropy_twoSided_iff_bkmMetric`.
- `Final.tex:515-521`: `bkmMetric_le_of_le_smul`,
  `inv_mul_bkmMetric_le_of_le_smul`.
- `Final.tex:527-532`: `cpLE_twoSided_iff_choiMatrix_le`.
- `Final.tex:563-566`: `pauliZ`, `pauliZChannel`, `pauliZChannel_inner_eq`,
  `pauliZChannel_inner_neg`, `exists_isCompletelyPositive_not_hsPosSemidef`.
- `Final.tex:570-607`: `bkmMetric_comparison_dephasing`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Section 4.1: Equivalence of Relative Entropy and BKM Metric Comparisons -/

section BKMComparison

private lemma isDensityMatrix_pos_eigenvalues_nonempty {m : Type*} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) :
    (Finset.univ.filter fun i ↦ 0 < hσ.isHermitian.eigenvalues i).Nonempty := by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have h0 (i : m) : hσ.isHermitian.eigenvalues i = 0 := by
    have hni : i ∉ Finset.univ.filter (fun j ↦ 0 < hσ.isHermitian.eigenvalues j) :=
      hS ▸ Finset.notMem_empty i
    exact le_antisymm (not_lt.mp (by simpa using hni)) (hσ.eigenvalues_nonneg i)
  have htr : ∑ j : m, hσ.isHermitian.eigenvalues j = 1 := by
    simpa [hσ.trace] using congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues.symm
  simp [h0] at htr

private lemma exists_pos_smul_le_hermitian {m : Type*} [Fintype m]
    {σ X : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (hX : X.IsHermitian)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    ∃ c : ℝ, 0 < c ∧ (c • σ - X).PosSemidef ∧ (c • σ + X).PosSemidef := by
  classical
  set b := hσ.isHermitian.eigenvalues
  set v := hσ.isHermitian.eigenvectorBasis
  set S : Finset m := Finset.univ.filter fun i ↦ 0 < b i
  have hSne : S.Nonempty := isDensityMatrix_pos_eigenvalues_nonempty hσ
  set lamMin : ℝ := S.inf' hSne b
  have hlamMin : 0 < lamMin :=
    (Finset.lt_inf'_iff hSne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  set P : Matrix m m ℂ := cfc (fun t : ℝ ↦ if t = 0 then 0 else 1) σ
  have hPH : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hPsq : P * P = P := by
    rw [← cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht]
  have hXP : X * P = X := by
    refine Matrix.toEuclideanLin.injective (v.toBasis.ext fun i ↦ ?_)
    change (X * P).toEuclideanLin (v i) = X.toEuclideanLin (v i)
    have hmul : (X * P).toEuclideanLin (v i) = X.toEuclideanLin (P.toEuclideanLin (v i)) := by
      ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, hσ.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _
        (hσ.isHermitian.toEuclideanLin_eigenvectorBasis i)]
    by_cases hbi : hσ.isHermitian.eigenvalues i = 0
    · simp only [hbi, ↓reduceIte, zero_smul, map_zero]
      have hv0 : σ *ᵥ (v i).ofLp = 0 := by
        simpa [hbi] using hσ.isHermitian.mulVec_eigenvectorBasis i
      exact (show X.toEuclideanLin (v i) = 0 by
        simpa [Matrix.toLpLin_apply] using congrArg (WithLp.toLp 2) (hker hv0)).symm
    · simp only [hbi, ↓reduceIte, RCLike.ofReal_one, one_smul]; rfl
  have hPXP : P * X * P = X := by
    have hPX : P * X = X := by
      have h := congrArg Matrix.conjTranspose hXP
      rwa [Matrix.conjTranspose_mul, hPH.eq, hX.eq] at h
    rw [hPX, hXP]
  have hP_le_σ : lamMin • P ≤ σ := by
    rw [Matrix.le_iff, ← cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint,
      ← cfc_const_mul lamMin _ σ (σ.finite_real_spectrum.continuousOn _),
      ← cfc_sub _ _ σ (σ.finite_real_spectrum.continuousOn _)
        (σ.finite_real_spectrum.continuousOn _), ← Matrix.nonneg_iff_posSemidef]
    refine cfc_nonneg fun t ht ↦ ?_
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
    rcases (hσ.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos.ne', ↓reduceIte, mul_one, sub_nonneg]
      exact Finset.inf'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
  set R : ℝ := (∑ i : m, |hX.eigenvalues i|) + 1
  have hR_pos : 0 < R := by positivity
  have hR_bound (j : m) : |hX.eigenvalues j| < R := by
    have hle : |hX.eigenvalues j| ≤ ∑ i : m, |hX.eigenvalues i| :=
      Finset.single_le_sum (f := fun i ↦ |hX.eigenvalues i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    linarith
  have hR_sub : (R • (1 : Matrix m m ℂ) - X).PosSemidef := by
    have hpd : ((1 : Matrix m m ℂ) - R⁻¹ • X).PosDef := by
      rw [hX.posDef_one_sub_smul_iff]
      intro j
      have hj : hX.eigenvalues j < R := (le_abs_self _).trans_lt (hR_bound j)
      exact (inv_mul_lt_one₀ hR_pos).mpr hj
    have hsmul : (R • ((1 : Matrix m m ℂ) - R⁻¹ • X)).PosSemidef :=
      hpd.posSemidef.smul hR_pos.le
    simpa [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne'] using hsmul
  have hR_add : (R • (1 : Matrix m m ℂ) + X).PosSemidef := by
    have hpd : ((1 : Matrix m m ℂ) - (-R⁻¹) • X).PosDef := by
      rw [hX.posDef_one_sub_smul_iff]
      intro j
      have hj : -hX.eigenvalues j < R := (neg_le_abs _).trans_lt (hR_bound j)
      simpa [neg_mul] using (inv_mul_lt_one₀ hR_pos).mpr hj
    have hsmul : (R • ((1 : Matrix m m ℂ) - (-R⁻¹) • X)).PosSemidef :=
      hpd.posSemidef.smul hR_pos.le
    simpa [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hR_pos.ne', sub_neg_eq_add] using hsmul
  have hP_sub : (R • P - X).PosSemidef := by
    have h := hR_sub.mul_mul_conjTranspose_same P
    have heq : P * (R • (1 : Matrix m m ℂ) - X) * Pᴴ = R • P - X := by
      rw [hPH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPsq, hPXP]
    rwa [heq] at h
  have hP_add : (R • P + X).PosSemidef := by
    have h := hR_add.mul_mul_conjTranspose_same P
    have heq : P * (R • (1 : Matrix m m ℂ) + X) * Pᴴ = R • P + X := by
      rw [hPH.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPsq, hPXP]
    rwa [heq] at h
  have hRP_le : ((R / lamMin) • σ - R • P).PosSemidef := by
    have hσP : (σ - lamMin • P).PosSemidef := Matrix.le_iff.mp hP_le_σ
    have h := hσP.smul (div_pos hR_pos hlamMin).le
    have heq : (R / lamMin) • (σ - lamMin • P) = (R / lamMin) • σ - R • P := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hlamMin.ne']
    rwa [heq] at h
  refine ⟨R / lamMin, div_pos hR_pos hlamMin, ?_, ?_⟩
  · have heq : (R / lamMin) • σ - X = ((R / lamMin) • σ - R • P) + (R • P - X) := by abel
    rw [heq]; exact hRP_le.add hP_sub
  · have heq : (R / lamMin) • σ + X = ((R / lamMin) • σ - R • P) + (R • P + X) := by abel
    rw [heq]; exact hRP_le.add hP_add

private lemma exists_Ioo_isDensityMatrix_line {m : Type*} [Fintype m]
    {σ X : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (hX : X.IsHermitian) (htr : X.trace = 0)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, (σ + (t : ℂ) • X).IsDensityMatrix := by
  obtain ⟨c, hc, hsub, hadd⟩ := exists_pos_smul_le_hermitian hσ hX hker
  refine ⟨c⁻¹, inv_pos.mpr hc, fun t ht ↦ ?_⟩
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · by_cases ht0 : 0 ≤ t
    · have htc : 0 ≤ 1 - t * c := by nlinarith [ht.2, mul_inv_cancel₀ hc.ne']
      have heq : σ + (t : ℂ) • X = (1 - t * c) • σ + t • (c • σ + X) := by
        simp only [Complex.coe_smul, smul_add, smul_smul]
        rw [sub_smul, one_smul]; abel_nf
      rw [heq]; exact (hσ.posSemidef.smul htc).add (hadd.smul ht0)
    · have hnt : 0 ≤ -t := by linarith
      have htc : 0 ≤ 1 - (-t) * c := by
        have hlt : -t < c⁻¹ := by linarith [ht.1]
        nlinarith [mul_inv_cancel₀ hc.ne']
      have heq : σ + (t : ℂ) • X = (1 - (-t) * c) • σ + (-t) • (c • σ - X) := by
        simp only [Complex.coe_smul, smul_sub, smul_smul, neg_smul]
        rw [sub_smul, one_smul]; abel_nf
      rw [heq]; exact (hσ.posSemidef.smul htc).add (hsub.smul hnt)
  · rw [Matrix.trace_add, Matrix.trace_smul, hσ.trace, htr, smul_zero, add_zero]

private lemma ker_le_add_smul_line {m : Type*} [Fintype m]
    {σ X : Matrix m m ℂ} (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (t : ℝ) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (σ + (t : ℂ) • X).mulVecLin := by
  intro v hv
  have h1 : σ *ᵥ v = 0 := hv
  have h2 : X *ᵥ v = 0 := hker hv
  change (σ + (t : ℂ) • X) *ᵥ v = 0
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, h1, h2, smul_zero, add_zero]

private lemma ker_le_map_tangent {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) {σ X : Matrix m m ℂ}
    (hσ : σ.IsDensityMatrix) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (hρ₀ : (σ + (t₀ : ℂ) • X).IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    LinearMap.ker (N σ).mulVecLin ≤ LinearMap.ker (N X).mulVecLin := by
  have hker_t₀ := N.ker_le_map hρ₀.posSemidef hσ.posSemidef (ker_le_add_smul_line hker t₀)
  intro v hv
  have h1 : N (σ + (t₀ : ℂ) • X) *ᵥ v = 0 := hker_t₀ hv
  have h2 : N σ *ᵥ v = 0 := hv
  rw [N.map_add, N.map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, h2, zero_add] at h1
  exact (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr ht₀)

private lemma relativeEntropy_le_of_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {c : ℝ} (_hc : 0 ≤ c)
    (hbkm : ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      ENNReal.ofReal c * Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric (M σ) (M X)) :
    ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
        Matrix.relativeEntropy (M ρ) (M σ) := by
  intro ρ σ hρ hσ hker
  have hNρ : (N ρ).IsDensityMatrix := N.map_isDensityMatrix hρ
  have hNσ : (N σ).IsDensityMatrix := N.map_isDensityMatrix hσ
  have hMρ : (M ρ).IsDensityMatrix := M.map_isDensityMatrix hρ
  have hMσ : (M σ).IsDensityMatrix := M.map_isDensityMatrix hσ
  have hkerN : LinearMap.ker (N σ).mulVecLin ≤ LinearMap.ker (N ρ).mulVecLin :=
    N.ker_le_map hρ.posSemidef hσ.posSemidef hker
  have hkerM : LinearMap.ker (M σ).mulVecLin ≤ LinearMap.ker (M ρ).mulVecLin :=
    M.ker_le_map hρ.posSemidef hσ.posSemidef hker
  rw [hNρ.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hNσ.posSemidef
      (hNρ.trace.trans hNσ.trace.symm) hkerN,
    hMρ.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hMσ.posSemidef
      (hMρ.trace.trans hMσ.trace.symm) hkerM,
    ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
  let ρt : Matrix m m ℂ := (1 - t) • σ + t • ρ
  have hρt : ρt.IsDensityMatrix := hσ.convexComb hρ ⟨ht.1.le, ht.2.le⟩
  have hX : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hXtr : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
  have hker_t : LinearMap.ker ρt.mulVecLin ≤ LinearMap.ker (ρ - σ).mulVecLin := by
    rw [hσ.ker_convexComb_eq hρ ⟨ht.1.le, ht.2⟩ hker]
    intro v hv
    change (ρ - σ) *ᵥ v = 0
    rw [Matrix.sub_mulVec, show σ *ᵥ v = 0 from hv, show ρ *ᵥ v = 0 from hker hv, sub_self]
  have hstep := hbkm ρt (ρ - σ) hρt hX hXtr hker_t
  have hN1 : N ρt = ((1 - t : ℝ) : ℂ) • N σ + (t : ℂ) • N ρ := by
    simp only [ρt, N.map_add, N.map_smul_real, Complex.coe_smul]
  have hM1 : M ρt = ((1 - t : ℝ) : ℂ) • M σ + (t : ℂ) • M ρ := by
    simp only [ρt, M.map_add, M.map_smul_real, Complex.coe_smul]
  rw [hN1, hM1, N.map_sub, M.map_sub] at hstep
  rw [mul_left_comm]
  exact mul_le_mul_right hstep (ENNReal.ofReal (1 - t))

private lemma bkmMetric_le_of_relativeEntropy
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {c : ℝ} (hc : 0 ≤ c)
    (hrel : ∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
        Matrix.relativeEntropy (M ρ) (M σ)) :
    ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      ENNReal.ofReal c * Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric (M σ) (M X) := by
  intro σ X hσ hX htr hker
  obtain ⟨ε, hε, hline⟩ := exists_Ioo_isDensityMatrix_line hσ hX htr hker
  have ht₀_mem : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hkerN : LinearMap.ker (N σ).mulVecLin ≤ LinearMap.ker (N X).mulVecLin :=
    ker_le_map_tangent N hσ (by linarith : ε / 2 ≠ 0) (hline (ε / 2) ht₀_mem) hker
  have hkerM : LinearMap.ker (M σ).mulVecLin ≤ LinearMap.ker (M X).mulVecLin :=
    ker_le_map_tangent M hσ (by linarith : ε / 2 ≠ 0) (hline (ε / 2) ht₀_mem) hker
  have hNσ_psd := N.map_posSemidef hσ.posSemidef
  have hMσ_psd := M.map_posSemidef hσ.posSemidef
  have hNH : (N X).IsHermitian := N.map_isHermitian hX
  have hMH : (M X).IsHermitian := M.map_isHermitian hX
  have hNtr : (N X).trace = 0 := by rw [N.map_trace, htr]
  have hMtr : (M X).trace = 0 := by rw [M.map_trace, htr]
  have hlimN : Tendsto
      (fun t : ℝ ↦ c * ((Matrix.relativeEntropy (N σ + (t : ℂ) • N X) (N σ)).toReal /
        (t ^ 2 / 2)))
      (𝓝[≠] 0) (𝓝 (c * (Matrix.bkmMetric (N σ) (N X)).toReal)) :=
    (hNσ_psd.hasDerivAt_relativeEntropy_line hNH hNtr hkerN).2.2.2.const_mul c
  have hlimM : Tendsto
      (fun t : ℝ ↦ (Matrix.relativeEntropy (M σ + (t : ℂ) • M X) (M σ)).toReal / (t ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (Matrix.bkmMetric (M σ) (M X)).toReal) :=
    (hMσ_psd.hasDerivAt_relativeEntropy_line hMH hMtr hkerM).2.2.2
  have hnhds0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Set.Ioo (-ε) ε :=
    Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  have hnhds : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ∈ Set.Ioo (-ε) ε ∧ t ≠ 0 :=
    (hnhds0.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hev_le : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      c * ((Matrix.relativeEntropy (N σ + (t : ℂ) • N X) (N σ)).toReal / (t ^ 2 / 2)) ≤
        (Matrix.relativeEntropy (M σ + (t : ℂ) • M X) (M σ)).toReal / (t ^ 2 / 2) := by
    refine hnhds.mono fun t ⟨ht, _⟩ ↦ ?_
    let ρt : Matrix m m ℂ := σ + (t : ℂ) • X
    have hρt : ρt.IsDensityMatrix := hline t ht
    have hker_t := ker_le_add_smul_line hker t
    have hle := hrel ρt σ hρt hσ hker_t
    have hN_eq : N ρt = N σ + (t : ℂ) • N X := by simp [ρt]
    have hM_eq : M ρt = M σ + (t : ℂ) • M X := by simp [ρt]
    have hNnn : 0 ≤ Matrix.relativeEntropy (N ρt) (N σ) :=
      (N.map_posSemidef hρt.posSemidef).relativeEntropy_nonneg hNσ_psd
        (by rw [N.map_trace, N.map_trace, hρt.trace, hσ.trace])
    have hMnn : 0 ≤ Matrix.relativeEntropy (M ρt) (M σ) :=
      (M.map_posSemidef hρt.posSemidef).relativeEntropy_nonneg hMσ_psd
        (by rw [M.map_trace, M.map_trace, hρt.trace, hσ.trace])
    have hNtop : Matrix.relativeEntropy (N ρt) (N σ) ≠ ⊤ := by
      rw [ne_eq, Matrix.relativeEntropy_eq_top_iff, not_not]
      exact N.ker_le_map hρt.posSemidef hσ.posSemidef hker_t
    have hMtop : Matrix.relativeEntropy (M ρt) (M σ) ≠ ⊤ := by
      rw [ne_eq, Matrix.relativeEntropy_eq_top_iff, not_not]
      exact M.ker_le_map hρt.posSemidef hσ.posSemidef hker_t
    have hNbot : Matrix.relativeEntropy (N ρt) (N σ) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hNnn)
    have hMbot : Matrix.relativeEntropy (M ρt) (M σ) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hMnn)
    have hle_real : c * (Matrix.relativeEntropy (N ρt) (N σ)).toReal ≤
        (Matrix.relativeEntropy (M ρt) (M σ)).toReal := by
      rw [← EReal.coe_toReal hNtop hNbot, ← EReal.coe_toReal hMtop hMbot,
        EReal.coe_ennreal_ofReal, max_eq_left hc, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
      exact hle
    rw [hN_eq, hM_eq] at hle_real
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hle_real (by positivity)
  have htoReal_le : c * (Matrix.bkmMetric (N σ) (N X)).toReal ≤
      (Matrix.bkmMetric (M σ) (M X)).toReal := le_of_tendsto_of_tendsto hlimN hlimM hev_le
  have hfinN : Matrix.bkmMetric (N σ) (N X) ≠ ⊤ :=
    (hNσ_psd.bkmMetric_ne_top_iff_of_isHermitian hNH).mpr hkerN
  have hfinM : Matrix.bkmMetric (M σ) (M X) ≠ ⊤ :=
    (hMσ_psd.bkmMetric_ne_top_iff_of_isHermitian hMH).mpr hkerM
  rw [← ENNReal.ofReal_toReal hfinN, ← ENNReal.ofReal_toReal hfinM,
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal htoReal_le

/-- **One-sided relative entropy vs. BKM metric comparison** (`arXiv:2411.19890v3`, Lemma 4.1
component): for any two channels `N, M` and constant `c ≥ 0`, a uniform multiplicative relative
entropy comparison holds on density matrices with `ker σ ⊆ ker ρ` if and only if the same
comparison holds for the BKM metric on all density matrices `σ` and traceless Hermitian `X` with
`ker σ ⊆ ker X`. -/
theorem relativeEntropy_comparison_iff_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {c : ℝ} (hc : 0 ≤ c) :
    (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
        Matrix.relativeEntropy (M ρ) (M σ)) ↔
    (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      ENNReal.ofReal c * Matrix.bkmMetric (N σ) (N X) ≤
        Matrix.bkmMetric (M σ) (M X)) :=
  ⟨bkmMetric_le_of_relativeEntropy N M hc, relativeEntropy_le_of_bkmMetric N M hc⟩

private lemma ennreal_le_ofReal_mul_iff_inv {c : ℝ} (hc : 0 < c) {x y : ℝ≥0∞} :
    x ≤ ENNReal.ofReal c * y ↔ ENNReal.ofReal c⁻¹ * x ≤ y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_inv_of_pos hc, mul_comm (ENNReal.ofReal c)⁻¹ x,
    ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop),
    mul_comm y]

private lemma ereal_le_ofReal_mul_iff_inv {c : ℝ} (hc : 0 < c) {x y : EReal}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * y ↔
      ((ENNReal.ofReal c⁻¹ : ℝ≥0∞) : EReal) * x ≤ y := by
  rw [← EReal.coe_toENNReal hx, ← EReal.coe_toENNReal hy, ← EReal.coe_ennreal_mul,
    ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact ennreal_le_ofReal_mul_iff_inv hc

/-- **Two-sided BKM comparison criterion** (`Final.tex:479-510`, Lemma 4.1): for channels `N, M`
and constants `c₁, c₂ > 0`, the two-sided relative entropy comparison
$c_1 D(\mathcal{N}(\rho)\|\mathcal{N}(\sigma)) \le D(\mathcal{M}(\rho)\|\mathcal{M}(\sigma))
\le c_2 D(\mathcal{N}(\rho)\|\mathcal{N}(\sigma))$ holds for all density matrices `ρ, σ` with
`ker σ ⊆ ker ρ` if and only if the corresponding two-sided BKM metric comparison holds for all
density matrices `σ` and traceless Hermitian `X` with `ker σ ⊆ ker X`. -/
theorem relativeEntropy_twoSided_iff_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      ((ENNReal.ofReal c₁ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
        Matrix.relativeEntropy (M ρ) (M σ) ∧
      Matrix.relativeEntropy (M ρ) (M σ) ≤
        ((ENNReal.ofReal c₂ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ)) ↔
    (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      ENNReal.ofReal c₁ * Matrix.bkmMetric (N σ) (N X) ≤
        Matrix.bkmMetric (M σ) (M X) ∧
      Matrix.bkmMetric (M σ) (M X) ≤
        ENNReal.ofReal c₂ * Matrix.bkmMetric (N σ) (N X)) := by
  have hL :
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        ((ENNReal.ofReal c₁ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
          Matrix.relativeEntropy (M ρ) (M σ)) ↔
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        ENNReal.ofReal c₁ * Matrix.bkmMetric (N σ) (N X) ≤
          Matrix.bkmMetric (M σ) (M X)) :=
    relativeEntropy_comparison_iff_bkmMetric N M hc₁.le
  have hR_rel :
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        Matrix.relativeEntropy (M ρ) (M σ) ≤
          ((ENNReal.ofReal c₂ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ)) ↔
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        ((ENNReal.ofReal c₂⁻¹ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ) ≤
          Matrix.relativeEntropy (N ρ) (N σ)) := by
    refine forall₅_congr fun ρ σ hρ hσ _ ↦ ?_
    have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
    have hNnn := (N.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (N.map_isDensityMatrix hσ).posSemidef (by simp [N.map_trace, hρ.trace, hσ.trace])
    exact ereal_le_ofReal_mul_iff_inv hc₂ hMnn hNnn
  have hR_bkm :
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        Matrix.bkmMetric (M σ) (M X) ≤
          ENNReal.ofReal c₂ * Matrix.bkmMetric (N σ) (N X)) ↔
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        ENNReal.ofReal c₂⁻¹ * Matrix.bkmMetric (M σ) (M X) ≤
          Matrix.bkmMetric (N σ) (N X)) :=
    forall₅_congr fun _ _ _ _ _ ↦ forall_congr' fun _ ↦ ennreal_le_ofReal_mul_iff_inv hc₂
  have hR :
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        Matrix.relativeEntropy (M ρ) (M σ) ≤
          ((ENNReal.ofReal c₂ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ)) ↔
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        Matrix.bkmMetric (M σ) (M X) ≤
          ENNReal.ofReal c₂ * Matrix.bkmMetric (N σ) (N X)) :=
    hR_rel.trans ((relativeEntropy_comparison_iff_bkmMetric M N (inv_pos.mpr hc₂).le).trans
      hR_bkm.symm)
  simp only [forall_and]
  exact and_congr hL hR

/-- BKM metric lower bound implies `ENNReal.ofReal c ≤ relExpansionCoeff N M`. -/
theorem le_relExpansionCoeff_of_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      ENNReal.ofReal c * Matrix.bkmMetric (M σ) (M X) ≤ Matrix.bkmMetric (N σ) (N X)) :
    ENNReal.ofReal c ≤ relExpansionCoeff N M :=
  le_relExpansionCoeff_of_forall N M hc
    ((relativeEntropy_comparison_iff_bkmMetric M N hc).mpr h)

/-- Characterization of `ENNReal.ofReal c ≤ relExpansionCoeff N M` for `c > 0` via the BKM
metric. -/
theorem le_relExpansionCoeff_iff_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c ≤ relExpansionCoeff N M ↔
      ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        ENNReal.ofReal c * Matrix.bkmMetric (M σ) (M X) ≤ Matrix.bkmMetric (N σ) (N X) :=
  (le_relExpansionCoeff_iff N M hc).trans
    (relativeEntropy_comparison_iff_bkmMetric M N hc.le)

/-- BKM metric upper bound implies `relContractionCoeff N M ≤ ENNReal.ofReal C`. -/
theorem relContractionCoeff_le_of_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
      Matrix.bkmMetric (N σ) (N X) ≤ ENNReal.ofReal C * Matrix.bkmMetric (M σ) (M X)) :
    relContractionCoeff N M ≤ ENNReal.ofReal C := by
  rcases hC.eq_or_lt with rfl | hCpos
  · refine relContractionCoeff_le_of_forall N M le_rfl fun ρ σ hρ hσ hker ↦ ?_
    have hX : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
    have hXtr : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
    have hkerX : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρ - σ).mulVecLin := by
      intro v hv
      change (ρ - σ) *ᵥ v = 0
      rw [Matrix.sub_mulVec, show σ *ᵥ v = 0 from hv, show ρ *ᵥ v = 0 from hker hv, sub_self]
    have hb0 : Matrix.bkmMetric (N σ) (N (ρ - σ)) = 0 := by
      simpa using h σ (ρ - σ) hσ hX hXtr hkerX
    have hNsub : N (ρ - σ) = 0 :=
      ((N.map_posSemidef hσ.posSemidef).bkmMetric_eq_zero_iff (N (ρ - σ))).mp hb0
    have hNeq : N ρ = N σ := sub_eq_zero.mp (by simpa [N.map_sub] using hNsub)
    rw [hNeq, Matrix.relativeEntropy_self, ENNReal.ofReal_zero, EReal.coe_ennreal_zero, zero_mul]
  · refine relContractionCoeff_le_of_forall N M hCpos.le fun ρ σ hρ hσ hker ↦ ?_
    have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
    have hNnn := (N.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (N.map_isDensityMatrix hσ).posSemidef (by simp [N.map_trace, hρ.trace, hσ.trace])
    rw [ereal_le_ofReal_mul_iff_inv hCpos hNnn hMnn]
    have hinv_bkm : ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        ENNReal.ofReal C⁻¹ * Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric (M σ) (M X) :=
      fun σ X hσ hX htr hk ↦ (ennreal_le_ofReal_mul_iff_inv hCpos).mp (h σ X hσ hX htr hk)
    exact (relativeEntropy_comparison_iff_bkmMetric N M (inv_pos.mpr hCpos).le).mpr
      hinv_bkm ρ σ hρ hσ hker

/-- Characterization of `relContractionCoeff N M ≤ ENNReal.ofReal C` for `C > 0` via the BKM
metric. -/
theorem relContractionCoeff_le_iff_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂) {C : ℝ} (hC : 0 < C) :
    relContractionCoeff N M ≤ ENNReal.ofReal C ↔
      ∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        Matrix.bkmMetric (N σ) (N X) ≤ ENNReal.ofReal C * Matrix.bkmMetric (M σ) (M X) := by
  rw [relContractionCoeff_le_iff N M hC]
  have hrel_equiv :
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        Matrix.relativeEntropy (N ρ) (N σ) ≤
          ((ENNReal.ofReal C : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (M ρ) (M σ)) ↔
      (∀ ρ σ : Matrix m m ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
        ((ENNReal.ofReal C⁻¹ : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
          Matrix.relativeEntropy (M ρ) (M σ)) := by
    refine forall₅_congr fun ρ σ hρ hσ _ ↦ ?_
    have hNnn := (N.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (N.map_isDensityMatrix hσ).posSemidef (by simp [N.map_trace, hρ.trace, hσ.trace])
    have hMnn := (M.map_isDensityMatrix hρ).posSemidef.relativeEntropy_nonneg
      (M.map_isDensityMatrix hσ).posSemidef (by simp [M.map_trace, hρ.trace, hσ.trace])
    exact ereal_le_ofReal_mul_iff_inv hC hNnn hMnn
  have hbkm_equiv :
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        Matrix.bkmMetric (N σ) (N X) ≤ ENNReal.ofReal C * Matrix.bkmMetric (M σ) (M X)) ↔
      (∀ σ X : Matrix m m ℂ, σ.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker X.mulVecLin →
        ENNReal.ofReal C⁻¹ * Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric (M σ) (M X)) :=
    forall₅_congr fun _ _ _ _ _ ↦ forall_congr' fun _ ↦ ennreal_le_ofReal_mul_iff_inv hC
  exact hrel_equiv.trans ((relativeEntropy_comparison_iff_bkmMetric N M (inv_pos.mpr hC).le).trans
    hbkm_equiv.symm)

/-- **BKM metric Loewner comparison** (`Final.tex:515-521`, Lemma 4.2, citing [GR22, Lemma 2.1]):
if `0 ≤ ρ ≤ c • σ` for `c > 0`, then `bkmMetric σ X ≤ ENNReal.ofReal c * bkmMetric ρ X`. -/
theorem bkmMetric_le_of_le_smul {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {c : ℝ} (hc : 0 < c) (h : ρ ≤ c • σ) (X : Matrix n n ℂ) :
    Matrix.bkmMetric σ X ≤ ENNReal.ofReal c * Matrix.bkmMetric ρ X :=
  hρ.bkmMetric_le_of_le_smul hσ hc (Matrix.le_iff.mp h) X

/-- Reciprocal form of Lemma 4.2 (`Final.tex:519`): if density matrices satisfy `ρ ≤ c • σ` for
`c > 0`, then $c^{-1} g_\sigma(X) \le g_\rho(X)$. -/
theorem inv_mul_bkmMetric_le_of_le_smul {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {c : ℝ} (hc : 0 < c) (h : ρ ≤ c • σ) (X : Matrix n n ℂ) :
    ENNReal.ofReal c⁻¹ * Matrix.bkmMetric σ X ≤ Matrix.bkmMetric ρ X :=
  (ennreal_le_ofReal_mul_iff_inv hc).mp (bkmMetric_le_of_le_smul hρ.posSemidef hσ.posSemidef hc h X)

end BKMComparison

/-! ### Section 4.2: Completely Positive Order Comparison -/

section CPOrderComparison

/-- Two-sided CP-order comparison $c_1 \mathcal{N} \le_{\mathrm{cp}} \mathcal{M}
\le_{\mathrm{cp}} c_2 \mathcal{N}$ is equivalent to the Choi-matrix Loewner inequalities
$c_1 C_{\mathcal{N}} \le C_{\mathcal{M}} \le c_2 C_{\mathcal{N}}$ (`Final.tex:527-532`). -/
theorem cpLE_twoSided_iff_choiMatrix_le
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N M : QuantumChannel m n) (c₁ c₂ : ℝ) :
    (cpLE (c₁ • N.toLinearMap) M.toLinearMap ∧
      cpLE M.toLinearMap (c₂ • N.toLinearMap)) ↔
    (c₁ • choiMatrix N.toLinearMap ≤ choiMatrix M.toLinearMap ∧
      choiMatrix M.toLinearMap ≤ c₂ • choiMatrix N.toLinearMap) := by
  simp only [cpLE_iff_choiMatrix_le, choiMatrix_smul]

/-- The Pauli $Z$ matrix $\sigma_z = \mathrm{diag}(1, -1)$ on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]

theorem pauliZ_def : pauliZ = Matrix.diagonal ![(1 : ℂ), -1] := by rw [pauliZ]

@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [Matrix.star_eq_conjTranspose, pauliZ_conjTranspose] using pauliZ_mul_self

/-- The unitary Pauli-$Z$ conjugation channel $\Psi(\rho) = \sigma_z \rho \sigma_z$
(`Final.tex:563`). -/
def pauliZChannel : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofUnitary ⟨pauliZ, pauliZ_mem_unitaryGroup⟩

theorem pauliZChannel_def :
    pauliZChannel = QuantumChannel.ofUnitary ⟨pauliZ, pauliZ_mem_unitaryGroup⟩ := by
  rw [pauliZChannel]

@[simp, grind =]
theorem pauliZChannel_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZChannel ρ = pauliZ * ρ * pauliZ := by
  rw [pauliZChannel_def, QuantumChannel.ofUnitary_apply, pauliZ_conjTranspose]

theorem isCompletelyPositive_pauliZChannel :
    IsCompletelyPositive pauliZChannel.toLinearMap :=
  pauliZChannel.isCompletelyPositive

/-- Exact Hilbert-Schmidt quadratic form $\mathrm{Re}\,\mathrm{Tr}(X^{\mathrm{H}} \Psi(X))
= 2 (a^2 - |z|^2)$ for $\Psi(\rho) = \sigma_z \rho \sigma_z$ and
$X = \begin{pmatrix} a & z \\ z^* & -a \end{pmatrix}$ (`Final.tex:563-566`). -/
theorem pauliZChannel_inner_eq (a : ℝ) (z : ℂ) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), z; star z, -(a : ℂ)]
    X.IsHermitian ∧
      RCLike.re (Xᴴ * pauliZChannel X).trace = 2 * (a ^ 2 - ‖z‖ ^ 2) := by
  intro X
  have hX : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply]
  refine ⟨hX, ?_⟩
  rw [hX.eq, pauliZChannel_apply]
  have hzz : z * star z = ((‖z‖ : ℂ) ^ 2) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hzz' : star z * z = ((‖z‖ : ℂ) ^ 2) := by rw [mul_comm]; exact hzz
  have hdiag0 : (X * (pauliZ * X * pauliZ)) 0 0 = ((a ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [X, Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply, Fin.isValue, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; linear_combination -hzz
  have hdiag1 : (X * (pauliZ * X * pauliZ)) 1 1 = ((a ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [X, Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast; linear_combination -hzz'
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, hdiag0, hdiag1,
    map_add, RCLike.re_eq_complex_re, Complex.ofReal_re]
  ring

/-- Counterexample showing complete positivity does not imply Hilbert-Schmidt positive
semidefiniteness (`Final.tex:563-566`): for $|a| < |z|$, $X = \begin{pmatrix} a & z \\
z^* & -a \end{pmatrix}$ is Hermitian and $\mathrm{Re}\,\mathrm{Tr}(X^{\mathrm{H}} \Psi(X)) < 0$. -/
theorem pauliZChannel_inner_neg {a : ℝ} {z : ℂ} (h : |a| < ‖z‖) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), z; star z, -(a : ℂ)]
    X.IsHermitian ∧ RCLike.re (Xᴴ * pauliZChannel X).trace < 0 := by
  obtain ⟨hX, heq⟩ := pauliZChannel_inner_eq a z
  refine ⟨hX, ?_⟩
  rw [heq]
  have hsq : a ^ 2 < ‖z‖ ^ 2 := by
    rw [← sq_abs a]
    exact sq_lt_sq' (by linarith [abs_nonneg a]) h
  linarith

/-- Concrete `Fin 2` witness that a completely positive map need not be positive semidefinite
for the Hilbert-Schmidt inner product (`Final.tex:563-566`). -/
theorem exists_isCompletelyPositive_not_hsPosSemidef :
    ∃ (Ψ : QuantumChannel (Fin 2) (Fin 2)) (X : Matrix (Fin 2) (Fin 2) ℂ),
      IsCompletelyPositive Ψ.toLinearMap ∧ X.IsHermitian ∧
        RCLike.re (Xᴴ * Ψ X).trace < 0 := by
  have h := pauliZChannel_inner_neg (a := 0) (z := 1) (by simp)
  exact ⟨pauliZChannel, !![(0 : ℂ), 1; star 1, -(0 : ℂ)],
    isCompletelyPositive_pauliZChannel, h.1, h.2⟩

/-- **CP-order BKM comparison lemma** (`Final.tex:570-607`, Lemma 4.3, motivated by
[GJLL22, Lemma 2.3]): if $\mathcal{N} = (1 - \varepsilon)\mathcal{M} + \varepsilon \Phi$ with
$\varepsilon \in (0, 1)$, $\mathcal{D} \circ \mathcal{N} = \Phi$, and $\mathcal{D}(\omega) \le
c \omega$ for a density matrix $\omega$ and $c > 0$, then for every matrix $X$,
$g_\omega(\mathcal{N}(X)) \ge \frac{(1 - 2\varepsilon)(1 - \varepsilon)}{1 + c \varepsilon
(1 - \varepsilon)} g_\omega(\mathcal{M}(X))$. -/
theorem bkmMetric_comparison_dephasing
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M N Φ : QuantumChannel m n} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hN : ∀ X, N X = (1 - ε) • M X + ε • Φ X)
    {D : QuantumChannel n n} (hD : D.comp N = Φ)
    {ω : Matrix n n ℂ} (hω : ω.IsDensityMatrix)
    {c : ℝ} (hc : 0 < c) (hωD : D ω ≤ c • ω)
    (X : Matrix m m ℂ) :
    ENNReal.ofReal ((1 - 2 * ε) * (1 - ε) / (1 + c * ε * (1 - ε))) *
        Matrix.bkmMetric ω (M X) ≤
      Matrix.bkmMetric ω (N X) := by
  have hε0 : 0 < ε := hε.1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hden : 0 < 1 + c * ε * (1 - ε) := by positivity
  by_cases hhalf : 1 / 2 ≤ ε
  · have hcoeff_nonpos : (1 - 2 * ε) * (1 - ε) / (1 + c * ε * (1 - ε)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1ε.le) hden.le
    rw [ENNReal.ofReal_of_nonpos hcoeff_nonpos, zero_mul]
    exact zero_le
  push Not at hhalf
  have h12ε : 0 < 1 - 2 * ε := by linarith
  by_cases hNtop : Matrix.bkmMetric ω (N X) = ⊤
  · rw [hNtop]; exact le_top
  have hΦ_dpi : Matrix.bkmMetric (D ω) (Φ X) ≤ Matrix.bkmMetric ω (N X) := by
    have h1 := D.bkmMetric_map_le hω.posSemidef (N X)
    rwa [← QuantumChannel.comp_apply D N X, hD] at h1
  have hΦ_le : Matrix.bkmMetric ω (Φ X) ≤ ENNReal.ofReal c * Matrix.bkmMetric ω (N X) :=
    (bkmMetric_le_of_le_smul (D.map_isDensityMatrix hω).posSemidef
      hω.posSemidef hc hωD (Φ X)).trans (by gcongr)
  have hΦ_ne_top : Matrix.bkmMetric ω (Φ X) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNtop) hΦ_le
  have hM_comb : ((1 - ε : ℝ) : ℂ) • M X = N X + ((-ε : ℝ) : ℂ) • Φ X := by
    have hN' : N X = ((1 - ε : ℝ) : ℂ) • M X + (ε : ℂ) • Φ X := by
      simpa only [Complex.coe_smul] using hN X
    rw [hN', Complex.ofReal_neg, neg_smul, add_assoc, add_neg_cancel, add_zero]
  have hnegε_ne_top : Matrix.bkmMetric ω (((-ε : ℝ) : ℂ) • Φ X) ≠ ⊤ := by
    rw [Matrix.bkmMetric_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΦ_ne_top
  have hM_scaled_ne_top : Matrix.bkmMetric ω (((1 - ε : ℝ) : ℂ) • M X) ≠ ⊤ := by
    rw [hM_comb]; exact hω.posSemidef.bkmMetric_add_ne_top hNtop hnegε_ne_top
  have hM_ne_top : Matrix.bkmMetric ω (M X) ≠ ⊤ := by
    rw [Matrix.bkmMetric_smul] at hM_scaled_ne_top
    have hnorm : ‖((1 - ε : ℝ) : ℂ)‖ ^ 2 = (1 - ε) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h1ε.le]
    rw [hnorm] at hM_scaled_ne_top
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos h1ε)).ne'] at hM_scaled_ne_top
    exact hM_scaled_ne_top rfl
  set nVal : ℝ := (Matrix.bkmMetric ω (N X)).toReal
  set mVal : ℝ := (Matrix.bkmMetric ω (M X)).toReal
  set pVal : ℝ := (Matrix.bkmMetric ω (Φ X)).toReal
  have hn_nn : 0 ≤ nVal := ENNReal.toReal_nonneg
  have hm_nn : 0 ≤ mVal := ENNReal.toReal_nonneg
  have hp_nn : 0 ≤ pVal := ENNReal.toReal_nonneg
  have hp_le_cn : pVal ≤ c * nVal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNtop) hΦ_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h
  have htri : (1 - ε) * Real.sqrt mVal ≤ Real.sqrt nVal + ε * Real.sqrt pVal := by
    have h := hω.posSemidef.sqrt_bkmMetric_add_le hNtop hnegε_ne_top
    rw [← hM_comb, Matrix.bkmMetric_smul, Matrix.bkmMetric_smul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, Complex.norm_real, Real.norm_of_nonneg h1ε.le, Complex.norm_real,
      Real.norm_of_nonpos (neg_nonpos.mpr hε0.le), neg_neg,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1ε.le,
      Real.sqrt_sq hε0.le] at h
    exact h
  have hreal_bound :
      (1 - 2 * ε) * (1 - ε) / (1 + c * ε * (1 - ε)) * mVal ≤ nVal := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    by_cases hsign : 0 ≤ (1 - ε) * Real.sqrt mVal - ε * Real.sqrt pVal
    · have hle_sq : ((1 - ε) * Real.sqrt mVal - ε * Real.sqrt pVal) ^ 2 ≤ nVal := by
        rw [← Real.sq_sqrt hn_nn]; nlinarith [htri]
      have ham : 2 * (Real.sqrt mVal * Real.sqrt pVal) ≤ mVal + pVal := by
        have hsq : 0 ≤ (Real.sqrt mVal - Real.sqrt pVal) ^ 2 := sq_nonneg _
        nlinarith [Real.mul_self_sqrt hm_nn, Real.mul_self_sqrt hp_nn]
      have hp2 : 0 ≤ ε ^ 2 * pVal := mul_nonneg (sq_nonneg ε) hp_nn
      have hε1ε : 0 ≤ ε * (1 - ε) := mul_nonneg hε0.le h1ε.le
      nlinarith [Real.mul_self_sqrt hm_nn, Real.mul_self_sqrt hp_nn]
    · push Not at hsign
      have h1 : 0 ≤ (1 - ε) * Real.sqrt mVal := mul_nonneg h1ε.le (Real.sqrt_nonneg _)
      have hm_le_p : (1 - ε) ^ 2 * mVal ≤ ε ^ 2 * pVal := by
        nlinarith [Real.mul_self_sqrt hm_nn, Real.mul_self_sqrt hp_nn]
      have hm_le_n : (1 - ε) ^ 2 * mVal ≤ c * ε ^ 2 * nVal := by
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε; nlinarith
      have hpoly : c * ε ^ 2 * (1 - 2 * ε) ≤ (1 - ε) * (1 + c * ε * (1 - ε)) := by
        have hdiff : (1 - ε) ^ 2 - ε * (1 - 2 * ε) =
            (1 - 3 / 2 * ε) ^ 2 + 3 / 4 * ε ^ 2 := by ring
        have hpos2 : 0 ≤ c * ε * ((1 - ε) ^ 2 - ε * (1 - 2 * ε)) :=
          mul_nonneg (mul_nonneg hc.le hε0.le) (by nlinarith)
        nlinarith
      have hstep1 :
          (1 - ε) ^ 2 * ((1 - 2 * ε) * (1 - ε) * mVal) ≤
            (1 - ε) ^ 2 * (nVal * (1 + c * ε * (1 - ε))) := by
        have hmul_pos : 0 ≤ (1 - 2 * ε) * (1 - ε) := mul_nonneg h12ε.le h1ε.le
        have hle1 : (1 - 2 * ε) * (1 - ε) * ((1 - ε) ^ 2 * mVal) ≤
            (1 - 2 * ε) * (1 - ε) * (c * ε ^ 2 * nVal) :=
          mul_le_mul_of_nonneg_left hm_le_n hmul_pos
        have hle2 : 0 ≤ (1 - ε) * nVal := mul_nonneg h1ε.le hn_nn
        nlinarith
      exact le_of_mul_le_mul_left hstep1 (sq_pos_of_pos h1ε)
  have hcoeff_nn : 0 ≤ (1 - 2 * ε) * (1 - ε) / (1 + c * ε * (1 - ε)) :=
    div_nonneg (mul_nonneg h12ε.le h1ε.le) hden.le
  rw [← ENNReal.ofReal_toReal hM_ne_top, ← ENNReal.ofReal_toReal hNtop,
    ← ENNReal.ofReal_mul hcoeff_nn]
  exact ENNReal.ofReal_le_ofReal hreal_bound

end CPOrderComparison

end Papers.arxiv_2411_19890

end
