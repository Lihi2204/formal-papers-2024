module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v4, https://arxiv.org/abs/2403.05315v4, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05315.ArxIdentification

import Papers.arxiv_2403_05315.InnerApproximation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Choice of Norm, Experiment Design, and Concrete Control Examples

Formalizes Section 4.4–4.6 (Section 4, lines 982–1331) of `arXiv:2403.05315v4`:
spectral-norm robustness radius characterization (Proposition 16),
the `2 × 2` spectral-vs-Frobenius norm comparison, Schur complement monotonicity
(Equation (72)), general and precision-scaled experiment-design signal-to-noise ratio
bounds (Propositions 17–18) with `1 × 1` counterexamples when `1 ≤ -Φ_{22}` or
`N|N_{22} ≠ 0` is omitted, and concrete noise-QMI witnesses from Examples 1 and 2
(mass-spring-damper system and resistor-capacitor circuit).

## Main declarations

- **Choice of norm**: `chebyshevRadius_opSeminorm_qmiSet`, `prop_spec_norm_rad`, `deltaP1`,
  `deltaP2`, `deltaP_spectral_vs_frobenius`.
- **Experiment design & discrepancy witnesses**: `schurComplement₂₂_arxQmiMat_le`,
  `prop_snr_1_general`, `prop_snr_1`, `prop_snr_2_general`, `prop_snr_2`,
  `exists_counterexample_prop_snr_1_and_2`, `exists_counterexample_prop_snr_2_singleton`.
- **Examples 1 & 2 noise-QMI witnesses**: `msdNoisePi`, `msdNoisePi_mem_piSetStrict`,
  `rcNoisePi`, `rcNoisePi_mem_piSetStrict`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 4.4–4.6 (lines 982–1331):
- Section 4.4 (Proposition 16): `chebyshevRadius_opSeminorm_qmiSet`,
  `prop_spec_norm_rad`, `deltaP1`, `deltaP2`, `deltaP_spectral_vs_frobenius`.
- Section 4.5 (Propositions 17–18): `schurComplement₂₂_arxQmiMat_le`,
  `prop_snr_1_general`, `prop_snr_1`, `prop_snr_2_general`, `prop_snr_2`.
- Section 4.6 (Examples 1 & 2): `msdNoisePi_mem_piSetStrict`, `rcNoisePi_mem_piSetStrict`.
-/

public section

noncomputable section

open Set
open scoped MatrixOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2403_05315

open Metric TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### 1. Choice of Norm -/

section ChoiceOfNorm

/-- Spectral-norm Chebyshev radius formula (Equation (64)):
`rad_{op} 𝓩_s(N) = √(λ_max(N|N_{22}) / λ_min(-N_{22}))`. -/
theorem chebyshevRadius_opSeminorm_qmiSet {p s : ℕ} [NeZero p] [NeZero s]
    {N : Matrix (Fin p ⊕ Fin s) (Fin p ⊕ Fin s) ℝ} (hN : N ∈ PiSetStrict p s) :
    let hQ : (schurComplement₂₂ N).PosSemidef := PiSet.schurComplement₂₂_posSemidef hN.1
    let hD : (-N.toBlocks₂₂).PosDef := hN.2
    Metric.seminormChebyshevRadius (opSeminorm s p) (qmiSet p s N) =
      Real.sqrt (hQ.isHermitian.maxEigenvalue / hD.isHermitian.minEigenvalue) := by
  intro hQ hD
  open scoped Matrix.Norms.L2Operator in
  let Nop := TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
    (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin s))
  let L : Matrix (Fin s) (Fin s) ℝ := (CFC.sqrt (-N.toBlocks₂₂))⁻¹
  let R : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt (schurComplement₂₂ N)
  have hk : 0 < min s p := lt_min (NeZero.pos s) (NeZero.pos p)
  have : NeZero (min s p) := ⟨hk.ne'⟩
  have hrad := th_1_rad Nop hN
  rw [← opSeminorm_def] at hrad
  rw [hrad]
  have hgauge_eq :
      matrixGauge Nop (singularValuesPad (min s p) L * singularValuesPad (min s p) R) =
        ‖L‖ * ‖R‖ := by
    have hL_sv0 : singularValuesPad (min s p) L ⟨0, hk⟩ = ‖L‖ := by
      have hD_L := isOrderedThinSVD_canonicalThinSVD L
      rw [singularValuesPad_apply, l2_opNorm_def, LinearEquiv.trans_apply,
        ← hD_L.singularValues_zero_eq_l2_opNorm (lt_min (NeZero.pos s) (NeZero.pos s)),
        hD_L.singularValues_eq ⟨0, lt_min (NeZero.pos s) (NeZero.pos s)⟩]
    have hR_sv0 : singularValuesPad (min s p) R ⟨0, hk⟩ = ‖R‖ := by
      have hD_R := isOrderedThinSVD_canonicalThinSVD R
      rw [singularValuesPad_apply, l2_opNorm_def, LinearEquiv.trans_apply,
        ← hD_R.singularValues_zero_eq_l2_opNorm (lt_min (NeZero.pos p) (NeZero.pos p)),
        hD_R.singularValues_eq ⟨0, lt_min (NeZero.pos p) (NeZero.pos p)⟩]
    have hanti : Antitone (singularValuesPad (min s p) L * singularValuesPad (min s p) R) :=
      fun i j hij ↦ mul_le_mul (singularValuesPad_antitone (min s p) L hij)
        (singularValuesPad_antitone (min s p) R hij)
        (singularValuesPad_nonneg (min s p) R j) (singularValuesPad_nonneg (min s p) L i)
    have hnonneg : ∀ i, 0 ≤ (singularValuesPad (min s p) L * singularValuesPad (min s p) R) i :=
      fun i ↦ mul_nonneg (singularValuesPad_nonneg (min s p) L i)
        (singularValuesPad_nonneg (min s p) R i)
    rw [matrixGauge_opNorm]
    change ‖singularValuesPad (min s p) L * singularValuesPad (min s p) R‖ = ‖L‖ * ‖R‖
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg R))]
      intro i
      rw [Real.norm_of_nonneg (hnonneg i), ← hL_sv0, ← hR_sv0]
      exact hanti (Fin.zero_le i)
    · calc ‖L‖ * ‖R‖ =
            ‖(singularValuesPad (min s p) L * singularValuesPad (min s p) R) ⟨0, hk⟩‖ := by
              rw [Real.norm_of_nonneg (hnonneg ⟨0, hk⟩), Pi.mul_apply, hL_sv0, hR_sv0]
        _ ≤ ‖singularValuesPad (min s p) L * singularValuesPad (min s p) R‖ :=
            norm_le_pi_norm (singularValuesPad (min s p) L * singularValuesPad (min s p) R) ⟨0, hk⟩
  have hL_norm : ‖L‖ = (Real.sqrt hD.isHermitian.minEigenvalue)⁻¹ :=
    hD.l2_opNorm_inv_cfc_sqrt
  have hQ_max_nonneg : 0 ≤ hQ.isHermitian.maxEigenvalue :=
    hQ.l2_opNorm_eq_maxEigenvalue ▸ norm_nonneg _
  have hR_norm : ‖R‖ = Real.sqrt hQ.isHermitian.maxEigenvalue := by
    have hR_psd : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hR_symm : Rᵀ = R := by
      rw [← conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.eq]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    have hstar : ‖Rᵀ * R‖ = ‖R‖ ^ 2 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sq] using
        (CStarRing.norm_star_mul_self (x := R))
    rw [← hstar, hR_symm, CFC.sqrt_mul_sqrt_self _ hQ.nonneg, Real.sq_sqrt hQ_max_nonneg]
    exact hQ.l2_opNorm_eq_maxEigenvalue
  rw [hgauge_eq, hL_norm, hR_norm, Real.sqrt_div hQ_max_nonneg, div_eq_mul_inv, mul_comm]

/-- **Proposition 16**: under `[NeZero p]`, `[NeZero (s₁ + s₂)]`,
`Φ ∈ PiSetStrict p K`, `(dataConsistentSet Yp Ym Um Φ).Nonempty`, and
`rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`, every perturbation `(ΔP, ΔQ) ∈ Σ - (\hat{P}, \hat{Q})` satisfies
`σ_1([ΔP  ΔQ]) ≤ ρ` if and only if `ρ ≥ √(λ_max(N|N_{22}) / λ_min(-N_{22}))`. -/
theorem prop_spec_norm_rad {p s₁ s₂ K : ℕ} [NeZero p] [NeZero (s₁ + s₂)]
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) (ρ : ℝ) :
    let N := arxQmiMat Yp Ym Um Φ
    let hN : N ∈ PiSetStrict p (s₁ + s₂) :=
      (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
    let hQ : (schurComplement₂₂ N).PosSemidef := PiSet.schurComplement₂₂_posSemidef hN.1
    let hD : (-N.toBlocks₂₂).PosDef := hN.2
    let phat := arxEstCenter Yp Ym Um Φ
    (∀ (ΔP : Matrix (Fin p) (Fin s₁) ℝ) (ΔQ : Matrix (Fin p) (Fin s₂) ℝ),
      (phat.1 + ΔP, phat.2 + ΔQ) ∈ dataConsistentSet Yp Ym Um Φ →
        opSeminorm p (s₁ + s₂) (arxParamMat ΔP ΔQ) ≤ ρ) ↔
      Real.sqrt (hQ.isHermitian.maxEigenvalue / hD.isHermitian.minEigenvalue) ≤ ρ := by
  intro N hN hQ hD phat
  have hcomp : IsCompact (qmiSet p (s₁ + s₂) N) := isCompact_qmiSet hN
  have hcenter :
      qmiCenter N ∈ Metric.chebyshevCenters (opSeminorm (s₁ + s₂) p) (qmiSet p (s₁ + s₂) N) :=
    (th_1_center_and_diam (opSeminorm (s₁ + s₂) p) hN).1
  have hrad_ecc : Metric.seminormChebyshevRadius (opSeminorm (s₁ + s₂) p) (qmiSet p (s₁ + s₂) N) =
      Metric.seminormEccentricity (opSeminorm (s₁ + s₂) p) (qmiSet p (s₁ + s₂) N) (qmiCenter N) :=
    ((Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq (opSeminorm (s₁ + s₂) p) hcomp).mp
      hcenter).symm
  rw [← chebyshevRadius_opSeminorm_qmiSet hN, hrad_ecc]
  have hne_Z : (qmiSet p (s₁ + s₂) N).Nonempty := ⟨qmiCenter N, qmiCenter_mem_qmiSet hN⟩
  have hop_tr (A : Matrix (Fin p) (Fin (s₁ + s₂)) ℝ) :
      opSeminorm p (s₁ + s₂) A = opSeminorm (s₁ + s₂) p Aᵀ := by
    open scoped Matrix.Norms.L2Operator in
    rw [opSeminorm_apply, opSeminorm_apply, ← conjTranspose_eq_transpose_of_trivial,
      l2_opNorm_conjTranspose]
  constructor
  · intro hall
    refine Metric.seminormEccentricity_le (opSeminorm (s₁ + s₂) p) hne_Z fun Z hZ ↦ ?_
    let pq := (arxParamPairEquiv p s₁ s₂).symm (Z - qmiCenter N)
    have hpq_mem : (phat.1 + pq.1, phat.2 + pq.2) ∈ dataConsistentSet Yp Ym Um Φ := by
      rw [mem_dataConsistentSet_iff_mem_qmiSet]
      have hparam : (arxParamMat (phat.1 + pq.1) (phat.2 + pq.2))ᵀ = Z := by
        change arxParamPairEquiv p s₁ s₂ (phat + pq) = Z
        rw [map_add, LinearEquiv.apply_symm_apply]
        change (arxParamMat phat.1 phat.2)ᵀ + (Z - qmiCenter N) = Z
        rw [arxEstCenter_paramMat_eq_qmiCenter_transpose, transpose_transpose, add_sub_cancel]
      rwa [hparam]
    have hZ_sub : Z - qmiCenter N = (arxParamMat pq.1 pq.2)ᵀ :=
      (LinearEquiv.apply_symm_apply (arxParamPairEquiv p s₁ s₂) (Z - qmiCenter N)).symm
    rw [← map_neg_eq_map, neg_sub, hZ_sub, ← hop_tr]
    exact hall pq.1 pq.2 hpq_mem
  · intro hle ΔP ΔQ hmem
    rw [mem_dataConsistentSet_iff_mem_qmiSet] at hmem
    have hsub : (arxParamMat ΔP ΔQ)ᵀ =
        (arxParamMat (phat.1 + ΔP) (phat.2 + ΔQ))ᵀ - qmiCenter N := by
      change arxParamPairEquiv p s₁ s₂ (ΔP, ΔQ) =
        arxParamPairEquiv p s₁ s₂ (phat + (ΔP, ΔQ)) - qmiCenter N
      rw [map_add]
      change (arxParamMat ΔP ΔQ)ᵀ =
        (arxParamMat phat.1 phat.2)ᵀ + (arxParamMat ΔP ΔQ)ᵀ - qmiCenter N
      rw [arxEstCenter_paramMat_eq_qmiCenter_transpose, transpose_transpose, add_sub_cancel_left]
    rw [hop_tr, ← map_neg_eq_map, hsub, neg_sub]
    exact (Metric.apply_sub_le_seminormEccentricity (opSeminorm (s₁ + s₂) p) hcomp
      (qmiCenter N) hmem).trans hle

/-- First `2 × 2` perturbation matrix `Δ_P^{(1)} = diag(1, 0)` from Section 4.4 (line 1027). -/
@[expose]
def deltaP1 : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i : Fin 2 ↦ if i.1 = 0 then 1 else 0

/-- Second `2 × 2` perturbation matrix `Δ_P^{(2)} = diag(1, 1)` from Section 4.4 (line 1030). -/
@[expose]
def deltaP2 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Section 4.4 norm comparison (lines 1025–1035): `Δ_P^{(1)}` and `Δ_P^{(2)}` share spectral
norm `1`, whereas their Frobenius norms are `1` and `√2`. -/
theorem deltaP_spectral_vs_frobenius :
    opSeminorm 2 2 deltaP1 = 1 ∧
      opSeminorm 2 2 deltaP2 = 1 ∧
      frobeniusSeminorm 2 2 deltaP1 = 1 ∧
      frobeniusSeminorm 2 2 deltaP2 = Real.sqrt 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hop1 : opSeminorm 2 2 deltaP1 = 1 := by
    rw [opSeminorm_apply]
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs,
        LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
      have hv0 : ((toEuclideanLin deltaP1) v).ofLp 0 = v.ofLp 0 := by
        change (deltaP1 *ᵥ v.ofLp) 0 = v.ofLp 0
        simp [deltaP1, mulVec, dotProduct]
      have hv1 : ((toEuclideanLin deltaP1) v).ofLp 1 = 0 := by
        change (deltaP1 *ᵥ v.ofLp) 1 = 0
        simp [deltaP1, mulVec, dotProduct]
      rw [hv0, hv1]; linarith [sq_nonneg (v.ofLp 1)]
    · have hentry : |deltaP1 0 0| ≤ ‖deltaP1‖ := by
        simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm deltaP1 0 0
      simpa [deltaP1] using hentry
  have hop2 : opSeminorm 2 2 deltaP2 = 1 := by
    rw [opSeminorm_apply]
    simp [deltaP2]
  have hfrob1 : frobeniusSeminorm 2 2 deltaP1 = 1 := by
    refine (sq_eq_sq₀ (apply_nonneg _ _) zero_le_one).mp ?_
    rw [frobeniusSeminorm_sq_eq_trace]
    simp [deltaP1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hfrob2 : frobeniusSeminorm 2 2 deltaP2 = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (apply_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
    rw [frobeniusSeminorm_sq_eq_trace, Real.sq_sqrt (by norm_num)]
    simp [deltaP2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hop1, hop2, hfrob1, hfrob2⟩

end ChoiceOfNorm

/-! ### 2. Experiment Design and Repaired SNR Bounds -/

section ExperimentDesign

/-- Schur complement monotonicity (Equation (72)): under `Φ ∈ PiSetStrict p K`,
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, and `rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`,
`N | N_{22} ≤ Φ | Φ_{22}`. -/
theorem schurComplement₂₂_arxQmiMat_le {p s₁ s₂ K : ℕ}
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≤ schurComplement₂₂ Φ := by
  let D₀ : Matrix (Fin (s₁ + s₂)) (Fin K) ℝ := arxDataMat Ym Um
  let N := arxQmiMat Yp Ym Um Φ
  have hN : N ∈ PiSetStrict p (s₁ + s₂) :=
    (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hΦ22_det : IsUnit Φ.toBlocks₂₂.det :=
    (isUnit_iff_isUnit_det _).mp (by simpa using hΦ.2.isUnit.neg)
  have hN22_det : IsUnit N.toBlocks₂₂.det :=
    (isUnit_iff_isUnit_det _).mp (by simpa using hN.2.isUnit.neg)
  have hΦsymm : Φ.IsSymm := hΦ.1.1
  have hΦ12 : Φ.toBlocks₁₂ᵀ = Φ.toBlocks₂₁ := by
    rw [← fromBlocks_toBlocks Φ, isSymm_fromBlocks_iff] at hΦsymm; exact hΦsymm.2.1
  have hM_eq := congr_mul_blocks Yp (-D₀) Φ
  have hN11 : N.toBlocks₁₁ =
      Φ.toBlocks₁₁ + Yp * Φ.toBlocks₂₁ + Φ.toBlocks₁₂ * Ypᵀ + Yp * Φ.toBlocks₂₂ * Ypᵀ := by
    change (fromBlocks 1 Yp 0 (-D₀) * Φ * (fromBlocks 1 Yp 0 (-D₀))ᵀ).toBlocks₁₁ = _
    rw [hM_eq, toBlocks_fromBlocks₁₁]
  have hN12 : N.toBlocks₁₂ = -((Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂) * D₀ᵀ) := by
    change (fromBlocks 1 Yp 0 (-D₀) * Φ * (fromBlocks 1 Yp 0 (-D₀))ᵀ).toBlocks₁₂ = _
    rw [hM_eq, toBlocks_fromBlocks₁₂, transpose_neg, Matrix.mul_neg]
  have hN21 : N.toBlocks₂₁ = -(D₀ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Ypᵀ)) := by
    change (fromBlocks 1 Yp 0 (-D₀) * Φ * (fromBlocks 1 Yp 0 (-D₀))ᵀ).toBlocks₂₁ = _
    rw [hM_eq, toBlocks_fromBlocks₂₁, Matrix.neg_mul]
  have hN22 : N.toBlocks₂₂ = D₀ * Φ.toBlocks₂₂ * D₀ᵀ := by
    change (fromBlocks 1 Yp 0 (-D₀) * Φ * (fromBlocks 1 Yp 0 (-D₀))ᵀ).toBlocks₂₂ = _
    rw [hM_eq, toBlocks_fromBlocks₂₂, transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
  let A : Matrix (Fin p) (Fin K) ℝ := Φ.toBlocks₁₂ + Yp * Φ.toBlocks₂₂
  have hAT : Aᵀ = Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Ypᵀ := by
    have h22 : Φ.toBlocks₂₂ᵀ = Φ.toBlocks₂₂ := by
      have hs := hΦ.1.1
      rw [← fromBlocks_toBlocks Φ, isSymm_fromBlocks_iff] at hs; exact hs.2.2.2
    simp only [A, transpose_add, transpose_mul, hΦ12, h22]
  have hN11_id : N.toBlocks₁₁ = schurComplement₂₂ Φ + A * Φ.toBlocks₂₂⁻¹ * Aᵀ := by
    rw [schurComplement₂₂_eq_inv hΦ.2, hN11, hAT]
    simp only [A, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Yp Φ.toBlocks₂₂ Φ.toBlocks₂₂⁻¹, mul_nonsing_inv _ hΦ22_det,
      Matrix.mul_one, Matrix.mul_assoc Φ.toBlocks₁₂ Φ.toBlocks₂₂⁻¹ Φ.toBlocks₂₂,
      nonsing_inv_mul _ hΦ22_det, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  let Ψ : Matrix (Fin K) (Fin K) ℝ := Φ.toBlocks₂₂⁻¹ - D₀ᵀ * (D₀ * Φ.toBlocks₂₂ * D₀ᵀ)⁻¹ * D₀
  have hschur_id : schurComplement₂₂ N = schurComplement₂₂ Φ + A * Ψ * Aᵀ := by
    rw [schurComplement₂₂_eq_inv hN.2, hN11_id, hN12, hN21, hN22, ← hAT]
    simp only [Ψ, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt (-Φ.toBlocks₂₂)
  have hR_pd : R.PosDef := hΦ.2.cfc_sqrt
  have hR_symm : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR_pd.isHermitian.eq]
  have hR_sq : R * R = -Φ.toBlocks₂₂ := CFC.sqrt_mul_sqrt_self _ hΦ.2.posSemidef.nonneg
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR_pd.isUnit
  have hRinv_symm : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR_symm]
  let M₀ : Matrix (Fin K) (Fin (s₁ + s₂)) ℝ := R * D₀ᵀ
  have hM0_gram : M₀ᵀ * M₀ = -(D₀ * Φ.toBlocks₂₂ * D₀ᵀ) := by
    calc M₀ᵀ * M₀ = D₀ * (R * R) * D₀ᵀ := by
          simp only [M₀, transpose_mul, transpose_transpose, hR_symm, Matrix.mul_assoc]
      _ = -(D₀ * Φ.toBlocks₂₂ * D₀ᵀ) := by rw [hR_sq]; simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hM0_gram_det : IsUnit (M₀ᵀ * M₀).det := by
    rw [hM0_gram, ← hN22]
    exact (isUnit_iff_isUnit_det _).mp hN.2.isUnit
  let P_M : Matrix (Fin K) (Fin K) ℝ := M₀ * (M₀ᵀ * M₀)⁻¹ * M₀ᵀ
  have hPM_symm : P_Mᵀ = P_M := by
    have hgram_symm : (M₀ᵀ * M₀)ᵀ = M₀ᵀ * M₀ := by rw [transpose_mul, transpose_transpose]
    simp only [P_M, transpose_mul, transpose_transpose, transpose_nonsing_inv, hgram_symm,
      Matrix.mul_assoc]
  have hPM_idem : P_M * P_M = P_M := by
    calc P_M * P_M = M₀ * ((M₀ᵀ * M₀)⁻¹ * (M₀ᵀ * M₀) * (M₀ᵀ * M₀)⁻¹) * M₀ᵀ := by
          simp only [P_M, Matrix.mul_assoc]
      _ = P_M := by rw [nonsing_inv_mul _ hM0_gram_det, Matrix.one_mul]
  have hnegΨ : -Ψ = (R⁻¹ * (1 - P_M)) * (R⁻¹ * (1 - P_M))ᵀ := by
    have hproj_sq : (1 - P_M) * (1 - P_M)ᵀ = 1 - P_M := by
      simp only [transpose_sub, transpose_one, hPM_symm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hPM_idem]
      abel
    have hΦ22_neg_det : IsUnit (-Φ.toBlocks₂₂).det := (isUnit_iff_isUnit_det _).mp hΦ.2.isUnit
    have hΦ22_inv : -Φ.toBlocks₂₂⁻¹ = R⁻¹ * R⁻¹ := by
      have hinv_neg : (-(R * R))⁻¹ = -(R * R)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          mul_nonsing_inv _ (by rw [hR_sq]; exact hΦ22_neg_det)]
      have hneg_eq : Φ.toBlocks₂₂ = -(R * R) := by rw [hR_sq, neg_neg]
      rw [hneg_eq, hinv_neg, neg_neg, Matrix.mul_inv_rev]
    have hD_term : D₀ᵀ * (D₀ * Φ.toBlocks₂₂ * D₀ᵀ)⁻¹ * D₀ = -(R⁻¹ * P_M * R⁻¹) := by
      have hM0_inv : R⁻¹ * M₀ = D₀ᵀ := by
        dsimp only [M₀]; rw [← Matrix.mul_assoc, nonsing_inv_mul _ hR_det, Matrix.one_mul]
      have hM0T_inv : M₀ᵀ * R⁻¹ = D₀ := by
        calc M₀ᵀ * R⁻¹ = M₀ᵀ * (R⁻¹)ᵀ := by rw [hRinv_symm]
          _ = (R⁻¹ * M₀)ᵀ := (transpose_mul _ _).symm
          _ = D₀ := by rw [hM0_inv, transpose_transpose]
      have hgram_inv_neg : (-(M₀ᵀ * M₀))⁻¹ = -(M₀ᵀ * M₀)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_nonsing_inv _ hM0_gram_det]
      have hD_neg : D₀ * Φ.toBlocks₂₂ * D₀ᵀ = -(M₀ᵀ * M₀) := by rw [hM0_gram, neg_neg]
      calc D₀ᵀ * (D₀ * Φ.toBlocks₂₂ * D₀ᵀ)⁻¹ * D₀
          = (R⁻¹ * M₀) * (-(M₀ᵀ * M₀))⁻¹ * (M₀ᵀ * R⁻¹) := by rw [hM0_inv, hM0T_inv, hD_neg]
        _ = -(R⁻¹ * P_M * R⁻¹) := by
            rw [hgram_inv_neg]; simp only [P_M, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    calc -Ψ = -Φ.toBlocks₂₂⁻¹ + D₀ᵀ * (D₀ * Φ.toBlocks₂₂ * D₀ᵀ)⁻¹ * D₀ := by
          dsimp only [Ψ]; abel
      _ = R⁻¹ * (1 - P_M) * R⁻¹ := by
          rw [hΦ22_inv, hD_term, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
      _ = R⁻¹ * ((1 - P_M) * (1 - P_M)ᵀ) * R⁻¹ := by rw [hproj_sq]
      _ = (R⁻¹ * (1 - P_M)) * (R⁻¹ * (1 - P_M))ᵀ := by
          simp only [transpose_mul, hRinv_symm, Matrix.mul_assoc]
  rw [hschur_id, Matrix.le_iff]
  have hsub_eq : schurComplement₂₂ Φ - (schurComplement₂₂ Φ + A * Ψ * Aᵀ) =
      A * (-Ψ) * Aᵀ := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [hsub_eq, hnegΨ,
    show A * ((R⁻¹ * (1 - P_M)) * (R⁻¹ * (1 - P_M))ᵀ) * Aᵀ =
      (A * (R⁻¹ * (1 - P_M)))ᴴᴴ * (A * (R⁻¹ * (1 - P_M)))ᴴ from by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
        Matrix.mul_assoc]]
  exact posSemidef_conjTranspose_mul_self _

private lemma l2_opNorm_le_of_posSemidef_le {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hle : A ≤ B) :
    open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ ‖B‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hB_psd : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add (Matrix.le_iff.mp hle)
  let RA := CFC.sqrt A
  let RB := CFC.sqrt B
  have hRA_symm : RAᵀ = RA := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hRB_symm : RBᵀ = RB := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]
  have hRA_norm : ‖RA‖ ≤ ‖RB‖ := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    have hsqA : ‖RA.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin p, ‖(RA.toEuclideanLin v) i‖ ^ 2 =
          (RA *ᵥ v.ofLp) ⬝ᵥ (RA *ᵥ v.ofLp) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRA_symm,
        Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg, dotProduct_comm]
    have hsqB : ‖RB.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin p, ‖(RB.toEuclideanLin v) i‖ ^ 2 =
          (RB *ᵥ v.ofLp) ⬝ᵥ (RB *ᵥ v.ofLp) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRB_symm,
        Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB_psd.nonneg, dotProduct_comm]
    have hq_le : v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ v.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
      have hpos := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v.ofLp
      rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hpos; exact hpos
    have hRB_v : ‖RB.toEuclideanLin v‖ ≤ ‖RB‖ * ‖v‖ := RB.l2_opNorm_mulVec v
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hsqA]
    exact hq_le.trans (hsqB ▸ pow_le_pow_left₀ (norm_nonneg _) hRB_v 2)
  have hA_sq : ‖A‖ = ‖RA‖ ^ 2 := by
    have hstar : ‖RAᵀ * RA‖ = ‖RA‖ ^ 2 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sq] using
        (CStarRing.norm_star_mul_self (x := RA))
    rw [← hstar, hRA_symm, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hB_sq : ‖B‖ = ‖RB‖ ^ 2 := by
    have hstar : ‖RBᵀ * RB‖ = ‖RB‖ ^ 2 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sq] using
        (CStarRing.norm_star_mul_self (x := RB))
    rw [← hstar, hRB_symm, CFC.sqrt_mul_sqrt_self B hB_psd.nonneg]
  rw [hA_sq, hB_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hRA_norm 2

private lemma singularValues_zero_schurComplement₂₂_le {p s₁ s₂ K : ℕ} [NeZero p]
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    (schurComplement₂₂ (arxQmiMat Yp Ym Um Φ)).toEuclideanLin.singularValues 0 ≤
      (schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 := by
  have hN := (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hk_pp : 0 < min p p := lt_min (NeZero.pos p) (NeZero.pos p)
  have hD_N := isOrderedThinSVD_canonicalThinSVD (schurComplement₂₂ (arxQmiMat Yp Ym Um Φ))
  have hD_Φ := isOrderedThinSVD_canonicalThinSVD (schurComplement₂₂ Φ)
  rw [← hD_N.singularValues_eq ⟨0, hk_pp⟩, hD_N.singularValues_zero_eq_l2_opNorm hk_pp,
    ← hD_Φ.singularValues_eq ⟨0, hk_pp⟩, hD_Φ.singularValues_zero_eq_l2_opNorm hk_pp]
  exact l2_opNorm_le_of_posSemidef_le (PiSet.schurComplement₂₂_posSemidef hN.1)
    (schurComplement₂₂_arxQmiMat_le Yp Ym Um hΦ hne hrk)

private lemma minEigenvalue_smul_one_le {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) : hA.minEigenvalue • (1 : Matrix (Fin K) (Fin K) ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hH : (A - hA.minEigenvalue • (1 : Matrix (Fin K) (Fin K) ℝ)).IsHermitian :=
    hA.sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg]
  exact hA.minEigenvalue_mul_dotProduct_le x

private lemma one_le_minEigenvalue_of_one_le {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian) (h1 : 1 ≤ A) :
    1 ≤ hA.minEigenvalue := by
  have hsub_psd : (A - 1).PosSemidef := Matrix.le_iff.mp h1
  have h0 : 0 ≤ hsub_psd.isHermitian.minEigenvalue :=
    hsub_psd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hsub_psd
  have hadd := IsHermitian.le_minEigenvalue_add isHermitian_one hsub_psd.isHermitian
  rw [IsHermitian.minEigenvalue_one] at hadd
  have hsum_eq : (1 : Matrix (Fin K) (Fin K) ℝ) + (A - 1) = A := by abel
  have heq : (isHermitian_one.add hsub_psd.isHermitian).minEigenvalue = hA.minEigenvalue := by
    congr 1
  linarith

private lemma smul_dtd_le_neg_arxQmiMat_toBlocks₂₂ {p s₁ s₂ K : ℕ} [NeZero K]
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K) :
    hΦ.2.isHermitian.minEigenvalue • ((arxDataMat Ym Um)ᵀᵀ * (arxDataMat Ym Um)ᵀ) ≤
      -(arxQmiMat Yp Ym Um Φ).toBlocks₂₂ := by
  rw [neg_arxQmiMat_toBlocks₂₂, Matrix.le_iff]
  have hle := minEigenvalue_smul_one_le hΦ.2.isHermitian
  have hcongr :
      ((arxDataMat Ym Um)ᵀᵀ * (-Φ.toBlocks₂₂ - hΦ.2.isHermitian.minEigenvalue • 1) *
        (arxDataMat Ym Um)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same (arxDataMat Ym Um)ᵀ
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] using hcongr

private lemma sqrt_mul_singularValues_le_sqrt_of_smul_le {K s : ℕ}
    {c : ℝ} (hc : 0 < c) {D : Matrix (Fin K) (Fin s) ℝ} {B : Matrix (Fin s) (Fin s) ℝ}
    (hB : B.PosDef) (hle : c • (Dᵀ * D) ≤ B) (i : Fin s) :
    Real.sqrt c * D.toEuclideanLin.singularValues i ≤
      Real.sqrt (B.toEuclideanLin.singularValues i) := by
  let R : Matrix (Fin s) (Fin s) ℝ := CFC.sqrt B
  have hR_pd : R.PosDef := hB.cfc_sqrt
  have hR_symm : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR_pd.isHermitian.eq]
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hnorm_le (x : EuclideanSpace ℝ (Fin s)) :
      ‖D.toEuclideanLin x‖ ≤ (Real.sqrt c)⁻¹ * ‖R.toEuclideanLin x‖ := by
    have hsqD : ‖D.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ (Dᵀ * D) *ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ j : Fin K, ‖(D.toEuclideanLin x) j‖ ^ 2 =
          (D *ᵥ x.ofLp) ⬝ᵥ (D *ᵥ x.ofLp) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    have hsqR : ‖R.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ B *ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ j : Fin s, ‖(R.toEuclideanLin x) j‖ ^ 2 =
          (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm,
        Matrix.mulVec_mulVec, hR_sq, dotProduct_comm]
    have hq_le : c * (x.ofLp ⬝ᵥ (Dᵀ * D) *ᵥ x.ofLp) ≤ x.ofLp ⬝ᵥ B *ᵥ x.ofLp := by
      have hpos := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hpos
      exact hpos
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hsc_pos.le)
      (norm_nonneg _))).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hc.le, hsqD, hsqR]
    exact (le_inv_mul_iff₀ hc).mpr hq_le
  have hsv := LinearMap.singularValues_le_mul_of_norm_apply_le hnorm_le i.1
  rw [hB.posSemidef.singularValues_cfc_sqrt i.1] at hsv
  calc Real.sqrt c * D.toEuclideanLin.singularValues i.1
      ≤ Real.sqrt c * ((Real.sqrt c)⁻¹ * Real.sqrt (B.toEuclideanLin.singularValues i.1)) :=
        mul_le_mul_of_nonneg_left hsv hsc_pos.le
    _ = Real.sqrt (B.toEuclideanLin.singularValues i.1) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsc_pos.ne', one_mul]

/-- **General Proposition 17** (without precision-scaling specialization):
under `[NeZero p]`, `[NeZero (s₁ + s₂)]`, `[NeZero K]`, `Φ ∈ PiSetStrict p K`,
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, and `rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`,
`rad 𝓩_s(N) ≤ (√(σ_1(Φ|Φ_{22}) / λ_min(-Φ_{22})) / σ_s([Y_-ᵀ  U_-ᵀ])) * g(1)`. -/
theorem prop_snr_1_general {p s₁ s₂ K : ℕ} [NeZero p] [NeZero (s₁ + s₂)] [NeZero K]
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    let N := arxQmiMat Yp Ym Um Φ
    let D := (arxDataMat Ym Um)ᵀ
    Metric.seminormChebyshevRadius N_norm.toMatrixSeminorm (qmiSet p (s₁ + s₂) N) ≤
      (Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 /
          hΦ.2.isHermitian.minEigenvalue) /
          D.toEuclideanLin.singularValues (s₁ + s₂ - 1)) *
        matrixGauge N_norm (fun _ ↦ 1) := by
  intro N D
  let s := s₁ + s₂
  let μ := hΦ.2.isHermitian.minEigenvalue
  have hμ_pos : 0 < μ := hΦ.2.minEigenvalue_pos
  have hN : N ∈ PiSetStrict p s := (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hQN_psd : (schurComplement₂₂ N).PosSemidef := PiSet.schurComplement₂₂_posSemidef hN.1
  have hDN_pd : (-N.toBlocks₂₂).PosDef := hN.2
  have hQ_le := singularValues_zero_schurComplement₂₂_le Yp Ym Um hΦ hne hrk
  have hσD_le : Real.sqrt μ * D.toEuclideanLin.singularValues (s - 1) ≤
      Real.sqrt ((-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1)) :=
    sqrt_mul_singularValues_le_sqrt_of_smul_le hμ_pos hDN_pd
      (smul_dtd_le_neg_arxQmiMat_toBlocks₂₂ Yp Ym Um hΦ)
      ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.one_pos⟩
  have hσD_pos : 0 < D.toEuclideanLin.singularValues (s - 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, hrk]
    exact Nat.sub_lt (NeZero.pos s) Nat.one_pos
  have hμ_D_pos : 0 < Real.sqrt μ * D.toEuclideanLin.singularValues (s - 1) :=
    mul_pos (Real.sqrt_pos.mpr hμ_pos) hσD_pos
  have hcoord (i : Fin (min s p)) :
      (singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ *
        singularValuesPad (min s p) (CFC.sqrt (schurComplement₂₂ N))) i ≤
      (Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
          D.toEuclideanLin.singularValues (s - 1)) * (1 : Fin (min s p) → ℝ) i := by
    rw [Pi.mul_apply, Pi.one_apply, mul_one]
    have hL_bound : singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ i ≤
        (Real.sqrt ((-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1)))⁻¹ := by
      open scoped Matrix.Norms.L2Operator in
      have hsv_le : singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ i ≤
          (Real.sqrt hDN_pd.isHermitian.minEigenvalue)⁻¹ := by
        rw [singularValuesPad_apply]
        calc (CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues i.1
            ≤ (CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues 0 :=
              LinearMap.singularValues_antitone _ (Nat.zero_le _)
          _ = ‖(CFC.sqrt (-N.toBlocks₂₂))⁻¹‖ := by
              rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, l2_opNorm_def]
              rfl
          _ = (Real.sqrt hDN_pd.isHermitian.minEigenvalue)⁻¹ := hDN_pd.l2_opNorm_inv_cfc_sqrt
      have hB_eq : (-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1) =
          hDN_pd.isHermitian.minEigenvalue := by
        have hB_det : IsUnit (-N.toBlocks₂₂).det := (isUnit_iff_isUnit_det _).mp hDN_pd.isUnit
        have hB_rk : (-N.toBlocks₂₂).rank = s := le_antisymm
          (by simpa using (-N.toBlocks₂₂).rank_le_card_height) (by
            have h1 := Matrix.rank_mul_le_right (-N.toBlocks₂₂)⁻¹ (-N.toBlocks₂₂)
            rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.rank_one, Fintype.card_fin] at h1
            exact h1)
        have hminsv : (-N.toBlocks₂₂).minNonzeroSingularValue =
            (-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1) := by
          simp [minNonzeroSingularValue_def, hB_rk, (NeZero.pos s).ne']
        have hR_pd : (CFC.sqrt (-N.toBlocks₂₂)).PosDef := hDN_pd.cfc_sqrt
        have hRinv_symm : (CFC.sqrt (-N.toBlocks₂₂))⁻¹ᵀ = (CFC.sqrt (-N.toBlocks₂₂))⁻¹ := by
          rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, hR_pd.isHermitian.eq]
        have hstar : ‖(CFC.sqrt (-N.toBlocks₂₂))⁻¹ᵀ * (CFC.sqrt (-N.toBlocks₂₂))⁻¹‖ =
            ‖(CFC.sqrt (-N.toBlocks₂₂))⁻¹‖ ^ 2 := by
          simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, sq] using
            (CStarRing.norm_star_mul_self (x := (CFC.sqrt (-N.toBlocks₂₂))⁻¹))
        have hmin_sv_pos : 0 < (-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1) :=
          Real.sqrt_pos.mp (hμ_D_pos.trans_le hσD_le)
        have hpinv_eq : ((-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1))⁻¹ =
            (hDN_pd.isHermitian.minEigenvalue)⁻¹ := by
          have h1 : ((-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1))⁻¹ =
              ((Real.sqrt hDN_pd.isHermitian.minEigenvalue) ^ 2)⁻¹ := by
            rw [← hminsv, ← l2_opNorm_pinv_eq_inv_minNonzeroSingularValue,
              hDN_pd.isUnit.pinv_eq_inv]
            conv_lhs => rw [← CFC.sqrt_mul_sqrt_self (-N.toBlocks₂₂) hDN_pd.posSemidef.nonneg]
            rw [Matrix.mul_inv_rev]
            nth_rw 1 [← hRinv_symm]
            rw [hstar, hDN_pd.l2_opNorm_inv_cfc_sqrt, inv_pow]
          have hmin_eig_nonneg : 0 ≤ hDN_pd.isHermitian.minEigenvalue := by
            by_contra! hneg
            have hsq0 : Real.sqrt hDN_pd.isHermitian.minEigenvalue = 0 :=
              Real.sqrt_eq_zero_of_nonpos hneg.le
            rw [hsq0, zero_pow two_ne_zero, _root_.inv_zero] at h1
            exact (inv_pos.mpr hmin_sv_pos).ne' h1
          rwa [Real.sq_sqrt hmin_eig_nonneg] at h1
        exact inv_inj.mp hpinv_eq
      rwa [hB_eq]
    have hR_bound : singularValuesPad (min s p) (CFC.sqrt (schurComplement₂₂ N)) i ≤
        Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) := by
      rw [singularValuesPad_apply, hQN_psd.singularValues_cfc_sqrt i.1]
      exact Real.sqrt_le_sqrt ((LinearMap.singularValues_antitone _ (Nat.zero_le i.1)).trans hQ_le)
    calc singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ i *
          singularValuesPad (min s p) (CFC.sqrt (schurComplement₂₂ N)) i
        ≤ (Real.sqrt ((-N.toBlocks₂₂).toEuclideanLin.singularValues (s - 1)))⁻¹ *
            Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) :=
          mul_le_mul hL_bound hR_bound (singularValuesPad_nonneg _ _ i)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt μ * D.toEuclideanLin.singularValues (s - 1))⁻¹ *
            Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hμ_D_pos hσD_le) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
            D.toEuclideanLin.singularValues (s - 1) := by
          rw [Real.sqrt_div ((schurComplement₂₂ Φ).toEuclideanLin.singularValues_nonneg 0)]
          ring
  rw [arx_chebyshevRadius N_norm Yp Ym Um hΦ hne hrk]
  have hnonneg : ∀ i, 0 ≤ (singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ *
      singularValuesPad (min s p) (CFC.sqrt (schurComplement₂₂ N))) i :=
    fun i ↦ mul_nonneg (singularValuesPad_nonneg _ _ i) (singularValuesPad_nonneg _ _ i)
  have hc_nonneg : 0 ≤ Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
      D.toEuclideanLin.singularValues (s - 1) :=
    div_nonneg (Real.sqrt_nonneg _) hσD_pos.le
  calc matrixGauge N_norm
        (singularValuesPad (min s p) (CFC.sqrt (-N.toBlocks₂₂))⁻¹ *
          singularValuesPad (min s p) (CFC.sqrt (schurComplement₂₂ N)))
      ≤ matrixGauge N_norm
          ((Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
            D.toEuclideanLin.singularValues (s - 1)) • (fun _ : Fin (min s p) ↦ 1)) := by
        refine (isSymmetricGauge_matrixGauge N_norm).apply_le_of_abs_le fun i ↦ ?_
        rw [Pi.abs_apply, Pi.abs_apply, abs_of_nonneg (hnonneg i), Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg (mul_nonneg hc_nonneg zero_le_one)]
        exact hcoord i
    _ = (Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
          D.toEuclideanLin.singularValues (s - 1)) * matrixGauge N_norm (fun _ ↦ 1) := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg hc_nonneg]

/-- **Repaired Proposition 17**: under `[NeZero p]`, `[NeZero (s₁ + s₂)]`,
`Φ ∈ PiSetStrict p K`, `(dataConsistentSet Yp Ym Um Φ).Nonempty`,
`rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`, and the noise-precision scaling hypothesis `1 ≤ -Φ.toBlocks₂₂`
(e.g. `Φ_{22} = -I`), `rad 𝓩_s(N) ≤ (√(σ_1(Φ|Φ_{22})) / σ_s([Y_-ᵀ  U_-ᵀ])) * g(1)`. -/
theorem prop_snr_1 {p s₁ s₂ K : ℕ} [NeZero p] [NeZero (s₁ + s₂)]
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hΦ22_scale : 1 ≤ -Φ.toBlocks₂₂)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂) :
    let N := arxQmiMat Yp Ym Um Φ
    let D := (arxDataMat Ym Um)ᵀ
    Metric.seminormChebyshevRadius N_norm.toMatrixSeminorm (qmiSet p (s₁ + s₂) N) ≤
      (Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) /
          D.toEuclideanLin.singularValues (s₁ + s₂ - 1)) *
        matrixGauge N_norm (fun _ ↦ 1) := by
  have hK_pos : 0 < K := by
    have hle : s₁ + s₂ ≤ K := by
      rw [← hrk]
      simpa using (arxDataMat Ym Um)ᵀ.rank_le_card_height
    exact lt_of_lt_of_le (NeZero.pos (s₁ + s₂)) hle
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hgen := prop_snr_1_general N_norm Yp Ym Um hΦ hne hrk
  have hμ : 1 ≤ hΦ.2.isHermitian.minEigenvalue :=
    one_le_minEigenvalue_of_one_le hΦ.2.isHermitian hΦ22_scale
  have hdiv_le : (schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 /
      hΦ.2.isHermitian.minEigenvalue ≤
      (schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 :=
    div_le_self ((schurComplement₂₂ Φ).toEuclideanLin.singularValues_nonneg 0) hμ
  have hD_nonneg : 0 ≤ (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues (s₁ + s₂ - 1) :=
    (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues_nonneg _
  have hgauge_nonneg : 0 ≤ matrixGauge N_norm (fun _ ↦ 1) := apply_nonneg _ _
  exact hgen.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hdiv_le) hD_nonneg) hgauge_nonneg)

/-- **General Proposition 18** (without precision-scaling specialization):
under `[NeZero p]`, `[NeZero (s₁ + s₂)]`, `[NeZero K]`, `Φ ∈ PiSetStrict p K`,
`(dataConsistentSet Yp Ym Um Φ).Nonempty`, `rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`, `N|N_{22} ≠ 0`, and
`IsNormalized N_norm`,
`rad_in 𝓩_s(N) ≤ √(σ_1(Φ|Φ_{22}) / λ_min(-Φ_{22})) / σ_1([Y_-ᵀ  U_-ᵀ])`. -/
theorem prop_snr_2_general {p s₁ s₂ K : ℕ} [NeZero p] [NeZero (s₁ + s₂)] [NeZero K]
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (hNorm : IsNormalized N_norm)
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (hS : schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0) :
    let N := arxQmiMat Yp Ym Um Φ
    let D := (arxDataMat Ym Um)ᵀ
    Metric.seminormInradius N_norm.toMatrixSeminorm (qmiSet p (s₁ + s₂) N) (qmiCenter N) ≤
      Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 /
          hΦ.2.isHermitian.minEigenvalue) /
        D.toEuclideanLin.singularValues 0 := by
  intro N D
  let s := s₁ + s₂
  let μ := hΦ.2.isHermitian.minEigenvalue
  have hμ_pos : 0 < μ := hΦ.2.minEigenvalue_pos
  have hN : N ∈ PiSetStrict p s := (arxQmiMat_mem_piSetStrict_iff Yp Ym Um hΦ hne).mpr hrk
  have hQN_psd : (schurComplement₂₂ N).PosSemidef := PiSet.schurComplement₂₂_posSemidef hN.1
  have hDN_pd : (-N.toBlocks₂₂).PosDef := hN.2
  rw [arx_seminormInradius N_norm hNorm Yp Ym Um hΦ hne hrk hS]
  have hσ_star_le : (CFC.sqrt (schurComplement₂₂ N)).minNonzeroSingularValue ≤
      Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) := by
    rw [hQN_psd.minNonzeroSingularValue_cfc_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have hle1 : (schurComplement₂₂ N).minNonzeroSingularValue ≤
        (schurComplement₂₂ N).toEuclideanLin.singularValues 0 := by
      rw [minNonzeroSingularValue_def]
      split_ifs with h0
      · exact (schurComplement₂₂ N).toEuclideanLin.singularValues_nonneg 0
      · exact LinearMap.singularValues_antitone _ (Nat.zero_le _)
    exact hle1.trans (singularValues_zero_schurComplement₂₂_le Yp Ym Um hΦ hne hrk)
  have hσ1_le : Real.sqrt μ * D.toEuclideanLin.singularValues 0 ≤
      Real.sqrt ((-N.toBlocks₂₂).toEuclideanLin.singularValues 0) :=
    sqrt_mul_singularValues_le_sqrt_of_smul_le hμ_pos hDN_pd
      (smul_dtd_le_neg_arxQmiMat_toBlocks₂₂ Yp Ym Um hΦ) 0
  have hσ1_pos : 0 < D.toEuclideanLin.singularValues 0 := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, hrk]
    exact NeZero.pos s
  have hμ_D_pos : 0 < Real.sqrt μ * D.toEuclideanLin.singularValues 0 :=
    mul_pos (Real.sqrt_pos.mpr hμ_pos) hσ1_pos
  have hinv_le :
      (CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (s - 1) ≤
        (Real.sqrt μ * D.toEuclideanLin.singularValues 0)⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    let last : Fin (Fintype.card (Fin s)) :=
      ⟨s - 1, by simpa using Nat.sub_lt (NeZero.pos s) Nat.one_pos⟩
    have hinv_eq : (CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (s - 1) =
        (Real.sqrt hDN_pd.isHermitian.maxEigenvalue)⁻¹ := by
      rw [hDN_pd.singularValues_inv_cfc_sqrt last]
      simpa [last] using congrArg (fun x ↦ (Real.sqrt x)⁻¹)
        (Matrix.IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last hDN_pd.isHermitian).symm
    have h0_eq : (-N.toBlocks₂₂).toEuclideanLin.singularValues 0 =
        hDN_pd.isHermitian.maxEigenvalue := by
      rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
      exact hDN_pd.posSemidef.l2_opNorm_eq_maxEigenvalue
    rw [hinv_eq, ← h0_eq]
    exact inv_anti₀ hμ_D_pos hσ1_le
  calc (CFC.sqrt (schurComplement₂₂ N)).minNonzeroSingularValue *
        (CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues (s - 1)
      ≤ Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) *
          (Real.sqrt μ * D.toEuclideanLin.singularValues 0)⁻¹ :=
        mul_le_mul hσ_star_le hinv_le
          ((CFC.sqrt (-N.toBlocks₂₂))⁻¹.toEuclideanLin.singularValues_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 / μ) /
          D.toEuclideanLin.singularValues 0 := by
        rw [Real.sqrt_div ((schurComplement₂₂ Φ).toEuclideanLin.singularValues_nonneg 0)]
        ring

/-- **Repaired Proposition 18**: under `[NeZero p]`, `[NeZero (s₁ + s₂)]`,
`Φ ∈ PiSetStrict p K`, `(dataConsistentSet Yp Ym Um Φ).Nonempty`, `1 ≤ -Φ.toBlocks₂₂`,
`rank [Y_-ᵀ  U_-ᵀ] = s₁ + s₂`, `N|N_{22} ≠ 0`, and `IsNormalized N_norm`,
`rad_in 𝓩_s(N) ≤ √(σ_1(Φ|Φ_{22})) / σ_1([Y_-ᵀ  U_-ᵀ])`. -/
theorem prop_snr_2 {p s₁ s₂ K : ℕ} [NeZero p] [NeZero (s₁ + s₂)]
    (N_norm : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin (s₁ + s₂))))
    (hNorm : IsNormalized N_norm)
    (Yp : Matrix (Fin p) (Fin K) ℝ) (Ym : Matrix (Fin s₁) (Fin K) ℝ)
    (Um : Matrix (Fin s₂) (Fin K) ℝ)
    {Φ : Matrix (Fin p ⊕ Fin K) (Fin p ⊕ Fin K) ℝ} (hΦ : Φ ∈ PiSetStrict p K)
    (hne : (dataConsistentSet Yp Ym Um Φ).Nonempty)
    (hΦ22_scale : 1 ≤ -Φ.toBlocks₂₂)
    (hrk : (arxDataMat Ym Um)ᵀ.rank = s₁ + s₂)
    (hS : schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0) :
    let N := arxQmiMat Yp Ym Um Φ
    let D := (arxDataMat Ym Um)ᵀ
    Metric.seminormInradius N_norm.toMatrixSeminorm (qmiSet p (s₁ + s₂) N) (qmiCenter N) ≤
      Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) /
        D.toEuclideanLin.singularValues 0 := by
  have hK_pos : 0 < K := by
    have hle : s₁ + s₂ ≤ K := by
      rw [← hrk]
      simpa using (arxDataMat Ym Um)ᵀ.rank_le_card_height
    exact lt_of_lt_of_le (NeZero.pos (s₁ + s₂)) hle
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hgen := prop_snr_2_general N_norm hNorm Yp Ym Um hΦ hne hrk hS
  have hμ : 1 ≤ hΦ.2.isHermitian.minEigenvalue :=
    one_le_minEigenvalue_of_one_le hΦ.2.isHermitian hΦ22_scale
  have hdiv_le : (schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 /
      hΦ.2.isHermitian.minEigenvalue ≤
      (schurComplement₂₂ Φ).toEuclideanLin.singularValues 0 :=
    div_le_self ((schurComplement₂₂ Φ).toEuclideanLin.singularValues_nonneg 0) hμ
  have hD_nonneg : 0 ≤ (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues 0 :=
    (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues_nonneg 0
  exact hgen.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hdiv_le) hD_nonneg)

/-- `1 × 1` counterexample to the unguarded statements of Propositions 17 and 18
when `1 ≤ -Φ_{22}` is omitted: taking `p = 1`, `s₁ = 1`, `s₂ = 0`, `K = 1`,
`Φ = diag(1, -1/4) ∈ PiSetStrict 1 1`, `Y_+ = 0`, `Y_- = I_1`, `U_- = 0`, we have `N = Φ`,
`σ_1([Y_-ᵀ U_-ᵀ]) = σ_1(I_1) = 1`, `√(σ_1(Φ|Φ_{22})) = 1`, while
`rad 𝓩_1(N) = rad_in 𝓩_1(N) = 2 > 1`. -/
theorem exists_counterexample_prop_snr_1_and_2 :
    ∃ (Yp : Matrix (Fin 1) (Fin 1) ℝ) (Ym : Matrix (Fin 1) (Fin 1) ℝ)
      (Um : Matrix (Fin 0) (Fin 1) ℝ) (Φ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      Φ ∈ PiSetStrict 1 1 ∧
        (dataConsistentSet Yp Ym Um Φ).Nonempty ∧
        (arxDataMat Ym Um)ᵀ.rank = 1 + 0 ∧
        schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0 ∧
        Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) /
            (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues 0 *
          matrixGauge (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
            (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 1) = 1 ∧
        Metric.seminormChebyshevRadius (opSeminorm 1 1) (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)) = 2 ∧
        Metric.seminormInradius (opSeminorm 1 1) (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ))
          (qmiCenter (arxQmiMat Yp Ym Um Φ)) = 2 := by
  let Φ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 0 0 (-((1 / 4 : ℝ) • 1))
  let Yp : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Ym : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Um : Matrix (Fin 0) (Fin 1) ℝ := 0
  have hschur : schurComplement₂₂ Φ = 1 := by
    rw [schurComplement₂₂_fromBlocks]; simp
  have h22_unit : IsUnit (-((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
    rw [isUnit_iff_isUnit_det]; simp
  have hΦ : Φ ∈ PiSetStrict 1 1 :=
    mem_piSetStrict_of_posDef
      (isSymm_fromBlocks_iff.mpr
        ⟨isSymm_one, transpose_zero, transpose_zero, IsSymm.neg (isSymm_one.smul _)⟩)
      (by simp only [Φ, toBlocks_fromBlocks₂₂, neg_neg]; exact PosDef.one.smul (by norm_num))
      (by
        have h22 : Φ.toBlocks₂₂ = -((1 / 4 : ℝ) • 1) := by simp [Φ]
        rw [h22, ← h22_unit.pinv_eq_inv, ← h22, ← schurComplement₂₂_def, hschur]
        exact PosSemidef.one)
  have hD_eq : arxDataMat Ym Um = 1 := by
    ext i j; fin_cases i; fin_cases j
    change (fromRows Ym Um) (finSumFinEquiv.symm ⟨0, Nat.one_pos⟩) 0 = 1
    rw [show (finSumFinEquiv.symm (⟨0, Nat.one_pos⟩ : Fin (1 + 0))) = Sum.inl 0 from by decide]
    simp [Ym]
  have hrk : (arxDataMat Ym Um)ᵀ.rank = 1 + 0 := by rw [hD_eq, transpose_one, Matrix.rank_one]; simp
  have hN_eq : arxQmiMat Yp Ym Um Φ = Φ := by
    change fromBlocks 1 Yp 0 (-arxDataMat Ym Um) * Φ *
      (fromBlocks 1 Yp 0 (-arxDataMat Ym Um))ᵀ = Φ
    rw [hD_eq, congr_mul_blocks]
    ext (i | i) (j | j) <;>
      simp [Φ, Yp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  have hcenter0 : qmiCenter Φ = 0 := by simp [qmiCenter_def, Φ]
  have hne : (dataConsistentSet Yp Ym Um Φ).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [mem_dataConsistentSet_iff_mem_qmiSet, hN_eq,
      show (arxParamMat (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ))ᵀ =
        arxParamPairEquiv 1 1 0 0 from rfl, map_zero, ← hcenter0]
    exact qmiCenter_mem_qmiSet hΦ
  have hS_ne : schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) ≠ 0 := by
    rw [hN_eq, hschur]; intro h0; simpa using congrFun (congrFun h0 0) 0
  have hsqrtQ : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    CFC.sqrt_unique (Matrix.mul_one 1) PosSemidef.one.nonneg
  have hsqrtD : CFC.sqrt (-Φ.toBlocks₂₂) = (1 / 2 : ℝ) • 1 := by
    have h22 : -Φ.toBlocks₂₂ = (1 / 4 : ℝ) • 1 := by simp [Φ]
    rw [h22]
    refine CFC.sqrt_unique ?_ (PosSemidef.one.smul (by norm_num)).nonneg
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hinvD : (CFC.sqrt (-Φ.toBlocks₂₂))⁻¹ = (2 : ℝ) • 1 := by
    rw [hsqrtD]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have h1_norm : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    change ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1
    exact norm_one
  have h2_norm :
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin.singularValues 0 = 2 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    change ‖(2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_one, mul_one]
  have hrhs :
      Real.sqrt ((schurComplement₂₂ Φ).toEuclideanLin.singularValues 0) /
          (arxDataMat Ym Um)ᵀ.toEuclideanLin.singularValues 0 *
        matrixGauge (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 1) = 1 := by
    rw [hschur, hD_eq, transpose_one, h1_norm, Real.sqrt_one, div_one, one_mul, matrixGauge_opNorm]
    change ‖(fun _ : Fin (min 1 1) ↦ (1 : ℝ))‖ = 1
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
    · calc (1 : ℝ) = ‖(1 : ℝ)‖ := by simp
        _ ≤ ‖(fun _ : Fin (min 1 1) ↦ (1 : ℝ))‖ :=
          norm_le_pi_norm (fun _ : Fin (min 1 1) ↦ (1 : ℝ)) ⟨0, Nat.one_pos⟩
  have hrad :
      Metric.seminormChebyshevRadius (opSeminorm 1 1) (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)) = 2 := by
    rw [hN_eq, opSeminorm_def, th_1_rad _ hΦ, hschur, hsqrtQ, hinvD, matrixGauge_opNorm]
    let idx0 : Fin (min 1 1) := ⟨0, Nat.one_pos⟩
    have h0 : (singularValuesPad (min 1 1) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        singularValuesPad (min 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) idx0 = 2 := by
      rw [Pi.mul_apply, singularValuesPad_apply, singularValuesPad_apply, h2_norm, h1_norm, mul_one]
    change ‖singularValuesPad (min 1 1) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      singularValuesPad (min 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 2
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i
      change ‖(singularValuesPad (min 1 1) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        singularValuesPad (min 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) idx0‖ ≤ 2
      rw [h0, Real.norm_of_nonneg (by norm_num)]
    · calc (2 : ℝ) = ‖(singularValuesPad (min 1 1) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            singularValuesPad (min 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) idx0‖ := by
            rw [h0, Real.norm_of_nonneg (by norm_num)]
        _ ≤ ‖singularValuesPad (min 1 1) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            singularValuesPad (min 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ :=
            norm_le_pi_norm _ idx0
  have hrad_in : Metric.seminormInradius (opSeminorm 1 1) (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ))
      (qmiCenter (arxQmiMat Yp Ym Um Φ)) = 2 := by
    have hNorm : IsNormalized (TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
      isNormalized_opNorm (by simp)
    rw [hN_eq, opSeminorm_def, th_2_of_isNormalized hΦ (by rwa [← hN_eq]) _ hNorm,
      hschur, hsqrtQ, hinvD]
    have hmin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).minNonzeroSingularValue = 1 := by
      rw [minNonzeroSingularValue_def, Matrix.rank_one, Fintype.card_fin]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, h1_norm]
    rw [hmin1, one_mul, h2_norm]
  exact ⟨Yp, Ym, Um, Φ, hΦ, hne, hrk, hS_ne, hrhs, hrad, hrad_in⟩

/-- `1 × 1` singleton-collapse counterexample explaining why `schurComplement₂₂ N ≠ 0` is required
in `prop_snr_2` / `prop_snr_2_general`: taking `Φ = diag(0, -1) ∈ PiSetStrict 1 1`, `Y_+ = 0`,
`Y_- = I_1`, `U_- = 0`, all standing hypotheses (`1 ≤ -Φ_{22}`, nonemptiness, full column rank)
hold, yet `𝓩_1(N) = {0}` is a singleton so the admissible inner-ball radius set is `[0, ∞)`
(unbounded above). -/
theorem exists_counterexample_prop_snr_2_singleton :
    ∃ (Yp : Matrix (Fin 1) (Fin 1) ℝ) (Ym : Matrix (Fin 1) (Fin 1) ℝ)
      (Um : Matrix (Fin 0) (Fin 1) ℝ) (Φ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      Φ ∈ PiSetStrict 1 1 ∧
        1 ≤ -Φ.toBlocks₂₂ ∧
        (dataConsistentSet Yp Ym Um Φ).Nonempty ∧
        (arxDataMat Ym Um)ᵀ.rank = 1 + 0 ∧
        schurComplement₂₂ (arxQmiMat Yp Ym Um Φ) = 0 ∧
        ¬ BddAbove {ρ : ℝ | 0 ≤ ρ ∧
          Metric.seminormClosedBall (opSeminorm 1 1) (qmiCenter (arxQmiMat Yp Ym Um Φ)) ρ ∩
            (affineSpan ℝ (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)) :
              Set (Matrix (Fin 1) (Fin 1) ℝ)) ⊆
            qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)} := by
  let Φ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 0 0 (-1)
  let Yp : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Ym : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Um : Matrix (Fin 0) (Fin 1) ℝ := 0
  have hschur : schurComplement₂₂ Φ = 0 := by
    rw [schurComplement₂₂_fromBlocks]; simp
  have h22_unit : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one.neg
  have hΦ : Φ ∈ PiSetStrict 1 1 :=
    mem_piSetStrict_of_posDef
      (isSymm_fromBlocks_iff.mpr ⟨isSymm_zero, rfl, rfl, IsSymm.neg isSymm_one⟩)
      (by simp only [Φ, toBlocks_fromBlocks₂₂, neg_neg]; exact PosDef.one)
      (by
        have h22 : Φ.toBlocks₂₂ = -1 := by simp [Φ]
        rw [h22, ← h22_unit.pinv_eq_inv, ← h22, ← schurComplement₂₂_def, hschur]
        exact PosSemidef.zero)
  have hscale : 1 ≤ -Φ.toBlocks₂₂ := by
    simp only [Φ, toBlocks_fromBlocks₂₂, neg_neg, le_rfl]
  have hD_eq : arxDataMat Ym Um = 1 := by
    ext i j; fin_cases i; fin_cases j
    change (fromRows Ym Um) (finSumFinEquiv.symm ⟨0, Nat.one_pos⟩) 0 = 1
    rw [show (finSumFinEquiv.symm (⟨0, Nat.one_pos⟩ : Fin (1 + 0))) = Sum.inl 0 from by decide]
    simp [Ym]
  have hrk : (arxDataMat Ym Um)ᵀ.rank = 1 + 0 := by rw [hD_eq, transpose_one, Matrix.rank_one]; simp
  have hN_eq : arxQmiMat Yp Ym Um Φ = Φ := by
    change fromBlocks 1 Yp 0 (-arxDataMat Ym Um) * Φ *
      (fromBlocks 1 Yp 0 (-arxDataMat Ym Um))ᵀ = Φ
    rw [hD_eq, congr_mul_blocks]
    ext (i | i) (j | j) <;>
      simp [Φ, Yp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  have hcenter0 : qmiCenter Φ = 0 := by simp [qmiCenter_def, Φ]
  have hne : (dataConsistentSet Yp Ym Um Φ).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [mem_dataConsistentSet_iff_mem_qmiSet, hN_eq,
      show (arxParamMat (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ))ᵀ =
        arxParamPairEquiv 1 1 0 0 from rfl, map_zero, ← hcenter0]
    exact qmiCenter_mem_qmiSet hΦ
  have hZ_eq : qmiSet 1 1 (arxQmiMat Yp Ym Um Φ) = {0} := by
    rw [hN_eq, qmiSet_eq_vadd_contraction_image hΦ, hcenter0, hschur, CFC.sqrt_zero]
    ext W
    simp only [Set.mem_vadd_set, Set.mem_image, Set.mem_ofPred_eq, vadd_eq_add, zero_add,
      Matrix.mul_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨_, _, hW⟩, hW'⟩ ↦ hW'.symm.trans hW.symm,
      fun hW ↦ ⟨0, ⟨0, by simp, rfl⟩, hW.symm⟩⟩
  have hcenter_eq : qmiCenter (arxQmiMat Yp Ym Um Φ) = 0 := by
    rw [hN_eq, hcenter0]
  have hset_eq : {ρ : ℝ | 0 ≤ ρ ∧
      Metric.seminormClosedBall (opSeminorm 1 1) (qmiCenter (arxQmiMat Yp Ym Um Φ)) ρ ∩
        (affineSpan ℝ (qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)) : Set (Matrix (Fin 1) (Fin 1) ℝ)) ⊆
        qmiSet 1 1 (arxQmiMat Yp Ym Um Φ)} = Set.Ici 0 := by
    rw [hZ_eq, hcenter_eq]
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _ X ⟨_, hX⟩
    have hspan :
        (affineSpan ℝ ({0} : Set (Matrix (Fin 1) (Fin 1) ℝ)) :
          Set (Matrix (Fin 1) (Fin 1) ℝ)) = {0} := by simp
    rwa [hspan] at hX
  refine ⟨Yp, Ym, Um, Φ, hΦ, hscale, hne, hrk, by rw [hN_eq, hschur], ?_⟩
  rw [hset_eq]
  rintro ⟨B, hB⟩
  have h1 : max B 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    simp only [Set.mem_Ici]; linarith [le_max_right B 0]
  linarith [hB h1, le_max_left B 0]

end ExperimentDesign

/-! ### 3. Concrete Noise-Model Witnesses from Examples 1 & 2 -/

section ApplicationWitnesses

/-- Noise QMI matrix `Φ ∈ ℝ^{(1 + 4) × (1 + 4)}` from Section 4.6 Example 1 (mass-spring-damper
system, lines 1205–1207): `Φ_{11} = 0`, `Φ_{22} = -I_4`, `Φ_{12} = 0.005 [1  1  1  1]`. -/
@[expose]
def msdNoisePi : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ :=
  fromBlocks 0 (Matrix.of fun _ _ ↦ 0.005) (Matrix.of fun _ _ ↦ 0.005) (-1)

/-- `msdNoisePi` belongs to `PiSetStrict 1 4`, satisfies `1 ≤ -msdNoisePi.toBlocks₂₂`, and has
positive Schur complement `schurComplement₂₂ msdNoisePi = 10^{-4} I_1`. -/
theorem msdNoisePi_mem_piSetStrict :
    msdNoisePi ∈ PiSetStrict 1 4 ∧
      1 ≤ -msdNoisePi.toBlocks₂₂ ∧
      schurComplement₂₂ msdNoisePi = (1e-4 : ℝ) • 1 := by
  have h1_unit : IsUnit (-1 : Matrix (Fin 4) (Fin 4) ℝ) := isUnit_one.neg
  have hpinv : (-1 : Matrix (Fin 4) (Fin 4) ℝ).pinv = -1 := by
    rw [Matrix.IsUnit.pinv_eq_inv h1_unit]
    refine Matrix.inv_eq_right_inv ?_
    simp
  have hschur : schurComplement₂₂ msdNoisePi = (1e-4 : ℝ) • 1 := by
    rw [msdNoisePi, schurComplement₂₂_fromBlocks, hpinv]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  have h22 : msdNoisePi.toBlocks₂₂ = -1 := by simp [msdNoisePi]
  have hmem : msdNoisePi ∈ PiSetStrict 1 4 :=
    mem_piSetStrict_of_posDef
      (isSymm_fromBlocks_iff.mpr ⟨isSymm_zero, rfl, rfl, IsSymm.neg isSymm_one⟩)
      (by simp only [msdNoisePi, toBlocks_fromBlocks₂₂, neg_neg]; exact PosDef.one)
      (by
        rw [h22, ← h1_unit.pinv_eq_inv, ← h22, ← schurComplement₂₂_def, hschur]
        exact PosSemidef.one.smul (by norm_num))
  have hscale : 1 ≤ -msdNoisePi.toBlocks₂₂ := by
    simp only [msdNoisePi, toBlocks_fromBlocks₂₂, neg_neg, le_rfl]
  exact ⟨hmem, hscale, hschur⟩

/-- Noise QMI matrix `Φ ∈ ℝ^{(3 + 10) × (3 + 10)}` from Section 4.6 Example 2 (RC circuit,
line 1291): `Φ_{11} = 10^{-6} I_3`, `Φ_{22} = -I_{10}`, `Φ_{12} = 0`. -/
@[expose]
def rcNoisePi : Matrix (Fin 3 ⊕ Fin 10) (Fin 3 ⊕ Fin 10) ℝ :=
  fromBlocks ((1e-6 : ℝ) • 1) 0 0 (-1)

/-- `rcNoisePi` belongs to `PiSetStrict 3 10`, satisfies `1 ≤ -rcNoisePi.toBlocks₂₂`, and has
Schur complement `schurComplement₂₂ rcNoisePi = 10^{-6} I_3`. -/
theorem rcNoisePi_mem_piSetStrict :
    rcNoisePi ∈ PiSetStrict 3 10 ∧
      1 ≤ -rcNoisePi.toBlocks₂₂ ∧
      schurComplement₂₂ rcNoisePi = (1e-6 : ℝ) • 1 := by
  have h1_unit : IsUnit (-1 : Matrix (Fin 10) (Fin 10) ℝ) := isUnit_one.neg
  have hschur : schurComplement₂₂ rcNoisePi = (1e-6 : ℝ) • 1 := by
    rw [rcNoisePi, schurComplement₂₂_fromBlocks]; simp
  have h22 : rcNoisePi.toBlocks₂₂ = -1 := by simp [rcNoisePi]
  have hmem : rcNoisePi ∈ PiSetStrict 3 10 :=
    mem_piSetStrict_of_posDef
      (isSymm_fromBlocks_iff.mpr
        ⟨isSymm_one.smul _, transpose_zero, transpose_zero, IsSymm.neg isSymm_one⟩)
      (by simp only [rcNoisePi, toBlocks_fromBlocks₂₂, neg_neg]; exact PosDef.one)
      (by
        rw [h22, ← h1_unit.pinv_eq_inv, ← h22, ← schurComplement₂₂_def, hschur]
        exact PosSemidef.one.smul (by norm_num))
  have hscale : 1 ≤ -rcNoisePi.toBlocks₂₂ := by
    simp only [rcNoisePi, toBlocks_fromBlocks₂₂, neg_neg, le_rfl]
  exact ⟨hmem, hscale, hschur⟩

end ApplicationWitnesses

end Papers.arxiv_2403_05315

end
