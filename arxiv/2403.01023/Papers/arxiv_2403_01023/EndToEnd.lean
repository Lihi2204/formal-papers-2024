module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Lav R.
   Varshney, "Federated Learning via Lattice Joint Source-Channel Coding", arXiv:2403.01023
   (v1), https://arxiv.org/abs/2403.01023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_01023.Receiver

/-!
# End-to-End FedCPU Framework and Section IV Lattice Instantiation

Combines the transmitter, multiple-access channel, and two-layer receiver results of Seyed
Mohammad Azimi-Abarghouyi and Lav R. Varshney, *Federated Learning via Lattice Joint
Source-Channel Coding*, `arXiv:2403.01023v1`, into end-to-end single-round guarantees and
verifies joint non-vacuity on Section IV's 2D lattice generator matrix
`G_2 = [[0.25, 0], [0.125, 0.25]]` (`isit_arXiv2.tex:481-497`).

## Main declarations

- `Papers.arxiv_2403_01023.fedCPU_endToEnd_round`: end-to-end single-round guarantee combining
  update normalization, lattice quantization, transmit power scaling, Theorem 1 (`b_opt` and
  Woodbury DMSE), Remark 1 (exact Voronoi lattice decoding), Theorem 2 (`η_opt` and minimum
  QMSE), and the Layer-2 global update error decomposition (Eq. (14)).
- `Papers.arxiv_2403_01023.fedCPU_equalCoeff_recovers_fedAvgIdealGlobalUpdate`: specialization
  to unit integer weights `a = 1` recovering `fedAvgIdealGlobalUpdate` (Eq. (2)).
- `Papers.arxiv_2403_01023.expLatticeGen2D`,
  `Papers.arxiv_2403_01023.expLatticeGen2D_det`,
  `Papers.arxiv_2403_01023.expLatticeGen2D_det_ne_zero`,
  `Papers.arxiv_2403_01023.expLatticeGen2D_secondMoment_pos`,
  `Papers.arxiv_2403_01023.expLatticeGen2D_smul_secondMoment`,
  `Papers.arxiv_2403_01023.mem_quantizerVoronoiRegion_expLatticeGen2D_of_norm_lt`: Section IV
  experimental lattice `G_2 = [[0.25, 0], [0.125, 0.25]]` and dilation `ρ • G_2`.
- `Papers.arxiv_2403_01023.fedCPU_sectionIV_parameters_nonvacuous`,
  `Papers.arxiv_2403_01023.fedCPU_endToEnd_nonvacuous_witness`: joint non-vacuity witnesses on
  non-degenerate domain configurations.

## Source correspondence

Corresponds to `isit_arXiv2.tex` (`arXiv:2403.01023v1`):
- `isit_arXiv2.tex:206-214, 251-476`: `fedCPU_endToEnd_round`,
  `fedCPU_equalCoeff_recovers_fedAvgIdealGlobalUpdate`.
- `isit_arXiv2.tex:481-497`: `expLatticeGen2D`, `expLatticeGen2D_det`,
  `expLatticeGen2D_smul_secondMoment`, `fedCPU_sectionIV_parameters_nonvacuous`,
  `fedCPU_endToEnd_nonvacuous_witness`.
-/

public section

open Filter Function MeasureTheory Module PaperLib Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_01023

section EndToEndRound

/-- **End-to-End `FedCPU` Single-Round Guarantee** (`isit_arXiv2.tex:251-476`):
given `K` devices (`0 < K`), `M` server antennas, model dimension `s` (`0 < s`), nonsingular
lattice generator `G` (`G.det ≠ 0`) with per-dimension second moment `σ_q^2`, transmit power
`P > 0`, real-valued channel `H` with `SNR > 0`, local updates `Δw_k` with positive empirical
standard deviations `σ_k > 0`, dithers `d_k`, and integer aggregation weights `a ∈ ℤ^K` with
`∑_k a_k ≠ 0` and `0 < ∑_k a_k^2 σ_k`, whenever the effective decoding noise under optimal
equalizer `b_opt` lies in the Voronoi protection region `Ω(Q_Λ)`:
1. Each device's transmit signal satisfies `‖x_k‖^2 = (P / (1 + 2 σ_q^2)) ‖Δw̄_k‖^2`.
2. `b_opt` globally minimizes `DMSE(a, b)` over `ℝ^{2M}` with minimum value
   `(1 + 2 σ_q^2) aᵀ (I + SNR Hᵀ H)⁻¹ a`.
3. The lattice decoder recovers the exact integer combination `aᵀ ΔW̄`.
4. `η_opt > 0` globally minimizes `QMSE(a, η)` over `ℝ` with minimum value given by Eq. (19).
5. The Layer-2 global model update estimate decomposes into the `a`-weighted average of local
   updates plus the exact quantization residual (Eq. (14)). -/
theorem fedCPU_endToEnd_round {K M s : ℕ} (hs : 0 < s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    {P snr : ℝ} (hP : 0 < P) (hsnr : 0 < snr)
    (H : Matrix (Fin (M + M)) (Fin K) ℝ)
    (Δw d : Fin K → EuclideanSpace ℝ (Fin s))
    (hσ : ∀ k : Fin K, 0 < empiricalStd (Δw k))
    (aInt : Fin K → ℤ)
    (hsumA : ∑ k : Fin K, (aInt k : ℝ) ≠ 0)
    (hσa : 0 < ∑ k : Fin K, (aInt k : ℝ) ^ 2 * empiricalStd (Δw k))
    (Z : Matrix (Fin (M + M)) (Fin s) ℝ)
    (hnoise :
      let sq := generatorPerDimSecondMoment G
      let a : Fin K → ℝ := fun k ↦ (aInt k : ℝ)
      let bOpt := optimalEqualizer H snr a
      let WBar : Matrix (Fin K) (Fin s) ℝ := Matrix.of fun k j ↦
        quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k) j
      let X : Matrix (Fin K) (Fin s) ℝ := Matrix.of fun k j ↦
        transmitSignal P sq (WithLp.toLp 2 (WBar k)) j
      effectiveDecodingNoise P sq H a bOpt X Z ∈ quantizerVoronoiRegion G hG) :
    let sq := generatorPerDimSecondMoment G
    let σ : Fin K → ℝ := fun k ↦ empiricalStd (Δw k)
    let ϑ : Fin K → ℝ := fun k ↦ empiricalMean (Δw k)
    let a : Fin K → ℝ := fun k ↦ (aInt k : ℝ)
    let wBar : Fin K → EuclideanSpace ℝ (Fin s) := fun k ↦
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k)
    let x : Fin K → EuclideanSpace ℝ (Fin s) := fun k ↦ transmitSignal P sq (wBar k)
    let X : Matrix (Fin K) (Fin s) ℝ := Matrix.of fun k j ↦ x k j
    let Y := realReceivedSignal H X Z
    let bOpt := optimalEqualizer H snr a
    let uDec := decodedLatticePoint (latticeQuantizer G hG) P sq bOpt Y
    let ηOpt := optimalEta sq σ a
    (∀ k : Fin K, ‖x k‖ ^ 2 = (P / (1 + 2 * sq)) * ‖wBar k‖ ^ 2) ∧
      (∀ b : Fin (M + M) → ℝ, dmse H sq snr a bOpt ≤ dmse H sq snr a b) ∧
      dmse H sq snr a bOpt = (1 + 2 * sq) * coeffObjective H snr a ∧
      uDec = ∑ k : Fin K, a k • wBar k ∧
      0 < ηOpt ∧
      (∀ η : ℝ, qmse sq σ a ηOpt ≤ qmse sq σ a η) ∧
      globalUpdateEstimate uDec d ϑ a ηOpt =
        ((∑ k : Fin K, a k)⁻¹) • (∑ k : Fin K, a k • Δw k) +
          ((ηOpt * ∑ k : Fin K, a k)⁻¹) •
            ((∑ k : Fin K, a k • normalizeUpdate (Δw k)) +
              (∑ k : Fin K, a k • quantizationError (latticeQuantizer G hG)
                (normalizeUpdate (Δw k)) (d k))) -
          ((∑ k : Fin K, a k)⁻¹) •
            (∑ k : Fin K, a k • (σ k • normalizeUpdate (Δw k))) := by
  dsimp only at hnoise ⊢
  set sq := generatorPerDimSecondMoment G
  set σ : Fin K → ℝ := fun k ↦ empiricalStd (Δw k)
  set ϑ : Fin K → ℝ := fun k ↦ empiricalMean (Δw k)
  set a : Fin K → ℝ := fun k ↦ (aInt k : ℝ)
  set wBar : Fin K → EuclideanSpace ℝ (Fin s) := fun k ↦
    quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k)
  set x : Fin K → EuclideanSpace ℝ (Fin s) := fun k ↦ transmitSignal P sq (wBar k)
  set WBar : Matrix (Fin K) (Fin s) ℝ := Matrix.of fun k j ↦ wBar k j
  set X : Matrix (Fin K) (Fin s) ℝ := Matrix.of fun k j ↦ x k j
  set Y := realReceivedSignal H X Z
  set bOpt := optimalEqualizer H snr a
  set uDec := decodedLatticePoint (latticeQuantizer G hG) P sq bOpt Y
  set ηOpt := optimalEta sq σ a
  have hsq_pos : 0 < sq := generatorPerDimSecondMoment_pos hs G hG
  have h12sq : 0 < 1 + 2 * sq := by linarith
  have h1sq : 0 < 1 + sq := by linarith
  have hX : X = Real.sqrt (P / (1 + 2 * sq)) • WBar := by
    ext k j
    simp only [X, WBar, x, transmitSignal_def, Matrix.of_apply, Matrix.smul_apply,
      PiLp.smul_apply, smul_eq_mul]
  have hWBar_lat : ∀ k : Fin K, WithLp.toLp 2 (WBar k) ∈ generatorLattice G := by
    intro k
    have hrow : WithLp.toLp 2 (WBar k) = wBar k := by
      ext j
      simp [WBar]
    rw [hrow]
    change quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k) ∈
      generatorLattice G
    rw [quantizedUpdate_def]
    exact latticeQuantizer_mem G hG _
  have huDec_vec : uDec = WithLp.toLp 2 (a ᵥ* WBar) :=
    decodedLatticePoint_eq_integerComb_of_noise_mem_voronoi G hG hP h12sq H aInt bOpt
      WBar X Z hX hWBar_lat hnoise
  have huDec_sum : uDec = ∑ k : Fin K, a k • wBar k := by
    rw [huDec_vec]
    ext j
    simp [Matrix.vecMul, dotProduct, WBar, Finset.sum_apply, smul_eq_mul]
  have ha_sq_pos : 0 < ∑ k : Fin K, a k ^ 2 := by
    have hne : a ≠ 0 := by
      intro ha0
      apply hsumA
      simp [a, ha0]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hη_pos : 0 < ηOpt := optimalEta_pos h1sq σ a ha_sq_pos hσa
  refine ⟨?_, ?_, ?_, huDec_sum, hη_pos, ?_, ?_⟩
  · intro k
    exact transmitSignal_norm_sq_eq hP.le hsq_pos.le (wBar k)
  · intro b
    exact dmse_optimalEqualizer_le H h12sq.le hsnr a b
  · exact dmse_optimalEqualizer_eq_woodbury_form H sq hsnr a
  · intro η
    exact qmse_optimalEta_le h1sq σ a ha_sq_pos.ne' η
  · rw [huDec_sum]
    exact globalUpdateEstimate_error_decomposition (latticeQuantizer G hG) Δw d a ηOpt
      fun k ↦ (hσ k).ne'

/-- When all integer aggregation weights equal `1` (`a_k = 1` for all `k` with `0 < K`), the
leading target term `((∑_k a_k)⁻¹) • ∑_k a_k • Δw_k` in `FedCPU` coincides identically with
`fedAvgIdealGlobalUpdate Δw = (1 / K) ∑_{k=1}^K Δw_k` (Eq. (2), `isit_arXiv2.tex:212`). -/
theorem fedCPU_equalCoeff_recovers_fedAvgIdealGlobalUpdate {K s : ℕ}
    (Δw : Fin K → EuclideanSpace ℝ (Fin s)) :
    let a : Fin K → ℝ := fun _ ↦ 1
    ((∑ k : Fin K, a k)⁻¹) • (∑ k : Fin K, a k • Δw k) = fedAvgIdealGlobalUpdate Δw := by
  simp [fedAvgIdealGlobalUpdate_def]

end EndToEndRound

section SectionIVExperimentalLattice

/-- Two-dimensional lattice generator matrix `G_2 = [[0.25, 0], [0.125, 0.25]]` used in Section IV
(`isit_arXiv2.tex:481-484`). -/
def expLatticeGen2D : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 4, 0; (1 : ℝ) / 8, (1 : ℝ) / 4]

/-- Determinant `det(G_2) = 1 / 16` of the Section IV 2D lattice generator matrix. -/
theorem expLatticeGen2D_det : expLatticeGen2D.det = (1 : ℝ) / 16 := by
  simp [expLatticeGen2D, Matrix.det_fin_two]
  norm_num

/-- Nonsingularity `det(G_2) ≠ 0` of the Section IV 2D lattice generator matrix. -/
theorem expLatticeGen2D_det_ne_zero : expLatticeGen2D.det ≠ 0 := by
  rw [expLatticeGen2D_det]
  norm_num

/-- Positivity of the per-dimension second moment `σ_q^2(G_2) > 0` for `expLatticeGen2D`. -/
theorem expLatticeGen2D_secondMoment_pos :
    0 < generatorPerDimSecondMoment expLatticeGen2D :=
  generatorPerDimSecondMoment_pos (by decide) expLatticeGen2D expLatticeGen2D_det_ne_zero

/-- Nonsingularity `det(ρ • G_2) ≠ 0` for any nonzero dilation factor `ρ ≠ 0` (Section IV,
`isit_arXiv2.tex:494-497`). -/
theorem expLatticeGen2D_smul_det_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) :
    (ρ • expLatticeGen2D).det ≠ 0 := by
  rw [Matrix.det_smul, Fintype.card_fin, expLatticeGen2D_det]
  exact mul_ne_zero (pow_ne_zero 2 hρ) (by norm_num)

/-- Quadratic scaling `σ_q^2(ρ G_2) = ρ^2 σ_q^2(G_2)` under positive dilation `0 < ρ` (e.g.
`ρ = 0.5` or `ρ = 0.25` in Fig. 3(b), `isit_arXiv2.tex:494-497`). -/
theorem expLatticeGen2D_smul_secondMoment {ρ : ℝ} (hρ : 0 < ρ) :
    generatorPerDimSecondMoment (ρ • expLatticeGen2D) =
      ρ ^ 2 * generatorPerDimSecondMoment expLatticeGen2D :=
  generatorPerDimSecondMoment_smul hρ expLatticeGen2D expLatticeGen2D_det_ne_zero

/-- Lower bound on the norm of every nonzero lattice vector in `generatorLattice expLatticeGen2D`:
every `y ∈ generatorLattice expLatticeGen2D` with `y ≠ 0` satisfies `(1 : ℝ) / 4 ≤ ‖y‖`. -/
theorem one_fourth_le_norm_of_mem_expLatticeGen2D {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ generatorLattice expLatticeGen2D) (hy0 : y ≠ 0) :
    (1 : ℝ) / 4 ≤ ‖y‖ := by
  obtain ⟨z, rfl⟩ := (mem_generatorLattice_iff expLatticeGen2D y).mp hy
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hy0
    ext i
    simp [hz0, expLatticeGen2D, Matrix.mulVec, dotProduct]
  have hnorm_sq : ‖WithLp.toLp 2 (expLatticeGen2D *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 =
      ((z 0 : ℝ) / 4) ^ 2 + ((z 0 : ℝ) / 8 + (z 1 : ℝ) / 4) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
      expLatticeGen2D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hsq_ge : ((1 : ℝ) / 4) ^ 2 ≤
      ((z 0 : ℝ) / 4) ^ 2 + ((z 0 : ℝ) / 8 + (z 1 : ℝ) / 4) ^ 2 := by
    by_cases hz0 : z 0 = 0
    · have hz1 : z 1 ≠ 0 := fun h1 ↦ hz_ne (funext fun i ↦ by fin_cases i <;> assumption)
      have hz1_abs : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hz1
      have hz1_sq : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by
        nlinarith [sq_abs (z 1 : ℝ), abs_nonneg (z 1 : ℝ)]
      rw [hz0]
      simp only [Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      nlinarith
    · have hz0_abs : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have hz0_sq : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
        nlinarith [sq_abs (z 0 : ℝ), abs_nonneg (z 0 : ℝ)]
      have hnonneg : 0 ≤ ((z 0 : ℝ) / 8 + (z 1 : ℝ) / 4) ^ 2 := sq_nonneg _
      nlinarith
  have hle : ((1 : ℝ) / 4) ^ 2 ≤
      ‖WithLp.toLp 2 (expLatticeGen2D *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (expLatticeGen2D *ᵥ fun j ↦ (z j : ℝ)))]

/-- Packing-radius Voronoi protection criterion for `expLatticeGen2D`: any vector `e ∈ ℝ^2` with
Euclidean norm `‖e‖ < 1 / 8` belongs to `quantizerVoronoiRegion expLatticeGen2D hG`. -/
theorem mem_quantizerVoronoiRegion_expLatticeGen2D_of_norm_lt
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ < (1 : ℝ) / 8) :
    e ∈ quantizerVoronoiRegion expLatticeGen2D expLatticeGen2D_det_ne_zero := by
  rw [quantizerVoronoiRegion_def, InformationTheory.mem_quantizerRegion_iff]
  by_contra hne
  have hmem := latticeQuantizer_mem expLatticeGen2D expLatticeGen2D_det_ne_zero e
  have hlat_ge := one_fourth_le_norm_of_mem_expLatticeGen2D hmem hne
  have hmin := norm_sub_latticeQuantizer_le expLatticeGen2D expLatticeGen2D_det_ne_zero e
    (generatorLattice expLatticeGen2D).zero_mem
  rw [sub_zero] at hmin
  have htri : ‖latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e‖ ≤
      ‖e - latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e‖ + ‖e‖ := by
    calc ‖latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e‖
        = ‖e - (e - latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e)‖ := by
            rw [sub_sub_cancel]
      _ ≤ ‖e‖ + ‖e - latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e‖ :=
            norm_sub_le _ _
      _ = ‖e - latticeQuantizer expLatticeGen2D expLatticeGen2D_det_ne_zero e‖ + ‖e‖ :=
            add_comm _ _
  linarith

/-- **Section IV Parameter Non-Vacuity Witness** (`isit_arXiv2.tex:481-497`): instantiates the
experimental regime `K = 30`, `M = 30`, `SNR = 10`, lattice generator `G_2`, dilation
`ρ = 0.5`, non-constant local updates `Δw_k` (`σ_k = 1 > 0`), and unit integer coefficients
`a = 1`, verifying simultaneously that all hypotheses of Theorems 1 and 2, positive definiteness
of `(1 / SNR) I + H Hᵀ` and `(I + SNR Hᵀ H)⁻¹`, positivity of `η_opt`, and nonnegativity of
`QMSE(a, η_opt)` hold jointly. -/
theorem fedCPU_sectionIV_parameters_nonvacuous :
    let K := 30
    let M := 30
    let snr : ℝ := 10
    let ρ : ℝ := 1 / 2
    let G := expLatticeGen2D
    let H : Matrix (Fin (M + M)) (Fin K) ℝ :=
      Matrix.of fun r k ↦ if r = Fin.castAdd M k then 1 else 0
    let Δw : Fin K → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), -1]
    let σ : Fin K → ℝ := fun k ↦ empiricalStd (Δw k)
    let a : Fin K → ℝ := fun _ ↦ 1
    G.det ≠ 0 ∧
      (ρ • G).det ≠ 0 ∧
      0 < generatorPerDimSecondMoment G ∧
      generatorPerDimSecondMoment (ρ • G) = (1 / 4) * generatorPerDimSecondMoment G ∧
      (∀ k : Fin K, σ k = 1) ∧
      (snr⁻¹ • (1 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) + H * Hᵀ).PosDef ∧
      (((1 : Matrix (Fin K) (Fin K) ℝ) + snr • (Hᵀ * H))⁻¹).PosDef ∧
      0 < optimalEta (generatorPerDimSecondMoment G) σ a ∧
      0 ≤ qmse (generatorPerDimSecondMoment G) σ a
        (optimalEta (generatorPerDimSecondMoment G) σ a) := by
  dsimp only
  set K := 30
  set M := 30
  set snr : ℝ := 10
  set ρ : ℝ := 1 / 2
  set G := expLatticeGen2D
  set H : Matrix (Fin (M + M)) (Fin K) ℝ :=
    Matrix.of fun r k ↦ if r = Fin.castAdd M k then 1 else 0
  set Δw : Fin K → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), -1]
  set σ : Fin K → ℝ := fun k ↦ empiricalStd (Δw k)
  set a : Fin K → ℝ := fun _ ↦ 1
  have hsnr : (0 : ℝ) < snr := by norm_num [snr]
  have hσ_eq : ∀ k : Fin K, σ k = 1 := by
    intro k
    have hmean : empiricalMean (Δw k) = 0 := by
      simp [empiricalMean_def, Δw, Fin.sum_univ_two]
    have hvar : empiricalVar (Δw k) = 1 := by
      simp [empiricalVar_def, hmean, Δw, Fin.sum_univ_two]
    simp [σ, empiricalStd_def, hvar]
  have hsq_pos : 0 < generatorPerDimSecondMoment G := expLatticeGen2D_secondMoment_pos
  have h1sq : 0 < 1 + generatorPerDimSecondMoment G := by linarith
  have ha_sq : ∑ k : Fin K, a k ^ 2 = 30 := by
    simp [a, K]
  have hσa : ∑ k : Fin K, a k ^ 2 * σ k = 30 := by
    simp [a, hσ_eq, K]
  have hρ_sm : generatorPerDimSecondMoment (ρ • G) = (1 / 4) * generatorPerDimSecondMoment G := by
    change generatorPerDimSecondMoment (ρ • expLatticeGen2D) =
      (1 / 4) * generatorPerDimSecondMoment expLatticeGen2D
    rw [expLatticeGen2D_smul_secondMoment (by norm_num [ρ])]
    norm_num [ρ]
  exact ⟨expLatticeGen2D_det_ne_zero,
    expLatticeGen2D_smul_det_ne_zero (by norm_num [ρ]),
    hsq_pos, hρ_sm, hσ_eq,
    invSmrOneAddMulTranspose_posDef H hsnr,
    invOneAddSnrTransposeMul_posDef H hsnr.le,
    optimalEta_pos h1sq σ a (by linarith) (by linarith),
    qmse_optimalEta_nonneg hsq_pos.le σ a (by linarith)⟩

/-- **Joint End-to-End Non-Vacuity Witness**: exhibits a concrete non-degenerate 2-device,
2-antenna, 2-dimensional system (`K = 2, M = 2, s = 2, P = 1, SNR = 100, G = G_2`) with distinct
non-constant local updates (`Δw 0 = (1, -1)` with `σ_0 = 1`, `Δw 1 = (2, -2)` with `σ_1 = 2`),
verifying that every hypothesis of `fedCPU_endToEnd_round` — including Voronoi region membership
`effectiveDecodingNoise ∈ quantizerVoronoiRegion G_2 hG` — holds simultaneously. -/
theorem fedCPU_endToEnd_nonvacuous_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.det ≠ 0)
      (P snr : ℝ) (_ : 0 < P) (_ : 0 < snr)
      (H : Matrix (Fin (2 + 2)) (Fin 2) ℝ)
      (Δw d : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (_ : ∀ k : Fin 2, 0 < empiricalStd (Δw k))
      (aInt : Fin 2 → ℤ)
      (_ : ∑ k : Fin 2, (aInt k : ℝ) ≠ 0)
      (_ : 0 < ∑ k : Fin 2, (aInt k : ℝ) ^ 2 * empiricalStd (Δw k))
      (Z : Matrix (Fin (2 + 2)) (Fin 2) ℝ),
      let sq := generatorPerDimSecondMoment G
      let a : Fin 2 → ℝ := fun k ↦ (aInt k : ℝ)
      let bOpt := optimalEqualizer H snr a
      let WBar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k j ↦
        quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k) j
      let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k j ↦
        transmitSignal P sq (WithLp.toLp 2 (WBar k)) j
      effectiveDecodingNoise P sq H a bOpt X Z ∈ quantizerVoronoiRegion G hG := by
  let G := expLatticeGen2D
  have hG : G.det ≠ 0 := expLatticeGen2D_det_ne_zero
  let P : ℝ := 1
  let snr : ℝ := 100
  have hP : 0 < P := by norm_num [P]
  have hsnr : 0 < snr := by norm_num [snr]
  let H : Matrix (Fin (2 + 2)) (Fin 2) ℝ :=
    Matrix.of fun r k ↦ if r = Fin.castAdd 2 k then 1 else 0
  let Δw : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 ![(1 : ℝ), -1],
    WithLp.toLp 2 ![(2 : ℝ), -2]]
  let d : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hmean0 : empiricalMean (Δw 0) = 0 := by
    simp [empiricalMean_def, Δw, Fin.sum_univ_two]
  have hσ0 : empiricalStd (Δw 0) = 1 := by
    have hv : empiricalVar (Δw 0) = 1 := by
      rw [empiricalVar_def, hmean0]
      simp [Δw, Fin.sum_univ_two]
    simp [empiricalStd_def, hv]
  have hmean1 : empiricalMean (Δw 1) = 0 := by
    simp [empiricalMean_def, Δw, Fin.sum_univ_two]
  have hσ1 : empiricalStd (Δw 1) = 2 := by
    have hv : empiricalVar (Δw 1) = 4 := by
      rw [empiricalVar_def, hmean1]
      simp [Δw, Fin.sum_univ_two]
      norm_num
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [empiricalStd_def, hv, h4]
  have hσ : ∀ k : Fin 2, 0 < empiricalStd (Δw k) := by
    intro k
    fin_cases k
    · change 0 < empiricalStd (Δw 0); rw [hσ0]; norm_num
    · change 0 < empiricalStd (Δw 1); rw [hσ1]; norm_num
  let aInt : Fin 2 → ℤ := fun _ ↦ 1
  have hsumA : ∑ k : Fin 2, (aInt k : ℝ) ≠ 0 := by simp [aInt]
  have hσa : 0 < ∑ k : Fin 2, (aInt k : ℝ) ^ 2 * empiricalStd (Δw k) := by
    simp only [Fin.sum_univ_two, aInt, Int.cast_one, one_pow, one_mul, hσ0, hσ1]
    norm_num
  let Z : Matrix (Fin (2 + 2)) (Fin 2) ℝ := 0
  refine ⟨G, hG, P, snr, hP, hsnr, H, Δw, d, hσ, aInt, hsumA, hσa, Z, ?_⟩
  dsimp only
  set sq := generatorPerDimSecondMoment G
  set a : Fin 2 → ℝ := fun k ↦ (aInt k : ℝ)
  set bOpt := optimalEqualizer H snr a
  set WBar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k j ↦
    quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k) j
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k j ↦
    transmitSignal P sq (WithLp.toLp 2 (WBar k)) j
  have hnorm_vec : ∀ k : Fin 2, normalizeUpdate (Δw k) = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    intro k
    fin_cases k
    · ext j
      change normalizeUpdate (Δw 0) j = _
      rw [normalizeUpdate_apply, hmean0, hσ0]
      fin_cases j <;> simp [Δw]
    · ext j
      change normalizeUpdate (Δw 1) j = _
      rw [normalizeUpdate_apply, hmean1, hσ1]
      fin_cases j <;> simp [Δw]
  have hlat_pt : WithLp.toLp 2 ![(1 : ℝ), -1] ∈ generatorLattice G := by
    rw [mem_generatorLattice_iff]
    refine ⟨![4, -6], ?_⟩
    ext j
    fin_cases j <;>
      simp [G, expLatticeGen2D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hwBar_eq : ∀ k : Fin 2,
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate (Δw k)) (d k) =
        WithLp.toLp 2 ![(1 : ℝ), -1] := by
    intro k
    rw [quantizedUpdate_def, hnorm_vec k]
    have hd0 : d k = 0 := rfl
    rw [hd0, add_zero, ← zero_add (WithLp.toLp 2 ![(1 : ℝ), -1]),
      latticeQuantizer_map_add_mem G hG 0 hlat_pt, latticeQuantizer_zero, zero_add]
  let A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ :=
    snr⁻¹ • (1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) + H * Hᵀ
  have hA_pd : A.PosDef := invSmrOneAddMulTranspose_posDef H hsnr
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  let bTarget : Fin (2 + 2) → ℝ :=
    Fin.addCases (fun _ : Fin 2 ↦ (100 : ℝ) / 101) (fun _ : Fin 2 ↦ 0)
  have hAb : A *ᵥ bTarget = H *ᵥ a := by
    ext r
    refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) r
    · have hb1 : ∀ m' : Fin 2, bTarget (Fin.castAdd 2 m') = 100 / 101 := fun m' ↦
        Fin.addCases_left m'
      have hb2 : ∀ m' : Fin 2, bTarget (Fin.natAdd 2 m') = 0 := fun _ ↦ by
        simp [bTarget, Fin.addCases]
      simp only [A, H, a, aInt, snr, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.sum_univ_add, hb1, hb2, Int.cast_one, mul_one,
        mul_zero, Finset.sum_const_zero, add_zero, Fin.castAdd_inj]
      fin_cases m <;> simp [Fin.sum_univ_two] <;> norm_num
    · have hb1 : ∀ m' : Fin 2, bTarget (Fin.castAdd 2 m') = 100 / 101 := fun m' ↦
        Fin.addCases_left m'
      have hb2 : ∀ m' : Fin 2, bTarget (Fin.natAdd 2 m') = 0 := fun _ ↦ by
        simp [bTarget, Fin.addCases]
      have hne : ∀ m' : Fin 2, ¬(Fin.natAdd 2 m = Fin.castAdd 2 m') := fun m' h ↦ by
        have := congr_arg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp only [A, H, a, aInt, snr, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, smul_eq_mul, Fin.sum_univ_add, hb1, hb2, hne, ↓reduceIte,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hbOpt_eq : bOpt = bTarget := by
    rw [show bOpt = A⁻¹ *ᵥ (H *ᵥ a) from optimalEqualizer_def H snr a,
      ← hAb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec]
  have hX : X = Real.sqrt (P / (1 + 2 * sq)) • WBar := by
    ext k j
    simp only [X, WBar, transmitSignal_def, Matrix.of_apply, Matrix.smul_apply,
      PiLp.smul_apply, smul_eq_mul]
  have hsq_pos : 0 < sq := expLatticeGen2D_secondMoment_pos
  have h12sq : 0 < 1 + 2 * sq := by linarith
  have hsqrt_prod :
      Real.sqrt ((1 + 2 * sq) / P) * Real.sqrt (P / (1 + 2 * sq)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg h12sq.le hP.le), div_mul_div_cancel₀ hP.ne',
      div_self h12sq.ne', Real.sqrt_one]
  have hnoise_eq : effectiveDecodingNoise P sq H a bOpt X Z =
      WithLp.toLp 2 ![(-2 : ℝ) / 101, (2 : ℝ) / 101] := by
    rw [effectiveDecodingNoise_def, hX, hbOpt_eq]
    ext j
    have hZ0 : (bTarget ᵥ* Z) j = 0 := by
      simp [Z, Matrix.vecMul, dotProduct]
    have hrow : ((bTarget ᵥ* H - a) ᵥ* (Real.sqrt (P / (1 + 2 * sq)) • WBar)) j =
        Real.sqrt (P / (1 + 2 * sq)) * ((bTarget ᵥ* H - a) ᵥ* WBar) j := by
      simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr (M := ℝ) rfl fun k _ ↦ by ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ0, mul_zero, add_zero]
    rw [hrow, ← mul_assoc, hsqrt_prod, one_mul]
    fin_cases j <;>
      simp [WBar, hwBar_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_two, bTarget, Fin.addCases,
        H, a, aInt] <;> norm_num
  rw [hnoise_eq]
  refine mem_quantizerVoronoiRegion_expLatticeGen2D_of_norm_lt ?_
  have hsq_lt : ‖WithLp.toLp 2 ![(-2 : ℝ) / 101, (2 : ℝ) / 101]‖ ^ 2 < ((1 : ℝ) / 8) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(-2 : ℝ) / 101, (2 : ℝ) / 101])]

end SectionIVExperimentalLattice

end Papers.arxiv_2403_01023

end
