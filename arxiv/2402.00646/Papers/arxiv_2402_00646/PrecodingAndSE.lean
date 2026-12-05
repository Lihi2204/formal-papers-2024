module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.OrthogonalProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_00646.ChannelEstimation
import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import PaperLib.Probability.RandomMatrix.GaussianProjection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Protective Partial Zero-Forcing Precoding and Ergodic Spectral Efficiency

Formalizes the downlink SWIPT transmit signal, per-AP average power constraint, protective partial
zero-forcing (PZF) and protective maximum ratio transmission (PMRT) precoders, exact precoder
normalization and zero-forcing orthogonality, use-and-then-forget (hardening) signal
decomposition, and closed-form ergodic spectral efficiency (Proposition 1) for `arXiv:2402.00646v1`
(Section II.C, Section III.A–B, and Section IV).

## Main declarations

* `Papers.arxiv_2402_00646.pzfPrecoderUnnorm`, `Papers.arxiv_2402_00646.pzfNormFactor`,
  `Papers.arxiv_2402_00646.pzfPrecoder`: PZF precoder and factor `\sqrt{(L - K)\gamma_{mk}^I}`.
* `Papers.arxiv_2402_00646.pmrtProjMatrix`, `Papers.arxiv_2402_00646.pmrtNormFactor`,
  `Papers.arxiv_2402_00646.pmrtPrecoder`: projection `B_m`, PMRT precoder, and factor
  `((L - K)\gamma_{mj}^E)^{-1/2}`.
* `Papers.arxiv_2402_00646.integral_normSq_pzfPrecoder`,
  `Papers.arxiv_2402_00646.integral_normSq_pmrtPrecoder`,
  `Papers.arxiv_2402_00646.star_col_dotProduct_pzfPrecoder`,
  `Papers.arxiv_2402_00646.star_col_dotProduct_pmrtPrecoder`: exact unit expected squared norms
  and zero-forcing orthogonality of PZF and PMRT precoders.
* `Papers.arxiv_2402_00646.apTxSignal`, `Papers.arxiv_2402_00646.apAvgPowerConstraint`,
  `Papers.arxiv_2402_00646.apAvgPowerConstraint_iff_txPower`,
  `Papers.arxiv_2402_00646.sectionIV_powerControl_feasible`: downlink SWIPT signal, AP power
  constraint, and Section IV equal-power feasibility.
* `Papers.arxiv_2402_00646.iuDesiredSignal`,
  `Papers.arxiv_2402_00646.iuBeamformingUncertainty`,
  `Papers.arxiv_2402_00646.iuInterUserInterference`,
  `Papers.arxiv_2402_00646.iuEnergyUserInterference`,
  `Papers.arxiv_2402_00646.iuReceivedSignalHardening`,
  `Papers.arxiv_2402_00646.iuEffectiveSinr`, `Papers.arxiv_2402_00646.iuErgodicSe`,
  `Papers.arxiv_2402_00646.ppzfClosedFormSinr`: hardening decomposition and closed-form SINR.
* `Papers.arxiv_2402_00646.ppzf_effectiveSinr_eq`, `Papers.arxiv_2402_00646.ppzf_ergodicSe_eq`,
  `Papers.arxiv_2402_00646.exists_ppzf_channel_model_witness`: Proposition 1 closed-form SINR
  and ergodic SE derivation and concrete joint Gaussian channel witness.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`):
  * Section II.C, Eq. (10)–(13) (`eq:mode_indicator`, `eq:x_m`, `eq:yik`): `apWitTxSignal`,
    `apWptTxSignal`, `apTxSignal`, `apAvgPowerConstraint`, `apAvgPowerConstraint_iff_txPower`.
  * Section III.A, Eq. (15)–(17) (`eq:wipzf`, `eq:wemrt`): `pzfPrecoderUnnorm`, `pzfNormFactor`,
    `pzfPrecoder`, `pmrtProjMatrix`, `pmrtNormFactor`, `pmrtPrecoder`,
    `integral_normSq_pzfPrecoder`, `integral_normSq_pmrtPrecoder`,
    `star_col_dotProduct_pzfPrecoder`, `star_col_dotProduct_pmrtPrecoder`.
  * Section III.B, Eq. (18)–(22) (`eq:yi:hardening`, `eq:yi:components`, `eq:component_BUk`,
    `eq:SEk:Ex`, `eq:SINE:general`): `iuDesiredSignal`, `iuBeamformingUncertainty`,
    `iuInterUserInterference`, `iuEnergyUserInterference`, `iuReceivedSignalHardening`,
    `iuEffectiveSinr`, `iuErgodicSe`.
  * Proposition 1, Eq. (27) (`Theorem:SE:PPZF`, `eq:SINE:PPZF`): `ppzfClosedFormSinr`,
    `ppzf_effectiveSinr_eq`, `ppzf_ergodicSe_eq`.
  * Section IV (line 892): `sectionIVPowerControlI`, `sectionIVPowerControlE`,
    `sectionIV_powerControl_feasible`.

## Formalization Notes

* In `arXiv:2402.00646v1`, Section II.C, `eq:yik` (lines 559–562) writes `\sqrt{a_m \rho_d}`
  outside `\sum_{m \in \mathcal{M}}`, whereas `a_m` depends on AP index `m` (`eq:x_m`, line 546);
  `eq:yi:components` (lines 637–641) places `\sqrt{a_m \rho_d \eta_{mk}^I}` inside
  `\sum_{m \in \mathcal{M}}`. All declarations here follow `eq:x_m` and `eq:yi:components`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_00646

/-! ### Vector Norm Squared and Channel Estimate Matrix Utilities -/

/-- Squared Euclidean 2-norm `∑ l, ‖v l‖ ^ 2` of a complex vector `v : Fin L → ℂ`. -/
@[expose] noncomputable def vecNormSq {L : ℕ} (v : Fin L → ℂ) : ℝ := ∑ l : Fin L, ‖v l‖ ^ 2

@[simp]
theorem vecNormSq_apply {L : ℕ} (v : Fin L → ℂ) : vecNormSq v = ∑ l : Fin L, ‖v l‖ ^ 2 := rfl

theorem vecNormSq_nonneg {L : ℕ} (v : Fin L → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem ofReal_vecNormSq_eq_dotProduct {L : ℕ} (v : Fin L → ℂ) :
    (vecNormSq v : ℂ) = star v ⬝ᵥ v := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

theorem vecNormSq_eq_dotProduct_re {L : ℕ} (v : Fin L → ℂ) : vecNormSq v = (star v ⬝ᵥ v).re := by
  rw [← ofReal_vecNormSq_eq_dotProduct, Complex.ofReal_re]

theorem vecNormSq_smul {L : ℕ} (c : ℂ) (v : Fin L → ℂ) :
    vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

@[fun_prop]
theorem measurable_vecNormSq {L : ℕ} : Measurable (vecNormSq : (Fin L → ℂ) → ℝ) := by
  unfold vecNormSq
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_norm.measurable.comp (measurable_pi_apply l)).pow_const 2

/-- Channel estimate matrix `\hat{G}_m^I = [\hat{g}_{m1}^I, ..., \hat{g}_{mK}^I]` of size
`L × K` formed by arranging the `K` IU channel estimate vectors as columns. -/
@[expose] noncomputable def iuEstMatrix {L K : ℕ} (ghatI : Fin K → Fin L → ℂ) :
    Matrix (Fin L) (Fin K) ℂ := Matrix.of fun l k ↦ ghatI k l

@[simp]
theorem iuEstMatrix_apply {L K : ℕ} (ghatI : Fin K → Fin L → ℂ) (l : Fin L) (k : Fin K) :
    iuEstMatrix ghatI l k = ghatI k l := rfl

theorem iuEstMatrix_mulVec_single {L K : ℕ} (ghatI : Fin K → Fin L → ℂ) (k : Fin K) :
    iuEstMatrix ghatI *ᵥ Pi.single k 1 = ghatI k := by ext l; simp [Matrix.mulVec_single]

/-! ### PZF and PMRT Precoders and Normalization (Section III.A) -/

/-- Unnormalized PZF precoding vector `\hat{G}_m^I ((\hat{G}_m^I)^H \hat{G}_m^I)^{-1} e_k^I`. -/
@[expose] noncomputable def pzfPrecoderUnnorm {L K : ℕ}
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (k : Fin K) : Fin L → ℂ :=
  (Ghmu * (Ghmuᴴ * Ghmu)⁻¹) *ᵥ Pi.single k 1

/-- Analytical PZF normalization factor `\alpha_{mk}^{\mathrm{PZF}} = \sqrt{(L - K)\gamma_{mk}^I}`
(line 614). -/
@[expose] noncomputable def pzfNormFactor (L K : ℕ) (γmkI : ℝ) : ℝ :=
  Real.sqrt (((L : ℝ) - (K : ℝ)) * γmkI)

theorem pzfNormFactor_nonneg (L K : ℕ) (γmkI : ℝ) : 0 ≤ pzfNormFactor L K γmkI :=
  Real.sqrt_nonneg _

theorem pzfNormFactor_sq {L K : ℕ} {γmkI : ℝ} (hKL : K ≤ L) (hγ : 0 ≤ γmkI) :
    pzfNormFactor L K γmkI ^ 2 = ((L : ℝ) - (K : ℝ)) * γmkI :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hKL)) hγ)

theorem pzfNormFactor_pos {L K : ℕ} {γmkI : ℝ} (hKL : K < L) (hγ : 0 < γmkI) :
    0 < pzfNormFactor L K γmkI :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hKL)) hγ)

/-- Normalized PZF precoder `w_{mk}^{\mathrm{PZF}}` (`eq:wipzf`). -/
@[expose] noncomputable def pzfPrecoder (L K : ℕ) (γmkI : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (k : Fin K) : Fin L → ℂ :=
  (pzfNormFactor L K γmkI : ℂ) • pzfPrecoderUnnorm Ghmu k

/-- Orthogonal-complement projection matrix
`B_m = I_L - \hat{G}_m^I ((\hat{G}_m^I)^H \hat{G}_m^I)^{-1} (\hat{G}_m^I)^H` (Eq. (17)). -/
@[expose] noncomputable def pmrtProjMatrix {L K : ℕ}
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) : Matrix (Fin L) (Fin L) ℂ := Matrix.orthProjCompl Ghmu

/-- Analytical PMRT normalization factor
`\alpha_{mj}^{\mathrm{PMRT}} = ((L - K)\gamma_{mj}^E)^{-1/2}` (line 614). -/
@[expose] noncomputable def pmrtNormFactor (L K : ℕ) (γmjE : ℝ) : ℝ :=
  (Real.sqrt (((L : ℝ) - (K : ℝ)) * γmjE))⁻¹

theorem pmrtNormFactor_nonneg (L K : ℕ) (γmjE : ℝ) : 0 ≤ pmrtNormFactor L K γmjE :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem pmrtNormFactor_sq {L K : ℕ} {γmjE : ℝ} (hKL : K ≤ L) (hγ : 0 ≤ γmjE) :
    pmrtNormFactor L K γmjE ^ 2 = (((L : ℝ) - (K : ℝ)) * γmjE)⁻¹ := by
  rw [pmrtNormFactor, inv_pow,
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hKL)) hγ)]

/-- Normalized PMRT precoder
`w_{mj}^{\mathrm{PMRT}} = \alpha_{mj}^{\mathrm{PMRT}} B_m \hat{g}_{mj}^E` (`eq:wemrt`). -/
@[expose] noncomputable def pmrtPrecoder (L K : ℕ) (γmjE : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (ghmjE : Fin L → ℂ) : Fin L → ℂ :=
  (pmrtNormFactor L K γmjE : ℂ) • (pmrtProjMatrix Ghmu *ᵥ ghmjE)

/-! ### Measurability, Zero-Forcing Orthogonality, and Exact Normalization -/

private lemma measurable_matrix_inv {K : ℕ} :
    Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma measurable_gram {L K : ℕ} :
    Measurable (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ Ghmuᴴ * Ghmu) := by
  refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

private lemma posSemidef_ofReal_smul_one {L : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) = c • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]; exact Matrix.PosSemidef.one.smul hc

@[fun_prop]
theorem measurable_pzfPrecoderUnnorm {L K : ℕ} (k : Fin K) :
    Measurable fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ pzfPrecoderUnnorm Ghmu k := by
  refine Measurable.of_eval fun l ↦ ?_
  simp only [pzfPrecoderUnnorm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun k' _ ↦
    (Finset.measurable_sum Finset.univ fun k'' _ ↦ ?_).mul_const _
  exact Matrix.measurable_apply.mul
    (((continuous_id.matrix_det.measurable.comp measurable_gram).inv).mul
      (Matrix.measurable_apply.comp
        (continuous_id.matrix_adjugate.measurable.comp measurable_gram)))

@[fun_prop]
theorem measurable_pzfPrecoder (L K : ℕ) (γmkI : ℝ) (k : Fin K) :
    Measurable fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ pzfPrecoder L K γmkI Ghmu k :=
  (measurable_pzfPrecoderUnnorm (L := L) (K := K) k).const_smul ((pzfNormFactor L K γmkI : ℂ))

@[fun_prop]
theorem measurable_pmrtPrecoder (L K : ℕ) (γmjE : ℝ) :
    Measurable fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
      pmrtPrecoder L K γmjE p.1 p.2 := by
  refine (Measurable.of_eval fun l ↦ ?_).const_smul ((pmrtNormFactor L K γmjE : ℂ))
  simp only [pmrtProjMatrix, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun l' _ ↦
    ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
      (measurable_orthProjCompl.comp measurable_fst)).mul
      ((measurable_pi_apply l').comp measurable_snd)

private lemma posDef_diagonal_ofReal {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hdot : star x ⬝ᵥ (Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)) *ᵥ x =
      ((∑ k : Fin K, γ k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : star (x k) * ((γ k : ℂ) * x k) = (γ k : ℂ) * (x k * star (x k)) := by ring
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hdot]
  have hpos : (0 : ℝ) < ∑ k : Fin K, γ k * ‖x k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hγ k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hγ k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
  exact_mod_cast hpos

/-- Almost surely under `complexGaussianMatrix L K 0 (diagonal γ)` with `K ≤ L` and `0 < γ k`,
the Gram matrix `Ghmuᴴ * Ghmu` is nonsingular. -/
theorem ae_isUnit_det_conjTranspose_mul_iuEstMatrix {L K : ℕ} (hKL : K ≤ L)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    ∀ᵐ Ghmu ∂complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γ k : ℂ)),
      IsUnit (Ghmuᴴ * Ghmu).det := by
  let Sigma := Matrix.diagonal fun k : Fin K ↦ (γ k : ℂ)
  have hlaw := hasLaw_conjTranspose_mul_complexGaussianMatrix L K 0 Sigma
  have hae := ae_isUnit_det_complexCentralWishartMeasure (M := L) hKL (posDef_diagonal_ofReal hγ)
  have hset : MeasurableSet {W : Matrix (Fin K) (Fin K) ℂ | IsUnit W.det} := by
    rw [show {W : Matrix (Fin K) (Fin K) ℂ | IsUnit W.det} =
      (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W.det) ⁻¹' {0}ᶜ by ext W; simp [isUnit_iff_ne_zero]]
    exact continuous_id.matrix_det.measurable (measurableSet_singleton 0).compl
  exact (ae_map_iff hlaw.aemeasurable hset).mp hae

private lemma measurableSet_isUnit_det_gram {L K : ℕ} :
    MeasurableSet {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} := by
  rw [show {G : Matrix (Fin L) (Fin K) ℂ | IsUnit (Gᴴ * G).det} =
    (fun G : Matrix (Fin L) (Fin K) ℂ ↦ (Gᴴ * G).det) ⁻¹' {0}ᶜ by ext G; simp [isUnit_iff_ne_zero]]
  exact (continuous_id.matrix_det.measurable.comp measurable_gram) (measurableSet_singleton 0).compl

/-- Algebraic Gram-inverse identity for the unnormalized PZF precoder when `Ghmuᴴ * Ghmu` is
nonsingular: `‖pzfPrecoderUnnorm Ghmu k‖² = ((Ghmuᴴ * Ghmu)⁻¹ k k).re`. -/
theorem dotProduct_pzfPrecoderUnnorm_self {L K : ℕ}
    {Ghmu : Matrix (Fin L) (Fin K) ℂ} (hGhmu : IsUnit (Ghmuᴴ * Ghmu).det) (k : Fin K) :
    star (pzfPrecoderUnnorm Ghmu k) ⬝ᵥ pzfPrecoderUnnorm Ghmu k = (Ghmuᴴ * Ghmu)⁻¹ k k := by
  let G := Ghmuᴴ * Ghmu
  have hGh : Gᴴ = G := by simp [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hAA : (Ghmu * G⁻¹)ᴴ * (Ghmu * G⁻¹) = G⁻¹ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hGh, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ghmuᴴ, Matrix.mul_nonsing_inv G hGhmu, Matrix.mul_one]
  let ek : Fin K → ℂ := Pi.single k 1
  calc star (pzfPrecoderUnnorm Ghmu k) ⬝ᵥ pzfPrecoderUnnorm Ghmu k
      = (star ek ᵥ* (Ghmu * G⁻¹)ᴴ) ⬝ᵥ ((Ghmu * G⁻¹) *ᵥ ek) := by
        rw [pzfPrecoderUnnorm, Matrix.star_mulVec]
    _ = star ek ⬝ᵥ (((Ghmu * G⁻¹)ᴴ * (Ghmu * G⁻¹)) *ᵥ ek) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star ek ⬝ᵥ (G⁻¹ *ᵥ ek) := by rw [hAA]
    _ = G⁻¹ k k := by
        rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single k]
        · simp [ek]
        · intro x _ hx; simp [ek, hx]
        · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Zero-forcing identity for the PZF precoder (`eq:wipzf`): when `Ghmuᴴ * Ghmu` is nonsingular,
`(\hat{g}_{mk'}^I)^H w_{mk}^{\mathrm{PZF}} = \alpha_{mk}^{\mathrm{PZF}} \delta_{k'k}`. -/
theorem star_col_dotProduct_pzfPrecoder {L K : ℕ} {γmkI : ℝ}
    {Ghmu : Matrix (Fin L) (Fin K) ℂ} (hGhmu : IsUnit (Ghmuᴴ * Ghmu).det) (k' k : Fin K) :
    star (fun l ↦ Ghmu l k') ⬝ᵥ pzfPrecoder L K γmkI Ghmu k =
      if k' = k then (pzfNormFactor L K γmkI : ℂ) else 0 := by
  have hcol : (fun l ↦ Ghmu l k') = Ghmu *ᵥ Pi.single k' 1 := by ext l; simp [Matrix.mulVec_single]
  let ek' : Fin K → ℂ := Pi.single k' 1; let ek : Fin K → ℂ := Pi.single k 1
  have hunnorm : star (Ghmu *ᵥ ek') ⬝ᵥ pzfPrecoderUnnorm Ghmu k =
      if k' = k then (1 : ℂ) else 0 := by
    calc star (Ghmu *ᵥ ek') ⬝ᵥ ((Ghmu * (Ghmuᴴ * Ghmu)⁻¹) *ᵥ ek)
        = star ek' ⬝ᵥ ((Ghmuᴴ * (Ghmu * (Ghmuᴴ * Ghmu)⁻¹)) *ᵥ ek) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star ek' ⬝ᵥ ek := by
          rw [← Matrix.mul_assoc Ghmuᴴ Ghmu, Matrix.mul_nonsing_inv _ hGhmu, Matrix.one_mulVec]
      _ = if k' = k then (1 : ℂ) else 0 := by
          simp only [ek', ek, dotProduct, Pi.star_apply, Pi.single_apply]
          by_cases hkk : k' = k
          · subst hkk; rw [Finset.sum_eq_single k'] <;> simp +contextual
          · simp only [hkk, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hxk : x = k <;> simp [hxk, Ne.symm hkk]
  rw [hcol, pzfPrecoder, dotProduct_smul, smul_eq_mul, hunnorm]; split_ifs <;> simp

/-- Orthogonality identity for the PMRT precoder (`eq:wemrt`, Eq. (17)): when `Ghmuᴴ * Ghmu` is
nonsingular, `(\hat{g}_{mk'}^I)^H w_{mj}^{\mathrm{PMRT}} = 0` for every IU `k'`. -/
theorem star_col_dotProduct_pmrtPrecoder {L K : ℕ} {γmjE : ℝ}
    {Ghmu : Matrix (Fin L) (Fin K) ℂ} (hGhmu : IsUnit (Ghmuᴴ * Ghmu).det)
    (ghmjE : Fin L → ℂ) (k' : Fin K) :
    star (fun l ↦ Ghmu l k') ⬝ᵥ pmrtPrecoder L K γmjE Ghmu ghmjE = 0 := by
  have hcol : (fun l ↦ Ghmu l k') = Ghmu *ᵥ Pi.single k' 1 := by ext l; simp [Matrix.mulVec_single]
  rw [hcol, pmrtPrecoder, pmrtProjMatrix, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul_orthProjCompl hGhmu,
    Matrix.zero_mulVec, dotProduct_zero, mul_zero]

private lemma integrable_and_integral_normSq_pzfPrecoderUnnorm {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγ : ∀ k, 0 < γmkI k) (k : Fin K) :
    Integrable (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ vecNormSq (pzfPrecoderUnnorm Ghmu k))
        (complexGaussianMatrix L K 0 (Matrix.diagonal fun k' ↦ (γmkI k' : ℂ))) ∧
      ∫ Ghmu : Matrix (Fin L) (Fin K) ℂ, vecNormSq (pzfPrecoderUnnorm Ghmu k)
        ∂complexGaussianMatrix L K 0 (Matrix.diagonal fun k' ↦ (γmkI k' : ℂ)) =
        (((L : ℝ) - (K : ℝ)) * γmkI k)⁻¹ := by
  let Sigma := Matrix.diagonal fun k' : Fin K ↦ (γmkI k' : ℂ)
  let μ := complexGaussianMatrix L K 0 Sigma
  have hSigma : Sigma.PosDef := posDef_diagonal_ofReal hγ
  have hlaw := hasLaw_conjTranspose_mul_complexGaussianMatrix L K 0 Sigma
  have hmeas_inv : Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹ k k) :=
    Matrix.measurable_apply.comp measurable_matrix_inv
  let entryCLM : Matrix (Fin K) (Fin K) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ W k k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hint_Wkk : Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹ k k)
      (complexCentralWishartMeasure (Fin L) Sigma) :=
    entryCLM.integrable_comp (integrable_inv_complexCentralWishartMeasure (M := L) hKL hSigma)
  have hint_Gkk : Integrable (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ (Ghmuᴴ * Ghmu)⁻¹ k k) μ :=
    (integrable_map_measure hmeas_inv.aestronglyMeasurable hlaw.aemeasurable).mp hint_Wkk
  have hae : (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ vecNormSq (pzfPrecoderUnnorm Ghmu k)) =ᵐ[μ]
      fun Ghmu ↦ ((Ghmuᴴ * Ghmu)⁻¹ k k).re := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγ] with Ghmu hGhmu
    rw [vecNormSq_eq_dotProduct_re, dotProduct_pzfPrecoderUnnorm_self hGhmu k]
  refine ⟨hint_Gkk.re.congr hae.symm, ?_⟩
  have hre := RCLike.reCLM.integral_comp_comm hint_Gkk
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  have hmap : ∫ x : Matrix (Fin L) (Fin K) ℂ, (xᴴ * x)⁻¹ k k ∂μ =
      ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ k k ∂complexCentralWishartMeasure (Fin L) Sigma :=
    hlaw.integral_comp hmeas_inv.aestronglyMeasurable
  rw [integral_congr_ae hae, hre, hmap,
    integral_inv_apply_complexCentralWishartMeasure (M := L) hKL hSigma k k]
  have hSigma_inv : Sigma⁻¹ = Matrix.diagonal fun k' : Fin K ↦ ((γmkI k' : ℂ))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun k' : Fin K ↦ (γmkI k' : ℂ) * ((γmkI k' : ℂ))⁻¹) = fun _ ↦ (1 : ℂ) :=
      funext fun k' ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hγ k').ne')
    rw [h1, Matrix.diagonal_one]
  have hcast : ((L : ℂ) - (K : ℂ))⁻¹ * ((γmkI k : ℂ))⁻¹ =
      ((((L : ℝ) - (K : ℝ)) * γmkI k)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_natCast, mul_inv_rev, mul_comm]
  rw [hSigma_inv, Matrix.diagonal_apply_eq, hcast, Complex.ofReal_re]

private lemma vecNormSq_pzfPrecoder_eq (L K : ℕ) (γmkI : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (k : Fin K) :
    vecNormSq (pzfPrecoder L K γmkI Ghmu k) =
      pzfNormFactor L K γmkI ^ 2 * vecNormSq (pzfPrecoderUnnorm Ghmu k) := by
  rw [pzfPrecoder, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Integrability of `vecNormSq (pzfPrecoder L K (γmkI k) Ghmu k)` under
`complexGaussianMatrix L K 0 (diagonal γmkI)` for `K < L` and `∀ k, 0 < γmkI k`. -/
theorem integrable_normSq_pzfPrecoder {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγ : ∀ k, 0 < γmkI k) (k : Fin K) :
    Integrable (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦ vecNormSq (pzfPrecoder L K (γmkI k) Ghmu k))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k' ↦ (γmkI k' : ℂ))) := by
  simp_rw [vecNormSq_pzfPrecoder_eq]
  exact (integrable_and_integral_normSq_pzfPrecoderUnnorm hKL hγ k).1.const_mul _

/-- Exact unit-power normalization of the PZF precoder (`eq:wipzf`, line 614):
`\mathbb{E}\{\|w_{mk}^{\mathrm{PZF}}\|^2\} = 1` for `K < L` and `∀ k, 0 < γmkI k`. -/
theorem integral_normSq_pzfPrecoder {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγ : ∀ k, 0 < γmkI k) (k : Fin K) :
    ∫ Ghmu : Matrix (Fin L) (Fin K) ℂ, vecNormSq (pzfPrecoder L K (γmkI k) Ghmu k)
        ∂complexGaussianMatrix L K 0 (Matrix.diagonal fun k' ↦ (γmkI k' : ℂ)) = 1 := by
  simp_rw [vecNormSq_pzfPrecoder_eq, integral_const_mul,
    (integrable_and_integral_normSq_pzfPrecoderUnnorm hKL hγ k).2,
    pzfNormFactor_sq hKL.le (hγ k).le]
  exact mul_inv_cancel₀ (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hKL)) (hγ k)).ne'

private lemma dotProduct_orthProjCompl_mulVec_self {L K : ℕ}
    {Ghmu : Matrix (Fin L) (Fin K) ℂ} (hGhmu : IsUnit (Ghmuᴴ * Ghmu).det) (v : Fin L → ℂ) :
    star (Matrix.orthProjCompl Ghmu *ᵥ v) ⬝ᵥ (Matrix.orthProjCompl Ghmu *ᵥ v) =
      star v ⬝ᵥ (Matrix.orthProjCompl Ghmu *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.orthProjCompl_conjTranspose, Matrix.orthProjCompl_mul_orthProjCompl hGhmu]

private lemma integrable_normSq_pmrtPrecoderUnnorm {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγI : ∀ k, 0 < γmkI k) {γmjE : ℝ} :
    Integrable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
        vecNormSq (pmrtProjMatrix p.1 *ᵥ p.2))
      ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γmkI k : ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γmjE : ℂ) • 1))) := by
  let μI := complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γmkI k : ℂ))
  let μE := properComplexGaussianMeasure (0 : Fin L → ℂ) ((γmjE : ℂ) • 1)
  have hmeas_unnorm : Measurable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
      vecNormSq (pmrtProjMatrix p.1 *ᵥ p.2)) := by
    refine measurable_vecNormSq.comp (Measurable.of_eval fun l ↦ ?_)
    simp only [pmrtProjMatrix, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun l' _ ↦
      ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
        (measurable_orthProjCompl.comp measurable_fst)).mul
        ((measurable_pi_apply l').comp measurable_snd)
  have hint_E : Integrable (fun v : Fin L → ℂ ↦ (L : ℝ) * vecNormSq v) μE := by
    dsimp only [μE]; refine (integrable_finsetSum Finset.univ fun l _ ↦ ?_).const_mul _
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ) ((γmjE : ℂ) • 1) l
  refine (hint_E.comp_snd μI).mono' hmeas_unnorm.aestronglyMeasurable ?_
  have hset : MeasurableSet {p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) |
      IsUnit (p.1ᴴ * p.1).det} := measurable_fst measurableSet_isUnit_det_gram
  have hae_prod : ∀ᵐ p ∂(μI.prod μE), IsUnit (p.1ᴴ * p.1).det := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with _ hGhmu
    exact Filter.Eventually.of_forall fun _ ↦ hGhmu
  filter_upwards [hae_prod] with p hp
  rw [Real.norm_of_nonneg (vecNormSq_nonneg _), vecNormSq_eq_dotProduct_re, pmrtProjMatrix,
    dotProduct_orthProjCompl_mulVec_self hp p.2]
  refine (Complex.re_le_norm _).trans ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  calc ‖∑ l : Fin L, star (p.2 l) * ∑ l' : Fin L, Matrix.orthProjCompl p.1 l l' * p.2 l'‖
      ≤ ∑ l : Fin L, ‖p.2 l‖ * ∑ l' : Fin L, ‖p.2 l'‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        exact Finset.sum_le_sum fun l' _ ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
            (Matrix.norm_orthProjCompl_apply_le_one hp l l')
    _ = (∑ l : Fin L, ‖p.2 l‖) ^ 2 := by rw [sq, Finset.sum_mul]
    _ ≤ (L : ℝ) * vecNormSq p.2 := by
        simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
            (fun l ↦ ‖p.2 l‖) (fun _ ↦ (1 : ℝ))

private lemma vecNormSq_pmrtPrecoder_eq (L K : ℕ) (γmjE : ℝ)
    (Ghmu : Matrix (Fin L) (Fin K) ℂ) (v : Fin L → ℂ) :
    vecNormSq (pmrtPrecoder L K γmjE Ghmu v) =
      pmrtNormFactor L K γmjE ^ 2 * vecNormSq (pmrtProjMatrix Ghmu *ᵥ v) := by
  rw [pmrtPrecoder, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Integrability of `vecNormSq (pmrtPrecoder L K γmjE p.1 p.2)` under the product law of
`\hat{G}_m^I` and `\hat{g}_{mj}^E` for `K < L`, `∀ k, 0 < γmkI k`, and `0 < γmjE`. -/
theorem integrable_normSq_pmrtPrecoder {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγI : ∀ k, 0 < γmkI k) {γmjE : ℝ} (_hγE : 0 < γmjE) :
    Integrable (fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
        vecNormSq (pmrtPrecoder L K γmjE p.1 p.2))
      ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γmkI k : ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γmjE : ℂ) • 1))) := by
  simp_rw [vecNormSq_pmrtPrecoder_eq]
  exact (integrable_normSq_pmrtPrecoderUnnorm hKL hγI).const_mul _

/-- Exact unit-power normalization of the PMRT precoder (`eq:wemrt`, line 614):
`\mathbb{E}\{\|w_{mj}^{\mathrm{PMRT}}\|^2\} = 1` for `K < L`, `∀ k, 0 < γmkI k`, and `0 < γmjE`. -/
theorem integral_normSq_pmrtPrecoder {L K : ℕ} (hKL : K < L)
    {γmkI : Fin K → ℝ} (hγI : ∀ k, 0 < γmkI k) {γmjE : ℝ} (hγE : 0 < γmjE) :
    ∫ p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ), vecNormSq (pmrtPrecoder L K γmjE p.1 p.2)
        ∂((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γmkI k : ℂ))).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γmjE : ℂ) • 1))) = 1 := by
  let SigmaI := Matrix.diagonal fun k : Fin K ↦ (γmkI k : ℂ)
  let SigmaE := (γmjE : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  let μI := complexGaussianMatrix L K 0 SigmaI
  let μE := properComplexGaussianMeasure (0 : Fin L → ℂ) SigmaE
  have hSigmaI : SigmaI.PosDef := posDef_diagonal_ofReal hγI
  have hSigmaE : SigmaE.PosSemidef := posSemidef_ofReal_smul_one hγE.le
  simp_rw [vecNormSq_pmrtPrecoder_eq]
  rw [integral_const_mul, integral_prod_symm _ (integrable_normSq_pmrtPrecoderUnnorm hKL hγI)]
  have hinner (v : Fin L → ℂ) :
      ∫ Ghmu : Matrix (Fin L) (Fin K) ℂ, vecNormSq (pmrtProjMatrix Ghmu *ᵥ v) ∂μI =
        (((L : ℝ) - (K : ℝ)) / (L : ℝ)) * vecNormSq v := by
    have hae : (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦
        vecNormSq (pmrtProjMatrix Ghmu *ᵥ v)) =ᵐ[μI]
        fun Ghmu ↦ (star v ⬝ᵥ (Matrix.orthProjCompl Ghmu *ᵥ v)).re := by
      filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with Ghmu hGhmu
      rw [vecNormSq_eq_dotProduct_re, pmrtProjMatrix, dotProduct_orthProjCompl_mulVec_self hGhmu v]
    rw [integral_congr_ae hae]
    have hint_entry (l l' : Fin L) :
        Integrable (fun Z : Matrix (Fin L) (Fin K) ℂ ↦ Matrix.orthProjCompl Z l l') μI := by
      refine (integrable_const (1 : ℝ)).mono'
        ((Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin L) ℂ ↦ M l l').comp
          measurable_orthProjCompl).aestronglyMeasurable ?_
      filter_upwards [ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le hγI] with Z hZ
      exact Matrix.norm_orthProjCompl_apply_le_one hZ l l'
    have hint_qf : Integrable (fun Ghmu : Matrix (Fin L) (Fin K) ℂ ↦
        star v ⬝ᵥ (Matrix.orthProjCompl Ghmu *ᵥ v)) μI := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_finsetSum Finset.univ fun l' _ ↦ (hint_entry l l').mul_const _).const_mul _
    have hre := RCLike.reCLM.integral_comp_comm hint_qf
    simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
    rw [hre, integral_quadForm_orthProjCompl_complexGaussianMatrix hKL.le hSigmaI v v,
      ← ofReal_vecNormSq_eq_dotProduct, Nat.cast_sub hKL.le, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp only [μI, SigmaI] at hinner
  simp_rw [hinner]
  rw [integral_const_mul]
  have houter : ∫ v : Fin L → ℂ, vecNormSq v ∂μE = (L : ℝ) * γmjE := by
    dsimp only [μE]
    have hint_term (l : Fin L) :
        Integrable (fun v : Fin L → ℂ ↦ ‖v l‖ ^ 2)
          (properComplexGaussianMeasure (0 : Fin L → ℂ) SigmaE) := by
      have h1 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L → ℂ) SigmaE l
      simpa only [Pi.zero_apply, sub_zero] using h1
    simp_rw [vecNormSq_apply]
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term l]
    have hterm (l : Fin L) :
        ∫ v : Fin L → ℂ, ‖v l‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ) SigmaE =
          γmjE := by
      simpa [SigmaE] using integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L → ℂ) hSigmaE l
    simp_rw [hterm]
    simp
  rw [houter, pmrtNormFactor_sq hKL.le hγE.le]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLK_ne : (L : ℝ) - (K : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : L ≠ K))
  have hγE_ne : γmjE ≠ 0 := hγE.ne'
  field_simp

/-! ### Downlink SWIPT Transmit Signal and AP Power Constraint (Section II.C & Section IV) -/

/-- Downlink WIT transmit signal component `\mathbf{x}_{\mathtt{I},m}` at AP `m` (`eq:x_m`). -/
@[expose] noncomputable def apWitTxSignal {M K L : ℕ} (ρd : ℝ) (ηI : Fin M → Fin K → ℝ)
    (wI : Fin M → Fin K → Fin L → ℂ) (xI : Fin K → ℂ) (m : Fin M) : Fin L → ℂ :=
  ((Real.sqrt ρd : ℝ) : ℂ) • ∑ k : Fin K, (((Real.sqrt (ηI m k) : ℝ) : ℂ) * xI k) • wI m k

/-- Downlink WPT transmit signal component `\mathbf{x}_{\mathtt{E},m}` at AP `m` (`eq:x_m`). -/
@[expose] noncomputable def apWptTxSignal {M J L : ℕ} (ρd : ℝ) (ηE : Fin M → Fin J → ℝ)
    (wE : Fin M → Fin J → Fin L → ℂ) (xE : Fin J → ℂ) (m : Fin M) : Fin L → ℂ :=
  ((Real.sqrt ρd : ℝ) : ℂ) • ∑ j : Fin J, (((Real.sqrt (ηE m j) : ℝ) : ℂ) * xE j) • wE m j

/-- Total downlink SWIPT signal `\mathbf{x}_m` transmitted by AP `m` (`eq:x_m`). -/
@[expose] noncomputable def apTxSignal {M K J L : ℕ} (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ)
    (wI : Fin M → Fin K → Fin L → ℂ) (wE : Fin M → Fin J → Fin L → ℂ)
    (xI : Fin K → ℂ) (xE : Fin J → ℂ) (m : Fin M) : Fin L → ℂ :=
  ((Real.sqrt (a m) : ℝ) : ℂ) • apWitTxSignal ρd ηI wI xI m +
    ((Real.sqrt (1 - a m) : ℝ) : ℂ) • apWptTxSignal ρd ηE wE xE m

/-- Expansion of `apTxSignal` matching `eq:x_m`:
`\mathbf{x}_m = \sqrt{a_m \rho_d} \sum_k \sqrt{\eta_{mk}^I} \mathbf{w}_{mk}^I x_k^I +
\sqrt{(1 - a_m)\rho_d} \sum_j \sqrt{\eta_{mj}^E} \mathbf{w}_{mj}^E x_j^E`. -/
theorem apTxSignal_eq_sum {M K J L : ℕ} {a : Fin M → ℝ} {ρd : ℝ}
    {ηI : Fin M → Fin K → ℝ} {ηE : Fin M → Fin J → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) (_hρ : 0 ≤ ρd)
    (wI : Fin M → Fin K → Fin L → ℂ) (wE : Fin M → Fin J → Fin L → ℂ)
    (xI : Fin K → ℂ) (xE : Fin J → ℂ) (m : Fin M) :
    apTxSignal a ρd ηI ηE wI wE xI xE m =
      ((Real.sqrt (a m * ρd) : ℝ) : ℂ) •
        ∑ k : Fin K, ((Real.sqrt (ηI m k) : ℝ) : ℂ) • (xI k • wI m k) +
      ((Real.sqrt ((1 - a m) * ρd) : ℝ) : ℂ) •
        ∑ j : Fin J, ((Real.sqrt (ηE m j) : ℝ) : ℂ) • (xE j • wE m j) := by
  simp only [apTxSignal, apWitTxSignal, apWptTxSignal, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (ha0 m), ← Real.sqrt_mul (sub_nonneg.mpr (ha1 m))]

/-- Normalized per-AP power control constraint (Eq. (12)):
`a_m \sum_{k \in \mathcal{K}} \eta_{mk}^I +
(1 - a_m) \sum_{j \in \mathcal{J}} \eta_{mj}^E \le 1`. -/
@[expose] def apAvgPowerConstraint {M K J : ℕ} (a : Fin M → ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ) (m : Fin M) : Prop :=
  a m * ∑ k : Fin K, ηI m k + (1 - a m) * ∑ j : Fin J, ηE m j ≤ 1

private lemma memLp_eval_of_integrable_vecNormSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {w : Ω → Fin L → ℂ} (hw_meas : ∀ l, Measurable fun ω ↦ w ω l)
    (hw_int : Integrable (fun ω ↦ vecNormSq (w ω)) μ) (l : Fin L) :
    MemLp (fun ω ↦ w ω l) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (hw_meas l).aestronglyMeasurable]
  refine hw_int.mono'
    ((continuous_norm.measurable.comp (hw_meas l)).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), vecNormSq_apply]
  exact Finset.single_le_sum (fun l' _ ↦ sq_nonneg (‖w ω l'‖)) (Finset.mem_univ l)

private lemma integral_normSq_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P L : ℕ} (c : Fin P → ℝ) (hc : ∀ p, 0 ≤ c p)
    (w : Ω → Fin P → Fin L → ℂ) (x : Ω → Fin P → ℂ)
    (hw_meas : ∀ p l, Measurable fun ω ↦ w ω p l) (hx_meas : ∀ p, Measurable fun ω ↦ x ω p)
    (hw_int : ∀ p, Integrable (fun ω ↦ vecNormSq (w ω p)) μ)
    (hw_norm : ∀ p, ∫ ω, vecNormSq (w ω p) ∂μ = 1)
    (hx_mem : ∀ p, MemLp (fun ω ↦ x ω p) 2 μ) (hx_zero : ∀ p, ∫ ω, x ω p ∂μ = 0)
    (hx_var : ∀ p, ∫ ω, ‖x ω p‖ ^ 2 ∂μ = 1) (hind_wx : IndepFun w x μ)
    (hind_x : iIndepFun (fun (p : Fin P) (ω : Ω) ↦ x ω p) μ) :
    ∫ ω, vecNormSq (∑ p : Fin P, (((Real.sqrt (c p) : ℝ) : ℂ) * x ω p) • w ω p) ∂μ =
      ∑ p : Fin P, c p := by
  have hw_lp : ∀ p l, MemLp (fun ω ↦ w ω p l) 2 μ :=
    fun p l ↦ memLp_eval_of_integrable_vecNormSq (hw_meas p) (hw_int p) l
  let term : Fin P → Ω → Fin L → ℂ := fun p ω ↦ (((Real.sqrt (c p) : ℝ) : ℂ) * x ω p) • w ω p
  have hterm_lp : ∀ p l, MemLp (fun ω ↦ term p ω l) 2 μ := by
    intro p l
    have hind_sq : IndepFun (fun ω ↦ ‖x ω p‖ ^ 2) (fun ω ↦ ‖w ω p l‖ ^ 2) μ :=
      (hind_wx.symm.comp (measurable_pi_apply p)
        ((measurable_pi_apply l).comp (measurable_pi_apply p))).comp
        (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)
    have hprod : MemLp (fun ω ↦ x ω p * w ω p l) 2 μ :=
      (memLp_two_iff_integrable_sq_norm
        ((hx_mem p).aestronglyMeasurable.mul (hw_lp p l).aestronglyMeasurable)).mpr <| by
        have heq : (fun x_1 ↦ ‖((fun ω ↦ x ω p) * fun ω ↦ w ω p l) x_1‖ ^ 2) =
            fun ω ↦ ‖x ω p‖ ^ 2 * ‖w ω p l‖ ^ 2 :=
          funext fun ω ↦ by dsimp only [Pi.mul_apply]; rw [norm_mul, mul_pow]
        rw [heq]; exact hind_sq.integrable_mul
          ((memLp_two_iff_integrable_sq_norm (hx_meas p).aestronglyMeasurable).mp (hx_mem p))
          ((memLp_two_iff_integrable_sq_norm (hw_meas p l).aestronglyMeasurable).mp (hw_lp p l))
    simpa [term, mul_assoc] using hprod.const_mul ((Real.sqrt (c p) : ℝ) : ℂ)
  have hcross_zero : ∀ p₁ p₂ : Fin P, p₁ ≠ p₂ → ∀ l : Fin L,
      ∫ ω, term p₁ ω l * star (term p₂ ω l) ∂μ = 0 := by
    intro p₁ p₂ hp l
    have heq : (fun ω ↦ term p₁ ω l * star (term p₂ ω l)) =
        fun ω ↦ (((Real.sqrt (c p₁) * Real.sqrt (c p₂) : ℝ) : ℂ) *
          (w ω p₁ l * star (w ω p₂ l))) * (x ω p₁ * star (x ω p₂)) :=
      funext fun ω ↦ by
        simp only [term, Pi.smul_apply, smul_eq_mul, star_mul', Complex.ofReal_mul,
          Complex.star_def, Complex.conj_ofReal]; ring
    let fw : (Fin P → Fin L → ℂ) → ℂ := fun W ↦
      ((Real.sqrt (c p₁) * Real.sqrt (c p₂) : ℝ) : ℂ) * (W p₁ l * star (W p₂ l))
    let fx : (Fin P → ℂ) → ℂ := fun X ↦ X p₁ * star (X p₂)
    have hfw : Measurable fw := measurable_const.mul
      (((measurable_pi_apply (X := fun _ : Fin L ↦ ℂ) l).comp (measurable_pi_apply p₁)).mul
        (continuous_star.measurable.comp
          ((measurable_pi_apply (X := fun _ : Fin L ↦ ℂ) l).comp (measurable_pi_apply p₂))))
    have hfx : Measurable fx :=
      (measurable_pi_apply p₁).mul (continuous_star.measurable.comp (measurable_pi_apply p₂))
    have hind_x12 : IndepFun (fun ω ↦ x ω p₁) (fun ω ↦ star (x ω p₂)) μ :=
      (hind_x.indepFun hp).comp measurable_id continuous_star.measurable
    rw [heq]; change ∫ ω, (fw ∘ w) ω * (fx ∘ x) ω ∂μ = 0
    rw [(hind_wx.comp hfw hfx).integral_fun_mul_eq_mul_integral
      (((hw_lp p₁ l).integrable_mul (hw_lp p₂ l).star).const_mul _).aestronglyMeasurable
      ((hx_mem p₁).integrable_mul (hx_mem p₂).star).aestronglyMeasurable]
    dsimp only [Function.comp_def, fw, fx]
    rw [hind_x12.integral_fun_mul_eq_mul_integral (hx_mem p₁).aestronglyMeasurable
      ((hx_mem p₂).star.integrable (by norm_num)).aestronglyMeasurable,
      hx_zero p₁, zero_mul, mul_zero]
  have hdiag_val : ∀ p : Fin P, ∫ ω, vecNormSq (term p ω) ∂μ = c p := by
    intro p
    have heq : (fun ω ↦ vecNormSq (term p ω)) =
        fun ω ↦ (c p * ‖x ω p‖ ^ 2) * vecNormSq (w ω p) :=
      funext fun ω ↦ by
        rw [vecNormSq_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hc p)]
    have hind_xw : IndepFun (fun ω ↦ c p * ‖x ω p‖ ^ 2) (fun ω ↦ vecNormSq (w ω p)) μ :=
      hind_wx.symm.comp (measurable_const.mul
          ((continuous_norm.measurable.comp (measurable_pi_apply p)).pow_const 2))
        (measurable_vecNormSq.comp (measurable_pi_apply p))
    rw [heq, hind_xw.integral_fun_mul_eq_mul_integral
      (((memLp_two_iff_integrable_sq_norm (hx_meas p).aestronglyMeasurable).mp
        (hx_mem p)).const_mul _).aestronglyMeasurable
      (hw_int p).aestronglyMeasurable, integral_const_mul, hx_var p, hw_norm p, mul_one, mul_one]
  have heq_fn : (fun ω ↦ vecNormSq (∑ p : Fin P, term p ω)) =
      fun ω ↦ (∑ p₁ : Fin P, ∑ p₂ : Fin P, ∑ l : Fin L, term p₁ ω l * star (term p₂ ω l)).re := by
    funext ω; rw [vecNormSq_eq_dotProduct_re]; congr 1
    simp only [dotProduct, Finset.sum_apply, Pi.star_apply, star_sum,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hint_term_l : ∀ p₁ p₂ : Fin P, ∀ l : Fin L,
      Integrable (fun ω ↦ term p₁ ω l * star (term p₂ ω l)) μ :=
    fun p₁ p₂ l ↦ (hterm_lp p₁ l).integrable_mul (hterm_lp p₂ l).star
  have hint_l : ∀ p₁ p₂ : Fin P,
      Integrable (fun ω ↦ ∑ l : Fin L, term p₁ ω l * star (term p₂ ω l)) μ :=
    fun p₁ p₂ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hint_term_l p₁ p₂ l
  have hint_triple : Integrable (fun ω ↦
      ∑ p₁ : Fin P, ∑ p₂ : Fin P, ∑ l : Fin L, term p₁ ω l * star (term p₂ ω l)) μ :=
    integrable_finsetSum Finset.univ fun p₁ _ ↦
      integrable_finsetSum Finset.univ fun p₂ _ ↦ hint_l p₁ p₂
  have hre := RCLike.reCLM.integral_comp_comm hint_triple
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  rw [heq_fn, hre, integral_finsetSum Finset.univ fun p₁ _ ↦
    integrable_finsetSum Finset.univ fun p₂ _ ↦ hint_l p₁ p₂, Complex.re_sum]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun p₂ _ ↦ hint_l p₁ p₂, Finset.sum_eq_single p₁]
  · have hdiag_l : (fun ω ↦ ∑ l : Fin L, term p₁ ω l * star (term p₁ ω l)) =
        fun ω ↦ (vecNormSq (term p₁ ω) : ℂ) := by
      funext ω; rw [ofReal_vecNormSq_eq_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hint_diag : Integrable (fun ω ↦ vecNormSq (term p₁ ω)) μ := by
      have heq_re : (fun ω ↦ vecNormSq (term p₁ ω)) =
          fun ω ↦ (∑ l : Fin L, term p₁ ω l * star (term p₁ ω l)).re := by
        funext ω; rw [vecNormSq_eq_dotProduct_re, dotProduct]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [heq_re]; exact (hint_l p₁ p₁).re
    have hofR := Complex.ofRealCLM.integral_comp_comm hint_diag
    simp only [Complex.ofRealCLM_apply] at hofR
    rw [hdiag_l, hofR, Complex.ofReal_re, hdiag_val p₁]
  · intro p₂ _ hp2
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term_l p₁ p₂ l]
    exact Finset.sum_eq_zero fun l _ ↦ hcross_zero p₁ p₂ hp2.symm l
  · intro hp1; exact absurd (Finset.mem_univ p₁) hp1

/-- Equivalence between the physical per-AP transmit power constraint Eq. (12)
`a_m \mathbb{E}\{\|\mathbf{x}_{\mathtt{I},m}\|^2\} +
(1 - a_m) \mathbb{E}\{\|\mathbf{x}_{\mathtt{E},m}\|^2\} \le \rho_d`
and the normalized power control constraint `apAvgPowerConstraint` under unit-power precoders
and independent zero-mean unit-variance symbols. -/
theorem apAvgPowerConstraint_iff_txPower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (a : Fin M → ℝ) {ρd : ℝ} (hρ : 0 < ρd)
    {ηI : Fin M → Fin K → ℝ} {ηE : Fin M → Fin J → ℝ}
    (hηI : ∀ m k, 0 ≤ ηI m k) (hηE : ∀ m j, 0 ≤ ηE m j)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (xI : Ω → Fin K → ℂ) (xE : Ω → Fin J → ℂ) (m : Fin M)
    (hwI_meas : ∀ k l, Measurable fun ω ↦ wI ω m k l)
    (hwE_meas : ∀ j l, Measurable fun ω ↦ wE ω m j l)
    (hxI_meas : ∀ k, Measurable fun ω ↦ xI ω k) (hxE_meas : ∀ j, Measurable fun ω ↦ xE ω j)
    (hwI_int : ∀ k, Integrable (fun ω ↦ vecNormSq (wI ω m k)) μ)
    (hwE_int : ∀ j, Integrable (fun ω ↦ vecNormSq (wE ω m j)) μ)
    (hwI_norm : ∀ k, ∫ ω, vecNormSq (wI ω m k) ∂μ = 1)
    (hwE_norm : ∀ j, ∫ ω, vecNormSq (wE ω m j) ∂μ = 1)
    (hxI_mem : ∀ k, MemLp (fun ω ↦ xI ω k) 2 μ) (hxE_mem : ∀ j, MemLp (fun ω ↦ xE ω j) 2 μ)
    (hxI_zero : ∀ k, ∫ ω, xI ω k ∂μ = 0) (hxE_zero : ∀ j, ∫ ω, xE ω j ∂μ = 0)
    (hxI_var : ∀ k, ∫ ω, ‖xI ω k‖ ^ 2 ∂μ = 1) (hxE_var : ∀ j, ∫ ω, ‖xE ω j‖ ^ 2 ∂μ = 1)
    (hind_wIxI : IndepFun (fun ω ↦ wI ω m) xI μ) (hind_wExE : IndepFun (fun ω ↦ wE ω m) xE μ)
    (hind_xI : iIndepFun (fun (k : Fin K) (ω : Ω) ↦ xI ω k) μ)
    (hind_xE : iIndepFun (fun (j : Fin J) (ω : Ω) ↦ xE ω j) μ) :
    (a m * ∫ ω, vecNormSq (apWitTxSignal ρd ηI (wI ω) (xI ω) m) ∂μ +
        (1 - a m) * ∫ ω, vecNormSq (apWptTxSignal ρd ηE (wE ω) (xE ω) m) ∂μ ≤ ρd) ↔
      apAvgPowerConstraint a ηI ηE m := by
  have hwit : ∫ ω, vecNormSq (apWitTxSignal ρd ηI (wI ω) (xI ω) m) ∂μ =
      ρd * ∑ k : Fin K, ηI m k := by
    have heq : (fun ω ↦ vecNormSq (apWitTxSignal ρd ηI (wI ω) (xI ω) m)) =
        fun ω ↦ ρd * vecNormSq
          (∑ k : Fin K, (((Real.sqrt (ηI m k) : ℝ) : ℂ) * xI ω k) • wI ω m k) :=
      funext fun ω ↦ by
        rw [apWitTxSignal, vecNormSq_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hρ.le]
    rw [heq, integral_const_mul, integral_normSq_weighted_sum (ηI m) (hηI m)
      (fun ω ↦ wI ω m) xI hwI_meas hxI_meas hwI_int hwI_norm hxI_mem hxI_zero hxI_var
      hind_wIxI hind_xI]
  have hwpt : ∫ ω, vecNormSq (apWptTxSignal ρd ηE (wE ω) (xE ω) m) ∂μ =
      ρd * ∑ j : Fin J, ηE m j := by
    have heq : (fun ω ↦ vecNormSq (apWptTxSignal ρd ηE (wE ω) (xE ω) m)) =
        fun ω ↦ ρd * vecNormSq
          (∑ j : Fin J, (((Real.sqrt (ηE m j) : ℝ) : ℂ) * xE ω j) • wE ω m j) :=
      funext fun ω ↦ by
        rw [apWptTxSignal, vecNormSq_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hρ.le]
    rw [heq, integral_const_mul, integral_normSq_weighted_sum (ηE m) (hηE m)
      (fun ω ↦ wE ω m) xE hwE_meas hxE_meas hwE_int hwE_norm hxE_mem hxE_zero hxE_var
      hind_wExE hind_xE]
  rw [hwit, hwpt, apAvgPowerConstraint,
    show a m * (ρd * ∑ k : Fin K, ηI m k) + (1 - a m) * (ρd * ∑ j : Fin J, ηE m j) =
      ρd * (a m * ∑ k : Fin K, ηI m k + (1 - a m) * ∑ j : Fin J, ηE m j) by ring]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (h.trans_eq (mul_one ρd).symm) hρ,
    fun h ↦ (mul_le_mul_of_nonneg_left h hρ.le).trans_eq (mul_one ρd)⟩

/-- Section IV downlink WIT power control coefficient
`\eta_{mk}^{\mathtt{I}} = (\sum_{k' \in \mathcal{K}} \gamma_{mk'}^I)^{-1}` (line 892). -/
@[expose] noncomputable def sectionIVPowerControlI {M K : ℕ}
    (γI : Fin M → Fin K → ℝ) (m : Fin M) (_k : Fin K) : ℝ := (∑ k' : Fin K, γI m k')⁻¹

/-- Section IV downlink WPT power control coefficient
`\eta_{mj}^{\mathtt{E}} = (\sum_{j' \in \mathcal{J}} \gamma_{mj'}^E)^{-1}` (line 892). -/
@[expose] noncomputable def sectionIVPowerControlE {M J : ℕ}
    (γE : Fin M → Fin J → ℝ) (m : Fin M) (_j : Fin J) : ℝ := (∑ j' : Fin J, γE m j')⁻¹

/-- Feasibility of the Section IV equal-power allocation under the per-AP power constraint
whenever `(K : ℝ) ≤ ∑ k', γI m k'`, `(J : ℝ) ≤ ∑ j', γE m j'`, and `0 ≤ a m ≤ 1`. -/
theorem sectionIV_powerControl_feasible {M K J : ℕ} {a : Fin M → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1)
    {γI : Fin M → Fin K → ℝ} {γE : Fin M → Fin J → ℝ}
    (hγI_pos : ∀ m, 0 < ∑ k' : Fin K, γI m k') (hγE_pos : ∀ m, 0 < ∑ j' : Fin J, γE m j')
    (hγI_ge : ∀ m, (K : ℝ) ≤ ∑ k' : Fin K, γI m k')
    (hγE_ge : ∀ m, (J : ℝ) ≤ ∑ j' : Fin J, γE m j') (m : Fin M) :
    apAvgPowerConstraint a (sectionIVPowerControlI γI) (sectionIVPowerControlE γE) m := by
  simp only [apAvgPowerConstraint, sectionIVPowerControlI, sectionIVPowerControlE,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI_le : (K : ℝ) * (∑ k' : Fin K, γI m k')⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (hγI_pos m)]; exact hγI_ge m
  have hE_le : (J : ℝ) * (∑ j' : Fin J, γE m j')⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (hγE_pos m)]; exact hγE_ge m
  nlinarith [ha0 m, sub_nonneg.mpr (ha1 m)]

/-! ### Hardening Bound Decomposition and Effective SINR (Section III.B) -/

/-- Desired signal gain `\mathrm{DS}_k` at the `k`-th IU (`eq:yi:components`). -/
noncomputable def iuDesiredSignal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K L : ℕ} (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ)
    (gI : Ω → Fin M → Fin K → Fin L → ℂ) (wI : Ω → Fin M → Fin K → Fin L → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k) : ℝ) : ℂ) * ∫ ω, star (gI ω m k) ⬝ᵥ wI ω m k ∂μ

/-- Beamforming gain uncertainty `\mathrm{BU}_k` at the `k`-th IU (`eq:component_BUk`). -/
noncomputable def iuBeamformingUncertainty {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K L : ℕ} (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ)
    (gI : Ω → Fin M → Fin K → Fin L → ℂ) (wI : Ω → Fin M → Fin K → Fin L → ℂ)
    (k : Fin K) (ω : Ω) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k) : ℝ) : ℂ) *
    (star (gI ω m k) ⬝ᵥ wI ω m k - ∫ ω', star (gI ω' m k) ⬝ᵥ wI ω' m k ∂μ)

/-- Inter-user interference `\mathrm{IUI}_{kk'}` from the `k'`-th IU (`eq:yi:components`). -/
noncomputable def iuInterUserInterference {Ω : Type*} {M K L : ℕ} (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (gI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (k k' : Fin K) (ω : Ω) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k') : ℝ) : ℂ) * (star (gI ω m k) ⬝ᵥ wI ω m k')

/-- Energy-user interference `\mathrm{EUI}_{kj}` from the `j`-th EU (`eq:yi:components`). -/
noncomputable def iuEnergyUserInterference {Ω : Type*} {M K J L : ℕ} (a : Fin M → ℝ) (ρd : ℝ)
    (ηE : Fin M → Fin J → ℝ) (gI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wE : Ω → Fin M → Fin J → Fin L → ℂ) (k : Fin K) (j : Fin J) (ω : Ω) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt ((1 - a m) * ρd * ηE m j) : ℝ) : ℂ) * (star (gI ω m k) ⬝ᵥ wE ω m j)

/-- Use-and-then-forget (hardening) decomposition of the received signal `y_{I,k}` at IU `k`
(`eq:yi:hardening`). -/
noncomputable def iuReceivedSignalHardening {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K J L : ℕ} (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ)
    (ηE : Fin M → Fin J → ℝ) (gI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (xI : Ω → Fin K → ℂ) (xE : Ω → Fin J → ℂ) (noise : Ω → Fin K → ℂ)
    (k : Fin K) (ω : Ω) : ℂ :=
  iuDesiredSignal μ a ρd ηI gI wI k * xI ω k +
    iuBeamformingUncertainty μ a ρd ηI gI wI k ω * xI ω k +
    (∑ k' ∈ Finset.univ.erase k, iuInterUserInterference a ρd ηI gI wI k k' ω * xI ω k') +
    (∑ j : Fin J, iuEnergyUserInterference a ρd ηE gI wE k j ω * xE ω j) + noise ω k

/-- Exact algebraic equivalence between `iuReceivedSignalHardening` (`eq:yi:hardening`) and the
direct received signal `\sum_m (\mathbf{g}_{mk}^I)^H \mathbf{x}_m + n_k`. -/
theorem iuReceivedSignalHardening_eq_receivedSignal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {M K J L : ℕ} {a : Fin M → ℝ} {ρd : ℝ}
    {ηI : Fin M → Fin K → ℝ} {ηE : Fin M → Fin J → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) (hρ : 0 ≤ ρd)
    (gI : Ω → Fin M → Fin K → Fin L → ℂ) (wI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wE : Ω → Fin M → Fin J → Fin L → ℂ) (xI : Ω → Fin K → ℂ) (xE : Ω → Fin J → ℂ)
    (noise : Ω → Fin K → ℂ) (k : Fin K) (ω : Ω) :
    iuReceivedSignalHardening μ a ρd ηI ηE gI wI wE xI xE noise k ω =
      (∑ m : Fin M, star (gI ω m k) ⬝ᵥ apTxSignal a ρd ηI ηE (wI ω) (wE ω) (xI ω) (xE ω) m) +
        noise ω k := by
  have hds_bu : iuDesiredSignal μ a ρd ηI gI wI k * xI ω k +
        iuBeamformingUncertainty μ a ρd ηI gI wI k ω * xI ω k =
      ∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k) : ℝ) : ℂ) *
        (star (gI ω m k) ⬝ᵥ wI ω m k) * xI ω k := by
    rw [← add_mul, iuDesiredSignal, iuBeamformingUncertainty, ← Finset.sum_add_distrib,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hiui_tot : (∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k) : ℝ) : ℂ) *
          (star (gI ω m k) ⬝ᵥ wI ω m k) * xI ω k) +
        (∑ k' ∈ Finset.univ.erase k, iuInterUserInterference a ρd ηI gI wI k k' ω * xI ω k') =
      ∑ k' : Fin K, ∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k') : ℝ) : ℂ) *
        (star (gI ω m k) ⬝ᵥ wI ω m k') * xI ω k' := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1; refine Finset.sum_congr rfl fun k' _ ↦ ?_; rw [iuInterUserInterference, Finset.sum_mul]
  rw [iuReceivedSignalHardening, hds_bu, hiui_tot]; refine congrArg (· + noise ω k) ?_
  simp_rw [apTxSignal_eq_sum ha0 ha1 hρ, dotProduct_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Real.sqrt_mul (mul_nonneg (ha0 m) hρ), Complex.ofReal_mul]; ring
  · simp_rw [iuEnergyUserInterference, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr (ha1 m)) hρ), Complex.ofReal_mul]; ring

/-- Effective SINR `\mathrm{SINR}_k` of the `k`-th IU under the hardening bound
(`eq:SINE:general`). -/
noncomputable def iuEffectiveSinr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M K J L : ℕ} (a : Fin M → ℝ) (ρd : ℝ) (ηI : Fin M → Fin K → ℝ)
    (ηE : Fin M → Fin J → ℝ) (gI : Ω → Fin M → Fin K → Fin L → ℂ)
    (wI : Ω → Fin M → Fin K → Fin L → ℂ) (wE : Ω → Fin M → Fin J → Fin L → ℂ)
    (k : Fin K) : ℝ :=
  ‖iuDesiredSignal μ a ρd ηI gI wI k‖ ^ 2 /
    ((∫ ω, ‖iuBeamformingUncertainty μ a ρd ηI gI wI k ω‖ ^ 2 ∂μ) +
      (∑ k' ∈ Finset.univ.erase k, ∫ ω, ‖iuInterUserInterference a ρd ηI gI wI k k' ω‖ ^ 2 ∂μ) +
      (∑ j : Fin J, ∫ ω, ‖iuEnergyUserInterference a ρd ηE gI wE k j ω‖ ^ 2 ∂μ) + 1)

/-- Downlink ergodic spectral efficiency
`\mathrm{SE}_k = (1 - \tau / \tau_c)\log_2(1 + \mathrm{SINR}_k)` in bit/s/Hz (`eq:SEk:Ex`). -/
@[expose] noncomputable def iuErgodicSe (τ τc sinr : ℝ) : ℝ := (1 - τ / τc) * Real.logb 2 (1 + sinr)

/-- Closed-form effective SINR `\mathrm{SINR}_k^{\mathrm{PZF}}` under PZF precoding at I-APs and
PMRT precoding at E-APs (`eq:SINE:PPZF`, Proposition 1). -/
@[expose] noncomputable def ppzfClosedFormSinr {M K J : ℕ} (L : ℕ) (a : Fin M → ℝ) (ρd : ℝ)
    (ηI : Fin M → Fin K → ℝ) (ηE : Fin M → Fin J → ℝ) (βI γI : Fin M → Fin K → ℝ) (k : Fin K) : ℝ :=
  (((L : ℝ) - (K : ℝ)) * (∑ m : Fin M, Real.sqrt (a m * ηI m k * γI m k)) ^ 2) /
  ((∑ k' : Fin K, ∑ m : Fin M, a m * ηI m k' * (βI m k - γI m k)) +
    (∑ j : Fin J, ∑ m : Fin M, (1 - a m) * ηE m j * (βI m k - γI m k)) + 1 / ρd)

/-! ### Second-Moment Helpers and Proposition 1 (`Theorem:SE:PPZF`, `eq:SINE:PPZF`) -/

private lemma memLp_eval_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ} {g : Ω → Fin L → ℂ} {Sigma : Matrix (Fin L) (Fin L) ℂ}
    (hg_law : HasLaw g (properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma) μ) (l : Fin L) :
    MemLp (fun ω ↦ g ω l) 2 μ := by
  have h1 := memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma l 2 (by simp)
  rw [← hg_law.map_eq] at h1
  exact (memLp_map_measure_iff h1.aestronglyMeasurable hg_law.aemeasurable).mp h1

private lemma integral_mul_conj_eq_ofReal_normSq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hf : MemLp f 2 μ) (hf_meas : Measurable f) :
    ∫ ω, f ω * star (f ω) ∂μ = ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hconj : (fun ω ↦ f ω * star (f ω)) = fun ω ↦ ((‖f ω‖ ^ 2 : ℝ) : ℂ) :=
    funext fun ω ↦ by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hofR := Complex.ofRealCLM.integral_comp_comm
    ((memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mp hf)
  simp only [Complex.ofRealCLM_apply] at hofR
  rw [hconj, hofR]

private lemma integrable_and_integral_dotProduct_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℕ}
    {g w : Ω → Fin L → ℂ} {σ2 : ℝ}
    (hg_law : HasLaw g (properComplexGaussianMeasure (0 : Fin L → ℂ) ((σ2 : ℂ) • 1)) μ)
    (hw_meas : ∀ l, Measurable fun ω ↦ w ω l)
    (hw_int : Integrable (fun ω ↦ vecNormSq (w ω)) μ)
    (hind : IndepFun g w μ) :
    Integrable (fun ω ↦ star (g ω) ⬝ᵥ w ω) μ ∧ ∫ ω, star (g ω) ⬝ᵥ w ω ∂μ = 0 := by
  let Sigma := (σ2 : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  have hg_lp : ∀ l : Fin L, MemLp (fun ω ↦ star (g ω l)) 2 μ :=
    fun l ↦ (memLp_eval_of_hasLaw_properComplexGaussian hg_law l).star
  have hw_lp : ∀ l : Fin L, MemLp (fun ω ↦ w ω l) 2 μ :=
    memLp_eval_of_integrable_vecNormSq hw_meas hw_int
  have hg_zero : ∀ l : Fin L, ∫ ω, star (g ω l) ∂μ = 0 := by
    intro l
    have hint_g : Integrable (fun ω ↦ g ω l) μ :=
      (memLp_eval_of_hasLaw_properComplexGaussian hg_law l).integrable (by norm_num)
    have hc : ∫ ω, star (g ω l) ∂μ = star (∫ ω, g ω l ∂μ) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_g
    have hint_id : Integrable (id : (Fin L → ℂ) → (Fin L → ℂ))
        (properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma) :=
      integrable_pi_iff.mpr fun j ↦
        (memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma j 2 (by simp)).integrable
          (by norm_num)
    have hz : ∫ z : Fin L → ℂ, z l ∂properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma = 0 := by
      simpa [integral_id_properComplexGaussianMeasure] using
        (ContinuousLinearMap.proj l : (Fin L → ℂ) →L[ℝ] ℂ).integral_comp_comm hint_id
    have hmap : ∫ ω, g ω l ∂μ =
        ∫ z : Fin L → ℂ, z l ∂properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma :=
      hg_law.integral_comp (continuous_apply l).aestronglyMeasurable
    rw [hc, hmap, hz, star_zero]
  have hint_l : ∀ l : Fin L, Integrable (fun ω ↦ star (g ω l) * w ω l) μ :=
    fun l ↦ (hg_lp l).integrable_mul (hw_lp l)
  simp only [dotProduct, Pi.star_apply]
  refine ⟨integrable_finsetSum Finset.univ fun l _ ↦ hint_l l, ?_⟩
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hind_l : IndepFun (fun ω ↦ star (g ω l)) (fun ω ↦ w ω l) μ :=
    hind.comp (continuous_star.measurable.comp (measurable_pi_apply l)) (measurable_pi_apply l)
  rw [hind_l.integral_fun_mul_eq_mul_integral (hg_lp l).aestronglyMeasurable
    (hw_lp l).aestronglyMeasurable, hg_zero l, zero_mul]

private lemma integrable_and_integral_normSq_dotProduct_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ}
    {g w : Ω → Fin L → ℂ} {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    (hg_law : HasLaw g (properComplexGaussianMeasure (0 : Fin L → ℂ) ((σ2 : ℂ) • 1)) μ)
    (hw_meas : ∀ l, Measurable fun ω ↦ w ω l)
    (hw_int : Integrable (fun ω ↦ vecNormSq (w ω)) μ)
    (hind : IndepFun g w μ) :
    Integrable (fun ω ↦ ‖star (g ω) ⬝ᵥ w ω‖ ^ 2) μ ∧
      ∫ ω, ‖star (g ω) ⬝ᵥ w ω‖ ^ 2 ∂μ = σ2 * ∫ ω, vecNormSq (w ω) ∂μ := by
  let Sigma := (σ2 : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  have hSigma : Sigma.PosSemidef := posSemidef_ofReal_smul_one hσ2
  have hg_lp : ∀ l : Fin L, MemLp (fun ω ↦ g ω l) 2 μ :=
    memLp_eval_of_hasLaw_properComplexGaussian hg_law
  have hw_lp : ∀ l : Fin L, MemLp (fun ω ↦ w ω l) 2 μ :=
    memLp_eval_of_integrable_vecNormSq hw_meas hw_int
  let fg1 : Fin L → Fin L → (Fin L → ℂ) → ℂ := fun l₁ l₂ z ↦ star (z l₁) * z l₂
  let fg2 : Fin L → Fin L → (Fin L → ℂ) → ℂ := fun l₁ l₂ z ↦ z l₁ * star (z l₂)
  have hfg1_meas : ∀ l₁ l₂ : Fin L, Measurable (fg1 l₁ l₂) := fun l₁ l₂ ↦
    ((continuous_star.comp (continuous_apply l₁)).mul (continuous_apply l₂)).measurable
  have hfg2_meas : ∀ l₁ l₂ : Fin L, Measurable (fg2 l₁ l₂) := fun l₁ l₂ ↦
    ((continuous_apply l₁).mul (continuous_star.comp (continuous_apply l₂))).measurable
  have hind_l : ∀ l₁ l₂ : Fin L, IndepFun (fg1 l₁ l₂ ∘ g) (fg2 l₁ l₂ ∘ w) μ :=
    fun l₁ l₂ ↦ hind.comp (hfg1_meas l₁ l₂) (hfg2_meas l₁ l₂)
  have hint_term : ∀ l₁ l₂ : Fin L,
      Integrable (fun ω ↦ (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    fun l₁ l₂ ↦ (hind_l l₁ l₂).integrable_mul
      ((hg_lp l₁).star.integrable_mul (hg_lp l₂)) ((hw_lp l₁).integrable_mul (hw_lp l₂).star)
  have hnorm_eq : (fun ω ↦ ‖star (g ω) ⬝ᵥ w ω‖ ^ 2) =
      fun ω ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂))).re := by
    funext ω
    have h1 : ((‖star (g ω) ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ) =
        (star (g ω) ⬝ᵥ w ω) * star (star (g ω) ⬝ᵥ w ω) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [← Complex.ofReal_re (‖star (g ω) ⬝ᵥ w ω‖ ^ 2), h1]
    congr 1; simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring
  have hint_row : ∀ l₁ : Fin L, Integrable (fun ω ↦
      ∑ l₂ : Fin L, (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    fun l₁ ↦ integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂
  have hint_sum : Integrable (fun ω ↦
      ∑ l₁ : Fin L, ∑ l₂ : Fin L, (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂))) μ :=
    integrable_finsetSum Finset.univ fun l₁ _ ↦ hint_row l₁
  have hre := RCLike.reCLM.integral_comp_comm hint_sum
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  refine ⟨by rw [hnorm_eq]; exact hint_sum.re, ?_⟩
  rw [hnorm_eq, hre, integral_finsetSum Finset.univ fun l₁ _ ↦ hint_row l₁, Complex.re_sum]
  have hterm_val : ∀ l₁ l₂ : Fin L,
      ∫ ω, (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂)) ∂μ =
        if l₁ = l₂ then (σ2 : ℂ) * ∫ ω, w ω l₁ * star (w ω l₁) ∂μ else 0 := by
    intro l₁ l₂
    change ∫ ω, (fg1 l₁ l₂ ∘ g) ω * (fg2 l₁ l₂ ∘ w) ω ∂μ = _
    rw [(hind_l l₁ l₂).integral_fun_mul_eq_mul_integral
      ((hg_lp l₁).star.integrable_mul (hg_lp l₂)).aestronglyMeasurable
      ((hw_lp l₁).integrable_mul (hw_lp l₂).star).aestronglyMeasurable]
    have hg_cov : ∫ ω, star (g ω l₁) * g ω l₂ ∂μ = Sigma l₂ l₁ := by
      have hcomm : (fun ω ↦ star (g ω l₁) * g ω l₂) = fun ω ↦ fg2 l₂ l₁ (g ω) :=
        funext fun ω ↦ by simp only [fg2]; ring
      have hmap : ∫ ω, fg2 l₂ l₁ (g ω) ∂μ =
          ∫ z : Fin L → ℂ, fg2 l₂ l₁ z ∂properComplexGaussianMeasure (0 : Fin L → ℂ) Sigma :=
        hg_law.integral_comp (hfg2_meas l₂ l₁).aestronglyMeasurable
      rw [hcomm, hmap]
      simpa [fg2] using
        integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ) hSigma l₂ l₁
    change (∫ ω, star (g ω l₁) * g ω l₂ ∂μ) * ∫ ω, w ω l₁ * star (w ω l₂) ∂μ = _
    rw [hg_cov]
    by_cases hl : l₁ = l₂
    · subst hl; simp [Sigma]
    · simp [Sigma, hl, Ne.symm hl]
  have hrow : ∀ l₁ : Fin L,
      (∫ ω, ∑ l₂ : Fin L, (star (g ω l₁) * g ω l₂) * (w ω l₁ * star (w ω l₂)) ∂μ).re =
        σ2 * ∫ ω, ‖w ω l₁‖ ^ 2 ∂μ := by
    intro l₁
    rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_term l₁ l₂]
    simp_rw [hterm_val l₁, Finset.sum_ite_eq Finset.univ l₁]
    simp only [Finset.mem_univ, ↓reduceIte,
      integral_mul_conj_eq_ofReal_normSq (hw_lp l₁) (hw_meas l₁),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hrow, ← Finset.mul_sum, vecNormSq_apply]
  rw [integral_finsetSum Finset.univ fun l _ ↦
    (memLp_two_iff_integrable_sq_norm (hw_meas l).aestronglyMeasurable).mp (hw_lp l)]

private lemma integral_normSq_sum_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ}
    (Y : Fin M → Ω → ℂ) (hY_meas : ∀ m, Measurable (Y m))
    (hY_lp : ∀ m, MemLp (Y m) 2 μ) (hY_zero : ∀ m, ∫ ω, Y m ω ∂μ = 0)
    (hY_ind : iIndepFun Y μ) :
    ∫ ω, ‖∑ m : Fin M, Y m ω‖ ^ 2 ∂μ = ∑ m : Fin M, ∫ ω, ‖Y m ω‖ ^ 2 ∂μ := by
  have hint_prod : ∀ m₁ m₂ : Fin M, Integrable (fun ω ↦ Y m₁ ω * star (Y m₂ ω)) μ :=
    fun m₁ m₂ ↦ (hY_lp m₁).integrable_mul (hY_lp m₂).star
  have hnorm_eq : (fun ω ↦ ‖∑ m : Fin M, Y m ω‖ ^ 2) =
      fun ω ↦ (∑ m₁ : Fin M, ∑ m₂ : Fin M, Y m₁ ω * star (Y m₂ ω)).re := by
    funext ω
    have h1 : ((‖∑ m : Fin M, Y m ω‖ ^ 2 : ℝ) : ℂ) =
        (∑ m : Fin M, Y m ω) * star (∑ m : Fin M, Y m ω) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [← Complex.ofReal_re (‖∑ m : Fin M, Y m ω‖ ^ 2), h1]
    congr 1; simp only [star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hint_row : ∀ m₁ : Fin M, Integrable (fun ω ↦ ∑ m₂ : Fin M, Y m₁ ω * star (Y m₂ ω)) μ :=
    fun m₁ ↦ integrable_finsetSum Finset.univ fun m₂ _ ↦ hint_prod m₁ m₂
  have hint_sum : Integrable (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, Y m₁ ω * star (Y m₂ ω)) μ :=
    integrable_finsetSum Finset.univ fun m₁ _ ↦ hint_row m₁
  have hre := RCLike.reCLM.integral_comp_comm hint_sum
  simp only [RCLike.reCLM_apply, RCLike.re_eq_complex_re] at hre
  rw [hnorm_eq, hre, integral_finsetSum Finset.univ fun m₁ _ ↦ hint_row m₁, Complex.re_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hint_prod m₁ m₂, Finset.sum_eq_single m₁]
  · rw [integral_mul_conj_eq_ofReal_normSq (hY_lp m₁) (hY_meas m₁), Complex.ofReal_re]
  · intro m₂ _ hm2
    have hind12 : IndepFun (Y m₁) (fun ω ↦ star (Y m₂ ω)) μ :=
      (hY_ind.indepFun hm2.symm).comp measurable_id continuous_star.measurable
    rw [hind12.integral_fun_mul_eq_mul_integral (hY_lp m₁).aestronglyMeasurable
      ((hY_lp m₂).star.integrable (by norm_num)).aestronglyMeasurable, hY_zero m₁, zero_mul]
  · intro hm1; exact absurd (Finset.mem_univ m₁) hm1

private lemma integral_normSq_ap_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M L : ℕ} (c : Fin M → ℝ) (hc : ∀ m, 0 ≤ c m)
    (gtilde : Fin M → Ω → Fin L → ℂ) (w : Fin M → Ω → Fin L → ℂ)
    (σ2 : Fin M → ℝ) (hσ2 : ∀ m, 0 ≤ σ2 m)
    (hgtilde_meas : ∀ m, Measurable (gtilde m)) (hw_meas : ∀ m, Measurable (w m))
    (hgtilde_law : ∀ m, HasLaw (gtilde m)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((σ2 m : ℂ) • 1)) μ)
    (hw_int : ∀ m, Integrable (fun ω ↦ vecNormSq (w m ω)) μ)
    (hw_one : ∀ m, ∫ ω, vecNormSq (w m ω) ∂μ = 1)
    (hind_gw : ∀ m, IndepFun (gtilde m) (w m) μ)
    (hind_ap : iIndepFun (fun m ω ↦ (gtilde m ω, w m ω)) μ) :
    ∫ ω, ‖∑ m : Fin M, ((Real.sqrt (c m) : ℝ) : ℂ) * (star (gtilde m ω) ⬝ᵥ w m ω)‖ ^ 2 ∂μ =
      ∑ m : Fin M, c m * σ2 m := by
  let Y : Fin M → Ω → ℂ := fun m ω ↦ ((Real.sqrt (c m) : ℝ) : ℂ) * (star (gtilde m ω) ⬝ᵥ w m ω)
  have hw_meas_l : ∀ m l, Measurable fun ω ↦ w m ω l :=
    fun m l ↦ measurable_pi_iff.mp (hw_meas m) l
  have hY_second : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖Y m ω‖ ^ 2) μ ∧ ∫ ω, ‖Y m ω‖ ^ 2 ∂μ = c m * σ2 m := by
    intro m
    obtain ⟨hint_sq, hval_sq⟩ := integrable_and_integral_normSq_dotProduct_of_indepFun
      (hσ2 m) (hgtilde_law m) (hw_meas_l m) (hw_int m) (hind_gw m)
    have heq : (fun ω ↦ ‖Y m ω‖ ^ 2) = fun ω ↦ c m * ‖star (gtilde m ω) ⬝ᵥ w m ω‖ ^ 2 :=
      funext fun ω ↦ by
        simp only [Y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hc m)]
    exact ⟨by rw [heq]; exact hint_sq.const_mul _,
      by rw [heq, integral_const_mul, hval_sq, hw_one m, mul_one]⟩
  have hY_meas : ∀ m : Fin M, Measurable (Y m) := fun m ↦ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun l _ ↦
      (continuous_star.measurable.comp (measurable_pi_iff.mp (hgtilde_meas m) l)).mul
        (hw_meas_l m l))
  have hY_zero : ∀ m : Fin M, ∫ ω, Y m ω ∂μ = 0 := fun m ↦ by
    simp only [Y, integral_const_mul, (integrable_and_integral_dotProduct_zero_of_indepFun
      (hgtilde_law m) (hw_meas_l m) (hw_int m) (hind_gw m)).2, mul_zero]
  have hY_ind : iIndepFun Y μ :=
    hind_ap.comp (fun m q ↦ ((Real.sqrt (c m) : ℝ) : ℂ) * (star q.1 ⬝ᵥ q.2)) fun _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        (continuous_star.measurable.comp ((measurable_pi_apply l).comp measurable_fst)).mul
          ((measurable_pi_apply l).comp measurable_snd))
  rw [integral_normSq_sum_indep Y hY_meas
    (fun m ↦ (memLp_two_iff_integrable_sq_norm (hY_meas m).aestronglyMeasurable).mpr
      (hY_second m).1)
    hY_zero hY_ind]
  simp_rw [fun m ↦ (hY_second m).2]

private lemma integral_normSq_ap_channel_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K L : ℕ} (c : Fin M → ℝ) (hc : ∀ m, 0 ≤ c m)
    (gI ghatI gtildeI : Ω → Fin M → Fin K → Fin L → ℂ) (w : Fin M → Ω → Fin L → ℂ)
    (βI γI : Fin M → Fin K → ℝ) (hγI_le : ∀ m k, γI m k ≤ βI m k)
    (hgI_eq : ∀ ω m k, gI ω m k = ghatI ω m k + gtildeI ω m k)
    (hgtildeI_meas : ∀ m k, Measurable fun ω ↦ gtildeI ω m k)
    (hgtildeI_law : ∀ m k, HasLaw (fun ω ↦ gtildeI ω m k)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k - γI m k : ℝ) : ℂ) • 1)) μ)
    (hw_meas : ∀ m, Measurable (w m)) (hw_int : ∀ m, Integrable (fun ω ↦ vecNormSq (w m ω)) μ)
    (hw_one : ∀ m, ∫ ω, vecNormSq (w m ω) ∂μ = 1)
    (hind_gw : ∀ m k, IndepFun (fun ω ↦ gtildeI ω m k) (w m) μ)
    (hind_ap : ∀ k, iIndepFun (fun m ω ↦ (gtildeI ω m k, w m ω)) μ) (k : Fin K)
    (hae_zf : ∀ m, (fun ω ↦ star (ghatI ω m k) ⬝ᵥ w m ω) =ᵐ[μ] fun _ ↦ (0 : ℂ)) :
    ∫ ω, ‖∑ m : Fin M, ((Real.sqrt (c m) : ℝ) : ℂ) * (star (gI ω m k) ⬝ᵥ w m ω)‖ ^ 2 ∂μ =
      ∑ m : Fin M, c m * (βI m k - γI m k) := by
  have hae : (fun ω ↦ ‖∑ m : Fin M, ((Real.sqrt (c m) : ℝ) : ℂ) *
      (star (gI ω m k) ⬝ᵥ w m ω)‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖∑ m : Fin M, ((Real.sqrt (c m) : ℝ) : ℂ) *
        (star (gtildeI ω m k) ⬝ᵥ w m ω)‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hae_zf] with ω hω
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [hgI_eq, star_add, add_dotProduct, hω m, zero_add]
  rw [integral_congr_ae hae, integral_normSq_ap_weighted_sum c hc
    (fun m ω ↦ gtildeI ω m k) w (fun m ↦ βI m k - γI m k)
    (fun m ↦ sub_nonneg.mpr (hγI_le m k)) (fun m ↦ hgtildeI_meas m k) hw_meas
    (fun m ↦ hgtildeI_law m k) hw_int hw_one (fun m ↦ hind_gw m k) (hind_ap k)]

/-- **Proposition 1 (`Theorem:SE:PPZF`, `eq:SINE:PPZF`)**: Under PZF precoding at I-APs and
PMRT precoding at E-APs (`K < L`), the exact effective SINR `iuEffectiveSinr` of the `k`-th IU
equals the closed-form expression `ppzfClosedFormSinr`. -/
theorem ppzf_effectiveSinr_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (hKL : K < L)
    {a : Fin M → ℝ} (ha : ∀ m, a m = 0 ∨ a m = 1) {ρd : ℝ} (hρd : 0 < ρd)
    {ηI : Fin M → Fin K → ℝ} (hηI : ∀ m k, 0 ≤ ηI m k)
    {ηE : Fin M → Fin J → ℝ} (hηE : ∀ m j, 0 ≤ ηE m j)
    {βI γI : Fin M → Fin K → ℝ} (hγI_pos : ∀ m k, 0 < γI m k) (hγI_le : ∀ m k, γI m k ≤ βI m k)
    {γE : Fin M → Fin J → ℝ} (hγE_pos : ∀ m j, 0 < γE m j)
    (gI ghatI gtildeI : Ω → Fin M → Fin K → Fin L → ℂ) (ghatE : Ω → Fin M → Fin J → Fin L → ℂ)
    (hgI_eq : ∀ ω m k, gI ω m k = ghatI ω m k + gtildeI ω m k)
    (hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m))
    (hgtildeI_meas : ∀ m k, Measurable fun ω ↦ gtildeI ω m k)
    (hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j)
    (hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ)
    (hgtildeI_law : ∀ m k, HasLaw (fun ω ↦ gtildeI ω m k)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k - γI m k) : ℂ) • 1)) μ)
    (hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ)
    (hindep_err_est : ∀ m k, IndepFun (fun ω ↦ gtildeI ω m k)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m)) μ)
    (hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ)
    (hindep_ap : iIndepFun (fun (m : Fin M) (ω : Ω) ↦
      (iuEstMatrix (ghatI ω m), gtildeI ω m, ghatE ω m)) μ) (k : Fin K) :
    let wI : Ω → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k' ↦ pzfPrecoder L K (γI m k') (iuEstMatrix (ghatI ω m)) k'
    let wE : Ω → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j ↦ pmrtPrecoder L K (γE m j) (iuEstMatrix (ghatI ω m)) (ghatE ω m j)
    iuEffectiveSinr μ a ρd ηI ηE gI wI wE k = ppzfClosedFormSinr L a ρd ηI ηE βI γI k := by
  intro wI wE
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ by rcases ha m with h | h <;> simp [h]
  have ha1 : ∀ m, 0 ≤ 1 - a m := fun m ↦ by rcases ha m with h | h <;> simp [h]
  have hwI_meas : ∀ m k', Measurable fun ω ↦ wI ω m k' :=
    fun m k' ↦ (measurable_pzfPrecoder L K (γI m k') k').comp (hghatI_meas m)
  have hwE_meas : ∀ m j, Measurable fun ω ↦ wE ω m j :=
    fun m j ↦ (measurable_pmrtPrecoder L K (γE m j)).comp
      ((hghatI_meas m).prodMk (hghatE_meas m j))
  have hm_wI : ∀ m k', Measurable fun G : Matrix (Fin L) (Fin K) ℂ ↦
      vecNormSq (pzfPrecoder L K (γI m k') G k') :=
    fun m k' ↦ measurable_vecNormSq.comp (measurable_pzfPrecoder L K (γI m k') k')
  have hm_wE : ∀ m j, Measurable fun p : Matrix (Fin L) (Fin K) ℂ × (Fin L → ℂ) ↦
      vecNormSq (pmrtPrecoder L K (γE m j) p.1 p.2) :=
    fun m j ↦ measurable_vecNormSq.comp (measurable_pmrtPrecoder L K (γE m j))
  have hwI_normSq_int : ∀ m k', Integrable (fun ω ↦ vecNormSq (wI ω m k')) μ := fun m k' ↦ by
    have h1 := integrable_normSq_pzfPrecoder hKL (hγI_pos m) k'
    rw [← (hghatI_law m).map_eq] at h1
    exact (integrable_map_measure (hm_wI m k').aestronglyMeasurable
      (hghatI_law m).aemeasurable).mp h1
  have hwI_normSq_one : ∀ m k', ∫ ω, vecNormSq (wI ω m k') ∂μ = 1 := fun m k' ↦
    ((hghatI_law m).integral_comp (hm_wI m k').aestronglyMeasurable).trans
      (integral_normSq_pzfPrecoder hKL (hγI_pos m) k')
  have hwE_normSq_int : ∀ m j, Integrable (fun ω ↦ vecNormSq (wE ω m j)) μ := fun m j ↦ by
    have hprod_law := (hindep_estIE m j).hasLaw_prod (hghatI_law m) (hghatE_law m j)
    have h1 := integrable_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j)
    rw [← hprod_law.map_eq] at h1
    exact (integrable_map_measure (hm_wE m j).aestronglyMeasurable hprod_law.aemeasurable).mp h1
  have hwE_normSq_one : ∀ m j, ∫ ω, vecNormSq (wE ω m j) ∂μ = 1 := fun m j ↦
    (((hindep_estIE m j).hasLaw_prod (hghatI_law m) (hghatE_law m j)).integral_comp
      (hm_wE m j).aestronglyMeasurable).trans
      (integral_normSq_pmrtPrecoder hKL (hγI_pos m) (hγE_pos m j))
  have hind_err_wI : ∀ m k₁ k₂, IndepFun (fun ω ↦ gtildeI ω m k₁) (fun ω ↦ wI ω m k₂) μ :=
    fun m k₁ k₂ ↦ (hindep_err_est m k₁).comp measurable_id
      ((measurable_pzfPrecoder L K (γI m k₂) k₂).comp measurable_fst)
  have hind_err_wE : ∀ m k₁ j, IndepFun (fun ω ↦ gtildeI ω m k₁) (fun ω ↦ wE ω m j) μ :=
    fun m k₁ j ↦ (hindep_err_est m k₁).comp measurable_id
      ((measurable_pmrtPrecoder L K (γE m j)).comp
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hae_unit : ∀ m, ∀ᵐ ω ∂μ,
      IsUnit ((iuEstMatrix (ghatI ω m))ᴴ * iuEstMatrix (ghatI ω m)).det := fun m ↦ by
    have hae := ae_isUnit_det_conjTranspose_mul_iuEstMatrix hKL.le (hγI_pos m)
    rw [← (hghatI_law m).map_eq] at hae
    exact (ae_map_iff (hghatI_law m).aemeasurable measurableSet_isUnit_det_gram).mp hae
  have hae_zfI : ∀ m k₁ k₂, (fun ω ↦ star (ghatI ω m k₁) ⬝ᵥ wI ω m k₂) =ᵐ[μ]
      fun _ ↦ if k₁ = k₂ then (pzfNormFactor L K (γI m k₂) : ℂ) else 0 := fun m k₁ k₂ ↦ by
    filter_upwards [hae_unit m] with ω hω
    simpa [wI, iuEstMatrix_apply] using star_col_dotProduct_pzfPrecoder hω k₁ k₂
  have hae_zfE : ∀ m k₁ j, (fun ω ↦ star (ghatI ω m k₁) ⬝ᵥ wE ω m j) =ᵐ[μ] fun _ ↦ (0 : ℂ) :=
    fun m k₁ j ↦ by
      filter_upwards [hae_unit m] with ω hω
      simpa [wE, iuEstMatrix_apply] using star_col_dotProduct_pmrtPrecoder hω (ghatE ω m j) k₁
  have hgtildeI_law' : ∀ m k₁, HasLaw (fun ω ↦ gtildeI ω m k₁)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k₁ - γI m k₁ : ℝ) : ℂ) • 1)) μ :=
    fun m k₁ ↦ by simpa [Complex.ofReal_sub] using hgtildeI_law m k₁
  have herr_dot_wI : ∀ m k₁ k₂,
      Integrable (fun ω ↦ star (gtildeI ω m k₁) ⬝ᵥ wI ω m k₂) μ ∧
        ∫ ω, star (gtildeI ω m k₁) ⬝ᵥ wI ω m k₂ ∂μ = 0 :=
    fun m k₁ k₂ ↦ integrable_and_integral_dotProduct_zero_of_indepFun (hgtildeI_law' m k₁)
      (fun l ↦ (measurable_pi_apply l).comp (hwI_meas m k₂))
      (hwI_normSq_int m k₂) (hind_err_wI m k₁ k₂)
  have hind_ap_wI : ∀ k' k₁, iIndepFun (fun m ω ↦ (gtildeI ω m k₁, wI ω m k')) μ := fun k' k₁ ↦
    hindep_ap.comp (fun m q ↦ (q.2.1 k₁, pzfPrecoder L K (γI m k') q.1 k')) fun m ↦
      ((measurable_pi_apply k₁).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pzfPrecoder L K (γI m k') k').comp measurable_fst)
  have hds_m : ∀ m : Fin M,
      ∫ ω, star (gI ω m k) ⬝ᵥ wI ω m k ∂μ = (pzfNormFactor L K (γI m k) : ℂ) := by
    intro m
    have hsplit : (fun ω ↦ star (gI ω m k) ⬝ᵥ wI ω m k) =
        fun ω ↦ star (ghatI ω m k) ⬝ᵥ wI ω m k + star (gtildeI ω m k) ⬝ᵥ wI ω m k :=
      funext fun ω ↦ by rw [hgI_eq, star_add, add_dotProduct]
    have hae_kk : (fun ω ↦ star (ghatI ω m k) ⬝ᵥ wI ω m k) =ᵐ[μ]
        fun _ ↦ (pzfNormFactor L K (γI m k) : ℂ) := by
      filter_upwards [hae_zfI m k k] with ω hω; simpa using hω
    rw [hsplit, integral_add ((integrable_const _).congr hae_kk.symm) (herr_dot_wI m k k).1,
      integral_congr_ae hae_kk, integral_const, (herr_dot_wI m k k).2]; simp [probReal_univ]
  have hds_normSq : ‖iuDesiredSignal μ a ρd ηI gI wI k‖ ^ 2 =
      ρd * ((L : ℝ) - (K : ℝ)) * (∑ m : Fin M, Real.sqrt (a m * ηI m k * γI m k)) ^ 2 := by
    have hds_eq : iuDesiredSignal μ a ρd ηI gI wI k =
        ((Real.sqrt ρd * Real.sqrt ((L : ℝ) - (K : ℝ)) *
          ∑ m : Fin M, Real.sqrt (a m * ηI m k * γI m k) : ℝ) : ℂ) := by
      simp only [iuDesiredSignal, hds_m, pzfNormFactor, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (ha0 m) hρd.le) (hηI m k)),
        ← Real.sqrt_mul hρd.le,
        ← Real.sqrt_mul (mul_nonneg hρd.le (sub_nonneg.mpr (Nat.cast_le.mpr hKL.le)))]
      congr 1; ring
    rw [hds_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)), mul_pow, mul_pow,
      Real.sq_sqrt hρd.le, Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr hKL.le))]
  have hbu_val : ∫ ω, ‖iuBeamformingUncertainty μ a ρd ηI gI wI k ω‖ ^ 2 ∂μ =
      ρd * ∑ m : Fin M, a m * ηI m k * (βI m k - γI m k) := by
    have hae_bu : (fun ω ↦ ‖iuBeamformingUncertainty μ a ρd ηI gI wI k ω‖ ^ 2) =ᵐ[μ]
        fun ω ↦ ‖∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k) : ℝ) : ℂ) *
          (star (gtildeI ω m k) ⬝ᵥ wI ω m k)‖ ^ 2 := by
      filter_upwards [ae_all_iff.mpr fun m ↦ by
        filter_upwards [hae_zfI m k k] with ω hω; simpa using hω] with ω hω
      congr 2; simp only [iuBeamformingUncertainty, hds_m]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [hgI_eq, star_add, add_dotProduct, hω m, add_sub_cancel_left]
    rw [integral_congr_ae hae_bu, integral_normSq_ap_weighted_sum
      (fun m ↦ a m * ρd * ηI m k) (fun m ↦ mul_nonneg (mul_nonneg (ha0 m) hρd.le) (hηI m k))
      (fun m ω ↦ gtildeI ω m k) (fun m ω ↦ wI ω m k)
      (fun m ↦ βI m k - γI m k) (fun m ↦ sub_nonneg.mpr (hγI_le m k))
      (fun m ↦ hgtildeI_meas m k) (fun m ↦ hwI_meas m k) (fun m ↦ hgtildeI_law' m k)
      (fun m ↦ hwI_normSq_int m k) (fun m ↦ hwI_normSq_one m k) (fun m ↦ hind_err_wI m k k)
      (hind_ap_wI k k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hiui_val : ∀ k' ∈ Finset.univ.erase k,
      ∫ ω, ‖iuInterUserInterference a ρd ηI gI wI k k' ω‖ ^ 2 ∂μ =
        ρd * ∑ m : Fin M, a m * ηI m k' * (βI m k - γI m k) := by
    intro k' hk'
    have hne : k ≠ k' := (Finset.ne_of_mem_erase hk').symm
    rw [show (fun ω ↦ ‖iuInterUserInterference a ρd ηI gI wI k k' ω‖ ^ 2) =
          fun ω ↦ ‖∑ m : Fin M, ((Real.sqrt (a m * ρd * ηI m k') : ℝ) : ℂ) *
            (star (gI ω m k) ⬝ᵥ wI ω m k')‖ ^ 2 from rfl,
      integral_normSq_ap_channel_sum (fun m ↦ a m * ρd * ηI m k')
        (fun m ↦ mul_nonneg (mul_nonneg (ha0 m) hρd.le) (hηI m k'))
        gI ghatI gtildeI (fun m ω ↦ wI ω m k') βI γI hγI_le hgI_eq hgtildeI_meas hgtildeI_law'
        (fun m ↦ hwI_meas m k') (fun m ↦ hwI_normSq_int m k') (fun m ↦ hwI_normSq_one m k')
        (fun m k₁ ↦ hind_err_wI m k₁ k') (hind_ap_wI k') k
        (fun m ↦ by filter_upwards [hae_zfI m k k'] with ω hω; simpa [hne] using hω),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have heui_val : ∀ j : Fin J,
      ∫ ω, ‖iuEnergyUserInterference a ρd ηE gI wE k j ω‖ ^ 2 ∂μ =
        ρd * ∑ m : Fin M, (1 - a m) * ηE m j * (βI m k - γI m k) := by
    intro j
    rw [show (fun ω ↦ ‖iuEnergyUserInterference a ρd ηE gI wE k j ω‖ ^ 2) =
          fun ω ↦ ‖∑ m : Fin M, ((Real.sqrt ((1 - a m) * ρd * ηE m j) : ℝ) : ℂ) *
            (star (gI ω m k) ⬝ᵥ wE ω m j)‖ ^ 2 from rfl,
      integral_normSq_ap_channel_sum (fun m ↦ (1 - a m) * ρd * ηE m j)
        (fun m ↦ mul_nonneg (mul_nonneg (ha1 m) hρd.le) (hηE m j))
        gI ghatI gtildeI (fun m ω ↦ wE ω m j) βI γI hγI_le hgI_eq hgtildeI_meas hgtildeI_law'
        (fun m ↦ hwE_meas m j) (fun m ↦ hwE_normSq_int m j) (fun m ↦ hwE_normSq_one m j)
        (fun m k₁ ↦ hind_err_wE m k₁ j)
        (fun k₁ ↦ hindep_ap.comp (fun m q ↦ (q.2.1 k₁, pmrtPrecoder L K (γE m j) q.1 (q.2.2 j)))
          (fun m ↦ ((measurable_pi_apply k₁).comp (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_pmrtPrecoder L K (γE m j)).comp
              (measurable_fst.prodMk ((measurable_pi_apply j).comp
                (measurable_snd.comp measurable_snd))))))
        k (fun m ↦ hae_zfE m k j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [iuEffectiveSinr, ppzfClosedFormSinr, hds_normSq, hbu_val]
  rw [Finset.sum_congr rfl fun k' hk' ↦ hiui_val k' hk',
    Finset.sum_congr rfl fun j _ ↦ heui_val j]
  have hsum_k :
      (ρd * ∑ m : Fin M, a m * ηI m k * (βI m k - γI m k)) +
        (∑ k' ∈ Finset.univ.erase k, ρd * ∑ m : Fin M, a m * ηI m k' * (βI m k - γI m k)) =
      ρd * ∑ k' : Fin K, ∑ m : Fin M, a m * ηI m k' * (βI m k - γI m k) := by
    rw [← Finset.mul_sum, ← mul_add,
      Finset.add_sum_erase Finset.univ (fun k' ↦ ∑ m : Fin M, a m * ηI m k' * (βI m k - γI m k))
        (Finset.mem_univ k)]
  have hden : ∀ A : ℝ, ρd * A + 1 = ρd * (A + 1 / ρd) := fun A ↦ by field_simp [hρd.ne']
  rw [hsum_k, ← Finset.mul_sum, ← mul_add, hden, mul_assoc ρd]
  exact mul_div_mul_left _ _ hρd.ne'

/-- **Proposition 1 (`Theorem:SE:PPZF`, `eq:SEk:Ex`, `eq:SINE:PPZF`)**: Closed-form downlink
ergodic spectral efficiency of the `k`-th IU under PZF at I-APs and PMRT at E-APs. -/
theorem ppzf_ergodicSe_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M K J L : ℕ} (hKL : K < L) (τ τc : ℝ)
    {a : Fin M → ℝ} (ha : ∀ m, a m = 0 ∨ a m = 1) {ρd : ℝ} (hρd : 0 < ρd)
    {ηI : Fin M → Fin K → ℝ} (hηI : ∀ m k, 0 ≤ ηI m k)
    {ηE : Fin M → Fin J → ℝ} (hηE : ∀ m j, 0 ≤ ηE m j)
    {βI γI : Fin M → Fin K → ℝ} (hγI_pos : ∀ m k, 0 < γI m k) (hγI_le : ∀ m k, γI m k ≤ βI m k)
    {γE : Fin M → Fin J → ℝ} (hγE_pos : ∀ m j, 0 < γE m j)
    (gI ghatI gtildeI : Ω → Fin M → Fin K → Fin L → ℂ) (ghatE : Ω → Fin M → Fin J → Fin L → ℂ)
    (hgI_eq : ∀ ω m k, gI ω m k = ghatI ω m k + gtildeI ω m k)
    (hghatI_meas : ∀ m, Measurable fun ω ↦ iuEstMatrix (ghatI ω m))
    (hgtildeI_meas : ∀ m k, Measurable fun ω ↦ gtildeI ω m k)
    (hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j)
    (hghatI_law : ∀ m, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ)
    (hgtildeI_law : ∀ m k, HasLaw (fun ω ↦ gtildeI ω m k)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k - γI m k) : ℂ) • 1)) μ)
    (hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ)
    (hindep_err_est : ∀ m k, IndepFun (fun ω ↦ gtildeI ω m k)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m)) μ)
    (hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ)
    (hindep_ap : iIndepFun (fun (m : Fin M) (ω : Ω) ↦
      (iuEstMatrix (ghatI ω m), gtildeI ω m, ghatE ω m)) μ) (k : Fin K) :
    let wI : Ω → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k' ↦ pzfPrecoder L K (γI m k') (iuEstMatrix (ghatI ω m)) k'
    let wE : Ω → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j ↦ pmrtPrecoder L K (γE m j) (iuEstMatrix (ghatI ω m)) (ghatE ω m j)
    iuErgodicSe τ τc (iuEffectiveSinr μ a ρd ηI ηE gI wI wE k) =
      iuErgodicSe τ τc (ppzfClosedFormSinr L a ρd ηI ηE βI γI k) :=
  congrArg (iuErgodicSe τ τc) (ppzf_effectiveSinr_eq hKL ha hρd hηI hηE hγI_pos hγI_le hγE_pos
    gI ghatI gtildeI ghatE hgI_eq hghatI_meas hgtildeI_meas hghatE_meas hghatI_law hgtildeI_law
    hghatE_law hindep_err_est hindep_estIE hindep_ap k)

/-! ### Non-Vacuity Witness for Proposition 1 -/

private lemma indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have h1 : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := rfl
  have h2 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  have h3 : (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t := by ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma indepFun_precomp_mp {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν : Measure α}
    {φ : Ω → α} (hmp : MeasurePreserving φ μ ν) {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g ν) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro s t hs ht
  rw [show ((f ∘ φ) ⁻¹' s) ∩ ((g ∘ φ) ⁻¹' t) = φ ⁻¹' ((f ⁻¹' s) ∩ (g ⁻¹' t)) from rfl,
    show (f ∘ φ) ⁻¹' s = φ ⁻¹' (f ⁻¹' s) from rfl,
    show (g ∘ φ) ⁻¹' t = φ ⁻¹' (g ⁻¹' t) from rfl,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]
  exact hind s t hs ht

/-- Concrete product probability space witness (`M = 2, K = 2, J = 2, L = 4`) verifying that all
Gaussian marginal, channel decomposition, and independence hypotheses of `ppzf_effectiveSinr_eq`
hold jointly and yield a strictly positive closed-form SINR. -/
theorem exists_ppzf_channel_model_witness :
    let M := 2; let K := 2; let J := 2; let L := 4
    let a : Fin M → ℝ := ![1, 0]; let ρd : ℝ := 1
    let ηI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2; let ηE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let βI : Fin M → Fin K → ℝ := fun _ _ ↦ 1; let γI : Fin M → Fin K → ℝ := fun _ _ ↦ 1 / 2
    let γE : Fin M → Fin J → ℝ := fun _ _ ↦ 1 / 2
    let ApSpace := (Fin K → Fin L → ℂ) × Matrix (Fin L) (Fin K) ℂ × (Fin J → Fin L → ℂ)
    let μAp : Fin M → Measure ApSpace := fun m ↦
      (Measure.pi fun k : Fin K ↦
          properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k - γI m k) : ℂ) • 1)).prod
        ((complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))).prod
          (Measure.pi fun j : Fin J ↦
            properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)))
    let μ : Measure (Fin M → ApSpace) := Measure.pi μAp
    let ghatI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ := fun ω m k l ↦ (ω m).2.1 l k
    let gtildeI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ := fun ω m k ↦ (ω m).1 k
    let ghatE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ := fun ω m j ↦ (ω m).2.2 j
    let gI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k ↦ ghatI ω m k + gtildeI ω m k
    let wI : (Fin M → ApSpace) → Fin M → Fin K → Fin L → ℂ :=
      fun ω m k' ↦ pzfPrecoder L K (γI m k') (iuEstMatrix (ghatI ω m)) k'
    let wE : (Fin M → ApSpace) → Fin M → Fin J → Fin L → ℂ :=
      fun ω m j ↦ pmrtPrecoder L K (γE m j) (iuEstMatrix (ghatI ω m)) (ghatE ω m j)
    (∀ m, apAvgPowerConstraint a ηI ηE m) ∧
      iuEffectiveSinr μ a ρd ηI ηE gI wI wE 0 = ppzfClosedFormSinr L a ρd ηI ηE βI γI 0 ∧
      0 < ppzfClosedFormSinr L a ρd ηI ηE βI γI 0 := by
  intro M K J L a ρd ηI ηE βI γI γE ApSpace μAp μ ghatI gtildeI ghatE gI wI wE
  have hprob_ap : ∀ m : Fin M, IsProbabilityMeasure (μAp m) :=
    fun m ↦ by dsimp [μAp]; infer_instance
  let _ : ∀ m : Fin M, IsProbabilityMeasure (μAp m) := hprob_ap
  have hiu_eq : ∀ ω m, iuEstMatrix (ghatI ω m) = (ω m).2.1 := fun _ _ ↦ by ext _ _; rfl
  have hmeas_eval : ∀ m : Fin M, Measurable (fun ω : Fin M → ApSpace ↦ ω m) := measurable_pi_apply
  have hghatI_meas : ∀ m : Fin M, Measurable fun ω ↦ iuEstMatrix (ghatI ω m) := by
    intro m; simp_rw [hiu_eq]; exact measurable_fst.comp (measurable_snd.comp (hmeas_eval m))
  have hgtildeI_meas : ∀ m k, Measurable fun ω ↦ gtildeI ω m k :=
    fun m k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (hmeas_eval m))
  have hghatE_meas : ∀ m j, Measurable fun ω ↦ ghatE ω m j := fun m j ↦
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (hmeas_eval m)))
  have hmp_m : ∀ m : Fin M, MeasurePreserving (fun ω : Fin M → ApSpace ↦ ω m) μ (μAp m) :=
    measurePreserving_eval μAp
  have hghatI_law : ∀ m : Fin M, HasLaw (fun ω ↦ iuEstMatrix (ghatI ω m))
      (complexGaussianMatrix L K 0 (Matrix.diagonal fun k ↦ (γI m k : ℂ))) μ := by
    intro m; simp_rw [hiu_eq]
    exact ⟨(measurable_fst.comp (measurable_snd.comp (hmeas_eval m))).aemeasurable,
      ((measurePreserving_fst.comp measurePreserving_snd).comp (hmp_m m)).map_eq⟩
  have hgtildeI_law : ∀ m k, HasLaw (fun ω ↦ gtildeI ω m k)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((βI m k - γI m k) : ℂ) • 1)) μ :=
    fun m k ↦ ⟨(hgtildeI_meas m k).aemeasurable,
      ((measurePreserving_eval _ k).comp (measurePreserving_fst.comp (hmp_m m))).map_eq⟩
  have hghatE_law : ∀ m j, HasLaw (fun ω ↦ ghatE ω m j)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γE m j : ℂ) • 1)) μ :=
    fun m j ↦ ⟨(hghatE_meas m j).aemeasurable,
      ((measurePreserving_eval _ j).comp
        ((measurePreserving_snd.comp measurePreserving_snd).comp (hmp_m m))).map_eq⟩
  have hindep_err_est : ∀ m k, IndepFun (fun ω ↦ gtildeI ω m k)
      (fun ω ↦ (iuEstMatrix (ghatI ω m), ghatE ω m)) μ := by
    intro m k; simp_rw [hiu_eq]
    exact indepFun_precomp_mp (hmp_m m) ((measurable_pi_apply k).comp measurable_fst)
      measurable_snd ((indepFun_prod_fst_snd _ _).comp (measurable_pi_apply k) measurable_id)
  have hindep_estIE : ∀ m j, IndepFun (fun ω ↦ iuEstMatrix (ghatI ω m))
      (fun ω ↦ ghatE ω m j) μ := by
    intro m j; simp_rw [hiu_eq]
    exact indepFun_precomp_mp (measurePreserving_snd.comp (hmp_m m)) measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)
      ((indepFun_prod_fst_snd _ _).comp measurable_id (measurable_pi_apply j))
  have hindep_ap : iIndepFun (fun (m : Fin M) (ω : Fin M → ApSpace) ↦
      (iuEstMatrix (ghatI ω m), gtildeI ω m, ghatE ω m)) μ := by
    simp_rw [hiu_eq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun (_ : Fin M) (p : ApSpace) ↦ (p.2.1, p.1, p.2.2))
      (fun _ ↦ (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · fin_cases m <;> norm_num [apAvgPowerConstraint, a, ηI, ηE, Fin.sum_univ_two]
  · exact ppzf_effectiveSinr_eq (by norm_num : K < L) (fun m ↦ by fin_cases m <;> simp [a])
      (by norm_num : (0 : ℝ) < ρd) (fun _ _ ↦ by norm_num [ηI]) (fun _ _ ↦ by norm_num [ηE])
      (fun _ _ ↦ by norm_num [γI]) (fun _ _ ↦ by norm_num [γI, βI]) (fun _ _ ↦ by norm_num [γE])
      gI ghatI gtildeI ghatE (fun _ _ _ ↦ rfl) hghatI_meas hgtildeI_meas hghatE_meas
      hghatI_law hgtildeI_law hghatE_law hindep_err_est hindep_estIE hindep_ap 0
  · dsimp only [M, K, J, L]
    norm_num [ppzfClosedFormSinr, a, ρd, ηI, ηE, βI, γI, Fin.sum_univ_two]

end Papers.arxiv_2402_00646
