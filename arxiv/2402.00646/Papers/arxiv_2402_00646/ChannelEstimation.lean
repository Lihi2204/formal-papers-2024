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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_00646.SystemModel
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Uplink Pilot LMMSE Channel Estimation for BD-RIS-Assisted Cell-Free Massive MIMO SWIPT

Formalizes uplink orthogonal pilot training, linear minimum mean-square error (LMMSE) channel
estimators, estimation error variances `\gamma_{mk}^I` and `\gamma_{mj}^E`, Gaussianity and
independence of IU channel estimates and estimation errors, and a joint Section IV parameter
configuration witness for `arXiv:2402.00646v1` (Section II.B and Section IV).

## Main declarations

* `Papers.arxiv_2402_00646.estVariance`, `Papers.arxiv_2402_00646.lmmseScale`,
  `Papers.arxiv_2402_00646.channelEstimate`, `Papers.arxiv_2402_00646.channelError`:
  LMMSE channel estimation variance, scalar LMMSE filter weight, channel estimate `\hat{g}`, and
  channel estimation error `\tilde{g} = g - \hat{g}`.
* `Papers.arxiv_2402_00646.hasLaw_pilotNoise_proj`: orthonormal pilot projection preserves the
  standard complex matrix-Gaussian noise distribution.
* `Papers.arxiv_2402_00646.hasLaw_and_indepFun_iuChannelEst_iuChannelErr`: exact distributions
  `CN(0, \gamma_{mk}^I I_L)` and `CN(0, (\beta_{mk}^I - \gamma_{mk}^I) I_L)` and independence of
  `\hat{g}_{mk}^I` and `\tilde{g}_{mk}^I`.
* `Papers.arxiv_2402_00646.sectionIVConfigWitness`: concrete Section IV parameter witness
  verifying BD-RIS scattering constraints, pilot budget, antenna margin, and positive estimation
  variances.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section II.B, lines 510–521,
  and Section IV, lines 877–893):
  * Eq. (8)–(9) (`phase:ULforCE`, `eq:gammaI_APIU`): `estVariance`, `lmmseScale`, `channelEstimate`,
    `channelError`, `hasLaw_pilotNoise_proj`, `hasLaw_and_indepFun_iuChannelEst_iuChannelErr`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2402_00646

/-! ### Uplink Training and LMMSE Channel Estimation (Section II.B) -/

/-- LMMSE channel estimation variance `γ = τ ρ_u g² / (τ ρ_u g + 1)` given training pilot length
`τ`, uplink training SNR `ρu`, and large-scale channel gain `gain` (`β_{mk}^I` or `δ_{mj}`). -/
@[expose] noncomputable def estVariance (τ ρu gain : ℝ) : ℝ :=
  τ * ρu * gain ^ 2 / (τ * ρu * gain + 1)

theorem estVariance_def (τ ρu gain : ℝ) :
    estVariance τ ρu gain = τ * ρu * gain ^ 2 / (τ * ρu * gain + 1) := rfl

theorem estVariance_nonneg {τ ρu gain : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hg : 0 ≤ gain) :
    0 ≤ estVariance τ ρu gain := by
  unfold estVariance
  positivity

theorem estVariance_pos {τ ρu gain : ℝ} (hτ : 0 < τ) (hρ : 0 < ρu) (hg : 0 < gain) :
    0 < estVariance τ ρu gain := by
  unfold estVariance
  positivity

theorem estVariance_le {τ ρu gain : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hg : 0 ≤ gain) :
    estVariance τ ρu gain ≤ gain := by
  unfold estVariance
  have hden : 0 < τ * ρu * gain + 1 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

theorem sub_estVariance_eq {τ ρu gain : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hg : 0 ≤ gain) :
    gain - estVariance τ ρu gain = gain / (τ * ρu * gain + 1) := by
  unfold estVariance
  have hden : τ * ρu * gain + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Scalar LMMSE filter gain `√(τ ρ_u) g / (τ ρ_u g + 1)`. -/
@[expose] noncomputable def lmmseScale (τ ρu gain : ℝ) : ℝ :=
  Real.sqrt (τ * ρu) * gain / (τ * ρu * gain + 1)

/-- LMMSE channel estimate `\hat{g} = lmmseScale(τ, ρu, gain) • (√(τ ρu) • g + w)` from true
channel `g` and projected pilot noise `w`. -/
@[expose] noncomputable def channelEstimate {L : ℕ} (τ ρu gain : ℝ) (g w : Fin L → ℂ) :
    Fin L → ℂ :=
  (lmmseScale τ ρu gain : ℂ) • ((((Real.sqrt (τ * ρu)) : ℝ) : ℂ) • g + w)

/-- Channel estimation error `\tilde{g} = g - \hat{g}`. -/
@[expose] noncomputable def channelError {L : ℕ} (τ ρu gain : ℝ) (g w : Fin L → ℂ) :
    Fin L → ℂ :=
  g - channelEstimate τ ρu gain g w

@[simp]
theorem channelEstimate_apply {L : ℕ} (τ ρu gain : ℝ) (g w : Fin L → ℂ) (l : Fin L) :
    channelEstimate τ ρu gain g w l =
      (lmmseScale τ ρu gain : ℂ) * (((Real.sqrt (τ * ρu) : ℝ) : ℂ) * g l + w l) := by
  simp [channelEstimate]

@[simp]
theorem channelError_apply {L : ℕ} (τ ρu gain : ℝ) (g w : Fin L → ℂ) (l : Fin L) :
    channelError τ ρu gain g w l = g l - channelEstimate τ ρu gain g w l := rfl

@[fun_prop]
theorem measurable_channelEstimate {L : ℕ} (τ ρu gain : ℝ) :
    Measurable fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelEstimate τ ρu gain p.1 p.2 := by
  refine Measurable.of_eval fun l ↦ ?_
  simp only [channelEstimate_apply]
  exact measurable_const.mul
    ((measurable_const.mul ((measurable_pi_apply l).comp measurable_fst)).add
      ((measurable_pi_apply l).comp measurable_snd))

@[fun_prop]
theorem measurable_channelError {L : ℕ} (τ ρu gain : ℝ) :
    Measurable fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelError τ ρu gain p.1 p.2 := by
  refine Measurable.of_eval fun l ↦ ?_
  simp only [channelError_apply, channelEstimate_apply]
  exact ((measurable_pi_apply l).comp measurable_fst).sub
    (measurable_const.mul ((measurable_const.mul ((measurable_pi_apply l).comp measurable_fst)).add
      ((measurable_pi_apply l).comp measurable_snd)))

/-- Projecting the `L × τ` standard complex Gaussian pilot noise matrix `W` onto an orthonormal
pilot matrix `Φ : Matrix (Fin τ) (Fin P) ℂ` (`Φᴴ * Φ = 1`) produces a standard `L × P` complex
Gaussian matrix whose columns are independent `CN(0, I_L)` vectors. -/
theorem hasLaw_pilotNoise_proj (L τ P : ℕ) {Φ : Matrix (Fin τ) (Fin P) ℂ} (hΦ : Φᴴ * Φ = 1) :
    HasLaw (fun W : Matrix (Fin L) (Fin τ) ℂ ↦ W * Φ)
      (stdComplexGaussianMatrix L P) (stdComplexGaussianMatrix L τ) := by
  refine ⟨(Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      Matrix.measurable_apply.mul_const _).aemeasurable, ?_⟩
  rw [stdComplexGaussianMatrix_def L τ, stdComplexGaussianMatrix_def L P,
    map_mul_right_complexGaussianMatrix L τ P 0 Matrix.PosDef.one.posSemidef Φ,
    Matrix.zero_mul, Matrix.mul_one, hΦ]

private lemma indepFun_mulVec_of_mul_cov_mul_conjTranspose_eq_zero
    {ι κ τ : Type*} [Fintype ι] [Finite κ] [Finite τ] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    {A : Matrix κ ι ℂ} {B : Matrix τ ι ℂ} (hAB : A * C * Bᴴ = 0) :
    IndepFun (fun g : ι → ℂ ↦ A *ᵥ g) (fun g : ι → ℂ ↦ B *ᵥ g)
      (properComplexGaussianMeasure (0 : ι → ℂ) C) := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  set S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := complexGaussianRealCovariance C
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hcross : A.realify * S * B.realify.transpose = 0 := by
    have hS_eq : S = (2⁻¹ : ℝ) • C.realify := complexGaussianRealCovariance_def C
    rw [hS_eq, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.realify_conjTranspose,
      ← Matrix.realify_mul, ← Matrix.realify_mul, hAB, Matrix.realify_zero, smul_zero]
  have hind_real :
      IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ A.realify.toEuclideanLin x)
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ B.realify.toEuclideanLin x)
        (multivariateGaussian (complexToRealEuclidean ι 0) S) :=
    (indepFun_matrix_multivariateGaussian_iff (complexToRealEuclidean ι 0) hS
      A.realify B.realify).2 hcross
  have hind_comp := hind_real.comp
    (complexToRealEuclidean κ).symm.continuous.measurable
    (complexToRealEuclidean τ).symm.continuous.measurable
  have hlaw : HasLaw (complexToRealEuclidean ι)
      (multivariateGaussian (complexToRealEuclidean ι 0) S)
      (properComplexGaussianMeasure (0 : ι → ℂ) C) :=
    HasLaw.mk (complexToRealEuclidean ι).continuous.measurable.aemeasurable
      (map_complexToRealEuclidean_properComplexGaussianMeasure 0 C)
  have hpair : IdentDistrib
      (fun g : ι → ℂ ↦ (A *ᵥ g, B *ᵥ g))
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ((complexToRealEuclidean κ).symm (A.realify.toEuclideanLin x),
          (complexToRealEuclidean τ).symm (B.realify.toEuclideanLin x)))
      (properComplexGaussianMeasure (0 : ι → ℂ) C)
      (multivariateGaussian (complexToRealEuclidean ι 0) S) := by
    let φ : EuclideanSpace ℝ (ι ⊕ ι) → (κ → ℂ) × (τ → ℂ) :=
      fun x ↦ ((complexToRealEuclidean κ).symm (A.realify.toEuclideanLin x),
        (complexToRealEuclidean τ).symm (B.realify.toEuclideanLin x))
    have hφ_meas : Measurable φ := by fun_prop
    have hcomp_eq : (fun g : ι → ℂ ↦ (A *ᵥ g, B *ᵥ g)) = φ ∘ complexToRealEuclidean ι := by
      funext g
      ext <;> simp [φ, ← complexToRealEuclidean_mulVec]
    rw [hcomp_eq]
    exact ((hasLaw_map hφ_meas.aemeasurable).fun_comp hlaw).identDistrib
      (hasLaw_map hφ_meas.aemeasurable)
  exact indepFun_of_identDistrib_pair hind_comp hpair.symm

private lemma lmmse_algebraic_identities {τ ρu β : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ β) :
    let c : ℂ := (lmmseScale τ ρu β : ℂ)
    let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
    let γ : ℂ := (estVariance τ ρu β : ℂ)
    (c * s) * (β : ℂ) * star (c * s) + c * star c = γ ∧
    (1 - c * s) * (β : ℂ) * star (1 - c * s) + (-c) * star (-c) = (β : ℂ) - γ ∧
    (c * s) * (β : ℂ) * star (1 - c * s) + c * star (-c) = 0 := by
  intro c s γ
  have hsq : Real.sqrt (τ * ρu) ^ 2 = τ * ρu := Real.sq_sqrt (mul_nonneg hτ hρ)
  have hden_r : τ * ρu * β + 1 ≠ 0 := by positivity
  have hc_star : star c = c := Complex.conj_ofReal _
  have hs_star : star s = s := Complex.conj_ofReal _
  have hr1 :
      (lmmseScale τ ρu β * Real.sqrt (τ * ρu)) * β *
          (lmmseScale τ ρu β * Real.sqrt (τ * ρu)) +
        lmmseScale τ ρu β * lmmseScale τ ρu β = estVariance τ ρu β := by
    dsimp [lmmseScale, estVariance]
    field_simp [hden_r]
    rw [hsq]
  have hr2 :
      (1 - lmmseScale τ ρu β * Real.sqrt (τ * ρu)) * β *
          (1 - lmmseScale τ ρu β * Real.sqrt (τ * ρu)) +
        (-lmmseScale τ ρu β) * (-lmmseScale τ ρu β) = β - estVariance τ ρu β := by
    dsimp [lmmseScale, estVariance]
    field_simp [hden_r]
    rw [hsq]
    ring
  have hr3 :
      (lmmseScale τ ρu β * Real.sqrt (τ * ρu)) * β *
          (1 - lmmseScale τ ρu β * Real.sqrt (τ * ρu)) +
        lmmseScale τ ρu β * (-lmmseScale τ ρu β) = 0 := by
    dsimp [lmmseScale]
    field_simp [hden_r]
    rw [hsq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul, hc_star, hs_star]
    simpa [c, s, γ, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr1
  · rw [star_sub, star_one, star_mul, hc_star, hs_star, star_neg, hc_star]
    simpa [c, s, γ, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr2
  · rw [star_sub, star_one, star_mul, hc_star, hs_star, star_neg, hc_star]
    simpa [c, s, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr3

private lemma diagBlock_mul_diagBlock (L : ℕ) (β a₁ a₂ b₁ b₂ : ℂ) :
    let D : ℂ → ℂ → Matrix (Fin L) (Fin L ⊕ Fin L) ℂ := fun x₁ x₂ ↦
      Matrix.of fun i x ↦ Sum.elim (fun j ↦ if i = j then x₁ else 0)
        (fun j ↦ if i = j then x₂ else 0) x
    let S : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℂ := Matrix.fromBlocks (β • 1) 0 0 1
    D a₁ a₂ * S * (D b₁ b₂)ᴴ = (a₁ * β * star b₁ + a₂ * star b₂) • 1 := by
  intro D S
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hDS_inl (x : Fin L) : (D a₁ a₂ * S) i (Sum.inl x) = if i = x then a₁ * β else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [D, S, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hix : i = x <;> simp [hix]
    · intro a _ hai; simp [Ne.symm hai]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hDS_inr (x : Fin L) : (D a₁ a₂ * S) i (Sum.inr x) = if i = x then a₂ else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [D, S, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hix : i = x <;> simp [hix]
    · intro a _ hai; simp [Ne.symm hai]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  simp_rw [hDS_inl, hDS_inr, Matrix.conjTranspose_apply]
  have h1 :
      (∑ x : Fin L, (if i = x then a₁ * β else 0) * star (D b₁ b₂ j (Sum.inl x))) =
        if i = j then a₁ * β * star b₁ else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, D, Matrix.of_apply, Sum.elim_inl]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have h2 :
      (∑ x : Fin L, (if i = x then a₂ else 0) * star (D b₁ b₂ j (Sum.inr x))) =
        if i = j then a₂ * star b₂ else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, D, Matrix.of_apply, Sum.elim_inr]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [h1, h2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Under `iuChannelLaw L β × CN(0, I_L)`, the LMMSE estimate `\hat{g}_{mk}^I` and estimation
error `\tilde{g}_{mk}^I` are independent proper complex Gaussian vectors with distributions
`CN(0, γ_{mk}^I I_L)` and `CN(0, (β_{mk}^I - γ_{mk}^I) I_L)`. -/
theorem hasLaw_and_indepFun_iuChannelEst_iuChannelErr (L : ℕ) {τ ρu β : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ β) :
    let μ := (iuChannelLaw L β).prod (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    let γ := estVariance τ ρu β
    HasLaw (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelEstimate τ ρu β p.1 p.2)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γ : ℂ) • 1)) μ ∧
    HasLaw (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelError τ ρu β p.1 p.2)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((β - γ) : ℂ) • 1)) μ ∧
    IndepFun (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelEstimate τ ρu β p.1 p.2)
      (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelError τ ρu β p.1 p.2) μ := by
  intro μ γ
  let Sigma_in : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℂ :=
    Matrix.fromBlocks ((β : ℂ) • 1) 0 0 1
  have hSigma_psd : Sigma_in.PosSemidef := by
    let R_in : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℂ :=
      Matrix.fromBlocks (((Real.sqrt β : ℝ) : ℂ) • 1) 0 0 1
    have hR_herm : R_inᴴ = R_in := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          by_cases hij : i = j <;> simp [R_in, Matrix.conjTranspose_apply, hij, eq_comm]
        | inr j => simp [R_in, Matrix.conjTranspose_apply]
      | inr i =>
        cases y with
        | inl j => simp [R_in, Matrix.conjTranspose_apply]
        | inr j =>
          by_cases hij : i = j <;> simp [R_in, Matrix.conjTranspose_apply, hij, eq_comm]
    have hR_sq : R_inᴴ * R_in = Sigma_in := by
      rw [hR_herm]
      simp only [R_in, Sigma_in, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_one, smul_mul_smul_comm]
      have hsq : ((Real.sqrt β : ℝ) : ℂ) * ((Real.sqrt β : ℝ) : ℂ) = (β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
      rw [hsq]
    rw [← hR_sq]
    exact Matrix.posSemidef_conjTranspose_mul_self R_in
  let ν : Measure (Fin L ⊕ Fin L → ℂ) := properComplexGaussianMeasure 0 Sigma_in
  let P_inl : Matrix (Fin L) (Fin L ⊕ Fin L) ℂ := Matrix.of fun i x ↦
    Sum.elim (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0) x
  let P_inr : Matrix (Fin L) (Fin L ⊕ Fin L) ℂ := Matrix.of fun i x ↦
    Sum.elim (fun _ ↦ 0) (fun j ↦ if i = j then 1 else 0) x
  have hP_inl_vec (z : Fin L ⊕ Fin L → ℂ) : P_inl *ᵥ z = fun i ↦ z (Sum.inl i) := by
    ext i; simp [P_inl, Matrix.mulVec, dotProduct]
  have hP_inr_vec (z : Fin L ⊕ Fin L → ℂ) : P_inr *ᵥ z = fun i ↦ z (Sum.inr i) := by
    ext i; simp [P_inr, Matrix.mulVec, dotProduct]
  have hlaw_inl : HasLaw (fun z : Fin L ⊕ Fin L → ℂ ↦ P_inl *ᵥ z) (iuChannelLaw L β) ν := by
    have h := HasLaw.comp_properComplexGaussianMeasure (m := (0 : Fin L ⊕ Fin L → ℂ))
      (hZ := ⟨aemeasurable_id, Measure.map_id⟩) hSigma_psd Sum.inl
    have hsub : Sigma_in.submatrix Sum.inl Sum.inl =
        (β : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
      ext i j; simp [Sigma_in, Matrix.one_apply]
    have heq : (fun ω : Fin L ⊕ Fin L → ℂ ↦ id ω ∘ Sum.inl) =
        fun z : Fin L ⊕ Fin L → ℂ ↦ P_inl *ᵥ z := by
      funext z; exact (hP_inl_vec z).symm
    have h0 : ((0 : Fin L ⊕ Fin L → ℂ) ∘ Sum.inl) = 0 := rfl
    rw [heq, hsub, h0, ← iuChannelLaw_def] at h
    exact h
  have hlaw_inr : HasLaw (fun z : Fin L ⊕ Fin L → ℂ ↦ P_inr *ᵥ z)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) ν := by
    have h := HasLaw.comp_properComplexGaussianMeasure (m := (0 : Fin L ⊕ Fin L → ℂ))
      (hZ := ⟨aemeasurable_id, Measure.map_id⟩) hSigma_psd Sum.inr
    have hsub : Sigma_in.submatrix Sum.inr Sum.inr = (1 : Matrix (Fin L) (Fin L) ℂ) := by
      ext i j; simp [Sigma_in, Matrix.one_apply]
    have heq : (fun ω : Fin L ⊕ Fin L → ℂ ↦ id ω ∘ Sum.inr) =
        fun z : Fin L ⊕ Fin L → ℂ ↦ P_inr *ᵥ z := by
      funext z; exact (hP_inr_vec z).symm
    have h0 : ((0 : Fin L ⊕ Fin L → ℂ) ∘ Sum.inr) = 0 := rfl
    rw [heq, hsub, h0] at h
    exact h
  have hind_in : IndepFun (fun z : Fin L ⊕ Fin L → ℂ ↦ P_inl *ᵥ z)
      (fun z : Fin L ⊕ Fin L → ℂ ↦ P_inr *ᵥ z) ν := by
    refine indepFun_mulVec_of_mul_cov_mul_conjTranspose_eq_zero hSigma_psd ?_
    ext i j
    simp [P_inl, P_inr, Sigma_in, Matrix.mul_apply]
  have hprod_law : HasLaw (fun z : Fin L ⊕ Fin L → ℂ ↦ (P_inl *ᵥ z, P_inr *ᵥ z)) μ ν :=
    hind_in.hasLaw_prod hlaw_inl hlaw_inr
  let c : ℂ := (lmmseScale τ ρu β : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  let A_est : Matrix (Fin L) (Fin L ⊕ Fin L) ℂ :=
    Matrix.of fun i x ↦ Sum.elim (fun j ↦ if i = j then c * s else 0)
      (fun j ↦ if i = j then c else 0) x
  let A_err : Matrix (Fin L) (Fin L ⊕ Fin L) ℂ :=
    Matrix.of fun i x ↦ Sum.elim (fun j ↦ if i = j then 1 - c * s else 0)
      (fun j ↦ if i = j then -c else 0) x
  have hA_est_vec (z : Fin L ⊕ Fin L → ℂ) :
      A_est *ᵥ z = channelEstimate τ ρu β (P_inl *ᵥ z) (P_inr *ᵥ z) := by
    ext i
    simp only [A_est, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      channelEstimate_apply, hP_inl_vec, hP_inr_vec]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  have hA_err_vec (z : Fin L ⊕ Fin L → ℂ) :
      A_err *ᵥ z = channelError τ ρu β (P_inl *ᵥ z) (P_inr *ᵥ z) := by
    ext i
    simp only [A_err, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      channelError_apply, channelEstimate_apply, hP_inl_vec, hP_inr_vec]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  obtain ⟨hid1, hid2, hid3⟩ := lmmse_algebraic_identities hτ hρ hβ
  have hcov_est : A_est * Sigma_in * A_estᴴ = (γ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    have h := diagBlock_mul_diagBlock L (β : ℂ) (c * s) c (c * s) c
    exact h.trans (by rw [hid1])
  have hcov_err : A_err * Sigma_in * A_errᴴ =
      (((β - γ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by
    have h := diagBlock_mul_diagBlock L (β : ℂ) (1 - c * s) (-c) (1 - c * s) (-c)
    exact h.trans (by rw [hid2])
  have hcov_cross : A_est * Sigma_in * A_errᴴ = 0 := by
    have h := diagBlock_mul_diagBlock L (β : ℂ) (c * s) c (1 - c * s) (-c)
    exact h.trans (by rw [hid3, zero_smul])
  have hlaw_est_ν : HasLaw (fun z : Fin L ⊕ Fin L → ℂ ↦ A_est *ᵥ z)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((γ : ℂ) • 1)) ν := by
    have h := HasLaw.affine_properComplexGaussianMeasure (m := (0 : Fin L ⊕ Fin L → ℂ))
      (hZ := ⟨aemeasurable_id, Measure.map_id⟩) hSigma_psd A_est 0
    simpa [hcov_est] using h
  have hlaw_err_ν : HasLaw (fun z : Fin L ⊕ Fin L → ℂ ↦ A_err *ᵥ z)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) (((β - γ) : ℂ) • 1)) ν := by
    have h := HasLaw.affine_properComplexGaussianMeasure (m := (0 : Fin L ⊕ Fin L → ℂ))
      (hZ := ⟨aemeasurable_id, Measure.map_id⟩) hSigma_psd A_err 0
    simpa [hcov_err] using h
  have hind_ν : IndepFun (fun z : Fin L ⊕ Fin L → ℂ ↦ A_est *ᵥ z)
      (fun z : Fin L ⊕ Fin L → ℂ ↦ A_err *ᵥ z) ν :=
    indepFun_mulVec_of_mul_cov_mul_conjTranspose_eq_zero hSigma_psd hcov_cross
  have hcomp_est : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelEstimate τ ρu β p.1 p.2) ∘
      (fun z ↦ (P_inl *ᵥ z, P_inr *ᵥ z)) = fun z ↦ A_est *ᵥ z := by
    funext z; exact (hA_est_vec z).symm
  have hcomp_err : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ channelError τ ρu β p.1 p.2) ∘
      (fun z ↦ (P_inl *ᵥ z, P_inr *ᵥ z)) = fun z ↦ A_err *ᵥ z := by
    funext z; exact (hA_err_vec z).symm
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(measurable_channelEstimate τ ρu β).aemeasurable, ?_⟩
    rw [← hprod_law.map_eq, Measure.map_map (measurable_channelEstimate τ ρu β) (by fun_prop),
      hcomp_est, hlaw_est_ν.map_eq]
  · refine ⟨(measurable_channelError τ ρu β).aemeasurable, ?_⟩
    rw [← hprod_law.map_eq, Measure.map_map (measurable_channelError τ ρu β) (by fun_prop),
      hcomp_err, hlaw_err_ν.map_eq]
  · have hid_pair : IdentDistrib
        (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
          (channelEstimate τ ρu β p.1 p.2, channelError τ ρu β p.1 p.2))
        (fun z : Fin L ⊕ Fin L → ℂ ↦ (A_est *ᵥ z, A_err *ᵥ z)) μ ν := by
      let ψ : (Fin L → ℂ) × (Fin L → ℂ) → (Fin L → ℂ) × (Fin L → ℂ) :=
        fun p ↦ (channelEstimate τ ρu β p.1 p.2, channelError τ ρu β p.1 p.2)
      have hψ_meas : Measurable ψ :=
        (measurable_channelEstimate τ ρu β).prodMk (measurable_channelError τ ρu β)
      have hcomp_pair : ψ ∘ (fun z ↦ (P_inl *ᵥ z, P_inr *ᵥ z)) =
          fun z ↦ (A_est *ᵥ z, A_err *ᵥ z) := by
        funext z
        exact Prod.ext (hA_est_vec z).symm (hA_err_vec z).symm
      have h1 : HasLaw ψ (μ.map ψ) μ := hasLaw_map hψ_meas.aemeasurable
      have h2 : HasLaw (fun z ↦ (A_est *ᵥ z, A_err *ᵥ z)) (μ.map ψ) ν := by
        rw [← hcomp_pair]
        exact (hasLaw_map hψ_meas.aemeasurable).fun_comp hprod_law
      exact h1.identDistrib h2
    exact indepFun_of_identDistrib_pair hind_ν hid_pair.symm

/-! ### Non-Vacuity Witness (Section IV Parameters) -/

/-- Concrete system parameter configuration matching Section IV (`N = 40 = 8 × 5`, `M = 12`,
`L = 40`, `K = 3`, `J = 5`, `τc = 200`, `τ = 8`, `Θ = I_40`), verifying joint satisfaction
of BD-RIS scattering constraints, pilot budget `K + J ≤ τ`, antenna margin `K < L`, and
positive estimation variances. -/
theorem sectionIVConfigWitness :
    let N := 8 * 5
    let M := 12
    let L := 40
    let K := 3
    let J := 5
    let τc := 200
    let τ := K + J
    let Θ : Matrix (Fin N) (Fin N) ℂ := 1
    let R := spatialCorrelationMatrix 8 5 (1 / 2) (1 / 2) 1
    let Ω : Matrix (Fin N) (Fin N) ℂ := risCovMatrix 1 (1 / 2) (1 / 2) R
    let Ψ : Matrix (Fin N) (Fin N) ℂ := risCovMatrix 1 (1 / 2) (1 / 2) R
    K < L ∧ K + J ≤ τ ∧ τ < τc ∧ M * L = 480 ∧
      isBdRisScatteringMatrix Θ ∧ R.IsHermitian ∧
      0 < estVariance (τ : ℝ) (1 / 5) 1 ∧
      0 < effectiveEuGain 1 Θ Ω Ψ := by
  intro N M L K J τc τ Θ R Ω Ψ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, isBdRisScatteringMatrix_one N,
    isHermitian_spatialCorrelationMatrix 8 5 (1 / 2) (1 / 2) 1,
    estVariance_pos (by norm_num) (by norm_num) one_pos, ?_⟩
  have htr : (40 : ℝ) * (1 / 16 : ℝ) ≤ (effectiveCascadedCov Θ Ω Ψ).trace.re := by
    simp only [Matrix.trace, Matrix.diag, effectiveCascadedCov_apply, Θ, Ω, Ψ,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
      risCovMatrix_apply]
    have hdiag (x : Fin (8 * 5)) :
        (∑ y : Fin (8 * 5),
          ((1 * (1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * R x y *
            (((1 * (1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * R y x)).re =
          (1 / 16 : ℝ) * ∑ y : Fin (8 * 5), (R x y).re ^ 2 := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hRreal (a b : Fin (8 * 5)) : ∃ t : ℝ, R a b = (t : ℂ) :=
        ⟨(R a b).re, by simp [R, spatialCorrelationMatrix_apply]⟩
      have hsym : R y x = R x y := by
        simp only [R, spatialCorrelationMatrix_apply]
        have hsum_eq :
            (∑ i : Fin 3,
              (risElementPos 8 5 (1 / 2) (1 / 2) y i -
                risElementPos 8 5 (1 / 2) (1 / 2) x i) ^ 2) =
            ∑ i : Fin 3,
              (risElementPos 8 5 (1 / 2) (1 / 2) x i -
                risElementPos 8 5 (1 / 2) (1 / 2) y i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eq]
      obtain ⟨t, ht⟩ := hRreal x y
      rw [hsym, ht]
      simp only [Complex.ofReal_re]
      rw [show ((1 * (1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [Complex.re_sum]
    have hge : ∑ _x : Fin (8 * 5), (1 / 16 : ℝ) ≤ ∑ x : Fin (8 * 5),
        (∑ y : Fin (8 * 5),
          ((1 * (1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * R x y *
            (((1 * (1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * R y x)).re := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [hdiag x]
      have hle : (1 : ℝ) ≤ ∑ y : Fin (8 * 5), (R x y).re ^ 2 := by
        have hmem : x ∈ (Finset.univ : Finset (Fin (8 * 5))) := Finset.mem_univ x
        have hsingle := Finset.single_le_sum
          (f := fun y : Fin (8 * 5) ↦ (R x y).re ^ 2)
          (fun y _ ↦ sq_nonneg _) hmem
        have hxx : (R x x).re = 1 := by simp [R]
        rwa [hxx, one_pow] at hsingle
      linarith
    simpa using hge
  rw [effectiveEuGain_def]
  linarith

end Papers.arxiv_2402_00646
