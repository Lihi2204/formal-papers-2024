module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_08607.SpectralInitVariance
import PaperLib.Probability.Concentration.MatrixBernstein.Complex
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matrix Bernstein Concentration and High-Probability Basin Entry for Spectral Initialization

This module proves the Loewner Gram variance bounds, the operator-norm tail bound
`spectralInitPre_opNorm_tail_le` via Complex Rectangular Matrix Bernstein, and the high-probability
basin entry theorems `spectralInit_componentwise_high_prob` ($K^2$ sample complexity) and
`spectralInit_joint_basin_high_prob_half_tail` ($K^3$ sample complexity).
-/

public section

namespace Papers.arxiv_2410_08607

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

section MatrixBernstein

open scoped Matrix.Norms.L2Operator

private noncomputable def conjTransposeCLM {p q : Type*} [Fintype p] [Fintype q] :
    Matrix p q ℂ →L[ℝ] Matrix q p ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᴴ
      map_add' := fun _ _ ↦ Matrix.conjTranspose_add _ _
      map_smul' := fun _ _ ↦ by ext i j; simp }

private noncomputable def quadFormReLM {d : Type*} [Fintype d] (x : d → ℂ) :
    Matrix d d ℂ →ₗ[ℝ] ℝ where
  toFun M := (star x ⬝ᵥ (M *ᵥ x)).re
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by
    have h : (c : ℂ) • (A *ᵥ x) = Matrix.mulVec (c • A) x := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul, mul_assoc]
    rw [RingHom.id_apply, ← h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, smul_eq_mul]

private lemma matrix_le_of_isHermitian_of_quadFormRe {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ x : d → ℂ, (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re) :
    A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x ↦ ?_
  rw [Complex.nonneg_iff]
  have him : (star x ⬝ᵥ ((B - A) *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ ((B - A) *ᵥ x)) = star x ⬝ᵥ ((B - A) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star ((B - A) j i) = (B - A) i j := by
        change (B - A)ᴴ i j = (B - A) i j; rw [(hB.sub hA).eq]
      rw [hij]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  exact ⟨by rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]; exact hle x,
    him.symm⟩

private lemma sum_integral_le_smul_one_of_quadForm {d Ω ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {f : ι → Ω → Matrix d d ℂ}
    {v : ℝ} (hf_int : ∀ j, MeasureTheory.Integrable (f j) μ)
    (hf_herm : ∀ j ω, (f j ω).IsHermitian)
    (hquad : ∀ x : d → ℂ, ∑ j : ι, (star x ⬝ᵥ ((∫ ω, f j ω ∂μ) *ᵥ x)).re ≤
      v * ∑ i : d, ‖x i‖ ^ 2) :
    ∑ j : ι, ∫ ω, f j ω ∂μ ≤ (v : ℂ) • (1 : Matrix d d ℂ) := by
  have hL_herm : (∑ j : ι, ∫ ω, f j ω ∂μ).IsHermitian := by
    change (∑ j : ι, ∫ ω, f j ω ∂μ)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change conjTransposeCLM (∫ ω, f j ω ∂μ) = ∫ ω, f j ω ∂μ
    rw [← conjTransposeCLM.integral_comp_comm (hf_int j)]
    congr 1; funext ω; exact (hf_herm j ω).eq
  have hR_herm : ((v : ℂ) • (1 : Matrix d d ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  refine matrix_le_of_isHermitian_of_quadFormRe hL_herm hR_herm fun x ↦ ?_
  have hL : (star x ⬝ᵥ ((∑ j : ι, ∫ ω, f j ω ∂μ) *ᵥ x)).re =
      ∑ j : ι, (star x ⬝ᵥ ((∫ ω, f j ω ∂μ) *ᵥ x)).re := map_sum (quadFormReLM x) _ _
  have hR : (star x ⬝ᵥ (((v : ℂ) • (1 : Matrix d d ℂ)) *ᵥ x)).re = v * ∑ i : d, ‖x i‖ ^ 2 := by
    have hC : star x ⬝ᵥ (((v : ℂ) • (1 : Matrix d d ℂ)) *ᵥ x) =
        ((v * ∑ i : d, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def, Complex.ofReal_pow,
        ← Complex.conj_mul']; ring
    rw [hC, Complex.ofReal_re]
  rw [hL, hR]; exact hquad x

private lemma quadFormRe_integral_sub_mean_mul_conjTranspose_le {p q Ω : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Matrix p q ℂ} {M : ℝ}
    (hS_meas : AEMeasurable S ℙ) (hS_bdd : ∀ᵐ ω ∂ℙ, ‖S ω‖ ≤ M) (x : p → ℂ) :
    let E := ∫ ω, S ω ∂ℙ
    let X := fun ω ↦ S ω - E
    (star x ⬝ᵥ ((∫ ω, X ω * (X ω)ᴴ ∂ℙ) *ᵥ x)).re ≤
      ∫ ω, (star x ⬝ᵥ ((S ω * (S ω)ᴴ) *ᵥ x)).re ∂ℙ := by
  intro E X
  have hS_int : MeasureTheory.Integrable S ℙ :=
    MeasureTheory.Integrable.of_bound hS_meas.aestronglyMeasurable M hS_bdd
  have hS_sq_int : MeasureTheory.Integrable (fun ω ↦ S ω * (S ω)ᴴ) ℙ := by
    have hcont : Continuous (fun A : Matrix p q ℂ ↦ A * Aᴴ) :=
      continuous_id.matrix_mul continuous_id.matrix_conjTranspose
    refine MeasureTheory.Integrable.of_bound
      (hcont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hS_bdd] with ω hω
    refine (Matrix.l2_opNorm_mul (S ω) (S ω)ᴴ).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  let mulRCLM : Matrix p q ℂ →L[ℝ] Matrix p p ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * Eᴴ, map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
      map_smul' := fun _ _ ↦ by ext i j; simp }
  let mulLCLM : Matrix q p ℂ →L[ℝ] Matrix p p ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ E * B, map_add' := fun _ _ ↦ Matrix.mul_add _ _ _,
      map_smul' := fun _ _ ↦ by ext i j; simp }
  have hSE : MeasureTheory.Integrable (fun ω ↦ S ω * Eᴴ) ℙ := mulRCLM.integrable_comp hS_int
  have hES : MeasureTheory.Integrable (fun ω ↦ E * (S ω)ᴴ) ℙ :=
    mulLCLM.integrable_comp (conjTransposeCLM.integrable_comp hS_int)
  have hsplit : (fun ω ↦ X ω * (X ω)ᴴ) =
      fun ω ↦ (S ω * (S ω)ᴴ - S ω * Eᴴ - E * (S ω)ᴴ) + E * Eᴴ := by
    funext ω; simp only [X, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hint_eq : ∫ ω, X ω * (X ω)ᴴ ∂ℙ = ∫ ω, S ω * (S ω)ᴴ ∂ℙ - E * Eᴴ := by
    rw [hsplit, MeasureTheory.integral_add (f := fun ω ↦ S ω * (S ω)ᴴ - S ω * Eᴴ - E * (S ω)ᴴ)
        ((hS_sq_int.sub hSE).sub hES) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub (f := fun ω ↦ S ω * (S ω)ᴴ - S ω * Eᴴ) (hS_sq_int.sub hSE) hES,
      MeasureTheory.integral_sub (f := fun ω ↦ S ω * (S ω)ᴴ) hS_sq_int hSE,
      MeasureTheory.integral_const,
      show ∫ ω, S ω * Eᴴ ∂ℙ = E * Eᴴ from mulRCLM.integral_comp_comm hS_int,
      show ∫ ω, E * (S ω)ᴴ ∂ℙ = E * Eᴴ from by
        change ∫ ω, mulLCLM (conjTransposeCLM (S ω)) ∂ℙ = _
        rw [mulLCLM.integral_comp_comm (conjTransposeCLM.integrable_comp hS_int),
          conjTransposeCLM.integral_comp_comm hS_int]; rfl,
      MeasureTheory.probReal_univ, one_smul]
    abel
  have hquad_pos : 0 ≤ quadFormReLM x (E * Eᴴ) :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_self_mul_conjTranspose E).dotProduct_mulVec_nonneg
      x)).1
  have hq : quadFormReLM x (∫ ω, X ω * (X ω)ᴴ ∂ℙ) =
      (∫ ω, quadFormReLM x (S ω * (S ω)ᴴ) ∂ℙ) - quadFormReLM x (E * Eᴴ) := by
    rw [hint_eq, map_sub]; congr 1
    exact ((LinearMap.toContinuousLinearMap (quadFormReLM x)).integral_comp_comm hS_sq_int).symm
  change quadFormReLM x (∫ ω, X ω * (X ω)ᴴ ∂ℙ) ≤ ∫ ω, quadFormReLM x (S ω * (S ω)ᴴ) ∂ℙ
  linarith

private lemma quadFormRe_integral_sub_mean_conjTranspose_mul_le {p q Ω : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {S : Ω → Matrix p q ℂ} {M : ℝ}
    (hS_meas : AEMeasurable S ℙ) (hS_bdd : ∀ᵐ ω ∂ℙ, ‖S ω‖ ≤ M) (y : q → ℂ) :
    let E := ∫ ω, S ω ∂ℙ
    let X := fun ω ↦ S ω - E
    (star y ⬝ᵥ ((∫ ω, (X ω)ᴴ * X ω ∂ℙ) *ᵥ y)).re ≤
      ∫ ω, (star y ⬝ᵥ (((S ω)ᴴ * S ω) *ᵥ y)).re ∂ℙ := by
  classical
  have hS_int := MeasureTheory.Integrable.of_bound hS_meas.aestronglyMeasurable M hS_bdd
  have hT_meas : AEMeasurable (fun ω ↦ (S ω)ᴴ) ℙ :=
    conjTransposeCLM.continuous.measurable.comp_aemeasurable hS_meas
  have hT_bdd : ∀ᵐ ω ∂ℙ, ‖(S ω)ᴴ‖ ≤ M := by
    filter_upwards [hS_bdd] with ω hω; rwa [Matrix.l2_opNorm_conjTranspose]
  have hres := quadFormRe_integral_sub_mean_mul_conjTranspose_le hT_meas hT_bdd y
  have hE_eq : ∫ ω, (S ω)ᴴ ∂ℙ = (∫ ω, S ω ∂ℙ)ᴴ := conjTransposeCLM.integral_comp_comm hS_int
  simpa only [hE_eq, ← Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose] using hres

private lemma quadFormRe_mul_conjTranspose {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℂ) (x : p → ℂ) :
    (star x ⬝ᵥ ((A * Aᴴ) *ᵥ x)).re = ∑ j₂ : q, ‖(Aᴴ *ᵥ x) j₂‖ ^ 2 := by
  have hC : star x ⬝ᵥ ((A * Aᴴ) *ᵥ x) = ((∑ j₂ : q, ‖(Aᴴ *ᵥ x) j₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show star x ᵥ* A = star (Aᴴ *ᵥ x) by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose],
      dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hC, Complex.ofReal_re]

private lemma quadFormRe_conjTranspose_mul {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℂ) (y : q → ℂ) :
    (star y ⬝ᵥ ((Aᴴ * A) *ᵥ y)).re = ∑ i : p, ‖(A *ᵥ y) i‖ ^ 2 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using quadFormRe_mul_conjTranspose Aᴴ y

private lemma sum_antiDiag_row {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n + 1)
    (j₁ : Fin n₁) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 then f j else 0) =
      ∑ j₂ : Fin n₂, f (hankelSumIdx hn j₁ j₂) := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1) =
      Finset.univ.image (fun j₂ : Fin n₂ ↦ hankelSumIdx hn j₁ j₂) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      hankelSumIdx_val]
  rw [← Finset.sum_filter, hfilt, Finset.sum_image]
  intro a _ b _ hab
  have hval := congrArg Fin.val hab; rw [hankelSumIdx_val, hankelSumIdx_val] at hval
  exact Fin.ext (by omega)

private lemma sum_antiDiag_col {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n + 1)
    (j₂ : Fin n₂) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 then f j else 0) =
      ∑ j₁ : Fin n₁, f (hankelSumIdx hn j₁ j₂) := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1) =
      Finset.univ.image (fun j₁ : Fin n₁ ↦ hankelSumIdx hn j₁ j₂) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      hankelSumIdx_val]
  rw [← Finset.sum_filter, hfilt, Finset.sum_image]
  intro a _ b _ hab
  have hval := congrArg Fin.val hab; rw [hankelSumIdx_val, hankelSumIdx_val] at hval
  exact Fin.ext (by omega)

private lemma integral_quadForm_initTerm_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀) (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) (j : Fin n) {g : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ A, 0 ≤ g A) (coeff : ℝ)
    (hpt : ∀ ω, HasMu0IncoherentColumns (B ω) μ₀ →
      g (initTerm hn (B ω) Z_nat k j) ≤ coeff * ‖ySample (B ω) Z_nat j‖ ^ 2) :
    ∫ ω, g (initTerm hn (B ω) Z_nat k j) ∂ℙ ≤
      coeff * ∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j) := by
  have hint : MeasureTheory.Integrable (fun ω ↦ g (initTerm hn (B ω) Z_nat k j)) ℙ := by
    refine ((integrable_ySample_norm_sq hCode Z_nat j).const_mul coeff).mono'
      (hg_cont.measurable.comp (measurable_initTerm hn hCode Z_nat k j)).aestronglyMeasurable ?_
    filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
    rw [Real.norm_of_nonneg (hg_nn _)]; exact hpt ω hω
  have hmono := MeasureTheory.integral_mono_ae hint
    ((integrable_ySample_norm_sq hCode Z_nat j).const_mul coeff) (by
      filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω; exact hpt ω hω)
  rwa [MeasureTheory.integral_const_mul, integral_norm_sq_ySample hCode Z_nat j] at hmono

private lemma integrable_initCentered_gram_row {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) (j : Fin n) :
    let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
    let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n
    (∀ᵐ ω ∂ℙ, ‖initTerm hn (B ω) Z_nat k j‖ ≤ L₀) ∧
    (∀ᵐ ω ∂ℙ, ‖initCenteredTerm ℙ hn B Z_nat k j ω‖ ≤ 2 * L₀) ∧
    MeasureTheory.Integrable (fun ω ↦ initCenteredTerm ℙ hn B Z_nat k j ω *
      (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ) ℙ ∧
    MeasureTheory.Integrable (fun ω ↦ (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ *
      initCenteredTerm ℙ hn B Z_nat k j ω) ℙ := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n
  have hS_bdd : ∀ᵐ ω ∂ℙ, ‖initTerm hn (B ω) Z_nat k j‖ ≤ L₀ := by
    filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
    exact l2_opNorm_initTerm_le hn₁ hn₂ hn hω hAssump1 hZnat k j
  have hE_bdd : ‖initTermMean ℙ hn B Z_nat k j‖ ≤ L₀ := by
    rw [initTermMean_def]
    simpa [MeasureTheory.probReal_univ] using MeasureTheory.norm_integral_le_of_norm_le_const hS_bdd
  have hX_bdd : ∀ᵐ ω ∂ℙ, ‖initCenteredTerm ℙ hn B Z_nat k j ω‖ ≤ 2 * L₀ := by
    filter_upwards [hS_bdd] with ω hω
    rw [initCenteredTerm_def]; exact (norm_sub_le _ _).trans (by linarith)
  have hmeas : Measurable (fun ω ↦ initCenteredTerm ℙ hn B Z_nat k j ω) := by
    simp_rw [initCenteredTerm_def]
    exact (measurable_initTerm hn hCode Z_nat k j).sub_const _
  refine ⟨hS_bdd, hX_bdd, ?_, ?_⟩
  · refine MeasureTheory.Integrable.of_bound
      ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable.comp
        hmeas).aestronglyMeasurable ((2 * L₀) ^ 2) ?_
    filter_upwards [hX_bdd] with ω hω
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  · refine MeasureTheory.Integrable.of_bound
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).measurable.comp
        hmeas).aestronglyMeasurable ((2 * L₀) ^ 2) ?_
    filter_upwards [hX_bdd] with ω hω
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma gram_row_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) :
    let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
    let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
    ∑ j : Fin n, ∫ ω, initCenteredTerm ℙ hn B Z_nat k j ω *
        (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ ∂ℙ ≤ (v₀ : ℂ) • 1 := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
  refine sum_integral_le_smul_one_of_quadForm
    (fun j ↦ (integrable_initCentered_gram_row hn₁ hn₂ hn hCode hAssump1 hZnat k j).2.2.1)
    (fun _ _ ↦ Matrix.isHermitian_mul_conjTranspose_self _) fun x ↦ ?_
  have hterm_le : ∀ j : Fin n,
      (star x ⬝ᵥ ((∫ ω, initCenteredTerm ℙ hn B Z_nat k j ω *
        (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ ∂ℙ) *ᵥ x)).re ≤
      (∑ j₁ : Fin n₁, (if ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 then
        (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s) else 0) * ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2) *
          (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) := by
    intro j
    have h1 : (star x ⬝ᵥ ((∫ ω, initCenteredTerm ℙ hn B Z_nat k j ω *
        (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ ∂ℙ) *ᵥ x)).re ≤
        ∫ ω, (star x ⬝ᵥ ((initTerm hn (B ω) Z_nat k j *
          (initTerm hn (B ω) Z_nat k j)ᴴ) *ᵥ x)).re ∂ℙ := by
      simp_rw [initCenteredTerm_def, initTermMean_def]
      exact quadFormRe_integral_sub_mean_mul_conjTranspose_le
        (measurable_initTerm hn hCode Z_nat k j).aemeasurable
        (integrable_initCentered_gram_row hn₁ hn₂ hn hCode hAssump1 hZnat k j).1 x
    refine h1.trans (integral_quadForm_initTerm_le hn hCode Z_nat k j
      (g := fun A ↦ (star x ⬝ᵥ ((A * Aᴴ) *ᵥ x)).re)
      ((LinearMap.toContinuousLinearMap (quadFormReLM x)).continuous.comp
        (continuous_id.matrix_mul continuous_id.matrix_conjTranspose))
      (fun A ↦ by rw [quadFormRe_mul_conjTranspose]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ fun ω hω ↦ ?_)
    rw [quadFormRe_mul_conjTranspose]
    have hadj_mul : ∀ j₂ : Fin n₂,
        ‖((initTerm hn (B ω) Z_nat k j)ᴴ *ᵥ x) j₂‖ ^ 2 =
        ∑ j₁ : Fin n₁, if j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖ySample (B ω) Z_nat j‖ ^ 2 *
            ‖∑ p : Fin s, star (codebookVec (B ω k) j p) * x (j₁, p)‖ ^ 2 else 0 := by
      intro j₂
      have hmul : ((initTerm hn (B ω) Z_nat k j)ᴴ *ᵥ x) j₂ = ∑ j₁ : Fin n₁,
          if j₁.1 + j₂.1 = j.1 then
            ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) * star (ySample (B ω) Z_nat j) *
              ∑ p : Fin s, star (codebookVec (B ω k) j p) * x (j₁, p) else 0 := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        have hcell : ∀ p : Fin s, (initTerm hn (B ω) Z_nat k j)ᴴ j₂ (j₁, p) * x (j₁, p) =
            if j₁.1 + j₂.1 = j.1 then
              ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) * star (ySample (B ω) Z_nat j) *
                (star (codebookVec (B ω k) j p) * x (j₁, p)) else 0 := by
          intro p
          rw [Matrix.conjTranspose_apply, initTerm_def, normHankelLift_apply, Matrix.smul_apply,
            smul_eq_mul, measAtom_apply]
          by_cases hsum : j₁.1 + j₂.1 = j.1
          · have hj_eq : (⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩ : Fin n) = j :=
              Fin.ext hsum
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, hj_eq, Pi.single_eq_same, mul_one,
              codebookVec_apply]
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal, star_inv₀]; ring
          · have hj_ne : (⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩ : Fin n) ≠ j :=
              fun heq ↦ hsum (congrArg Fin.val heq)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum, Pi.single_eq_of_ne hj_ne, mul_zero,
              mul_zero, mul_zero, star_zero, zero_mul]
        simp_rw [hcell]; by_cases hsum : j₁.1 + j₂.1 = j.1 <;> simp [hsum, ← Finset.mul_sum]
      rw [hmul, norm_sum_sq_eq_sum_norm_sq_of_unique Finset.univ _ (fun a _ b _ ha hb ↦ by
        have ha1 : a.1 + j₂.1 = j.1 := by
          split_ifs at ha with h <;> first | exact h | exact absurd rfl ha
        have hb1 : b.1 + j₂.1 = j.1 := by
          split_ifs at hb with h <;> first | exact h | exact absurd rfl hb
        exact Fin.ext (by omega))]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      split_ifs
      · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow, mul_pow, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      · simp
    simp_rw [hadj_mul]; rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    have hcs : ‖∑ p : Fin s, star (codebookVec (B ω k) j p) * x (j₁, p)‖ ^ 2 ≤
        (μ₀ * s) * ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2 := by
      have htri : ‖∑ p : Fin s, star (codebookVec (B ω k) j p) * x (j₁, p)‖ ≤
          ∑ p : Fin s, ‖codebookVec (B ω k) j p‖ * ‖x (j₁, p)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul, norm_star])
      have hB_k : ∑ p : Fin s, ‖codebookVec (B ω k) j p‖ ^ 2 ≤ μ₀ * s := by
        simpa [codebookVec_apply, norm_star] using hω.sum_norm_sq_le k j
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
          (mul_le_mul_of_nonneg_right hB_k (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    by_cases hex : ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1
    · obtain ⟨j₂₀, hj₂₀⟩ := hex
      rw [Finset.sum_eq_single j₂₀
        (fun j₂ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne)
        (fun hmem ↦ absurd (Finset.mem_univ j₂₀) hmem)]
      simp only [hj₂₀, ↓reduceIte, show ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 from ⟨j₂₀, hj₂₀⟩]
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
    · have hz1 : ∀ j₂ : Fin n₂, (if j₁.1 + j₂.1 = j.1 then
            (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖ySample (B ω) Z_nat j‖ ^ 2 *
              ‖∑ p : Fin s, star (codebookVec (B ω k) j p) * x (j₁, p)‖ ^ 2 else 0) = 0 :=
        fun j₂ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j₂, h⟩ hex
      simp only [Finset.sum_congr rfl fun j₂ _ ↦ hz1 j₂, Finset.sum_const_zero, hex, ↓reduceIte,
        zero_mul, le_refl]
  calc ∑ j : Fin n, (star x ⬝ᵥ ((∫ ω, initCenteredTerm ℙ hn B Z_nat k j ω *
        (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ ∂ℙ) *ᵥ x)).re
      ≤ ∑ j : Fin n, (∑ j₁ : Fin n₁, (if ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s) else 0) * ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2) *
            (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ∑ j₁ : Fin n₁, (μ₀ * s * ∑ l : Fin K, ∑ j₂ : Fin n₂,
            vecL2NormSq (xScaled Z_nat l (hankelSumIdx hn j₁ j₂)) /
              (hankelWeight n₁ n₂ (hankelSumIdx hn j₁ j₂) : ℝ)) *
          ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp_rw [show ∀ j : Fin n,
          (if ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 then (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s)
            else 0) * (∑ p : Fin s, ‖x (j₁, p)‖ ^ 2) *
            (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) =
          (if ∃ j₂ : Fin n₂, j₁.1 + j₂.1 = j.1 then (μ₀ * s) *
            ((∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) / (hankelWeight n₁ n₂ j : ℝ))
            else 0) * ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2 by intro j; split_ifs <;> ring]
        rw [← Finset.sum_mul, sum_antiDiag_row hn j₁, ← Finset.mul_sum]
        congr 2; simp_rw [Finset.sum_div]; exact Finset.sum_comm
    _ ≤ ∑ j₁ : Fin n₁, v₀ * ∑ p : Fin s, ‖x (j₁, p)‖ ^ 2 :=
        Finset.sum_le_sum fun j₁ _ ↦ mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            sum_row_vecL2NormSq_div_le hn₁ hn₂ hn hAssump1 hZnat l j₁)
            (mul_nonneg hCode.dist.mu0_nonneg (Nat.cast_nonneg s))).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [v₀]; ring)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = v₀ * ∑ jp : Fin n₁ × Fin s, ‖x jp‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Fintype.sum_prod_type (fun jp : Fin n₁ × Fin s ↦ ‖x jp‖ ^ 2)]

private lemma gram_col_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) :
    let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
    let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
    ∑ j : Fin n, ∫ ω, (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ *
        initCenteredTerm ℙ hn B Z_nat k j ω ∂ℙ ≤ (v₀ : ℂ) • 1 := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
  refine sum_integral_le_smul_one_of_quadForm
    (fun j ↦ (integrable_initCentered_gram_row hn₁ hn₂ hn hCode hAssump1 hZnat k j).2.2.2)
    (fun _ _ ↦ Matrix.isHermitian_conjTranspose_mul_self _) fun y ↦ ?_
  have hterm_le : ∀ j : Fin n,
      (star y ⬝ᵥ ((∫ ω, (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ *
        initCenteredTerm ℙ hn B Z_nat k j ω ∂ℙ) *ᵥ y)).re ≤
      (∑ j₂ : Fin n₂, (if ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 then
        (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s) else 0) * ‖y j₂‖ ^ 2) *
          (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) := by
    intro j
    have h1 : (star y ⬝ᵥ ((∫ ω, (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ *
        initCenteredTerm ℙ hn B Z_nat k j ω ∂ℙ) *ᵥ y)).re ≤
        ∫ ω, (star y ⬝ᵥ (((initTerm hn (B ω) Z_nat k j)ᴴ *
          initTerm hn (B ω) Z_nat k j) *ᵥ y)).re ∂ℙ := by
      simp_rw [initCenteredTerm_def, initTermMean_def]
      exact quadFormRe_integral_sub_mean_conjTranspose_mul_le
        (measurable_initTerm hn hCode Z_nat k j).aemeasurable
        (integrable_initCentered_gram_row hn₁ hn₂ hn hCode hAssump1 hZnat k j).1 y
    refine h1.trans (integral_quadForm_initTerm_le hn hCode Z_nat k j
      (g := fun A ↦ (star y ⬝ᵥ ((Aᴴ * A) *ᵥ y)).re)
      ((LinearMap.toContinuousLinearMap (quadFormReLM y)).continuous.comp
        (continuous_id.matrix_conjTranspose.matrix_mul continuous_id))
      (fun A ↦ by rw [quadFormRe_conjTranspose_mul]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ fun ω hω ↦ ?_)
    rw [quadFormRe_conjTranspose_mul, Fintype.sum_prod_type]
    let u : Fin s → ℂ := ySample (B ω) Z_nat j • codebookVec (B ω k) j
    have hinit_eq : initTerm hn (B ω) Z_nat k j =
        normHankelLift hn (Matrix.vecMulVec u (Pi.single j 1)) := by
      rw [initTerm_def]; congr 1; ext p i
      simp [u, measAtom_def, Matrix.vecMulVec_apply, mul_assoc]
    rw [hinit_eq]; simp_rw [normHankelLift_vecMulVec_single_mulVec_norm_sq hn u j y]
    have hswap : ∀ j₁ : Fin n₁,
        (∑ p : Fin s, ∑ j₂ : Fin n₂, if j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖u p‖ ^ 2 * ‖y j₂‖ ^ 2 else 0) =
        ∑ j₂ : Fin n₂, if j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (∑ p : Fin s, ‖u p‖ ^ 2) * ‖y j₂‖ ^ 2 else 0 := by
      intro j₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs
      · simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]; ring
      · simp
    simp_rw [hswap]; rw [Finset.sum_comm, Finset.sum_mul]
    have hu_sum : ∑ p : Fin s, ‖u p‖ ^ 2 ≤ (μ₀ * s) * ‖ySample (B ω) Z_nat j‖ ^ 2 := by
      calc ∑ p : Fin s, ‖u p‖ ^ 2
          = ‖ySample (B ω) Z_nat j‖ ^ 2 * ∑ p : Fin s, ‖B ω k j p‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
              simp [u, codebookVec_apply, mul_pow]
        _ ≤ (μ₀ * s) * ‖ySample (B ω) Z_nat j‖ ^ 2 :=
            (mul_le_mul_of_nonneg_left (hω.sum_norm_sq_le k j)
              (sq_nonneg _)).trans_eq (mul_comm _ _)
    refine Finset.sum_le_sum fun j₂ _ ↦ ?_
    by_cases hex : ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1
    · obtain ⟨j₁₀, hj₁₀⟩ := hex
      rw [Finset.sum_eq_single j₁₀
        (fun j₁ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne)
        (fun hmem ↦ absurd (Finset.mem_univ j₁₀) hmem)]
      simp only [hj₁₀, ↓reduceIte, show ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 from ⟨j₁₀, hj₁₀⟩]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sum (by positivity))
        (sq_nonneg _)).trans_eq (by ring)
    · have hz1 : ∀ j₁ : Fin n₁, (if j₁.1 + j₂.1 = j.1 then
            (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (∑ p : Fin s, ‖u p‖ ^ 2) * ‖y j₂‖ ^ 2 else 0) = 0 :=
        fun j₁ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨j₁, h⟩ hex
      simp only [Finset.sum_congr rfl fun j₁ _ ↦ hz1 j₁, Finset.sum_const_zero, hex, ↓reduceIte,
        zero_mul, le_refl]
  calc ∑ j : Fin n, (star y ⬝ᵥ ((∫ ω, (initCenteredTerm ℙ hn B Z_nat k j ω)ᴴ *
        initCenteredTerm ℙ hn B Z_nat k j ω ∂ℙ) *ᵥ y)).re
      ≤ ∑ j : Fin n, (∑ j₂ : Fin n₂, (if ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s) else 0) * ‖y j₂‖ ^ 2) *
            (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ∑ j₂ : Fin n₂, (μ₀ * s * ∑ l : Fin K, ∑ j₁ : Fin n₁,
            vecL2NormSq (xScaled Z_nat l (hankelSumIdx hn j₁ j₂)) /
              (hankelWeight n₁ n₂ (hankelSumIdx hn j₁ j₂) : ℝ)) *
          ‖y j₂‖ ^ 2 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        simp_rw [show ∀ j : Fin n,
          (if ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 then (hankelWeight n₁ n₂ j : ℝ)⁻¹ * (μ₀ * s)
            else 0) * ‖y j₂‖ ^ 2 * (∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) =
          (if ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1 then (μ₀ * s) *
            ((∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j)) / (hankelWeight n₁ n₂ j : ℝ))
            else 0) * ‖y j₂‖ ^ 2 by intro j; split_ifs <;> ring]
        rw [← Finset.sum_mul, sum_antiDiag_col hn j₂, ← Finset.mul_sum]
        congr 2; simp_rw [Finset.sum_div]; exact Finset.sum_comm
    _ ≤ ∑ j₂ : Fin n₂, v₀ * ‖y j₂‖ ^ 2 :=
        Finset.sum_le_sum fun j₂ _ ↦ mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            sum_col_vecL2NormSq_div_le hn₁ hn₂ hn hAssump1 hZnat l j₂)
            (mul_nonneg hCode.dist.mu0_nonneg (Nat.cast_nonneg s))).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [v₀]; ring)) (sq_nonneg _)
    _ = v₀ * ∑ j₂ : Fin n₂, ‖y j₂‖ ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Matrix Bernstein operator-norm tail bound for the pre-retraction spectral initialization error
$\mathcal{G}\mathcal{A}_k^*\mathcal{A}\mathcal{G}^*(\bm{Z}_\natural) - \bm{Z}_{k,\natural}$. -/
theorem spectralInitPre_opNorm_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) {t : ℝ} (ht : 0 ≤ t) :
    let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
    let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n
    let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
    ℙ.real {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} ≤
      2 * ((n₁ * s + n₂ : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (v₀ + 2 * L₀ * t / 3)) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hs_pos : 0 < s := s_pos_of_hasMu1 hAssump1
  have : Nonempty (Fin n₁ × Fin s) := ⟨⟨⟨0, hn₁⟩, ⟨0, hs_pos⟩⟩⟩
  have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have : Nonempty ((Fin n₁ × Fin s) ⊕ Fin n₂) := ⟨Sum.inr ⟨0, hn₂⟩⟩
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n
  let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
  have hσ_max_nn : 0 ≤ σ_max := by
    have hpos := maxSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.2.2.1)
    exact hpos.le.trans (Finset.le_sup' (fun l' ↦ maxSV (σ l')) (Finset.mem_univ k))
  have hL₀_nn : 0 ≤ L₀ := by positivity [hCode.dist.mu0_nonneg, hAssump1.mu1_pos]
  have hv₀_nn : 0 ≤ v₀ := by positivity [hCode.dist.mu0_nonneg, hAssump1.mu1_pos]
  let X : Fin n → Ω → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun j ω ↦ initCenteredTerm ℙ hn B Z_nat k j ω
  have hX_ind : ProbabilityTheory.iIndepFun X ℙ := by
    let g : Fin n → (Fin K → Fin s → ℂ) → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
      fun j b ↦ initTermOfSlice hn Z_nat k j b - initTermMean ℙ hn B Z_nat k j
    have hg : ∀ j : Fin n, Measurable (g j) := fun j ↦
      ((continuous_initTermOfSlice hn Z_nat k j).sub continuous_const).measurable
    refine (hCode.indep_slice.comp g hg).congr fun j ↦ Filter.EventuallyEq.of_eq (funext fun ω ↦ ?_)
    change initTermOfSlice hn Z_nat k j (fun l ↦ codebookVec (B ω l) j) -
        initTermMean ℙ hn B Z_nat k j = X j ω
    rw [initTermOfSlice_eq, ← initCenteredTerm_def]
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) ℙ := fun j ↦ by
    have hXeq : X j = fun ω ↦ initTerm hn (B ω) Z_nat k j - initTermMean ℙ hn B Z_nat k j := by
      funext ω; exact initCenteredTerm_def ℙ hn B Z_nat k j ω
    rw [hXeq]
    exact ((measurable_initTerm hn hCode Z_nat k j).sub_const _).aemeasurable
  have hX_mean : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X j ω ∂ℙ = 0 := by
    intro j _
    have hint := integrable_initTerm hn₁ hn₂ hn hCode hAssump1 hZnat k j
    have hXeq : X j = fun ω ↦ initTerm hn (B ω) Z_nat k j - initTermMean ℙ hn B Z_nat k j := by
      funext ω; exact initCenteredTerm_def ℙ hn B Z_nat k j ω
    rw [hXeq, MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, initTermMean_def]
    exact sub_self _
  have hX_bdd : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂ℙ, ‖X j ω‖ ≤ 2 * L₀ := fun j _ ↦
    (integrable_initCentered_gram_row hn₁ hn₂ hn hCode hAssump1 hZnat k j).2.1
  let V₁ : Matrix (Fin n₁ × Fin s) (Fin n₁ × Fin s) ℂ := (v₀ : ℂ) • 1
  let V₂ : Matrix (Fin n₂) (Fin n₂) ℂ := (v₀ : ℂ) • 1
  have hV₁ : ∑ j ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X j ω * (X j ω)ᴴ ∂ℙ ≤ V₁ :=
    gram_row_variance_le hn₁ hn₂ hn hCode hAssump1 hZnat k
  have hV₂ : ∑ j ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (X j ω)ᴴ * X j ω ∂ℙ ≤ V₂ :=
    gram_col_variance_le hn₁ hn₂ hn hCode hAssump1 hZnat k
  have hbern := Matrix.complex_rectangular_matrix_bernstein_norm hX_ind hX_meas
    (by linarith : 0 ≤ 2 * L₀) hX_mean hX_bdd hV₁ hV₂ ht
  have hsum : ∀ ω : Ω, ∑ j : Fin n, X j ω = spectralInitPre hn (B ω) Z_nat k - Z_nat k := by
    intro ω
    simp only [X, initCenteredTerm_def, Finset.sum_sub_distrib]
    rw [sum_initTerm_eq_spectralInitPre, sum_initTermMean_eq hn₁ hn₂ hn hCode hAssump1 hZnat k]
  have hevent : {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} =
      {ω : Ω | t ≤ ‖∑ j : Fin n, X j ω‖} := by
    ext ω; simp only [hsum]
  have hV₁_norm : ‖V₁‖ = v₀ := by
    rw [show V₁ = (v₀ : ℂ) • 1 from rfl, Matrix.smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal,
      pi_norm_const, Complex.norm_real, Real.norm_of_nonneg hv₀_nn]
  have hV₂_norm : ‖V₂‖ = v₀ := by
    rw [show V₂ = (v₀ : ℂ) • 1 from rfl, Matrix.smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal,
      pi_norm_const, Complex.norm_real, Real.norm_of_nonneg hv₀_nn]
  have hcard : Fintype.card (Fin n₁ × Fin s) + Fintype.card (Fin n₂) = n₁ * s + n₂ := by simp
  rw [← hevent, hcard, hV₁_norm, hV₂_norm, max_self] at hbern
  exact hbern

private lemma spectralInit_exponent_ge {K s r n μ₀ μ₁ σ_min σ_max ε α c_exp : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hr : 1 ≤ r) (hn : 0 < n) (hμ₀ : 1 ≤ μ₀) (hμ₁ : 1 ≤ μ₁)
    (hσ_pos : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hα : 1 ≤ α) (hc : 5 ≤ c_exp) (hsn : 2 ≤ s * n)
    (hSamp : n ≥ 150 * c_exp * α * ε ^ (-2 : ℝ) * K ^ 2 * s ^ 2 * r ^ 2 *
      (σ_max / σ_min) ^ 2 * μ₀ ^ 2 * μ₁ * Real.log (s * n)) :
    let t := (ε * σ_min) / (4 * Real.sqrt 2 * Real.sqrt (α * K * μ₀ * s * r * (1 + ε)))
    let L₀ := K * μ₀ * s * μ₁ * r * σ_max / n
    let v₀ := K * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
    K ≤ n ∧ 0 < t ∧ c_exp * Real.log (s * n) ≤ (t ^ 2 / 2) / (v₀ + 2 * L₀ * t / 3) := by
  have hσ_max_pos : 0 < σ_max := hσ_pos.trans_le hσ_le
  have hlog_gt : (1 / 2 : ℝ) < Real.log (s * n) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hsn)
  have hε_rpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε_pos.le, Real.rpow_two]
  have hε_inv_ge : 1 ≤ ε ^ (-2 : ℝ) :=
    hε_rpow ▸ (one_le_inv₀ (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
  have hκ_ge : 1 ≤ σ_max / σ_min := (one_le_div hσ_pos).mpr hσ_le
  have hmul : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun _ _ ha hb ↦ by nlinarith
  have hsq : ∀ x : ℝ, 1 ≤ x → 1 ≤ x ^ 2 := fun _ hx ↦ by nlinarith
  have hK_le_n : K ≤ n := by
    have h1 : 1 ≤ α * ε ^ (-2 : ℝ) * K * s ^ 2 * r ^ 2 * (σ_max / σ_min) ^ 2 * μ₀ ^ 2 * μ₁ :=
      hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _
        hα hε_inv_ge) hK) (hsq _ hs)) (hsq _ hr)) (hsq _ hκ_ge)) (hsq _ hμ₀)) hμ₁
    have hAB := hmul _ _ (by nlinarith : 1 ≤ 150 * c_exp * Real.log (s * n)) h1
    have hK_le : K ≤ K * ((150 * c_exp * Real.log (s * n)) *
        (α * ε ^ (-2 : ℝ) * K * s ^ 2 * r ^ 2 * (σ_max / σ_min) ^ 2 * μ₀ ^ 2 * μ₁)) := by
      nlinarith
    linarith [hK_le, hSamp]
  let Q := α * K * μ₀ * s * r
  let P := Q * (1 + ε)
  let t := (ε * σ_min) / (4 * Real.sqrt 2 * Real.sqrt P)
  let L₀ := K * μ₀ * s * μ₁ * r * σ_max / n
  let v₀ := K * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
  have hQ_ge : 1 ≤ Q := hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hα hK) hμ₀) hs) hr
  have hQ_pos : 0 < Q := by linarith
  have hP_ge : 1 ≤ P := hmul _ _ hQ_ge (by linarith)
  have hP_pos : 0 < P := by linarith
  have ht_pos : 0 < t := by positivity
  have hv₀_pos : 0 < v₀ := by positivity
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have h4t_le : 4 * t ≤ σ_max := by
    have hden : (4 : ℝ) ≤ 4 * Real.sqrt 2 * Real.sqrt P := by
      have h1 := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
      have h2 := Real.one_le_sqrt.mpr hP_ge; nlinarith
    have hle := div_le_div_of_nonneg_left (mul_nonneg hε_pos.le hσ_pos.le) (by norm_num) hden
    nlinarith
  have hden_le : v₀ + 2 * L₀ * t / 3 ≤ (7 / 6 : ℝ) * v₀ := by
    have hLt : L₀ * (4 * t) ≤ v₀ :=
      (show L₀ * σ_max = v₀ by simp only [L₀, v₀]; ring) ▸ mul_le_mul_of_nonneg_left h4t_le hL₀_nn
    linarith
  have ht_sq_ge : (ε ^ 2 * σ_min ^ 2) / (64 * Q) ≤ t ^ 2 := by
    have htsq : t ^ 2 = (ε ^ 2 * σ_min ^ 2) / (32 * P) := by
      simp only [t, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hP_pos.le]; ring
    rw [htsq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by dsimp [P]; nlinarith)
  refine ⟨hK_le_n, ht_pos, ?_⟩
  change c_exp * Real.log (s * n) ≤ (t ^ 2 / 2) / (v₀ + 2 * L₀ * t / 3)
  rw [le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hden_le (by positivity : 0 ≤ c_exp * Real.log (s * n))
  have h2 : c_exp * Real.log (s * n) * ((7 / 6 : ℝ) * v₀) ≤ (ε ^ 2 * σ_min ^ 2) / (128 * Q) := by
    rw [le_div_iff₀ (by positivity)]
    have hSamp_mul : 150 * c_exp * α * K ^ 2 * s ^ 2 * r ^ 2 * σ_max ^ 2 * μ₀ ^ 2 * μ₁ *
        Real.log (s * n) ≤ n * (ε ^ 2 * σ_min ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hSamp (by positivity : 0 ≤ ε ^ 2 * σ_min ^ 2)
      have hlhs : 150 * c_exp * α * ε ^ (-2 : ℝ) * K ^ 2 * s ^ 2 * r ^ 2 * (σ_max / σ_min) ^ 2 *
          μ₀ ^ 2 * μ₁ * Real.log (s * n) * (ε ^ 2 * σ_min ^ 2) =
          150 * c_exp * α * K ^ 2 * s ^ 2 * r ^ 2 * σ_max ^ 2 * μ₀ ^ 2 * μ₁ *
            Real.log (s * n) := by rw [hε_rpow, div_pow]; field_simp [hε_pos.ne', hσ_pos.ne']
      linarith
    have hcore : c_exp * Real.log (s * n) * ((7 / 6 : ℝ) * v₀) * (128 * Q) =
        ((448 / 3 : ℝ) * (c_exp * α * K ^ 2 * s ^ 2 * r ^ 2 * σ_max ^ 2 * μ₀ ^ 2 * μ₁ *
          Real.log (s * n))) / n := by simp only [v₀, Q]; ring
    rw [hcore, div_le_iff₀ hn]
    have hfac_nn : 0 ≤ c_exp * α * K ^ 2 * s ^ 2 * r ^ 2 * σ_max ^ 2 * μ₀ ^ 2 * μ₁ *
        Real.log (s * n) := by positivity
    linarith
  have htsq2 : (ε ^ 2 * σ_min ^ 2) / (128 * Q) ≤ t ^ 2 / 2 := by
    rw [show (128 * Q : ℝ) = 64 * Q * 2 by ring, ← div_div]
    exact div_le_div_of_nonneg_right ht_sq_ge (by norm_num)
  linarith

private lemma one_le_natCast_of_nonempty {m : ℕ} [Nonempty (Fin m)] : (1 : ℝ) ≤ m := by
  have h := Fintype.card_pos_iff.mpr ‹Nonempty (Fin m)›
  rw [Fintype.card_fin] at h; exact_mod_cast h

private lemma spectralInit_frob_event_prob {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    {ε α c_exp : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hα : 1 ≤ α) (hc : 5 ≤ c_exp)
    (hSamples : (n : ℝ) ≥ 150 * c_exp * α * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * Real.log (s * n)) :
    let σ_min := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))
    ∃ U_bad : Set Ω, MeasurableSet U_bad ∧ ℙ.real U_bad ≤ ((s * n : ℝ)) ^ (4 - c_exp) ∧
      ∀ ω ∈ U_badᶜ, ∀ k : Fin K,
        (spectralInit hn (B ω) Z_nat r k).rank ≤ r ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖) ≤
          (ε * σ_min) / (2 * Real.sqrt (α * K * μ₀ * s * (1 + ε))) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let σ_min := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k))
  have hσ_min_pos : 0 < σ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    minSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.2.2.1)
  have hσ_le : σ_min ≤ σ_max := by
    obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›; obtain ⟨q₀⟩ := ‹Nonempty (Fin r)›
    exact (Finset.inf'_le (fun k ↦ minSV (σ k)) (Finset.mem_univ k₀)).trans
      ((minSV_le (σ k₀) q₀).trans ((le_maxSV (σ k₀) q₀).trans
        (Finset.le_sup' (fun k ↦ maxSV (σ k)) (Finset.mem_univ k₀))))
  have hK_ge : (1 : ℝ) ≤ K := one_le_natCast_of_nonempty
  have hs_ge : (1 : ℝ) ≤ s := one_le_natCast_of_nonempty
  have hr_ge : (1 : ℝ) ≤ r := one_le_natCast_of_nonempty
  have hsn_real : (2 : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hsn
  have hμ₀_ge : 1 ≤ μ₀ := hCode.dist.one_le_mu0
  obtain ⟨hK_le_n, ht_pos, hexp_ge⟩ := spectralInit_exponent_ge hK_ge hs_ge hr_ge
    (by exact_mod_cast (show 0 < n by omega)) hμ₀_ge (hAssump1.one_le_mu1 hn₁ hn₂ hn)
    hσ_min_pos hσ_le hε_pos hε_le hα hc hsn_real hSamples
  let t := (ε * σ_min) / (4 * Real.sqrt 2 * Real.sqrt (α * K * μ₀ * s * r * (1 + ε)))
  let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n
  let v₀ := (K : ℝ) * μ₀ * s * μ₁ * r * σ_max ^ 2 / n
  let U_bad := ⋃ k : Fin K, {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖}
  have hmeas_bad : ∀ k : Fin K,
      MeasurableSet {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} := fun k ↦ by
    have hmeas_pre : Measurable (fun ω ↦ spectralInitPre hn (B ω) Z_nat k) := by
      rw [show (fun ω ↦ spectralInitPre hn (B ω) Z_nat k) =
          fun ω ↦ ∑ j : Fin n, initTerm hn (B ω) Z_nat k j from
        funext fun ω ↦ (sum_initTerm_eq_spectralInitPre hn (B ω) Z_nat k).symm]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_initTerm hn hCode Z_nat k j
    exact measurableSet_Ici.preimage (continuous_norm.measurable.comp (hmeas_pre.sub_const _))
  refine ⟨U_bad, MeasurableSet.iUnion hmeas_bad, ?_, ?_⟩
  · have hsn_pos : (0 : ℝ) < (s : ℝ) * n := by linarith
    have htail_k : ∀ k : Fin K,
        ℙ.real {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} ≤
          2 * ((n₁ * s + n₂ : ℕ) : ℝ) * ((s * n : ℝ)) ^ (-c_exp) := fun k ↦ by
      have hexp_le : Real.exp (-(t ^ 2 / 2) / (v₀ + 2 * L₀ * t / 3)) ≤ ((s * n : ℝ)) ^ (-c_exp) :=
        (Real.rpow_def_of_pos hsn_pos _).symm ▸ Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      exact (spectralInitPre_opNorm_tail_le hn₁ hn₂ hn hCode hAssump1 hZnat k ht_pos.le).trans
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hunion : ℙ.real U_bad ≤
        ∑ k : Fin K, ℙ.real {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} := by
      simpa only [U_bad, Finset.mem_univ, Set.iUnion_true] using
        MeasureTheory.measureReal_biUnion_finset_le (μ := ℙ)
          (s := (Finset.univ : Finset (Fin K)))
          (f := fun k ↦ {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖})
    have hdim_le : (K : ℝ) * (2 * ((n₁ * s + n₂ : ℕ) : ℝ)) ≤ ((s * n : ℝ)) ^ (4 : ℝ) := by
      have hn1_le : (n₁ : ℝ) ≤ n := by exact_mod_cast (show n₁ ≤ n by omega)
      have hn2_le : (n₂ : ℝ) ≤ n := by exact_mod_cast (show n₂ ≤ n by omega)
      have hdim1 : 2 * ((n₁ * s + n₂ : ℕ) : ℝ) ≤ 4 * ((s : ℝ) * n) := by push_cast; nlinarith
      have h4 : (4 : ℝ) ≤ ((s : ℝ) * n) ^ 2 := by nlinarith
      rw [show ((s : ℝ) * n) ^ (4 : ℝ) = ((s : ℝ) * n) * ((s : ℝ) * n) ^ 3 by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring]
      exact mul_le_mul (hK_le_n.trans (by nlinarith)) (hdim1.trans (by nlinarith))
        (by positivity) hsn_pos.le
    calc ℙ.real U_bad
        ≤ ∑ k : Fin K, ℙ.real {ω : Ω | t ≤ ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖} := hunion
      _ ≤ ∑ _k : Fin K, (2 * ((n₁ * s + n₂ : ℕ) : ℝ) * ((s * n : ℝ)) ^ (-c_exp)) :=
          Finset.sum_le_sum fun k _ ↦ htail_k k
      _ = ((K : ℝ) * (2 * ((n₁ * s + n₂ : ℕ) : ℝ))) * ((s * n : ℝ)) ^ (-c_exp) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((s * n : ℝ)) ^ (4 : ℝ) * ((s * n : ℝ)) ^ (-c_exp) :=
          mul_le_mul_of_nonneg_right hdim_le (by positivity)
      _ = ((s * n : ℝ)) ^ (4 - c_exp) := by rw [← Real.rpow_add hsn_pos, sub_eq_add_neg]
  · intro ω hω k
    have hlt : ‖spectralInitPre hn (B ω) Z_nat k - Z_nat k‖ < t := by
      by_contra hge; exact hω (Set.mem_iUnion.mpr ⟨k, not_lt.mp hge⟩)
    have h2rt : 2 * Real.sqrt (2 * r) * t =
        (ε * σ_min) / (2 * Real.sqrt (α * K * μ₀ * s * (1 + ε))) := by
      have hsq2 : Real.sqrt (α * K * μ₀ * s * r * (1 + ε)) =
          Real.sqrt (α * K * μ₀ * s * (1 + ε)) * Real.sqrt r := by
        rw [show α * K * μ₀ * s * r * (1 + ε) = (α * K * μ₀ * s * (1 + ε)) * r by ring]
        exact Real.sqrt_mul (by positivity) (r : ℝ)
      dsimp only [t]; rw [Real.sqrt_mul (by norm_num) (r : ℝ), hsq2]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < r)).ne']; ring
    have hfb := frobenius_norm_rgdRetract_sub_le_of_l2_opNorm (spectralInitPre hn (B ω) Z_nat k)
      (Z_nat k) (hAssump1.isSVD k).rank_eq.le
    rw [← spectralInit_def] at hfb
    exact ⟨rank_spectralInit_le hn (B ω) Z_nat r k,
      hfb.trans ((mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans_eq h2rt)⟩

end MatrixBernstein

/-! ### 4. High-Probability Basin Entry -/

section HighProbBasinEntry

open scoped Matrix.Norms.Frobenius

/-- Explicit universal constant in the componentwise spectral-initialization sample complexity
bound ($K^2$ dependence). -/
def spectralInitConst (γ : ℝ) : ℝ :=
  150 * (max γ 0 + 5)

theorem spectralInitConst_def (γ : ℝ) :
    spectralInitConst γ = 150 * (max γ 0 + 5) := by
  rw [spectralInitConst]

theorem spectralInitConst_pos (γ : ℝ) : 0 < spectralInitConst γ := by
  rw [spectralInitConst_def]; linarith [le_max_right γ 0]

/-- Componentwise high-probability guarantee for spectral initialization with $K^2$ sample
complexity. -/
theorem spectralInit_componentwise_high_prob {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ spectralInitConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * Real.log (s * n)) :
    ℙ.real {ω : Ω |
      (∀ k : Fin K, (spectralInit hn (B ω) Z_nat r k).rank ≤ r) ∧
      (∀ k : Fin K, ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖ / minSV (σ k) ≤
        ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) ∧
      (∑ k : Fin K, ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖ ^ 2) ≤
        (∑ k : Fin K, minSV (σ k) ^ 2) / (K * μ₀ * s * (1 + ε))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let c_exp : ℝ := max γ 0 + 5
  obtain ⟨U_bad, hmeas, hbad, hgood⟩ := spectralInit_frob_event_prob ℙ hn₁ hn₂ hn hsn hCode
    hAssump1 hZnat hε_pos hε_le (α := 1) le_rfl (c_exp := c_exp)
    (by dsimp [c_exp]; linarith [le_max_right γ 0])
    (by rw [spectralInitConst_def] at hSamples; simpa only [mul_one] using hSamples)
  let D := (K : ℝ) * μ₀ * s * (1 + ε)
  have hmin_pos : ∀ k : Fin K, 0 < minSV (σ k) := fun k ↦
    minSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.2.2.1)
  have hD_pos : 0 < D := by
    have hK : (1 : ℝ) ≤ K := one_le_natCast_of_nonempty
    have hs : (1 : ℝ) ≤ s := one_le_natCast_of_nonempty
    have hμ₀ : 1 ≤ μ₀ := hCode.dist.one_le_mu0; positivity
  have hsub : U_badᶜ ⊆ {ω : Ω |
      (∀ k : Fin K, (spectralInit hn (B ω) Z_nat r k).rank ≤ r) ∧
      (∀ k : Fin K, ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖ / minSV (σ k) ≤
        ε / (2 * Real.sqrt D)) ∧
      (∑ k : Fin K, ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖ ^ 2) ≤
        (∑ k : Fin K, minSV (σ k) ^ 2) / D} := by
    intro ω hω
    have hcomp : ∀ k : Fin K,
        ‖spectralInit hn (B ω) Z_nat r k - Z_nat k‖ / minSV (σ k) ≤ ε / (2 * Real.sqrt D) := by
      intro k
      have h1 := (hgood ω hω k).2; rw [one_mul] at h1; rw [div_le_iff₀ (hmin_pos k)]
      exact (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun l ↦ minSV (σ l)) (Finset.mem_univ k)) hε_pos.le)
        (by positivity))).trans_eq (by ring)
    refine ⟨fun k ↦ (hgood ω hω k).1, hcomp, ?_⟩
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((div_le_iff₀ (hmin_pos k)).mp (hcomp k)) 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hD_pos.le] at hsq
    have hε4 : ε ^ 2 ≤ 4 := by nlinarith
    exact (hsq.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : ε ^ 2 / 4 ≤ 1) (by positivity)).trans_eq
        (one_mul _))
  have htail : ((s * n : ℝ)) ^ (4 - c_exp) ≤ ((s * n : ℝ)) ^ (-γ) := by
    have hsn_real : (2 : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hsn
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by dsimp [c_exp]; linarith [le_max_left γ 0])
  have hmono := MeasureTheory.measureReal_mono (μ := ℙ) hsub
  rw [MeasureTheory.probReal_compl_eq_one_sub hmeas] at hmono; linarith

/-- Explicit universal constant in the joint-basin spectral-initialization sample complexity bound
with half failure probability ($K^3$ dependence). -/
def spectralInitJointConst (γ : ℝ) : ℝ :=
  150 * (max γ 0 + 6)

theorem spectralInitJointConst_def (γ : ℝ) :
    spectralInitJointConst γ = 150 * (max γ 0 + 6) := by
  rw [spectralInitJointConst]

theorem spectralInitJointConst_pos (γ : ℝ) : 0 < spectralInitJointConst γ := by
  rw [spectralInitJointConst_def]; linarith [le_max_right γ 0]

/-- Joint-basin high-probability guarantee for spectral initialization with $K^3$ sample complexity
and failure probability at most $\frac{1}{2}(sn)^{-\gamma}$. -/
theorem spectralInit_joint_basin_high_prob_half_tail {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ spectralInitJointConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 *
      (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * Real.log (s * n)) :
    ℙ.real {ω : Ω |
      (∀ k : Fin K, (spectralInit hn (B ω) Z_nat r k).rank ≤ r) ∧
      (∀ k : Fin K,
        prodFrobNorm (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) / minSV (σ k) ≤
          ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) ∧
      prodFrobNormSq (fun k ↦ spectralInit hn (B ω) Z_nat r k - Z_nat k) ≤
        (∑ k : Fin K, minSV (σ k) ^ 2) / (K * μ₀ * s * (1 + ε))} ≥
      1 - (1 / 2 : ℝ) * ((s * n : ℝ)) ^ (-γ) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let c_exp : ℝ := max γ 0 + 6
  have hK_ge : (1 : ℝ) ≤ K := one_le_natCast_of_nonempty
  obtain ⟨U_bad, hmeas, hbad, hgood⟩ := spectralInit_frob_event_prob ℙ hn₁ hn₂ hn hsn hCode
    hAssump1 hZnat hε_pos hε_le (α := K) hK_ge (c_exp := c_exp)
    (by dsimp [c_exp]; linarith [le_max_right γ 0])
    (by
      rw [spectralInitJointConst_def] at hSamples
      have heq : 150 * c_exp * (K : ℝ) * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
            Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
          μ₀ ^ 2 * μ₁ * Real.log (s * n) =
          150 * (max γ 0 + 6) * ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
          (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
            Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
          μ₀ ^ 2 * μ₁ * Real.log (s * n) := by dsimp [c_exp]; ring
      linarith)
  let σ_min := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))
  let D := (K : ℝ) * μ₀ * s * (1 + ε)
  have hmin_pos : ∀ k : Fin K, 0 < minSV (σ k) := fun k ↦
    minSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.2.2.1)
  have hσ_min_pos : 0 < σ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hmin_pos k
  have hD_pos : 0 < D := by
    have hs : (1 : ℝ) ≤ s := one_le_natCast_of_nonempty
    have hμ₀ : 1 ≤ μ₀ := hCode.dist.one_le_mu0; positivity
  have hsub : U_badᶜ ⊆ {ω : Ω |
      (∀ k : Fin K, (spectralInit hn (B ω) Z_nat r k).rank ≤ r) ∧
      (∀ k : Fin K,
        prodFrobNorm (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) / minSV (σ k) ≤
          ε / (2 * Real.sqrt D)) ∧
      prodFrobNormSq (fun k ↦ spectralInit hn (B ω) Z_nat r k - Z_nat k) ≤
        (∑ k : Fin K, minSV (σ k) ^ 2) / D} := by
    intro ω hω
    have hsq_sum : prodFrobNormSq (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) ≤
        (ε ^ 2 * σ_min ^ 2) / (4 * D) := by
      have hKD : (K : ℝ) * K * μ₀ * s * (1 + ε) = (K : ℝ) * D := by dsimp [D]; ring
      rw [prodFrobNormSq_def]
      calc ∑ l : Fin K, ‖spectralInit hn (B ω) Z_nat r l - Z_nat l‖ ^ 2
          ≤ ∑ _l : Fin K, ((ε * σ_min) / (2 * Real.sqrt ((K : ℝ) * D))) ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (by simpa only [hKD] using (hgood ω hω l).2) 2
        _ = (K : ℝ) * ((ε ^ 2 * σ_min ^ 2) / (4 * ((K : ℝ) * D))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              mul_pow, mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
        _ = (ε ^ 2 * σ_min ^ 2) / (4 * D) := by field_simp [(show (K : ℝ) ≠ 0 by linarith)]
    have hnorm_le : prodFrobNorm (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) ≤
        (ε * σ_min) / (2 * Real.sqrt D) := by
      refine (sq_le_sq₀ (prodFrobNorm_nonneg _) (by positivity)).mp ?_
      rw [prodFrobNorm_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt hD_pos.le]
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq_sum
    refine ⟨fun k ↦ (hgood ω hω k).1, fun k ↦ ?_, ?_⟩
    · rw [div_le_iff₀ (hmin_pos k)]
      exact (hnorm_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun l ↦ minSV (σ l)) (Finset.mem_univ k)) hε_pos.le)
        (by positivity))).trans_eq (by ring)
    · obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
      have hσ_sum : σ_min ^ 2 ≤ ∑ k : Fin K, minSV (σ k) ^ 2 :=
        (pow_le_pow_left₀ hσ_min_pos.le (Finset.inf'_le (fun l ↦ minSV (σ l))
          (Finset.mem_univ k₀)) 2).trans
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg (minSV (σ k))) (Finset.mem_univ k₀))
      have hε4 : ε ^ 2 ≤ 4 := by nlinarith
      exact (hsq_sum.trans_eq (by ring)).trans
        ((mul_le_mul (by linarith : ε ^ 2 / 4 ≤ 1)
          (div_le_div_of_nonneg_right hσ_sum hD_pos.le) (by positivity) (by norm_num)).trans_eq
          (one_mul _))
  have htail : ((s * n : ℝ)) ^ (4 - c_exp) ≤ (1 / 2 : ℝ) * ((s * n : ℝ)) ^ (-γ) := by
    have hsn_real : (2 : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hsn
    have hsn_pos : (0 : ℝ) < (s : ℝ) * n := by linarith
    rw [show ((s : ℝ) * n) ^ (4 - c_exp) = ((s : ℝ) * n) ^ (-1 : ℝ) * ((s : ℝ) * n) ^ (5 - c_exp)
      by rw [← Real.rpow_add hsn_pos]; congr 1; ring]
    exact mul_le_mul (by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hsn_real)
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by dsimp [c_exp]; linarith [le_max_left γ 0])) (by positivity) (by norm_num)
  have hmono := MeasureTheory.measureReal_mono (μ := ℙ) hsub
  rw [MeasureTheory.probReal_compl_eq_one_sub hmeas] at hmono; linarith

end HighProbBasinEntry

end Papers.arxiv_2410_08607
