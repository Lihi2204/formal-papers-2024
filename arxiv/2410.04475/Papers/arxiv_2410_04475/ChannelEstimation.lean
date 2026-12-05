module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Downlink Channel Estimation, 2D DFT Basis, JADD Selection, and Partial Reciprocity

Formalizes the downlink (DL) multipath channel model, 2D Kronecker unitary DFT dictionary, joint
angle-delay-Doppler (JADD) minimum-cardinality support selection, and frequency-division duplex
(FDD) partial reciprocity for `arXiv:2410.04475v1` (`bare_jrnl.tex`,
the compiled arXiv entry point paired with `bare_jrnl.bbl` and `flowchart_eng_short.pdf`).

## Main declarations

- `Papers.arxiv_2410_04475.ulaSteeringVec`, `Papers.arxiv_2410_04475.angleDelayVec`,
  `Papers.arxiv_2410_04475.upaSteeringVec`, `Papers.arxiv_2410_04475.upaAngleDelayVec`:
  normalized 1D, 2D angle-delay, 2D UPA, and 3D UPA angle-delay steering vectors with asymptotic
  orthogonality as array and subcarrier dimensions tend to `∞`.
- `Papers.arxiv_2410_04475.twoDimDftMatrix`, `Papers.arxiv_2410_04475.twoDimDftBasis`:
  Kronecker product `F_{N_f} ⊗ F_{N_t}` of normalized DFT matrices and its induced orthonormal
  basis on `EuclideanSpace ℂ (Fin N_f × Fin N_t)`, identified with DFT-grid `angleDelayVec`.
- `Papers.arxiv_2410_04475.multipathChannel`, `Papers.arxiv_2410_04475.fullDftChannel`,
  `Papers.arxiv_2410_04475.truncatedDftChannel`, `Papers.arxiv_2410_04475.residualDftChannel`:
  3GPP multipath channel and orthonormal angle-delay channel decomposition.
- `Papers.arxiv_2410_04475.IsJaddPowerRetaining`,
  `Papers.arxiv_2410_04475.IsJaddOptimalSupport`: minimum-cardinality angle-delay index selection
  retaining fraction `η` of expected channel power, existence for `η ≤ 1`, and residual power
  upper bound.
- `Papers.arxiv_2410_04475.dopplerAmplitude`, `Papers.arxiv_2410_04475.predictedDlChannel`,
  `Papers.arxiv_2410_04475.feedbackCompressionRatio`,
  `Papers.arxiv_2410_04475.HasPartialReciprocity`: compressed-feedback DL prediction and FDD
  partial reciprocity scaling Doppler frequencies and transferring UL power-retention bounds to DL.

## Source correspondence

- `channel definition` (`bare_jrnl.tex:454-460`): `ulaSteeringVec`,
  `angleDelayVec`, `upaSteeringVec`, `upaAngleDelayVec`, `multipathChannel`,
  `tendsto_inner_angleDelayVec_zero`, `tendsto_inner_upaSteeringVec_zero`,
  `tendsto_inner_upaAngleDelayVec_zero`.
- `angle-delay index selection` (`bare_jrnl.tex:464-467`): `IsJaddPowerRetaining`,
  `IsJaddOptimalSupport`, `exists_isJaddOptimalSupport`,
  `integral_norm_sq_residual_le_of_isJaddPowerRetaining`.
- `DL prediction` (`bare_jrnl.tex:472-478`): `twoDimDftMatrix`, `twoDimDftBasis`,
  `twoDimDftBasis_apply_eq_angleDelayVec`, `dopplerAmplitude`, `predictedDlChannel`,
  `feedbackCompressionRatio`.
- `dl channel with error`, `missing channel part`, `ul complex amplitude`, `dl complex amplitude`
  (`bare_jrnl.tex:758-766, 799-815`): `fullDftChannel_repr`, `multipathChannel_eq_fullDftChannel`,
  `fullDftChannel_eq_truncated_add_residual`, `residualDftChannel_eq_sum_compl`,
  `norm_sq_dopplerAmplitude_one`, `HasPartialReciprocity`,
  `dlDoppler_eq_of_hasPartialReciprocity`, `norm_sq_dl_residual_le_of_partialReciprocity`,
  `norm_sq_predictedDlChannel_sub_full_le_of_partialReciprocity`.

## Formalization notes

None in this module (see `Papers/arxiv_2410_04475/README.md` for downstream theorem notes).
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix MeasureTheory Filter
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder Topology Kronecker

/-! ### Section 1: Normalized Steering Vectors and Asymptotic Orthogonality -/

/-- Normalized 1D uniform linear array (or uniform-grid delay) steering vector in
`EuclideanSpace ℂ (Fin N)` with spatial/delay phase parameter `θ : ℝ`. -/
noncomputable def ulaSteeringVec (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))

theorem ulaSteeringVec_def (N : ℕ) (θ : ℝ) :
    ulaSteeringVec N θ = WithLp.toLp 2 fun n : Fin N ↦
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) := by
  rfl

@[simp]
theorem ulaSteeringVec_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    (ulaSteeringVec N θ).ofLp n =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) := by
  rfl

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

/-- Every normalized steering vector of positive length `N` has unit Euclidean norm. -/
theorem norm_ulaSteeringVec (N : ℕ) [NeZero N] (θ : ℝ) : ‖ulaSteeringVec N θ‖ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm (n : Fin N) : ‖(ulaSteeringVec N θ).ofLp n‖ ^ 2 = (N : ℝ)⁻¹ := by
    rw [ulaSteeringVec_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg N),
      show Complex.I * (θ : ℂ) * (n : ℂ) = Complex.I * ((θ * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsq : ‖ulaSteeringVec N θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNpos.ne'
  nlinarith [norm_nonneg (ulaSteeringVec N θ)]

/-- Explicit geometric-series bound on the inner product of two normalized steering vectors with
distinct phase factors `exp(i(θ₂ - θ₁)) ≠ 1`. -/
theorem norm_inner_ulaSteeringVec_le {N : ℕ} {θ₁ θ₂ : ℝ}
    (hne : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) ≠ 1) :
    ‖⟪ulaSteeringVec N θ₁, ulaSteeringVec N θ₂⟫_ℂ‖ ≤
      2 / ((N : ℝ) * ‖1 - Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ))‖) := by
  set z : ℂ := Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ))
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [PiLp.inner_apply]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsqrt_sq : star ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = ((N : ℂ)⁻¹) := by
      rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
    have hinner : ⟪ulaSteeringVec N θ₁, ulaSteeringVec N θ₂⟫_ℂ =
        (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, z ^ k := by
      rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ulaSteeringVec_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
      have hpow : z ^ (k : ℕ) = Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ) * (k : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hpow, ← RCLike.star_def]
      calc ((Real.sqrt N : ℂ)⁻¹ * Complex.exp (Complex.I * (θ₂ : ℂ) * (k : ℂ))) *
            (star ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-Complex.I * (θ₁ : ℂ) * (k : ℂ)))
        _ = (star ((Real.sqrt N : ℂ)⁻¹) * (Real.sqrt N : ℂ)⁻¹) *
            (Complex.exp (-Complex.I * (θ₁ : ℂ) * (k : ℂ)) *
              Complex.exp (Complex.I * (θ₂ : ℂ) * (k : ℂ))) := by ring
        _ = (N : ℂ)⁻¹ * Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ) * (k : ℂ)) := by
            rw [hsqrt_sq, ← Complex.exp_add]; congr 2; push_cast; ring
    have hzn : ‖1 - z ^ N‖ ≤ 2 := by
      calc ‖1 - z ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ N‖ := norm_sub_le 1 (z ^ N)
        _ = 2 := by rw [norm_one, norm_pow, norm_exp_I_mul_real]; norm_num
    rw [hinner, geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub, norm_mul, norm_div, norm_inv,
      Complex.norm_natCast, inv_mul_eq_div, div_div, mul_comm ‖1 - z‖ (N : ℝ)]
    exact div_le_div_of_nonneg_right hzn (mul_pos hNpos hpos).le

/-- Asymptotic orthogonality of 1D normalized steering vectors as `N → ∞`. -/
theorem tendsto_inner_ulaSteeringVec_zero {θ₁ θ₂ : ℝ}
    (hne : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun N : ℕ ↦ ⟪ulaSteeringVec N θ₁, ulaSteeringVec N θ₂⟫_ℂ) atTop (𝓝 0) := by
  let c : ℝ := ‖1 - Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ))‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ norm_inner_ulaSteeringVec_le hne) ?_
  have hmul : Tendsto (fun N : ℕ ↦ (2 / c) * ((N : ℝ)⁻¹)) atTop (𝓝 ((2 / c) * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / c)
  rw [mul_zero] at hmul
  exact hmul.congr fun N ↦ by dsimp only [c]; ring

private lemma norm_inner_ulaSteeringVec_le_one (N : ℕ) (a b : ℝ) :
    ‖⟪ulaSteeringVec N a, ulaSteeringVec N b⟫_ℂ‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [PiLp.inner_apply]
  · let _ : NeZero N := ⟨hN⟩
    calc ‖⟪ulaSteeringVec N a, ulaSteeringVec N b⟫_ℂ‖
      _ ≤ ‖ulaSteeringVec N a‖ * ‖ulaSteeringVec N b‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_ulaSteeringVec, norm_ulaSteeringVec, mul_one]

/-- Normalized 2D angle-delay steering vector in `EuclideanSpace ℂ (Fin N_t × Fin N_f)` formed as
the tensor/Kronecker product of spatial and frequency steering vectors. -/
noncomputable def angleDelayVec (N_t N_f : ℕ) (ψ τPhase : ℝ) :
    EuclideanSpace ℂ (Fin N_t × Fin N_f) :=
  WithLp.toLp 2 fun p : Fin N_t × Fin N_f ↦
    (ulaSteeringVec N_t ψ).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2

theorem angleDelayVec_def (N_t N_f : ℕ) (ψ τPhase : ℝ) :
    angleDelayVec N_t N_f ψ τPhase = WithLp.toLp 2 fun p : Fin N_t × Fin N_f ↦
      (ulaSteeringVec N_t ψ).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2 := by
  rfl

@[simp]
theorem angleDelayVec_apply (N_t N_f : ℕ) (ψ τPhase : ℝ) (p : Fin N_t × Fin N_f) :
    (angleDelayVec N_t N_f ψ τPhase).ofLp p =
      (ulaSteeringVec N_t ψ).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2 := by
  rfl

/-- The inner product of two Kronecker angle-delay steering vectors factors as the product of the
spatial and frequency steering inner products. -/
theorem inner_angleDelayVec (N_t N_f : ℕ) (ψ₁ τ₁ ψ₂ τ₂ : ℝ) :
    ⟪angleDelayVec N_t N_f ψ₁ τ₁, angleDelayVec N_t N_f ψ₂ τ₂⟫_ℂ =
      ⟪ulaSteeringVec N_t ψ₁, ulaSteeringVec N_t ψ₂⟫_ℂ *
        ⟪ulaSteeringVec N_f τ₁, ulaSteeringVec N_f τ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, angleDelayVec_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every normalized angle-delay steering vector with `N_t, N_f ≠ 0` has unit Euclidean norm. -/
theorem norm_angleDelayVec (N_t N_f : ℕ) [NeZero N_t] [NeZero N_f] (ψ τPhase : ℝ) :
    ‖angleDelayVec N_t N_f ψ τPhase‖ = 1 := by
  have hinner : ⟪angleDelayVec N_t N_f ψ τPhase, angleDelayVec N_t N_f ψ τPhase⟫_ℂ = 1 := by
    rw [inner_angleDelayVec, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_ulaSteeringVec, norm_ulaSteeringVec]
    norm_num
  have hsq_re : ‖angleDelayVec N_t N_f ψ τPhase‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]; simp
  nlinarith [norm_nonneg (angleDelayVec N_t N_f ψ τPhase)]

private lemma tendsto_mul_zero_of_bound {α β : Type*} {F : Filter α} {G : Filter β}
    {f : α → ℂ} {g : β → ℂ}
    (h : (Tendsto f F (𝓝 0) ∧ ∀ y, ‖g y‖ ≤ 1) ∨ (Tendsto g G (𝓝 0) ∧ ∀ x, ‖f x‖ ≤ 1)) :
    Tendsto (fun p : α × β ↦ f p.1 * g p.2) (F ×ˢ G) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rcases h with ⟨hf, hg⟩ | ⟨hg, hf⟩
  · exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg p.2))
      ((tendsto_zero_iff_norm_tendsto_zero.mp hf).comp tendsto_fst)
  · exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun p ↦ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf p.1))
      ((tendsto_zero_iff_norm_tendsto_zero.mp hg).comp tendsto_snd)

/-- Asymptotic orthogonality of distinct 2D angle-delay steering vectors as `(N_t, N_f) → ∞`. -/
theorem tendsto_inner_angleDelayVec_zero {ψ₁ τ₁ ψ₂ τ₂ : ℝ}
    (hne : Complex.exp (Complex.I * ((ψ₂ - ψ₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((τ₂ - τ₁ : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun p : ℕ × ℕ ↦ ⟪angleDelayVec p.1 p.2 ψ₁ τ₁, angleDelayVec p.1 p.2 ψ₂ τ₂⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  simp_rw [inner_angleDelayVec]
  exact tendsto_mul_zero_of_bound (hne.imp
    (fun hψ ↦ ⟨tendsto_inner_ulaSteeringVec_zero hψ,
      fun N ↦ norm_inner_ulaSteeringVec_le_one N _ _⟩)
    (fun hτ ↦ ⟨tendsto_inner_ulaSteeringVec_zero hτ,
      fun N ↦ norm_inner_ulaSteeringVec_le_one N _ _⟩))

/-- Normalized 2D uniform planar array (UPA) steering vector in
`EuclideanSpace ℂ (Fin N_v × Fin N_h)` formed as the Kronecker product of vertical and horizontal
steering vectors with spatial phase parameters `θ_v, θ_h : ℝ`. -/
noncomputable def upaSteeringVec (N_v N_h : ℕ) (θ_v θ_h : ℝ) :
    EuclideanSpace ℂ (Fin N_v × Fin N_h) :=
  WithLp.toLp 2 fun p : Fin N_v × Fin N_h ↦
    (ulaSteeringVec N_v θ_v).ofLp p.1 * (ulaSteeringVec N_h θ_h).ofLp p.2

theorem upaSteeringVec_def (N_v N_h : ℕ) (θ_v θ_h : ℝ) :
    upaSteeringVec N_v N_h θ_v θ_h = WithLp.toLp 2 fun p : Fin N_v × Fin N_h ↦
      (ulaSteeringVec N_v θ_v).ofLp p.1 * (ulaSteeringVec N_h θ_h).ofLp p.2 := by
  rfl

@[simp]
theorem upaSteeringVec_apply (N_v N_h : ℕ) (θ_v θ_h : ℝ) (p : Fin N_v × Fin N_h) :
    (upaSteeringVec N_v N_h θ_v θ_h).ofLp p =
      (ulaSteeringVec N_v θ_v).ofLp p.1 * (ulaSteeringVec N_h θ_h).ofLp p.2 := by
  rfl

/-- The inner product of two 2D UPA steering vectors factors as the product of the vertical and
horizontal steering inner products. -/
theorem inner_upaSteeringVec (N_v N_h : ℕ) (θ_v₁ θ_h₁ θ_v₂ θ_h₂ : ℝ) :
    ⟪upaSteeringVec N_v N_h θ_v₁ θ_h₁, upaSteeringVec N_v N_h θ_v₂ θ_h₂⟫_ℂ =
      ⟪ulaSteeringVec N_v θ_v₁, ulaSteeringVec N_v θ_v₂⟫_ℂ *
        ⟪ulaSteeringVec N_h θ_h₁, ulaSteeringVec N_h θ_h₂⟫_ℂ :=
  inner_angleDelayVec N_v N_h θ_v₁ θ_h₁ θ_v₂ θ_h₂

/-- Every normalized 2D UPA steering vector with `N_v, N_h ≠ 0` has unit Euclidean norm. -/
theorem norm_upaSteeringVec (N_v N_h : ℕ) [NeZero N_v] [NeZero N_h] (θ_v θ_h : ℝ) :
    ‖upaSteeringVec N_v N_h θ_v θ_h‖ = 1 :=
  norm_angleDelayVec N_v N_h θ_v θ_h

/-- Asymptotic orthogonality of distinct 2D UPA steering vectors as `(N_v, N_h) → ∞`. -/
theorem tendsto_inner_upaSteeringVec_zero {θ_v₁ θ_h₁ θ_v₂ θ_h₂ : ℝ}
    (hne : Complex.exp (Complex.I * ((θ_v₂ - θ_v₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((θ_h₂ - θ_h₁ : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun p : ℕ × ℕ ↦
        ⟪upaSteeringVec p.1 p.2 θ_v₁ θ_h₁, upaSteeringVec p.1 p.2 θ_v₂ θ_h₂⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_inner_angleDelayVec_zero hne

/-- Normalized 3D UPA angle-delay signature in `EuclideanSpace ℂ ((Fin N_v × Fin N_h) × Fin N_f)`
formed as the Kronecker product of the 2D UPA steering vector and the frequency delay steering
vector. -/
noncomputable def upaAngleDelayVec (N_v N_h N_f : ℕ) (θ_v θ_h τPhase : ℝ) :
    EuclideanSpace ℂ ((Fin N_v × Fin N_h) × Fin N_f) :=
  WithLp.toLp 2 fun p : (Fin N_v × Fin N_h) × Fin N_f ↦
    (upaSteeringVec N_v N_h θ_v θ_h).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2

theorem upaAngleDelayVec_def (N_v N_h N_f : ℕ) (θ_v θ_h τPhase : ℝ) :
    upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase =
      WithLp.toLp 2 fun p : (Fin N_v × Fin N_h) × Fin N_f ↦
        (upaSteeringVec N_v N_h θ_v θ_h).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2 := by
  rfl

@[simp]
theorem upaAngleDelayVec_apply (N_v N_h N_f : ℕ) (θ_v θ_h τPhase : ℝ)
    (p : (Fin N_v × Fin N_h) × Fin N_f) :
    (upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase).ofLp p =
      (upaSteeringVec N_v N_h θ_v θ_h).ofLp p.1 * (ulaSteeringVec N_f τPhase).ofLp p.2 := by
  rfl

/-- The inner product of two 3D UPA angle-delay signatures factors as the product of the 2D UPA
and frequency steering inner products. -/
theorem inner_upaAngleDelayVec (N_v N_h N_f : ℕ) (θ_v₁ θ_h₁ τ₁ θ_v₂ θ_h₂ τ₂ : ℝ) :
    ⟪upaAngleDelayVec N_v N_h N_f θ_v₁ θ_h₁ τ₁,
        upaAngleDelayVec N_v N_h N_f θ_v₂ θ_h₂ τ₂⟫_ℂ =
      ⟪upaSteeringVec N_v N_h θ_v₁ θ_h₁, upaSteeringVec N_v N_h θ_v₂ θ_h₂⟫_ℂ *
        ⟪ulaSteeringVec N_f τ₁, ulaSteeringVec N_f τ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, upaAngleDelayVec_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every normalized 3D UPA angle-delay signature with `N_v, N_h, N_f ≠ 0` has unit Euclidean
norm. -/
theorem norm_upaAngleDelayVec (N_v N_h N_f : ℕ) [NeZero N_v] [NeZero N_h] [NeZero N_f]
    (θ_v θ_h τPhase : ℝ) :
    ‖upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase‖ = 1 := by
  have hinner : ⟪upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase,
      upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase⟫_ℂ = 1 := by
    rw [inner_upaAngleDelayVec, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_upaSteeringVec, norm_ulaSteeringVec]
    norm_num
  have hsq_re : ‖upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]; simp
  nlinarith [norm_nonneg (upaAngleDelayVec N_v N_h N_f θ_v θ_h τPhase)]

/-- Asymptotic orthogonality of distinct 3D UPA angle-delay signatures as
`((N_v, N_h), N_f) → ∞`. -/
theorem tendsto_inner_upaAngleDelayVec_zero {θ_v₁ θ_h₁ τ₁ θ_v₂ θ_h₂ τ₂ : ℝ}
    (hne : Complex.exp (Complex.I * ((θ_v₂ - θ_v₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((θ_h₂ - θ_h₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((τ₂ - τ₁ : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun p : (ℕ × ℕ) × ℕ ↦
        ⟪upaAngleDelayVec p.1.1 p.1.2 p.2 θ_v₁ θ_h₁ τ₁,
          upaAngleDelayVec p.1.1 p.1.2 p.2 θ_v₂ θ_h₂ τ₂⟫_ℂ)
      ((atTop ×ˢ atTop) ×ˢ atTop) (𝓝 0) := by
  have hne' : (Complex.exp (Complex.I * ((θ_v₂ - θ_v₁ : ℝ) : ℂ)) ≠ 1 ∨
        Complex.exp (Complex.I * ((θ_h₂ - θ_h₁ : ℝ) : ℂ)) ≠ 1) ∨
      Complex.exp (Complex.I * ((τ₂ - τ₁ : ℝ) : ℂ)) ≠ 1 := by
    rcases hne with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  simp_rw [inner_upaAngleDelayVec]
  refine tendsto_mul_zero_of_bound (hne'.imp
    (fun hvh ↦ ⟨tendsto_inner_upaSteeringVec_zero hvh,
      fun N ↦ norm_inner_ulaSteeringVec_le_one N _ _⟩)
    (fun hτ ↦ ⟨tendsto_inner_ulaSteeringVec_zero hτ, fun p ↦ ?_⟩))
  calc ‖⟪upaSteeringVec p.1 p.2 θ_v₁ θ_h₁, upaSteeringVec p.1 p.2 θ_v₂ θ_h₂⟫_ℂ‖
    _ = ‖⟪ulaSteeringVec p.1 θ_v₁, ulaSteeringVec p.1 θ_v₂⟫_ℂ‖ *
          ‖⟪ulaSteeringVec p.2 θ_h₁, ulaSteeringVec p.2 θ_h₂⟫_ℂ‖ := by
        rw [inner_upaSteeringVec, norm_mul]
    _ ≤ 1 * 1 := mul_le_mul (norm_inner_ulaSteeringVec_le_one p.1 _ _)
          (norm_inner_ulaSteeringVec_le_one p.2 _ _) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-! ### Section 2: 2D Kronecker Unitary DFT Matrix and Orthonormal Basis -/

/-- The 2D normalized DFT matrix `F_{N_f} ⊗ F_{N_t}` indexed by `Fin N_f × Fin N_t`. -/
noncomputable def twoDimDftMatrix (N_f N_t : ℕ) :
    Matrix (Fin N_f × Fin N_t) (Fin N_f × Fin N_t) ℂ :=
  Matrix.dftMatrix N_f ⊗ₖ Matrix.dftMatrix N_t

theorem twoDimDftMatrix_def (N_f N_t : ℕ) :
    twoDimDftMatrix N_f N_t = Matrix.dftMatrix N_f ⊗ₖ Matrix.dftMatrix N_t := by
  rfl

@[simp]
theorem twoDimDftMatrix_apply (N_f N_t : ℕ) (p q : Fin N_f × Fin N_t) :
    twoDimDftMatrix N_f N_t p q = Matrix.dftMatrix N_f p.1 q.1 * Matrix.dftMatrix N_t p.2 q.2 := by
  rfl

/-- Unitarity of the 2D Kronecker DFT matrix: `(F_{N_f} ⊗ F_{N_t})ᴴ * (F_{N_f} ⊗ F_{N_t}) = 1`. -/
theorem twoDimDftMatrix_conjTranspose_mul_self (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t] :
    (twoDimDftMatrix N_f N_t)ᴴ * twoDimDftMatrix N_f N_t = 1 := by
  have hct : (Matrix.dftMatrix N_f ⊗ₖ Matrix.dftMatrix N_t)ᴴ =
      (Matrix.dftMatrix N_f)ᴴ ⊗ₖ (Matrix.dftMatrix N_t)ᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_comm]
  rw [twoDimDftMatrix_def, hct, ← Matrix.mul_kronecker_mul,
    Matrix.dftMatrix_conjTranspose_mul_self N_f, Matrix.dftMatrix_conjTranspose_mul_self N_t,
    Matrix.one_kronecker_one]

/-- Membership of `twoDimDftMatrix N_f N_t` in `Matrix.unitaryGroup`. -/
theorem twoDimDftMatrix_mem_unitaryGroup (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t] :
    twoDimDftMatrix N_f N_t ∈ Matrix.unitaryGroup (Fin N_f × Fin N_t) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (twoDimDftMatrix_conjTranspose_mul_self N_f N_t)

/-- The canonical 2D DFT orthonormal basis of `EuclideanSpace ℂ (Fin N_f × Fin N_t)` whose basis
vectors are the columns of `twoDimDftMatrix N_f N_t`. -/
noncomputable def twoDimDftBasis (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t] :
    OrthonormalBasis (Fin N_f × Fin N_t) ℂ (EuclideanSpace ℂ (Fin N_f × Fin N_t)) :=
  (EuclideanSpace.basisFun (Fin N_f × Fin N_t) ℂ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨twoDimDftMatrix N_f N_t, twoDimDftMatrix_mem_unitaryGroup N_f N_t⟩)

@[simp]
theorem twoDimDftBasis_apply (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t] (n : Fin N_f × Fin N_t) :
    twoDimDftBasis N_f N_t n = WithLp.toLp 2 ((twoDimDftMatrix N_f N_t).col n) := by
  simp only [twoDimDftBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single
    ⟨_, twoDimDftMatrix_mem_unitaryGroup N_f N_t⟩ n

/-- Each column `k` of the 2D Kronecker DFT basis coincides (up to swapping frequency/spatial
coordinates) with the normalized 2D angle-delay steering vector at DFT grid angles
`(-2π k₂ / N_t, -2π k₁ / N_f)`. -/
theorem twoDimDftBasis_apply_eq_angleDelayVec (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t]
    (k : Fin N_f × Fin N_t) (i : Fin N_f × Fin N_t) :
    (twoDimDftBasis N_f N_t k).ofLp i =
      (angleDelayVec N_t N_f (-2 * Real.pi * (k.2 : ℝ) / (N_t : ℝ))
        (-2 * Real.pi * (k.1 : ℝ) / (N_f : ℝ))).ofLp i.swap := by
  rw [twoDimDftBasis_apply, WithLp.ofLp_toLp, Matrix.col_apply, twoDimDftMatrix_apply,
    Matrix.dftMatrix_apply, Matrix.dftMatrix_apply, angleDelayVec_apply, ulaSteeringVec_apply,
    ulaSteeringVec_apply]
  simp only [Prod.fst_swap, Prod.snd_swap, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have he1 : Complex.exp (-2 * Real.pi * Complex.I * (i.1 : ℂ) * (k.1 : ℂ) / (N_f : ℂ)) =
      Complex.exp (Complex.I * (-2 * Real.pi * (k.1 : ℂ) / (N_f : ℂ)) * (i.1 : ℂ)) := by
    congr 1; ring
  have he2 : Complex.exp (-2 * Real.pi * Complex.I * (i.2 : ℂ) * (k.2 : ℂ) / (N_t : ℂ)) =
      Complex.exp (Complex.I * (-2 * Real.pi * (k.2 : ℂ) / (N_t : ℂ)) * (i.2 : ℂ)) := by
    congr 1; ring
  rw [he1, he2]
  ring

/-! ### Section 3: Multipath Channel and Orthonormal Angle-Delay Decomposition -/

/-- Wideband multipath channel with `P` propagation paths, complex path gains `β`, carrier
frequency `f₀`, delays `τ`, Doppler angular frequencies `w`, and angle-delay signatures `rVec`. -/
noncomputable def multipathChannel {ι : Type*} {P : ℕ} (β : Fin P → ℂ) (f₀ : ℝ) (τ w : Fin P → ℝ)
    (rVec : Fin P → EuclideanSpace ℂ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  ∑ p : Fin P,
    (β p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ p : ℂ)) *
      Complex.exp (Complex.I * (w p : ℂ) * (t : ℂ))) • rVec p

theorem multipathChannel_def {ι : Type*} {P : ℕ} (β : Fin P → ℂ) (f₀ : ℝ) (τ w : Fin P → ℝ)
    (rVec : Fin P → EuclideanSpace ℂ ι) (t : ℝ) :
    multipathChannel β f₀ τ w rVec t =
      ∑ p : Fin P,
        (β p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ p : ℂ)) *
          Complex.exp (Complex.I * (w p : ℂ) * (t : ℂ))) • rVec p := by
  rfl

section ChannelDecomposition
variable {ι : Type*} [Fintype ι]

/-- Full angle-delay channel expansion `∑ n, g n • q n` in an orthonormal basis `q`. -/
noncomputable def fullDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : ι → ℂ) : EuclideanSpace ℂ ι :=
  ∑ n : ι, g n • q n

theorem fullDftChannel_def (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (g : ι → ℂ) :
    fullDftChannel q g = ∑ n : ι, g n • q n := by
  rfl

/-- Support-truncated angle-delay channel `∑ n ∈ S, g n • q n` over a selected bin set `S`. -/
noncomputable def truncatedDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) : EuclideanSpace ℂ ι :=
  ∑ n ∈ S, g n • q n

theorem truncatedDftChannel_def (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) :
    truncatedDftChannel q S g = ∑ n ∈ S, g n • q n := by
  rfl

/-- Residual angle-delay channel error `fullDftChannel q g - truncatedDftChannel q S g`. -/
noncomputable def residualDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) : EuclideanSpace ℂ ι :=
  fullDftChannel q g - truncatedDftChannel q S g

theorem residualDftChannel_def (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) :
    residualDftChannel q S g = fullDftChannel q g - truncatedDftChannel q S g := by
  rfl

/-- Additive decomposition of the full channel into truncated estimate plus residual error. -/
theorem fullDftChannel_eq_truncated_add_residual (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) :
    fullDftChannel q g = truncatedDftChannel q S g + residualDftChannel q S g := by
  simp [residualDftChannel]

@[simp]
theorem truncatedDftChannel_univ (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (g : ι → ℂ) :
    truncatedDftChannel q Finset.univ g = fullDftChannel q g := by
  rfl

@[simp]
theorem truncatedDftChannel_empty (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (g : ι → ℂ) :
    truncatedDftChannel q ∅ g = 0 := by
  simp [truncatedDftChannel]

/-- Explicit complement-sum representation `∑ n ∈ Sᶜ, g n • q n` of the residual channel error. -/
theorem residualDftChannel_eq_sum_compl [DecidableEq ι]
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Finset ι) (g : ι → ℂ) :
    residualDftChannel q S g = ∑ n ∈ Sᶜ, g n • q n := by
  rw [residualDftChannel_def, fullDftChannel_def, truncatedDftChannel_def,
    ← Finset.sum_sdiff (Finset.subset_univ S)]
  simp [Finset.compl_eq_univ_sdiff]

@[simp]
theorem repr_fullDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (g : ι → ℂ) (n : ι) :
    (q.repr (fullDftChannel q g)).ofLp n = g n := by
  classical
  rw [q.repr_apply_apply, fullDftChannel_def, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp q.orthonormal]
  simp

@[simp]
theorem repr_truncatedDftChannel [DecidableEq ι] (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) (n : ι) :
    (q.repr (truncatedDftChannel q S g)).ofLp n = if n ∈ S then g n else 0 := by
  rw [q.repr_apply_apply, truncatedDftChannel_def, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp q.orthonormal, mul_ite, mul_one, mul_zero]
  simp

/-- Inner product of two support-truncated channels equals the inner product restricted to the
support intersection `S₁ ∩ S₂`. -/
theorem inner_truncatedDftChannel [DecidableEq ι] (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S₁ S₂ : Finset ι) (g₁ g₂ : ι → ℂ) :
    ⟪truncatedDftChannel q S₁ g₁, truncatedDftChannel q S₂ g₂⟫_ℂ =
      ∑ n ∈ S₁ ∩ S₂, star (g₁ n) * g₂ n := by
  rw [← q.repr.inner_map_map, PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ (S₁ ∩ S₂))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Finset.mem_inter.mp hn with ⟨h1, h2⟩
    simp [repr_truncatedDftChannel, RCLike.inner_apply, h1, h2, mul_comm]
  · intro n _ hn
    simp only [repr_truncatedDftChannel, RCLike.inner_apply, Finset.mem_inter, not_and] at hn ⊢
    split_ifs <;> simp_all

/-- Orthogonality between the truncated channel estimate on `S` and its residual error off `S`. -/
theorem inner_truncatedDftChannel_residualDftChannel
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Finset ι) (g : ι → ℂ) :
    ⟪truncatedDftChannel q S g, residualDftChannel q S g⟫_ℂ = 0 := by
  classical
  have hinter : S ∩ Sᶜ = ∅ := by ext x; simp
  rw [residualDftChannel_eq_sum_compl, ← truncatedDftChannel_def, inner_truncatedDftChannel,
    hinter, Finset.sum_empty]

/-- Parseval identity for the full angle-delay channel expansion. -/
theorem norm_sq_fullDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (g : ι → ℂ) :
    ‖fullDftChannel q g‖ ^ 2 = ∑ n : ι, ‖g n‖ ^ 2 := by
  rw [← q.repr.norm_map, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [repr_fullDftChannel]

/-- Parseval identity for the support-truncated angle-delay channel. -/
theorem norm_sq_truncatedDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) :
    ‖truncatedDftChannel q S g‖ ^ 2 = ∑ n ∈ S, ‖g n‖ ^ 2 := by
  classical
  have hsub : ∀ n ∈ Finset.univ, n ∉ S → ‖(q.repr (truncatedDftChannel q S g)).ofLp n‖ ^ 2 = 0 :=
    fun n _ hn ↦ by simp [repr_truncatedDftChannel, hn]
  rw [← q.repr.norm_map, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ S) hsub]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [repr_truncatedDftChannel, hn]

/-- Parseval identity for the residual angle-delay channel error. -/
theorem norm_sq_residualDftChannel (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (g : ι → ℂ) :
    ‖residualDftChannel q S g‖ ^ 2 = (∑ n : ι, ‖g n‖ ^ 2) - ∑ n ∈ S, ‖g n‖ ^ 2 := by
  have horth := inner_truncatedDftChannel_residualDftChannel q S g
  have hpyth : ‖fullDftChannel q g‖ ^ 2 =
      ‖truncatedDftChannel q S g‖ ^ 2 + ‖residualDftChannel q S g‖ ^ 2 := by
    rw [fullDftChannel_eq_truncated_add_residual q S g,
      norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  rw [norm_sq_fullDftChannel, norm_sq_truncatedDftChannel] at hpyth
  linarith

/-- Complement-sum Parseval identity for the residual angle-delay channel error. -/
theorem norm_sq_residualDftChannel_compl [DecidableEq ι]
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Finset ι) (g : ι → ℂ) :
    ‖residualDftChannel q S g‖ ^ 2 = ∑ n ∈ Sᶜ, ‖g n‖ ^ 2 := by
  rw [residualDftChannel_eq_sum_compl, ← truncatedDftChannel_def, norm_sq_truncatedDftChannel]

/-- Orthonormal basis expansion of any channel vector `h : EuclideanSpace ℂ ι` in `q`. -/
theorem fullDftChannel_repr (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (h : EuclideanSpace ℂ ι) :
    fullDftChannel q (fun n ↦ ⟪q n, h⟫_ℂ) = h := by
  simpa [fullDftChannel_def, q.repr_apply_apply] using q.sum_repr h

/-- Expansion of the `P`-path wideband channel in any orthonormal angle-delay basis `q`,
expressing each bin coefficient `g_n(t)` as the inner product of `q n` with the weighted sum of
path signatures. -/
theorem multipathChannel_eq_fullDftChannel {P : ℕ}
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (β : Fin P → ℂ) (f₀ : ℝ)
    (τ w : Fin P → ℝ) (rVec : Fin P → EuclideanSpace ℂ ι) (t : ℝ) :
    multipathChannel β f₀ τ w rVec t =
      fullDftChannel q (fun n ↦ ∑ p : Fin P,
        β p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ p : ℂ)) *
          Complex.exp (Complex.I * (w p : ℂ) * (t : ℂ)) * ⟪q n, rVec p⟫_ℂ) := by
  set c : Fin P → ℂ := fun p ↦
    β p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ p : ℂ)) *
      Complex.exp (Complex.I * (w p : ℂ) * (t : ℂ))
  calc multipathChannel β f₀ τ w rVec t
    _ = ∑ p : Fin P, c p • fullDftChannel q (fun n ↦ ⟪q n, rVec p⟫_ℂ) := by
        simp only [multipathChannel_def, c, fullDftChannel_repr]
    _ = ∑ p : Fin P, ∑ n : ι, (c p * ⟪q n, rVec p⟫_ℂ) • q n := by
        simp_rw [fullDftChannel_def, Finset.smul_sum, smul_smul]
    _ = fullDftChannel q (fun n ↦ ∑ p : Fin P, c p * ⟪q n, rVec p⟫_ℂ) := by
        rw [Finset.sum_comm, fullDftChannel_def]
        simp_rw [Finset.sum_smul]

end ChannelDecomposition

/-! ### Section 4: JADD Minimum-Cardinality Support Selection and FDD Partial Reciprocity -/

/-- Multi-Doppler complex amplitude `∑ m, a n m * exp(i * w n m * t)` on angle-delay bin `n`. -/
noncomputable def dopplerAmplitude {ι : Type*} {M : ℕ} (a : ι → Fin M → ℂ) (w : ι → Fin M → ℝ)
    (t : ℝ) (n : ι) : ℂ :=
  ∑ m : Fin M, a n m * Complex.exp (Complex.I * (w n m : ℂ) * (t : ℂ))

theorem dopplerAmplitude_def {ι : Type*} {M : ℕ} (a : ι → Fin M → ℂ) (w : ι → Fin M → ℝ)
    (t : ℝ) (n : ι) :
    dopplerAmplitude a w t n =
      ∑ m : Fin M, a n m * Complex.exp (Complex.I * (w n m : ℂ) * (t : ℂ)) := by
  rfl

@[simp]
theorem dopplerAmplitude_apply {ι : Type*} {M : ℕ} (a : ι → Fin M → ℂ) (w : ι → Fin M → ℝ)
    (t : ℝ) (n : ι) :
    dopplerAmplitude a w t n =
      ∑ m : Fin M, a n m * Complex.exp (Complex.I * (w n m : ℂ) * (t : ℂ)) := by
  rfl

/-- Feedback compression ratio `κ = (N_s * M) / (N_f * N_t)` between reduced and full feedback
dimensions. -/
noncomputable def feedbackCompressionRatio (N_s M N_f N_t : ℕ) : ℝ :=
  ((N_s * M : ℕ) : ℝ) / ((N_f * N_t : ℕ) : ℝ)

theorem feedbackCompressionRatio_def (N_s M N_f N_t : ℕ) :
    feedbackCompressionRatio N_s M N_f N_t = ((N_s * M : ℕ) : ℝ) / ((N_f * N_t : ℕ) : ℝ) := by
  rfl

/-- In the asymptotic single-Doppler regime `M = 1`, the squared modulus of the complex amplitude
on each angle-delay bin `n` is time-invariant: `‖g(t, n)‖^2 = ‖a(n, 0)‖^2`. -/
theorem norm_sq_dopplerAmplitude_one {ι : Type*} (a : ι → Fin 1 → ℂ) (w : ι → Fin 1 → ℝ)
    (t : ℝ) (n : ι) :
    ‖dopplerAmplitude a w t n‖ ^ 2 = ‖a n 0‖ ^ 2 := by
  rw [dopplerAmplitude_apply, Fin.sum_univ_one, norm_mul,
    show Complex.I * (w n 0 : ℂ) * (t : ℂ) = Complex.I * ((w n 0 * t : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_real, mul_one]

/-- FDD channel partial reciprocity in the single-Doppler (`M = 1`) regime: equal uplink and
downlink path modulus `‖a_u n 0‖ = ‖a_d n 0‖` and carrier-proportional Doppler frequencies
`w_u n 0 * f_d = w_d n 0 * f_u` across shared angle-delay bins. -/
def HasPartialReciprocity {ι : Type*} (a_u a_d : ι → Fin 1 → ℂ) (w_u w_d : ι → Fin 1 → ℝ)
    (f_u f_d : ℝ) : Prop :=
  (∀ n : ι, ‖a_u n 0‖ = ‖a_d n 0‖) ∧ ∀ n : ι, w_u n 0 * f_d = w_d n 0 * f_u

@[simp]
theorem hasPartialReciprocity_iff {ι : Type*} (a_u a_d : ι → Fin 1 → ℂ) (w_u w_d : ι → Fin 1 → ℝ)
    (f_u f_d : ℝ) :
    HasPartialReciprocity a_u a_d w_u w_d f_u f_d ↔
      (∀ n : ι, ‖a_u n 0‖ = ‖a_d n 0‖) ∧ ∀ n : ι, w_u n 0 * f_d = w_d n 0 * f_u :=
  Iff.rfl

/-- Under FDD partial reciprocity and nonzero UL carrier frequency `f_u ≠ 0`, the downlink Doppler
angular frequency scales by the carrier ratio `f_d / f_u`. -/
theorem dlDoppler_eq_of_hasPartialReciprocity {ι : Type*} {a_u a_d : ι → Fin 1 → ℂ}
    {w_u w_d : ι → Fin 1 → ℝ} {f_u f_d : ℝ}
    (hrec : HasPartialReciprocity a_u a_d w_u w_d f_u f_d) (hf_u : f_u ≠ 0) (n : ι) :
    w_d n 0 = (f_d / f_u) * w_u n 0 := by
  calc w_d n 0 = (w_d n 0 * f_u) / f_u := (mul_div_cancel_right₀ _ hf_u).symm
    _ = (w_u n 0 * f_d) / f_u := by rw [← hrec.2 n]
    _ = (f_d / f_u) * w_u n 0 := by ring

section JaddSelection
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Predicted downlink channel vector at CSI delay `T_d` over selected support `S`. -/
noncomputable def predictedDlChannel {M : ℕ} (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (a : ι → Fin M → ℂ) (w : ι → Fin M → ℝ) (t T_d : ℝ) : EuclideanSpace ℂ ι :=
  truncatedDftChannel q S (dopplerAmplitude a w (t + T_d))

theorem predictedDlChannel_def {M : ℕ} (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (S : Finset ι) (a : ι → Fin M → ℂ) (w : ι → Fin M → ℝ) (t T_d : ℝ) :
    predictedDlChannel q S a w t T_d =
      truncatedDftChannel q S (dopplerAmplitude a w (t + T_d)) := by
  rfl

/-- Angle-delay support `S` retains at least fraction `η` of expected full-channel power
under `μ`. -/
def IsJaddPowerRetaining (μ : Measure Ω) (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : Ω → ι → ℂ) (η : ℝ) (S : Finset ι) : Prop :=
  η * (∫ ω, ‖fullDftChannel q (g ω)‖ ^ 2 ∂μ) ≤ ∫ ω, ‖truncatedDftChannel q S (g ω)‖ ^ 2 ∂μ

@[simp]
theorem isJaddPowerRetaining_iff (μ : Measure Ω) (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : Ω → ι → ℂ) (η : ℝ) (S : Finset ι) :
    IsJaddPowerRetaining μ q g η S ↔
      η * (∫ ω, ‖fullDftChannel q (g ω)‖ ^ 2 ∂μ) ≤ ∫ ω, ‖truncatedDftChannel q S (g ω)‖ ^ 2 ∂μ :=
  Iff.rfl

/-- Minimum-cardinality JADD angle-delay index selection: `S` retains fraction `η` of expected
channel power and has minimum cardinality among all subsets with that property. -/
def IsJaddOptimalSupport (μ : Measure Ω) (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : Ω → ι → ℂ) (η : ℝ) (S : Finset ι) : Prop :=
  IsJaddPowerRetaining μ q g η S ∧
    ∀ T : Finset ι, IsJaddPowerRetaining μ q g η T → S.card ≤ T.card

@[simp]
theorem isJaddOptimalSupport_iff (μ : Measure Ω) (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : Ω → ι → ℂ) (η : ℝ) (S : Finset ι) :
    IsJaddOptimalSupport μ q g η S ↔
      IsJaddPowerRetaining μ q g η S ∧
        ∀ T : Finset ι, IsJaddPowerRetaining μ q g η T → S.card ≤ T.card :=
  Iff.rfl

/-- For every power threshold `η ≤ 1`, a minimum-cardinality JADD support exists. -/
theorem exists_isJaddOptimalSupport (μ : Measure Ω) (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (g : Ω → ι → ℂ) {η : ℝ} (hη : η ≤ 1) :
    ∃ S : Finset ι, IsJaddOptimalSupport μ q g η S := by
  classical
  have huniv : IsJaddPowerRetaining μ q g η Finset.univ := by
    rw [isJaddPowerRetaining_iff]
    simp_rw [truncatedDftChannel_univ]
    have hnn : 0 ≤ ∫ ω, ‖fullDftChannel q (g ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset ι, S.card = k ∧ IsJaddPowerRetaining μ q g η S
  have hP : ∃ k, P k := ⟨Finset.univ.card, Finset.univ, rfl, huniv⟩
  obtain ⟨S, hScard, hSret⟩ := Nat.find_spec hP
  exact ⟨S, hSret, fun T hT ↦ hScard ▸ Nat.find_min' hP ⟨T, rfl, hT⟩⟩

private lemma integrable_sum_finset {α : Type*} (μ : Measure Ω) (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ a ∈ s, Integrable (f a) μ) : Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Expected residual channel power under JADD power retention is bounded by `(1 - η)` times
expected full-channel power. -/
theorem integral_norm_sq_residual_le_of_isJaddPowerRetaining (μ : Measure Ω)
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) {g : Ω → ι → ℂ} {η : ℝ} {S : Finset ι}
    (hint : ∀ n : ι, Integrable (fun ω ↦ ‖g ω n‖ ^ 2) μ)
    (hret : IsJaddPowerRetaining μ q g η S) :
    ∫ ω, ‖residualDftChannel q S (g ω)‖ ^ 2 ∂μ ≤
      (1 - η) * ∫ ω, ‖fullDftChannel q (g ω)‖ ^ 2 ∂μ := by
  have hint_full : Integrable (fun ω ↦ ‖fullDftChannel q (g ω)‖ ^ 2) μ := by
    simp_rw [norm_sq_fullDftChannel]
    exact integrable_sum_finset μ Finset.univ fun n _ ↦ hint n
  have hint_trunc : Integrable (fun ω ↦ ‖truncatedDftChannel q S (g ω)‖ ^ 2) μ := by
    simp_rw [norm_sq_truncatedDftChannel]
    exact integrable_sum_finset μ S fun n _ ↦ hint n
  have hres_eq : (fun ω ↦ ‖residualDftChannel q S (g ω)‖ ^ 2) =
      fun ω ↦ ‖fullDftChannel q (g ω)‖ ^ 2 - ‖truncatedDftChannel q S (g ω)‖ ^ 2 := by
    ext ω; rw [norm_sq_residualDftChannel, norm_sq_fullDftChannel, norm_sq_truncatedDftChannel]
  rw [hres_eq, integral_sub hint_full hint_trunc, isJaddPowerRetaining_iff] at *
  linarith

/-- Under `M = 1` and FDD partial reciprocity, UL JADD power retention under any nonzero finite
measure `μ` implies the deterministic DL residual power bound `(1 - η) * ‖h_d(t)‖^2` at every
instant `t : ℝ`. -/
theorem norm_sq_dl_residual_le_of_partialReciprocity (μ : Measure Ω) [IsFiniteMeasure μ]
    [NeZero μ] (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    {a_u a_d : ι → Fin 1 → ℂ} {w_u w_d : ι → Fin 1 → ℝ} {f_u f_d : ℝ}
    {tSample : Ω → ℝ} {η : ℝ} {S : Finset ι}
    (hrec : HasPartialReciprocity a_u a_d w_u w_d f_u f_d)
    (hret : IsJaddPowerRetaining μ q (fun ω ↦ dopplerAmplitude a_u w_u (tSample ω)) η S)
    (t : ℝ) :
    ‖residualDftChannel q S (dopplerAmplitude a_d w_d t)‖ ^ 2 ≤
      (1 - η) * ‖fullDftChannel q (dopplerAmplitude a_d w_d t)‖ ^ 2 := by
  have hpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)
  have hfull_u (ω : Ω) :
      ‖fullDftChannel q (dopplerAmplitude a_u w_u (tSample ω))‖ ^ 2 = ∑ n : ι, ‖a_d n 0‖ ^ 2 := by
    simp only [norm_sq_fullDftChannel, norm_sq_dopplerAmplitude_one, hrec.1]
  have htrunc_u (ω : Ω) :
      ‖truncatedDftChannel q S (dopplerAmplitude a_u w_u (tSample ω))‖ ^ 2 =
        ∑ n ∈ S, ‖a_d n 0‖ ^ 2 := by
    simp only [norm_sq_truncatedDftChannel, norm_sq_dopplerAmplitude_one, hrec.1]
  rw [isJaddPowerRetaining_iff] at hret
  simp_rw [hfull_u, htrunc_u, integral_const, smul_eq_mul] at hret
  have hsum_le : η * (∑ n : ι, ‖a_d n 0‖ ^ 2) ≤ ∑ n ∈ S, ‖a_d n 0‖ ^ 2 := by nlinarith
  rw [norm_sq_residualDftChannel, norm_sq_fullDftChannel]
  simp_rw [norm_sq_dopplerAmplitude_one]
  linarith

/-- Under `M = 1` and FDD partial reciprocity, the squared error between the delayed DL channel
prediction `predictedDlChannel q S a_d w_d t T_d` and the true DL channel at `t + T_d` is bounded
by `(1 - η) * ‖h_d(t + T_d)‖^2`. -/
theorem norm_sq_predictedDlChannel_sub_full_le_of_partialReciprocity (μ : Measure Ω)
    [IsFiniteMeasure μ] [NeZero μ] (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    {a_u a_d : ι → Fin 1 → ℂ} {w_u w_d : ι → Fin 1 → ℝ} {f_u f_d : ℝ}
    {tSample : Ω → ℝ} {η : ℝ} {S : Finset ι}
    (hrec : HasPartialReciprocity a_u a_d w_u w_d f_u f_d)
    (hret : IsJaddPowerRetaining μ q (fun ω ↦ dopplerAmplitude a_u w_u (tSample ω)) η S)
    (t T_d : ℝ) :
    ‖predictedDlChannel q S a_d w_d t T_d -
        fullDftChannel q (dopplerAmplitude a_d w_d (t + T_d))‖ ^ 2 ≤
      (1 - η) * ‖fullDftChannel q (dopplerAmplitude a_d w_d (t + T_d))‖ ^ 2 := by
  rw [norm_sub_rev]; exact norm_sq_dl_residual_le_of_partialReciprocity μ q hrec hret (t + T_d)

end JaddSelection

end Papers.arxiv_2410_04475
