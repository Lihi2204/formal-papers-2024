module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.MeritCalculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Merit Function Regularity, Alignment, and Landing Field Bounds (`arXiv:2405.11590v1`)

This module proves the smoothness of the smooth Fletcher-type merit function
$\mathcal{L}(x) = f(x) + h(x) + \gamma p(x)$ (`prop_L`), the descent-alignment inequality
between $\Lambda(x)$ and $\nabla\mathcal{L}(x)$, Stiefel-projection orthogonality
(`lemma:orthogonal`), the gradient ratio bounds (`lemma:aux`, `lem:L of gradf`, `lem:bound_C`),
and constant positivity and scaling bounds from Section 3.3 and the Appendix of
`arXiv:2405.11590v1`.

## Main declarations

* Merit function smoothness and alignment:
  `auxSmoothConst_isSmoothOnWith`, `meritSmoothConst_le`, `meritFunc_isSmoothOnWith`,
  `meritFunc_isSmoothOnWith_combinedLip`, `meritRho_mul_norm_landingField_sq_le_inner`.
* Stiefel projection orthogonality and gradient-ratio bounds:
  `inner_gradient_meritFunc_projStiefel_eq_zero`,
  `norm_gradient_meritFunc_le_two_mul_landingField_on_stiefel`,
  `norm_relGrad_sub_projStiefel_le`, `norm_gradient_meritFunc_le_meritGradRatio`.
* Positivity and scaling bounds:
  `gradLipBound_pos`, `combinedLip_pos`, `gammaLowerBound_pos`, `gamma_pos`, `meritRho_pos`,
  `two_lt_meritGradRatio`, `plMeritFactor_pos`, `plMeritFactor_le_mu`,
  `two_mul_lam_le_landingLipConst`, `two_mul_lam_le_combinedLip_of_pos_rank`,
  `plMeritFactor_mul_meritRho_sq_le_combinedLip`,
  `two_mul_gamma_sub_le_meritSmoothConst`, `gamma_le_four_mul_combinedLip_of_pos_rank`.

## Source correspondence

* Merit function properties (`root.tex:352-364`):
  `auxSmoothConst_isSmoothOnWith`, `meritSmoothConst_le`, `meritFunc_isSmoothOnWith`,
  `meritRho_mul_norm_landingField_sq_le_inner`.
* Normal orthogonality at projected Stiefel point (`appendix.tex:25-30`):
  `inner_gradient_meritFunc_projStiefel_eq_zero`.
* Merit gradient vs. landing field on Stiefel (`appendix.tex:51-56`):
  `norm_gradient_meritFunc_le_two_mul_landingField_on_stiefel`.
* Relative gradient deviation from Stiefel projection (`appendix.tex:92-97`):
  `norm_relGrad_sub_projStiefel_le`.
* Global merit gradient vs. landing field ratio (`appendix.tex:195-197`):
  `norm_gradient_meritFunc_le_meritGradRatio`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for the locally Lipschitz Hessian
condition (`HasLocallyLipschitzHessian`) required for `prop_L` item 1 (`meritFunc_isSmoothOnWith`,
`meritSmoothConst_le`) and `lem:bound_C`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Local Frobenius Inner-Product & Smoothness Helpers -/

private lemma frob_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private lemma frob_inner_mul_left {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [frob_inner_eq_trace, frob_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frob_inner_mul_right {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  rw [frob_inner_eq_trace, frob_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm Bᵀ (Aᵀ * C), Matrix.mul_assoc]

private lemma frob_inner_skew_symm {n : Type*} [Fintype n] {K S : Matrix n n ℝ}
    (hK : Kᵀ = -K) (hS : S.IsSymm) : ⟪K, S⟫_ℝ = 0 := by
  rw [← (Matrix.skewPart_eq_self_iff K).mpr hK, ← (Matrix.symPart_eq_self_iff S).mpr hS,
    real_inner_comm, Matrix.frobenius_inner_symPart_skewPart]

private lemma inner_skew_mul_mul_symm_eq_zero {d r : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (hK : Kᵀ = -K) (hS : S.IsSymm) : ⟪K * x, x * S⟫_ℝ = 0 := by
  rw [real_inner_comm, frob_inner_mul_left, real_inner_comm]
  have hskew : (xᵀ * (K * x))ᵀ = -(xᵀ * (K * x)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact frob_inner_skew_symm hskew hS

private lemma frob_inner_symPart_of_isSymm {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : ⟪M.symPart, S⟫_ℝ = ⟪M, S⟫_ℝ := by
  conv_rhs => rw [← Matrix.symPart_add_skewPart M]
  rw [inner_add_left, frob_inner_skew_symm (Matrix.transpose_skewPart M) hS, add_zero]

private lemma frob_norm_symPart_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M.symPart‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_symPart_add_skewPart M]
  linarith [sq_nonneg ‖M.skewPart‖]

private lemma frob_norm_skewPart_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M.skewPart‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_symPart_add_skewPart M]
  linarith [sq_nonneg ‖M.symPart‖]

private lemma frob_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma hasGradientAt_of_hasLipschitzGrad {d r : ℕ} {L : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : TauCeti.HasLipschitzGrad L g (gradient g))
    (x : Matrix (Fin d) (Fin r) ℝ) : HasGradientAt g (gradient g x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hL1 : 0 < L + 1 := by linarith [hg.nonneg]
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hL1)] with y hy
  have hxy : ‖y - x‖ < c / (L + 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hL2 : L / 2 * ‖y - x‖ ≤ c := by
    have h1 : (L + 1) * ‖y - x‖ ≤ c :=
      (mul_le_mul_of_nonneg_left hxy.le hL1.le).trans_eq (mul_div_cancel₀ c hL1.ne')
    linarith [hg.nonneg, norm_nonneg (y - x)]
  rw [Real.norm_eq_abs]
  calc |g y - g x - ⟪gradient g x, y - x⟫_ℝ|
      ≤ L / 2 * ‖y - x‖ ^ 2 := hg.abs_sub_sub_inner_le x y
    _ = (L / 2 * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hL2 (norm_nonneg (y - x))

private lemma apply_le_of_hasGradientAt_lipOn_convex {d r : ℕ} {K : ℝ}
    {C : Set (Matrix (Fin d) (Fin r) ℝ)} (hC : Convex ℝ C)
    {φ : Matrix (Fin d) (Fin r) ℝ → ℝ} {gradφ : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ K * ‖x - y‖)
    {x y : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    φ y ≤ φ x + ⟪gradφ x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := φ ∘ γ
  let B : ℝ → ℝ := fun t ↦ φ x + t * ⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → γ t ∈ C := fun t ht ↦ by
    have heq : γ t = (1 - t) • x + t • y := by
      ext i j; simp only [γ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ⟪gradφ (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hgrad_o := Asymptotics.isLittleO_iff.mp
      (hasGradientAt_iff_isLittleO_nhds_zero.mp (hgrad (γ t) (hseg ht)))
      (div_pos hc (by positivity : 0 < ‖y - x‖ + 1))
    rw [Metric.eventually_nhds_iff] at hgrad_o ⊢
    obtain ⟨δ, hδ, hδ_ball⟩ := hgrad_o
    refine ⟨δ / (‖y - x‖ + 1), div_pos hδ (by positivity), fun h hh ↦ ?_⟩
    have hv_ball : h • (y - x) ∈ Metric.ball (0 : Matrix (Fin d) (Fin r) ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hh' : |h| < δ / (‖y - x‖ + 1) := by simpa [Real.dist_eq] using hh
      calc |h| * ‖y - x‖
          ≤ δ / (‖y - x‖ + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right hh'.le (norm_nonneg _)
        _ < δ / (‖y - x‖ + 1) * (‖y - x‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hδ (by positivity))
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hpt := hδ_ball hv_ball
    have hγ_add : γ (t + h) = γ t + h • (y - x) := by
      ext i j; simp only [γ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hψ_diff : ψ (t + h) - ψ t - h • ⟪gradφ (γ t), y - x⟫_ℝ =
        φ (γ t + h • (y - x)) - φ (γ t) - ⟪gradφ (γ t), h • (y - x)⟫_ℝ := by
      simp only [ψ, Function.comp_apply, hγ_add, frob_inner_smul_right, smul_eq_mul]
    rw [hψ_diff]
    have hle1 : ‖φ (γ t + h • (y - x)) - φ (γ t) - ⟪gradφ (γ t), h • (y - x)⟫_ℝ‖ ≤
        c / (‖y - x‖ + 1) * ‖h • (y - x)‖ := by simpa using hpt
    rw [norm_smul, Real.norm_eq_abs] at hle1
    have hle2 : c / (‖y - x‖ + 1) * (|h| * ‖y - x‖) ≤ c * ‖h‖ := by
      rw [Real.norm_eq_abs]
      have hfrac : ‖y - x‖ / (‖y - x‖ + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc c / (‖y - x‖ + 1) * (|h| * ‖y - x‖)
          = c * |h| * (‖y - x‖ / (‖y - x‖ + 1)) := by ring
        _ ≤ c * |h| * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = c * |h| := mul_one _
    exact hle1.trans hle2
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradφ x, y - x⟫_ℝ; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (K * ‖y - x‖ ^ 2)
    rw [show K * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = K * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (φ x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradφ (γ t), y - x⟫_ℝ ≤ ⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (gradφ (γ t) - gradφ x) (y - x)
    rw [inner_sub_left] at hcs
    have hlt := hlip _ (hseg (Ico_subset_Icc_self ht)) _ hx
    have hsub : γ t - x = t • (y - x) := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlt
    nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg (y - x))]
  have hψ0 : ψ 0 = B 0 := by simp [ψ, γ, B]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hψ0.le
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hψ1 : ψ 1 = φ y := by simp [ψ, γ]
  have hB1 : B 1 = φ x + ⟪gradφ x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  linarith

private lemma abs_sub_sub_inner_le_of_hasGradientAt_lipOn_convex {d r : ℕ} {K : ℝ}
    {C : Set (Matrix (Fin d) (Fin r) ℝ)} (hC : Convex ℝ C)
    {φ : Matrix (Fin d) (Fin r) ℝ → ℝ} {gradφ : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ K * ‖x - y‖)
    {x y : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    |φ y - φ x - ⟪gradφ x, y - x⟫_ℝ| ≤ K / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have hneg := apply_le_of_hasGradientAt_lipOn_convex (K := K) hC
      (fun z hz ↦ hasGradientAt_const_smul (-1 : ℝ) (hgrad z hz))
      (fun u hu v hv ↦ by
        rw [← smul_sub, norm_smul, norm_neg, norm_one, one_mul]
        exact hlip u hu v hv)
      hx hy
    simp only [neg_one_mul, neg_one_smul, inner_neg_left] at hneg
    linarith
  · linarith [apply_le_of_hasGradientAt_lipOn_convex hC hgrad hlip hx hy]

/-! ### 2. Merit Function Smoothness and Landing Alignment -/

/-- Under `HasSmoothLocalObjectives L G ε f` and `HasLocallyLipschitzHessian (globalObj f)`,
$g + h$ is `auxSmoothConst ε (globalObj f)`-smooth on `safetyRegion d r ε`. -/
theorem auxSmoothConst_isSmoothOnWith {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f)) :
    IsSmoothOnWith (auxSmoothConst ε (globalObj f)) (safetyRegion d r ε)
      (fun x ↦ globalObj f x + meritAux (globalObj f) x) := by
  rw [auxSmoothConst_def]
  apply isSmoothOnWith_sInf
  set g := globalObj f
  have hg_lip : TauCeti.HasLipschitzGrad L g (gradient g) := globalObj_hasLipschitzGrad hsm
  obtain ⟨hL, _, _, hg_c2, _⟩ := (hasSmoothLocalObjectives_def L G ε f).mp hsm
  set R : ℝ := Real.sqrt (r * (1 + max ε 0))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨-, -, hhess_lip⟩ := (hasLocallyLipschitzHessian_def (globalObj f)).mp hhess
  obtain ⟨M, hM0, hM⟩ := hhess_lip R
  set B : Set (Matrix (Fin d) (Fin r) ℝ) := Metric.closedBall 0 R
  set BG : ℝ := ‖gradient g 0‖ + L * R
  set BΔ : ℝ := R ^ 2 + ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖
  set BP : ℝ := R * BΔ
  set K₀ : ℝ := L + (1 / 2 : ℝ) * (M * BP + L * (BΔ + 2 * R ^ 2)) +
    (1 / 2 : ℝ) * (L * BΔ + 2 * BG * R) + R * BG + R * (BG + R * L)
  have hBG0 : 0 ≤ BG := by positivity
  have hBΔ0 : 0 ≤ BΔ := by positivity
  set φ : Matrix (Fin d) (Fin r) ℝ → ℝ := fun x ↦ g x + meritAux g x
  have hφ_grad : ∀ x, HasGradientAt φ (gradient g x + gradient (meritAux g) x) x := fun x ↦ by
    have h1 := hasGradientAt_of_hasLipschitzGrad hg_lip x
    have h2 := hasGradientAt_meritAux hg_c2 x
    rw [← gradient_meritAux hg_c2 x] at h2
    exact hasGradientAt_add h1 h2
  have hφ_grad_at : ∀ x, HasGradientAt φ (gradient φ x) x := fun x ↦ by
    have h := hφ_grad x
    rwa [← h.gradient] at h
  have hφ_lip_B : ∀ x ∈ B, ∀ y ∈ B, ‖gradient φ x - gradient φ y‖ ≤ K₀ * ‖x - y‖ := by
    intro x hx y hy
    rw [(hφ_grad x).gradient, (hφ_grad y).gradient]
    have hxR : ‖x‖ ≤ R := by simpa [B] using hx
    have hyR : ‖y‖ ≤ R := by simpa [B] using hy
    have hgx : ‖gradient g x‖ ≤ BG := by
      have h1 := hg_lip.lipschitz x 0; simp only [sub_zero] at h1
      have h2 : ‖gradient g x‖ ≤ ‖gradient g 0‖ + ‖gradient g x - gradient g 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (gradient g 0) (gradient g x - gradient g 0)
      linarith [mul_le_mul_of_nonneg_left hxR hL.le]
    have hgy : ‖gradient g y‖ ≤ BG := by
      have h1 := hg_lip.lipschitz y 0; simp only [sub_zero] at h1
      have h2 : ‖gradient g y‖ ≤ ‖gradient g 0‖ + ‖gradient g y - gradient g 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (gradient g 0) (gradient g y - gradient g 0)
      linarith [mul_le_mul_of_nonneg_left hyR hL.le]
    have hΔx : ‖xᵀ * x - 1‖ ≤ BΔ := by
      have hxx : ‖xᵀ * x‖ ≤ R ^ 2 := by
        calc ‖xᵀ * x‖ ≤ ‖x‖ * ‖x‖ :=
              (frob_norm_mul_le xᵀ x).trans_eq (by rw [Matrix.frobenius_norm_transpose])
          _ ≤ R * R := mul_le_mul hxR hxR (norm_nonneg _) hR0
          _ = R ^ 2 := (sq R).symm
      linarith [norm_sub_le (xᵀ * x) (1 : Matrix (Fin r) (Fin r) ℝ)]
    have hpx : ‖quarticPenaltyGrad x‖ ≤ BP := by
      rw [quarticPenaltyGrad_def]
      exact (frob_norm_mul_le x _).trans (mul_le_mul hxR hΔx (norm_nonneg _) hR0)
    have hΔ_diff : ‖(xᵀ * x - 1) - (yᵀ * y - 1)‖ ≤ 2 * R * ‖x - y‖ := by
      have hid : (xᵀ * x - 1) - (yᵀ * y - 1) = xᵀ * (x - y) + (x - y)ᵀ * y := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub]; abel
      have ha : ‖xᵀ * (x - y)‖ ≤ R * ‖x - y‖ :=
        ((frob_norm_mul_le xᵀ (x - y)).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
          (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
      have hb : ‖(x - y)ᵀ * y‖ ≤ R * ‖x - y‖ :=
        ((frob_norm_mul_le (x - y)ᵀ y).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
          ((mul_le_mul_of_nonneg_left hyR (norm_nonneg _)).trans_eq (mul_comm _ _))
      rw [hid]; linarith [norm_add_le (xᵀ * (x - y)) ((x - y)ᵀ * y)]
    have hp_diff : ‖quarticPenaltyGrad x - quarticPenaltyGrad y‖ ≤
        (BΔ + 2 * R ^ 2) * ‖x - y‖ := by
      have hid : quarticPenaltyGrad x - quarticPenaltyGrad y =
          (x - y) * (xᵀ * x - 1) + y * ((xᵀ * x - 1) - (yᵀ * y - 1)) := by
        simp only [quarticPenaltyGrad_def, Matrix.sub_mul, Matrix.mul_sub]; abel
      have ha : ‖(x - y) * (xᵀ * x - 1)‖ ≤ BΔ * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hΔx (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hb : ‖y * ((xᵀ * x - 1) - (yᵀ * y - 1))‖ ≤ 2 * R ^ 2 * ‖x - y‖ :=
        (frob_norm_mul_le y _).trans
          ((mul_le_mul hyR hΔ_diff (norm_nonneg _) hR0).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((x - y) * (xᵀ * x - 1))
        (y * ((xᵀ * x - 1) - (yᵀ * y - 1)))]
    have hterm_hess :
        ‖fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
            fderiv ℝ (gradient g) y (quarticPenaltyGrad y)‖ ≤
          (M * BP + L * (BΔ + 2 * R ^ 2)) * ‖x - y‖ := by
      have hid : fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          fderiv ℝ (gradient g) y (quarticPenaltyGrad y) =
          (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
            fderiv ℝ (gradient g) y (quarticPenaltyGrad x)) +
          fderiv ℝ (gradient g) y (quarticPenaltyGrad x - quarticPenaltyGrad y) := by
        rw [map_sub]; abel
      have ha : ‖fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          fderiv ℝ (gradient g) y (quarticPenaltyGrad x)‖ ≤ M * BP * ‖x - y‖ :=
        (hM x hx y hy (quarticPenaltyGrad x)).trans
          ((mul_le_mul_of_nonneg_left hpx (mul_nonneg hM0 (norm_nonneg _))).trans_eq (by ring))
      have hb : ‖fderiv ℝ (gradient g) y (quarticPenaltyGrad x - quarticPenaltyGrad y)‖ ≤
          L * (BΔ + 2 * R ^ 2) * ‖x - y‖ :=
        (norm_fderiv_gradient_apply_le hg_c2 hg_lip y _).trans
          ((mul_le_mul_of_nonneg_left hp_diff hL.le).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le
        (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          fderiv ℝ (gradient g) y (quarticPenaltyGrad x))
        (fderiv ℝ (gradient g) y (quarticPenaltyGrad x - quarticPenaltyGrad y))]
    have hterm_gΔ :
        ‖gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)‖ ≤
          (L * BΔ + 2 * BG * R) * ‖x - y‖ := by
      have hid : gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1) =
          (gradient g x - gradient g y) * (xᵀ * x - 1) +
            gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      have ha : ‖(gradient g x - gradient g y) * (xᵀ * x - 1)‖ ≤ L * BΔ * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul (hg_lip.lipschitz x y) hΔx (norm_nonneg _)
            (mul_nonneg hL.le (norm_nonneg _))).trans_eq (by ring))
      have hb : ‖gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1))‖ ≤ 2 * BG * R * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul hgy hΔ_diff (norm_nonneg _) hBG0).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((gradient g x - gradient g y) * (xᵀ * x - 1))
        (gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1)))]
    have hterm_sym :
        ‖x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart‖ ≤
          (R * BG + R * (BG + R * L)) * ‖x - y‖ := by
      have hid : x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart =
          (x - y) * (xᵀ * gradient g x).symPart +
            y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart := by
        rw [Matrix.symPart_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      have hSx : ‖(xᵀ * gradient g x).symPart‖ ≤ R * BG :=
        (frob_norm_symPart_le _).trans
          (((frob_norm_mul_le xᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            (mul_le_mul hxR hgx (norm_nonneg _) hR0))
      have hSdiff : ‖(xᵀ * gradient g x - yᵀ * gradient g y).symPart‖ ≤
          (BG + R * L) * ‖x - y‖ := by
        have hid2 : xᵀ * gradient g x - yᵀ * gradient g y =
            (x - y)ᵀ * gradient g x + yᵀ * (gradient g x - gradient g y) := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        have h1 : ‖(x - y)ᵀ * gradient g x‖ ≤ BG * ‖x - y‖ :=
          ((frob_norm_mul_le (x - y)ᵀ _).trans_eq
            (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul_of_nonneg_left hgx (norm_nonneg _)).trans_eq (mul_comm _ _))
        have h2 : ‖yᵀ * (gradient g x - gradient g y)‖ ≤ R * L * ‖x - y‖ :=
          ((frob_norm_mul_le yᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul hyR (hg_lip.lipschitz x y) (norm_nonneg _) hR0).trans_eq (by ring))
        refine (frob_norm_symPart_le _).trans ?_
        rw [hid2]; linarith [norm_add_le ((x - y)ᵀ * gradient g x)
          (yᵀ * (gradient g x - gradient g y))]
      have ha : ‖(x - y) * (xᵀ * gradient g x).symPart‖ ≤ R * BG * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hSx (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hb : ‖y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart‖ ≤
          R * (BG + R * L) * ‖x - y‖ :=
        (frob_norm_mul_le y _).trans
          ((mul_le_mul hyR hSdiff (norm_nonneg _) hR0).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((x - y) * (xᵀ * gradient g x).symPart)
        (y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart)]
    rw [gradient_meritAux hg_c2 x, gradient_meritAux hg_c2 y]
    have hdecomp :
        (gradient g x + (-(1 / 2 : ℝ) • fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) - x * (xᵀ * gradient g x).symPart)) -
        (gradient g y + (-(1 / 2 : ℝ) • fderiv ℝ (gradient g) y (quarticPenaltyGrad y) -
          (1 / 2 : ℝ) • (gradient g y * (yᵀ * y - 1)) - y * (yᵀ * gradient g y).symPart)) =
        (gradient g x - gradient g y) -
          (1 / 2 : ℝ) • (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
            fderiv ℝ (gradient g) y (quarticPenaltyGrad y)) -
          (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)) -
          (x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdecomp]
    have hn1 := norm_sub_le
      ((gradient g x - gradient g y) -
        (1 / 2 : ℝ) • (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          fderiv ℝ (gradient g) y (quarticPenaltyGrad y)) -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)))
      (x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart)
    have hn2 := norm_sub_le
      ((gradient g x - gradient g y) -
        (1 / 2 : ℝ) • (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
          fderiv ℝ (gradient g) y (quarticPenaltyGrad y)))
      ((1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)))
    have hn3 := norm_sub_le (gradient g x - gradient g y)
      ((1 / 2 : ℝ) • (fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
        fderiv ℝ (gradient g) y (quarticPenaltyGrad y)))
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hn2 hn3
    have hg_xy := hg_lip.lipschitz x y
    have hK0 : (L + (1 / 2 : ℝ) * (M * BP + L * (BΔ + 2 * R ^ 2)) +
        (1 / 2 : ℝ) * (L * BΔ + 2 * BG * R) + R * BG + R * (BG + R * L)) * ‖x - y‖ =
        K₀ * ‖x - y‖ := rfl
    linarith
  refine ⟨K₀, ?_⟩
  rw [isSmoothOnWith_def]
  have hsub := safetyRegion_subset_closedBall d r ε
  exact ⟨by positivity, fun x _ ↦ differentiableAt_of_hasGradientAt (hφ_grad x),
    fun x hx y hy ↦ hφ_lip_B x (hsub hx) y (hsub hy),
    fun x hx y hy ↦ abs_sub_sub_inner_le_of_hasGradientAt_lipOn_convex (convex_closedBall 0 R)
      (fun z _ ↦ hφ_grad_at z) hφ_lip_B (hsub hx) (hsub hy)⟩

private lemma meritFunc_isSmoothOnWith_add {n d r : ℕ} {L G ε γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) :
    IsSmoothOnWith (auxSmoothConst ε (globalObj f) + (2 + 3 * ε) * γ)
      (safetyRegion d r ε) (meritFunc γ (globalObj f)) := by
  have haux := (isSmoothOnWith_def _ _ _).mp (auxSmoothConst_isSmoothOnWith hsm hhess)
  have hp := (isSmoothOnWith_def _ _ _).mp
    (quarticPenalty_isSmoothOnWith (d := d) (r := r) hε0 hε1)
  have hg_c2 : ContDiff ℝ 2 (globalObj f) :=
    ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.1
  have hgrad_split : ∀ x, gradient (meritFunc γ (globalObj f)) x =
      gradient (fun y ↦ globalObj f y + meritAux (globalObj f) y) x +
        γ • gradient quarticPenalty x := fun x ↦ by
    have hφ : HasGradientAt (fun y ↦ globalObj f y + meritAux (globalObj f) y)
        (gradient (globalObj f) x + gradient (meritAux (globalObj f)) x) x := by
      have h1 := hasGradientAt_of_hasLipschitzGrad (globalObj_hasLipschitzGrad hsm) x
      have h2 := hasGradientAt_meritAux hg_c2 x
      rw [← gradient_meritAux hg_c2 x] at h2
      exact hasGradientAt_add h1 h2
    rw [hφ.gradient, gradient_quarticPenalty, gradient_meritFunc γ hg_c2 x,
      gradient_meritAux hg_c2 x]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [isSmoothOnWith_def]
  refine ⟨by nlinarith [haux.1, hp.1],
    fun x _ ↦ differentiableAt_of_hasGradientAt (hasGradientAt_meritFunc γ hg_c2 x),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hgrad_split x, hgrad_split y]
    have hsplit :
        (gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x +
          γ • gradient quarticPenalty x) -
        (gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) y +
          γ • gradient quarticPenalty y) =
        (gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x -
          gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) y) +
        γ • (gradient quarticPenalty x - gradient quarticPenalty y) := by
      simp only [smul_sub]; abel
    rw [hsplit]
    have h1 := haux.2.2.1 x hx y hy
    have h2 : ‖γ • (gradient quarticPenalty x - gradient quarticPenalty y)‖ ≤
        (2 + 3 * ε) * γ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (hp.2.2.1 x hx y hy) hγ0).trans_eq (by ring)
    linarith [norm_add_le
      (gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x -
        gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) y)
      (γ • (gradient quarticPenalty x - gradient quarticPenalty y))]
  · rw [meritFunc_def, meritFunc_def, hgrad_split x, inner_add_left, frob_inner_smul_left]
    have hsplit :
        (globalObj f y + meritAux (globalObj f) y + γ * quarticPenalty y) -
          (globalObj f x + meritAux (globalObj f) x + γ * quarticPenalty x) -
          (⟪gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x, y - x⟫_ℝ +
            γ * ⟪gradient quarticPenalty x, y - x⟫_ℝ) =
        ((globalObj f y + meritAux (globalObj f) y) -
          (globalObj f x + meritAux (globalObj f) x) -
          ⟪gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x, y - x⟫_ℝ) +
        γ * (quarticPenalty y - quarticPenalty x - ⟪gradient quarticPenalty x, y - x⟫_ℝ) := by
      ring
    rw [hsplit]
    have h1 := haux.2.2.2 x hx y hy
    have h2 : |γ * (quarticPenalty y - quarticPenalty x -
        ⟪gradient quarticPenalty x, y - x⟫_ℝ)| ≤ (2 + 3 * ε) * γ / 2 * ‖y - x‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (hp.2.2.2 x hx y hy) hγ0).trans_eq (by ring)
    linarith [abs_add_le
      ((globalObj f y + meritAux (globalObj f) y) -
        (globalObj f x + meritAux (globalObj f) x) -
        ⟪gradient (fun z ↦ globalObj f z + meritAux (globalObj f) z) x, y - x⟫_ℝ)
      (γ * (quarticPenalty y - quarticPenalty x - ⟪gradient quarticPenalty x, y - x⟫_ℝ))]

/-- Smoothness modulus upper bound $L_{\mathcal{L}} \le L_{f+h} + (2 + 3\epsilon)\gamma$ on
`safetyRegion d r ε` (`prop_L` item 1, Proposition 3.5, `root.tex:352-356`). -/
theorem meritSmoothConst_le {n d r : ℕ} {L G ε γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) :
    meritSmoothConst γ ε (globalObj f) ≤
      auxSmoothConst ε (globalObj f) + (2 + 3 * ε) * γ := by
  rw [meritSmoothConst_def]
  exact smoothConstOn_le (meritFunc_isSmoothOnWith_add hsm hhess hε0 hε1 hγ0)

/-- The merit function $\mathcal{L}(x)$ is $L_{\mathcal{L}}$-smooth on `safetyRegion d r ε`
(`prop_L` item 1, Proposition 3.5, `root.tex:352-356`). -/
theorem meritFunc_isSmoothOnWith {n d r : ℕ} {L G ε γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) :
    IsSmoothOnWith (meritSmoothConst γ ε (globalObj f)) (safetyRegion d r ε)
      (meritFunc γ (globalObj f)) := by
  rw [meritSmoothConst_def]
  exact isSmoothOnWith_sInf ⟨_, meritFunc_isSmoothOnWith_add hsm hhess hε0 hε1 hγ0⟩

/-- The merit function $\mathcal{L}(x)$ is `combinedLip`-smooth on `safetyRegion d r ε`
(`prop_L` item 1, Proposition 3.5, `root.tex:352-356`). -/
theorem meritFunc_isSmoothOnWith_combinedLip {n d r : ℕ} (lam : ℝ) {L G ε γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) :
    IsSmoothOnWith (combinedLip L γ lam ε f) (safetyRegion d r ε)
      (meritFunc γ (globalObj f)) := by
  exact (meritFunc_isSmoothOnWith hsm hhess hε0 hε1 hγ0).mono
    (meritSmoothConst_le_combinedLip L γ lam ε f)

/-- Landing-merit alignment inequality on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < \frac{3}{4}$):
whenever $\gamma \ge \gamma_{\mathrm{lb}}$,
$\rho \|\Lambda(x)\|_{\mathrm{F}}^2 \le \langle \Lambda(x), \nabla \mathcal{L}(x) \rangle$
(`prop_L` item 2, Proposition 3.5, `root.tex:357-358`). -/
theorem meritRho_mul_norm_landingField_sq_le_inner {n d r : ℕ} {L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε : ε < 3 / 4) (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    meritRho γ lam ε * ‖landingField lam (globalObj f) x‖ ^ 2 ≤
      ⟪landingField lam (globalObj f) x, gradient (meritFunc γ (globalObj f)) x⟫_ℝ := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  have hε1 : ε < 1 := by linarith
  set g := globalObj f
  have hg_lip : TauCeti.HasLipschitzGrad L g (gradient g) := globalObj_hasLipschitzGrad hsm
  obtain ⟨hL, _, _, hg_c2, _⟩ := (hasSmoothLocalObjectives_def L G ε f).mp hsm
  set Gx := gradient g x
  set Sx := (xᵀ * Gx).symPart
  set Kx := (Gx * xᵀ).skewPart
  set Δ : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
  set u := relGrad g x
  set p := quarticPenaltyGrad x
  set hatL := gradLipBound L ε g
  set s := symGradBound ε g
  have hL_le_hatL : L ≤ hatL := le_gradLipBound L ε g
  have hGx_le : ‖Gx‖ ≤ hatL := norm_gradient_le_gradLipBound L hg_lip.continuous_grad hx
  have hSx_le : ‖Sx‖ ≤ s := norm_symPart_mul_gradient_le_symGradBound hg_lip.continuous_grad hx
  have hs0 : 0 ≤ s := symGradBound_nonneg ε g
  have hhatL0 : 0 ≤ hatL := hL.le.trans hL_le_hatL
  have hΔ_sym : Δ.IsSymm := by
    rw [Matrix.IsSymm]; simp [Δ, Matrix.transpose_sub, Matrix.transpose_mul]
  have hu_Gx : ‖u‖ ^ 2 / (1 + ε) ≤ ⟪u, Gx⟫_ℝ := by
    have h1 : ⟪u, Gx⟫_ℝ = ‖Kx‖ ^ 2 := by
      rw [show u = Kx * x from relGrad_def g x, frob_inner_mul_right]
      conv_rhs => rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [← Matrix.symPart_add_skewPart (Gx * xᵀ)]
      rw [inner_add_right, frob_inner_skew_symm (Matrix.transpose_skewPart _)
        (Matrix.isSymm_symPart _), zero_add]
    have h2 : ‖u‖ ^ 2 ≤ (1 + ε) * ‖Kx‖ ^ 2 := by
      have hu_le : ‖u‖ ≤ ‖Kx‖ * Real.sqrt (1 + ε) := by
        simpa only [u, relGrad_def] using (Matrix.frobenius_norm_mul_le_mul_spectralNorm Kx x).trans
          (mul_le_mul_of_nonneg_left (spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hx)
            (norm_nonneg Kx))
      have hsq := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
      linarith
    rw [h1, div_le_iff₀ (by linarith)]
    linarith
  have hu_xSx : ⟪u, x * Sx⟫_ℝ = 0 := by
    dsimp only [u, Kx]
    rw [relGrad_def]
    exact inner_skew_mul_mul_symm_eq_zero _ x Sx (Matrix.transpose_skewPart _)
      (Matrix.isSymm_symPart _)
  have hu_p : ⟪u, p⟫_ℝ = 0 := inner_relGrad_quarticPenaltyGrad_eq_zero g x
  have hu_cross :
      -(1 / 2 : ℝ) * (1 + Real.sqrt (1 + ε)) * hatL * ‖u‖ * ‖Δ‖ ≤
        -(1 / 2 : ℝ) * ⟪u, Gx * Δ⟫_ℝ - (1 / 2 : ℝ) * ⟪u, fderiv ℝ (gradient g) x p⟫_ℝ := by
    have hc1 : |⟪u, Gx * Δ⟫_ℝ| ≤ hatL * ‖u‖ * ‖Δ‖ := by
      have h := (abs_real_inner_le_norm u (Gx * Δ)).trans
        (mul_le_mul_of_nonneg_left (frob_norm_mul_le Gx Δ) (norm_nonneg u))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hGx_le (norm_nonneg u)) (norm_nonneg Δ)
      linarith
    have hc2 : |⟪u, fderiv ℝ (gradient g) x p⟫_ℝ| ≤
        Real.sqrt (1 + ε) * hatL * ‖u‖ * ‖Δ‖ := by
      have hp_le : ‖p‖ ≤ Real.sqrt (1 + ε) * ‖Δ‖ := by
        simpa only [p, quarticPenaltyGrad_def] using
          mul_frobenius_norm_le_sqrt_of_mem_safetyRegion hε1 hx Δ
      have hf_le : ‖fderiv ℝ (gradient g) x p‖ ≤ hatL * (Real.sqrt (1 + ε) * ‖Δ‖) :=
        (norm_fderiv_gradient_apply_le hg_c2 hg_lip x p).trans
          (mul_le_mul hL_le_hatL hp_le (norm_nonneg p) hhatL0)
      have h := (abs_real_inner_le_norm u _).trans
        (mul_le_mul_of_nonneg_left hf_le (norm_nonneg u))
      linarith
    linarith [(abs_le.mp hc1).2, (abs_le.mp hc2).2]
  have hu_total :
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) * ‖Δ‖ ^ 2 ≤
        ⟪u, gradient (meritFunc γ g) x⟫_ℝ := by
    rw [gradient_meritFunc γ hg_c2 x]
    simp only [inner_add_right, inner_sub_right]
    dsimp only [Gx, Sx, Δ, p]
    rw [frob_inner_smul_right, frob_inner_smul_right, frob_inner_smul_right]
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 - hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) * ‖Δ‖ ^ 2 ≤
      ⟪u, Gx⟫_ℝ - ⟪u, x * Sx⟫_ℝ - (1 / 2 : ℝ) * ⟪u, Gx * Δ⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u, fderiv ℝ (gradient g) x p⟫_ℝ + γ * ⟪u, p⟫_ℝ
    rw [hu_xSx, hu_p, sub_zero, mul_zero, add_zero]
    set c : ℝ := (1 / 2 : ℝ) * (1 + Real.sqrt (1 + ε))
    have hc_sq : c ^ 2 ≤ 1 + ε := by
      have hsqrt_le : Real.sqrt (1 + ε) ≤ 1 + ε / 2 := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp ?_
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      have hc_le : c ≤ 1 + ε / 4 := by simp only [c]; linarith
      have hc0 : 0 ≤ c := by positivity
      nlinarith
    set a : ℝ := (1 - ε) / (2 * (1 + ε))
    have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
    have hid_a : 1 / (1 + ε) - a = 1 / 2 := by
      simp only [a]; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    have hyoung : c * hatL * ‖u‖ * ‖Δ‖ ≤
        a * ‖u‖ ^ 2 + hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) * ‖Δ‖ ^ 2 := by
      have hdisc : c ^ 2 * hatL ^ 2 ≤
          4 * a * (hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε))) := by
        have hrhs : 4 * a * (hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε))) = (1 + ε) * hatL ^ 2 := by
          simp only [a]
          field_simp [show 1 + ε ≠ 0 by linarith, show 1 - ε ≠ 0 by linarith]
          ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_right hc_sq (sq_nonneg hatL)
      have hsq_nn : 0 ≤ (2 * a * ‖u‖ - c * hatL * ‖Δ‖) ^ 2 := sq_nonneg _
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hexp : a * ‖u‖ ^ 2 - c * hatL * ‖u‖ * ‖Δ‖ +
          hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) * ‖Δ‖ ^ 2 =
          ((2 * a * ‖u‖ - c * hatL * ‖Δ‖) ^ 2 +
            (4 * a * (hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε))) - c ^ 2 * hatL ^ 2) * ‖Δ‖ ^ 2) /
          (4 * a) := by
        field_simp [ha_ne]; ring
      have hnum_nn : 0 ≤ (2 * a * ‖u‖ - c * hatL * ‖Δ‖) ^ 2 +
          (4 * a * (hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε))) - c ^ 2 * hatL ^ 2) * ‖Δ‖ ^ 2 :=
        add_nonneg hsq_nn (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
      linarith [div_nonneg hnum_nn (by positivity : (0 : ℝ) ≤ 4 * a)]
    have hsplit_u : ‖u‖ ^ 2 / (1 + ε) = (1 / 2 : ℝ) * ‖u‖ ^ 2 + a * ‖u‖ ^ 2 := by
      have hid2 : 1 / (1 + ε) = 1 / 2 + a := by linarith
      rw [div_eq_mul_one_div, hid2]; ring
    have hcross' : -c * hatL * ‖u‖ * ‖Δ‖ ≤
        -(1 / 2 : ℝ) * ⟪u, Gx * Δ⟫_ℝ - (1 / 2 : ℝ) * ⟪u, fderiv ℝ (gradient g) x p⟫_ℝ := by
      rw [show -c * hatL * ‖u‖ * ‖Δ‖ =
        -(1 / 2 : ℝ) * (1 + Real.sqrt (1 + ε)) * hatL * ‖u‖ * ‖Δ‖ by dsimp only [c]; ring]
      exact hu_cross
    linarith
  have hp_cancel :
      ⟪p, Gx⟫_ℝ - ⟪p, x * Sx⟫_ℝ - (1 / 2 : ℝ) * ⟪p, Gx * Δ⟫_ℝ =
        -(3 / 2 : ℝ) * ⟪Δ * Δ, Sx⟫_ℝ := by
    have hΔ2_sym : (Δ * Δ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, hΔ_sym.eq]
    have hp1 : ⟪p, Gx⟫_ℝ = ⟪Δ, Sx⟫_ℝ := by
      rw [show p = x * Δ from quarticPenaltyGrad_def x, frob_inner_mul_left]
      conv_lhs => rw [real_inner_comm, ← frob_inner_symPart_of_isSymm (xᵀ * Gx) hΔ_sym,
        real_inner_comm]
    have hp2 : ⟪p, x * Sx⟫_ℝ = ⟪Δ, Sx⟫_ℝ + ⟪Δ * Δ, Sx⟫_ℝ := by
      have hxtx : xᵀ * (x * Δ) = Δ + Δ * Δ := by
        rw [← Matrix.mul_assoc]
        calc (xᵀ * x) * Δ = (1 + Δ) * Δ := by simp [Δ]
          _ = Δ + Δ * Δ := by rw [Matrix.add_mul, Matrix.one_mul]
      rw [show p = x * Δ from quarticPenaltyGrad_def x, real_inner_comm, frob_inner_mul_left,
        hxtx, inner_add_right, real_inner_comm Sx Δ, real_inner_comm Sx (Δ * Δ)]
    have hp3 : ⟪p, Gx * Δ⟫_ℝ = ⟪Δ * Δ, Sx⟫_ℝ := by
      calc ⟪p, Gx * Δ⟫_ℝ
          = ⟪x * Δ, Gx * Δ⟫_ℝ := by rw [show p = x * Δ from quarticPenaltyGrad_def x]
        _ = (Δᵀ * (xᵀ * (Gx * Δ))).trace := by
            rw [frob_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Δ * (xᵀ * (Gx * Δ))).trace := by rw [hΔ_sym.eq]
        _ = ((xᵀ * (Gx * Δ)) * Δ).trace := Matrix.trace_mul_comm Δ _
        _ = ((xᵀ * Gx) * (Δ * Δ)).trace := by
            rw [← Matrix.mul_assoc xᵀ Gx Δ, Matrix.mul_assoc (xᵀ * Gx) Δ Δ]
        _ = ((Δ * Δ)ᵀ * (xᵀ * Gx)).trace := by
            rw [hΔ2_sym.eq, Matrix.trace_mul_comm (xᵀ * Gx) (Δ * Δ)]
        _ = ⟪Δ * Δ, xᵀ * Gx⟫_ℝ := (frob_inner_eq_trace _ _).symm
        _ = ⟪Δ * Δ, Sx⟫_ℝ := by
            conv_lhs =>
              rw [real_inner_comm, ← frob_inner_symPart_of_isSymm _ hΔ2_sym, real_inner_comm]
    rw [hp1, hp2, hp3]; ring
  have hp_s_bound : -(3 / 2 : ℝ) * s * ‖Δ‖ ^ 2 ≤ -(3 / 2 : ℝ) * ⟪Δ * Δ, Sx⟫_ℝ := by
    have hΔ2 : ‖Δ * Δ‖ * ‖Sx‖ ≤ ‖Δ‖ ^ 2 * s :=
      mul_le_mul ((frob_norm_mul_le Δ Δ).trans_eq (sq ‖Δ‖).symm) hSx_le
        (norm_nonneg Sx) (sq_nonneg ‖Δ‖)
    have h := (abs_real_inner_le_norm (Δ * Δ) Sx).trans hΔ2
    linarith [(abs_le.mp h).2]
  have hp_hess : -(1 / 2 : ℝ) * L * ‖p‖ ^ 2 ≤ -(1 / 2 : ℝ) * ⟪p, fderiv ℝ (gradient g) x p⟫_ℝ := by
    have h := (abs_real_inner_le_norm p (fderiv ℝ (gradient g) x p)).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_gradient_apply_le hg_c2 hg_lip x p) (norm_nonneg p))
    have h2 : ‖p‖ * (L * ‖p‖) = L * ‖p‖ ^ 2 := by ring
    rw [h2] at h
    linarith [(abs_le.mp h).2]
  have hγ_gt_halfL : L / 2 < γ := by
    rw [gammaLowerBound_def] at hγ
    have hpos_den : 0 < 3 - 4 * ε := by linarith
    have hnn_extra : 0 ≤ 3 * s + hatL ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))) := by
      have : 0 < lam * (1 - ε) := mul_pos hlam (by linarith)
      positivity
    have hγ_ge : 2 / (3 - 4 * ε) * (L * (1 - ε)) ≤ γ := by
      have h1 : 2 / (3 - 4 * ε) * (L * (1 - ε)) ≤
          2 / (3 - 4 * ε) * (L * (1 - ε) + (3 * s + hatL ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hfrac : 1 / 2 < 2 / (3 - 4 * ε) * (1 - ε) := by
      rw [div_lt_iff₀' (by positivity : (0 : ℝ) < 2)]
      rw [show 2 * (2 / (3 - 4 * ε) * (1 - ε)) = 4 * (1 - ε) / (3 - 4 * ε) by ring]
      rw [one_lt_div hpos_den]; linarith
    have hmul := mul_lt_mul_of_pos_right hfrac hL
    linarith
  have hp_sq_ge : (1 - ε) * ‖Δ‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Δ))
      (mul_frobenius_norm_ge_sqrt_of_mem_safetyRegion hε1 hx Δ) 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h
    simpa only [p, quarticPenaltyGrad_def] using h
  have hp_sq_le : ‖p‖ ^ 2 ≤ (1 + ε) * ‖Δ‖ ^ 2 := by
    have hp_le : ‖p‖ ≤ Real.sqrt (1 + ε) * ‖Δ‖ := by
      simpa only [p, quarticPenaltyGrad_def] using
        mul_frobenius_norm_le_sqrt_of_mem_safetyRegion hε1 hx Δ
    have h := pow_le_pow_left₀ (norm_nonneg p) hp_le 2
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at h
  have hp_total :
      lam * ((γ - L / 2) * (1 - ε) - (3 / 2 : ℝ) * s) * ‖Δ‖ ^ 2 ≤
        lam * ⟪p, gradient (meritFunc γ g) x⟫_ℝ := by
    rw [gradient_meritFunc γ hg_c2 x]
    simp only [inner_add_right, inner_sub_right]
    dsimp only [Gx, Sx, Δ, p]
    rw [frob_inner_smul_right, frob_inner_smul_right, frob_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hsum_p : (γ - L / 2) * (1 - ε) * ‖Δ‖ ^ 2 ≤ (γ - L / 2) * ‖p‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hp_sq_ge (by linarith : 0 ≤ γ - L / 2)
      linarith
    have h1 : (γ - L / 2) * (1 - ε) * ‖Δ‖ ^ 2 - (3 / 2 : ℝ) * s * ‖Δ‖ ^ 2 ≤
        ⟪p, Gx⟫_ℝ - ⟪p, x * Sx⟫_ℝ - (1 / 2 : ℝ) * ⟪p, Gx * Δ⟫_ℝ -
          (1 / 2 : ℝ) * ⟪p, fderiv ℝ (gradient g) x p⟫_ℝ + γ * ‖p‖ ^ 2 := by
      linarith [hp_cancel, hp_s_bound, hp_hess]
    have hmul := mul_le_mul_of_nonneg_left h1 hlam.le
    change lam * ((γ - L / 2) * (1 - ε) - 3 / 2 * s) * ‖Δ‖ ^ 2 ≤
      lam * (⟪p, Gx⟫_ℝ - ⟪p, x * Sx⟫_ℝ - 1 / 2 * ⟪p, Gx * Δ⟫_ℝ -
        1 / 2 * ⟪p, fderiv ℝ (gradient g) x p⟫_ℝ + γ * ‖p‖ ^ 2)
    linarith
  have hρ_u : meritRho γ lam ε * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (meritRho_le_half γ lam ε) (sq_nonneg _)
  have hρ_p : meritRho γ lam ε * (lam ^ 2 * ‖p‖ ^ 2) ≤ lam * γ / 4 * ‖Δ‖ ^ 2 := by
    have hρ_le : meritRho γ lam ε ≤ γ / (4 * lam * (1 + ε)) := by
      rw [meritRho_def]; exact min_le_right _ _
    have hγ0 : 0 ≤ γ := by linarith
    calc meritRho γ lam ε * (lam ^ 2 * ‖p‖ ^ 2)
        ≤ (γ / (4 * lam * (1 + ε))) * (lam ^ 2 * ‖p‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hρ_le (by positivity)
      _ ≤ (γ / (4 * lam * (1 + ε))) * (lam ^ 2 * ((1 + ε) * ‖Δ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_sq_le (sq_nonneg lam))
            (div_nonneg hγ0 (by positivity))
      _ = lam * γ / 4 * ‖Δ‖ ^ 2 := by
          field_simp [hlam.ne', show 1 + ε ≠ 0 by linarith]
  have hγ_coeff :
      lam * γ / 4 + hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) ≤
        lam * ((γ - L / 2) * (1 - ε) - (3 / 2 : ℝ) * s) := by
    rw [gammaLowerBound_def] at hγ
    have hpos_den : 0 < 3 - 4 * ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hγ
      (show 0 ≤ lam * (3 - 4 * ε) / 4 by positivity)
    have hlhs : (lam * (3 - 4 * ε) / 4) *
        (2 / (3 - 4 * ε) * (L * (1 - ε) + 3 * s + hatL ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))) =
        lam * (L / 2) * (1 - ε) + lam * ((3 / 2 : ℝ) * s) +
          hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε)) := by
      have hden_ne : 3 - 4 * ε ≠ 0 := hpos_den.ne'
      have h1me_ne : 1 - ε ≠ 0 := by linarith
      field_simp [hden_ne, hlam.ne', h1me_ne]
      ring
    change lam * (3 - 4 * ε) / 4 *
        (2 / (3 - 4 * ε) * (L * (1 - ε) + 3 * s + hatL ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))) ≤
      lam * (3 - 4 * ε) / 4 * γ at hmul
    rw [hlhs] at hmul
    linarith
  have hΔ_budget :
      (lam * γ / 4 + hatL ^ 2 * (1 + ε) ^ 2 / (2 * (1 - ε))) * ‖Δ‖ ^ 2 ≤
        lam * ((γ - L / 2) * (1 - ε) - (3 / 2 : ℝ) * s) * ‖Δ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hγ_coeff (sq_nonneg ‖Δ‖)
  rw [norm_landingField_sq lam g x, show landingField lam g x = u + lam • p from
    landingField_def lam g x, inner_add_left, frob_inner_smul_left]
  change meritRho γ lam ε * (‖u‖ ^ 2 + lam ^ 2 * ‖p‖ ^ 2) ≤ _
  linarith

/-! ### 3. Stiefel Projection Identities, Ratio Bounds, and Constant Scaling -/

/-- Orthogonality $\langle \nabla \mathcal{L}(x'), x - x' \rangle = 0$ at the Stiefel polar
projection $x' = \mathrm{Proj}_{\mathrm{St}}(x)$ for $x \in \mathrm{St}(d,r)^\epsilon$
($\epsilon < 1$) (`lemma:orthogonal`, Appendix Lemma 6.3, `appendix.tex:25-30`). -/
theorem inner_gradient_meritFunc_projStiefel_eq_zero {d r : ℕ} (γ : ℝ) {ε : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ⟪gradient (meritFunc γ g) (projStiefel x), x - projStiefel x⟫_ℝ = 0 := by
  obtain ⟨U, V, _, hV, _, _, hx_svd, hproj⟩ :=
    exists_thinSVD_and_projStiefel_of_mem_safetyRegion hε1 hx
  have hx'_mem := projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx
  have hx'_orth : (projStiefel x)ᵀ * projStiefel x = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hx'_mem)
  set P : Matrix (Fin r) (Fin r) ℝ :=
    V * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k - 1) * Vᵀ
  have hP_sym : P.IsSymm := by
    rw [Matrix.IsSymm]; simp [P, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiff : x - projStiefel x = projStiefel x * P := by
    have hUV : U * Vᵀ = U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
    have h1 : x - U * Vᵀ = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k - 1) * Vᵀ := by
      calc x - U * Vᵀ
          = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k) * Vᵀ -
              U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by rw [← hx_svd, ← hUV]
        _ = U * (Matrix.diagonal (fun k : Fin r ↦ x.singularValue k) -
              Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ))) * Vᵀ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k - 1) * Vᵀ := by
              rw [Matrix.diagonal_sub]
    calc x - projStiefel x = x - U * Vᵀ := by rw [hproj]
      _ = U * (Vᵀ * V) * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k - 1) * Vᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one, h1]
      _ = projStiefel x * P := by simp only [hproj, P, Matrix.mul_assoc]
  rw [gradient_meritFunc_on_stiefel γ hg hx'_mem, hdiff, real_inner_comm, frob_inner_mul_left,
    Matrix.mul_sub, ← Matrix.mul_assoc, hx'_orth, Matrix.one_mul]
  have hskew : (projStiefel x)ᵀ * gradient g (projStiefel x) -
      ((projStiefel x)ᵀ * gradient g (projStiefel x)).symPart =
      ((projStiefel x)ᵀ * gradient g (projStiefel x)).skewPart := by
    conv_lhs => rw [← Matrix.symPart_add_skewPart ((projStiefel x)ᵀ * gradient g (projStiefel x))]
    rw [Matrix.symPart_add, Matrix.symPart_symPart, Matrix.symPart_skewPart, add_zero,
      add_sub_cancel_left]
  rw [hskew, real_inner_comm]
  exact frob_inner_skew_symm (Matrix.transpose_skewPart _) hP_sym

/-- On the Stiefel manifold $x \in \mathrm{St}(d,r)$,
$\|\nabla \mathcal{L}(x)\|_{\mathrm{F}} \le 2 \|\Lambda(x)\|_{\mathrm{F}}$
(`lemma:aux`, Appendix Lemma 6.6, `appendix.tex:51-56`). -/
theorem norm_gradient_meritFunc_le_two_mul_landingField_on_stiefel {d r : ℕ} (γ lam : ℝ)
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖gradient (meritFunc γ g) x‖ ≤ 2 * ‖landingField lam g x‖ := by
  have hx_orth : x.IsOrthonormalCols := Matrix.mem_stiefelMatrixSet_iff.mp hx
  have hxtx : xᵀ * x = 1 := Matrix.isOrthonormalCols_iff.mp hx_orth
  set Gx := gradient g x
  set A : Matrix (Fin r) (Fin r) ℝ := xᵀ * Gx
  set u := relGrad g x
  have h2u : (2 : ℝ) • u = Gx - x * Aᵀ := by
    have h2skew : (2 : ℝ) • (Gx * xᵀ).skewPart = Gx * xᵀ - x * Gxᵀ := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.skewPart_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc (2 : ℝ) • u = ((2 : ℝ) • (Gx * xᵀ).skewPart) * x := by
          rw [show u = (Gx * xᵀ).skewPart * x from relGrad_def g x, Matrix.smul_mul]
      _ = Gx * (xᵀ * x) - x * (Gxᵀ * x) := by
          rw [h2skew, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Gx - x * Aᵀ := by simp [hxtx, A, Matrix.transpose_mul]
  have hgrad_eq : gradient (meritFunc γ g) x = (2 : ℝ) • u - x * A.skewPart := by
    rw [gradient_meritFunc_on_stiefel γ hg hx, h2u]
    have hsym_skew : x * Aᵀ + x * A.skewPart = x * A.symPart := by
      rw [← Matrix.mul_add]
      congr 1; ext j₁ j₂; simp [Matrix.symPart_apply, Matrix.skewPart_apply]; ring
    rw [← hsym_skew]; abel
  have hxtu : xᵀ * u = A.skewPart := by
    have h2 : (2 : ℝ) • (xᵀ * u) = (2 : ℝ) • A.skewPart := by
      calc (2 : ℝ) • (xᵀ * u) = xᵀ * ((2 : ℝ) • u) := (Matrix.mul_smul xᵀ 2 u).symm
        _ = A - (xᵀ * x) * Aᵀ := by rw [h2u, Matrix.mul_sub, ← Matrix.mul_assoc]
        _ = (2 : ℝ) • A.skewPart := by
            rw [hxtx, Matrix.one_mul]; ext j₁ j₂; simp [Matrix.skewPart_apply, smul_eq_mul]
    exact smul_right_injective _ two_ne_zero h2
  rw [landingField_on_stiefel lam g hx]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hgrad_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg zero_le_two,
    hx_orth.frobenius_norm_mul_left_eq]
  have hinner : ⟪(2 : ℝ) • u, x * A.skewPart⟫_ℝ = 2 * ‖A.skewPart‖ ^ 2 := by
    rw [frob_inner_smul_left]
    conv_lhs =>
      arg 2; rw [real_inner_comm, frob_inner_mul_left, real_inner_comm, hxtu,
        real_inner_self_eq_norm_sq]
  rw [hinner]
  change (2 * ‖u‖) ^ 2 - 2 * (2 * ‖A.skewPart‖ ^ 2) + ‖A.skewPart‖ ^ 2 ≤ (2 * ‖u‖) ^ 2
  nlinarith [sq_nonneg ‖A.skewPart‖]

/-- Relative gradient Lipschitz deviation from the Stiefel projection: for $x \in
\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$) and $x' = \mathrm{Proj}_{\mathrm{St}}(x)$,
$\|\mathrm{grad}\, f(x) - \mathrm{grad}\, f(x')\|_{\mathrm{F}} \le
(3 + 2\epsilon)\hat{L}\|x - x'\|_{\mathrm{F}}$
(`lem:L of gradf`, Appendix Lemma 6.7, `appendix.tex:92-97`). -/
theorem norm_relGrad_sub_projStiefel_le {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖relGrad (globalObj f) x - relGrad (globalObj f) (projStiefel x)‖ ≤
      (3 + 2 * ε) * gradLipBound L ε (globalObj f) * ‖x - projStiefel x‖ := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  set g := globalObj f
  set x' := projStiefel x
  set hatL := gradLipBound L ε g
  have hg_lip := globalObj_hasLipschitzGrad hsm
  have hx'_st := projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx
  have hx'_orth : x'.IsOrthonormalCols := Matrix.mem_stiefelMatrixSet_iff.mp hx'_st
  have hx'_safe : x' ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε0 hx'_st
  have hGx : ‖gradient g x‖ ≤ hatL := norm_gradient_le_gradLipBound L hg_lip.continuous_grad hx
  have hGx' : ‖gradient g x'‖ ≤ hatL :=
    norm_gradient_le_gradLipBound L hg_lip.continuous_grad hx'_safe
  have hL_le : L ≤ hatL := le_gradLipBound L ε g
  have hhatL0 : 0 ≤ hatL := hg_lip.nonneg.trans hL_le
  have hx_sp : Matrix.spectralNorm x ≤ 1 + ε := spectralNorm_le_one_add_of_mem_safetyRegion hε1 hx
  have hx'_sp : Matrix.spectralNorm x' ≤ 1 := hx'_orth.spectralNorm_le_one
  have hsplit : relGrad g x - relGrad g x' =
      (gradient g x * xᵀ - gradient g x' * x'ᵀ).skewPart * x +
        (gradient g x' * x'ᵀ).skewPart * (x - x') := by
    simp only [relGrad_def, Matrix.skewPart_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel_nf
  have hprod : ‖gradient g x * xᵀ - gradient g x' * x'ᵀ‖ ≤ 2 * hatL * ‖x - x'‖ := by
    have hid : gradient g x * xᵀ - gradient g x' * x'ᵀ =
        gradient g x * (x - x')ᵀ + (gradient g x - gradient g x') * x'ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub]
      abel
    have ha : ‖gradient g x * (x - x')ᵀ‖ ≤ hatL * ‖x - x'‖ :=
      ((frob_norm_mul_le _ (x - x')ᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
        (mul_le_mul_of_nonneg_right hGx (norm_nonneg _))
    have hb : ‖(gradient g x - gradient g x') * x'ᵀ‖ ≤ hatL * ‖x - x'‖ := by
      calc ‖(gradient g x - gradient g x') * x'ᵀ‖
          ≤ ‖gradient g x - gradient g x'‖ * Matrix.spectralNorm x'ᵀ :=
            Matrix.frobenius_norm_mul_le_mul_spectralNorm _ x'ᵀ
        _ ≤ (hatL * ‖x - x'‖) * 1 :=
            mul_le_mul ((hg_lip.lipschitz x x').trans
              (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)))
              (by simpa only [Matrix.spectralNorm_transpose] using hx'_sp)
              (Matrix.spectralNorm_nonneg _) (mul_nonneg hhatL0 (norm_nonneg _))
        _ = hatL * ‖x - x'‖ := mul_one _
    rw [hid]
    linarith [norm_add_le (gradient g x * (x - x')ᵀ) ((gradient g x - gradient g x') * x'ᵀ)]
  have ht1 : ‖(gradient g x * xᵀ - gradient g x' * x'ᵀ).skewPart * x‖ ≤
      2 * (1 + ε) * hatL * ‖x - x'‖ := by
    calc ‖(gradient g x * xᵀ - gradient g x' * x'ᵀ).skewPart * x‖
        ≤ ‖gradient g x * xᵀ - gradient g x' * x'ᵀ‖ * Matrix.spectralNorm x :=
          (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ x).trans
            (mul_le_mul_of_nonneg_right (frob_norm_skewPart_le _) (Matrix.spectralNorm_nonneg x))
      _ ≤ (2 * hatL * ‖x - x'‖) * (1 + ε) :=
          mul_le_mul hprod hx_sp (Matrix.spectralNorm_nonneg x) (by positivity)
      _ = 2 * (1 + ε) * hatL * ‖x - x'‖ := by ring
  have ht2 : ‖(gradient g x' * x'ᵀ).skewPart * (x - x')‖ ≤ hatL * ‖x - x'‖ := by
    have hk : ‖(gradient g x' * x'ᵀ).skewPart‖ ≤ hatL := by
      calc ‖(gradient g x' * x'ᵀ).skewPart‖
          ≤ ‖gradient g x' * x'ᵀ‖ := frob_norm_skewPart_le _
        _ ≤ ‖gradient g x'‖ * Matrix.spectralNorm x'ᵀ :=
            Matrix.frobenius_norm_mul_le_mul_spectralNorm _ x'ᵀ
        _ ≤ hatL * 1 := mul_le_mul hGx' (by simpa only [Matrix.spectralNorm_transpose] using hx'_sp)
            (Matrix.spectralNorm_nonneg _) hhatL0
        _ = hatL := mul_one _
    exact (frob_norm_mul_le _ (x - x')).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  rw [hsplit]
  linarith [norm_add_le ((gradient g x * xᵀ - gradient g x' * x'ᵀ).skewPart * x)
    ((gradient g x' * x'ᵀ).skewPart * (x - x'))]

/-- Global gradient-to-landing ratio bound on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$\|\nabla \mathcal{L}(x)\|_{\mathrm{F}} \le C \|\Lambda(x)\|_{\mathrm{F}}$ with
$C = \mathrm{meritGradRatio}(L', \lambda, \epsilon)$
(`lem:bound_C`, Appendix Lemma 6.9, `appendix.tex:195-197`). -/
theorem norm_gradient_meritFunc_le_meritGradRatio {n d r : ℕ} {L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε1 : ε < 1) (hlam : 0 < lam) (hγ0 : 0 ≤ γ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖gradient (meritFunc γ (globalObj f)) x‖ ≤
      meritGradRatio (combinedLip L γ lam ε f) lam ε * ‖landingField lam (globalObj f) x‖ := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  set g := globalObj f
  set Lp := combinedLip L γ lam ε f
  set x' := projStiefel x
  have hg_c2 := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.1
  have hx'_st := projStiefel_mem_stiefel_of_mem_safetyRegion hε1 hx
  have hx'_safe : x' ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε0 hx'_st
  have hL_sm := ((isSmoothOnWith_def _ _ _).mp
    (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0 hε1 hγ0)).2.2.1 x hx x' hx'_safe
  have hΛ_lip := ((isJointLipOnWith_def _ _ _ _).mp
    (landingField_isJointLipOnWith_combinedLip γ lam hsm hε0 hε1)).2.1 x' hx'_safe x hx
  rw [norm_sub_rev x' x] at hΛ_lip
  have hst_bound := norm_gradient_meritFunc_le_two_mul_landingField_on_stiefel γ lam hg_c2 hx'_st
  have htri1 : ‖gradient (meritFunc γ g) x‖ ≤
      ‖gradient (meritFunc γ g) x - gradient (meritFunc γ g) x'‖ +
        ‖gradient (meritFunc γ g) x'‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (gradient (meritFunc γ g) x - gradient (meritFunc γ g) x') (gradient (meritFunc γ g) x')
  have htri2 : ‖landingField lam g x'‖ ≤
      ‖landingField lam g x' - landingField lam g x‖ + ‖landingField lam g x‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (landingField lam g x' - landingField lam g x) (landingField lam g x)
  have hstep1 : ‖gradient (meritFunc γ g) x‖ ≤ 3 * Lp * ‖x - x'‖ + 2 * ‖landingField lam g x‖ := by
    linarith
  have hLp0 : 0 ≤ Lp := ((isSmoothOnWith_def _ _ _).mp
    (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0 hε1 hγ0)).1
  have hdist : ‖x - x'‖ ≤ ‖xᵀ * x - 1‖ := norm_sub_projStiefel_le_norm_gram_sub_one hε1 hx
  have hgram_le : lam * (1 - ε) * ‖xᵀ * x - 1‖ ≤ ‖landingField lam g x‖ := by
    have hp_ge := mul_frobenius_norm_ge_one_sub_of_mem_safetyRegion hε1 hx (xᵀ * x - 1)
    rw [← quarticPenaltyGrad_def] at hp_ge
    have hsq : (lam * ‖quarticPenaltyGrad x‖) ^ 2 ≤ ‖landingField lam g x‖ ^ 2 := by
      rw [norm_landingField_sq, mul_pow]; linarith [sq_nonneg ‖relGrad g x‖]
    have hlam_p : lam * ‖quarticPenaltyGrad x‖ ≤ ‖landingField lam g x‖ :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    exact (by nlinarith : lam * (1 - ε) * ‖xᵀ * x - 1‖ ≤ lam * ‖quarticPenaltyGrad x‖).trans hlam_p
  have hden_pos : 0 < lam * (1 - ε) := mul_pos hlam (by linarith)
  have h3Lp : 3 * Lp * ‖xᵀ * x - 1‖ ≤ 3 * Lp / (lam * (1 - ε)) * ‖landingField lam g x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc 3 * Lp * ‖xᵀ * x - 1‖ * (lam * (1 - ε))
        = 3 * Lp * (lam * (1 - ε) * ‖xᵀ * x - 1‖) := by ring
      _ ≤ 3 * Lp * ‖landingField lam g x‖ := mul_le_mul_of_nonneg_left hgram_le (by positivity)
  rw [meritGradRatio_def]
  have hstep2 : 3 * Lp * ‖x - x'‖ ≤ 3 * Lp * ‖xᵀ * x - 1‖ :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  linarith

/-- `gradLipBound L ε g` is strictly positive whenever `0 < L`. -/
theorem gradLipBound_pos {d r : ℕ} {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : 0 < gradLipBound L ε g := by
  exact hL.trans_le (le_gradLipBound L ε g)

/-- `combinedLip L γ lam ε f` is strictly positive under `HasSmoothLocalObjectives`. -/
theorem combinedLip_pos {n d r : ℕ} {L G ε : ℝ} (γ lam : ℝ)
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f) :
    0 < combinedLip L γ lam ε f := by
  have hL : 0 < L := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).1
  exact (gradLipBound_pos hL ε (globalObj f)).trans_le (gradLipBound_le_combinedLip L γ lam ε f)

/-- `gammaLowerBound L lam ε (globalObj f)` is strictly positive for $\epsilon < \frac{3}{4}$ and
$\lambda > 0$. -/
theorem gammaLowerBound_pos {n d r : ℕ} {L G ε lam : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε : ε < 3 / 4) (hlam : 0 < lam) :
    0 < gammaLowerBound L lam ε (globalObj f) := by
  have hL : 0 < L := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).1
  have hs0 : 0 ≤ symGradBound ε (globalObj f) := symGradBound_nonneg ε (globalObj f)
  have h1 : 0 < L * (1 - ε) := mul_pos hL (by linarith)
  have h2 : 0 ≤ gradLipBound L ε (globalObj f) ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos hlam (by linarith)).le)
  rw [gammaLowerBound_def]
  exact mul_pos (div_pos zero_lt_two (by linarith)) (by linarith)

/-- Any $\gamma \ge \gamma_{\mathrm{lb}}$ is strictly positive when $\epsilon < \frac{3}{4}$ and
$\lambda > 0$. -/
theorem gamma_pos {n d r : ℕ} {L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε : ε < 3 / 4) (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) :
    0 < γ := by
  exact (gammaLowerBound_pos hsm hε hlam).trans_le hγ

/-- `meritRho γ lam ε` is strictly positive whenever $\gamma > 0$, $\lambda > 0$, and
$\epsilon \ge 0$. -/
theorem meritRho_pos {γ lam ε : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε0 : 0 ≤ ε) :
    0 < meritRho γ lam ε := by
  rw [meritRho_def]
  exact lt_min (by positivity) (div_pos hγ (mul_pos (by positivity) (by linarith)))

/-- `meritGradRatio Lp lam ε > 2` whenever $L' > 0$, $\lambda > 0$, and $\epsilon < 1$. -/
theorem two_lt_meritGradRatio {Lp lam ε : ℝ} (hLp : 0 < Lp) (hlam : 0 < lam) (hε1 : ε < 1) :
    2 < meritGradRatio Lp lam ε := by
  rw [meritGradRatio_def]
  have hpos : 0 < 3 * Lp / (lam * (1 - ε)) := div_pos (by positivity) (mul_pos hlam (by linarith))
  linarith

/-- `plMeritFactor μ Lp hatL lam ε` is strictly positive when $\mu > 0$, $L' > 0$,
$\lambda > 0$, and $\epsilon < 1$. -/
theorem plMeritFactor_pos {μ Lp hatL lam ε : ℝ} (hμ : 0 < μ) (hLp : 0 < Lp)
    (hlam : 0 < lam) (hε1 : ε < 1) :
    0 < plMeritFactor μ Lp hatL lam ε := by
  have hnum : 0 < 2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos hμ hLp)
  have hden2 : 0 < 2 * μ * lam ^ 2 * (1 - ε) ^ 2 :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ) (sq_pos_of_pos hlam))
      (sq_pos_of_pos (sub_pos.mpr hε1))
  have hmax : 0 < max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
      (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) :=
    lt_of_lt_of_le (div_pos hnum hden2) (le_max_right _ _)
  rw [plMeritFactor_def]
  exact inv_pos.mpr hmax

/-- `plMeritFactor μ Lp hatL lam ε ≤ μ` when $\mu > 0$, $L' > 0$, $\lambda > 0$, and
$\epsilon < 1$. -/
theorem plMeritFactor_le_mu {μ Lp hatL lam ε : ℝ} (hμ : 0 < μ) (hLp : 0 < Lp)
    (hlam : 0 < lam) (hε1 : ε < 1) :
    plMeritFactor μ Lp hatL lam ε ≤ μ := by
  have hnum : 0 < 2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos hμ hLp)
  have hden2 : 0 < 2 * μ * lam ^ 2 * (1 - ε) ^ 2 :=
    mul_pos (mul_pos (mul_pos zero_lt_two hμ) (sq_pos_of_pos hlam))
      (sq_pos_of_pos (sub_pos.mpr hε1))
  have hmax : 0 < max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
      (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) :=
    lt_of_lt_of_le (div_pos hnum hden2) (le_max_right _ _)
  rw [plMeritFactor_def, inv_le_comm₀ hmax hμ, ← one_div]
  exact le_max_left _ _

private lemma exists_rank_one_stiefel_frame {d r : ℕ} (hr : 1 ≤ r) (hd : r ≤ d) :
    ∃ (x₀ E₀ : Matrix (Fin d) (Fin r) ℝ) (P₀ : Matrix (Fin r) (Fin r) ℝ),
      x₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∧
      ‖E₀‖ = 1 ∧ ‖P₀‖ = 1 ∧ P₀.IsSymm ∧
      x₀ᵀ * E₀ = P₀ ∧ E₀ᵀ * x₀ = P₀ ∧ E₀ᵀ * E₀ = P₀ ∧ x₀ * P₀ = E₀ ∧ E₀ * P₀ = E₀ := by
  obtain ⟨x₀, hx₀⟩ := (Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin r)).mpr (by simpa using hd)
  have hx₀_orth : x₀ᵀ * x₀ = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hx₀)
  let j₀ : Fin r := ⟨0, hr⟩
  let P₀ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j₁ j₂ ↦ if j₁ = j₀ ∧ j₂ = j₀ then 1 else 0
  let E₀ : Matrix (Fin d) (Fin r) ℝ := x₀ * P₀
  have hP_sym : P₀.IsSymm := Matrix.ext fun j₁ j₂ ↦ by
    simp [P₀, and_comm]
  have hP_idem : P₀ * P₀ = P₀ := Matrix.ext fun j₁ j₂ ↦ by
    simp only [P₀, Matrix.mul_apply, Matrix.of_apply]
    by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀ <;> simp [h1, h2]
  have hxtE : x₀ᵀ * E₀ = P₀ := by
    simp only [E₀, ← Matrix.mul_assoc, hx₀_orth, Matrix.one_mul]
  have hEtx : E₀ᵀ * x₀ = P₀ := by
    rw [show E₀ᵀ * x₀ = (x₀ᵀ * E₀)ᵀ by simp [Matrix.transpose_mul], hxtE, hP_sym.eq]
  have hEtE : E₀ᵀ * E₀ = P₀ := by
    simp only [E₀, Matrix.transpose_mul, hP_sym.eq, Matrix.mul_assoc, ← Matrix.mul_assoc x₀ᵀ,
      hx₀_orth, Matrix.one_mul, hP_idem]
  have hP_norm : ‖P₀‖ = 1 := by
    have hsq : ‖P₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, frob_inner_eq_trace, hP_sym.eq, hP_idem]
      simp [P₀, Matrix.trace]
    nlinarith [norm_nonneg P₀]
  have hE_norm : ‖E₀‖ = 1 := by
    have hsq : ‖E₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, frob_inner_eq_trace, hEtE]
      simp [P₀, Matrix.trace]
    nlinarith [norm_nonneg E₀]
  exact ⟨x₀, E₀, P₀, hx₀, hE_norm, hP_norm, hP_sym, hxtE, hEtx, hEtE, rfl,
    by simp only [E₀, Matrix.mul_assoc, hP_idem]⟩

/-- When $1 \le r \le d$ and $0 < \epsilon < 1$, the normal penalty curvature forces
$2 |\lambda| \le L_\Lambda$. -/
theorem two_mul_lam_le_landingLipConst {n d r : ℕ} (lam : ℝ) {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hr : 1 ≤ r) (hd : r ≤ d) (hε : 0 < ε) (hε1 : ε < 1) :
    2 * |lam| ≤ landingLipConst lam ε f := by
  obtain ⟨x₀, E₀, P₀, hx₀, hE_norm, hP_norm, hP_sym, hxtE, hEtx, hEtE, hxP, hEP⟩ :=
    exists_rank_one_stiefel_frame hr hd
  have hx₀_orth : x₀ᵀ * x₀ = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hx₀)
  set t : ℝ := min (ε / 3) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_eps : 2 * t + t ^ 2 ≤ ε := by
    have ht3 : t ≤ ε / 3 := min_le_left _ _
    nlinarith
  set xt : Matrix (Fin d) (Fin r) ℝ := x₀ + t • E₀
  have hxt_gram : xtᵀ * xt - 1 = (2 * t + t ^ 2) • P₀ := by
    simp only [xt, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hx₀_orth, hxtE, hEtx, hEtE]
    ext j₁ j₂; simp [smul_eq_mul]; ring
  have hxt_safe : xt ∈ safetyRegion d r ε := by
    rw [mem_safetyRegion_iff, hxt_gram, norm_smul, Real.norm_of_nonneg (by nlinarith), hP_norm,
      mul_one]
    exact ht_eps
  have hx₀_safe : x₀ ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε.le hx₀
  have hrel_orth : ∀ s : ℝ, 0 ≤ s → ⟪relGrad (globalObj f) (x₀ + s • E₀), E₀⟫_ℝ = 0 := by
    intro s hs
    have hxsP : (x₀ + s • E₀) * P₀ = (1 + s) • E₀ := by
      rw [Matrix.add_mul, Matrix.smul_mul, hxP, hEP, add_smul, one_smul]
    have h0 : ⟪relGrad (globalObj f) (x₀ + s • E₀), (x₀ + s • E₀) * P₀⟫_ℝ = 0 := by
      rw [relGrad_def]
      exact inner_skew_mul_mul_symm_eq_zero _ _ P₀ (Matrix.transpose_skewPart _) hP_sym
    rw [hxsP, frob_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by linarith)
  have hp_xt : quarticPenaltyGrad xt = ((1 + t) * (2 * t + t ^ 2)) • E₀ := by
    rw [quarticPenaltyGrad_def, hxt_gram]
    simp only [xt, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hxP, hEP]
    ext i j; simp [smul_eq_mul]; ring
  have hinner :
      |⟪landingField lam (globalObj f) xt - landingField lam (globalObj f) x₀, E₀⟫_ℝ| =
        |lam| * (1 + t) * (2 * t + t ^ 2) := by
    rw [landingField_def, landingField_on_stiefel lam (globalObj f) hx₀, hp_xt, inner_sub_left,
      inner_add_left, frob_inner_smul_left, frob_inner_smul_left, hrel_orth t ht_pos.le]
    have h0 := hrel_orth 0 le_rfl; simp only [zero_smul, add_zero] at h0
    rw [h0, real_inner_self_eq_norm_sq, hE_norm, one_pow, mul_one, zero_add, sub_zero, abs_mul]
    have hpoly_pos : 0 ≤ (1 + t) * (2 * t + t ^ 2) := by positivity
    rw [abs_of_nonneg hpoly_pos]; ring
  have hlip := ((isJointLipOnWith_def _ _ _ _).mp
    (landingField_isJointLipOnWith lam hsm hε.le hε1)).2.1 xt hxt_safe x₀ hx₀_safe
  have hxt_sub : ‖xt - x₀‖ = t := by
    simp [xt, norm_smul, Real.norm_of_nonneg ht_pos.le, hE_norm]
  rw [hxt_sub] at hlip
  have hcs := (abs_real_inner_le_norm
    (landingField lam (globalObj f) xt - landingField lam (globalObj f) x₀) E₀).trans_eq
    (by rw [hE_norm, mul_one])
  rw [hinner] at hcs
  have hpoly : (2 : ℝ) * t ≤ (1 + t) * (2 * t + t ^ 2) := by nlinarith [sq_nonneg t]
  have hmul : |lam| * (2 * t) ≤ |lam| * ((1 + t) * (2 * t + t ^ 2)) :=
    mul_le_mul_of_nonneg_left hpoly (abs_nonneg lam)
  have hle_t : 2 * |lam| * t ≤ landingLipConst lam ε f * t := by linarith
  exact le_of_mul_le_mul_right hle_t ht_pos

/-- Corollary $2\lambda \le L'$ when $1 \le r \le d$, $0 < \epsilon < 1$, and $\lambda \ge 0$. -/
theorem two_mul_lam_le_combinedLip_of_pos_rank {n d r : ℕ} (γ : ℝ) {lam L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hr : 1 ≤ r) (hd : r ≤ d) (hε : 0 < ε) (hε1 : ε < 1) (hlam : 0 ≤ lam) :
    2 * lam ≤ combinedLip L γ lam ε f := by
  have h := (two_mul_lam_le_landingLipConst lam hsm hr hd hε hε1).trans
    (landingLipConst_le_combinedLip L γ lam ε f)
  rwa [abs_of_nonneg hlam] at h

/-- Key step-size compatibility bound $\mu' \rho^2 \le \frac{L'}{8}$ when $1 \le r \le d$. -/
theorem plMeritFactor_mul_meritRho_sq_le_combinedLip {n d r : ℕ} {μ L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hr : 1 ≤ r) (hd : r ≤ d) (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hγ0 : 0 ≤ γ) :
    plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
      meritRho γ lam ε ^ 2 ≤ combinedLip L γ lam ε f / 8 := by
  set Lp := combinedLip L γ lam ε f
  set hatL := gradLipBound L ε (globalObj f)
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have h2lam : 2 * lam ≤ Lp :=
    two_mul_lam_le_combinedLip_of_pos_rank γ hsm hr hd hε hε1 hlam.le
  have hpl_le : plMeritFactor μ Lp hatL lam ε ≤ 2 * lam ^ 2 / Lp := by
    rw [plMeritFactor_def]
    have h1me_sq : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < 2 * μ * lam ^ 2 * (1 - ε) ^ 2 :=
      mul_pos (mul_pos (mul_pos zero_lt_two hμ) (sq_pos_of_pos hlam)) (sq_pos_of_pos (by linarith))
    have hmax_ge : Lp / (2 * lam ^ 2) ≤
        max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
          (2 * μ * lam ^ 2 * (1 - ε) ^ 2)) := by
      refine le_trans ?_ (le_max_right _ _)
      have hnum : μ * Lp ≤ 2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp :=
        le_add_of_nonneg_left (by positivity)
      calc Lp / (2 * lam ^ 2)
          = (μ * Lp) / (2 * μ * lam ^ 2 * 1) := by field_simp [hμ.ne', hlam.ne']
        _ ≤ (μ * Lp) / (2 * μ * lam ^ 2 * (1 - ε) ^ 2) :=
            div_le_div_of_nonneg_left (mul_pos hμ hLp_pos).le hden_pos
              (mul_le_mul_of_nonneg_left h1me_sq (by positivity))
        _ ≤ (2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) / (2 * μ * lam ^ 2 * (1 - ε) ^ 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have hpos_lhs : 0 < Lp / (2 * lam ^ 2) := div_pos hLp_pos (by positivity)
    exact (inv_anti₀ hpos_lhs hmax_ge).trans_eq (inv_div _ _)
  have hρ0 : 0 ≤ meritRho γ lam ε := by
    rw [meritRho_def]; exact le_min (by positivity) (div_nonneg hγ0 (by positivity))
  have hρ_sq : meritRho γ lam ε ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hρ0 (meritRho_le_half γ lam ε) 2
    norm_num at h; exact h
  calc plMeritFactor μ Lp hatL lam ε * meritRho γ lam ε ^ 2
      ≤ (2 * lam ^ 2 / Lp) * (1 / 4) :=
        mul_le_mul hpl_le hρ_sq (sq_nonneg _) (by positivity)
    _ = lam ^ 2 / (2 * Lp) := by ring
    _ ≤ (Lp / 2) ^ 2 / (2 * Lp) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam.le (by linarith) 2) (by positivity)
    _ = Lp / 8 := by field_simp [hLp_pos.ne']; ring

/-- Normal-direction Hessian lower bound
$2\gamma - L - 3s \le L_{\mathcal{L}}$ when $1 \le r \le d$ and $0 < \epsilon < 1$. -/
theorem two_mul_gamma_sub_le_meritSmoothConst {n d r : ℕ} {L G ε γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hr : 1 ≤ r) (hd : r ≤ d) (hε : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) :
    2 * γ - L - 3 * symGradBound ε (globalObj f) ≤ meritSmoothConst γ ε (globalObj f) := by
  obtain ⟨x₀, E₀, P₀, hx₀, hE_norm, hP_norm, hP_sym, hxtE, hEtx, hEtE, hxP, hEP⟩ :=
    exists_rank_one_stiefel_frame hr hd
  have hx₀_orth : x₀ᵀ * x₀ = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hx₀)
  set g := globalObj f
  have hg_lip := globalObj_hasLipschitzGrad hsm
  have hg_c2 := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.2.1
  have hsm_merit :=
    ((isSmoothOnWith_def _ _ _).mp (meritFunc_isSmoothOnWith hsm hhess hε.le hε1 hγ0)).2.2.2
  have hx₀_safe : x₀ ∈ safetyRegion d r ε := stiefelMatrixSet_subset_safetyRegion hε.le hx₀
  have hgrad_orth : ⟪gradient (meritFunc γ g) x₀, E₀⟫_ℝ = 0 := by
    rw [gradient_meritFunc_on_stiefel γ hg_c2 hx₀, ← hxP, real_inner_comm, frob_inner_mul_left,
      Matrix.mul_sub, ← Matrix.mul_assoc, hx₀_orth, Matrix.one_mul]
    have hskew : x₀ᵀ * gradient g x₀ - (x₀ᵀ * gradient g x₀).symPart =
        (x₀ᵀ * gradient g x₀).skewPart := by
      conv_lhs => rw [← Matrix.symPart_add_skewPart (x₀ᵀ * gradient g x₀)]
      rw [Matrix.symPart_add, Matrix.symPart_symPart, Matrix.symPart_skewPart, add_zero,
        add_sub_cancel_left]
    rw [hskew, real_inner_comm]
    exact frob_inner_skew_symm (Matrix.transpose_skewPart _) hP_sym
  set t_max : ℝ := min (ε / 3) (1 / 2)
  have ht_max_pos : 0 < t_max := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      2 * γ - L - (3 + t) * |⟪gradient g (x₀ + t • E₀), E₀⟫_ℝ| ≤
        meritSmoothConst γ ε g := by
    filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ⟨ht0, ht_lt⟩
    have ht_eps : 2 * t + t ^ 2 ≤ ε := by
      have ht3 : t ≤ ε / 3 := ht_lt.le.trans (min_le_left _ _)
      have ht_half : t ≤ 1 / 2 := ht_lt.le.trans (min_le_right _ _)
      nlinarith
    set xt : Matrix (Fin d) (Fin r) ℝ := x₀ + t • E₀
    have hxt_gram : xtᵀ * xt - 1 = (2 * t + t ^ 2) • P₀ := by
      simp only [xt, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, hx₀_orth, hxtE, hEtx, hEtE]
      ext j₁ j₂; simp [smul_eq_mul]; ring
    have hxt_safe : xt ∈ safetyRegion d r ε := by
      rw [mem_safetyRegion_iff, hxt_gram, norm_smul, Real.norm_of_nonneg (by nlinarith), hP_norm,
        mul_one]
      exact ht_eps
    have htaylor := (abs_le.mp (hsm_merit x₀ hx₀_safe xt hxt_safe)).2
    have hxt_sub : xt - x₀ = t • E₀ := by simp [xt]
    have hnorm_sub : ‖xt - x₀‖ = t := by
      rw [hxt_sub, norm_smul, Real.norm_of_nonneg ht0.le, hE_norm, mul_one]
    rw [meritFunc_eq_on_stiefel γ g hx₀, hxt_sub, frob_inner_smul_right, hgrad_orth, mul_zero,
      sub_zero, ← hxt_sub, hnorm_sub] at htaylor
    have hg_low : t * ⟪gradient g xt, E₀⟫_ℝ - L / 2 * t ^ 2 ≤ g xt - g x₀ := by
      have h := hg_lip.apply_le_add_inner_add_div_norm_sq xt x₀
      have hsub_rev : x₀ - xt = -(t • E₀) := by simp [xt]
      rw [hsub_rev, inner_neg_right, frob_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0.le, hE_norm, mul_one] at h
      linarith
    have hp_xt : quarticPenaltyGrad xt = ((1 + t) * (2 * t + t ^ 2)) • E₀ := by
      rw [quarticPenaltyGrad_def, hxt_gram]
      simp only [xt, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hxP, hEP]
      ext i j; simp [smul_eq_mul]; ring
    have haux_xt : meritAux g xt =
        -(t + (3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t ^ 3) * ⟪gradient g xt, E₀⟫_ℝ := by
      rw [meritAux_eq_neg_half_inner, hp_xt, frob_inner_smul_right]; ring
    have hp_val : γ * t ^ 2 ≤ γ * quarticPenalty xt := by
      have hq : t ^ 2 ≤ quarticPenalty xt := by
        rw [quarticPenalty_def, hxt_gram, norm_smul, Real.norm_of_nonneg (by nlinarith), hP_norm,
          mul_one]
        nlinarith [sq_nonneg t]
      exact mul_le_mul_of_nonneg_left hq hγ0
    rw [meritFunc_def] at htaylor
    have hcomb :
        (γ - L / 2 - ((3 + t) / 2) * |⟪gradient g xt, E₀⟫_ℝ|) * t ^ 2 ≤
          meritSmoothConst γ ε g / 2 * t ^ 2 := by
      have habs :
          -((3 + t) / 2) * |⟪gradient g xt, E₀⟫_ℝ| * t ^ 2 ≤
            -((3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t ^ 3) * ⟪gradient g xt, E₀⟫_ℝ := by
        have hpos_c : 0 ≤ (3 + t) / 2 * t ^ 2 := by positivity
        have h := le_abs_self ⟪gradient g xt, E₀⟫_ℝ
        have hm := mul_le_mul_of_nonneg_left h hpos_c
        nlinarith
      linarith
    have hdiv := le_of_mul_le_mul_right hcomb (sq_pos_of_pos ht0)
    linarith
  have hcont_fn : Continuous fun t : ℝ ↦
      2 * γ - L - (3 + t) * |⟪gradient g (x₀ + t • E₀), E₀⟫_ℝ| := by
    have hpath : Continuous fun t : ℝ ↦ gradient g (x₀ + t • E₀) :=
      hg_lip.continuous_grad.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hin : Continuous fun t : ℝ ↦ |⟪gradient g (x₀ + t • E₀), E₀⟫_ℝ| :=
      (hpath.inner continuous_const).abs
    exact (continuous_const.sub ((continuous_const.add continuous_id).mul hin))
  have hlim := le_of_tendsto hcont_fn.continuousWithinAt hev
  simp only [zero_smul, add_zero] at hlim
  have hG0_le : |⟪gradient g x₀, E₀⟫_ℝ| ≤ symGradBound ε g := by
    rw [← hxP]
    conv_lhs =>
      arg 1; rw [real_inner_comm, frob_inner_mul_left, real_inner_comm,
        ← frob_inner_symPart_of_isSymm (x₀ᵀ * gradient g x₀) hP_sym]
    exact ((abs_real_inner_le_norm _ P₀).trans_eq (by rw [hP_norm, mul_one])).trans
      (norm_symPart_mul_gradient_le_symGradBound hg_lip.continuous_grad hx₀_safe)
  linarith

/-- Consequence $\gamma \le 4 L'$ when $1 \le r \le d$, $0 < \epsilon < \frac{3}{4}$, $\lambda > 0$,
and $\gamma \ge \gamma_{\mathrm{lb}}$. -/
theorem gamma_le_four_mul_combinedLip_of_pos_rank {n d r : ℕ} {L G ε lam γ : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hr : 1 ≤ r) (hd : r ≤ d) (hε : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) :
    γ ≤ 4 * combinedLip L γ lam ε f := by
  have hγ_pos : 0 < γ := gamma_pos hsm hε34 hlam hγ
  have hε1 : ε < 1 := by linarith
  set Lp := combinedLip L γ lam ε f
  set s := symGradBound ε (globalObj f)
  have hL : 0 < L := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).1
  have hL_le : L ≤ Lp :=
    (le_gradLipBound L ε (globalObj f)).trans (gradLipBound_le_combinedLip L γ lam ε f)
  have hmerit_le : 2 * γ - L - 3 * s ≤ Lp :=
    (two_mul_gamma_sub_le_meritSmoothConst hsm hhess hr hd hε hε1 hγ_pos.le).trans
      (meritSmoothConst_le_combinedLip L γ lam ε f)
  have hs_le : L * (1 - ε) + 3 * s ≤ (3 - 4 * ε) / 2 * γ := by
    rw [gammaLowerBound_def] at hγ
    have hnn : 0 ≤ gradLipBound L ε (globalObj f) ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos hlam (by linarith)).le)
    have hpos_den : 0 < 3 - 4 * ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hγ (show 0 ≤ (3 - 4 * ε) / 2 by positivity)
    have hlhs : (3 - 4 * ε) / 2 *
        (2 / (3 - 4 * ε) * (L * (1 - ε) + 3 * s +
          gradLipBound L ε (globalObj f) ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))) =
        L * (1 - ε) + 3 * s +
          gradLipBound L ε (globalObj f) ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))) := by
      field_simp [hpos_den.ne']
    rw [hlhs] at hmul
    linarith
  nlinarith

end Papers.arxiv_2405_11590

end

end
