module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.MeritGeometry

import TauCeti.Analysis.Calculus.Gradient

/-!
# Merit Function Calculus, Penalty Smoothness, and Landing Lipschitzness (`arXiv:2405.11590v2`)

This module establishes the Euclidean differential calculus on `Matrix (Fin d) (Fin r) ℝ`,
infimal modulus attainment for `IsSmoothOnWith` and `IsJointLipOnWith`, closed-form gradients of
`quarticPenalty`, `meritAux`, `meritFunc`, and `globalObj`, and the joint Lipschitz continuity
and tangential-normal orthogonality of `landingField` from Section 3.3 and the Appendix of
`arXiv:2405.11590v2`.

## Main declarations

* Infimal smoothness and joint Lipschitz moduli: `IsSmoothOnWith.mono`, `smoothConstOn_le`,
  `isSmoothOnWith_sInf`, `IsJointLipOnWith.mono`, `jointLipConstOn_le`, `isJointLipOnWith_sInf`.
* Euclidean matrix calculus bridges (`DifferentiableAt`, `HasGradientAt`, `ContDiff`):
  `differentiableAt_of_hasGradientAt`, `hasGradientAt_add`, `hasGradientAt_const_smul`,
  `hasGradientAt_sum`, `norm_fderiv_gradient_apply_le`.
* Quartic penalty and merit function gradients (`\eqref{eq:nablaL}`):
  `hasGradientAt_quarticPenalty`, `differentiable_quarticPenalty`, `gradient_quarticPenalty`,
  `quarticPenalty_isSmoothOnWith`, `meritAux_eq_neg_half_inner`, `hasGradientAt_meritAux`,
  `gradient_meritAux`, `hasGradientAt_meritFunc`, `gradient_meritFunc`,
  `gradient_meritFunc_on_stiefel`.
* Global objective averaging, boundedness, and landing-field properties:
  `hasGradientAt_globalObj`, `gradient_globalObj`, `globalObj_hasLipschitzGrad`,
  `relGrad_globalObj`, `landingField_globalObj`, `norm_relGrad_globalObj_le`,
  `symGradBound_nonneg`, `gradNormBound_nonneg`, `le_gradLipBound`,
  `norm_symPart_mul_gradient_le_symGradBound`, `norm_gradient_le_gradNormBound`,
  `norm_gradient_le_gradLipBound`, `inner_relGrad_quarticPenaltyGrad_eq_zero`,
  `norm_landingField_sq`, `landingField_isJointLipOnWith`,
  `landingField_isJointLipOnWith_combinedLip`.

## Source correspondence

* Merit function gradient on Stiefel (`root.tex:344-346`):
  `gradient_meritFunc_on_stiefel`.
* Landing field orthogonality and joint Lipschitz continuity (`appendix.tex:8-11`):
  `inner_relGrad_quarticPenaltyGrad_eq_zero`, `norm_landingField_sq`,
  `landingField_isJointLipOnWith`, `landingField_isJointLipOnWith_combinedLip`.
* Global objective gradient averaging and relative gradient bound (`root.tex:293-302`):
  `globalObj_hasLipschitzGrad`, `norm_relGrad_globalObj_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Frobenius Inner-Product Helpers and Infimal Smoothness Moduli -/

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

private lemma frob_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frob_inner_eq_trace, frob_inner_eq_trace, Matrix.transpose_transpose,
    ← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm]

private lemma frob_inner_skew_symm {n : Type*} [Fintype n] {K S : Matrix n n ℝ}
    (hK : Kᵀ = -K) (hS : S.IsSymm) : ⟪K, S⟫_ℝ = 0 := by
  rw [← (Matrix.skewPart_eq_self_iff K).mpr hK, ← (Matrix.symPart_eq_self_iff S).mpr hS,
    real_inner_comm, Matrix.frobenius_inner_symPart_skewPart]

private lemma frob_inner_symPart_of_isSymm {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : ⟪M.symPart, S⟫_ℝ = ⟪M, S⟫_ℝ := by
  conv_rhs => rw [← Matrix.symPart_add_skewPart M]
  rw [inner_add_left, frob_inner_skew_symm (Matrix.transpose_skewPart M) hS, add_zero]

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

/-- Monotonicity of `IsSmoothOnWith` in the smoothness modulus. -/
theorem IsSmoothOnWith.mono {d r : ℕ} {K₁ K₂ : ℝ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (h : IsSmoothOnWith K₁ U g) (hle : K₁ ≤ K₂) :
    IsSmoothOnWith K₂ U g := by
  rw [isSmoothOnWith_def] at h ⊢
  refine ⟨h.1.trans hle, h.2.1, fun x hx y hy ↦ (h.2.2.1 x hx y hy).trans ?_,
    fun x hx y hy ↦ (h.2.2.2 x hx y hy).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Every valid smoothness modulus on `U` upper-bounds `smoothConstOn U g`. -/
theorem smoothConstOn_le {d r : ℕ} {K : ℝ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (h : IsSmoothOnWith K U g) :
    smoothConstOn U g ≤ K := by
  rw [smoothConstOn_def]
  exact csInf_le ⟨0, fun _ hM ↦ (isSmoothOnWith_def _ _ _).mp hM |>.1⟩ h

/-- Whenever `g` admits a finite smoothness modulus on `U`, `smoothConstOn U g` attains
`IsSmoothOnWith (smoothConstOn U g) U g`. -/
theorem isSmoothOnWith_sInf {d r : ℕ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hex : ∃ K, IsSmoothOnWith K U g) :
    IsSmoothOnWith (smoothConstOn U g) U g := by
  have hex' := hex
  obtain ⟨K₀, hK₀⟩ := hex'
  rw [isSmoothOnWith_def, smoothConstOn_def]
  refine ⟨le_csInf hex fun K hK ↦ ((isSmoothOnWith_def _ _ _).mp hK).1,
    ((isSmoothOnWith_def _ _ _).mp hK₀).2.1, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]; simp
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hex fun K hK ↦
        (div_le_iff₀ hpos).mpr (((isSmoothOnWith_def _ _ _).mp hK).2.2.1 x hx y hy)
  · rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]; simp
    · have hsq : 0 < ‖y - x‖ ^ 2 / 2 := by positivity
      rw [show sInf {K | IsSmoothOnWith K U g} / 2 * ‖y - x‖ ^ 2 =
        sInf {K | IsSmoothOnWith K U g} * (‖y - x‖ ^ 2 / 2) by ring, ← div_le_iff₀ hsq]
      refine le_csInf hex fun K hK ↦ (div_le_iff₀ hsq).mpr ?_
      linarith [((isSmoothOnWith_def _ _ _).mp hK).2.2.2 x hx y hy]

/-- Monotonicity of `IsJointLipOnWith` in the Lipschitz modulus. -/
theorem IsJointLipOnWith.mono {n d r : ℕ} {K₁ K₂ : ℝ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    {Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (h : IsJointLipOnWith K₁ U F Fi) (hle : K₁ ≤ K₂) :
    IsJointLipOnWith K₂ U F Fi := by
  rw [isJointLipOnWith_def] at h ⊢
  refine ⟨h.1.trans hle,
    fun x hx y hy ↦ (h.2.1 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    fun i x hx y hy ↦ (h.2.2 i x hx y hy).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

/-- Every valid joint Lipschitz modulus on `U` upper-bounds `jointLipConstOn U F Fi`. -/
theorem jointLipConstOn_le {n d r : ℕ} {K : ℝ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    {Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (h : IsJointLipOnWith K U F Fi) :
    jointLipConstOn U F Fi ≤ K := by
  rw [jointLipConstOn_def]
  exact csInf_le ⟨0, fun _ hM ↦ ((isJointLipOnWith_def _ _ _ _).mp hM).1⟩ h

/-- Whenever `(F, Fi)` admits a finite joint Lipschitz modulus on `U`, `jointLipConstOn U F Fi`
attains `IsJointLipOnWith (jointLipConstOn U F Fi) U F Fi`. -/
theorem isJointLipOnWith_sInf {n d r : ℕ} {U : Set (Matrix (Fin d) (Fin r) ℝ)}
    {F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    {Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hex : ∃ K, IsJointLipOnWith K U F Fi) :
    IsJointLipOnWith (jointLipConstOn U F Fi) U F Fi := by
  rw [isJointLipOnWith_def, jointLipConstOn_def]
  refine ⟨le_csInf hex fun K hK ↦ ((isJointLipOnWith_def _ _ _ _).mp hK).1,
    fun x hx y hy ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]; simp
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hex fun K hK ↦
        (div_le_iff₀ hpos).mpr (((isJointLipOnWith_def _ _ _ _).mp hK).2.1 x hx y hy)
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]; simp
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hex fun K hK ↦
        (div_le_iff₀ hpos).mpr (((isJointLipOnWith_def _ _ _ _).mp hK).2.2 i x hx y hy)

/-! ### 2. Euclidean Space Calculus Bridges -/

private def matToEuc (d r : ℕ) (x : Matrix (Fin d) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin r) :=
  WithLp.toLp 2 fun ij ↦ x ij.1 ij.2

private def eucToMat (d r : ℕ) (w : EuclideanSpace ℝ (Fin d × Fin r)) :
    Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ w.ofLp (i, j)

@[simp]
private lemma eucToMat_matToEuc (d r : ℕ) (x : Matrix (Fin d) (Fin r) ℝ) :
    eucToMat d r (matToEuc d r x) = x := by
  ext i j; rfl

@[simp]
private lemma matToEuc_eucToMat (d r : ℕ) (w : EuclideanSpace ℝ (Fin d × Fin r)) :
    matToEuc d r (eucToMat d r w) = w := by
  ext ij; rfl

private lemma matToEuc_sub (d r : ℕ) (x y : Matrix (Fin d) (Fin r) ℝ) :
    matToEuc d r (x - y) = matToEuc d r x - matToEuc d r y := by
  ext ij; rfl

private lemma norm_matToEuc (d r : ℕ) (x : Matrix (Fin d) (Fin r) ℝ) :
    ‖matToEuc d r x‖ = ‖x‖ := by
  have hsq : ‖matToEuc d r x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [matToEuc, Real.norm_eq_abs, sq]
  nlinarith [norm_nonneg (matToEuc d r x), norm_nonneg x]

private lemma norm_eucToMat (d r : ℕ) (w : EuclideanSpace ℝ (Fin d × Fin r)) :
    ‖eucToMat d r w‖ = ‖w‖ := by
  rw [← norm_matToEuc, matToEuc_eucToMat]

private lemma inner_matToEuc (d r : ℕ) (x y : Matrix (Fin d) (Fin r) ℝ) :
    ⟪matToEuc d r x, matToEuc d r y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matToEuc, mul_comm]

private lemma inner_eucToMat (d r : ℕ) (u v : EuclideanSpace ℝ (Fin d × Fin r)) :
    ⟪eucToMat d r u, eucToMat d r v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← inner_matToEuc, matToEuc_eucToMat, matToEuc_eucToMat]

private def matToEucCLE (d r : ℕ) :
    Matrix (Fin d) (Fin r) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin d × Fin r) where
  toFun := matToEuc d r
  map_add' _ _ := by ext ij; rfl
  map_smul' _ _ := by ext ij; rfl
  invFun := eucToMat d r
  left_inv := eucToMat_matToEuc d r
  right_inv := matToEuc_eucToMat d r
  continuous_toFun := (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← matToEuc_sub, norm_matToEuc]).continuous
  continuous_invFun := (Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← norm_matToEuc d r]
    congr 1).continuous

@[simp]
private lemma matToEucCLE_apply (d r : ℕ) (x : Matrix (Fin d) (Fin r) ℝ) :
    matToEucCLE d r x = matToEuc d r x := rfl

@[simp]
private lemma matToEucCLE_symm_apply (d r : ℕ) (w : EuclideanSpace ℝ (Fin d × Fin r)) :
    (matToEucCLE d r).symm w = eucToMat d r w := rfl

private lemma contDiff_eucToMat (d r : ℕ) (n : WithTop ℕ∞) :
    let _ : SeminormedAddCommGroup (Matrix (Fin d) (Fin r) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin d) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
    ContDiff ℝ n (eucToMat d r) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin d) (Fin r) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin d) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let L : EuclideanSpace ℝ (Fin d × Fin r) →L[ℝ] Matrix (Fin d) (Fin r) ℝ :=
    LinearMap.mkContinuous
      { toFun := eucToMat d r
        map_add' := fun _ _ ↦ by ext i j; rfl
        map_smul' := fun _ _ ↦ by ext i j; rfl }
      1 (fun w ↦ by rw [one_mul]; exact (norm_eucToMat d r w).le)
  exact L.contDiff

private lemma hasGradientAt_iff_euc {d r : ℕ} {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    {g' x : Matrix (Fin d) (Fin r) ℝ} :
    HasGradientAt g g' x ↔
      HasGradientAt (fun w ↦ g (eucToMat d r w)) (matToEuc d r g') (matToEuc d r x) := by
  rw [hasGradientAt_iff_isLittleO, hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff,
    Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    have hcont : Tendsto (eucToMat d r) (𝓝 (matToEuc d r x)) (𝓝 x) := by
      have hc0 := (matToEucCLE d r).symm.continuous.continuousAt (x := matToEuc d r x)
      rw [← eucToMat_matToEuc d r x]
      exact hc0.tendsto
    have hlim := hcont.eventually (h hc)
    refine hlim.mono fun w hw ↦ ?_
    have hinner : ⟪matToEuc d r g', w - matToEuc d r x⟫_ℝ =
        ⟪g', eucToMat d r (w - matToEuc d r x)⟫_ℝ := by
      rw [← inner_matToEuc d r g' (eucToMat d r (w - matToEuc d r x)), matToEuc_eucToMat]
    rw [hinner, ← norm_eucToMat]
    simpa only [Function.comp_apply, eucToMat_matToEuc,
      show eucToMat d r w - x = eucToMat d r (w - matToEuc d r x) by ext i j; rfl] using hw
  · intro h c hc
    have hcont : ContinuousAt (matToEuc d r) x :=
      (matToEucCLE d r).continuous.continuousAt
    have hlim := hcont.tendsto.eventually (h hc)
    refine hlim.mono fun y hy ↦ ?_
    simpa only [Function.comp_apply, eucToMat_matToEuc, ← matToEuc_sub,
      inner_matToEuc, norm_matToEuc] using hy

private lemma gradient_comp_eucToMat {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    gradient g x = eucToMat d r (gradient (fun w ↦ g (eucToMat d r w)) (matToEuc d r x)) := by
  by_cases hd : DifferentiableAt ℝ (fun w ↦ g (eucToMat d r w)) (matToEuc d r x)
  · have hg : HasGradientAt g
        (eucToMat d r (gradient (fun w ↦ g (eucToMat d r w)) (matToEuc d r x))) x :=
      hasGradientAt_iff_euc.mpr (by simpa only [matToEuc_eucToMat] using hd.hasGradientAt)
    exact hg.gradient
  · rw [gradient_eq_zero_of_not_differentiableAt
      (fun hd3 ↦ hd (hasGradientAt_iff_euc.mp hd3.hasGradientAt).differentiableAt),
      gradient_eq_zero_of_not_differentiableAt hd]
    ext i j; rfl

private lemma contDiff_comp_eucToMat {d r : ℕ} {n : WithTop ℕ∞}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin d × Fin r) ↦ g (eucToMat d r w)) :=
  hg.comp (contDiff_eucToMat d r n)

/-- Any function admitting a gradient `g'` at `x` under the Frobenius inner product is Fréchet
differentiable at `x` under the canonical matrix topology and module structure. -/
theorem differentiableAt_of_hasGradientAt {d r : ℕ} {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    {g' x : Matrix (Fin d) (Fin r) ℝ} (h : HasGradientAt g g' x) :
    DifferentiableAt ℝ g x := by
  have hE : HasFDerivAt (fun w ↦ g (eucToMat d r w))
      (innerSL ℝ (matToEuc d r g')) (matToEuc d r x) :=
    (hasGradientAt_iff_euc.mp h).hasFDerivAt
  have hcomp := hE.comp x (matToEucCLE d r).hasFDerivAt
  have hfun : (fun w ↦ g (eucToMat d r w)) ∘ (matToEuc d r) = g := by
    funext y; simp
  rw [hfun] at hcomp
  exact hcomp.differentiableAt

/-- Sum rule for `HasGradientAt` on real matrices with the Frobenius inner product. -/
theorem hasGradientAt_add {d r : ℕ} {g₁ g₂ : Matrix (Fin d) (Fin r) ℝ → ℝ}
    {g₁' g₂' x : Matrix (Fin d) (Fin r) ℝ} (h₁ : HasGradientAt g₁ g₁' x)
    (h₂ : HasGradientAt g₂ g₂' x) :
    HasGradientAt (fun y ↦ g₁ y + g₂ y) (g₁' + g₂') x := by
  rw [hasGradientAt_iff_isLittleO] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [inner_add_left]
  ring

/-- Scalar multiplication rule for `HasGradientAt` on real matrices. -/
theorem hasGradientAt_const_smul {d r : ℕ} (c : ℝ) {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    {g' x : Matrix (Fin d) (Fin r) ℝ} (h : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ c * g y) (c • g') x := by
  rw [hasGradientAt_iff_isLittleO] at h ⊢
  refine (h.const_smul_left c).congr'
    (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Pi.smul_apply, smul_eq_mul, frob_inner_smul_left]
  ring

/-- Finite sum rule for `HasGradientAt` on real matrices. -/
theorem hasGradientAt_sum {ι : Type*} {d r : ℕ} (s : Finset ι)
    {g : ι → Matrix (Fin d) (Fin r) ℝ → ℝ} {g' : ι → Matrix (Fin d) (Fin r) ℝ}
    {x : Matrix (Fin d) (Fin r) ℝ} (h : ∀ i ∈ s, HasGradientAt (g i) (g' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, g i y) (∑ i ∈ s, g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasGradientAt_const x (0 : ℝ)
  | insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact hasGradientAt_add (h i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Operator-norm bound `‖fderiv ℝ (gradient g) x v‖ ≤ L * ‖v‖` for a `C^2` function `g` with
`L`-Lipschitz gradient. -/
theorem norm_fderiv_gradient_apply_le {d r : ℕ} {L : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_lip : TauCeti.HasLipschitzGrad L g (gradient g))
    (x v : Matrix (Fin d) (Fin r) ℝ) :
    ‖fderiv ℝ (gradient g) x v‖ ≤ L * ‖v‖ := by
  set gE : EuclideanSpace ℝ (Fin d × Fin r) → ℝ := fun w ↦ g (eucToMat d r w)
  have hgE_c2 : ContDiff ℝ 2 gE := contDiff_comp_eucToMat hg_c2
  have hgradE_c1 : ContDiff ℝ 1 (gradient gE) :=
    hgE_c2.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgradE_fd : HasFDerivAt (gradient gE) (fderiv ℝ (gradient gE) (matToEuc d r x))
      (matToEuc d r x) :=
    (hgradE_c1.differentiable one_ne_zero (matToEuc d r x)).hasFDerivAt
  have hgrad_fun : ⇑(matToEucCLE d r).symm ∘ gradient gE ∘ ⇑(matToEucCLE d r) = gradient g := by
    ext y a b
    simp only [Function.comp_apply, matToEucCLE_symm_apply, matToEucCLE_apply]
    rw [gradient_comp_eucToMat g y]
  have hgrad_fd : HasFDerivAt (gradient g)
      ((matToEucCLE d r).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (gradient gE) (matToEuc d r x)).comp
          (matToEucCLE d r).toContinuousLinearMap)) x := by
    have hcomp := (matToEucCLE d r).symm.hasFDerivAt.comp x
      (hgradE_fd.comp x (matToEucCLE d r).hasFDerivAt)
    change HasFDerivAt (⇑(matToEucCLE d r).symm ∘ gradient gE ∘ ⇑(matToEucCLE d r)) _ x at hcomp
    rwa [hgrad_fun] at hcomp
  have hfd_val : fderiv ℝ (gradient g) x v =
      eucToMat d r (fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r v)) := by
    rw [hgrad_fd.fderiv]; rfl
  have hd : HasDerivAt (fun t : ℝ ↦ gradient gE (matToEuc d r x + t • matToEuc d r v))
      (fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r v)) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ matToEuc d r x + t • matToEuc d r v)
        (matToEuc d r v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (matToEuc d r v)).const_add (matToEuc d r x)
    have hfx : HasFDerivAt (gradient gE) (fderiv ℝ (gradient gE) (matToEuc d r x))
        (matToEuc d r x + (0 : ℝ) • matToEuc d r v) := by simpa using hgradE_fd
    simpa [Function.comp_def] using hfx.comp_hasDerivAt (0 : ℝ) hp
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).norm
  have harg0 : matToEuc d r x + (0 : ℝ) • matToEuc d r v = matToEuc d r x := by simp
  simp only [zero_add, harg0] at hlim
  rw [hfd_val, norm_eucToMat]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hgrad_x : gradient gE (matToEuc d r x) = matToEuc d r (gradient g x) := by
    rw [gradient_comp_eucToMat g x, matToEuc_eucToMat]
  have hgrad_xt : gradient gE (matToEuc d r x + t • matToEuc d r v) =
      matToEuc d r (gradient g (x + t • v)) := by
    have harg : matToEuc d r (x + t • v) = matToEuc d r x + t • matToEuc d r v := by
      ext ij; rfl
    rw [← harg, gradient_comp_eucToMat g (x + t • v), matToEuc_eucToMat]
  rw [hgrad_xt, hgrad_x, ← matToEuc_sub, norm_matToEuc]
  have hlip := hg_lip.lipschitz (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  calc |t|⁻¹ * ‖gradient g (x + t • v) - gradient g x‖
      ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) := mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = L * ‖v‖ := by field_simp [ht_pos.ne']

/-! ### 3. Quartic Penalty Smoothness and Merit Function Gradients -/

private lemma quarticPenalty_taylor_eq {d r : ℕ} (x v : Matrix (Fin d) (Fin r) ℝ) :
    quarticPenalty (x + v) - quarticPenalty x - ⟪quarticPenaltyGrad x, v⟫_ℝ =
      (1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ +
        (1 / 4 : ℝ) * ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ^ 2 := by
  set Δ : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
  set E : Matrix (Fin r) (Fin r) ℝ := xᵀ * v + vᵀ * x + vᵀ * v
  have hadd : (x + v)ᵀ * (x + v) - 1 = Δ + E := by
    simp only [Δ, E, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hsym : Δᵀ = Δ := by simp [Δ, Matrix.transpose_sub, Matrix.transpose_mul]
  have hlin : ⟪Δ, xᵀ * v + vᵀ * x⟫_ℝ = 2 * ⟪quarticPenaltyGrad x, v⟫_ℝ := by
    have htr : ⟪Δ, vᵀ * x⟫_ℝ = ⟪Δ, xᵀ * v⟫_ℝ := by
      rw [← frob_inner_transpose Δ (vᵀ * x), hsym, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [inner_add_right, htr, quarticPenaltyGrad_def, frob_inner_mul_left]
    ring
  rw [quarticPenalty_def, quarticPenalty_def, hadd, norm_add_sq_real]
  have hE : ⟪Δ, E⟫_ℝ = ⟪Δ, xᵀ * v + vᵀ * x⟫_ℝ + ⟪Δ, vᵀ * v⟫_ℝ := inner_add_right _ _ _
  rw [hE, hlin]
  ring

/-- The quartic orthogonality penalty $p(x) = \frac{1}{4}\|x^\top x - I_r\|_{\mathrm{F}}^2$ has
Euclidean gradient `quarticPenaltyGrad x = x * (xᵀ * x - 1)` at every
$x \in \mathbb{R}^{d\times r}$. -/
theorem hasGradientAt_quarticPenalty {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt quarticPenalty (quarticPenaltyGrad x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := (1 / 2 : ℝ) * ‖xᵀ * x - 1‖ + (1 / 4 : ℝ) * (2 * ‖x‖ + 1) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min 1 (c / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin r) ℝ) hδ_pos] with v hv
  rw [mem_ball_zero_iff] at hv
  have hv1 : ‖v‖ ≤ 1 := hv.le.trans (min_le_left _ _)
  have hvC : C * ‖v‖ ≤ c :=
    (mul_le_mul_of_nonneg_left (hv.le.trans (min_le_right 1 (c / C))) hC_pos.le).trans_eq
      (mul_div_cancel₀ c hC_pos.ne')
  rw [quarticPenalty_taylor_eq, Real.norm_eq_abs]
  have h1 : |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖xᵀ * x - 1‖ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hvv : ‖vᵀ * v‖ ≤ ‖v‖ ^ 2 :=
      (frob_norm_mul_le vᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
    have hcs := (abs_real_inner_le_norm (xᵀ * x - 1) (vᵀ * v)).trans
      (mul_le_mul_of_nonneg_left hvv (norm_nonneg _))
    linarith
  have hE : ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ≤ (2 * ‖x‖ + 1) * ‖v‖ := by
    have ha : ‖xᵀ * v‖ ≤ ‖x‖ * ‖v‖ :=
      (frob_norm_mul_le xᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have hb : ‖vᵀ * x‖ ≤ ‖x‖ * ‖v‖ := by
      rw [← Matrix.frobenius_norm_transpose (vᵀ * x), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      exact ha
    have hc' : ‖vᵀ * v‖ ≤ 1 * ‖v‖ := by
      calc ‖vᵀ * v‖ ≤ ‖v‖ * ‖v‖ :=
            (frob_norm_mul_le vᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose])
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hv1 (norm_nonneg v)
    linarith [norm_add_le (xᵀ * v + vᵀ * x) (vᵀ * v), norm_add_le (xᵀ * v) (vᵀ * x)]
  have h2 : (1 / 4 : ℝ) * ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ^ 2 ≤
      (1 / 4 : ℝ) * (2 * ‖x‖ + 1) ^ 2 * ‖v‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hE 2
    rw [mul_pow] at hsq
    linarith
  have hnn2 : (0 : ℝ) ≤ (1 / 4 : ℝ) * ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ^ 2 := by positivity
  calc |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ + (1 / 4 : ℝ) * ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ^ 2|
      ≤ |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ| + (1 / 4 : ℝ) * ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ^ 2 :=
        (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hnn2])
    _ ≤ C * ‖v‖ ^ 2 := by simp only [C]; nlinarith [sq_nonneg ‖v‖]
    _ = (C * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hvC (norm_nonneg v)

/-- `quarticPenalty` is everywhere Fréchet differentiable on `Matrix (Fin d) (Fin r) ℝ`. -/
theorem differentiable_quarticPenalty {d r : ℕ} :
    Differentiable ℝ (quarticPenalty : Matrix (Fin d) (Fin r) ℝ → ℝ) := fun x ↦
  differentiableAt_of_hasGradientAt (hasGradientAt_quarticPenalty x)

@[simp]
theorem gradient_quarticPenalty {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    gradient quarticPenalty x = quarticPenaltyGrad x := by
  exact (hasGradientAt_quarticPenalty x).gradient

private lemma quarticPenaltyGrad_diff_id {d r : ℕ} (x y : Matrix (Fin d) (Fin r) ℝ) :
    let m := (1 / 2 : ℝ) • (x + y)
    let w := (1 / 2 : ℝ) • (x - y)
    x * (xᵀ * x - 1) - y * (yᵀ * y - 1) =
      (2 : ℝ) • (w * (mᵀ * m + wᵀ * w - 1) + m * (mᵀ * w + wᵀ * m)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : ∀ k : Fin r,
      (x i k * (∑ a : Fin d, x a k * x a j - if k = j then 1 else 0)) -
      (y i k * (∑ a : Fin d, y a k * y a j - if k = j then 1 else 0)) =
      2 * ((((1 / 2 : ℝ) * (x i k - y i k)) *
          ((∑ a : Fin d, ((1 / 2 : ℝ) * (x a k + y a k)) * ((1 / 2 : ℝ) * (x a j + y a j))) +
           (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k - y a k)) * ((1 / 2 : ℝ) * (x a j - y a j))) -
           if k = j then 1 else 0)) +
        (((1 / 2 : ℝ) * (x i k + y i k)) *
          ((∑ a : Fin d, ((1 / 2 : ℝ) * (x a k + y a k)) * ((1 / 2 : ℝ) * (x a j - y a j))) +
           (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k - y a k)) * ((1 / 2 : ℝ) * (x a j + y a j)))))) := by
    intro k
    have hs1 : (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k + y a k)) * ((1 / 2 : ℝ) * (x a j + y a j))) +
        (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k - y a k)) * ((1 / 2 : ℝ) * (x a j - y a j))) =
        (1 / 2 : ℝ) * ∑ a : Fin d, (x a k * x a j + y a k * y a j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hs2 : (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k + y a k)) * ((1 / 2 : ℝ) * (x a j - y a j))) +
        (∑ a : Fin d, ((1 / 2 : ℝ) * (x a k - y a k)) * ((1 / 2 : ℝ) * (x a j + y a j))) =
        (1 / 2 : ℝ) * ∑ a : Fin d, (x a k * x a j - y a k * y a j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hs1, hs2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    split_ifs <;> ring
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hsum k

private lemma gram_avg_identity {d r : ℕ} (x y : Matrix (Fin d) (Fin r) ℝ) :
    let m := (1 / 2 : ℝ) • (x + y)
    let w := (1 / 2 : ℝ) • (x - y)
    mᵀ * m + wᵀ * w - 1 = (1 / 2 : ℝ) • ((xᵀ * x - 1) + (yᵀ * y - 1)) := by
  ext j₁ j₂
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Matrix.one_apply]
  have hsum : (∑ k : Fin d, (1 / 2 * (x k j₁ + y k j₁)) * (1 / 2 * (x k j₂ + y k j₂))) +
      (∑ k : Fin d, (1 / 2 * (x k j₁ - y k j₁)) * (1 / 2 * (x k j₂ - y k j₂))) =
      1 / 2 * ((∑ k : Fin d, x k j₁ * x k j₂) + ∑ k : Fin d, y k j₁ * y k j₂) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- For $0 \le \epsilon < 1$, `quarticPenalty` is $(2 + 3\epsilon)$-smooth on
`safetyRegion d r ε`. -/
theorem quarticPenalty_isSmoothOnWith {d r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsSmoothOnWith (2 + 3 * ε) (safetyRegion d r ε) quarticPenalty := by
  rw [isSmoothOnWith_def]
  refine ⟨by linarith, fun x _ ↦ differentiable_quarticPenalty x,
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [gradient_quarticPenalty, gradient_quarticPenalty, quarticPenaltyGrad_def,
      quarticPenaltyGrad_def]
    set m : Matrix (Fin d) (Fin r) ℝ := (1 / 2 : ℝ) • (x + y)
    set w : Matrix (Fin d) (Fin r) ℝ := (1 / 2 : ℝ) • (x - y)
    set Δx : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
    set Δy : Matrix (Fin r) (Fin r) ℝ := yᵀ * y - 1
    have hdiff_id : x * Δx - y * Δy =
        (2 : ℝ) • (w * ((1 / 2 : ℝ) • (Δx + Δy)) + m * (mᵀ * w + wᵀ * m)) := by
      have h1 := quarticPenaltyGrad_diff_id x y
      have h2 := gram_avg_identity x y
      dsimp only at h1 h2
      rwa [h2] at h1
    have hm_spec : Matrix.spectralNorm m ≤ Real.sqrt (1 + ε) := by
      have h1 := Matrix.spectralNorm_add_le x y
      have hx_sp := spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hx
      have hy_sp := spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hy
      simp only [m, Matrix.spectralNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have ht1 : ‖w * ((1 / 2 : ℝ) • (Δx + Δy))‖ ≤ ε * ‖w‖ := by
      have hd : ‖(1 / 2 : ℝ) • (Δx + Δy)‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le Δx Δy, mem_safetyRegion_iff.mp hx, mem_safetyRegion_iff.mp hy]
      exact (frob_norm_mul_le w _).trans
        ((mul_le_mul_of_nonneg_left hd (norm_nonneg w)).trans_eq (mul_comm _ _))
    have ht2 : ‖m * (mᵀ * w + wᵀ * m)‖ ≤ 2 * (1 + ε) * ‖w‖ := by
      have hmw : ‖mᵀ * w‖ ≤ Real.sqrt (1 + ε) * ‖w‖ :=
        (Matrix.frobenius_norm_mul_le_spectralNorm_mul mᵀ w).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [Matrix.spectralNorm_transpose] using hm_spec) (norm_nonneg w))
      have hwm : ‖wᵀ * m‖ ≤ Real.sqrt (1 + ε) * ‖w‖ := by
        rw [← Matrix.frobenius_norm_transpose (wᵀ * m), Matrix.transpose_mul,
          Matrix.transpose_transpose]
        exact hmw
      calc ‖m * (mᵀ * w + wᵀ * m)‖
          ≤ Matrix.spectralNorm m * ‖mᵀ * w + wᵀ * m‖ :=
            Matrix.frobenius_norm_mul_le_spectralNorm_mul m _
        _ ≤ Real.sqrt (1 + ε) * (2 * Real.sqrt (1 + ε) * ‖w‖) :=
            mul_le_mul hm_spec (by linarith [norm_add_le (mᵀ * w) (wᵀ * m)])
              (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (1 + ε) ^ 2 * ‖w‖ := by ring
        _ = 2 * (1 + ε) * ‖w‖ := by rw [Real.sq_sqrt (by linarith)]
    have hw_norm : 2 * ‖w‖ = ‖x - y‖ := by
      simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      ring
    rw [hdiff_id, norm_smul, Real.norm_of_nonneg zero_le_two]
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    nlinarith
  · rw [gradient_quarticPenalty]
    set v : Matrix (Fin d) (Fin r) ℝ := y - x
    set m : Matrix (Fin d) (Fin r) ℝ := (1 / 2 : ℝ) • (x + y)
    have hy_eq : y = x + v := by simp [v]
    have hrem := quarticPenalty_taylor_eq x v
    rw [← hy_eq] at hrem
    have hE_eq : xᵀ * v + vᵀ * x + vᵀ * v = mᵀ * v + vᵀ * m := by
      ext j₁ j₂
      simp only [v, m, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hm_spec : Matrix.spectralNorm m ≤ Real.sqrt (1 + ε) := by
      have h1 := Matrix.spectralNorm_add_le x y
      simp only [m, Matrix.spectralNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith [spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hx,
        spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hy]
    have hmv : ‖mᵀ * v + vᵀ * m‖ ≤ 2 * Real.sqrt (1 + ε) * ‖v‖ := by
      have h1 : ‖mᵀ * v‖ ≤ Real.sqrt (1 + ε) * ‖v‖ :=
        (Matrix.frobenius_norm_mul_le_spectralNorm_mul mᵀ v).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [Matrix.spectralNorm_transpose] using hm_spec) (norm_nonneg v))
      have h2 : ‖vᵀ * m‖ ≤ Real.sqrt (1 + ε) * ‖v‖ := by
        rw [← Matrix.frobenius_norm_transpose (vᵀ * m), Matrix.transpose_mul,
          Matrix.transpose_transpose]
        exact h1
      linarith [norm_add_le (mᵀ * v) (vᵀ * m)]
    have hq1 : |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ| ≤ (1 / 2 : ℝ) * ε * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hvv : ‖vᵀ * v‖ ≤ ‖v‖ ^ 2 :=
        (frob_norm_mul_le vᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
      have hcs := (abs_real_inner_le_norm (xᵀ * x - 1) (vᵀ * v)).trans
        (mul_le_mul (mem_safetyRegion_iff.mp hx) hvv (norm_nonneg _) hε0)
      linarith
    have hq2 : (1 / 4 : ℝ) * ‖mᵀ * v + vᵀ * m‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hsq
      linarith
    have hnn2 : (0 : ℝ) ≤ (1 / 4 : ℝ) * ‖mᵀ * v + vᵀ * m‖ ^ 2 := by positivity
    rw [hrem, hE_eq]
    calc |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ + (1 / 4 : ℝ) * ‖mᵀ * v + vᵀ * m‖ ^ 2|
        ≤ |(1 / 2 : ℝ) * ⟪xᵀ * x - 1, vᵀ * v⟫_ℝ| + (1 / 4 : ℝ) * ‖mᵀ * v + vᵀ * m‖ ^ 2 :=
          (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hnn2])
      _ ≤ (2 + 3 * ε) / 2 * ‖v‖ ^ 2 := by linarith

/-- Equivalent inner-product representation
$h(x) = -\frac{1}{2}\langle \nabla g(x), \nabla p(x)\rangle$ of `meritAux`. -/
theorem meritAux_eq_neg_half_inner {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    meritAux g x = -(1 / 2 : ℝ) * ⟪gradient g x, quarticPenaltyGrad x⟫_ℝ := by
  have hsym : (xᵀ * x - 1 : Matrix (Fin r) (Fin r) ℝ).IsSymm := by
    rw [Matrix.IsSymm]; simp [Matrix.transpose_sub, Matrix.transpose_mul]
  rw [meritAux_def, frob_inner_symPart_of_isSymm _ hsym, quarticPenaltyGrad_def]
  congr 1
  calc ⟪xᵀ * gradient g x, xᵀ * x - 1⟫_ℝ
      = ⟪xᵀ * x - 1, xᵀ * gradient g x⟫_ℝ := real_inner_comm _ _
    _ = ⟪x * (xᵀ * x - 1), gradient g x⟫_ℝ := (frob_inner_mul_left _ _ _).symm
    _ = ⟪gradient g x, x * (xᵀ * x - 1)⟫_ℝ := real_inner_comm _ _

private def quarticPenaltyGradLin {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ →L[ℝ] Matrix (Fin d) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v * (xᵀ * x - 1) + x * (xᵀ * v + vᵀ * x)
      map_add' := fun u v ↦ by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
        abel
      map_smul' := fun c v ↦ by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply]
        rw [← smul_add c (xᵀ * v), Matrix.mul_smul, ← smul_add c] }

private lemma hasFDerivAt_pE {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d × Fin r) ↦
        matToEuc d r (quarticPenaltyGrad (eucToMat d r w)))
      ((matToEucCLE d r).toContinuousLinearMap.comp
        ((quarticPenaltyGradLin x).comp (matToEucCLE d r).symm.toContinuousLinearMap))
      (matToEuc d r x) := by
  set pE : EuclideanSpace ℝ (Fin d × Fin r) → EuclideanSpace ℝ (Fin d × Fin r) :=
    fun w ↦ matToEuc d r (quarticPenaltyGrad (eucToMat d r w))
  set dpE : EuclideanSpace ℝ (Fin d × Fin r) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin r) :=
    (matToEucCLE d r).toContinuousLinearMap.comp
      ((quarticPenaltyGradLin x).comp (matToEucCLE d r).symm.toContinuousLinearMap)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := 3 * ‖x‖ + 2
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min 1 (c / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d × Fin r)) hδ_pos]
    with dv hdv
  rw [mem_ball_zero_iff] at hdv
  set v : Matrix (Fin d) (Fin r) ℝ := eucToMat d r dv
  have hv_norm : ‖v‖ = ‖dv‖ := norm_eucToMat d r dv
  have hv1 : ‖v‖ ≤ 1 := by rw [hv_norm]; exact hdv.le.trans (min_le_left _ _)
  have hvC : C * ‖v‖ ≤ c :=
    (mul_le_mul_of_nonneg_left (by rw [hv_norm]; exact hdv.le.trans (min_le_right 1 (c / C)))
      hC_pos.le).trans_eq (mul_div_cancel₀ c hC_pos.ne')
  have hrem : quarticPenaltyGrad (x + v) - quarticPenaltyGrad x - quarticPenaltyGradLin x v =
      x * (vᵀ * v) + v * (xᵀ * v + vᵀ * x + vᵀ * v) := by
    rw [quarticPenaltyGrad_def, quarticPenaltyGrad_def]
    change (x + v) * ((x + v)ᵀ * (x + v) - 1) - x * (xᵀ * x - 1) -
      (v * (xᵀ * x - 1) + x * (xᵀ * v + vᵀ * x)) = _
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    abel
  have heq : pE (matToEuc d r x + dv) - pE (matToEuc d r x) - dpE dv =
      matToEuc d r (quarticPenaltyGrad (x + v) - quarticPenaltyGrad x -
        quarticPenaltyGradLin x v) := by
    have harg : eucToMat d r (matToEuc d r x + dv) = x + v := by ext i j; rfl
    simp only [pE, dpE, ContinuousLinearMap.comp_apply, harg, eucToMat_matToEuc]
    ext ij; rfl
  rw [heq, hrem, norm_matToEuc]
  have hvv : ‖vᵀ * v‖ ≤ ‖v‖ ^ 2 :=
    (frob_norm_mul_le vᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
  have hxvv : ‖x * (vᵀ * v)‖ ≤ ‖x‖ * ‖v‖ ^ 2 :=
    (frob_norm_mul_le x _).trans (mul_le_mul_of_nonneg_left hvv (norm_nonneg x))
  have hxv : ‖xᵀ * v‖ ≤ ‖x‖ * ‖v‖ :=
    (frob_norm_mul_le xᵀ v).trans_eq (by rw [Matrix.frobenius_norm_transpose])
  have hvx : ‖vᵀ * x‖ ≤ ‖x‖ * ‖v‖ := by
    rw [← Matrix.frobenius_norm_transpose (vᵀ * x), Matrix.transpose_mul,
      Matrix.transpose_transpose]
    exact hxv
  have hvE : ‖v * (xᵀ * v + vᵀ * x + vᵀ * v)‖ ≤ (2 * ‖x‖ + 1) * ‖v‖ ^ 2 := by
    have hE : ‖xᵀ * v + vᵀ * x + vᵀ * v‖ ≤ (2 * ‖x‖ + 1) * ‖v‖ := by
      have hvv1 : ‖vᵀ * v‖ ≤ 1 * ‖v‖ :=
        hvv.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hv1 (norm_nonneg v))
      linarith [norm_add_le (xᵀ * v + vᵀ * x) (vᵀ * v), norm_add_le (xᵀ * v) (vᵀ * x)]
    exact (frob_norm_mul_le v _).trans
      ((mul_le_mul_of_nonneg_left hE (norm_nonneg v)).trans_eq (by ring))
  calc ‖x * (vᵀ * v) + v * (xᵀ * v + vᵀ * x + vᵀ * v)‖
      ≤ C * ‖v‖ ^ 2 := by
          simp only [C]
          nlinarith [norm_add_le (x * (vᵀ * v)) (v * (xᵀ * v + vᵀ * x + vᵀ * v)), sq_nonneg ‖v‖]
    _ = (C * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖dv‖ := by rw [← hv_norm]; exact mul_le_mul_of_nonneg_right hvC (norm_nonneg v)

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z : E) : InnerProductSpace.toDual ℝ E z = innerSL ℝ z := by
  ext v; rfl

/-- For any $C^2$ objective $g$, `meritAux g` has closed-form Euclidean gradient
$-\frac{1}{2} D(\nabla g)(x)[\nabla p(x)] - \frac{1}{2}\nabla g(x)(x^\top x - I_r) -
x\,\mathrm{sym}(x^\top \nabla g(x))$. -/
theorem hasGradientAt_meritAux {d r : ℕ} {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt (meritAux g)
      (-(1 / 2 : ℝ) • fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) -
        x * (xᵀ * gradient g x).symPart) x := by
  set gE : EuclideanSpace ℝ (Fin d × Fin r) → ℝ := fun w ↦ g (eucToMat d r w)
  have hgE_c2 : ContDiff ℝ 2 gE := contDiff_comp_eucToMat hg
  have hgE_diff : ∀ w, DifferentiableAt ℝ gE w :=
    fun w ↦ (hgE_c2.differentiable (by norm_num) w)
  have hgradE_c1 : ContDiff ℝ 1 (gradient gE) :=
    hgE_c2.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgradE_fd : HasFDerivAt (gradient gE)
      (fderiv ℝ (gradient gE) (matToEuc d r x)) (matToEuc d r x) :=
    (hgradE_c1.differentiable one_ne_zero (matToEuc d r x)).hasFDerivAt
  have hsym_hess := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall hgE_diff) hgradE_fd
  have hgrad_fun : gradient g = ⇑(matToEucCLE d r).symm ∘ gradient gE ∘ ⇑(matToEucCLE d r) := by
    ext y i j
    simp only [Function.comp_apply, matToEucCLE_symm_apply, matToEucCLE_apply]
    exact congr_fun (congr_fun (gradient_comp_eucToMat g y) i) j
  have hgrad_fd_mat : HasFDerivAt (gradient g)
      ((matToEucCLE d r).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (gradient gE) (matToEuc d r x)).comp
          (matToEucCLE d r).toContinuousLinearMap)) x := by
    rw [hgrad_fun]
    exact (matToEucCLE d r).symm.hasFDerivAt.comp x (hgradE_fd.comp x (matToEucCLE d r).hasFDerivAt)
  have hfderiv_eq : ∀ v : Matrix (Fin d) (Fin r) ℝ,
      matToEuc d r (fderiv ℝ (gradient g) x v) =
        fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r v) := fun v ↦ by
    rw [hgrad_fd_mat.fderiv]
    rfl
  set pE : EuclideanSpace ℝ (Fin d × Fin r) → EuclideanSpace ℝ (Fin d × Fin r) :=
    fun w ↦ matToEuc d r (quarticPenaltyGrad (eucToMat d r w))
  have hpE_fd : HasFDerivAt pE
      ((matToEucCLE d r).toContinuousLinearMap.comp
        ((quarticPenaltyGradLin x).comp (matToEucCLE d r).symm.toContinuousLinearMap))
      (matToEuc d r x) := hasFDerivAt_pE x
  have hfdE := (hgradE_fd.inner ℝ hpE_fd).const_mul (-(1 / 2 : ℝ))
  have hfunE : (fun w ↦ -(1 / 2 : ℝ) * ⟪gradient gE w, pE w⟫_ℝ) =
      (fun w ↦ meritAux g (eucToMat d r w)) := by
    ext w
    rw [meritAux_eq_neg_half_inner, ← inner_matToEuc d r (gradient g (eucToMat d r w))
      (quarticPenaltyGrad (eucToMat d r w)), gradient_comp_eucToMat g (eucToMat d r w),
      matToEuc_eucToMat]
    rfl
  rw [hfunE] at hfdE
  rw [hasGradientAt_iff_euc, hasGradientAt_iff_hasFDerivAt]
  refine hfdE.congr_fderiv ?_
  ext dv
  set v : Matrix (Fin d) (Fin r) ℝ := eucToMat d r dv
  have hdv_eq : dv = matToEuc d r v := (matToEuc_eucToMat d r dv).symm
  rw [hdv_eq]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply]
  have hlin_eval :
      ((matToEucCLE d r).toContinuousLinearMap)
        ((quarticPenaltyGradLin x)
          (((matToEucCLE d r).symm.toContinuousLinearMap) (matToEuc d r v))) =
        matToEuc d r (quarticPenaltyGradLin x v) := rfl
  have hgxE : gradient gE (matToEuc d r x) = matToEuc d r (gradient g x) := by
    rw [gradient_comp_eucToMat g x, matToEuc_eucToMat]
  have hpE_x : pE (matToEuc d r x) = matToEuc d r (quarticPenaltyGrad x) := by
    simp [pE]
  have h1 : ⟪fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r v),
      matToEuc d r (quarticPenaltyGrad x)⟫_ℝ =
      ⟪fderiv ℝ (gradient g) x (quarticPenaltyGrad x), v⟫_ℝ := by
    have hsym : ⟪fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r v),
        matToEuc d r (quarticPenaltyGrad x)⟫_ℝ =
        ⟪matToEuc d r v,
          fderiv ℝ (gradient gE) (matToEuc d r x) (matToEuc d r (quarticPenaltyGrad x))⟫_ℝ :=
      hsym_hess (matToEuc d r v) (matToEuc d r (quarticPenaltyGrad x))
    rw [hsym, ← hfderiv_eq (quarticPenaltyGrad x), inner_matToEuc, real_inner_comm]
  have h2 : ⟪gradient g x, quarticPenaltyGradLin x v⟫_ℝ =
      ⟪gradient g x * (xᵀ * x - 1), v⟫_ℝ + 2 * ⟪x * (xᵀ * gradient g x).symPart, v⟫_ℝ := by
    change ⟪gradient g x, v * (xᵀ * x - 1) + x * (xᵀ * v + vᵀ * x)⟫_ℝ = _
    rw [inner_add_right]
    have ha : ⟪gradient g x, v * (xᵀ * x - 1)⟫_ℝ = ⟪gradient g x * (xᵀ * x - 1), v⟫_ℝ := by
      rw [real_inner_comm, frob_inner_mul_right, real_inner_comm]
      simp [Matrix.transpose_sub, Matrix.transpose_mul]
    have hb : ⟪gradient g x, x * (xᵀ * v + vᵀ * x)⟫_ℝ =
        2 * ⟪x * (xᵀ * gradient g x).symPart, v⟫_ℝ := by
      have h2sym : xᵀ * v + vᵀ * x = (2 : ℝ) • (xᵀ * v).symPart := by
        have hvt : vᵀ * x = (xᵀ * v)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [hvt]
        ext j₁ j₂
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.symPart_apply, smul_eq_mul]
        ring
      calc ⟪gradient g x, x * (xᵀ * v + vᵀ * x)⟫_ℝ
          = ⟪x * (xᵀ * v + vᵀ * x), gradient g x⟫_ℝ := real_inner_comm _ _
        _ = ⟪(2 : ℝ) • (xᵀ * v).symPart, xᵀ * gradient g x⟫_ℝ := by
              rw [frob_inner_mul_left, h2sym]
        _ = 2 * ⟪(xᵀ * v).symPart, xᵀ * gradient g x⟫_ℝ := frob_inner_smul_left 2 _ _
        _ = 2 * ⟪(xᵀ * v).symPart, (xᵀ * gradient g x).symPart⟫_ℝ := by
              congr 1
              rw [real_inner_comm, ← frob_inner_symPart_of_isSymm _ (Matrix.isSymm_symPart _),
                real_inner_comm]
        _ = 2 * ⟪xᵀ * v, (xᵀ * gradient g x).symPart⟫_ℝ := by
              rw [frob_inner_symPart_of_isSymm _ (Matrix.isSymm_symPart _)]
        _ = 2 * ⟪x * (xᵀ * gradient g x).symPart, v⟫_ℝ := by
              rw [real_inner_comm, ← frob_inner_mul_left, real_inner_comm]
    rw [ha, hb]
  rw [hpE_x, hgxE, hlin_eval, inner_matToEuc, h1, h2, inner_matToEuc, inner_sub_left,
    inner_sub_left, frob_inner_smul_left, frob_inner_smul_left]
  ring

/-- Closed-form Euclidean gradient of `meritAux g` for any $C^2$ function $g$. -/
theorem gradient_meritAux {d r : ℕ} {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Matrix (Fin d) (Fin r) ℝ) :
    gradient (meritAux g) x =
      -(1 / 2 : ℝ) • fderiv ℝ (gradient g) x (quarticPenaltyGrad x) -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) -
        x * (xᵀ * gradient g x).symPart := by
  exact (hasGradientAt_meritAux hg x).gradient

/-- Closed-form `HasGradientAt` for `meritFunc γ g` for any $C^2$ objective $g$. -/
theorem hasGradientAt_meritFunc {d r : ℕ} (γ : ℝ) {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt (meritFunc γ g)
      (gradient g x - x * (xᵀ * gradient g x).symPart -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) -
        (1 / 2 : ℝ) • fderiv ℝ (gradient g) x (quarticPenaltyGrad x) +
        γ • quarticPenaltyGrad x) x := by
  have hgE_at : HasGradientAt (fun w ↦ g (eucToMat d r w))
      (matToEuc d r (gradient g x)) (matToEuc d r x) := by
    have hd := (contDiff_comp_eucToMat hg).differentiable (by norm_num) (matToEuc d r x)
    have hgrad := hd.hasGradientAt
    have heq : gradient (fun w ↦ g (eucToMat d r w)) (matToEuc d r x) =
        matToEuc d r (gradient g x) := by
      rw [gradient_comp_eucToMat g x, matToEuc_eucToMat]
    rwa [heq] at hgrad
  have hg_at : HasGradientAt g (gradient g x) x := hasGradientAt_iff_euc.mpr hgE_at
  have hsum := hasGradientAt_add (hasGradientAt_add hg_at (hasGradientAt_meritAux hg x))
    (hasGradientAt_const_smul γ (hasGradientAt_quarticPenalty x))
  have hfun : (fun y ↦ (g y + meritAux g y) + γ * quarticPenalty y) = meritFunc γ g :=
    funext fun y ↦ (meritFunc_def γ g y).symm
  rw [hfun] at hsum
  convert hsum using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Closed-form Euclidean gradient of `meritFunc γ g` everywhere on $\mathbb{R}^{d \times r}$. -/
theorem gradient_meritFunc {d r : ℕ} (γ : ℝ) {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Matrix (Fin d) (Fin r) ℝ) :
    gradient (meritFunc γ g) x =
      gradient g x - x * (xᵀ * gradient g x).symPart -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) -
        (1 / 2 : ℝ) • fderiv ℝ (gradient g) x (quarticPenaltyGrad x) +
        γ • quarticPenaltyGrad x := by
  exact (hasGradientAt_meritFunc γ hg x).gradient

/-- On the Stiefel manifold $x \in \mathrm{St}(d,r)$, the Euclidean gradient of `meritFunc γ g`
simplifies to $\nabla \mathcal{L}(x) = \nabla g(x) - x\,\mathrm{sym}(x^\top \nabla g(x))$. -/
theorem gradient_meritFunc_on_stiefel {d r : ℕ} (γ : ℝ) {g : Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    gradient (meritFunc γ g) x = gradient g x - x * (xᵀ * gradient g x).symPart := by
  have hx_orth : xᵀ * x = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hx)
  rw [gradient_meritFunc γ hg x, quarticPenaltyGrad_eq_zero_of_mem_stiefel hx, hx_orth, sub_self,
    Matrix.mul_zero, map_zero, smul_zero, smul_zero, sub_zero, sub_zero, add_zero]

/-! ### 4. Global Objective Regularity, Boundedness Constants, and Landing Field Properties -/

/-- Under `HasSmoothLocalObjectives`, `globalObj f` has Euclidean gradient
$\frac{1}{n}\sum_{i=1}^n \nabla f_i(x)$. -/
theorem hasGradientAt_globalObj {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt (globalObj f) ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) x) x := by
  have ⟨hL, _, hloc, _⟩ := (hasSmoothLocalObjectives_def L G ε f).mp hsm
  have hgrad_i : ∀ i : Fin n, HasGradientAt (f i) (gradient (f i) x) x := fun i ↦ by
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds x (div_pos hc hL)] with y hy
    have hxy : ‖y - x‖ < c / L := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hbd := (hloc i).abs_sub_sub_inner_le x y
    rw [Real.norm_eq_abs]
    have hL2 : L / 2 * ‖y - x‖ ≤ c := by
      have h1 : L * ‖y - x‖ ≤ c := (mul_le_mul_of_nonneg_left hxy.le hL.le).trans_eq
        (mul_div_cancel₀ c hL.ne')
      linarith [mul_nonneg hL.le (norm_nonneg (y - x))]
    calc |f i y - f i x - ⟪gradient (f i) x, y - x⟫_ℝ|
        ≤ L / 2 * ‖y - x‖ ^ 2 := hbd
      _ = (L / 2 * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hL2 (norm_nonneg (y - x))
  have hsum := hasGradientAt_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ hgrad_i i
  have hmul := hasGradientAt_const_smul (1 / (n : ℝ)) hsum
  have hfun : (fun y ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f i y) = globalObj f :=
    funext fun y ↦ (globalObj_def f y).symm
  rwa [hfun] at hmul

/-- Pointwise gradient averaging identity for `globalObj f`. -/
theorem gradient_globalObj {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    gradient (globalObj f) x = (1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) x := by
  exact (hasGradientAt_globalObj hsm x).gradient

/-- Under `HasSmoothLocalObjectives L G ε f`, the global objective `globalObj f` has `L`-Lipschitz
Euclidean gradient everywhere. -/
theorem globalObj_hasLipschitzGrad {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f) :
    TauCeti.HasLipschitzGrad L (globalObj f) (gradient (globalObj f)) := by
  obtain ⟨hL, _, hloc, _⟩ := (hasSmoothLocalObjectives_def L G ε f).mp hsm
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := hasGradientAt_globalObj hsm x
    rw [← gradient_globalObj hsm x] at h
    exact h.hasFDerivAt
  · rw [gradient_globalObj hsm x, gradient_globalObj hsm y, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_sub_distrib,
        Finset.sum_empty, sub_self, norm_zero, mul_zero]
      exact mul_nonneg hL.le (norm_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (gradient (f i) x - gradient (f i) y)‖
          ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ _ : Fin n, (L * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hloc i).lipschitz x y)
              (by positivity)
        _ = L * ‖x - y‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']

/-- Relative gradient averaging identity
$\mathrm{grad}\, f(x) = \frac{1}{n}\sum_i \mathrm{grad}\, f_i(x)$. -/
theorem relGrad_globalObj {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    relGrad (globalObj f) x = (1 / (n : ℝ)) • ∑ i : Fin n, relGrad (f i) x := by
  have hskew_sum : ∀ s : Finset (Fin n), ∀ M : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∑ i ∈ s, M i).skewPart = ∑ i ∈ s, (M i).skewPart := fun s M ↦ by
    ext a b
    simp only [Matrix.skewPart_apply, Matrix.sum_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [relGrad_def, gradient_globalObj hsm x, Matrix.smul_mul, Matrix.skewPart_smul,
    Matrix.smul_mul, Matrix.sum_mul, hskew_sum, Matrix.sum_mul]
  simp only [relGrad_def]

/-- Landing field averaging identity $\Lambda(x) = \frac{1}{n}\sum_i \Lambda_i(x)$ for `0 < n`. -/
theorem landingField_globalObj {n d r : ℕ} (hn : 0 < n) (lam : ℝ) {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    landingField lam (globalObj f) x = (1 / (n : ℝ)) • ∑ i : Fin n, landingField lam (f i) x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [landingField_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add, relGrad_globalObj hsm x]
  congr 1
  ext a b
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
  field_simp [hn_ne]

/-- Uniform bound $\|\mathrm{grad}\, f(x)\|_{\mathrm{F}} \le G$ on `safetyRegion d r ε`. -/
theorem norm_relGrad_globalObj_le {n d r : ℕ} {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖relGrad (globalObj f) x‖ ≤ G := by
  obtain ⟨_, hG0, _, _, hrel⟩ := (hasSmoothLocalObjectives_def L G ε f).mp hsm
  rw [relGrad_globalObj hsm x, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hG0]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (1 / (n : ℝ)) * ‖∑ i : Fin n, relGrad (f i) x‖
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖relGrad (f i) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _ : Fin n, G :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrel i x hx) (by positivity)
      _ = G := by simp [hn_ne]

/-- `symGradBound ε g` is always nonnegative. -/
theorem symGradBound_nonneg {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    0 ≤ symGradBound ε g := by
  rw [symGradBound_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- `gradNormBound ε g` is always nonnegative. -/
theorem gradNormBound_nonneg {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    0 ≤ gradNormBound ε g := by
  rw [gradNormBound_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- `L` is bounded above by `gradLipBound L ε g`. -/
theorem le_gradLipBound {d r : ℕ} (L ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    L ≤ gradLipBound L ε g := by
  rw [gradLipBound_def]; exact le_max_left _ _

/-- When `gradient g` is continuous, `‖(xᵀ * gradient g x).symPart‖ ≤ symGradBound ε g` for every
`x ∈ safetyRegion d r ε`. -/
theorem norm_symPart_mul_gradient_le_symGradBound {d r : ℕ} {ε : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hcont : Continuous (gradient g))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖(xᵀ * gradient g x).symPart‖ ≤ symGradBound ε g := by
  rw [symGradBound_def]
  have hc : Continuous fun y : Matrix (Fin d) (Fin r) ℝ ↦ ‖(yᵀ * gradient g y).symPart‖ := by
    have hprod : Continuous fun y : Matrix (Fin d) (Fin r) ℝ ↦ yᵀ * gradient g y :=
      continuous_id.matrix_transpose.matrix_mul hcont
    have hsym : Continuous fun y : Matrix (Fin d) (Fin r) ℝ ↦ (yᵀ * gradient g y).symPart := by
      simp only [Matrix.symPart_def]
      exact (hprod.add hprod.matrix_transpose).const_smul (2 : ℝ)⁻¹
    exact hsym.norm
  exact le_csSup ((isCompact_safetyRegion d r ε).bddAbove_image hc.continuousOn) ⟨x, hx, rfl⟩

/-- When `gradient g` is continuous, `‖gradient g x‖ ≤ gradNormBound ε g` for every
`x ∈ safetyRegion d r ε`. -/
theorem norm_gradient_le_gradNormBound {d r : ℕ} {ε : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hcont : Continuous (gradient g))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖gradient g x‖ ≤ gradNormBound ε g := by
  rw [gradNormBound_def]
  exact le_csSup ((isCompact_safetyRegion d r ε).bddAbove_image hcont.norm.continuousOn)
    ⟨x, hx, rfl⟩

/-- When `gradient g` is continuous, `‖gradient g x‖ ≤ gradLipBound L ε g` on `safetyRegion d r ε`.
-/
theorem norm_gradient_le_gradLipBound {d r : ℕ} (L : ℝ) {ε : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hcont : Continuous (gradient g))
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖gradient g x‖ ≤ gradLipBound L ε g := by
  rw [gradLipBound_def]
  exact (norm_gradient_le_gradNormBound hcont hx).trans (le_max_right _ _)

private lemma inner_skew_mul_mul_symm_eq_zero {d r : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (hK : Kᵀ = -K) (hS : S.IsSymm) : ⟪K * x, x * S⟫_ℝ = 0 := by
  rw [real_inner_comm, frob_inner_mul_left, real_inner_comm]
  have hskew : (xᵀ * (K * x))ᵀ = -(xᵀ * (K * x)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact frob_inner_skew_symm hskew hS

/-- Exact Frobenius orthogonality $\langle \mathrm{grad}\, g(x), \nabla p(x) \rangle = 0$ of the
tangential and normal components of `landingField`. -/
theorem inner_relGrad_quarticPenaltyGrad_eq_zero {d r : ℕ}
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) (x : Matrix (Fin d) (Fin r) ℝ) :
    ⟪relGrad g x, quarticPenaltyGrad x⟫_ℝ = 0 := by
  rw [relGrad_def, quarticPenaltyGrad_def]
  have hsym : (xᵀ * x - 1 : Matrix (Fin r) (Fin r) ℝ).IsSymm := by
    rw [Matrix.IsSymm]; simp [Matrix.transpose_sub, Matrix.transpose_mul]
  exact inner_skew_mul_mul_symm_eq_zero _ x _ (Matrix.transpose_skewPart _) hsym

/-- Pythagorean norm identity $\|\Lambda(x)\|_{\mathrm{F}}^2 =
\|\mathrm{grad}\, g(x)\|_{\mathrm{F}}^2 + \lambda^2 \|\nabla p(x)\|_{\mathrm{F}}^2$. -/
theorem norm_landingField_sq {d r : ℕ} (lam : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    ‖landingField lam g x‖ ^ 2 = ‖relGrad g x‖ ^ 2 + lam ^ 2 * ‖quarticPenaltyGrad x‖ ^ 2 := by
  rw [landingField_def, norm_add_sq_real, frob_inner_smul_right,
    inner_relGrad_quarticPenaltyGrad_eq_zero, mul_zero, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

private lemma relGrad_lip_on_safetyRegion {d r : ℕ} {L ε B₀ : ℝ}
    {g : Matrix (Fin d) (Fin r) ℝ → ℝ} (hg : TauCeti.HasLipschitzGrad L g (gradient g))
    (hB₀ : 0 ≤ B₀) (hg0 : ‖gradient g 0‖ ≤ B₀)
    {x y : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (hy : y ∈ safetyRegion d r ε) :
    ‖relGrad g x - relGrad g y‖ ≤
      (let R := Real.sqrt (r * (1 + max ε 0)); L * R ^ 2 + 2 * (B₀ + L * R) * R) * ‖x - y‖ := by
  set R : ℝ := Real.sqrt (r * (1 + max ε 0))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := hg.nonneg
  have hxR : ‖x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      safetyRegion_subset_closedBall d r ε hx
  have hyR : ‖y‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      safetyRegion_subset_closedBall d r ε hy
  have hgx : ‖gradient g x‖ ≤ B₀ + L * R := by
    have h1 := hg.lipschitz x 0
    have h2 : ‖gradient g x‖ ≤ ‖gradient g 0‖ + ‖gradient g x - gradient g 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (gradient g 0) (gradient g x - gradient g 0)
    simp only [sub_zero] at h1
    nlinarith
  have hgy : ‖gradient g y‖ ≤ B₀ + L * R := by
    have h1 := hg.lipschitz y 0
    have h2 : ‖gradient g y‖ ≤ ‖gradient g 0‖ + ‖gradient g y - gradient g 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (gradient g 0) (gradient g y - gradient g 0)
    simp only [sub_zero] at h1
    nlinarith
  have hsplit : relGrad g x - relGrad g y =
      (gradient g x * xᵀ - gradient g y * yᵀ).skewPart * x +
        (gradient g y * yᵀ).skewPart * (x - y) := by
    rw [relGrad_def, relGrad_def, Matrix.skewPart_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel_nf
  have hprod_diff : ‖gradient g x * xᵀ - gradient g y * yᵀ‖ ≤
      (L * R + (B₀ + L * R)) * ‖x - y‖ := by
    have hid : gradient g x * xᵀ - gradient g y * yᵀ =
        (gradient g x - gradient g y) * xᵀ + gradient g y * (x - y)ᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
      abel
    have ha : ‖(gradient g x - gradient g y) * xᵀ‖ ≤ L * R * ‖x - y‖ := by
      calc ‖(gradient g x - gradient g y) * xᵀ‖
          ≤ ‖gradient g x - gradient g y‖ * ‖x‖ :=
            (frob_norm_mul_le _ xᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
        _ ≤ (L * ‖x - y‖) * R := mul_le_mul (hg.lipschitz x y) hxR (norm_nonneg _)
            (mul_nonneg hL0 (norm_nonneg _))
        _ = L * R * ‖x - y‖ := by ring
    have hb : ‖gradient g y * (x - y)ᵀ‖ ≤ (B₀ + L * R) * ‖x - y‖ := by
      calc ‖gradient g y * (x - y)ᵀ‖
          ≤ ‖gradient g y‖ * ‖x - y‖ :=
            (frob_norm_mul_le _ (x - y)ᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
        _ ≤ (B₀ + L * R) * ‖x - y‖ := mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
    rw [hid]
    linarith [norm_add_le ((gradient g x - gradient g y) * xᵀ) (gradient g y * (x - y)ᵀ)]
  have ht1 : ‖(gradient g x * xᵀ - gradient g y * yᵀ).skewPart * x‖ ≤
      (L * R + (B₀ + L * R)) * R * ‖x - y‖ := by
    calc ‖(gradient g x * xᵀ - gradient g y * yᵀ).skewPart * x‖
        ≤ ‖gradient g x * xᵀ - gradient g y * yᵀ‖ * ‖x‖ :=
          (frob_norm_mul_le _ x).trans
            (mul_le_mul_of_nonneg_right (frob_norm_skewPart_le _) (norm_nonneg x))
      _ ≤ ((L * R + (B₀ + L * R)) * ‖x - y‖) * R :=
          mul_le_mul hprod_diff hxR (norm_nonneg _) (by positivity)
      _ = (L * R + (B₀ + L * R)) * R * ‖x - y‖ := by ring
  have ht2 : ‖(gradient g y * yᵀ).skewPart * (x - y)‖ ≤ (B₀ + L * R) * R * ‖x - y‖ := by
    have hgyy : ‖(gradient g y * yᵀ).skewPart‖ ≤ (B₀ + L * R) * R := by
      calc ‖(gradient g y * yᵀ).skewPart‖
          ≤ ‖gradient g y * yᵀ‖ := frob_norm_skewPart_le _
        _ ≤ ‖gradient g y‖ * ‖y‖ :=
            (frob_norm_mul_le _ yᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
        _ ≤ (B₀ + L * R) * R := mul_le_mul hgy hyR (norm_nonneg _) (by positivity)
    exact (frob_norm_mul_le _ (x - y)).trans (mul_le_mul_of_nonneg_right hgyy (norm_nonneg _))
  rw [hsplit]
  linarith [norm_add_le ((gradient g x * xᵀ - gradient g y * yᵀ).skewPart * x)
    ((gradient g y * yᵀ).skewPart * (x - y))]

/-- Under `HasSmoothLocalObjectives L G ε f` with $0 \le \epsilon < 1$, the global landing field
$\Lambda$ and local landing fields $(\Lambda_i)$ are jointly `landingLipConst lam ε f`-Lipschitz on
`safetyRegion d r ε`. -/
theorem landingField_isJointLipOnWith {n d r : ℕ} (lam : ℝ) {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsJointLipOnWith (landingLipConst lam ε f) (safetyRegion d r ε)
      (landingField lam (globalObj f)) (fun i ↦ landingField lam (f i)) := by
  rw [landingLipConst_def]
  apply isJointLipOnWith_sInf
  set B₀ : ℝ := ‖gradient (globalObj f) 0‖ + ∑ i : Fin n, ‖gradient (f i) 0‖
  set R : ℝ := Real.sqrt (r * (1 + max ε 0))
  set K_rel : ℝ := L * R ^ 2 + 2 * (B₀ + L * R) * R
  have hB₀ : 0 ≤ B₀ := by positivity
  have hL0 : 0 ≤ L := (hasSmoothLocalObjectives_def L G ε f).mp hsm |>.1.le
  have hp_lip :=
    ((isSmoothOnWith_def _ _ _).mp (quarticPenalty_isSmoothOnWith (d := d) (r := r) hε0 hε1)).2.2.1
  refine ⟨K_rel + |lam| * (2 + 3 * ε), (isJointLipOnWith_def _ _ _ _).mpr
    ⟨by positivity, fun x hx y hy ↦ ?_, fun i x hx y hy ↦ ?_⟩⟩
  · have h1 := relGrad_lip_on_safetyRegion (globalObj_hasLipschitzGrad hsm) hB₀
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hx hy
    have h2 := hp_lip x hx y hy
    rw [gradient_quarticPenalty, gradient_quarticPenalty] at h2
    have hsplit : landingField lam (globalObj f) x - landingField lam (globalObj f) y =
        (relGrad (globalObj f) x - relGrad (globalObj f) y) +
          lam • (quarticPenaltyGrad x - quarticPenaltyGrad y) := by
      simp only [landingField_def, smul_sub]; abel
    rw [hsplit]
    have hsmul : ‖lam • (quarticPenaltyGrad x - quarticPenaltyGrad y)‖ ≤
        |lam| * (2 + 3 * ε) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg lam)
    linarith [norm_add_le (relGrad (globalObj f) x - relGrad (globalObj f) y)
      (lam • (quarticPenaltyGrad x - quarticPenaltyGrad y))]
  · have hloc := ((hasSmoothLocalObjectives_def L G ε f).mp hsm).2.2.1 i
    have hgi0 : ‖gradient (f i) 0‖ ≤ B₀ :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (gradient (f j) 0))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
    have h1 := relGrad_lip_on_safetyRegion hloc hB₀ hgi0 hx hy
    have h2 := hp_lip x hx y hy
    rw [gradient_quarticPenalty, gradient_quarticPenalty] at h2
    have hsplit : landingField lam (f i) x - landingField lam (f i) y =
        (relGrad (f i) x - relGrad (f i) y) +
          lam • (quarticPenaltyGrad x - quarticPenaltyGrad y) := by
      simp only [landingField_def, smul_sub]; abel
    rw [hsplit]
    have hsmul : ‖lam • (quarticPenaltyGrad x - quarticPenaltyGrad y)‖ ≤
        |lam| * (2 + 3 * ε) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg lam)
    linarith [norm_add_le (relGrad (f i) x - relGrad (f i) y)
      (lam • (quarticPenaltyGrad x - quarticPenaltyGrad y))]

/-- Joint `combinedLip`-Lipschitzness of $\Lambda$ and $(\Lambda_i)$ on `safetyRegion d r ε`. -/
theorem landingField_isJointLipOnWith_combinedLip {n d r : ℕ} (γ lam : ℝ) {L G ε : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ} (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsJointLipOnWith (combinedLip L γ lam ε f) (safetyRegion d r ε)
      (landingField lam (globalObj f)) (fun i ↦ landingField lam (f i)) := by
  exact (landingField_isJointLipOnWith lam hsm hε0 hε1).mono
    (landingLipConst_le_combinedLip L γ lam ε f)

end Papers.arxiv_2405_11590

end

end
