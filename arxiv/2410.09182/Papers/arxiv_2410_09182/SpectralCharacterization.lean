module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Alomar, Tatjana Chavdarova, "On the
   Hypomonotone Class of Variational Inequalities", arXiv:2410.09182 (v1),
   https://arxiv.org/abs/2410.09182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2410_09182.Defs

/-!
# Spectral Theorem for Normal Operators and Hypomonotone Subclass Characterization

Formalization of Theorem `\label{thm:spectral}`, Lemma `\label{lem:normal-operator}`, and
Theorem `\label{th:spe-charac-normal-operator}` (Normal Spectral Characterization Theorem) from
Sections 3 and 4.1 of Alomar and Chavdarova, *On the Hypomonotone Class of Variational
Inequalities* (`arXiv:2410.09182v1`).

## Main declarations

- **Spectral theorem for normal matrices**:
  `normal_matrix_spectral_theorem`.
- **Normality of matrix representation in an orthonormal basis**:
  `toMatrix_adjoint_eq_conjTranspose`, `isStarNormal_toMatrix_of_isStarNormal`.
- **Normal Spectral Characterization Theorem**:
  `isHypomonotone_of_isStarNormal`,
  `not_isMonotoneOp_of_hasEigenvalue_baseChange_re_neg`,
  `normal_spectral_characterization`, `normal_spectral_characterization_clm`.

## Source correspondence

- `\label{thm:spectral}` (`main.tex:216-220`): `normal_matrix_spectral_theorem`.
- `\label{lem:normal-operator}` (`main.tex:221-225`, proof `main.tex:542-549`):
  `toMatrix_adjoint_eq_conjTranspose`, `isStarNormal_toMatrix_of_isStarNormal`.
- `\label{th:spe-charac-normal-operator}` (`main.tex:277-382`):
  `isHypomonotone_of_isStarNormal`,
  `not_isMonotoneOp_of_hasEigenvalue_baseChange_re_neg`,
  `normal_spectral_characterization`, `normal_spectral_characterization_clm`.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2410_09182

/-! ### Spectral Theorem for Normal Matrices -/

section MatrixSpectral

/-- **Spectral Theorem**: any normal matrix $A \in \mathbb{C}^{n \times n}$
can be unitarily diagonalized as $A = S \, \mathrm{diag}(d) \, S^\dagger$, where
$S \in \mathrm{U}(n)$ is unitary and each diagonal entry $d_i$ is an eigenvalue of $A$. -/
theorem normal_matrix_spectral_theorem {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsStarNormal A) :
    ∃ (S : Matrix.unitaryGroup n ℂ) (d : n → ℂ),
      A = (S : Matrix n n ℂ) * Matrix.diagonal d * (S : Matrix n n ℂ)ᴴ ∧
        ∀ i : n, Module.End.HasEigenvalue (Matrix.toLin' A) (d i) := by
  obtain ⟨U, hU, d, hdecomp⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hA
  refine ⟨⟨U, hU⟩, d, ?_, fun i ↦ ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using hdecomp
  · have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U *ᵥ Pi.single i 1) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      calc A *ᵥ (U *ᵥ Pi.single i 1)
          = (A * U) *ᵥ Pi.single i 1 := by rw [Matrix.mulVec_mulVec]
        _ = (U * Matrix.diagonal d * star U * U) *ᵥ Pi.single i 1 := by rw [hdecomp]
        _ = (U * Matrix.diagonal d * (star U * U)) *ᵥ Pi.single i 1 := by
              simp only [Matrix.mul_assoc]
        _ = (U * Matrix.diagonal d * 1) *ᵥ Pi.single i 1 := by rw [hUU]
        _ = (U * Matrix.diagonal d) *ᵥ Pi.single i 1 := by rw [Matrix.mul_one]
        _ = U *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by rw [← Matrix.mulVec_mulVec]
        _ = U *ᵥ (d i • Pi.single i 1) := by
              congr 1
              ext j
              by_cases hij : j = i
              · subst hij; simp
              · simp [hij]
        _ = d i • (U *ᵥ Pi.single i 1) := Matrix.mulVec_smul U (d i) (Pi.single i 1)
    · intro hv
      have h1 : (star U * U) *ᵥ (Pi.single i 1 : n → ℂ) = 0 := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      rw [hUU, Matrix.one_mulVec] at h1
      have h0 := congr_fun h1 i
      simp at h0

end MatrixSpectral

/-! ### Normality of Matrix Representation -/

section NormalOperatorMatrix

variable {𝕜 H ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  [Fintype ι] [DecidableEq ι]

/-- In any finite-dimensional inner product space over `𝕜` (`ℝ` or `ℂ`), the matrix of
`LinearMap.adjoint T` in an orthonormal basis `b` is the conjugate transpose of the matrix of `T`
(`main.tex:544-548`). -/
theorem toMatrix_adjoint_eq_conjTranspose (b : OrthonormalBasis ι 𝕜 H) (T : H →ₗ[𝕜] H) :
    LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  rw [LinearMap.adjoint_inner_right, ← inner_conj_symm]

/-- **Normality of Matrix Representation**: if $T : H \to H$ is a
normal linear operator on a finite-dimensional inner product space over `𝕜` (`ℝ` or `ℂ`), then its
matrix representation $M$ with respect to any orthonormal basis $\mathcal{B}$ is a normal matrix
($M M^\ddagger = M^\ddagger M$). -/
theorem isStarNormal_toMatrix_of_isStarNormal (b : OrthonormalBasis ι 𝕜 H) {T : H →ₗ[𝕜] H}
    (hT : IsStarNormal T) :
    IsStarNormal (LinearMap.toMatrix b.toBasis b.toBasis T) := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    ← toMatrix_adjoint_eq_conjTranspose b T, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  exact congr_arg (LinearMap.toMatrix b.toBasis b.toBasis) hT.star_comm_self.eq

end NormalOperatorMatrix

/-! ### Normal Spectral Characterization Theorem -/

section NormalSpectralCharacterization

private noncomputable def complexTensorToProd (H : Type*) [AddCommGroup H] [Module ℝ H] :
    ℂ ⊗[ℝ] H →ₗ[ℝ] H × H :=
  TensorProduct.lift
    { toFun := fun z ↦
        { toFun := fun h ↦ (z.re • h, z.im • h)
          map_add' := fun h₁ h₂ ↦ Prod.ext (smul_add z.re h₁ h₂) (smul_add z.im h₁ h₂)
          map_smul' := fun r h ↦
            Prod.ext (smul_comm r z.re h).symm (smul_comm r z.im h).symm }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun h ↦
        Prod.ext (add_smul z₁.re z₂.re h) (add_smul z₁.im z₂.im h)
      map_smul' := fun r z ↦ LinearMap.ext fun h ↦
        Prod.ext (by simp [mul_smul]) (by simp [mul_smul]) }

private noncomputable def prodToComplexTensor (H : Type*) [AddCommGroup H] [Module ℝ H] :
    H × H →ₗ[ℝ] ℂ ⊗[ℝ] H :=
  ((TensorProduct.mk ℝ ℂ H (1 : ℂ)).comp (LinearMap.fst ℝ H H)) +
    ((TensorProduct.mk ℝ ℂ H Complex.I).comp (LinearMap.snd ℝ H H))

private lemma prodToComplexTensor_complexTensorToProd {H : Type*} [AddCommGroup H] [Module ℝ H]
    (v : ℂ ⊗[ℝ] H) :
    prodToComplexTensor H (complexTensorToProd H v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul z h =>
      simp only [complexTensorToProd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        prodToComplexTensor, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.mk_apply]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma complexTensorToProd_baseChange {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (v : ℂ ⊗[ℝ] H) :
    complexTensorToProd H ((T.baseChange ℂ) v) =
      (T (complexTensorToProd H v).1, T (complexTensorToProd H v).2) := by
  induction v using TensorProduct.inductionOn with
  | tmul z h =>
      simp [complexTensorToProd, TensorProduct.lift.tmul, LinearMap.baseChange_tmul, map_smul]
  | add x y hx hy =>
      simp [map_add, hx, hy]

private lemma complexTensorToProd_smul {H : Type*} [AddCommGroup H] [Module ℝ H]
    (lam : ℂ) (v : ℂ ⊗[ℝ] H) :
    complexTensorToProd H (lam • v) =
      (lam.re • (complexTensorToProd H v).1 - lam.im • (complexTensorToProd H v).2,
       lam.im • (complexTensorToProd H v).1 + lam.re • (complexTensorToProd H v).2) := by
  induction v using TensorProduct.inductionOn with
  | tmul z h =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, complexTensorToProd,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Complex.mul_re, Complex.mul_im,
        sub_smul, add_smul, mul_smul]
      ext <;> module
  | add x y hx hy =>
      simp only [smul_add, map_add, Prod.fst_add, Prod.snd_add, hx, hy]
      ext <;> dsimp <;> module

/-- **Non-monotonicity from an eigenvalue with negative real part (`main.tex:331-380`)**:
if a real linear operator $T : H \to H$ has a complex eigenvalue $\lambda \in \mathbb{C}$ (for its
complexification $T_{\mathbb{C}}$) with $\mathfrak{R}(\lambda) < 0$, then $T$ is not monotone. -/
theorem not_isMonotoneOp_of_hasEigenvalue_baseChange_re_neg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →ₗ[ℝ] H} {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (T.baseChange ℂ) lam) (hre : lam.re < 0) :
    ¬ IsMonotoneOp (T : H → H) := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hlam.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  set p : H := (complexTensorToProd H v).1
  set q : H := (complexTensorToProd H v).2
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    have hprod : complexTensorToProd H v = (0, 0) := Prod.ext h.1 h.2
    have hv0 : v = 0 := by
      have h0 : prodToComplexTensor H (0, 0) = 0 := map_zero (prodToComplexTensor H)
      rw [← prodToComplexTensor_complexTensorToProd v, hprod, h0]
    exact hv_ne hv0
  have heq_pair := congr_arg (complexTensorToProd H) hv_mem
  rw [complexTensorToProd_baseChange, complexTensorToProd_smul] at heq_pair
  have hTp : T p = lam.re • p - lam.im • q := congr_arg Prod.fst heq_pair
  have hTq : T q = lam.im • p + lam.re • q := congr_arg Prod.snd heq_pair
  have hsum : ⟪T p, p⟫_ℝ + ⟪T q, q⟫_ℝ = lam.re * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    rw [hTp, hTq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm q p]
    simp only [RCLike.conj_to_real]
    ring
  have hnorm_pos : 0 < ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rcases hpq_ne with hp | hq
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))
  have hsum_neg : ⟪T p, p⟫_ℝ + ⟪T q, q⟫_ℝ < 0 := by
    rw [hsum]
    exact mul_neg_of_neg_of_pos hre hnorm_pos
  intro hmono
  have hp_nonneg : 0 ≤ ⟪T p, p⟫_ℝ := by
    simpa [sub_zero, map_zero] using hmono p 0
  have hq_nonneg : 0 ≤ ⟪T q, q⟫_ℝ := by
    simpa [sub_zero, map_zero] using hmono q 0
  linarith

private lemma isStarNormal_map_ofReal {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : IsStarNormal M) :
    IsStarNormal (M.map Complex.ofReal) := by
  rw [isStarNormal_iff, commute_iff_eq] at hM ⊢
  have hconj : star (M.map Complex.ofReal) = (star M).map Complex.ofReal := by
    ext i j; simp
  have hmul : ∀ A B : Matrix n n ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hconj, ← hmul, ← hmul, hM]

private lemma ofReal_normSq_eq_star_mul (z : ℂ) :
    (Complex.normSq z : ℂ) = star z * z := by
  apply Complex.ext
  · simp [Complex.normSq]
  · simp [Complex.normSq]; ring

private lemma star_conjTranspose_mulVec {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (z : n → ℂ) :
    star (Uᴴ *ᵥ z) = star z ᵥ* U := by
  ext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- **Hypomonotonicity of normal linear operators on finite-dimensional real Hilbert spaces
(`main.tex:285-329`)**: every normal linear operator $T : H \to H$ on a finite-dimensional real
Hilbert space is hypomonotone via unitary diagonalization of its complexified matrix
representation. -/
theorem isHypomonotone_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {T : H →ₗ[ℝ] H} (hT : IsStarNormal T) :
    IsHypomonotone (T : H → H) := by
  let n := Module.finrank ℝ H
  let b : OrthonormalBasis (Fin n) ℝ H := stdOrthonormalBasis ℝ H
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM : IsStarNormal M := isStarNormal_toMatrix_of_isStarNormal b hT
  obtain ⟨S, d, hdecomp, _⟩ := normal_matrix_spectral_theorem (isStarNormal_map_ofReal hM)
  let U : Matrix (Fin n) (Fin n) ℂ := S.1
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem S.2
  let μ : ℝ := ∑ i, |(d i).re|
  refine ⟨μ, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun x y u v hu hv ↦ ?_⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hu hv
  subst hu; subst hv
  rw [real_inner_comm]
  let e : H := x - y
  have hTe : T x - T y = T e := (map_sub T x y).symm
  rw [hTe]
  let c : Fin n → ℝ := fun i ↦ b.repr e i
  let z : Fin n → ℂ := fun i ↦ (c i : ℂ)
  let w : Fin n → ℂ := Uᴴ *ᵥ z
  have hinner_mat : ⟪T e, e⟫_ℝ = ∑ i, ∑ j, c i * (M i j * c j) := by
    have he_expand : e = ∑ j, c j • b j := (b.sum_repr e).symm
    rw [he_expand]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hMij : M i j = ⟪b i, T (b j)⟫_ℝ := by
      simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [hMij, real_inner_comm]
    ring
  have hquad_complex :
      (⟪T e, e⟫_ℝ : ℂ) = ∑ i, d i * ((Complex.normSq (w i) : ℝ) : ℂ) := by
    have h1 : (⟪T e, e⟫_ℝ : ℂ) = star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) := by
      rw [hinner_mat, Complex.ofReal_sum (Finset.univ : Finset (Fin n))]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_sum (Finset.univ : Finset (Fin n))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [z]
    have h2 : (M.map Complex.ofReal) *ᵥ z = U *ᵥ (Matrix.diagonal d *ᵥ w) := by
      rw [hdecomp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h3 : star z ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ w)) =
        star w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← star_conjTranspose_mulVec]
    rw [h1, h2, h3, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, Pi.star_apply, ofReal_normSq_eq_star_mul]
    ring
  have hnorm_w : ∑ i, Complex.normSq (w i) = ‖e‖ ^ 2 := by
    have hdot : ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) = star w ⬝ᵥ w := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, ofReal_normSq_eq_star_mul]
    have hunit : star w ⬝ᵥ w = star z ⬝ᵥ z := by
      rw [show star w = star z ᵥ* U from star_conjTranspose_mulVec U z,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
    have hz_dot : star z ⬝ᵥ z = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      have hparseval : ∑ i, c i ^ 2 = ‖e‖ ^ 2 := by
        have h1 : ‖b.repr e‖ ^ 2 = ‖e‖ ^ 2 := by rw [b.repr.norm_map]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [c, Real.norm_eq_abs, sq_abs] using h1
      rw [← hparseval, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z, sq]
    exact Complex.ofReal_injective (hdot.trans (hunit.trans hz_dot))
  have hinner_re : ⟪T e, e⟫_ℝ = ∑ i, (d i).re * Complex.normSq (w i) := by
    have := congr_arg Complex.re hquad_complex
    simpa using this
  have hlower : ∑ i, -μ * Complex.normSq (w i) ≤ ∑ i, (d i).re * Complex.normSq (w i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    have hle : |(d i).re| ≤ μ :=
      Finset.single_le_sum (f := fun j ↦ |(d j).re|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [neg_abs_le (d i).re]
  have hsum_factor : ∑ i, -μ * Complex.normSq (w i) = -μ * ‖e‖ ^ 2 := by
    rw [← Finset.mul_sum, hnorm_w]
  linarith

/-- **Normal Spectral Characterization Theorem**:
let $\mathcal{H}$ be a finite-dimensional Hilbert space over $\mathbb{R}$ and let
$T : \mathcal{H} \to \mathcal{H}$ be a normal linear operator with at least one complex eigenvalue
$\lambda \in \mathrm{Spec}(T_{\mathbb{C}})$ satisfying $\mathfrak{R}(\lambda) < 0$. Then $T$ is
hypomonotone and not monotone. -/
theorem normal_spectral_characterization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {T : H →ₗ[ℝ] H} (hT : IsStarNormal T)
    {lam : ℂ} (hlam : Module.End.HasEigenvalue (T.baseChange ℂ) lam) (hre : lam.re < 0) :
    IsHypomonotone (T : H → H) ∧ ¬ IsMonotoneOp (T : H → H) :=
  ⟨isHypomonotone_of_isStarNormal hT,
    not_isMonotoneOp_of_hasEigenvalue_baseChange_re_neg hlam hre⟩

/-- Continuous linear map version of `normal_spectral_characterization`. -/
theorem normal_spectral_characterization_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {T : H →L[ℝ] H} (hT : IsStarNormal (T : H →ₗ[ℝ] H))
    {lam : ℂ} (hlam : Module.End.HasEigenvalue ((T : H →ₗ[ℝ] H).baseChange ℂ) lam)
    (hre : lam.re < 0) :
    IsHypomonotone (T : H → H) ∧ ¬ IsMonotoneOp (T : H → H) :=
  normal_spectral_characterization hT hlam hre

end NormalSpectralCharacterization

end Papers.arxiv_2410_09182
