module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adelina Bärligea, Philipp Hochstaffl, Franz
   Schreier, "A Generalized Variable Projection Algorithm for Least Squares Problems in
   Atmospheric Remote Sensing", arXiv:2401.02301 (v1), https://arxiv.org/abs/2401.02301, DOI:
   https://doi.org/10.3390/math11132839. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02301.SingleRHS
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Orthogonal Projector and QR Complement Derivatives for Variable Projection

Formalizes the matrix Fréchet calculus for transpose, product, matrix inversion, Moore–Penrose
pseudoinverse on the full-column-rank locus, orthogonal projectors `P_Φ` and `P_Φ^⊥`, and thin QR
complements `Q₂ᵀ`, together with the complete Appendix derivations (`eq:AP6`–`eq:AP17`,
`eq:INjacobianofVPfunctional`, `eq:THderivativeQ2`) of Bärligea, Hochstaffl, and Schreier
(`arXiv:2401.02301v1`).

## Main declarations

- `Papers.«arxiv-2401.02301».hasFDerivAt_matrix_transpose`,
  `Papers.«arxiv-2401.02301».hasFDerivAt_matrix_mul`,
  `Papers.«arxiv-2401.02301».hasFDerivAt_matrix_inv`: matrix Fréchet derivative rules for
  transpose, multiplication, and square matrix inversion.
- `Papers.«arxiv-2401.02301».hasFDerivAt_pinv_of_injective`,
  `Papers.«arxiv-2401.02301».differentiableAt_orthProj_of_injective`,
  `Papers.«arxiv-2401.02301».differentiableAt_orthProjPerp_of_injective`: local full-column-rank
  openness and differentiability of `Φ†`, `P_Φ`, and `P_Φ^⊥`.
- `Papers.«arxiv-2401.02301».partialDir`, `Papers.«arxiv-2401.02301».partialMatrix`: coordinate
  partial derivative operators `∂_l = ∂ / ∂α_l`.
- `Papers.«arxiv-2401.02301».fderiv_orthProj_mul_orthProj`,
  `Papers.«arxiv-2401.02301».orthProj_mul_fderiv_orthProj`,
  `Papers.«arxiv-2401.02301».fderiv_orthProj_eq`,
  `Papers.«arxiv-2401.02301».fderiv_orthProjPerp_eq`,
  `Papers.«arxiv-2401.02301».partial_orthProjPerp_eq`: Golub–Pereyra projector derivative formulas
  (`eq:AP6`–`eq:AP11` and `eq:INjacobianofVPfunctional`).
- `Papers.«arxiv-2401.02301».fderiv_Q₂_transpose_mul_orthProj`,
  `Papers.«arxiv-2401.02301».Q₂_transpose_mul_fderiv_orthProj`,
  `Papers.«arxiv-2401.02301».fderiv_Q₂_transpose_eq`,
  `Papers.«arxiv-2401.02301».partial_Q₂_transpose_eq`: thin QR complement derivative identities
  (`eq:AP12`–`eq:AP17` and Kaufman's decomposition `eq:THderivativeQ2`).

## Source correspondence

Anchored to `reference.tex` (`arXiv:2401.02301v1`):
- `subsec:VP`, `eq:INjacobianofVPfunctional`: `hasFDerivAt_pinv_of_injective`,
  `fderiv_orthProjPerp_eq`, `partial_orthProjPerp_eq`.
- `eq:THderivativeQ2`, `eq:AP12`–`eq:AP17`: `fderiv_Q₂_transpose_mul_orthProj`,
  `Q₂_transpose_mul_fderiv_orthProj`, `fderiv_Q₂_transpose_eq`, `partial_Q₂_transpose_eq`.
- `eq:AP6`–`eq:AP11`: `fderiv_orthProj_mul_orthProj`, `orthProj_mul_fderiv_orthProj`,
  `fderiv_orthProj_eq`.
-/

namespace Papers.arxiv_2401_02301

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] RCLike.toStarOrderedRing

@[expose] public section

section MatrixCalculus

/-- Matrix transpose is a bounded `ℝ`-linear map under the `L∞` operator norm. -/
theorem transpose_isBoundedLinearMap {m n : ℕ} :
    IsBoundedLinearMap ℝ
      (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) where
  map_add := Matrix.transpose_add
  map_smul c A := by ext i j; simp
  bound := by
    refine ⟨(m : ℝ) + 1, by positivity, fun A ↦ ?_⟩
    have hsup : ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦ ∑ i : Fin m, ‖Aᵀ j i‖₊) ≤
        (m : NNReal) * ‖A‖₊ := by
      refine Finset.sup_le fun j _ ↦ ?_
      calc
        ∑ i : Fin m, ‖Aᵀ j i‖₊ = ∑ i : Fin m, ‖A i j‖₊ := rfl
        _ ≤ ∑ _i : Fin m, ‖A‖₊ :=
          Finset.sum_le_sum fun i _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm A i j
        _ = (m : NNReal) * ‖A‖₊ := by simp
    calc
      ‖Aᵀ‖ = (((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
          ∑ i : Fin m, ‖Aᵀ j i‖₊ : NNReal) : ℝ) := Matrix.linfty_opNorm_def Aᵀ
      _ ≤ ((m : NNReal) * ‖A‖₊ : ℝ) := NNReal.coe_le_coe.mpr hsup
      _ = (m : ℝ) * ‖A‖ := by simp
      _ ≤ ((m : ℝ) + 1) * ‖A‖ := by nlinarith [norm_nonneg A]

/-- Continuous `ℝ`-linear matrix transpose map. -/
noncomputable def transposeCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  transpose_isBoundedLinearMap.toContinuousLinearMap _

@[simp]
theorem transposeCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    transposeCLM A = Aᵀ :=
  rfl

/-- Fréchet derivative of matrix transpose `x ↦ (A x)ᵀ`. -/
theorem hasFDerivAt_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ}
    {A' : E →L[ℝ] Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hA : HasFDerivAt A A' α) :
    HasFDerivAt (fun x ↦ (A x)ᵀ) (transposeCLM ∘L A') α :=
  (transposeCLM (m := m) (n := n)).hasFDerivAt.comp α hA

/-- Differentiability of matrix transpose `x ↦ (A x)ᵀ`. -/
theorem differentiableAt_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hA : DifferentiableAt ℝ A α) :
    DifferentiableAt ℝ (fun x ↦ (A x)ᵀ) α :=
  (hasFDerivAt_matrix_transpose hA.hasFDerivAt).differentiableAt

private theorem fderiv_matrix_transpose_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hA : DifferentiableAt ℝ A α) (h : E) :
    fderiv ℝ (fun x ↦ (A x)ᵀ) α h = (fderiv ℝ A α h)ᵀ := by
  rw [(hasFDerivAt_matrix_transpose hA.hasFDerivAt).fderiv]
  rfl

/-- Matrix multiplication is a bounded `ℝ`-bilinear map under the `L∞` operator norm. -/
theorem matrixMul_isBoundedBilinearMap {m n k : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin k) ℝ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul
  smul_left := Matrix.smul_mul
  add_right := Matrix.mul_add
  smul_right := fun c A B ↦ Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    simpa only [one_mul] using Matrix.linfty_opNorm_mul A B⟩

/-- Product-rule Fréchet derivative linear map `h ↦ A₀ * B' h + A' h * B₀`. -/
noncomputable def matrixMulDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} (A₀ : Matrix (Fin m) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin k) ℝ)
    (A' : E →L[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (B' : E →L[ℝ] Matrix (Fin n) (Fin k) ℝ) :
    E →L[ℝ] Matrix (Fin m) (Fin k) ℝ :=
  (matrixMul_isBoundedBilinearMap.deriv (A₀, B₀)).comp (A'.prod B')

@[simp]
theorem matrixMulDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} (A₀ : Matrix (Fin m) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin k) ℝ)
    (A' : E →L[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (B' : E →L[ℝ] Matrix (Fin n) (Fin k) ℝ) (h : E) :
    matrixMulDeriv A₀ B₀ A' B' h = A₀ * B' h + A' h * B₀ :=
  rfl

/-- Fréchet product rule for matrix multiplication `x ↦ A x * B x`. -/
theorem hasFDerivAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin k) ℝ}
    {A' : E →L[ℝ] Matrix (Fin m) (Fin n) ℝ} {B' : E →L[ℝ] Matrix (Fin n) (Fin k) ℝ}
    {α : E} (hA : HasFDerivAt A A' α) (hB : HasFDerivAt B B' α) :
    HasFDerivAt (fun x ↦ A x * B x) (matrixMulDeriv (A α) (B α) A' B') α :=
  (matrixMul_isBoundedBilinearMap.hasFDerivAt (A α, B α)).comp
    (g := fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin k) ℝ ↦ p.1 * p.2)
    α (hA.prodMk hB)

/-- Differentiability of matrix product `x ↦ A x * B x`. -/
theorem differentiableAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin k) ℝ}
    {α : E} (hA : DifferentiableAt ℝ A α) (hB : DifferentiableAt ℝ B α) :
    DifferentiableAt ℝ (fun x ↦ A x * B x) α :=
  (hasFDerivAt_matrix_mul hA.hasFDerivAt hB.hasFDerivAt).differentiableAt

private theorem fderiv_matrix_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {A : E → Matrix (Fin m) (Fin n) ℝ} {B : E → Matrix (Fin n) (Fin k) ℝ}
    {α : E} (hA : DifferentiableAt ℝ A α) (hB : DifferentiableAt ℝ B α) (h : E) :
    fderiv ℝ (fun x ↦ A x * B x) α h = A α * fderiv ℝ B α h + fderiv ℝ A α h * B α := by
  rw [(hasFDerivAt_matrix_mul hA.hasFDerivAt hB.hasFDerivAt).fderiv, matrixMulDeriv_apply]

/-- Derivative linear map `h ↦ - M₀⁻¹ * M' h * M₀⁻¹` for square matrix inversion. -/
noncomputable def matrixInvDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (M' : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    E →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) M₀⁻¹ M₀⁻¹).comp M'

@[simp]
theorem matrixInvDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (M' : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (h : E) :
    matrixInvDeriv M₀ M' h = -(M₀⁻¹ * M' h * M₀⁻¹) :=
  rfl

private theorem matrix_inv_eq_ringInverse_of_isUnit {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    X⁻¹ = Ring.inverse X := by
  rcases hX with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)

/-- Fréchet derivative of square matrix inversion `x ↦ (M x)⁻¹` at an invertible matrix `M α`. -/
theorem hasFDerivAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℝ}
    {M' : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ} {α : E}
    (hM : HasFDerivAt M M' α) (hunit : IsUnit (M α)) :
    HasFDerivAt (fun x ↦ (M x)⁻¹) (matrixInvDeriv (M α) M') α := by
  rcases hunit with ⟨u, hu⟩
  have hinv_unit : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (M α)⁻¹ := by
    rw [← hu]
    exact (Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)).symm
  have hring : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (M α)⁻¹ (M α)⁻¹)
      (M α) := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu, hinv_unit] at h0
    exact h0
  have hev : (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X⁻¹) =ᶠ[nhds (M α)] Ring.inverse := by
    filter_upwards [Units.isOpen.mem_nhds (hu ▸ u.isUnit)] with X hX
    exact matrix_inv_eq_ringInverse_of_isUnit hX
  exact (hring.congr_of_eventuallyEq hev).comp α hM

/-- Openness of full column rank: if `Φ` is differentiable at `α₀` and `Φ α₀` has injective
`mulVec`, then `Φ α` has injective `mulVec` on a neighborhood of `α₀`. -/
theorem eventually_mulVec_injective_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α₀ : E}
    (hΦ : DifferentiableAt ℝ Φ α₀) (hinj : Function.Injective (Φ α₀).mulVec) :
    ∀ᶠ α in nhds α₀, Function.Injective (Φ α).mulVec := by
  have hunit₀ : IsUnit ((Φ α₀)ᵀ * Φ α₀) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((Φ α₀).isUnit_conjTranspose_mul_self_iff_mulVec_injective).2 hinj
  have hgram_diff : DifferentiableAt ℝ (fun α ↦ (Φ α)ᵀ * Φ α) α₀ :=
    differentiableAt_matrix_mul (differentiableAt_matrix_transpose hΦ) hΦ
  have hgram_unit : ∀ᶠ α in nhds α₀, IsUnit ((Φ α)ᵀ * Φ α) :=
    hgram_diff.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit₀)
  filter_upwards [hgram_unit] with α hα
  exact ((Φ α).isUnit_conjTranspose_mul_self_iff_mulVec_injective).1
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hα)

/-- Fréchet differentiability of the Moore–Penrose pseudoinverse `α ↦ (Φ α).pinv` at a
full-column-rank point `α₀`. -/
theorem hasFDerivAt_pinv_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α₀ : E}
    (hΦ : DifferentiableAt ℝ Φ α₀) (hinj : Function.Injective (Φ α₀).mulVec) :
    ∃ D : E →L[ℝ] Matrix (Fin n) (Fin m) ℝ,
      HasFDerivAt (fun α ↦ (Φ α).pinv) D α₀ := by
  have hunit₀ : IsUnit ((Φ α₀)ᵀ * Φ α₀) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((Φ α₀).isUnit_conjTranspose_mul_self_iff_mulVec_injective).2 hinj
  have hT : HasFDerivAt (fun α ↦ (Φ α)ᵀ) (transposeCLM ∘L fderiv ℝ Φ α₀) α₀ :=
    hasFDerivAt_matrix_transpose hΦ.hasFDerivAt
  have hG : HasFDerivAt (fun α ↦ (Φ α)ᵀ * Φ α)
      (matrixMulDeriv (Φ α₀)ᵀ (Φ α₀) (transposeCLM ∘L fderiv ℝ Φ α₀) (fderiv ℝ Φ α₀)) α₀ :=
    hasFDerivAt_matrix_mul hT hΦ.hasFDerivAt
  have hGinv := hasFDerivAt_matrix_inv hG hunit₀
  have hformula := hasFDerivAt_matrix_mul hGinv hT
  refine ⟨_, hformula.congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_mulVec_injective_of_differentiableAt hΦ hinj] with α hα
  exact pinv_eq_transpose_mul_inv hα

/-- Differentiability of `α ↦ (Φ α).pinv` at a full-column-rank point `α₀`. -/
theorem differentiableAt_pinv_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α₀ : E}
    (hΦ : DifferentiableAt ℝ Φ α₀) (hinj : Function.Injective (Φ α₀).mulVec) :
    DifferentiableAt ℝ (fun α ↦ (Φ α).pinv) α₀ :=
  let ⟨_, hD⟩ := hasFDerivAt_pinv_of_injective hΦ hinj
  hD.differentiableAt

/-- Differentiability of the orthogonal range projector `α ↦ orthProj (Φ α)` at a
full-column-rank point `α₀`. -/
theorem differentiableAt_orthProj_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α₀ : E}
    (hΦ : DifferentiableAt ℝ Φ α₀) (hinj : Function.Injective (Φ α₀).mulVec) :
    DifferentiableAt ℝ (fun α ↦ orthProj (Φ α)) α₀ :=
  differentiableAt_matrix_mul hΦ (differentiableAt_pinv_of_injective hΦ hinj)

/-- Differentiability of the complementary projector `α ↦ orthProjPerp (Φ α)` at a
full-column-rank point `α₀`. -/
theorem differentiableAt_orthProjPerp_of_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α₀ : E}
    (hΦ : DifferentiableAt ℝ Φ α₀) (hinj : Function.Injective (Φ α₀).mulVec) :
    DifferentiableAt ℝ (fun α ↦ orthProjPerp (Φ α)) α₀ := by
  have h1 : DifferentiableAt ℝ (fun _ : E ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) α₀ :=
    (hasFDerivAt_const (1 : Matrix (Fin m) (Fin m) ℝ) α₀).differentiableAt
  exact h1.sub (differentiableAt_orthProj_of_injective hΦ hinj)

end MatrixCalculus

section PartialNotation

/-- `l`-th coordinate unit direction `e_l ∈ ℝ^p`. -/
noncomputable def partialDir (p : ℕ) (l : Fin p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single l 1

theorem partialDir_def (p : ℕ) (l : Fin p) :
    partialDir p l = EuclideanSpace.single l 1 :=
  rfl

/-- Coordinate partial derivative `∂Φ/∂α_l = DΦ(α)[e_l]` (`eq:AP7`). -/
noncomputable def partialMatrix {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (l : Fin p) : Matrix (Fin m) (Fin n) ℝ :=
  fderiv ℝ Φ α (partialDir p l)

theorem partialMatrix_def {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (l : Fin p) :
    partialMatrix Φ α l = fderiv ℝ Φ α (partialDir p l) :=
  rfl

end PartialNotation

section ProjectorDerivatives

/-- Identity `(DP_Φ(α)[h]) Φ(α) = P_Φ^⊥(α) (DΦ(α)[h])` (`eq:AP6`–`eq:AP7`). -/
theorem fderiv_orthProj_mul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * Φ α = orthProjPerp (Φ α) * fderiv ℝ Φ α h := by
  have hid : (fun x ↦ orthProj (Φ x) * Φ x) = Φ := funext fun x ↦ orthProj_mul_self (Φ x)
  have hmul := fderiv_matrix_mul_apply hP hΦ h
  rw [hid] at hmul
  have hsub : fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * Φ α =
      fderiv ℝ Φ α h - orthProj (Φ α) * fderiv ℝ Φ α h :=
    eq_sub_of_add_eq' hmul.symm
  calc
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * Φ α =
        fderiv ℝ Φ α h - orthProj (Φ α) * fderiv ℝ Φ α h := hsub
    _ = (1 - orthProj (Φ α)) * fderiv ℝ Φ α h := by
        rw [Matrix.sub_mul, Matrix.one_mul]
    _ = orthProjPerp (Φ α) * fderiv ℝ Φ α h := rfl

/-- Right-projection formula `(DP_Φ(α)[h]) P_Φ(α) = P_Φ^⊥(α) (DΦ(α)[h]) Φ(α)†`
(`eq:AP8`). -/
theorem fderiv_orthProj_mul_orthProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * orthProj (Φ α) =
      orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv := by
  calc
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * orthProj (Φ α) =
        (fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * Φ α) * (Φ α).pinv := by
        rw [orthProj_def, Matrix.mul_assoc]
    _ = orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv := by
        rw [fderiv_orthProj_mul_self hΦ hP h]

/-- Symmetry of the projector derivative `(DP_Φ(α)[h])ᵀ = DP_Φ(α)[h]` (`eq:AP9`). -/
theorem fderiv_orthProj_isSymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    (fderiv ℝ (fun x ↦ orthProj (Φ x)) α h)ᵀ = fderiv ℝ (fun x ↦ orthProj (Φ x)) α h := by
  have hsymm : (fun x ↦ (orthProj (Φ x))ᵀ) = fun x ↦ orthProj (Φ x) :=
    funext fun x ↦ orthProj_isSymm (Φ x)
  calc
    (fderiv ℝ (fun x ↦ orthProj (Φ x)) α h)ᵀ =
        fderiv ℝ (fun x ↦ (orthProj (Φ x))ᵀ) α h :=
      (fderiv_matrix_transpose_apply hP h).symm
    _ = fderiv ℝ (fun x ↦ orthProj (Φ x)) α h := by rw [hsymm]

/-- Left-projection formula `P_Φ(α) (DP_Φ(α)[h]) = (P_Φ^⊥(α) (DΦ(α)[h]) Φ(α)†)ᵀ`
(`eq:AP9`–`eq:AP10`). -/
theorem orthProj_mul_fderiv_orthProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    orthProj (Φ α) * fderiv ℝ (fun x ↦ orthProj (Φ x)) α h =
      (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ := by
  have ht := congrArg Matrix.transpose (fderiv_orthProj_mul_orthProj hΦ hP h)
  rw [Matrix.transpose_mul, orthProj_isSymm, fderiv_orthProj_isSymm hP h] at ht
  exact ht

/-- Golub–Pereyra derivative of the orthogonal range projector `P_Φ` (`eq:AP11`). -/
theorem fderiv_orthProj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h =
      orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv +
        (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ := by
  have hidem : (fun x ↦ orthProj (Φ x) * orthProj (Φ x)) = fun x ↦ orthProj (Φ x) :=
    funext fun x ↦ orthProj_idempotent (Φ x)
  have hmul := fderiv_matrix_mul_apply hP hP h
  rw [hidem] at hmul
  calc
    fderiv ℝ (fun x ↦ orthProj (Φ x)) α h =
        fderiv ℝ (fun x ↦ orthProj (Φ x)) α h * orthProj (Φ α) +
          orthProj (Φ α) * fderiv ℝ (fun x ↦ orthProj (Φ x)) α h := by
        conv_lhs => rw [hmul, add_comm]
    _ = orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv +
          (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ := by
        rw [fderiv_orthProj_mul_orthProj hΦ hP h, orthProj_mul_fderiv_orthProj hΦ hP h]

/-- Fréchet derivative of the complementary projector `P_Φ^⊥` (`eq:INjacobianofVPfunctional`). -/
theorem fderiv_orthProjPerp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ} {α : E}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (h : E) :
    fderiv ℝ (fun x ↦ orthProjPerp (Φ x)) α h =
      -(orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv +
        (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ) := by
  have hsub : HasFDerivAt (fun x ↦ (1 : Matrix (Fin m) (Fin m) ℝ) - orthProj (Φ x))
      ((0 : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ) - fderiv ℝ (fun x ↦ orthProj (Φ x)) α) α :=
    (hasFDerivAt_const (1 : Matrix (Fin m) (Fin m) ℝ) α).sub hP.hasFDerivAt
  have hperp : (fun x ↦ orthProjPerp (Φ x)) =
      fun x ↦ (1 : Matrix (Fin m) (Fin m) ℝ) - orthProj (Φ x) :=
    rfl
  rw [hperp, hsub.fderiv]
  simp [fderiv_orthProj_eq hΦ hP h]

/-- Golub–Pereyra partial derivative formula `∂_l P_Φ^⊥` (`eq:INjacobianofVPfunctional`). -/
theorem partial_orthProjPerp_eq {p m n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {α : EuclideanSpace ℝ (Fin p)}
    (hΦ : DifferentiableAt ℝ Φ α)
    (hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α) (l : Fin p) :
    partialMatrix (fun x ↦ orthProjPerp (Φ x)) α l =
      -(orthProjPerp (Φ α) * partialMatrix Φ α l * (Φ α).pinv +
        (orthProjPerp (Φ α) * partialMatrix Φ α l * (Φ α).pinv)ᵀ) :=
  fderiv_orthProjPerp_eq hΦ hP (partialDir p l)

/-- Golub–Pereyra partial derivative formula `∂_l P_Φ^⊥` under full column rank at `α`
(`eq:INjacobianofVPfunctional`). -/
theorem partial_orthProjPerp_eq_of_injective {p m n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {α : EuclideanSpace ℝ (Fin p)}
    (hΦ : DifferentiableAt ℝ Φ α) (hinj : Function.Injective (Φ α).mulVec) (l : Fin p) :
    partialMatrix (fun x ↦ orthProjPerp (Φ x)) α l =
      -(orthProjPerp (Φ α) * partialMatrix Φ α l * (Φ α).pinv +
        (orthProjPerp (Φ α) * partialMatrix Φ α l * (Φ α).pinv)ᵀ) :=
  partial_orthProjPerp_eq hΦ (differentiableAt_orthProj_of_injective hΦ hinj) l

end ProjectorDerivatives

section QRComplementDerivative

/-- Full column rank deduced from a partitioned thin QR factorization. -/
theorem IsThinQR.mulVec_injective {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Function.Injective A.mulVec := by
  intro u v huv
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp h.isUnit_R₁
  have hR : R₁⁻¹ * R₁ = 1 := Matrix.nonsing_inv_mul _ hdet
  have hleft : (R₁⁻¹ * Q₁ᵀ) * A = 1 := by
    rw [h.eq_mul, ← Matrix.mul_assoc, Matrix.mul_assoc R₁⁻¹ Q₁ᵀ Q₁, h.transpose_mul_Q₁,
      Matrix.mul_one, hR]
  calc
    u = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u := by simp
    _ = ((R₁⁻¹ * Q₁ᵀ) * A) *ᵥ u := by rw [hleft]
    _ = (R₁⁻¹ * Q₁ᵀ) *ᵥ (A *ᵥ u) := by rw [Matrix.mulVec_mulVec]
    _ = (R₁⁻¹ * Q₁ᵀ) *ᵥ (A *ᵥ v) := by rw [huv]
    _ = ((R₁⁻¹ * Q₁ᵀ) * A) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = v := by rw [hleft, Matrix.one_mulVec]

/-- Differentiating `Q₂(x)ᵀ Φ(x) = 0` yields `(DQ₂ᵀ(α)[h]) Φ(α) = -Q₂(α)ᵀ (DΦ(α)[h])`
(`eq:AP12`–`eq:AP13`). -/
theorem fderiv_Q₂_transpose_mul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : E → Matrix (Fin m) (Fin n) ℝ} {Q₂ : E → Matrix (Fin m) (Fin k) ℝ}
    {R₁ : E → Matrix (Fin n) (Fin n) ℝ} {α : E}
    (hQR : ∀ᶠ x in nhds α, IsThinQR (Φ x) (Q₁ x) (Q₂ x) (R₁ x))
    (hΦ : DifferentiableAt ℝ Φ α) (hQ₂ : DifferentiableAt ℝ Q₂ α) (h : E) :
    fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * Φ α = -(Q₂ α)ᵀ * fderiv ℝ Φ α h := by
  have hQ₂T : DifferentiableAt ℝ (fun x ↦ (Q₂ x)ᵀ) α := differentiableAt_matrix_transpose hQ₂
  have hprod : HasFDerivAt (fun x ↦ (Q₂ x)ᵀ * Φ x)
      (matrixMulDeriv (Q₂ α)ᵀ (Φ α) (fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α) (fderiv ℝ Φ α)) α :=
    hasFDerivAt_matrix_mul hQ₂T.hasFDerivAt hΦ.hasFDerivAt
  have hev : (fun x ↦ (Q₂ x)ᵀ * Φ x) =ᶠ[nhds α] fun _ ↦ (0 : Matrix (Fin k) (Fin n) ℝ) := by
    filter_upwards [hQR] with x hx
    exact hx.Q₂_transpose_mul_self
  have hzero : HasFDerivAt (fun x ↦ (Q₂ x)ᵀ * Φ x) 0 α :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Matrix (Fin k) (Fin n) ℝ) α).congr_of_eventuallyEq hev
  have heq : (Q₂ α)ᵀ * fderiv ℝ Φ α h + fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * Φ α = 0 := by
    have h1 := congrArg (fun L ↦ L h) (hprod.unique hzero)
    simpa [matrixMulDeriv_apply] using h1
  calc
    fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * Φ α = -((Q₂ α)ᵀ * fderiv ℝ Φ α h) :=
      eq_neg_of_add_eq_zero_right heq
    _ = -(Q₂ α)ᵀ * fderiv ℝ Φ α h := by rw [Matrix.neg_mul]

/-- Right-projection identity `(DQ₂ᵀ(α)[h]) P_Φ(α) = -Q₂(α)ᵀ (DΦ(α)[h]) Φ(α)†` (`eq:AP14`). -/
theorem fderiv_Q₂_transpose_mul_orthProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : E → Matrix (Fin m) (Fin n) ℝ} {Q₂ : E → Matrix (Fin m) (Fin k) ℝ}
    {R₁ : E → Matrix (Fin n) (Fin n) ℝ} {α : E}
    (hQR : ∀ᶠ x in nhds α, IsThinQR (Φ x) (Q₁ x) (Q₂ x) (R₁ x))
    (hΦ : DifferentiableAt ℝ Φ α) (hQ₂ : DifferentiableAt ℝ Q₂ α) (h : E) :
    fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * orthProj (Φ α) =
      -(Q₂ α)ᵀ * fderiv ℝ Φ α h * (Φ α).pinv := by
  calc
    fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * orthProj (Φ α) =
        (fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * Φ α) * (Φ α).pinv := by
        rw [orthProj_def, Matrix.mul_assoc]
    _ = -(Q₂ α)ᵀ * fderiv ℝ Φ α h * (Φ α).pinv := by
        rw [fderiv_Q₂_transpose_mul_self hQR hΦ hQ₂ h]

/-- Left multiplication of `DP_Φ(α)[h]` by `Q₂(α)ᵀ`:
`Q₂(α)ᵀ (DP_Φ(α)[h]) = Q₂(α)ᵀ (DΦ(α)[h]) Φ(α)†`, explaining why the literal RHS of `eq:AP17`
sums to zero. -/
theorem Q₂_transpose_mul_fderiv_orthProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} {α : E}
    (hqr : IsThinQR (Φ α) Q₁ Q₂ R₁)
    (hΦ : DifferentiableAt ℝ Φ α) (h : E) :
    Q₂ᵀ * fderiv ℝ (fun x ↦ orthProj (Φ x)) α h = Q₂ᵀ * fderiv ℝ Φ α h * (Φ α).pinv := by
  have hP : DifferentiableAt ℝ (fun x ↦ orthProj (Φ x)) α :=
    differentiableAt_orthProj_of_injective hΦ hqr.mulVec_injective
  have hpinv_Q₂ : (Φ α).pinv * Q₂ = 0 := by
    rw [hqr.pinv_eq, Matrix.mul_assoc, hqr.Q₁_transpose_mul_Q₂, Matrix.mul_zero]
  have hsecond : Q₂ᵀ * (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ = 0 := by
    calc
      Q₂ᵀ * (orthProjPerp (Φ α) * fderiv ℝ Φ α h * (Φ α).pinv)ᵀ =
          (Q₂ᵀ * ((Φ α).pinv)ᵀ) * (orthProjPerp (Φ α) * fderiv ℝ Φ α h)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Φ α).pinv * Q₂)ᵀ * (orthProjPerp (Φ α) * fderiv ℝ Φ α h)ᵀ := by
          rw [← Matrix.transpose_mul]
      _ = 0 := by rw [hpinv_Q₂, Matrix.transpose_zero, Matrix.zero_mul]
  rw [fderiv_orthProj_eq hΦ hP h, Matrix.mul_add, hsecond, add_zero, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hqr.Q₂_transpose_mul_orthProjPerp]

/-- Repaired Fréchet derivative decomposition for `Q₂ᵀ` (`eq:AP17` / Kaufman 1975 Eq. 2.6):
`DQ₂ᵀ(α)[h] = -Q₂(α)ᵀ (DΦ(α)[h]) Φ(α)† + (DQ₂ᵀ(α)[h]) P_Φ^⊥(α)`. -/
theorem fderiv_Q₂_transpose_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n k : ℕ} {Φ : E → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : E → Matrix (Fin m) (Fin n) ℝ} {Q₂ : E → Matrix (Fin m) (Fin k) ℝ}
    {R₁ : E → Matrix (Fin n) (Fin n) ℝ} {α : E}
    (hQR : ∀ᶠ x in nhds α, IsThinQR (Φ x) (Q₁ x) (Q₂ x) (R₁ x))
    (hΦ : DifferentiableAt ℝ Φ α) (hQ₂ : DifferentiableAt ℝ Q₂ α) (h : E) :
    fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h =
      -(Q₂ α)ᵀ * fderiv ℝ Φ α h * (Φ α).pinv +
        fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * orthProjPerp (Φ α) := by
  have hsplit : fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h =
      fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * orthProj (Φ α) +
        fderiv ℝ (fun x ↦ (Q₂ x)ᵀ) α h * orthProjPerp (Φ α) := by
    rw [← Matrix.mul_add, orthProjPerp_def, add_sub_cancel, Matrix.mul_one]
  conv_lhs => rw [hsplit, fderiv_Q₂_transpose_mul_orthProj hQR hΦ hQ₂ h]

/-- Repaired coordinate partial derivative decomposition for `Q₂ᵀ` (`eq:AP17` /
Kaufman 1975 Eq. 2.6):
`∂_l(Q₂ᵀ) = -Q₂ᵀ (∂_l Φ) Φ† + (∂_l(Q₂ᵀ)) P_Φ^⊥`. -/
theorem partial_Q₂_transpose_eq {p m n k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {Q₂ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin k) ℝ}
    {R₁ : EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    {α : EuclideanSpace ℝ (Fin p)}
    (hQR : ∀ᶠ x in nhds α, IsThinQR (Φ x) (Q₁ x) (Q₂ x) (R₁ x))
    (hΦ : DifferentiableAt ℝ Φ α) (hQ₂ : DifferentiableAt ℝ Q₂ α) (l : Fin p) :
    partialMatrix (fun x ↦ (Q₂ x)ᵀ) α l =
      -(Q₂ α)ᵀ * partialMatrix Φ α l * (Φ α).pinv +
        partialMatrix (fun x ↦ (Q₂ x)ᵀ) α l * orthProjPerp (Φ α) :=
  fderiv_Q₂_transpose_eq hQR hΦ hQ₂ (partialDir p l)

end QRComplementDerivative

end

end Papers.arxiv_2401_02301
