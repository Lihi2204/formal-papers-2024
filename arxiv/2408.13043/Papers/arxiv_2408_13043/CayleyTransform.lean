module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2408_13043.Defs

/-!
# Cayley Transforms for Quadratic Matrix Lie Groups (`arXiv:2408.13043`, Section 1 & Section 2.1)

This module formalizes Section 1 and Section 2.1 of B. Wembe, C. Offen, S. Maslovskaya,
S. Ober-Blöbaum, and P. Singh, *"Commutator-free Cayley methods"* (`arXiv:2408.13043`):

1. **Quadratic matrix Lie groups and Lie algebras** (Eqs. (1)–(2), (4)–(5),
   `main_arxiv.tex:135–149, 217–234`):
   multiplicative group closure and inversion in `quadraticLieGroup J`, Lie bracket and symmetric
   triple product ($A B A$) closure in `quadraticLieAlgebra J`, closure under `cayleyOdeRhs`,
   tangency characterization of the quadratic invariant $Y(t) J Y(t)^* = J$, and specializations
   to the unitary group ($J = I$), the symplectic block matrix `symplecticBlockJ`, and the
   Minkowski signature matrix `lorentzSignatureMatrix`.
2. **General $c$-Cayley transform and $1/2$-Cayley transform** (`main_arxiv.tex:235–258`):
   spectral invertibility criteria, factor commutation, structure preservation
   $\mathrm{Cay}_c : \tilde{\mathfrak{g}}(J, c) \to \widetilde{G}(J, c)$, product closure,
   two-sided inversion with `cCayleyInv`, and the bundled equivalence `cCayleyEquiv`
   (and its $c = 1/2$ specialization `cayleyTransformEquiv`).
3. **Remark 1** (`main_arxiv.tex:307–312`):
   for the unitary Lie algebra $\mathfrak{u}_n(\mathbb{C})$ ($J = I$), $2 \notin \sigma(\Omega)$
   automatically holds for every skew-Hermitian matrix $\Omega$, so
   $\tilde{\mathfrak{u}}_n(\mathbb{C}) = \mathfrak{u}_n(\mathbb{C})$.
4. **Lemma 2.1** (`lemma:1`, Eqs. (6)–(8), `main_arxiv.tex:259–305`):
   the factored identity
   `cayleyOdeRhs A Ω = (1 - (2⁻¹ : ℂ) • Ω) * A * (1 + (2⁻¹ : ℂ) • Ω)`, intermediate identities
   `eq:proof-lemma-11` and `eq:proof-lemma-12`, and the differential/algebraic equivalence between
   $\dot{Y}(t) = A(t) Y(t)$ via $Y(t) = \mathrm{Cay}(\Omega(t)) Y_0$ and the Cayley differential
   equation $\dot{\Omega}(t) = A(t) - \frac{1}{2}[\Omega, A(t)] - \frac{1}{4}\Omega A(t)\Omega$.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix
open scoped Matrix ComplexOrder Matrix.Norms.Operator

/-! ### 1. Quadratic Lie Group and Lie Algebra Structure -/

private theorem isUnit_of_mul_eq_one_left {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit A := by
  rw [isUnit_iff_isUnit_det]
  have hdet : A.det * B.det = 1 := by rw [← det_mul, h, det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

private theorem isUnit_of_mul_eq_one_right' {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit B := by
  rw [isUnit_iff_isUnit_det]
  have hdet : B.det * A.det = 1 := by rw [mul_comm, ← det_mul, h, det_one]
  exact isUnit_iff_exists_inv.mpr ⟨A.det, hdet⟩

private theorem nonsing_inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : B⁻¹ = A := by
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp (isUnit_of_mul_eq_one_right' h)
  calc
    B⁻¹ = (A * B) * B⁻¹ := by rw [h, Matrix.one_mul]
    _ = A * (B * B⁻¹) := by rw [Matrix.mul_assoc]
    _ = A := by rw [mul_nonsing_inv B hdetB, Matrix.mul_one]

private theorem isUnit_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  rcases hM with ⟨u, rfl⟩
  rw [← Matrix.coe_units_inv]
  exact u⁻¹.isUnit

/-- The identity matrix belongs to `quadraticLieGroup J` for any `J`. -/
theorem isQuadraticLieGroupElem_one {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) : IsQuadraticLieGroupElem J 1 := by
  rw [← mem_quadraticLieSubmonoid_iff]
  exact (quadraticLieSubmonoid J).one_mem

/-- `IsQuadraticLieGroupElem J` is closed under matrix multiplication. -/
theorem IsQuadraticLieGroupElem.mul {n : Type*} [Fintype n] [DecidableEq n]
    {J A B : Matrix n n ℂ}
    (hA : IsQuadraticLieGroupElem J A) (hB : IsQuadraticLieGroupElem J B) :
    IsQuadraticLieGroupElem J (A * B) := by
  rw [← mem_quadraticLieSubmonoid_iff] at hA hB ⊢
  exact (quadraticLieSubmonoid J).mul_mem hA hB

/-- If `J` is invertible (`IsUnit J`) and `M * J * Mᴴ = J`, then `M` is automatically invertible. -/
theorem isUnit_of_mul_conjTranspose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {J M : Matrix n n ℂ} (hJ : IsUnit J) (hM : M * J * Mᴴ = J) : IsUnit M := by
  rw [isUnit_iff_isUnit_det] at hJ ⊢
  have hdet : (M * J * Mᴴ).det = J.det := congrArg Matrix.det hM
  rw [det_mul, det_mul] at hdet
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (hdet ▸ hJ))

/-- When `IsUnit J`, membership in `quadraticLieGroup J` reduces to `M * J * Mᴴ = J`. -/
theorem isQuadraticLieGroupElem_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {J M : Matrix n n ℂ} (hJ : IsUnit J) :
    IsQuadraticLieGroupElem J M ↔ M * J * Mᴴ = J := by
  rw [isQuadraticLieGroupElem_iff]
  exact ⟨fun h => h.2, fun h => ⟨isUnit_of_mul_conjTranspose_eq hJ h, h⟩⟩

/-- `IsQuadraticLieGroupElem J` is closed under matrix inversion. -/
theorem IsQuadraticLieGroupElem.inv {n : Type*} [Fintype n] [DecidableEq n]
    {J M : Matrix n n ℂ} (hM : IsQuadraticLieGroupElem J M) :
    IsQuadraticLieGroupElem J M⁻¹ := by
  rw [isQuadraticLieGroupElem_iff] at hM ⊢
  rcases hM with ⟨hMu, hMJ⟩
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hMu
  have hleft : M⁻¹ * M = 1 := nonsing_inv_mul M hdet
  have hright : Mᴴ * (M⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hleft, conjTranspose_one]
  refine ⟨isUnit_nonsing_inv hMu, ?_⟩
  calc
    M⁻¹ * J * (M⁻¹)ᴴ = M⁻¹ * (M * J * Mᴴ) * (M⁻¹)ᴴ := by rw [hMJ]
    _ = (M⁻¹ * M) * J * (Mᴴ * (M⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]

/-- The zero matrix belongs to the quadratic Lie algebra $\mathfrak{g}(J)$. -/
theorem IsQuadraticLieAlgebraElem.zero {n : Type*} [Fintype n]
    (J : Matrix n n ℂ) : IsQuadraticLieAlgebraElem J 0 := by
  rw [← mem_quadraticLieAlgebra_iff]
  exact (quadraticLieAlgebra J).zero_mem

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under addition. -/
theorem IsQuadraticLieAlgebraElem.add {n : Type*} [Fintype n]
    {J A B : Matrix n n ℂ}
    (hA : IsQuadraticLieAlgebraElem J A) (hB : IsQuadraticLieAlgebraElem J B) :
    IsQuadraticLieAlgebraElem J (A + B) := by
  rw [← mem_quadraticLieAlgebra_iff] at hA hB ⊢
  exact (quadraticLieAlgebra J).add_mem hA hB

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under negation. -/
theorem IsQuadraticLieAlgebraElem.neg {n : Type*} [Fintype n]
    {J A : Matrix n n ℂ} (hA : IsQuadraticLieAlgebraElem J A) :
    IsQuadraticLieAlgebraElem J (-A) := by
  rw [← mem_quadraticLieAlgebra_iff] at hA ⊢
  exact (quadraticLieAlgebra J).neg_mem hA

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under subtraction. -/
theorem IsQuadraticLieAlgebraElem.sub {n : Type*} [Fintype n]
    {J A B : Matrix n n ℂ}
    (hA : IsQuadraticLieAlgebraElem J A) (hB : IsQuadraticLieAlgebraElem J B) :
    IsQuadraticLieAlgebraElem J (A - B) := by
  rw [← mem_quadraticLieAlgebra_iff] at hA hB ⊢
  exact (quadraticLieAlgebra J).sub_mem hA hB

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under real scalar multiplication. -/
theorem IsQuadraticLieAlgebraElem.real_smul {n : Type*} [Fintype n]
    {J A : Matrix n n ℂ} (r : ℝ) (hA : IsQuadraticLieAlgebraElem J A) :
    IsQuadraticLieAlgebraElem J (r • A) := by
  rw [← mem_quadraticLieAlgebra_iff] at hA ⊢
  exact (quadraticLieAlgebra J).smul_mem r hA

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under multiplication by `(r : ℂ)`. -/
theorem IsQuadraticLieAlgebraElem.ofReal_smul {n : Type*} [Fintype n]
    {J A : Matrix n n ℂ} (r : ℝ) (hA : IsQuadraticLieAlgebraElem J A) :
    IsQuadraticLieAlgebraElem J ((r : ℂ) • A) := by
  simpa [Complex.real_smul] using hA.real_smul r

/-- Rewriting relation $\Omega J = -(J \Omega^*)$ for $\Omega \in \mathfrak{g}(J)$. -/
theorem IsQuadraticLieAlgebraElem.mul_eq_neg {n : Type*} [Fintype n]
    {J Ω : Matrix n n ℂ} (hΩ : IsQuadraticLieAlgebraElem J Ω) :
    Ω * J = -(J * Ωᴴ) := by
  rw [isQuadraticLieAlgebraElem_iff] at hΩ
  exact eq_neg_of_add_eq_zero_left hΩ

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under the matrix commutator
$[A, B] = A B - B A$. -/
theorem IsQuadraticLieAlgebraElem.matrixCommutator {n : Type*} [Fintype n]
    {J A B : Matrix n n ℂ}
    (hA : IsQuadraticLieAlgebraElem J A) (hB : IsQuadraticLieAlgebraElem J B) :
    IsQuadraticLieAlgebraElem J (Papers.arxiv_2408_13043.matrixCommutator A B) := by
  rw [isQuadraticLieAlgebraElem_iff, matrixCommutator_def]
  have hAB : A * B * J = J * (B * A)ᴴ := by
    calc
      A * B * J = A * (B * J) := by rw [Matrix.mul_assoc]
      _ = -((A * J) * Bᴴ) := by rw [hB.mul_eq_neg]; simp [Matrix.mul_assoc]
      _ = J * (B * A)ᴴ := by rw [hA.mul_eq_neg]; simp [conjTranspose_mul, Matrix.mul_assoc]
  have hBA : B * A * J = J * (A * B)ᴴ := by
    calc
      B * A * J = B * (A * J) := by rw [Matrix.mul_assoc]
      _ = -((B * J) * Aᴴ) := by rw [hA.mul_eq_neg]; simp [Matrix.mul_assoc]
      _ = J * (A * B)ᴴ := by rw [hB.mul_eq_neg]; simp [conjTranspose_mul, Matrix.mul_assoc]
  calc
    (A * B - B * A) * J + J * (A * B - B * A)ᴴ
      = (A * B * J - B * A * J) + (J * (A * B)ᴴ - J * (B * A)ᴴ) := by
        simp [Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub]
    _ = 0 := by rw [hAB, hBA]; abel

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under the symmetric triple product
$A B A$ (`main_arxiv.tex:266, 558`). -/
theorem IsQuadraticLieAlgebraElem.sandwich {n : Type*} [Fintype n]
    {J A B : Matrix n n ℂ}
    (hA : IsQuadraticLieAlgebraElem J A) (hB : IsQuadraticLieAlgebraElem J B) :
    IsQuadraticLieAlgebraElem J (A * B * A) := by
  rw [isQuadraticLieAlgebraElem_iff]
  have hABA : A * B * A * J = -(J * (A * B * A)ᴴ) := by
    calc
      A * B * A * J = A * B * (A * J) := by simp only [Matrix.mul_assoc]
      _ = -(A * (B * J) * Aᴴ) := by rw [hA.mul_eq_neg]; simp [Matrix.mul_assoc]
      _ = (A * J) * Bᴴ * Aᴴ := by rw [hB.mul_eq_neg]; simp [Matrix.mul_assoc]
      _ = -(J * (A * B * A)ᴴ) := by
        rw [hA.mul_eq_neg]; simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [hABA, neg_add_cancel]

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ is closed under cubing $\Omega \mapsto \Omega^3$. -/
theorem IsQuadraticLieAlgebraElem.pow_three {n : Type*} [Fintype n] [DecidableEq n]
    {J Ω : Matrix n n ℂ} (hΩ : IsQuadraticLieAlgebraElem J Ω) :
    IsQuadraticLieAlgebraElem J (Ω ^ 3) := by
  have h3 : Ω ^ 3 = Ω * Ω * Ω := by simp [pow_succ, pow_zero]
  rw [h3]
  exact hΩ.sandwich hΩ

/-- The Cayley ODE right-hand side
$\mathrm{cayleyOdeRhs}(A, \Omega) = A - \frac{1}{2}[\Omega, A] - \frac{1}{4}\Omega A \Omega$
maps $\mathfrak{g}(J) \times \mathfrak{g}(J)$ into $\mathfrak{g}(J)$
(Lemma 2.1, Eq. (6), `main_arxiv.tex:266, 315`). -/
theorem IsQuadraticLieAlgebraElem.cayleyOdeRhs {n : Type*} [Fintype n]
    {J A Ω : Matrix n n ℂ}
    (hA : IsQuadraticLieAlgebraElem J A) (hΩ : IsQuadraticLieAlgebraElem J Ω) :
    IsQuadraticLieAlgebraElem J (Papers.arxiv_2408_13043.cayleyOdeRhs A Ω) := by
  rw [cayleyOdeRhs_def]
  have h1 : IsQuadraticLieAlgebraElem J
      ((2⁻¹ : ℂ) • Papers.arxiv_2408_13043.matrixCommutator Ω A) := by
    simpa using (hΩ.matrixCommutator hA).ofReal_smul (2⁻¹ : ℝ)
  have h2 : IsQuadraticLieAlgebraElem J ((4⁻¹ : ℂ) • (Ω * A * Ω)) := by
    simpa using (hΩ.sandwich hA).ofReal_smul (4⁻¹ : ℝ)
  exact (hA.sub h1).sub h2

/-! ### Classical Specializations ($J = I$, Symplectic $J$, Lorentz $J$) and Tangency -/

/-- For $J = I$, the quadratic matrix Lie group $G(I)$ coincides with the unitary group
$\mathrm{U}_n(\mathbb{C})$ (`main_arxiv.tex:148, 230`). -/
theorem isQuadraticLieGroupElem_one_iff_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} :
    IsQuadraticLieGroupElem 1 M ↔ M ∈ Matrix.unitaryGroup n ℂ := by
  rw [isQuadraticLieGroupElem_iff_of_isUnit isUnit_one, Matrix.mul_one,
    Matrix.mem_unitaryGroup_iff]
  rfl

/-- For $J = I$, the quadratic Lie algebra $\mathfrak{g}(I)$ consists of the skew-Hermitian
matrices $\Omega + \Omega^* = 0$ (`main_arxiv.tex:231`). -/
theorem isQuadraticLieAlgebraElem_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} :
    IsQuadraticLieAlgebraElem 1 Ω ↔ Ω + Ωᴴ = 0 := by
  rw [isQuadraticLieAlgebraElem_iff, Matrix.mul_one, Matrix.one_mul]

/-- The canonical symplectic block matrix $J = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$
satisfies $J^2 = -I$ (`main_arxiv.tex:143–146, 231–233`). -/
theorem symplecticBlockJ_sq (m : Type*) [Fintype m] [DecidableEq m] :
    (symplecticBlockJ m) ^ 2 = -1 := by
  rw [sq, symplecticBlockJ_def, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- The canonical symplectic block matrix is skew-Hermitian: $J^* = -J$. -/
theorem symplecticBlockJ_conjTranspose (m : Type*) [DecidableEq m] :
    (symplecticBlockJ m)ᴴ = -symplecticBlockJ m := by
  rw [symplecticBlockJ_def, fromBlocks_conjTranspose]
  ext (i | i) (j | j) <;> simp

/-- The canonical symplectic block matrix `symplecticBlockJ m` is nonsingular (`IsUnit`). -/
theorem isUnit_symplecticBlockJ (m : Type*) [Fintype m] [DecidableEq m] :
    IsUnit (symplecticBlockJ m) := by
  refine isUnit_of_mul_eq_one_left (B := -symplecticBlockJ m) ?_
  rw [mul_neg, ← sq, symplecticBlockJ_sq, neg_neg]

/-- The Minkowski signature matrix $J = \mathrm{diag}(1, 1, 1, -1)$ satisfies $J^2 = I$
(`main_arxiv.tex:146`). -/
theorem lorentzSignatureMatrix_sq : lorentzSignatureMatrix ^ 2 = 1 := by
  rw [sq, lorentzSignatureMatrix_def, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Minkowski signature matrix is Hermitian: $J^* = J$. -/
theorem lorentzSignatureMatrix_conjTranspose :
    lorentzSignatureMatrixᴴ = lorentzSignatureMatrix := by
  rw [lorentzSignatureMatrix_def, diagonal_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Minkowski signature matrix `lorentzSignatureMatrix` is nonsingular (`IsUnit`). -/
theorem isUnit_lorentzSignatureMatrix : IsUnit lorentzSignatureMatrix := by
  refine isUnit_of_mul_eq_one_left (B := lorentzSignatureMatrix) ?_
  rw [← sq, lorentzSignatureMatrix_sq]

/-- Tangency characterization of quadratic Lie group invariance (`main_arxiv.tex:141, 217`):
if $Y(s)$ satisfies $\dot{Y}(t) = A Y(t)$ with $Y(t) J Y(t)^* = J$, then the derivative of the
quadratic form $s \mapsto Y(s) J Y(s)^*$ at $t$ is $A J + J A^*$. -/
theorem hasDerivAt_quadraticInvariant {n : Type*} [Fintype n]
    {Y : ℝ → Matrix n n ℂ} {J A : Matrix n n ℂ} {t : ℝ}
    (hY : HasDerivAt Y (A * Y t) t) (hInv : Y t * J * (Y t)ᴴ = J) :
    HasDerivAt (fun s => Y s * J * (Y s)ᴴ) (A * J + J * Aᴴ) t := by
  classical
  have : @ContinuousStar (Matrix n n ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    ⟨continuous_pi fun i => continuous_pi fun j => by
      have hcont : Continuous (fun a : Matrix n n ℂ => a j i) :=
        (continuous_apply i).comp (continuous_apply j)
      exact hcont.star⟩
  have hQuad : HasDerivAt (fun s => Y s * J * (Y s)ᴴ)
      (A * Y t * J * (Y t)ᴴ + Y t * J * (A * Y t)ᴴ) t :=
    (hY.mul_const J).mul hY.star
  have hEq : A * Y t * J * (Y t)ᴴ + Y t * J * (A * Y t)ᴴ = A * J + J * Aᴴ := by
    calc
      A * Y t * J * (Y t)ᴴ + Y t * J * (A * Y t)ᴴ
        = A * (Y t * J * (Y t)ᴴ) + (Y t * J * (Y t)ᴴ) * Aᴴ := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = A * J + J * Aᴴ := by rw [hInv]
  rwa [hEq] at hQuad

/-- The instantaneous derivative $A J + J A^*$ of the quadratic invariant vanishes if and only if
$A \in \mathfrak{g}(J)$ (`main_arxiv.tex:141, 217`). -/
theorem hasDerivAt_quadraticInvariant_zero_iff {n : Type*} [Fintype n]
    {Y : ℝ → Matrix n n ℂ} {J A : Matrix n n ℂ} {t : ℝ}
    (hY : HasDerivAt Y (A * Y t) t) (hInv : Y t * J * (Y t)ᴴ = J) :
    HasDerivAt (fun s => Y s * J * (Y s)ᴴ) 0 t ↔ IsQuadraticLieAlgebraElem J A := by
  rw [isQuadraticLieAlgebraElem_iff]
  have hD := hasDerivAt_quadraticInvariant hY hInv
  exact ⟨fun h0 => hD.unique h0, fun hA => hA ▸ hD⟩

/-! ### 2. General $c$-Cayley Transform and $1/2$-Cayley Transform -/

/-- For $c \ne 0$, $c^{-1} \notin \sigma(\Omega)$ if and only if $I - c \Omega$ is invertible
(`main_arxiv.tex:235–247`). -/
theorem notMem_spectrum_inv_iff_isUnit_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) (Ω : Matrix n n ℂ) :
    c⁻¹ ∉ spectrum ℂ Ω ↔ IsUnit (1 - c • Ω) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro h
    have hcUnit : IsUnit (c • (1 : Matrix n n ℂ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit hc).map (algebraMap ℂ (Matrix n n ℂ))
    have hmul : (c • (1 : Matrix n n ℂ)) * (c⁻¹ • (1 : Matrix n n ℂ) - Ω) = 1 - c • Ω := by
      rw [Matrix.mul_sub, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul,
        smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [← hmul]
    exact hcUnit.mul h
  · intro h
    have hcinvUnit : IsUnit (c⁻¹ • (1 : Matrix n n ℂ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit (inv_ne_zero hc)).map (algebraMap ℂ (Matrix n n ℂ))
    have hmul : (c⁻¹ • (1 : Matrix n n ℂ)) * (1 - c • Ω) = c⁻¹ • (1 : Matrix n n ℂ) - Ω := by
      rw [Matrix.mul_sub, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [← hmul]
    exact hcinvUnit.mul h

/-- For $c \ne 0$, $-c^*/c \notin \sigma(A)$ if and only if $I + (c / c^*) A$ is invertible
(`main_arxiv.tex:244–247`). -/
theorem notMem_spectrum_neg_star_div_iff_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    -(star c / c) ∉ spectrum ℂ A ↔ IsUnit (1 + (c / star c) • A) := by
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  have hdiv : -(c / star c) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc hsc)
  have hinv : (-(c / star c))⁻¹ = -(star c / c) := by rw [inv_neg, inv_div]
  have hsub : (1 : Matrix n n ℂ) - (-(c / star c)) • A = 1 + (c / star c) • A := by
    rw [neg_smul, sub_neg_eq_add]
  rw [← hinv, notMem_spectrum_inv_iff_isUnit_one_sub hdiv A, hsub]

/-- Any two linear factors $I - a \Omega$ and $I + b \Omega$ commute. -/
theorem commute_one_sub_smul_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) (a b : ℂ) :
    Commute (1 - a • Ω) (1 + b • Ω) := by
  change (1 - a • Ω) * (1 + b • Ω) = (1 + b • Ω) * (1 - a • Ω)
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
  rw [mul_comm b a]
  abel

private theorem commute_nonsing_inv_left {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : IsUnit M) (h : Commute M N) :
    Commute M⁻¹ N := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  change M⁻¹ * N = N * M⁻¹
  calc
    M⁻¹ * N = M⁻¹ * (N * (M * M⁻¹)) := by rw [mul_nonsing_inv M hdet, Matrix.mul_one]
    _ = (M⁻¹ * M) * N * M⁻¹ := by
      rw [← Matrix.mul_assoc N M M⁻¹, ← h.eq]
      simp only [Matrix.mul_assoc]
    _ = N * M⁻¹ := by rw [nonsing_inv_mul M hdet, Matrix.one_mul]

/-- If $I - c \Omega$ is invertible, then $(I - c \Omega)^{-1}$ and $I + c^* \Omega$ commute. -/
theorem commute_inv_one_sub_smul_one_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} {c : ℂ} (h : IsUnit (1 - c • Ω)) :
    Commute (1 - c • Ω)⁻¹ (1 + star c • Ω) :=
  commute_nonsing_inv_left h (commute_one_sub_smul_one_add_smul Ω c (star c))

/-- Commuted factor form $\mathrm{Cay}(\Omega, c) = (I + c^* \Omega)(I - c \Omega)^{-1}$. -/
theorem cCayley_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} {c : ℂ} (h : IsUnit (1 - c • Ω)) :
    cCayley Ω c = (1 + star c • Ω) * (1 - c • Ω)⁻¹ := by
  rw [cCayley_def, (commute_inv_one_sub_smul_one_add_smul h).eq]

/-- Commuted factor form $\mathrm{Cay}(\Omega) = (I + \Omega/2)(I - \Omega/2)^{-1}$. -/
theorem cayleyTransform_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (h : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) :
    cayleyTransform Ω = (1 + (2⁻¹ : ℂ) • Ω) * (1 - (2⁻¹ : ℂ) • Ω)⁻¹ := by
  simpa [cayleyTransform_eq_cCayley] using cCayley_eq_mul_inv (c := (2⁻¹ : ℂ)) h

/-- The $c$-Cayley transform maps the admissible Lie algebra domain $\tilde{\mathfrak{g}}(J, c)$
into the quadratic matrix Lie group $G(J)$ (`main_arxiv.tex:246–250`). -/
theorem cCayley_mem_quadraticLieGroup {n : Type*} [Fintype n] [DecidableEq n]
    {J Ω : Matrix n n ℂ} {c : ℂ}
    (hJ : IsUnit J) (hc : c ≠ 0) (hΩ : Ω ∈ cayleyAlgDomain J c) :
    cCayley Ω c ∈ quadraticLieGroup J := by
  rw [mem_cayleyAlgDomain_iff] at hΩ
  rcases hΩ with ⟨hΩalg, hΩspec⟩
  have hUnit : IsUnit (1 - c • Ω) := (notMem_spectrum_inv_iff_isUnit_one_sub hc Ω).mp hΩspec
  have hdet : IsUnit (1 - c • Ω).det := (isUnit_iff_isUnit_det _).mp hUnit
  rw [mem_quadraticLieGroup_iff, isQuadraticLieGroupElem_iff_of_isUnit hJ, cCayley_def]
  have hJplus : J * (1 + star c • Ω)ᴴ = (1 - c • Ω) * J := by
    calc
      J * (1 + star c • Ω)ᴴ = J + c • (J * Ωᴴ) := by
        simp [conjTranspose_add, conjTranspose_smul, Matrix.mul_add]
      _ = J - c • (Ω * J) := by rw [hΩalg.mul_eq_neg, smul_neg, sub_neg_eq_add]
      _ = (1 - c • Ω) * J := by simp [Matrix.sub_mul]
  have hJminus : (1 + star c • Ω) * J = J * (1 - c • Ω)ᴴ := by
    calc
      (1 + star c • Ω) * J = J + star c • (Ω * J) := by simp [Matrix.add_mul]
      _ = J - star c • (J * Ωᴴ) := by rw [hΩalg.mul_eq_neg, smul_neg, sub_eq_add_neg]
      _ = J * (1 - c • Ω)ᴴ := by simp [conjTranspose_sub, conjTranspose_smul, Matrix.mul_sub]
  have hleft : (1 - c • Ω)⁻¹ * (1 - c • Ω) = 1 := nonsing_inv_mul _ hdet
  have hright : (1 - c • Ω)ᴴ * ((1 - c • Ω)⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, hleft, conjTranspose_one]
  have hcomm : (1 + star c • Ω) * (1 - c • Ω) = (1 - c • Ω) * (1 + star c • Ω) :=
    (commute_one_sub_smul_one_add_smul Ω c (star c)).symm.eq
  calc
    (1 - c • Ω)⁻¹ * (1 + star c • Ω) * J * ((1 - c • Ω)⁻¹ * (1 + star c • Ω))ᴴ
      = (1 - c • Ω)⁻¹ * (1 + star c • Ω) * (J * (1 + star c • Ω)ᴴ) * ((1 - c • Ω)⁻¹)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (1 - c • Ω)⁻¹ * ((1 + star c • Ω) * (1 - c • Ω)) * J * ((1 - c • Ω)⁻¹)ᴴ := by
        rw [hJplus]; simp only [Matrix.mul_assoc]
    _ = ((1 - c • Ω)⁻¹ * (1 - c • Ω)) * ((1 + star c • Ω) * J) * ((1 - c • Ω)⁻¹)ᴴ := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = J * ((1 - c • Ω)ᴴ * ((1 - c • Ω)⁻¹)ᴴ) := by
        rw [hleft, Matrix.one_mul, hJminus, Matrix.mul_assoc]
    _ = J := by rw [hright, Matrix.mul_one]

/-- Products of $c_k$-Cayley transforms of elements $\Omega_k \in \tilde{\mathfrak{g}}(J, c_k)$
remain in the quadratic matrix Lie group $G(J)$ (`main_arxiv.tex:249`). -/
theorem list_prod_cCayley_mem_quadraticLieGroup {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} (hJ : IsUnit J)
    (l : List (Matrix n n ℂ × ℂ))
    (hl : ∀ p ∈ l, p.2 ≠ 0 ∧ p.1 ∈ cayleyAlgDomain J p.2) :
    (l.map fun p => cCayley p.1 p.2).prod ∈ quadraticLieGroup J := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, mem_quadraticLieGroup_iff]
    exact isQuadraticLieGroupElem_one J
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, mem_quadraticLieGroup_iff]
    have hp := hl p List.mem_cons_self
    have hhead : IsQuadraticLieGroupElem J (cCayley p.1 p.2) :=
      (mem_quadraticLieGroup_iff J _).mp (cCayley_mem_quadraticLieGroup hJ hp.1 hp.2)
    have htail : IsQuadraticLieGroupElem J (ps.map fun q => cCayley q.1 q.2).prod :=
      (mem_quadraticLieGroup_iff J _).mp
        (ih fun q hq => hl q (List.mem_cons_of_mem p hq))
    exact hhead.mul htail

private theorem ne_zero_of_add_star_ne_zero {c : ℂ} (hc : c + star c ≠ 0) : c ≠ 0 := by
  rintro rfl
  simp at hc

private theorem one_sub_mul_one_add_div_cCayley {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} {c : ℂ} (hc : c ≠ 0) (hUnit : IsUnit (1 - c • Ω)) :
    (1 - c • Ω) * (1 + (c / star c) • cCayley Ω c) =
      ((c + star c) / star c) • (1 : Matrix n n ℂ) := by
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  have hdet : IsUnit (1 - c • Ω).det := (isUnit_iff_isUnit_det _).mp hUnit
  have hmul : (1 - c • Ω) * cCayley Ω c = 1 + star c • Ω := by
    rw [cCayley_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  calc
    (1 - c • Ω) * (1 + (c / star c) • cCayley Ω c)
      = (1 - c • Ω) + (c / star c) • ((1 - c • Ω) * cCayley Ω c) := by
        rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm]
    _ = 1 - c • Ω + (c / star c) • (1 : Matrix n n ℂ) + ((c / star c) * star c) • Ω := by
        rw [hmul, smul_add, smul_smul, add_assoc]
    _ = 1 + (c / star c) • (1 : Matrix n n ℂ) := by
        rw [div_mul_cancel₀ c hsc]; abel
    _ = ((c + star c) / star c) • (1 : Matrix n n ℂ) := by
        rw [add_div, div_self hsc, add_smul, one_smul, add_comm]

/-- When $c + c^* \ne 0$, the $c$-Cayley transform maps $\tilde{\mathfrak{g}}(J, c)$ into
$\widetilde{G}(J, c)$ (`main_arxiv.tex:246–248`). -/
theorem cCayley_mem_cayleyGroupDomain {n : Type*} [Fintype n] [DecidableEq n]
    {J Ω : Matrix n n ℂ} {c : ℂ}
    (hJ : IsUnit J) (hc : c + star c ≠ 0) (hΩ : Ω ∈ cayleyAlgDomain J c) :
    cCayley Ω c ∈ cayleyGroupDomain J c := by
  have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc0
  rw [mem_cayleyGroupDomain_iff, ← mem_quadraticLieGroup_iff]
  refine ⟨cCayley_mem_quadraticLieGroup hJ hc0 hΩ, ?_⟩
  rw [notMem_spectrum_neg_star_div_iff_isUnit hc0]
  have hUnit : IsUnit (1 - c • Ω) :=
    (notMem_spectrum_inv_iff_isUnit_one_sub hc0 Ω).mp ((mem_cayleyAlgDomain_iff J c Ω).mp hΩ).2
  have hId := one_sub_mul_one_add_div_cCayley hc0 hUnit
  have hScalarUnit : IsUnit (((c + star c) / star c) • (1 : Matrix n n ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Ne.isUnit (div_ne_zero hc hsc)).map (algebraMap ℂ (Matrix n n ℂ))
  exact isUnit_of_mul_isUnit_right (hId.symm ▸ hScalarUnit)

/-- Left-inverse property $\mathrm{Cay}^{-1}(\mathrm{Cay}(\Omega, c), c) = \Omega$
(`main_arxiv.tex:242–247`). -/
theorem cCayleyInv_cCayley {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} {c : ℂ} (hc : c + star c ≠ 0) (hUnit : IsUnit (1 - c • Ω)) :
    cCayleyInv (cCayley Ω c) c = Ω := by
  have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc0
  have hdet : IsUnit (1 - c • Ω).det := (isUnit_iff_isUnit_det _).mp hUnit
  have hId := one_sub_mul_one_add_div_cCayley hc0 hUnit
  have hInvRel :
      ((star c / (c + star c)) • (1 - c • Ω)) * (1 + (c / star c) • cCayley Ω c) = 1 := by
    rw [smul_mul_assoc, hId, smul_smul, div_mul_div_cancel₀ hc, div_self hsc, one_smul]
  have hInvEq :
      (1 + (c / star c) • cCayley Ω c)⁻¹ = (star c / (c + star c)) • (1 - c • Ω) :=
    nonsing_inv_eq_of_mul_eq_one hInvRel
  have hSub : (1 - c • Ω) * (1 - cCayley Ω c) = -(c + star c) • Ω := by
    have hmul : (1 - c • Ω) * cCayley Ω c = 1 + star c • Ω := by
      rw [cCayley_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    calc
      (1 - c • Ω) * (1 - cCayley Ω c) = (1 - c • Ω) - (1 + star c • Ω) := by
        rw [Matrix.mul_sub, Matrix.mul_one, hmul]
      _ = -(c + star c) • Ω := by rw [neg_smul, add_smul]; abel
  rw [cCayleyInv_def, hInvEq, smul_mul_assoc, hSub, smul_smul, smul_smul]
  have hscalar : -(star c)⁻¹ * (star c / (c + star c)) * -(c + star c) = 1 := by
    field_simp
  rw [hscalar, one_smul]

private theorem one_add_div_mul_one_sub_cCayleyInv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℂ} (hc : c ≠ 0) (hUnit : IsUnit (1 + (c / star c) • A)) :
    (1 + (c / star c) • A) * (1 - c • cCayleyInv A c) =
      ((c + star c) / star c) • (1 : Matrix n n ℂ) := by
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  have hdet : IsUnit (1 + (c / star c) • A).det := (isUnit_iff_isUnit_det _).mp hUnit
  have hmul : (1 + (c / star c) • A) * cCayleyInv A c = -(star c)⁻¹ • (1 - A) := by
    rw [cCayleyInv_def, mul_smul_comm, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  calc
    (1 + (c / star c) • A) * (1 - c • cCayleyInv A c)
      = (1 + (c / star c) • A) - c • ((1 + (c / star c) • A) * cCayleyInv A c) := by
        rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm]
    _ = 1 + (c / star c) • A + (c / star c) • (1 - A) := by
        rw [hmul, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, div_eq_mul_inv]
    _ = ((c + star c) / star c) • (1 : Matrix n n ℂ) := by
        rw [smul_sub, add_div, div_self hsc, add_smul, one_smul]; abel

/-- Right-inverse property $\mathrm{Cay}(\mathrm{Cay}^{-1}(A, c), c) = A$
(`main_arxiv.tex:242–247`). -/
theorem cCayley_cCayleyInv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℂ}
    (hc : c + star c ≠ 0) (hUnit : IsUnit (1 + (c / star c) • A)) :
    cCayley (cCayleyInv A c) c = A := by
  have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc0
  have hdet : IsUnit (1 + (c / star c) • A).det := (isUnit_iff_isUnit_det _).mp hUnit
  have hId := one_add_div_mul_one_sub_cCayleyInv hc0 hUnit
  have hInvRel :
      ((star c / (c + star c)) • (1 + (c / star c) • A)) * (1 - c • cCayleyInv A c) = 1 := by
    rw [smul_mul_assoc, hId, smul_smul, div_mul_div_cancel₀ hc, div_self hsc, one_smul]
  have hInvEq :
      (1 - c • cCayleyInv A c)⁻¹ = (star c / (c + star c)) • (1 + (c / star c) • A) :=
    nonsing_inv_eq_of_mul_eq_one hInvRel
  have hPlus :
      (1 + (c / star c) • A) * (1 + star c • cCayleyInv A c) = ((c + star c) / star c) • A := by
    have hmul : (1 + (c / star c) • A) * cCayleyInv A c = -(star c)⁻¹ • (1 - A) := by
      rw [cCayleyInv_def, mul_smul_comm, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hdet, Matrix.one_mul]
    calc
      (1 + (c / star c) • A) * (1 + star c • cCayleyInv A c)
        = (1 + (c / star c) • A) + star c • ((1 + (c / star c) • A) * cCayleyInv A c) := by
          rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm]
      _ = ((c + star c) / star c) • A := by
          rw [hmul, smul_smul, mul_neg, mul_inv_cancel₀ hsc, neg_one_smul,
            add_div, div_self hsc, add_smul, one_smul]
          abel
  rw [cCayley_def, hInvEq, smul_mul_assoc, hPlus, smul_smul,
    div_mul_div_cancel₀ hc, div_self hsc, one_smul]

/-- The inverse $c$-Cayley transform maps $\widetilde{G}(J, c)$ into
$\tilde{\mathfrak{g}}(J, c)$ (`main_arxiv.tex:244–248`). -/
theorem cCayleyInv_mem_cayleyAlgDomain {n : Type*} [Fintype n] [DecidableEq n]
    {J A : Matrix n n ℂ} {c : ℂ}
    (hc : c + star c ≠ 0) (hA : A ∈ cayleyGroupDomain J c) :
    cCayleyInv A c ∈ cayleyAlgDomain J c := by
  have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc0
  rw [mem_cayleyGroupDomain_iff] at hA
  rcases hA with ⟨hAgrp, hAspec⟩
  have hAJ : A * J * Aᴴ = J := ((isQuadraticLieGroupElem_iff J A).mp hAgrp).2
  have hUnit : IsUnit (1 + (c / star c) • A) :=
    (notMem_spectrum_neg_star_div_iff_isUnit hc0 A).mp hAspec
  have hdet : IsUnit (1 + (c / star c) • A).det := (isUnit_iff_isUnit_det _).mp hUnit
  rw [mem_cayleyAlgDomain_iff]
  refine ⟨?_, ?_⟩
  · rw [isQuadraticLieAlgebraElem_iff]
    let B := (1 + (c / star c) • A)
    let Ω := cCayleyInv A c
    have hBΩ : star c • (B * Ω) = A - 1 := by
      have h1 : B * Ω = -(star c)⁻¹ • (1 - A) := by
        dsimp only [B, Ω]
        rw [cCayleyInv_def, mul_smul_comm, ← Matrix.mul_assoc,
          mul_nonsing_inv _ hdet, Matrix.one_mul]
      rw [h1, smul_smul, mul_neg, mul_inv_cancel₀ hsc, neg_one_smul, neg_sub]
    have hΩB : c • (Ωᴴ * Bᴴ) = Aᴴ - 1 := by
      have h1 := congrArg conjTranspose hBΩ
      simpa [conjTranspose_mul, conjTranspose_smul, conjTranspose_sub] using h1
    have hscB : star c • B = star c • 1 + c • A := by
      dsimp only [B]
      rw [smul_add, smul_smul, mul_div_cancel₀ c hsc]
    have hcBH : c • Bᴴ = c • 1 + star c • Aᴴ := by
      have h1 := congrArg conjTranspose hscB
      simpa [conjTranspose_add, conjTranspose_smul] using h1
    have hScaled : (c * star c) • (B * (Ω * J + J * Ωᴴ) * Bᴴ) = 0 := by
      have hExpand :
          (c * star c) • (B * (Ω * J + J * Ωᴴ) * Bᴴ) =
            (star c • (B * Ω)) * J * (c • Bᴴ) + (star c • B) * J * (c • (Ωᴴ * Bᴴ)) := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add, smul_smul]
      rw [hExpand, hBΩ, hcBH, hscB, hΩB]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, hAJ, smul_sub]
      abel
    have hSandwich : B * (Ω * J + J * Ωᴴ) * Bᴴ = 0 :=
      (smul_eq_zero.mp hScaled).resolve_left (mul_ne_zero hc0 hsc)
    have hleft : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
    have hright : Bᴴ * (B⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, hleft, conjTranspose_one]
    calc
      Ω * J + J * Ωᴴ = (B⁻¹ * B) * (Ω * J + J * Ωᴴ) * (Bᴴ * (B⁻¹)ᴴ) := by
        rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
      _ = B⁻¹ * (B * (Ω * J + J * Ωᴴ) * Bᴴ) * (B⁻¹)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hSandwich, Matrix.mul_zero, Matrix.zero_mul]
  · rw [notMem_spectrum_inv_iff_isUnit_one_sub hc0]
    have hId := one_add_div_mul_one_sub_cCayleyInv hc0 hUnit
    have hScalarUnit : IsUnit (((c + star c) / star c) • (1 : Matrix n n ℂ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit (div_ne_zero hc hsc)).map (algebraMap ℂ (Matrix n n ℂ))
    exact isUnit_of_mul_isUnit_right (hId.symm ▸ hScalarUnit)

/-- The $c$-Cayley transform as a bijection
$\mathrm{Cay}_c : \tilde{\mathfrak{g}}(J, c) \stackrel{\sim}{\longrightarrow} \widetilde{G}(J, c)$
when $J$ is invertible and $c + c^* \ne 0$ (`main_arxiv.tex:246–248`). -/
noncomputable def cCayleyEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) (c : ℂ) (hc : c + star c ≠ 0) :
    cayleyAlgDomain J c ≃ cayleyGroupDomain J c where
  toFun Ω := ⟨cCayley Ω.1 c, cCayley_mem_cayleyGroupDomain hJ hc Ω.2⟩
  invFun A := ⟨cCayleyInv A.1 c, cCayleyInv_mem_cayleyAlgDomain hc A.2⟩
  left_inv Ω := by
    ext1
    have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
    have hΩ := ((mem_cayleyAlgDomain_iff J c Ω.1).mp Ω.2).2
    exact cCayleyInv_cCayley hc ((notMem_spectrum_inv_iff_isUnit_one_sub hc0 Ω.1).mp hΩ)
  right_inv A := by
    ext1
    have hc0 : c ≠ 0 := ne_zero_of_add_star_ne_zero hc
    have hA := ((mem_cayleyGroupDomain_iff J c A.1).mp A.2).2
    exact cCayley_cCayleyInv hc ((notMem_spectrum_neg_star_div_iff_isUnit hc0 A.1).mp hA)

@[simp, grind =]
theorem cCayleyEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) (c : ℂ) (hc : c + star c ≠ 0)
    (Ω : cayleyAlgDomain J c) :
    (cCayleyEquiv J hJ c hc Ω : Matrix n n ℂ) = cCayley Ω.1 c := by
  rfl

@[simp, grind =]
theorem cCayleyEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) (c : ℂ) (hc : c + star c ≠ 0)
    (A : cayleyGroupDomain J c) :
    ((cCayleyEquiv J hJ c hc).symm A : Matrix n n ℂ) = cCayleyInv A.1 c := by
  rfl

/-- Sharpness of the condition `c + star c ≠ 0` ($\mathrm{Re}(c) \neq 0$) in `cCayleyEquiv`:
for purely imaginary $c$ (e.g. $c = i$), $c^* = -c$, so $\mathrm{Cay}_c(\Omega) = I$ for every
$\Omega$ with invertible $I - c \Omega$ (`main_arxiv.tex:238–247`). -/
theorem cCayley_of_add_star_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c + star c = 0) {Ω : Matrix n n ℂ} (h1 : IsUnit (1 - c • Ω)) :
    cCayley Ω c = 1 := by
  have hstar : star c = -c := eq_neg_of_add_eq_zero_right hc
  have hdet : IsUnit (1 - c • Ω).det := (isUnit_iff_isUnit_det _).mp h1
  rw [cCayley_def, hstar, neg_smul, ← sub_eq_add_neg, nonsing_inv_mul _ hdet]

private theorem half_add_star_half_ne_zero : (2⁻¹ : ℂ) + star (2⁻¹ : ℂ) ≠ 0 := by
  norm_num

/-- The standard $1/2$-Cayley transform as a bijection
$\mathrm{Cay} : \tilde{\mathfrak{g}}(J, 1/2) \stackrel{\sim}{\longrightarrow}
  \widetilde{G}(J, 1/2)$ (`main_arxiv.tex:246–258`). -/
noncomputable def cayleyTransformEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) :
    cayleyAlgDomain J (2⁻¹ : ℂ) ≃ cayleyGroupDomain J (2⁻¹ : ℂ) :=
  cCayleyEquiv J hJ (2⁻¹ : ℂ) half_add_star_half_ne_zero

@[simp, grind =]
theorem cayleyTransformEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) (Ω : cayleyAlgDomain J (2⁻¹ : ℂ)) :
    (cayleyTransformEquiv J hJ Ω : Matrix n n ℂ) = cayleyTransform Ω.1 := by
  simp [cayleyTransformEquiv, cayleyTransform_eq_cCayley]

@[simp, grind =]
theorem cayleyTransformEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (hJ : IsUnit J) (A : cayleyGroupDomain J (2⁻¹ : ℂ)) :
    ((cayleyTransformEquiv J hJ).symm A : Matrix n n ℂ) = cayleyTransformInv A.1 := by
  simp [cayleyTransformEquiv, cayleyTransformInv_eq_cCayleyInv]

/-- The Cayley transform of the zero matrix is the identity matrix: $\mathrm{Cay}(0) = I$. -/
@[simp, grind =]
theorem cayleyTransform_zero {n : Type*} [Fintype n] [DecidableEq n] :
    cayleyTransform (0 : Matrix n n ℂ) = 1 := by
  simp [cayleyTransform_def]

/-- Inversion property $\mathrm{Cay}(-\Omega) = \mathrm{Cay}(\Omega)^{-1}$ when
$I \mp \Omega / 2$ are invertible (`main_arxiv.tex:293`). -/
theorem cayleyTransform_neg {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ)
    (h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) (h2 : IsUnit (1 + (2⁻¹ : ℂ) • Ω)) :
    cayleyTransform (-Ω) = (cayleyTransform Ω)⁻¹ := by
  have hdet1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω).det := (isUnit_iff_isUnit_det _).mp h1
  have hdet2 : IsUnit (1 + (2⁻¹ : ℂ) • Ω).det := (isUnit_iff_isUnit_det _).mp h2
  have hneg : cayleyTransform (-Ω) = (1 + (2⁻¹ : ℂ) • Ω)⁻¹ * (1 - (2⁻¹ : ℂ) • Ω) := by
    simp [cayleyTransform_def, sub_eq_add_neg]
  have hprod : cayleyTransform (-Ω) * cayleyTransform Ω = 1 := by
    calc
      cayleyTransform (-Ω) * cayleyTransform Ω
        = (1 + (2⁻¹ : ℂ) • Ω)⁻¹ *
            ((1 - (2⁻¹ : ℂ) • Ω) * (1 - (2⁻¹ : ℂ) • Ω)⁻¹) * (1 + (2⁻¹ : ℂ) • Ω) := by
          rw [hneg, cayleyTransform_def]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdet1, Matrix.mul_one, nonsing_inv_mul _ hdet2]
  exact (nonsing_inv_eq_of_mul_eq_one hprod).symm

/-! ### 3. Remark 1: Automatic Spectral Admissibility on the Unitary Lie Algebra -/

/-- Remark 1 (`main_arxiv.tex:307–312`): for any skew-Hermitian matrix
$\Omega \in \mathfrak{u}_n(\mathbb{C})$ ($\Omega + \Omega^* = 0$), the matrix $I - \Omega/2$
is automatically invertible. -/
theorem isUnit_one_sub_half_of_skewHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (hΩ : IsQuadraticLieAlgebraElem 1 Ω) :
    IsUnit (1 - (2⁻¹ : ℂ) • Ω) := by
  rw [isQuadraticLieAlgebraElem_one_iff] at hΩ
  have hΩH : Ωᴴ = -Ω := eq_neg_of_add_eq_zero_right hΩ
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  have hv0 : (1 - (2⁻¹ : ℂ) • Ω) *ᵥ (u - w) = 0 := by rw [mulVec_sub, huw, sub_self]
  set v := u - w
  have hΩv : Ω *ᵥ v = (2 : ℂ) • v := by
    have h1 : v - (2⁻¹ : ℂ) • (Ω *ᵥ v) = 0 := by
      simpa [sub_mulVec, one_mulVec, smul_mulVec] using hv0
    have h2 : (2⁻¹ : ℂ) • (Ω *ᵥ v) = v := (sub_eq_zero.mp h1).symm
    calc
      Ω *ᵥ v = (2 : ℂ) • ((2⁻¹ : ℂ) • (Ω *ᵥ v)) := by rw [smul_smul]; norm_num
      _ = (2 : ℂ) • v := by rw [h2]
  have hdot1 : star v ⬝ᵥ (Ω *ᵥ v) = (2 : ℂ) * (star v ⬝ᵥ v) := by
    rw [hΩv, dotProduct_smul, smul_eq_mul]
  have hdot2 : star (star v ⬝ᵥ (Ω *ᵥ v)) = -(2 : ℂ) * (star v ⬝ᵥ v) := by
    calc
      star (star v ⬝ᵥ (Ω *ᵥ v)) = star (Ω *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, star_star]
      _ = (star v ᵥ* Ωᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = star v ⬝ᵥ (Ωᴴ *ᵥ v) := by rw [dotProduct_mulVec]
      _ = -(2 : ℂ) * (star v ⬝ᵥ v) := by rw [hΩH, neg_mulVec, dotProduct_neg, hdot1, neg_mul]
  have hstar_self : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
  have hzero : star v ⬝ᵥ v = 0 := by
    have h3 : (2 : ℂ) * (star v ⬝ᵥ v) = -(2 : ℂ) * (star v ⬝ᵥ v) := by
      calc
        (2 : ℂ) * (star v ⬝ᵥ v) = star ((2 : ℂ) * (star v ⬝ᵥ v)) := by
          rw [star_mul', hstar_self]; norm_num
        _ = -(2 : ℂ) * (star v ⬝ᵥ v) := by rw [← hdot1, hdot2]
    linear_combination (4⁻¹ : ℂ) * h3
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hzero)

/-- Remark 1 (`main_arxiv.tex:307–312`): $2 \notin \sigma(\Omega)$ for every skew-Hermitian
matrix $\Omega \in \mathfrak{u}_n(\mathbb{C})$. -/
theorem two_notMem_spectrum_of_skewHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (hΩ : IsQuadraticLieAlgebraElem 1 Ω) :
    (2 : ℂ) ∉ spectrum ℂ Ω := by
  have hinv : ((2⁻¹ : ℂ)⁻¹ : ℂ) = 2 := inv_inv (2 : ℂ)
  rw [← hinv, notMem_spectrum_inv_iff_isUnit_one_sub (by norm_num : (2⁻¹ : ℂ) ≠ 0)]
  exact isUnit_one_sub_half_of_skewHermitian hΩ

/-- Remark 1 (`main_arxiv.tex:309–311`): for the unitary group ($J = I$) and $c = 1/2$, the
admissible Cayley domain coincides with the entire unitary Lie algebra:
$\tilde{\mathfrak{u}}_n(\mathbb{C}) = \mathfrak{u}_n(\mathbb{C})$. -/
theorem cayleyAlgDomain_one_eq {n : Type*} [Fintype n] [DecidableEq n] :
    cayleyAlgDomain (1 : Matrix n n ℂ) (2⁻¹ : ℂ) =
      quadraticLieAlgebraSet (1 : Matrix n n ℂ) := by
  ext Ω
  simp only [mem_cayleyAlgDomain_iff, mem_quadraticLieAlgebraSet_iff, inv_inv, and_iff_left_iff_imp]
  exact two_notMem_spectrum_of_skewHermitian

/-! ### 4. Lemma 2.1: Differential Equation for the Cayley Generator -/

/-- Identity $I + \mathrm{Cay}(\Omega) = 2 (I - \Omega / 2)^{-1}$ used in the proof of Lemma 2.1
(Eq. (8), `eq:proof-lemma-12`, `main_arxiv.tex:291–297`). -/
theorem one_add_cayleyTransform {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) :
    1 + cayleyTransform Ω = (2 : ℂ) • (1 - (2⁻¹ : ℂ) • Ω)⁻¹ := by
  have hdet1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω).det := (isUnit_iff_isUnit_det _).mp h1
  have hmul : (1 - (2⁻¹ : ℂ) • Ω) * (1 + cayleyTransform Ω) = (2 : ℂ) • 1 := by
    calc
      (1 - (2⁻¹ : ℂ) • Ω) * (1 + cayleyTransform Ω)
        = (1 - (2⁻¹ : ℂ) • Ω) +
            ((1 - (2⁻¹ : ℂ) • Ω) * (1 - (2⁻¹ : ℂ) • Ω)⁻¹) * (1 + (2⁻¹ : ℂ) • Ω) := by
          rw [cayleyTransform_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = (2 : ℂ) • 1 := by
          rw [mul_nonsing_inv _ hdet1, Matrix.one_mul, sub_add_add_cancel,
            ← two_smul ℂ (1 : Matrix n n ℂ)]
  calc
    1 + cayleyTransform Ω
      = ((1 - (2⁻¹ : ℂ) • Ω)⁻¹ * (1 - (2⁻¹ : ℂ) • Ω)) * (1 + cayleyTransform Ω) := by
        rw [nonsing_inv_mul _ hdet1, Matrix.one_mul]
    _ = (2 : ℂ) • (1 - (2⁻¹ : ℂ) • Ω)⁻¹ := by
        rw [Matrix.mul_assoc, hmul, mul_smul_comm, Matrix.mul_one]

/-- Eq. (8) (`eq:proof-lemma-12`, `main_arxiv.tex:291–297`):
$(I + \mathrm{Cay}(\Omega)) \mathrm{Cay}(\Omega)^{-1} = 2 (I + \Omega / 2)^{-1}$. -/
theorem one_add_cayleyTransform_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ}
    (h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) (h2 : IsUnit (1 + (2⁻¹ : ℂ) • Ω)) :
    (1 + cayleyTransform Ω) * (cayleyTransform Ω)⁻¹ =
      (2 : ℂ) • (1 + (2⁻¹ : ℂ) • Ω)⁻¹ := by
  have hdet1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω).det := (isUnit_iff_isUnit_det _).mp h1
  have hneg : (cayleyTransform Ω)⁻¹ = (1 - (2⁻¹ : ℂ) • Ω) * (1 + (2⁻¹ : ℂ) • Ω)⁻¹ := by
    rw [← cayleyTransform_neg Ω h1 h2, cayleyTransform_def]
    have hsub : (1 : Matrix n n ℂ) - (2⁻¹ : ℂ) • -Ω = 1 + (2⁻¹ : ℂ) • Ω := by
      rw [smul_neg, sub_neg_eq_add]
    have hadd : (1 : Matrix n n ℂ) + (2⁻¹ : ℂ) • -Ω = 1 - (2⁻¹ : ℂ) • Ω := by
      rw [smul_neg, sub_eq_add_neg]
    rw [hsub, hadd]
    exact (commute_nonsing_inv_left h2
      (commute_one_sub_smul_one_add_smul Ω (2⁻¹ : ℂ) (2⁻¹ : ℂ)).symm).eq
  rw [one_add_cayleyTransform h1, hneg, smul_mul_assoc, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hdet1, Matrix.one_mul]

/-- Inverse form of Eq. (8) (`eq:proof-lemma-12`, `main_arxiv.tex:291–303`):
$\mathrm{Cay}(\Omega) (I + \mathrm{Cay}(\Omega))^{-1} = \frac{1}{2} (I + \Omega / 2)$. -/
theorem cayleyTransform_mul_one_add_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) :
    cayleyTransform Ω * (1 + cayleyTransform Ω)⁻¹ =
      (2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • Ω) := by
  have hdet1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω).det := (isUnit_iff_isUnit_det _).mp h1
  have hInvRel : ((2⁻¹ : ℂ) • (1 - (2⁻¹ : ℂ) • Ω)) * (1 + cayleyTransform Ω) = 1 := by
    rw [one_add_cayleyTransform h1, smul_mul_smul_comm, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_smul, mul_nonsing_inv _ hdet1]
  have hAddInv : (1 + cayleyTransform Ω)⁻¹ = (2⁻¹ : ℂ) • (1 - (2⁻¹ : ℂ) • Ω) :=
    nonsing_inv_eq_of_mul_eq_one hInvRel
  rw [hAddInv, cayleyTransform_eq_mul_inv h1, mul_smul_comm, Matrix.mul_assoc,
    nonsing_inv_mul _ hdet1, Matrix.mul_one]

/-- Factored form of the Cayley ODE right-hand side (`main_arxiv.tex:302–304`):
$A - \frac{1}{2}[\Omega, A] - \frac{1}{4}\Omega A \Omega =
  (I - \frac{\Omega}{2}) A (I + \frac{\Omega}{2})$. -/
theorem cayleyOdeRhs_eq_factored {n : Type*} [Fintype n] [DecidableEq n]
    (A Ω : Matrix n n ℂ) :
    cayleyOdeRhs A Ω = (1 - (2⁻¹ : ℂ) • Ω) * A * (1 + (2⁻¹ : ℂ) • Ω) := by
  rw [cayleyOdeRhs_def, matrixCommutator_def]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
  norm_num
  abel

/-- Algebraic core of Lemma 2.1 (`lemma:1`, Eqs. (6)–(8), `main_arxiv.tex:259–305`):
for $Y = \mathrm{Cay}(\Omega) Y_0$ with invertible $Y_0$ and $I - \Omega/2$, the differentiated
Cayley relation $-\frac{1}{2} \Omega' Y + (I - \frac{1}{2}\Omega)(A Y) = \frac{1}{2}\Omega' Y_0$
holds if and only if $\Omega' = A - \frac{1}{2}[\Omega, A] - \frac{1}{4}\Omega A \Omega$. -/
theorem lemma_one_cayley_ode {n : Type*} [Fintype n] [DecidableEq n]
    {A Ω Ω' Y₀ : Matrix n n ℂ}
    (h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω)) (hY₀ : IsUnit Y₀) :
    (-(2⁻¹ : ℂ) • Ω') * (cayleyTransform Ω * Y₀) +
        (1 - (2⁻¹ : ℂ) • Ω) * (A * (cayleyTransform Ω * Y₀)) =
      ((2⁻¹ : ℂ) • Ω') * Y₀ ↔
    Ω' = cayleyOdeRhs A Ω := by
  have hdetY₀ : IsUnit Y₀.det := (isUnit_iff_isUnit_det _).mp hY₀
  have hAddUnit : IsUnit (1 + cayleyTransform Ω).det := by
    rw [← isUnit_iff_isUnit_det, one_add_cayleyTransform h1]
    have h2 : IsUnit ((2 : ℂ) • (1 : Matrix n n ℂ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (Matrix n n ℂ))
    simpa using h2.mul (isUnit_nonsing_inv h1)
  constructor
  · intro hRel
    have hRearr :
        ((1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω) * Y₀ =
          ((2⁻¹ : ℂ) • (Ω' * (1 + cayleyTransform Ω))) * Y₀ := by
      calc
        ((1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω) * Y₀
          = ((-(2⁻¹ : ℂ) • Ω') * (cayleyTransform Ω * Y₀) +
              (1 - (2⁻¹ : ℂ) • Ω) * (A * (cayleyTransform Ω * Y₀))) +
              ((2⁻¹ : ℂ) • Ω') * (cayleyTransform Ω * Y₀) := by
            simp [Matrix.mul_assoc]
        _ = ((2⁻¹ : ℂ) • Ω') * Y₀ + ((2⁻¹ : ℂ) • Ω') * (cayleyTransform Ω * Y₀) := by rw [hRel]
        _ = ((2⁻¹ : ℂ) • (Ω' * (1 + cayleyTransform Ω))) * Y₀ := by
            simp [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc]
    have hCancelY₀ :
        (1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω =
          (2⁻¹ : ℂ) • (Ω' * (1 + cayleyTransform Ω)) := by
      calc
        (1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω
          = (((1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω) * Y₀) * Y₀⁻¹ := by
            rw [Matrix.mul_assoc _ Y₀ Y₀⁻¹, mul_nonsing_inv _ hdetY₀, Matrix.mul_one]
        _ = (2⁻¹ : ℂ) • (Ω' * (1 + cayleyTransform Ω)) := by
            rw [hRearr, Matrix.mul_assoc _ Y₀ Y₀⁻¹, mul_nonsing_inv _ hdetY₀, Matrix.mul_one]
    calc
      Ω' = (2 : ℂ) • ((2⁻¹ : ℂ) • (Ω' * (1 + cayleyTransform Ω))) *
            (1 + cayleyTransform Ω)⁻¹ := by
        rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
          Matrix.mul_assoc, mul_nonsing_inv _ hAddUnit, Matrix.mul_one]
      _ = (2 : ℂ) • ((1 - (2⁻¹ : ℂ) • Ω) * A *
            (cayleyTransform Ω * (1 + cayleyTransform Ω)⁻¹)) := by
        rw [← hCancelY₀, smul_mul_assoc, Matrix.mul_assoc]
      _ = (1 - (2⁻¹ : ℂ) • Ω) * A * (1 + (2⁻¹ : ℂ) • Ω) := by
        rw [cayleyTransform_mul_one_add_inv h1, mul_smul_comm, smul_smul,
          mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      _ = cayleyOdeRhs A Ω := (cayleyOdeRhs_eq_factored A Ω).symm
  · rintro rfl
    have hFact :
        cayleyOdeRhs A Ω * (1 + cayleyTransform Ω) =
          (2 : ℂ) • ((1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω) := by
      rw [cayleyOdeRhs_eq_factored, one_add_cayleyTransform h1, mul_smul_comm,
        cayleyTransform_eq_mul_inv h1, Matrix.mul_assoc]
    have hScaled :
        (2⁻¹ : ℂ) • (cayleyOdeRhs A Ω * (1 + cayleyTransform Ω)) =
          (1 - (2⁻¹ : ℂ) • Ω) * A * cayleyTransform Ω := by
      rw [hFact, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    calc
      (-(2⁻¹ : ℂ) • cayleyOdeRhs A Ω) * (cayleyTransform Ω * Y₀) +
          (1 - (2⁻¹ : ℂ) • Ω) * (A * (cayleyTransform Ω * Y₀))
        = (-(2⁻¹ : ℂ) • (cayleyOdeRhs A Ω * cayleyTransform Ω) +
            (2⁻¹ : ℂ) • (cayleyOdeRhs A Ω * (1 + cayleyTransform Ω))) * Y₀ := by
          rw [hScaled]; simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = ((2⁻¹ : ℂ) • cayleyOdeRhs A Ω) * Y₀ := by
          simp [Matrix.mul_add, smul_add]

private theorem matrix_inv_eq_ringInverse {n : Type*} [Fintype n] [DecidableEq n] :
    (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) = Ring.inverse := by
  funext M
  exact nonsing_inv_eq_ringInverse M

private theorem hasDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hUnit : IsUnit (M t)) :
    HasDerivAt (fun s => (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
  rcases hUnit with ⟨u, hu⟩
  have hF : HasFDerivAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) (M t) := by
    rw [matrix_inv_eq_ringInverse, ← hu]
    exact hasFDerivAt_ringInverse u
  have hComp : HasDerivAt (fun s => (M s)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) M') t :=
    hF.comp_hasDerivAt t hM
  have huInv : (↑u⁻¹ : Matrix n n ℂ) = (M t)⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  simpa [ContinuousLinearMap.mulLeftRight_apply, huInv, Matrix.mul_assoc] using hComp

/-- Calculus formulation of Lemma 2.1 (`lemma:1`, `main_arxiv.tex:259–305`):
if $\Omega : \mathbb{R} \to \mathbb{C}^{n \times n}$ has derivative $\Omega'(t)$ at $t$ with
$2 \notin \sigma(\Omega(t))$ and $Y(s) = \mathrm{Cay}(\Omega(s)) Y_0$ with invertible $Y_0$,
then $Y$ satisfies $\dot{Y}(t) = A(t) Y(t)$ if and only if
$\Omega'(t) = A(t) - \frac{1}{2}[\Omega(t), A(t)] - \frac{1}{4}\Omega(t) A(t) \Omega(t)$. -/
theorem lemma_one_hasDerivAt_cayley {n : Type*} [Fintype n] [DecidableEq n]
    {Ω A : ℝ → Matrix n n ℂ} {Ω' : ℝ → Matrix n n ℂ} {Y₀ : Matrix n n ℂ} {t : ℝ}
    (hΩ : HasDerivAt Ω (Ω' t) t)
    (hSpec : (2 : ℂ) ∉ spectrum ℂ (Ω t))
    (hY₀ : IsUnit Y₀) :
    HasDerivAt (fun s => cayleyTransform (Ω s) * Y₀)
        (A t * (cayleyTransform (Ω t) * Y₀)) t ↔
      Ω' t = cayleyOdeRhs (A t) (Ω t) := by
  have h1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω t) := by
    have hinv : ((2⁻¹ : ℂ)⁻¹ : ℂ) = 2 := inv_inv (2 : ℂ)
    exact (notMem_spectrum_inv_iff_isUnit_one_sub (by norm_num : (2⁻¹ : ℂ) ≠ 0) (Ω t)).mp
      (hinv.symm ▸ hSpec)
  have hdet1 : IsUnit (1 - (2⁻¹ : ℂ) • Ω t).det := (isUnit_iff_isUnit_det _).mp h1
  have hMinus : HasDerivAt (fun s => (1 : Matrix n n ℂ) - (2⁻¹ : ℂ) • Ω s)
      (-(2⁻¹ : ℂ) • Ω' t) t := by
    rw [neg_smul]
    exact (hΩ.const_smul (2⁻¹ : ℂ)).const_sub (1 : Matrix n n ℂ)
  have hPlus : HasDerivAt (fun s => (1 : Matrix n n ℂ) + (2⁻¹ : ℂ) • Ω s)
      ((2⁻¹ : ℂ) • Ω' t) t :=
    (hΩ.const_smul (2⁻¹ : ℂ)).const_add (1 : Matrix n n ℂ)
  have hInv : HasDerivAt (fun s => (1 - (2⁻¹ : ℂ) • Ω s)⁻¹)
      (-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) t :=
    hasDerivAt_matrix_inv hMinus h1
  have hCay : HasDerivAt (fun s => cayleyTransform (Ω s))
      ((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
          (1 + (2⁻¹ : ℂ) • Ω t) +
        (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) t := by
    have hfun : (fun s => cayleyTransform (Ω s)) =
        fun s => (1 - (2⁻¹ : ℂ) • Ω s)⁻¹ * (1 + (2⁻¹ : ℂ) • Ω s) :=
      funext fun s => cayleyTransform_def (Ω s)
    rw [hfun]
    exact hInv.mul hPlus
  have hY : HasDerivAt (fun s => cayleyTransform (Ω s) * Y₀)
      (((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
          (1 + (2⁻¹ : ℂ) • Ω t) +
        (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) * Y₀) t :=
    hCay.mul_const Y₀
  have hDerivEq :
      HasDerivAt (fun s => cayleyTransform (Ω s) * Y₀)
        (A t * (cayleyTransform (Ω t) * Y₀)) t ↔
      ((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
          (1 + (2⁻¹ : ℂ) • Ω t) +
        (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) * Y₀ =
        A t * (cayleyTransform (Ω t) * Y₀) :=
    ⟨fun h => hY.unique h, fun h => h ▸ hY⟩
  rw [hDerivEq, ← lemma_one_cayley_ode h1 hY₀]
  have hStep :
      (1 - (2⁻¹ : ℂ) • Ω t) *
        ((((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
            (1 + (2⁻¹ : ℂ) • Ω t) +
          (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) * Y₀)) =
        ((2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
          ((2⁻¹ : ℂ) • Ω' t) * Y₀ := by
    have hA1 :
        (1 - (2⁻¹ : ℂ) • Ω t) *
          ((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
            (1 + (2⁻¹ : ℂ) • Ω t)) =
          ((2⁻¹ : ℂ) • Ω' t) * cayleyTransform (Ω t) := by
      calc
        (1 - (2⁻¹ : ℂ) • Ω t) *
            ((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
              (1 + (2⁻¹ : ℂ) • Ω t))
          = ((1 - (2⁻¹ : ℂ) • Ω t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
              ((2⁻¹ : ℂ) • Ω' t) * cayleyTransform (Ω t) := by
            rw [cayleyTransform_def]
            simp [Matrix.mul_assoc]
        _ = ((2⁻¹ : ℂ) • Ω' t) * cayleyTransform (Ω t) := by
            rw [mul_nonsing_inv _ hdet1, Matrix.one_mul]
    have hA2 :
        (1 - (2⁻¹ : ℂ) • Ω t) * ((1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) =
          (2⁻¹ : ℂ) • Ω' t := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet1, Matrix.one_mul]
    calc
      (1 - (2⁻¹ : ℂ) • Ω t) *
          ((((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
              (1 + (2⁻¹ : ℂ) • Ω t) +
            (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) * Y₀))
        = ((1 - (2⁻¹ : ℂ) • Ω t) *
            ((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
              (1 + (2⁻¹ : ℂ) • Ω t)) +
          (1 - (2⁻¹ : ℂ) • Ω t) * ((1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t))) * Y₀ := by
          rw [← Matrix.mul_assoc, Matrix.mul_add]
      _ = ((2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
            ((2⁻¹ : ℂ) • Ω' t) * Y₀ := by
          rw [hA1, hA2, Matrix.add_mul, Matrix.mul_assoc]
  constructor
  · intro hEq
    have hMul := congrArg ((1 - (2⁻¹ : ℂ) • Ω t) * ·) hEq
    rw [hStep] at hMul
    calc
      (-(2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
          (1 - (2⁻¹ : ℂ) • Ω t) * (A t * (cayleyTransform (Ω t) * Y₀))
        = (-(2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
            (((2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
              ((2⁻¹ : ℂ) • Ω' t) * Y₀) := by rw [← hMul]
      _ = ((2⁻¹ : ℂ) • Ω' t) * Y₀ := by simp [neg_smul]
  · intro hRel
    have hRearr :
        (1 - (2⁻¹ : ℂ) • Ω t) * (A t * (cayleyTransform (Ω t) * Y₀)) =
          (1 - (2⁻¹ : ℂ) • Ω t) *
            ((((-(1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * (-(2⁻¹ : ℂ) • Ω' t) * (1 - (2⁻¹ : ℂ) • Ω t)⁻¹) *
                (1 + (2⁻¹ : ℂ) • Ω t) +
              (1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ((2⁻¹ : ℂ) • Ω' t)) * Y₀)) := by
      rw [hStep]
      calc
        (1 - (2⁻¹ : ℂ) • Ω t) * (A t * (cayleyTransform (Ω t) * Y₀))
          = ((2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
              ((-(2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
                (1 - (2⁻¹ : ℂ) • Ω t) * (A t * (cayleyTransform (Ω t) * Y₀))) := by
            simp [neg_smul]
        _ = ((2⁻¹ : ℂ) • Ω' t) * (cayleyTransform (Ω t) * Y₀) +
              ((2⁻¹ : ℂ) • Ω' t) * Y₀ := by rw [hRel]
    have hMul := congrArg ((1 - (2⁻¹ : ℂ) • Ω t)⁻¹ * ·) hRearr
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet1, Matrix.one_mul] using hMul.symm

/-- Representation existence in Lemma 2.1 (`lemma:1`, `main_arxiv.tex:261–263`):
if $Y(t), Y_0 \in G(J)$ and $-1 \notin \sigma(Y(t) Y_0^{-1})$, then
$\Omega(t) = \mathrm{Cay}^{-1}(Y(t) Y_0^{-1})$ belongs to $\tilde{\mathfrak{g}}(J, 1/2)$ and
satisfies $Y(t) = \mathrm{Cay}(\Omega(t)) Y_0$. -/
theorem lemma_one_representation {n : Type*} [Fintype n] [DecidableEq n]
    {J Yt Y₀ : Matrix n n ℂ}
    (hYt : Yt ∈ quadraticLieGroup J) (hY₀ : Y₀ ∈ quadraticLieGroup J)
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ (Yt * Y₀⁻¹)) :
    cayleyTransformInv (Yt * Y₀⁻¹) ∈ cayleyAlgDomain J (2⁻¹ : ℂ) ∧
      Yt = cayleyTransform (cayleyTransformInv (Yt * Y₀⁻¹)) * Y₀ := by
  rw [mem_quadraticLieGroup_iff] at hYt hY₀
  have hProd : Yt * Y₀⁻¹ ∈ cayleyGroupDomain J (2⁻¹ : ℂ) := by
    rw [mem_cayleyGroupDomain_iff]
    refine ⟨hYt.mul hY₀.inv, ?_⟩
    have hstar : -(star (2⁻¹ : ℂ) / (2⁻¹ : ℂ)) = -1 := by norm_num
    rwa [hstar]
  refine ⟨?_, ?_⟩
  · rw [cayleyTransformInv_eq_cCayleyInv]
    exact cCayleyInv_mem_cayleyAlgDomain half_add_star_half_ne_zero hProd
  · have hProdSpec := ((mem_cayleyGroupDomain_iff J (2⁻¹ : ℂ) _).mp hProd).2
    have hUnit : IsUnit (1 + ((2⁻¹ : ℂ) / star (2⁻¹ : ℂ)) • (Yt * Y₀⁻¹)) :=
      (notMem_spectrum_neg_star_div_iff_isUnit (by norm_num : (2⁻¹ : ℂ) ≠ 0) (Yt * Y₀⁻¹)).mp
        hProdSpec
    have hCay : cayleyTransform (cayleyTransformInv (Yt * Y₀⁻¹)) = Yt * Y₀⁻¹ := by
      rw [cayleyTransform_eq_cCayley, cayleyTransformInv_eq_cCayleyInv]
      exact cCayley_cCayleyInv half_add_star_half_ne_zero hUnit
    have hdetY₀ : IsUnit Y₀.det :=
      (isUnit_iff_isUnit_det _).mp ((isQuadraticLieGroupElem_iff J Y₀).mp hY₀).1
    rw [hCay, Matrix.mul_assoc, nonsing_inv_mul _ hdetY₀, Matrix.mul_one]

/-- **Lemma 2.1** (`lemma:1`, Eq. (6), `eq:skew-Herm-prob`, `main_arxiv.tex:259–305`):
if $Y(t)$ satisfies the matrix differential equation $\dot{Y}(t) = A(t) Y(t)$ at $t$ with
$Y(t), Y_0 \in G(J)$ and $-1 \notin \sigma(Y(t) Y_0^{-1})$, then
$\Omega(s) := \mathrm{Cay}^{-1}(Y(s) Y_0^{-1})$ satisfies $\Omega(t) \in
\tilde{\mathfrak{g}}(J, 1/2)$, $Y(t) = \mathrm{Cay}(\Omega(t)) Y_0$, and $\Omega$ is differentiable
at $t$ with $\dot{\Omega}(t) = A(t) - \frac{1}{2}[\Omega(t), A(t)] -
\frac{1}{4}\Omega(t) A(t) \Omega(t)$. -/
theorem lemma_one {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} {Y A : ℝ → Matrix n n ℂ} {Y₀ : Matrix n n ℂ} {t : ℝ}
    (hY : HasDerivAt Y (A t * Y t) t)
    (hYt : Y t ∈ quadraticLieGroup J) (hY₀ : Y₀ ∈ quadraticLieGroup J)
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ (Y t * Y₀⁻¹)) :
    let Ω : ℝ → Matrix n n ℂ := fun s => cayleyTransformInv (Y s * Y₀⁻¹)
    Ω t ∈ cayleyAlgDomain J (2⁻¹ : ℂ) ∧
      Y t = cayleyTransform (Ω t) * Y₀ ∧
      HasDerivAt Ω (cayleyOdeRhs (A t) (Ω t)) t := by
  intro Ω
  rcases lemma_one_representation hYt hY₀ hSpec with ⟨hAlg, hRep⟩
  refine ⟨hAlg, hRep, ?_⟩
  have hY₀_unit : IsUnit Y₀ :=
    ((isQuadraticLieGroupElem_iff J Y₀).mp ((mem_quadraticLieGroup_iff J Y₀).mp hY₀)).1
  have hdetY₀ : IsUnit Y₀.det := (isUnit_iff_isUnit_det _).mp hY₀_unit
  let Z : ℝ → Matrix n n ℂ := fun s => Y s * Y₀⁻¹
  have hZ' : HasDerivAt (fun s => Y s * Y₀⁻¹) (A t * Y t * Y₀⁻¹) t := hY.mul_const Y₀⁻¹
  have hZ : HasDerivAt Z (A t * Z t) t := by
    simpa [Z, Matrix.mul_assoc] using hZ'
  have hSpec' : -(star (2⁻¹ : ℂ) / (2⁻¹ : ℂ)) ∉ spectrum ℂ (Z t) := by
    have hstar : -(star (2⁻¹ : ℂ) / (2⁻¹ : ℂ)) = -1 := by norm_num
    rwa [hstar]
  have hu1Z : IsUnit (1 + Z t) := by
    have h := (notMem_spectrum_neg_star_div_iff_isUnit (by norm_num : (2⁻¹ : ℂ) ≠ 0) (Z t)).mp
      hSpec'
    simpa using h
  have h1pZ : HasDerivAt (fun s => (1 : Matrix n n ℂ) + Z s) (A t * Z t) t :=
    hZ.const_add 1
  have h1mZ : HasDerivAt (fun s => (1 : Matrix n n ℂ) - Z s) (-(A t * Z t)) t :=
    hZ.const_sub 1
  have hinv := hasDerivAt_matrix_inv h1pZ hu1Z
  have hprod := hinv.mul h1mZ
  let Ω' : Matrix n n ℂ :=
    -(2 : ℂ) • (-(1 + Z t)⁻¹ * (A t * Z t) * (1 + Z t)⁻¹ * (1 - Z t) +
      (1 + Z t)⁻¹ * -(A t * Z t))
  have hΩ' : HasDerivAt Ω Ω' t := by
    have hfun : Ω = fun s => -(2 : ℂ) • ((1 + Z s)⁻¹ * (1 - Z s)) :=
      funext fun s => cayleyTransformInv_def (Z s)
    rw [hfun]
    exact hprod.const_smul (-(2 : ℂ))
  have hSpecΩ : (2 : ℂ) ∉ spectrum ℂ (Ω t) := by
    have h := ((mem_cayleyAlgDomain_iff J (2⁻¹ : ℂ) (Ω t)).mp hAlg).2
    simpa using h
  have hdet_cont : ContinuousAt (fun s => (1 + Z s).det) t :=
    (Continuous.matrix_det continuous_id).continuousAt.comp h1pZ.continuousAt
  have hdet_ne : (1 + Z t).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu1Z).ne_zero
  have hev_unit : ∀ᶠ s in nhds t, IsUnit (1 + Z s) := by
    filter_upwards [hdet_cont.eventually_ne hdet_ne] with s hs
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  have hev_eq : (fun s => cayleyTransform (Ω s) * Y₀) =ᶠ[nhds t] Y := by
    filter_upwards [hev_unit] with s hs
    have hs' : IsUnit (1 + ((2⁻¹ : ℂ) / star (2⁻¹ : ℂ)) • Z s) := by simpa using hs
    have hCay : cayleyTransform (Ω s) = Z s := by
      dsimp only [Ω]
      rw [cayleyTransform_eq_cCayley, cayleyTransformInv_eq_cCayleyInv]
      exact cCayley_cCayleyInv half_add_star_half_ne_zero hs'
    rw [hCay]
    dsimp only [Z]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdetY₀, Matrix.mul_one]
  have hY_cay : HasDerivAt (fun s => cayleyTransform (Ω s) * Y₀)
      (A t * (cayleyTransform (Ω t) * Y₀)) t := by
    rw [← hRep]
    exact hY.congr_of_eventuallyEq hev_eq
  have hEq := (lemma_one_hasDerivAt_cayley (Ω := Ω) (A := A) (Ω' := fun _ => Ω')
    (Y₀ := Y₀) (t := t) hΩ' hSpecΩ hY₀_unit).mp hY_cay
  rwa [hEq] at hΩ'

/-- Initial value in Lemma 2.1 (`main_arxiv.tex:261–266`): when $Y(t_0) = Y_0$ with invertible
$Y_0$, the Cayley generator satisfies $\Omega(t_0) = \mathrm{Cay}^{-1}(Y(t_0) Y_0^{-1}) = 0$. -/
theorem lemma_one_init_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Y : ℝ → Matrix n n ℂ} {Y₀ : Matrix n n ℂ} {t₀ : ℝ}
    (hY₀ : IsUnit Y₀) (hInit : Y t₀ = Y₀) :
    cayleyTransformInv (Y t₀ * Y₀⁻¹) = 0 := by
  have hdetY₀ : IsUnit Y₀.det := (isUnit_iff_isUnit_det _).mp hY₀
  rw [hInit, mul_nonsing_inv _ hdetY₀, cayleyTransformInv_def, sub_self, Matrix.mul_zero, smul_zero]

end Papers.arxiv_2408_13043
