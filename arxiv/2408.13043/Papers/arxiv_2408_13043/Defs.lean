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

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Definitions for Commutator-Free Cayley Methods (`arXiv:2408.13043`)

This module defines the core mathematical objects of B. Wembe, C. Offen, S. Maslovskaya,
S. Ober-Blöbaum, and P. Singh, *"Commutator-free Cayley methods"* (`arXiv:2408.13043`):

1. **Quadratic matrix Lie groups and Lie algebras** (Section 1, Eqs. (1)–(2); Section 2.1,
   Eqs. (4)–(5)):
   `IsQuadraticLieGroupElem`, `quadraticLieGroup`, `quadraticLieSubmonoid`,
   `IsQuadraticLieAlgebraElem`, `quadraticLieAlgebraSet`, `quadraticLieAlgebra`,
   `matrixCommutator`, and the classical specializations to the unitary group ($J = I$),
   symplectic group (`symplecticBlockJ`), and Lorentz group (`lorentzSignatureMatrix`).
2. **General $c$-Cayley and $1/2$-Cayley transforms** (Section 2.1, lines 235–270):
   `cCayley`, `cCayleyInv`, `cayleyAlgDomain`, `cayleyGroupDomain`, `cayleyTransform`,
   `cayleyTransformInv`, and `cayleyOdeRhs` (Eq. (6), `eq:skew-Herm-prob`).
3. **Cayley–Magnus and shifted Legendre expansions** (Sections 2.2–2.3 and Appendix B):
   `cayleyMagnusTerm`, `cayleyMagnusTrunc`, `shiftedLegendrePoly`, `legendreMatrixCoeff`,
   `cayleyMagnusLegendre1`, `cayleyMagnusLegendre2`, `cayleyMagnusLegendre3`,
   `cayleyMagnusLegendre3Explicit`, `cayleyMagnusLegendre3PaperDisplay`,
   `gaussNode1`, `gaussNode2`, `gaussEval1`, `gaussEval2`, `gaussLegendreA1`, `gaussLegendreA2`,
   `cmtGenerator`, `cmtStep`, and `altQuadratureRule`.
4. **Cayley–BCH formulas and the Commutator-Free Cayley Time-propagator (CFCT) scheme**
   (Sections 3.1–3.2 and Appendices A, C):
   `cayleyBCH3Poly`, `cayleyBCH3`, `cayleyBCH3Remainder`, `cayleyBCH2Poly`, `cayleyBCH2`,
   `cayleyBCH2Remainder`, `cayleySBCHPoly`, `cayleySBCH`, `cayleySBCHRemainder`,
   `cfctAlpha11`, `cfctAlpha21`, `cfctAlpha31`, `cfctAlpha12`, `cfctAlpha22`, `cfctAlpha32`,
   `cfctAlpha`, `cfctCubicCoeff`, `cfctStage1`, `cfctStage2`, `cfctStage3`,
   `cfctPropagator`, and `cfctStep`.
5. **Quantum dynamical examples** (Sections 4.1–4.2):
   `spinHalfMagneticHamiltonian`, `drivenTwoLevelPaperHamiltonian`, `drivenTwoLevelHamiltonian`,
   `drivenTwoLevelGenerator`, `drivenTwoLevelRabiFreq`, `drivenTwoLevelSol`, and
   `drivenTwoLevelTransitionProb`.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix Polynomial MeasureTheory
open scoped Matrix ComplexOrder Matrix.Norms.Operator

/-! ### Section 1 & Section 2.1: Quadratic Matrix Lie Groups and Lie Algebras -/

/-- A complex matrix `M` belongs to the quadratic matrix Lie group $G(J)$ defined by `J`
(Eq. (2) / Eq. (5), `main_arxiv.tex:137, 222`) if `M` is nonsingular (`IsUnit M`) and preserves
the sesquilinear form `J` under conjugate transposition: $M J M^* = J$. -/
def IsQuadraticLieGroupElem {n : Type*} [Fintype n] [DecidableEq n]
    (J M : Matrix n n ℂ) : Prop :=
  IsUnit M ∧ M * J * Mᴴ = J

theorem isQuadraticLieGroupElem_def {n : Type*} [Fintype n] [DecidableEq n]
    (J M : Matrix n n ℂ) :
    IsQuadraticLieGroupElem J M ↔ IsUnit M ∧ M * J * Mᴴ = J := by
  rfl

@[simp, grind =]
theorem isQuadraticLieGroupElem_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J M : Matrix n n ℂ) :
    IsQuadraticLieGroupElem J M ↔ IsUnit M ∧ M * J * Mᴴ = J := by
  rfl

/-- The quadratic matrix Lie group $G(J) = \{M \in \mathrm{GL}_n(\mathbb{C}) : M J M^* = J\}$
as a set of $n \times n$ complex matrices (Eq. (2) / Eq. (5), `main_arxiv.tex:137, 222`). -/
def quadraticLieGroup {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {M | IsQuadraticLieGroupElem J M}

theorem quadraticLieGroup_def {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) :
    quadraticLieGroup J = {M | IsQuadraticLieGroupElem J M} := by
  rfl

@[simp, grind =]
theorem mem_quadraticLieGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J M : Matrix n n ℂ) :
    M ∈ quadraticLieGroup J ↔ IsQuadraticLieGroupElem J M := by
  rfl

/-- The quadratic matrix Lie group $G(J)$ bundled as a multiplicative submonoid of
`Matrix n n ℂ`. -/
def quadraticLieSubmonoid {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) : Submonoid (Matrix n n ℂ) where
  carrier := quadraticLieGroup J
  one_mem' := by
    refine ⟨isUnit_one, ?_⟩
    simp
  mul_mem' := by
    intro A B ⟨hAu, hAJ⟩ ⟨hBu, hBJ⟩
    refine ⟨hAu.mul hBu, ?_⟩
    calc
      (A * B) * J * (A * B)ᴴ = A * (B * J * Bᴴ) * Aᴴ := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = A * J * Aᴴ := by rw [hBJ]
      _ = J := hAJ

@[simp, grind =]
theorem mem_quadraticLieSubmonoid_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J M : Matrix n n ℂ) :
    M ∈ quadraticLieSubmonoid J ↔ IsQuadraticLieGroupElem J M := by
  rfl

/-- A complex matrix `Ω` belongs to the Lie algebra $\mathfrak{g}(J)$ of the quadratic Lie group
$G(J)$ (`main_arxiv.tex:141, 227`) if $\Omega J + J \Omega^* = 0$. -/
def IsQuadraticLieAlgebraElem {n : Type*} [Fintype n]
    (J Ω : Matrix n n ℂ) : Prop :=
  Ω * J + J * Ωᴴ = 0

theorem isQuadraticLieAlgebraElem_def {n : Type*} [Fintype n]
    (J Ω : Matrix n n ℂ) :
    IsQuadraticLieAlgebraElem J Ω ↔ Ω * J + J * Ωᴴ = 0 := by
  rfl

@[simp, grind =]
theorem isQuadraticLieAlgebraElem_iff {n : Type*} [Fintype n]
    (J Ω : Matrix n n ℂ) :
    IsQuadraticLieAlgebraElem J Ω ↔ Ω * J + J * Ωᴴ = 0 := by
  rfl

/-- The underlying carrier set of the quadratic Lie algebra
$\mathfrak{g}(J) = \{\Omega \in \mathbb{C}^{n \times n} : \Omega J + J \Omega^* = 0\}$
(`main_arxiv.tex:141, 227`). -/
def quadraticLieAlgebraSet {n : Type*} [Fintype n]
    (J : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {Ω | IsQuadraticLieAlgebraElem J Ω}

theorem quadraticLieAlgebraSet_def {n : Type*} [Fintype n]
    (J : Matrix n n ℂ) :
    quadraticLieAlgebraSet J = {Ω | IsQuadraticLieAlgebraElem J Ω} := by
  rfl

@[simp, grind =]
theorem mem_quadraticLieAlgebraSet_iff {n : Type*} [Fintype n]
    (J Ω : Matrix n n ℂ) :
    Ω ∈ quadraticLieAlgebraSet J ↔ IsQuadraticLieAlgebraElem J Ω := by
  rfl

/-- The quadratic Lie algebra $\mathfrak{g}(J)$ as an $\mathbb{R}$-submodule (real vector subspace)
of `Matrix n n ℂ` (`main_arxiv.tex:227, 669, 739`). -/
def quadraticLieAlgebra {n : Type*} [Fintype n]
    (J : Matrix n n ℂ) : Submodule ℝ (Matrix n n ℂ) where
  carrier := quadraticLieAlgebraSet J
  zero_mem' := by simp [quadraticLieAlgebraSet_def]
  add_mem' := by
    intro A B hA hB
    simp only [mem_quadraticLieAlgebraSet_iff, isQuadraticLieAlgebraElem_iff] at hA hB ⊢
    calc
      (A + B) * J + J * (A + B)ᴴ = (A * J + J * Aᴴ) + (B * J + J * Bᴴ) := by
        simp [Matrix.add_mul, Matrix.mul_add, conjTranspose_add, add_add_add_comm]
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' := by
    intro r A hA
    simp only [mem_quadraticLieAlgebraSet_iff, isQuadraticLieAlgebraElem_iff] at hA ⊢
    have hconj : (r • A)ᴴ = r • Aᴴ := by
      ext i j
      simp [Complex.real_smul]
    calc
      (r • A) * J + J * (r • A)ᴴ = r • (A * J + J * Aᴴ) := by
        rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      _ = 0 := by rw [hA, smul_zero]

@[simp, grind =]
theorem mem_quadraticLieAlgebra_iff {n : Type*} [Fintype n]
    (J Ω : Matrix n n ℂ) :
    Ω ∈ quadraticLieAlgebra J ↔ IsQuadraticLieAlgebraElem J Ω := by
  rfl

/-- The matrix commutator (Lie bracket) $[A, B] = A B - B A$ (`main_arxiv.tex:269`). -/
def matrixCommutator {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

theorem matrixCommutator_def {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) :
    matrixCommutator A B = A * B - B * A := by
  rfl

@[simp, grind =]
theorem matrixCommutator_apply {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) :
    matrixCommutator A B = A * B - B * A := by
  rfl

/-- The canonical block symplectic matrix $J = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$
on `m ⊕ m` over $\mathbb{C}$ (`main_arxiv.tex:143–146, 231–233`). -/
def symplecticBlockJ (m : Type*) [DecidableEq m] :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem symplecticBlockJ_def (m : Type*) [DecidableEq m] :
    symplecticBlockJ m = Matrix.fromBlocks 0 1 (-1) 0 := by
  rfl

/-- The Minkowski signature matrix $J = \mathrm{diag}(1, 1, 1, -1)$ defining the Lorentz group
example (`main_arxiv.tex:146`). -/
def lorentzSignatureMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 1, 1, -1]

theorem lorentzSignatureMatrix_def :
    lorentzSignatureMatrix = Matrix.diagonal ![1, 1, 1, -1] := by
  rfl

/-! ### Section 2.1: General $c$-Cayley Transform, $1/2$-Cayley Transform, and Cayley ODE -/

/-- The $c$-Cayley transform $\mathrm{Cay}(\Omega, c) = (I - c \Omega)^{-1} (I + c^* \Omega)$
(`main_arxiv.tex:238`). -/
noncomputable def cCayley {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) (c : ℂ) : Matrix n n ℂ :=
  (1 - c • Ω)⁻¹ * (1 + star c • Ω)

theorem cCayley_def {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) (c : ℂ) :
    cCayley Ω c = (1 - c • Ω)⁻¹ * (1 + star c • Ω) := by
  rfl

/-- The inverse $c$-Cayley transform
$\mathrm{Cay}^{-1}(A, c) = -\frac{1}{c^*} \left(I + \frac{c}{c^*} A\right)^{-1} (I - A)$
(`main_arxiv.tex:244`). -/
noncomputable def cCayleyInv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (c : ℂ) : Matrix n n ℂ :=
  -(star c)⁻¹ • ((1 + (c / star c) • A)⁻¹ * (1 - A))

theorem cCayleyInv_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (c : ℂ) :
    cCayleyInv A c = -(star c)⁻¹ • ((1 + (c / star c) • A)⁻¹ * (1 - A)) := by
  rfl

/-- The admissible Lie algebra domain
$\tilde{\mathfrak{g}}(J, c) = \{\Omega \in \mathfrak{g}(J) : c^{-1} \notin \sigma(\Omega)\}$
for the $c$-Cayley transform (`main_arxiv.tex:247`). -/
def cayleyAlgDomain {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) : Set (Matrix n n ℂ) :=
  {Ω | IsQuadraticLieAlgebraElem J Ω ∧ c⁻¹ ∉ spectrum ℂ Ω}

theorem cayleyAlgDomain_def {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) :
    cayleyAlgDomain J c = {Ω | IsQuadraticLieAlgebraElem J Ω ∧ c⁻¹ ∉ spectrum ℂ Ω} := by
  rfl

@[simp, grind =]
theorem mem_cayleyAlgDomain_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) (Ω : Matrix n n ℂ) :
    Ω ∈ cayleyAlgDomain J c ↔ IsQuadraticLieAlgebraElem J Ω ∧ c⁻¹ ∉ spectrum ℂ Ω := by
  rfl

/-- The admissible Lie group codomain
$\widetilde{G}(J, c) = \{A \in G(J) : -\frac{c^*}{c} \notin \sigma(A)\}$
for the $c$-Cayley transform (`main_arxiv.tex:247`). -/
def cayleyGroupDomain {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) : Set (Matrix n n ℂ) :=
  {A | IsQuadraticLieGroupElem J A ∧ -(star c / c) ∉ spectrum ℂ A}

theorem cayleyGroupDomain_def {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) :
    cayleyGroupDomain J c =
      {A | IsQuadraticLieGroupElem J A ∧ -(star c / c) ∉ spectrum ℂ A} := by
  rfl

@[simp, grind =]
theorem mem_cayleyGroupDomain_iff {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) :
    A ∈ cayleyGroupDomain J c ↔
      IsQuadraticLieGroupElem J A ∧ -(star c / c) ∉ spectrum ℂ A := by
  rfl

/-- The standard $1/2$-Cayley transform $\mathrm{Cay}(\Omega) = (I - \Omega/2)^{-1}(I + \Omega/2)$
(`main_arxiv.tex:258`). -/
noncomputable def cayleyTransform {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - (2⁻¹ : ℂ) • Ω)⁻¹ * (1 + (2⁻¹ : ℂ) • Ω)

theorem cayleyTransform_def {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) :
    cayleyTransform Ω = (1 - (2⁻¹ : ℂ) • Ω)⁻¹ * (1 + (2⁻¹ : ℂ) • Ω) := by
  rfl

theorem cayleyTransform_eq_cCayley {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℂ) :
    cayleyTransform Ω = cCayley Ω (2⁻¹ : ℂ) := by
  simp [cayleyTransform_def, cCayley_def]

/-- The inverse of the $1/2$-Cayley transform
$\mathrm{Cay}^{-1}(A) = -2 (I + A)^{-1} (I - A) = 2 (I + A)^{-1} (A - I)$
(`main_arxiv.tex:244, 577`). -/
noncomputable def cayleyTransformInv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  -(2 : ℂ) • ((1 + A)⁻¹ * (1 - A))

theorem cayleyTransformInv_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    cayleyTransformInv A = -(2 : ℂ) • ((1 + A)⁻¹ * (1 - A)) := by
  rfl

theorem cayleyTransformInv_eq_cCayleyInv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    cayleyTransformInv A = cCayleyInv A (2⁻¹ : ℂ) := by
  simp [cayleyTransformInv_def, cCayleyInv_def]

/-- The right-hand side of the differential equation for the Cayley generator $\Omega(t)$
in Lemma 2.1 (Eq. (6), `eq:skew-Herm-prob`, `main_arxiv.tex:266`):
$A - \frac{1}{2}[\Omega, A] - \frac{1}{4}\Omega A \Omega$. -/
noncomputable def cayleyOdeRhs {n : Type*} [Fintype n]
    (A Ω : Matrix n n ℂ) : Matrix n n ℂ :=
  A - (2⁻¹ : ℂ) • matrixCommutator Ω A - (4⁻¹ : ℂ) • (Ω * A * Ω)

theorem cayleyOdeRhs_def {n : Type*} [Fintype n]
    (A Ω : Matrix n n ℂ) :
    cayleyOdeRhs A Ω = A - (2⁻¹ : ℂ) • matrixCommutator Ω A - (4⁻¹ : ℂ) • (Ω * A * Ω) := by
  rfl

/-! ### Sections 2.2 & 2.3: Cayley–Magnus Series, Shifted Legendre Polynomials & Quadrature -/

/-- Recursive terms $\Omega_m(t)$ ($m \ge 1$) of the Cayley–Magnus expansion
(`main_arxiv.tex:355–375`).
Here $\Omega_0(t) = 0$, $\Omega_1(t) = \int_0^t A(\xi)\,d\xi$,
$\Omega_2(t) = -\frac{1}{2}\int_0^t [\Omega_1(\xi), A(\xi)]\,d\xi$, and for $m \ge 3$:
$\Omega_m(t) = -\frac{1}{2}\int_0^t [\Omega_{m-1}(\xi), A(\xi)]\,d\xi
  - \frac{1}{4}\sum_{k=1}^{m-2} \int_0^t \Omega_{m-k-1}(\xi) A(\xi) \Omega_k(\xi)\,d\xi$. -/
noncomputable def cayleyMagnusTerm {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) : ℕ → ℝ → Matrix n n ℂ
  | 0 => fun _ => 0
  | 1 => fun t => ∫ ξ in (0 : ℝ)..t, A ξ
  | 2 => fun t =>
      -(2⁻¹ : ℂ) • ∫ ξ in (0 : ℝ)..t,
        matrixCommutator (∫ τ in (0 : ℝ)..ξ, A τ) (A ξ)
  | m + 3 => fun t =>
      -(2⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..t,
        matrixCommutator (cayleyMagnusTerm A (m + 2) ξ) (A ξ)) -
      (4⁻¹ : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1),
        ∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ *
            cayleyMagnusTerm A (min k (m + 1)) ξ
termination_by m => m
decreasing_by all_goals omega

@[simp, grind =]
theorem cayleyMagnusTerm_zero {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 0 t = 0 := by
  simp [cayleyMagnusTerm]

theorem cayleyMagnusTerm_one {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 1 t = ∫ ξ in (0 : ℝ)..t, A ξ := by
  simp [cayleyMagnusTerm]

theorem cayleyMagnusTerm_two {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (t : ℝ) :
    cayleyMagnusTerm A 2 t =
      -(2⁻¹ : ℂ) • ∫ ξ in (0 : ℝ)..t,
        matrixCommutator (cayleyMagnusTerm A 1 ξ) (A ξ) := by
  simp [cayleyMagnusTerm]

theorem cayleyMagnusTerm_add_three {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (m : ℕ) (t : ℝ) :
    cayleyMagnusTerm A (m + 3) t =
      -(2⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..t,
        matrixCommutator (cayleyMagnusTerm A (m + 2) ξ) (A ξ)) -
      (4⁻¹ : ℂ) • ∑ k ∈ Finset.Icc 1 (m + 1),
        ∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ := by
  have hsum :
      ∑ k ∈ Finset.Icc 1 (m + 1),
        (∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ *
            cayleyMagnusTerm A (min k (m + 1)) ξ) =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        (∫ ξ in (0 : ℝ)..t,
          cayleyMagnusTerm A (m + 2 - k) ξ * A ξ * cayleyMagnusTerm A k ξ) :=
    Finset.sum_congr rfl fun k hk => by rw [Nat.min_eq_left (Finset.mem_Icc.mp hk).2]
  rw [cayleyMagnusTerm]
  dsimp only
  rw [hsum]

/-- The order-$p$ truncated Cayley–Magnus expansion
$\Omega_{[p]}(t) = \sum_{m=1}^p \Omega_m(t)$ (Lemma 2.2, Eq. (10), `main_arxiv.tex:384`). -/
noncomputable def cayleyMagnusTrunc {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) : Matrix n n ℂ :=
  ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m t

theorem cayleyMagnusTrunc_def {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (p : ℕ) (t : ℝ) :
    cayleyMagnusTrunc A p t = ∑ m ∈ Finset.Icc 1 p, cayleyMagnusTerm A m t := by
  rfl

/-- The shifted Legendre polynomial $P_k(x)$ on $[0, 1]$ normalized with $P_k(1) = 1$,
so $P_0(x) = 1$, $P_1(x) = 2x - 1$, $P_2(x) = 6x^2 - 6x + 1$,
$P_3(x) = 20x^3 - 30x^2 + 12x - 1$, $P_4(x) = 70x^4 - 140x^3 + 90x^2 - 20x + 1$
(Eq. (11), `main_arxiv.tex:402–410`), obtained from Mathlib's `Polynomial.shiftedLegendre k`
by `(-1)^k * (shiftedLegendre k).map (Int.castRingHom ℝ)`. -/
noncomputable def shiftedLegendrePoly (k : ℕ) : ℝ[X] :=
  (-1 : ℝ[X]) ^ k * (Polynomial.shiftedLegendre k).map (Int.castRingHom ℝ)

theorem shiftedLegendrePoly_def (k : ℕ) :
    shiftedLegendrePoly k =
      (-1 : ℝ[X]) ^ k * (Polynomial.shiftedLegendre k).map (Int.castRingHom ℝ) := by
  rfl

/-- The $k$-th shifted Legendre integral coefficient $A_k(t_0, \delta t)$ ($k \ge 1$) of a
time-dependent matrix $A(t)$ on $[t_0, t_0 + \delta t]$ (`main_arxiv.tex:421`):
$A_k = (2k - 1) \delta t \int_0^1 A(t_0 + x \delta t) P_{k-1}(x)\,dx$. -/
noncomputable def legendreMatrixCoeff {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (k : ℕ) : Matrix n n ℂ :=
  (((2 * (k : ℝ) - 1) * δt : ℝ) : ℂ) •
    ∫ x in (0 : ℝ)..1, (((shiftedLegendrePoly (k - 1)).eval x : ℝ) : ℂ) • A (t₀ + x * δt)

theorem legendreMatrixCoeff_def {n : Type*} [Fintype n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (k : ℕ) :
    legendreMatrixCoeff A t₀ δt k =
      (((2 * (k : ℝ) - 1) * δt : ℝ) : ℂ) •
        ∫ x in (0 : ℝ)..1,
          (((shiftedLegendrePoly (k - 1)).eval x : ℝ) : ℂ) • A (t₀ + x * δt) := by
  rfl

/-- The first Cayley–Magnus term truncated at $N$ Legendre coefficients,
$\Omega_1^{[N]}(\delta t) = \sum_{m=1}^N (\int_0^1 P_{m-1}(x)\,dx) A_m$
(`main_arxiv.tex:429, 451`). -/
noncomputable def cayleyMagnusLegendre1 {n : Type*}
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) : Matrix n n ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    ((∫ x in (0 : ℝ)..1, (shiftedLegendrePoly (m - 1)).eval x : ℝ) : ℂ) • Acoeff m

theorem cayleyMagnusLegendre1_def {n : Type*}
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) :
    cayleyMagnusLegendre1 Acoeff N =
      ∑ m ∈ Finset.Icc 1 N,
        ((∫ x in (0 : ℝ)..1, (shiftedLegendrePoly (m - 1)).eval x : ℝ) : ℂ) • Acoeff m := by
  rfl

/-- The second Cayley–Magnus term truncated at $N$ Legendre coefficients,
$\Omega_2^{[N]}(\delta t) = -\frac{1}{2} \sum_{m,k=1}^N
  (\int_0^1 \int_0^{x_1} P_{m-1}(x_2) P_{k-1}(x_1)\,dx_2\,dx_1) [A_m, A_k]$
(`main_arxiv.tex:437, 451`). -/
noncomputable def cayleyMagnusLegendre2 {n : Type*} [Fintype n]
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) : Matrix n n ℂ :=
  -(2⁻¹ : ℂ) • ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
    ((∫ x₁ in (0 : ℝ)..1,
        (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (m - 1)).eval x₂) *
          (shiftedLegendrePoly (k - 1)).eval x₁ : ℝ) : ℂ) •
      matrixCommutator (Acoeff m) (Acoeff k)

theorem cayleyMagnusLegendre2_def {n : Type*} [Fintype n]
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) :
    cayleyMagnusLegendre2 Acoeff N =
      -(2⁻¹ : ℂ) • ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((∫ x₁ in (0 : ℝ)..1,
            (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (m - 1)).eval x₂) *
              (shiftedLegendrePoly (k - 1)).eval x₁ : ℝ) : ℂ) •
          matrixCommutator (Acoeff m) (Acoeff k) := by
  rfl

/-- The third Cayley–Magnus term truncated at $N$ Legendre coefficients,
$\Omega_3^{[N]}(\delta t)$ (`main_arxiv.tex:444–446, 451`). -/
noncomputable def cayleyMagnusLegendre3 {n : Type*} [Fintype n]
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) : Matrix n n ℂ :=
  (4⁻¹ : ℂ) • (∑ i ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
    ((∫ x₁ in (0 : ℝ)..1,
        (∫ x₂ in (0 : ℝ)..x₁,
          (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly (i - 1)).eval x₃) *
            (shiftedLegendrePoly (m - 1)).eval x₂) *
          (shiftedLegendrePoly (k - 1)).eval x₁ : ℝ) : ℂ) •
      matrixCommutator (matrixCommutator (Acoeff i) (Acoeff m)) (Acoeff k)) -
  (4⁻¹ : ℂ) • (∑ i ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
    ((∫ x₁ in (0 : ℝ)..1,
        (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (i - 1)).eval x₂) *
          (shiftedLegendrePoly (m - 1)).eval x₁ *
          (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (k - 1)).eval x₂) : ℝ) : ℂ) •
      (Acoeff i * Acoeff m * Acoeff k))

theorem cayleyMagnusLegendre3_def {n : Type*} [Fintype n]
    (Acoeff : ℕ → Matrix n n ℂ) (N : ℕ) :
    cayleyMagnusLegendre3 Acoeff N =
      (4⁻¹ : ℂ) • (∑ i ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((∫ x₁ in (0 : ℝ)..1,
            (∫ x₂ in (0 : ℝ)..x₁,
              (∫ x₃ in (0 : ℝ)..x₂, (shiftedLegendrePoly (i - 1)).eval x₃) *
                (shiftedLegendrePoly (m - 1)).eval x₂) *
              (shiftedLegendrePoly (k - 1)).eval x₁ : ℝ) : ℂ) •
          matrixCommutator (matrixCommutator (Acoeff i) (Acoeff m)) (Acoeff k)) -
      (4⁻¹ : ℂ) • (∑ i ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((∫ x₁ in (0 : ℝ)..1,
            (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (i - 1)).eval x₂) *
              (shiftedLegendrePoly (m - 1)).eval x₁ *
              (∫ x₂ in (0 : ℝ)..x₁, (shiftedLegendrePoly (k - 1)).eval x₂) : ℝ) : ℂ) •
          (Acoeff i * Acoeff m * Acoeff k)) := by
  rfl

/-- The exact evaluated polynomial for $\Omega_3^{[2]}(\delta t)$ from the defining integral sum
(`main_arxiv.tex:444–446`):
$-\frac{1}{12} A_1^3 + \frac{1}{60} A_1 A_2^2 - \frac{1}{30} A_2 A_1 A_2
  + \frac{1}{60} A_2^2 A_1$. -/
noncomputable def cayleyMagnusLegendre3Explicit {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  -(12⁻¹ : ℂ) • A₁ ^ 3 + (60⁻¹ : ℂ) • (A₁ * A₂ ^ 2) -
    (30⁻¹ : ℂ) • (A₂ * A₁ * A₂) + (60⁻¹ : ℂ) • (A₂ ^ 2 * A₁)

theorem cayleyMagnusLegendre3Explicit_def {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnusLegendre3Explicit A₁ A₂ =
      -(12⁻¹ : ℂ) • A₁ ^ 3 + (60⁻¹ : ℂ) • (A₁ * A₂ ^ 2) -
        (30⁻¹ : ℂ) • (A₂ * A₁ * A₂) + (60⁻¹ : ℂ) • (A₂ ^ 2 * A₁) := by
  rfl

/-- The display expression for $\Omega_3^{[2]}(\delta t)$ printed in Proposition 2.1
(`main_arxiv.tex:461`), which includes the extra $O(\delta t^6)$ term $-\frac{1}{120} A_2^3$. -/
noncomputable def cayleyMagnusLegendre3PaperDisplay {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  -(12⁻¹ : ℂ) • A₁ ^ 3 - (120⁻¹ : ℂ) • A₂ ^ 3 + (60⁻¹ : ℂ) • (A₁ * A₂ ^ 2) -
    (30⁻¹ : ℂ) • (A₂ * A₁ * A₂) + (60⁻¹ : ℂ) • (A₂ ^ 2 * A₁)

theorem cayleyMagnusLegendre3PaperDisplay_def {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnusLegendre3PaperDisplay A₁ A₂ =
      -(12⁻¹ : ℂ) • A₁ ^ 3 - (120⁻¹ : ℂ) • A₂ ^ 3 + (60⁻¹ : ℂ) • (A₁ * A₂ ^ 2) -
        (30⁻¹ : ℂ) • (A₂ * A₁ * A₂) + (60⁻¹ : ℂ) • (A₂ ^ 2 * A₁) := by
  rfl

/-- First 2-point Gauss–Legendre quadrature node on $[0, 1]$:
$c_1 = \frac{1}{2} - \frac{\sqrt{3}}{6}$ (`main_arxiv.tex:482`). -/
noncomputable def gaussNode1 : ℝ :=
  1 / 2 - Real.sqrt 3 / 6

theorem gaussNode1_def : gaussNode1 = 1 / 2 - Real.sqrt 3 / 6 := by
  rfl

/-- Second 2-point Gauss–Legendre quadrature node on $[0, 1]$:
$c_2 = \frac{1}{2} + \frac{\sqrt{3}}{6}$ (`main_arxiv.tex:482`). -/
noncomputable def gaussNode2 : ℝ :=
  1 / 2 + Real.sqrt 3 / 6

theorem gaussNode2_def : gaussNode2 = 1 / 2 + Real.sqrt 3 / 6 := by
  rfl

/-- Evaluation $A^1 = A(t_n + (\frac{1}{2} - \frac{\sqrt{3}}{6})\delta t)$
(`main_arxiv.tex:482, 900`). -/
noncomputable def gaussEval1 {n : Type*} (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) : Matrix n n ℂ :=
  A (t_n + gaussNode1 * δt)

theorem gaussEval1_def {n : Type*} (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) :
    gaussEval1 A t_n δt = A (t_n + gaussNode1 * δt) := by
  rfl

/-- Evaluation $A^2 = A(t_n + (\frac{1}{2} + \frac{\sqrt{3}}{6})\delta t)$
(`main_arxiv.tex:482, 900`). -/
noncomputable def gaussEval2 {n : Type*} (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) : Matrix n n ℂ :=
  A (t_n + gaussNode2 * δt)

theorem gaussEval2_def {n : Type*} (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) :
    gaussEval2 A t_n δt = A (t_n + gaussNode2 * δt) := by
  rfl

/-- First Gauss–Legendre coefficient approximation
$A_1 = \frac{\delta t}{2}(A^1 + A^2)$ (Eq. (14), `eq:Gauss-Legendre`, `main_arxiv.tex:489, 894`). -/
noncomputable def gaussLegendreA1 {n : Type*}
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) : Matrix n n ℂ :=
  ((δt / 2 : ℝ) : ℂ) • (gaussEval1 A t_n δt + gaussEval2 A t_n δt)

theorem gaussLegendreA1_def {n : Type*}
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) :
    gaussLegendreA1 A t_n δt =
      ((δt / 2 : ℝ) : ℂ) • (gaussEval1 A t_n δt + gaussEval2 A t_n δt) := by
  rfl

/-- Second Gauss–Legendre coefficient approximation
$A_2 = \frac{\delta t \sqrt{3}}{2}(A^2 - A^1)$
(Eq. (14), `eq:Gauss-Legendre`, `main_arxiv.tex:489, 894`). -/
noncomputable def gaussLegendreA2 {n : Type*}
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) : Matrix n n ℂ :=
  ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) • (gaussEval2 A t_n δt - gaussEval1 A t_n δt)

theorem gaussLegendreA2_def {n : Type*}
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) :
    gaussLegendreA2 A t_n δt =
      ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) • (gaussEval2 A t_n δt - gaussEval1 A t_n δt) := by
  rfl

/-- The fourth-order Cayley–Magnus Time-propagator (CMT) generator
$A_1 - \frac{1}{6}[A_1, A_2] - \frac{1}{12} A_1^3$
(Proposition 2.2, Eq. (15), `eq:simplify-approx`, `main_arxiv.tex:500, 884`). -/
noncomputable def cmtGenerator {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  A₁ - (6⁻¹ : ℂ) • matrixCommutator A₁ A₂ - (12⁻¹ : ℂ) • A₁ ^ 3

theorem cmtGenerator_def {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) :
    cmtGenerator A₁ A₂ = A₁ - (6⁻¹ : ℂ) • matrixCommutator A₁ A₂ - (12⁻¹ : ℂ) • A₁ ^ 3 := by
  rfl

/-- One time step of the Cayley–Magnus Time-propagator (CMT) scheme
(`main_arxiv.tex:526, 884`):
$Y_{n+1}^{\mathrm{[CMT]}} = \mathrm{Cay}(A_1 - \frac{1}{6}[A_1, A_2] - \frac{1}{12}A_1^3) Y_n$. -/
noncomputable def cmtStep {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) (Y_n : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyTransform (cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt)) * Y_n

theorem cmtStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) (Y_n : Matrix n n ℂ) :
    cmtStep A t_n δt Y_n =
      cayleyTransform
        (cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt)) * Y_n := by
  rfl

/-- The alternative 3-point symmetric quadrature rule on $[a, a + \delta t]$ with nodes at
$a + \delta t / 4$, $a + \delta t / 2$, and $a + 3 \delta t / 4$
(Remark 4 and Appendix B, Eq. (B.1), `main_arxiv.tex:521–524, 1001`). -/
noncomputable def altQuadratureRule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a δt : ℝ) : E :=
  (δt / 3) • ((2 : ℝ) • f (a + δt / 4) - f (a + δt / 2) + (2 : ℝ) • f (a + 3 * δt / 4))

theorem altQuadratureRule_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a δt : ℝ) :
    altQuadratureRule f a δt =
      (δt / 3) • ((2 : ℝ) • f (a + δt / 4) - f (a + δt / 2) + (2 : ℝ) • f (a + 3 * δt / 4)) := by
  rfl

/-! ### Section 3.1 & Appendix C: BCH Formulas for the Cayley Transform -/

/-- The degree-$\le 3$ homogeneous polynomial truncation of the 3-factor Cayley–BCH formula
$\Omega(A, B, C)$ (Proposition 3.1, Eq. (17), `eq:composition_matrix-3`, `main_arxiv.tex:558–560`):
$A + B + C + \frac{1}{2}([A,B] + [A,C] + [B,C]) + \frac{1}{4}[[A,B],C] - \frac{1}{4}(ACB + BCA)
  - \frac{1}{4}(ABA + ACA + BAB + BCB + CAC + CBC)$. -/
noncomputable def cayleyBCH3Poly {n : Type*} [Fintype n]
    (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  A + B + C +
    (2⁻¹ : ℂ) • (matrixCommutator A B + matrixCommutator A C + matrixCommutator B C) +
    (4⁻¹ : ℂ) • matrixCommutator (matrixCommutator A B) C -
    (4⁻¹ : ℂ) • (A * C * B + B * C * A) -
    (4⁻¹ : ℂ) • (A * B * A + A * C * A + B * A * B + B * C * B + C * A * C + C * B * C)

theorem cayleyBCH3Poly_def {n : Type*} [Fintype n]
    (A B C : Matrix n n ℂ) :
    cayleyBCH3Poly A B C =
      A + B + C +
        (2⁻¹ : ℂ) • (matrixCommutator A B + matrixCommutator A C + matrixCommutator B C) +
        (4⁻¹ : ℂ) • matrixCommutator (matrixCommutator A B) C -
        (4⁻¹ : ℂ) • (A * C * B + B * C * A) -
        (4⁻¹ : ℂ) • (A * B * A + A * C * A + B * A * B + B * C * B + C * A * C + C * B * C) := by
  rfl

/-- The exact 3-factor Cayley–BCH generator
$\Omega(A, B, C) = \mathrm{Cay}^{-1}(\mathrm{Cay}(A)\mathrm{Cay}(B)\mathrm{Cay}(C))$
(Proposition 3.1, Eq. (16), lines 577–580, and Appendix C, lines 1027–1031). -/
noncomputable def cayleyBCH3 {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyTransformInv (cayleyTransform A * cayleyTransform B * cayleyTransform C)

theorem cayleyBCH3_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    cayleyBCH3 A B C =
      cayleyTransformInv (cayleyTransform A * cayleyTransform B * cayleyTransform C) := by
  rfl

/-- The higher-order remainder $F(A, B, C) = \Omega(A, B, C) - \Omega_{\le 3}(A, B, C)$ of degree
$\ge 4$ in Proposition 3.1 (`main_arxiv.tex:560–564`). -/
noncomputable def cayleyBCH3Remainder {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyBCH3 A B C - cayleyBCH3Poly A B C

theorem cayleyBCH3Remainder_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    cayleyBCH3Remainder A B C = cayleyBCH3 A B C - cayleyBCH3Poly A B C := by
  rfl

/-- The degree-$\le 3$ polynomial truncation of the 2-factor Cayley–BCH formula
(Corollary 3.1, Eq. (19), `eq:composition_matrix-2`, `main_arxiv.tex:606`):
$A + B + \frac{1}{2}[A, B] - \frac{1}{4}(A B A + B A B)$. -/
noncomputable def cayleyBCH2Poly {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A + B + (2⁻¹ : ℂ) • matrixCommutator A B - (4⁻¹ : ℂ) • (A * B * A + B * A * B)

theorem cayleyBCH2Poly_def {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) :
    cayleyBCH2Poly A B =
      A + B + (2⁻¹ : ℂ) • matrixCommutator A B - (4⁻¹ : ℂ) • (A * B * A + B * A * B) := by
  rfl

/-- The exact 2-factor Cayley–BCH generator
$\Omega(A, B) = \mathrm{Cay}^{-1}(\mathrm{Cay}(A)\mathrm{Cay}(B))$ (Corollary 3.1, Eq. (18)). -/
noncomputable def cayleyBCH2 {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyTransformInv (cayleyTransform A * cayleyTransform B)

theorem cayleyBCH2_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    cayleyBCH2 A B = cayleyTransformInv (cayleyTransform A * cayleyTransform B) := by
  rfl

/-- The higher-order remainder $F(A, B) = \Omega(A, B) - \Omega_{\le 3}(A, B)$ of degree $\ge 4$
in Corollary 3.1 (`main_arxiv.tex:606–611`). -/
noncomputable def cayleyBCH2Remainder {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyBCH2 A B - cayleyBCH2Poly A B

theorem cayleyBCH2Remainder_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    cayleyBCH2Remainder A B = cayleyBCH2 A B - cayleyBCH2Poly A B := by
  rfl

/-- The degree-$\le 3$ polynomial truncation of the symmetric 3-factor Cayley–sBCH formula
(Corollary 3.2, Eq. (21), `eq:composition_matrix_2`, `main_arxiv.tex:649`):
$2 A + B - \frac{1}{2}(A^2 B + B A^2 + B A B + A^3)$. -/
noncomputable def cayleySBCHPoly {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ) • A + B - (2⁻¹ : ℂ) • (A ^ 2 * B + B * A ^ 2 + B * A * B + A ^ 3)

theorem cayleySBCHPoly_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    cayleySBCHPoly A B =
      (2 : ℂ) • A + B - (2⁻¹ : ℂ) • (A ^ 2 * B + B * A ^ 2 + B * A * B + A ^ 3) := by
  rfl

/-- The exact symmetric 3-factor Cayley–sBCH generator
$\Omega(A, B) = \mathrm{Cay}^{-1}(\mathrm{Cay}(A)\mathrm{Cay}(B)\mathrm{Cay}(A))$
(Corollary 3.2, Eq. (20), `main_arxiv.tex:642`). -/
noncomputable def cayleySBCH {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyTransformInv (cayleyTransform A * cayleyTransform B * cayleyTransform A)

theorem cayleySBCH_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    cayleySBCH A B =
      cayleyTransformInv (cayleyTransform A * cayleyTransform B * cayleyTransform A) := by
  rfl

/-- The higher-order remainder $F(A, B) = \Omega(A, B, A) - \Omega_{\le 3}^{\mathrm{sBCH}}(A, B)$
of degree $\ge 4$ in Corollary 3.2 (`main_arxiv.tex:649–654`). -/
noncomputable def cayleySBCHRemainder {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleySBCH A B - cayleySBCHPoly A B

theorem cayleySBCHRemainder_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    cayleySBCHRemainder A B = cayleySBCH A B - cayleySBCHPoly A B := by
  rfl

/-! ### Section 3.2 & Appendix A: Commutator-Free Cayley Time-Propagator (CFCT) Scheme -/

/-- The primary real coefficient $\alpha_{11} = \frac{2^{1/3}}{3} + \frac{2^{2/3}}{6} + \frac{2}{3}$
of the fourth-order CFCT scheme (Eq. (23), `eq:coefs`, `main_arxiv.tex:695`). -/
noncomputable def cfctAlpha11 : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) / 3 + (2 : ℝ) ^ (2 / 3 : ℝ) / 6 + 2 / 3

theorem cfctAlpha11_def :
    cfctAlpha11 = (2 : ℝ) ^ (1 / 3 : ℝ) / 3 + (2 : ℝ) ^ (2 / 3 : ℝ) / 6 + 2 / 3 := by
  rfl

/-- The real coefficient $\alpha_{21} = 1 - 2\alpha_{11}$ of the CFCT scheme
(Eq. (23), `eq:coefs`, `main_arxiv.tex:694`). -/
noncomputable def cfctAlpha21 : ℝ :=
  1 - 2 * cfctAlpha11

theorem cfctAlpha21_def : cfctAlpha21 = 1 - 2 * cfctAlpha11 := by
  rfl

/-- The real coefficient $\alpha_{31} = \alpha_{11}$ of the CFCT scheme
(Eq. (23), `eq:coefs`, `main_arxiv.tex:694`). -/
noncomputable def cfctAlpha31 : ℝ :=
  cfctAlpha11

theorem cfctAlpha31_def : cfctAlpha31 = cfctAlpha11 := by
  rfl

/-- The real coefficient $\alpha_{12} = \alpha_{11} - \alpha_{11}^2$ of the CFCT scheme
(Eq. (23), `eq:coefs`, `main_arxiv.tex:694`). -/
noncomputable def cfctAlpha12 : ℝ :=
  cfctAlpha11 - cfctAlpha11 ^ 2

theorem cfctAlpha12_def : cfctAlpha12 = cfctAlpha11 - cfctAlpha11 ^ 2 := by
  rfl

/-- The real coefficient $\alpha_{22} = 0$ of the CFCT scheme
(Eq. (23), `eq:coefs`, `main_arxiv.tex:695`). -/
def cfctAlpha22 : ℝ :=
  0

theorem cfctAlpha22_def : cfctAlpha22 = 0 := by
  rfl

/-- The real coefficient $\alpha_{32} = -\alpha_{12}$ of the CFCT scheme
(Eq. (23), `eq:coefs`, `main_arxiv.tex:694`). -/
noncomputable def cfctAlpha32 : ℝ :=
  -cfctAlpha12

theorem cfctAlpha32_def : cfctAlpha32 = -cfctAlpha12 := by
  rfl

/-- The $3 \times 2$ coefficient matrix $\alpha_{i,j}$ ($i \in \mathrm{Fin}\ 3$,
$j \in \mathrm{Fin}\ 2$) of the CFCT scheme (`main_arxiv.tex:668, 694–696`). -/
noncomputable def cfctAlpha : Fin 3 → Fin 2 → ℝ
  | 0, 0 => cfctAlpha11
  | 0, 1 => cfctAlpha12
  | 1, 0 => cfctAlpha21
  | 1, 1 => cfctAlpha22
  | 2, 0 => cfctAlpha31
  | 2, 1 => cfctAlpha32

@[simp, grind =] theorem cfctAlpha_0_0 : cfctAlpha 0 0 = cfctAlpha11 := by rfl
@[simp, grind =] theorem cfctAlpha_0_1 : cfctAlpha 0 1 = cfctAlpha12 := by rfl
@[simp, grind =] theorem cfctAlpha_1_0 : cfctAlpha 1 0 = cfctAlpha21 := by rfl
@[simp, grind =] theorem cfctAlpha_1_1 : cfctAlpha 1 1 = cfctAlpha22 := by rfl
@[simp, grind =] theorem cfctAlpha_2_0 : cfctAlpha 2 0 = cfctAlpha31 := by rfl
@[simp, grind =] theorem cfctAlpha_2_1 : cfctAlpha 2 1 = cfctAlpha32 := by rfl

/-- The cubic coefficient tensor $C_{i,j,k}(\alpha)$ appearing in the expanded Cayley–BCH formula
for $\widetilde{\Omega}$ (`eq:BCH-develop`, `main_arxiv.tex:678–680`). -/
def cfctCubicCoeff (α : Fin 3 → Fin 2 → ℝ) (i j k : Fin 2) : ℝ :=
  α 0 i * α 2 j * α 1 k + α 1 i * α 2 j * α 0 k + α 0 i * α 1 j * α 0 k +
    α 0 i * α 2 j * α 0 k + α 1 i * α 0 j * α 1 k + α 1 i * α 2 j * α 1 k +
    α 2 i * α 0 j * α 2 k + α 2 i * α 1 j * α 2 k + α 1 i * α 0 j * α 2 k +
    α 2 i * α 0 j * α 1 k - α 0 i * α 1 j * α 2 k - α 2 i * α 1 j * α 0 k

theorem cfctCubicCoeff_def (α : Fin 3 → Fin 2 → ℝ) (i j k : Fin 2) :
    cfctCubicCoeff α i j k =
      α 0 i * α 2 j * α 1 k + α 1 i * α 2 j * α 0 k + α 0 i * α 1 j * α 0 k +
        α 0 i * α 2 j * α 0 k + α 1 i * α 0 j * α 1 k + α 1 i * α 2 j * α 1 k +
        α 2 i * α 0 j * α 2 k + α 2 i * α 1 j * α 2 k + α 1 i * α 0 j * α 2 k +
        α 2 i * α 0 j * α 1 k - α 0 i * α 1 j * α 2 k - α 2 i * α 1 j * α 0 k := by
  rfl

/-- First stage matrix $\Omega_1 = \alpha_{11} A_1 + \alpha_{12} A_2$ of the CFCT scheme
(Eq. (24), `eq:final-scheme`, `main_arxiv.tex:704`). -/
noncomputable def cfctStage1 {n : Type*}
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfctAlpha11 : ℂ) • A₁ + (cfctAlpha12 : ℂ) • A₂

theorem cfctStage1_def {n : Type*}
    (A₁ A₂ : Matrix n n ℂ) :
    cfctStage1 A₁ A₂ = (cfctAlpha11 : ℂ) • A₁ + (cfctAlpha12 : ℂ) • A₂ := by
  rfl

/-- Second stage matrix $\Omega_2 = \alpha_{21} A_1$ of the CFCT scheme
(Eq. (24), `eq:final-scheme`, `main_arxiv.tex:704`). -/
noncomputable def cfctStage2 {n : Type*}
    (A₁ : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfctAlpha21 : ℂ) • A₁

theorem cfctStage2_def {n : Type*}
    (A₁ : Matrix n n ℂ) :
    cfctStage2 A₁ = (cfctAlpha21 : ℂ) • A₁ := by
  rfl

/-- Third stage matrix $\Omega_3 = \alpha_{11} A_1 - \alpha_{12} A_2$ of the CFCT scheme
(Eq. (24), `eq:final-scheme`, `main_arxiv.tex:705`). -/
noncomputable def cfctStage3 {n : Type*}
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfctAlpha11 : ℂ) • A₁ - (cfctAlpha12 : ℂ) • A₂

theorem cfctStage3_def {n : Type*}
    (A₁ A₂ : Matrix n n ℂ) :
    cfctStage3 A₁ A₂ = (cfctAlpha11 : ℂ) • A₁ - (cfctAlpha12 : ℂ) • A₂ := by
  rfl

/-- The 3-factor Commutator-Free Cayley Time-propagator (CFCT) transition matrix
$\mathrm{Cay}(\alpha_{11} A_1 + \alpha_{12} A_2)\,\mathrm{Cay}(\alpha_{21} A_1)\,
  \mathrm{Cay}(\alpha_{11} A_1 - \alpha_{12} A_2)$
(Eq. (24), `eq:final-scheme`, `main_arxiv.tex:704–705`). -/
noncomputable def cfctPropagator {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyTransform (cfctStage1 A₁ A₂) *
    cayleyTransform (cfctStage2 A₁) *
    cayleyTransform (cfctStage3 A₁ A₂)

theorem cfctPropagator_def {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix n n ℂ) :
    cfctPropagator A₁ A₂ =
      cayleyTransform (cfctStage1 A₁ A₂) *
        cayleyTransform (cfctStage2 A₁) *
        cayleyTransform (cfctStage3 A₁ A₂) := by
  rfl

/-- One time step of the Commutator-Free Cayley Time-propagator (CFCT) scheme on
$[t_n, t_n + \delta t]$ (Eq. (24), Proposition 3.2, Remark 7, `main_arxiv.tex:704–731`):
$Y_{n+1}^{\mathrm{[CFCT]}} = \mathrm{Cay}(\alpha_{11} A_1 + \alpha_{12} A_2)\,
  \mathrm{Cay}(\alpha_{21} A_1)\,\mathrm{Cay}(\alpha_{11} A_1 - \alpha_{12} A_2) Y_n$. -/
noncomputable def cfctStep {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) (Y_n : Matrix n n ℂ) : Matrix n n ℂ :=
  cfctPropagator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt) * Y_n

theorem cfctStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t_n δt : ℝ) (Y_n : Matrix n n ℂ) :
    cfctStep A t_n δt Y_n =
      cfctPropagator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt) * Y_n := by
  rfl

/-! ### Section 4: Driven Two-Level Quantum System and Discretized Schrödinger Examples -/

/-- General spin-$1/2$ Hamiltonian in a magnetic field $\vec{B}(t) = (B_x(t), B_y(t), B_z(t))$
(`main_arxiv.tex:771–774`). -/
noncomputable def spinHalfMagneticHamiltonian (Bx By Bz : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • !![(Bz t : ℂ), (Bx t : ℂ) - Complex.I * (By t : ℂ);
    (Bx t : ℂ) + Complex.I * (By t : ℂ), -(Bz t : ℂ)]

theorem spinHalfMagneticHamiltonian_def (Bx By Bz : ℝ → ℝ) (t : ℝ) :
    spinHalfMagneticHamiltonian Bx By Bz t =
      (2⁻¹ : ℂ) • !![(Bz t : ℂ), (Bx t : ℂ) - Complex.I * (By t : ℂ);
        (Bx t : ℂ) + Complex.I * (By t : ℂ), -(Bz t : ℂ)] := by
  rfl

/-- The driven two-level Hamiltonian obtained by substituting the periodic magnetic field
$\vec{B}(t) = (2V \cos(2\omega t), 2V \sin(2\omega t), 2\Delta)$ into `spinHalfMagneticHamiltonian`
(`main_arxiv.tex:771–784, 796–803`). -/
noncomputable def drivenTwoLevelHamiltonian (Δ V ω t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Δ : ℂ), (V : ℂ) * Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ));
    (V : ℂ) * Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ)), -(Δ : ℂ)]

theorem drivenTwoLevelHamiltonian_def (Δ V ω t : ℝ) :
    drivenTwoLevelHamiltonian Δ V ω t =
      !![(Δ : ℂ), (V : ℂ) * Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ));
        (V : ℂ) * Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ)), -(Δ : ℂ)] := by
  rfl

/-- The display formula with the extra $\frac{1}{2}$ factor printed at `main_arxiv.tex:780`. -/
noncomputable def drivenTwoLevelPaperHamiltonian (Δ V ω t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • drivenTwoLevelHamiltonian Δ V ω t

theorem drivenTwoLevelPaperHamiltonian_def (Δ V ω t : ℝ) :
    drivenTwoLevelPaperHamiltonian Δ V ω t =
      (2⁻¹ : ℂ) • drivenTwoLevelHamiltonian Δ V ω t := by
  rfl

/-- The skew-Hermitian generator $A(t) = -i H(t) \in \mathfrak{u}_2(\mathbb{C})$ of the driven
two-level system (Eq. (25), `eq:syst-1`, `main_arxiv.tex:790`). -/
noncomputable def drivenTwoLevelGenerator (Δ V ω t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -Complex.I • drivenTwoLevelHamiltonian Δ V ω t

theorem drivenTwoLevelGenerator_def (Δ V ω t : ℝ) :
    drivenTwoLevelGenerator Δ V ω t = -Complex.I • drivenTwoLevelHamiltonian Δ V ω t := by
  rfl

/-- The generalized Rabi frequency $\Lambda = \sqrt{(\Delta - \omega)^2 + V^2}$ of the driven
two-level system (`main_arxiv.tex:803`). -/
noncomputable def drivenTwoLevelRabiFreq (Δ V ω : ℝ) : ℝ :=
  Real.sqrt ((Δ - ω) ^ 2 + V ^ 2)

theorem drivenTwoLevelRabiFreq_def (Δ V ω : ℝ) :
    drivenTwoLevelRabiFreq Δ V ω = Real.sqrt ((Δ - ω) ^ 2 + V ^ 2) := by
  rfl

/-- The analytical Floquet solution $Y(t) \in \mathrm{U}_2(\mathbb{C})$ of the driven two-level
system (`main_arxiv.tex:796–801`). -/
noncomputable def drivenTwoLevelSol (Δ V ω t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Λ := drivenTwoLevelRabiFreq Δ V ω
  let eMinus := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  let ePlus := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  !![eMinus * ((Real.cos (Λ * t) : ℂ) -
        Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ)),
     -Complex.I * ((V / Λ : ℝ) : ℂ) * eMinus * (Real.sin (Λ * t) : ℂ);
     -Complex.I * ((V / Λ : ℝ) : ℂ) * ePlus * (Real.sin (Λ * t) : ℂ),
     ePlus * ((Real.cos (Λ * t) : ℂ) +
        Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ))]

theorem drivenTwoLevelSol_def (Δ V ω t : ℝ) :
    drivenTwoLevelSol Δ V ω t =
      let Λ := drivenTwoLevelRabiFreq Δ V ω
      let eMinus := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
      let ePlus := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
      !![eMinus * ((Real.cos (Λ * t) : ℂ) -
            Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ)),
         -Complex.I * ((V / Λ : ℝ) : ℂ) * eMinus * (Real.sin (Λ * t) : ℂ);
         -Complex.I * ((V / Λ : ℝ) : ℂ) * ePlus * (Real.sin (Λ * t) : ℂ),
         ePlus * ((Real.cos (Λ * t) : ℂ) +
            Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ))] := by
  rfl

/-- The spin-up $\leftrightarrow$ spin-down transition probability
$P(t) = |Y_{21}(t)|^2$ (`main_arxiv.tex:807`). -/
noncomputable def drivenTwoLevelTransitionProb (Δ V ω t : ℝ) : ℝ :=
  ‖drivenTwoLevelSol Δ V ω t 1 0‖ ^ 2

theorem drivenTwoLevelTransitionProb_def (Δ V ω t : ℝ) :
    drivenTwoLevelTransitionProb Δ V ω t = ‖drivenTwoLevelSol Δ V ω t 1 0‖ ^ 2 := by
  rfl

end Papers.arxiv_2408_13043
