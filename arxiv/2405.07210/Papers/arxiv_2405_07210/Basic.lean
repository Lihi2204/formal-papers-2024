module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kurbatov, I. V. Kurbatova, "A
   complete pair of solvents of a quadratic matrix pencil", arXiv:2405.07210 (v1),
   https://arxiv.org/abs/2405.07210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Quadratic Matrix Pencils, Solvents, Complete Pairs, and the Companion Matrix

This module formalizes the algebraic and resolvent theory of quadratic matrix pencils
$L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$ over $\mathbb{C}$ from Kurbatov and
Kurbatova (`arXiv:2405.07210v1`):

1. **Quadratic pencils, resolvent set, spectrum, and solvents**: definitions and unfolding laws for
   `quadPencil`, `pencilResolvent`, `pencilResolventSet`, `pencilSpectrum`, `IsRightSolvent`,
   `IsLeftSolvent`, `IsFactorization`, and `IsCompletePair`.
2. **Factorization and spectral decomposition**: equivalence of linear pencil factorizations with
   left/right solvent pairs, Bézout factorization $L(\lambda) = (\lambda \mathbf{1} + X + B)
   (\lambda \mathbf{1} - X)$, and spectral union/intersection laws.
3. **Krein–Langer and Perov resolvent identities**: difference identity for right solvents,
   partial-fraction decomposition of $R_\lambda$, and Liouville's theorem criterion showing that
   $\sigma(X) \cap \sigma(Z) = \varnothing$ implies completeness of $(X, Z)$.
4. **Companion matrix**: block linearization $\mathcal{C}_1$, its resolvent formula, spectrum
   equality $\sigma(\mathcal{C}_1) = \sigma(B, C)$, and corner projection of $R_\lambda$.

## Main declarations

* `Papers.arxiv_2405_07210.quadPencil`, `Papers.arxiv_2405_07210.pencilResolvent`,
  `Papers.arxiv_2405_07210.pencilResolventSet`, `Papers.arxiv_2405_07210.pencilSpectrum`.
* `Papers.arxiv_2405_07210.IsRightSolvent`, `Papers.arxiv_2405_07210.IsLeftSolvent`,
  `Papers.arxiv_2405_07210.IsFactorization`, `Papers.arxiv_2405_07210.IsCompletePair`.
* `Papers.arxiv_2405_07210.pencilSpectrum_eq_union_of_isFactorization`,
  `Papers.arxiv_2405_07210.isFactorization_neg_add_of_isRightSolvent`,
  `Papers.arxiv_2405_07210.pencilResolvent_mul_sub_eq_inv_sub_inv`,
  `Papers.arxiv_2405_07210.perov_factorization_and_resolvent`,
  `Papers.arxiv_2405_07210.pencilSpectrum_eq_union_of_isCompletePair`,
  `Papers.arxiv_2405_07210.isCompletePair_of_disjoint_spectrum`.
* `Papers.arxiv_2405_07210.companionMatrix`, `Papers.arxiv_2405_07210.spectrum_companionMatrix`,
  `Papers.arxiv_2405_07210.resolvent_companionMatrix_eq`,
  `Papers.arxiv_2405_07210.pencilResolvent_eq_corner_resolvent_companionMatrix`.

## Source correspondence

Formalizes Section 1 (algebraic, factorization, and completeness results) and the companion-matrix
resolvent results of Section 2 of V. G. Kurbatov and I. V. Kurbatova, *A complete pair of solvents
of a quadratic matrix pencil*, `arXiv:2405.07210v1`, under standard Lean axioms.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_07210

section PencilDefinitions

variable {n : ℕ}

/-- The quadratic matrix pencil $L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$ attached to
$B, C \in \mathbb{C}^{n \times n}$. -/
def quadPencil (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + lam • B + C

/-- Unfolding lemma for `quadPencil`. -/
theorem quadPencil_def (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    quadPencil B C lam = lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + lam • B + C := rfl

/-- The resolvent $R_\lambda = (\lambda^2 \mathbf{1} + \lambda B + C)^{-1}$ of a quadratic
pencil. -/
noncomputable def pencilResolvent (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (quadPencil B C lam)⁻¹

/-- Unfolding lemma for `pencilResolvent`. -/
theorem pencilResolvent_def (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    pencilResolvent B C lam = (quadPencil B C lam)⁻¹ := rfl

/-- The resolvent set $\rho(B, C)$ of a quadratic pencil, consisting of all $\lambda \in \mathbb{C}$
where $L(\lambda)$ is invertible. -/
def pencilResolventSet (B C : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {lam : ℂ | IsUnit (quadPencil B C lam)}

/-- Unfolding lemma for `pencilResolventSet`. -/
theorem pencilResolventSet_def (B C : Matrix (Fin n) (Fin n) ℂ) :
    pencilResolventSet B C = {lam : ℂ | IsUnit (quadPencil B C lam)} := rfl

/-- Membership characterization for `pencilResolventSet`. -/
@[simp, grind =]
theorem mem_pencilResolventSet_iff {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    lam ∈ pencilResolventSet B C ↔ IsUnit (quadPencil B C lam) := Iff.rfl

/-- The spectrum $\sigma(B, C) = \mathbb{C} \setminus \rho(B, C)$ of a quadratic pencil. -/
def pencilSpectrum (B C : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  (pencilResolventSet B C)ᶜ

/-- Unfolding lemma for `pencilSpectrum`. -/
theorem pencilSpectrum_def (B C : Matrix (Fin n) (Fin n) ℂ) :
    pencilSpectrum B C = (pencilResolventSet B C)ᶜ := rfl

/-- Membership characterization for `pencilSpectrum`. -/
@[simp, grind =]
theorem mem_pencilSpectrum_iff {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    lam ∈ pencilSpectrum B C ↔ ¬IsUnit (quadPencil B C lam) := Iff.rfl

/-- Complement of `pencilResolventSet` equals `pencilSpectrum`. -/
@[simp]
theorem compl_pencilResolventSet (B C : Matrix (Fin n) (Fin n) ℂ) :
    (pencilResolventSet B C)ᶜ = pencilSpectrum B C := rfl

/-- Complement of `pencilSpectrum` equals `pencilResolventSet`. -/
@[simp]
theorem compl_pencilSpectrum (B C : Matrix (Fin n) (Fin n) ℂ) :
    (pencilSpectrum B C)ᶜ = pencilResolventSet B C := compl_compl _

/-- Right inverse identity $L(\lambda) R_\lambda = \mathbf{1}$ on `pencilResolventSet B C`. -/
theorem quadPencil_mul_pencilResolvent {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hlam : lam ∈ pencilResolventSet B C) :
    quadPencil B C lam * pencilResolvent B C lam = 1 := by
  rw [pencilResolvent_def]
  exact Matrix.mul_nonsing_inv _ ((quadPencil B C lam).isUnit_iff_isUnit_det.mp hlam)

/-- Left inverse identity $R_\lambda L(\lambda) = \mathbf{1}$ on `pencilResolventSet B C`. -/
theorem pencilResolvent_mul_quadPencil {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hlam : lam ∈ pencilResolventSet B C) :
    pencilResolvent B C lam * quadPencil B C lam = 1 := by
  rw [pencilResolvent_def]
  exact Matrix.nonsing_inv_mul _ ((quadPencil B C lam).isUnit_iff_isUnit_det.mp hlam)

/-- A matrix $X \in \mathbb{C}^{n \times n}$ is a right solvent of $L(\lambda)$ if
$X^2 + B X + C = \mathbf{0}$. -/
def IsRightSolvent (B C X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X ^ 2 + B * X + C = 0

/-- Unfolding lemma for `IsRightSolvent`. -/
theorem isRightSolvent_def (B C X : Matrix (Fin n) (Fin n) ℂ) :
    IsRightSolvent B C X ↔ X ^ 2 + B * X + C = 0 := Iff.rfl

/-- A matrix $Y \in \mathbb{C}^{n \times n}$ is a left solvent of $L(\lambda)$ if
$Y^2 + Y B + C = \mathbf{0}$. -/
def IsLeftSolvent (B C Y : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Y ^ 2 + Y * B + C = 0

/-- Unfolding lemma for `IsLeftSolvent`. -/
theorem isLeftSolvent_def (B C Y : Matrix (Fin n) (Fin n) ℂ) :
    IsLeftSolvent B C Y ↔ Y ^ 2 + Y * B + C = 0 := Iff.rfl

/-- A factorization of the quadratic pencil $L(\lambda) = (\lambda \mathbf{1} - Y)
(\lambda \mathbf{1} - X)$. -/
def IsFactorization (B C Y X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ lam : ℂ, quadPencil B C lam = (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Y) *
    (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)

/-- Unfolding lemma for `IsFactorization`. -/
theorem isFactorization_def (B C Y X : Matrix (Fin n) (Fin n) ℂ) :
    IsFactorization B C Y X ↔ ∀ lam : ℂ, quadPencil B C lam =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Y) *
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) := Iff.rfl

/-- A pair of right solvents $X$ and $Z$ is complete if $X - Z$ is invertible. -/
def IsCompletePair (B C X Z : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsRightSolvent B C X ∧ IsRightSolvent B C Z ∧ IsUnit (X - Z)

/-- Unfolding lemma for `IsCompletePair`. -/
theorem isCompletePair_def (B C X Z : Matrix (Fin n) (Fin n) ℂ) :
    IsCompletePair B C X Z ↔ IsRightSolvent B C X ∧ IsRightSolvent B C Z ∧ IsUnit (X - Z) :=
  Iff.rfl

/-- Symmetry of `IsCompletePair`. -/
theorem IsCompletePair.symm {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (h : IsCompletePair B C X Z) : IsCompletePair B C Z X := by
  refine ⟨h.2.1, h.1, ?_⟩
  rw [← neg_sub X Z]
  exact h.2.2.neg

end PencilDefinitions

section FactorizationAndCompleteness

variable {n : ℕ}

private lemma linear_pencil_mul (Y X : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Y) *
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) =
      lam ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - lam • (X + Y) + Y * X := by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, one_mul, ← sq, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_add]
  abel

/-- Every factorization $L(\lambda) = (\lambda \mathbf{1} - Y)(\lambda \mathbf{1} - X)$ yields
a right solvent $X$ and a left solvent $Y$ with $X + Y = -B$ and $Y X = C$. -/
theorem isRightSolvent_and_isLeftSolvent_of_isFactorization
    {B C Y X : Matrix (Fin n) (Fin n) ℂ} (hfac : IsFactorization B C Y X) :
    IsRightSolvent B C X ∧ IsLeftSolvent B C Y ∧ X + Y = -B ∧ Y * X = C := by
  have h0 : C = Y * X := by
    have hz := hfac 0
    simpa [quadPencil_def] using hz
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) + B + Y * X = 1 - (X + Y) + Y * X := by
    have ho := hfac 1
    rw [quadPencil_def, linear_pencil_mul] at ho
    simpa [h0] using ho
  have hXY : X + Y = -B := by
    have h1' : -(X + Y) = B := by
      calc
        -(X + Y) = (1 - (X + Y) + Y * X) - 1 - Y * X := by abel
        _ = ((1 : Matrix (Fin n) (Fin n) ℂ) + B + Y * X) - 1 - Y * X := by rw [← h1]
        _ = B := by abel
    exact neg_eq_iff_eq_neg.mp h1'
  have hYX : Y * X = C := h0.symm
  have hY_eq : Y = -B - X := eq_sub_of_add_eq' hXY
  have hX_eq : X = -B - Y := eq_sub_of_add_eq hXY
  refine ⟨?_, ?_, hXY, hYX⟩
  · rw [isRightSolvent_def]
    calc
      X ^ 2 + B * X + C = X * X + B * X + Y * X := by rw [sq, hYX]
      _ = X * X + B * X + (-B - X) * X := by rw [hY_eq]
      _ = 0 := by noncomm_ring
  · rw [isLeftSolvent_def]
    calc
      Y ^ 2 + Y * B + C = Y * Y + Y * B + Y * X := by rw [sq, hYX]
      _ = Y * Y + Y * B + Y * (-B - Y) := by rw [hX_eq]
      _ = 0 := by noncomm_ring

/-- Spectrum of a factorized quadratic pencil:
$\sigma(B, C) = \sigma(X) \cup \sigma(Y)$ and $\rho(B, C) = \rho(X) \cap \rho(Y)$. -/
theorem pencilSpectrum_eq_union_of_isFactorization {B C Y X : Matrix (Fin n) (Fin n) ℂ}
    (hfac : IsFactorization B C Y X) :
    pencilSpectrum B C = spectrum ℂ X ∪ spectrum ℂ Y ∧
      pencilResolventSet B C = resolventSet ℂ X ∩ resolventSet ℂ Y := by
  have hrho : pencilResolventSet B C = resolventSet ℂ X ∩ resolventSet ℂ Y := by
    ext lam
    simp only [mem_pencilResolventSet_iff, hfac lam, Set.mem_inter_iff,
      spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, IsUnit.mul_iff]
    exact and_comm
  refine ⟨?_, hrho⟩
  ext lam
  rw [mem_pencilSpectrum_iff, ← mem_pencilResolventSet_iff, hrho, Set.mem_inter_iff, not_and_or,
    Set.mem_union]
  rfl

/-- Bézout factorization theorem: if $X$ is a right solvent of $L(\lambda)$, then
$L(\lambda) = (\lambda \mathbf{1} + X + B)(\lambda \mathbf{1} - X)$ and $Y = -X - B$ is a left
solvent. -/
theorem isFactorization_neg_add_of_isRightSolvent {B C X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsRightSolvent B C X) :
    IsFactorization B C (-X - B) X ∧ IsLeftSolvent B C (-X - B) := by
  rw [isRightSolvent_def] at hX
  have hC : C = -X ^ 2 - B * X := by
    calc
      C = (X ^ 2 + B * X + C) - X ^ 2 - B * X := by abel
      _ = 0 - X ^ 2 - B * X := by rw [hX]
      _ = -X ^ 2 - B * X := by abel
  have hfac : IsFactorization B C (-X - B) X := by
    intro lam
    rw [quadPencil_def, hC, linear_pencil_mul]
    have h1 : X + (-X - B) = -B := by abel
    have h2 : (-X - B) * X = -X ^ 2 - B * X := by
      rw [sub_mul, neg_mul, ← sq, sub_eq_add_neg]
    rw [h1, h2, smul_neg]
    abel
  exact ⟨hfac, (isRightSolvent_and_isLeftSolvent_of_isFactorization hfac).2.1⟩

/-- Difference identity for two right solvents: $(X^2 - Z^2) + B(X - Z) = \mathbf{0}$. -/
theorem sq_sub_sq_add_mul_sub_eq_zero_of_isRightSolvent {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsRightSolvent B C X) (hZ : IsRightSolvent B C Z) :
    (X ^ 2 - Z ^ 2) + B * (X - Z) = 0 := by
  rw [isRightSolvent_def] at hX hZ
  calc
    (X ^ 2 - Z ^ 2) + B * (X - Z) = (X ^ 2 + B * X + C) - (Z ^ 2 + B * Z + C) := by
      noncomm_ring
    _ = 0 - 0 := by rw [hX, hZ]
    _ = 0 := sub_zero 0

/-- Krein–Langer identity for right solvents: for $\lambda \in \rho(B, C) \cap \rho(X) \cap
\rho(Z)$,
$R_\lambda (X - Z) = (\lambda \mathbf{1} - X)^{-1} (X - Z) (\lambda \mathbf{1} - Z)^{-1} =
(\lambda \mathbf{1} - Z)^{-1} (X - Z) (\lambda \mathbf{1} - X)^{-1} =
(\lambda \mathbf{1} - X)^{-1} - (\lambda \mathbf{1} - Z)^{-1}$. -/
theorem pencilResolvent_mul_sub_eq_inv_sub_inv {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsRightSolvent B C X) (hZ : IsRightSolvent B C Z) {lam : ℂ}
    (hBC : lam ∈ pencilResolventSet B C)
    (hrX : lam ∈ resolventSet ℂ X) (hrZ : lam ∈ resolventSet ℂ Z) :
    pencilResolvent B C lam * (X - Z) =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z) *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ ∧
      pencilResolvent B C lam * (X - Z) =
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (X - Z) *
          (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ ∧
      pencilResolvent B C lam * (X - Z) =
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
          (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ := by
  have huX : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hrX)
  have huZ : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hrZ)
  have hfacX := (isFactorization_neg_add_of_isRightSolvent hX).1 lam
  have hdivX : quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ =
      lam • 1 + X + B := by
    rw [hfacX, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huX, Matrix.mul_one]
    abel
  have hdiff := sq_sub_sq_add_mul_sub_eq_zero_of_isRightSolvent hX hZ
  have hBsub : B * (X - Z) = Z ^ 2 - X ^ 2 := by
    calc
      B * (X - Z) = ((X ^ 2 - Z ^ 2) + B * (X - Z)) - (X ^ 2 - Z ^ 2) := by abel
      _ = 0 - (X ^ 2 - Z ^ 2) := by rw [hdiff]
      _ = Z ^ 2 - X ^ 2 := by abel
  have hkey : quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z) =
      (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) := by
    rw [hdivX]
    calc
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + X + B) * (X - Z)
          = lam • (X - Z) + X * (X - Z) + B * (X - Z) := by
            simp [add_mul, one_mul]
      _ = lam • (X - Z) + (X ^ 2 - X * Z) + (Z ^ 2 - X ^ 2) := by
            rw [hBsub, mul_sub, ← sq]
      _ = (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) := by
            simp [mul_sub, sub_mul, mul_one, sq]
            abel
  have h1 : pencilResolvent B C lam * (X - Z) =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z) *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ := by
    calc
      pencilResolvent B C lam * (X - Z)
          = pencilResolvent B C lam *
              ((X - Z) * ((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) *
                (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ huZ, Matrix.mul_one]
      _ = pencilResolvent B C lam *
            ((quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z)) *
              (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) := by
            rw [← Matrix.mul_assoc (X - Z), ← hkey]
      _ = (pencilResolvent B C lam * quadPencil B C lam) *
            (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z) *
            (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ * (X - Z) *
            (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ := by
            rw [pencilResolvent_mul_quadPencil hBC, Matrix.one_mul]
  have h3 : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (X - Z) *
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ := by
    have hsub : X - Z =
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) -
          (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) := by abel
    rw [hsub, Matrix.mul_sub, Matrix.nonsing_inv_mul _ huZ, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huX, Matrix.mul_one]
  have h2 : pencilResolvent B C lam * (X - Z) =
      (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (X - Z) *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ := by
    have hfacZ := (isFactorization_neg_add_of_isRightSolvent hZ).1 lam
    have hdivZ : quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ =
        lam • 1 + Z + B := by
      rw [hfacZ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huZ, Matrix.mul_one]
      abel
    have hBsub' : B * (Z - X) = X ^ 2 - Z ^ 2 := by
      calc
        B * (Z - X) = -(B * (X - Z)) := by rw [← Matrix.mul_neg, neg_sub]
        _ = -(Z ^ 2 - X ^ 2) := by rw [hBsub]
        _ = X ^ 2 - Z ^ 2 := by abel
    have hkeyZ : quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X) =
        (Z - X) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) := by
      rw [hdivZ]
      calc
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + Z + B) * (Z - X)
            = lam • (Z - X) + Z * (Z - X) + B * (Z - X) := by
              simp [add_mul, one_mul]
        _ = lam • (Z - X) + (Z ^ 2 - Z * X) + (X ^ 2 - Z ^ 2) := by
              rw [hBsub', mul_sub, ← sq]
        _ = (Z - X) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) := by
              simp [mul_sub, sub_mul, mul_one, sq]
              abel
    have h1_sym : pencilResolvent B C lam * (Z - X) =
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X) *
          (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ := by
      calc
        pencilResolvent B C lam * (Z - X)
            = pencilResolvent B C lam *
                ((Z - X) * ((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) *
                  (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹)) := by
              rw [Matrix.mul_nonsing_inv _ huX, Matrix.mul_one]
        _ = pencilResolvent B C lam *
              ((quadPencil B C lam * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X)) *
                (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹) := by
              rw [← Matrix.mul_assoc (Z - X), ← hkeyZ]
        _ = (pencilResolvent B C lam * quadPencil B C lam) *
              (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X) *
              (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X) *
              (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ := by
              rw [pencilResolvent_mul_quadPencil hBC, Matrix.one_mul]
    have hneg := congrArg Neg.neg h1_sym
    have hlhs : -(pencilResolvent B C lam * (Z - X)) = pencilResolvent B C lam * (X - Z) := by
      rw [← Matrix.mul_neg, neg_sub]
    have hrhs : -((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (Z - X) *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹) =
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ * (X - Z) *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ := by
      rw [← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
    exact hlhs.symm.trans (hneg.trans hrhs)
  exact ⟨h1, h2, h2.trans h3⟩

/-- Perov's factorization and partial-fraction resolvent decomposition for a complete pair of right
solvents $(X, Z)$:
1. $L(\lambda) = (X - Z)(\lambda \mathbf{1} - X)(X - Z)^{-1}(\lambda \mathbf{1} - Z)$,
2. $L(\lambda) = (\lambda \mathbf{1} - Y)(\lambda \mathbf{1} - Z)$ with
   $Y = (X - Z) X (X - Z)^{-1}$,
3. $\rho(B, C) = \rho(X) \cap \rho(Z)$ and $\sigma(B, C) = \sigma(X) \cup \sigma(Z)$,
4. $R_\lambda = ((\lambda \mathbf{1} - X)^{-1} - (\lambda \mathbf{1} - Z)^{-1})(X - Z)^{-1}$
   for all $\lambda \in \rho(B, C)$. -/
theorem perov_factorization_and_resolvent {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hXZ : IsCompletePair B C X Z) :
    (∀ lam : ℂ, quadPencil B C lam =
      (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) * (X - Z)⁻¹ *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)) ∧
    IsFactorization B C ((X - Z) * X * (X - Z)⁻¹) Z ∧
    pencilSpectrum B C = spectrum ℂ X ∪ spectrum ℂ Z ∧
    pencilResolventSet B C = resolventSet ℂ X ∩ resolventSet ℂ Z ∧
    (∀ lam ∈ pencilResolventSet B C, pencilResolvent B C lam =
      ((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) * (X - Z)⁻¹) := by
  have huXZ : IsUnit (X - Z).det := (X - Z).isUnit_iff_isUnit_det.mp hXZ.2.2
  have hdiff := sq_sub_sq_add_mul_sub_eq_zero_of_isRightSolvent hXZ.1 hXZ.2.1
  have hB : B = (Z ^ 2 - X ^ 2) * (X - Z)⁻¹ := by
    have hBmul : B * (X - Z) = Z ^ 2 - X ^ 2 := by
      calc
        B * (X - Z) = ((X ^ 2 - Z ^ 2) + B * (X - Z)) - (X ^ 2 - Z ^ 2) := by abel
        _ = 0 - (X ^ 2 - Z ^ 2) := by rw [hdiff]
        _ = Z ^ 2 - X ^ 2 := by abel
    calc
      B = B * ((X - Z) * (X - Z)⁻¹) := by rw [Matrix.mul_nonsing_inv _ huXZ, Matrix.mul_one]
      _ = (B * (X - Z)) * (X - Z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Z ^ 2 - X ^ 2) * (X - Z)⁻¹ := by rw [hBmul]
  have hZ := hXZ.2.1
  rw [isRightSolvent_def] at hZ
  have hC : C = -Z ^ 2 - B * Z := by
    calc
      C = (Z ^ 2 + B * Z + C) - Z ^ 2 - B * Z := by abel
      _ = 0 - Z ^ 2 - B * Z := by rw [hZ]
      _ = -Z ^ 2 - B * Z := by abel
  have hconj_fn : ∀ lam : ℂ,
      (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) * (X - Z)⁻¹ =
        lam • (1 : Matrix (Fin n) (Fin n) ℂ) - (X - Z) * X * (X - Z)⁻¹ := by
    intro lam
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one,
      smul_mul_assoc, Matrix.mul_nonsing_inv _ huXZ]
  have hfac_prod : ∀ lam : ℂ, quadPencil B C lam =
      (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) * (X - Z)⁻¹ *
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) := by
    intro lam
    rw [hconj_fn lam, linear_pencil_mul, quadPencil_def]
    have hsum : Z + (X - Z) * X * (X - Z)⁻¹ = -B := by
      rw [hB]
      calc
        Z + (X - Z) * X * (X - Z)⁻¹
            = Z * ((X - Z) * (X - Z)⁻¹) + (X - Z) * X * (X - Z)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ huXZ, Matrix.mul_one]
        _ = (Z * (X - Z) + (X - Z) * X) * (X - Z)⁻¹ := by
              rw [← Matrix.mul_assoc Z, ← Matrix.add_mul]
        _ = (X ^ 2 - Z ^ 2) * (X - Z)⁻¹ := by
              congr 1; simp [mul_sub, sub_mul, sq]
        _ = -((Z ^ 2 - X ^ 2) * (X - Z)⁻¹) := by
              rw [← Matrix.neg_mul, neg_sub]
    have hprod : (X - Z) * X * (X - Z)⁻¹ * Z = C := by
      rw [hC, hB]
      have hZ2 : Z ^ 2 = Z * ((X - Z) * (X - Z)⁻¹) * Z := by
        rw [Matrix.mul_nonsing_inv _ huXZ, Matrix.mul_one, sq]
      calc
        (X - Z) * X * (X - Z)⁻¹ * Z
            = ((X - Z) * X + Z * (X - Z) + (Z ^ 2 - X ^ 2) -
                Z * (X - Z) - (Z ^ 2 - X ^ 2)) * (X - Z)⁻¹ * Z := by
              congr 2; abel
        _ = (0 - Z * (X - Z) - (Z ^ 2 - X ^ 2)) * (X - Z)⁻¹ * Z := by
              have hzero : (X - Z) * X + Z * (X - Z) + (Z ^ 2 - X ^ 2) = 0 := by
                simp only [sq]; noncomm_ring
              rw [hzero]
        _ = -(Z * ((X - Z) * (X - Z)⁻¹) * Z) - (Z ^ 2 - X ^ 2) * (X - Z)⁻¹ * Z := by
              simp only [zero_sub, sub_mul, neg_mul, Matrix.mul_assoc]
        _ = -Z ^ 2 - (Z ^ 2 - X ^ 2) * (X - Z)⁻¹ * Z := by rw [← hZ2]
    rw [hsum, hprod, smul_neg, sub_neg_eq_add]
  have hfac : IsFactorization B C ((X - Z) * X * (X - Z)⁻¹) Z := by
    intro lam
    rw [hfac_prod lam, hconj_fn lam]
  have hspec_Y := pencilSpectrum_eq_union_of_isFactorization hfac
  have hsim_res : resolventSet ℂ ((X - Z) * X * (X - Z)⁻¹) = resolventSet ℂ X := by
    ext lam
    simp only [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det]
    have hconj_lam : lam • (1 : Matrix (Fin n) (Fin n) ℂ) - (X - Z) * X * (X - Z)⁻¹ =
        (X - Z) * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) * (X - Z)⁻¹ :=
      (hconj_fn lam).symm
    rw [hconj_lam, Matrix.det_mul, Matrix.det_mul, mul_comm _ (lam • 1 - X).det, mul_assoc,
      ← Matrix.det_mul, Matrix.mul_nonsing_inv _ huXZ, Matrix.det_one, mul_one]
  have hsim_spec : spectrum ℂ ((X - Z) * X * (X - Z)⁻¹) = spectrum ℂ X := by
    ext lam
    rw [spectrum.mem_iff, ← spectrum.mem_resolventSet_iff, hsim_res]
    rfl
  have hspec : pencilSpectrum B C = spectrum ℂ X ∪ spectrum ℂ Z := by
    rw [hspec_Y.1, hsim_spec, Set.union_comm]
  have hres : pencilResolventSet B C = resolventSet ℂ X ∩ resolventSet ℂ Z := by
    rw [hspec_Y.2, hsim_res, Set.inter_comm]
  refine ⟨hfac_prod, hfac, hspec, hres, fun lam hlam ↦ ?_⟩
  have hlam' : lam ∈ resolventSet ℂ X ∧ lam ∈ resolventSet ℂ Z := by
    rwa [← Set.mem_inter_iff, ← hres]
  have hKL := (pencilResolvent_mul_sub_eq_inv_sub_inv hXZ.1 hXZ.2.1 hlam hlam'.1 hlam'.2).2.2
  calc
    pencilResolvent B C lam
        = pencilResolvent B C lam * ((X - Z) * (X - Z)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ huXZ, Matrix.mul_one]
    _ = (pencilResolvent B C lam * (X - Z)) * (X - Z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = ((lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
          (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) * (X - Z)⁻¹ := by rw [hKL]

/-- Corollary on the resolvent set and spectrum of a pencil with a complete pair. -/
theorem pencilSpectrum_eq_union_of_isCompletePair {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hXZ : IsCompletePair B C X Z) :
    pencilSpectrum B C = spectrum ℂ X ∪ spectrum ℂ Z ∧
      pencilResolventSet B C = resolventSet ℂ X ∩ resolventSet ℂ Z :=
  ⟨(perov_factorization_and_resolvent hXZ).2.2.1,
    (perov_factorization_and_resolvent hXZ).2.2.2.1⟩

private lemma resolvent_eq_on_ker_sub {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsRightSolvent B C X) (hZ : IsRightSolvent B C Z)
    {x : Fin n → ℂ} (hx : Matrix.mulVec (X - Z) x = 0)
    {lam : ℂ} (hrX : lam ∈ resolventSet ℂ X) (hrZ : lam ∈ resolventSet ℂ Z) :
    Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ x =
      Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ x := by
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (X - Z).mulVecLin
  have hWX : ∀ y ∈ W, Matrix.mulVec X y ∈ W := by
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at hy ⊢
    have hdiff := sq_sub_sq_add_mul_sub_eq_zero_of_isRightSolvent hX hZ
    have hmul := congrArg (fun M ↦ Matrix.mulVec M y) hdiff
    have hsub0 : Matrix.mulVec (X - Z) y = 0 := by rw [Matrix.sub_mulVec, hy, sub_self]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, hsub0,
      Matrix.mulVec_zero, add_zero, Matrix.zero_mulVec] at hmul
    calc
      Matrix.mulVec X (Matrix.mulVec X y) = Matrix.mulVec Z (Matrix.mulVec Z y) :=
        sub_eq_zero.mp hmul
      _ = Matrix.mulVec Z (Matrix.mulVec X y) := by rw [hy]
  let T : W →ₗ[ℂ] W := LinearMap.restrict (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X).mulVecLin
    fun y hy ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact W.sub_mem (W.smul_mem lam hy) (hWX y hy)
  have huX : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) := by
    simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hrX
  have hT_inj : Function.Injective T := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h ↦ Subtype.ext <|
    Matrix.mulVec_injective_iff_isUnit.mpr huX (Subtype.ext_iff.mp h)
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  have hxW : x ∈ W := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hx
  obtain ⟨⟨y, hyW⟩, hy_eq⟩ := hT_surj ⟨x, hxW⟩
  have hyX : Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X) y = x :=
    Subtype.ext_iff.mp hy_eq
  have hy_ker : Matrix.mulVec (X - Z) y = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyW; exact hyW
  have hyXZ : Matrix.mulVec X y = Matrix.mulVec Z y :=
    sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at hy_ker)
  have hyZ : Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z) y = x := by
    rwa [Matrix.sub_mulVec, ← hyXZ, ← Matrix.sub_mulVec]
  have huX_det : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp huX
  have huZ_det : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (by
      simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hrZ)
  have hinvX : Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ x = y := by
    rw [← hyX, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huX_det, Matrix.one_mulVec]
  have hinvZ : Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ x = y := by
    rw [← hyZ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huZ_det, Matrix.one_mulVec]
  exact hinvX.trans hinvZ.symm

private lemma matrix_ringInverse_eq_nonsing_inv (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) :
    Ring.inverse A = A⁻¹ := by
  obtain ⟨u, rfl⟩ := hA
  rw [Ring.inverse_unit]
  exact (Matrix.inv_eq_right_inv u.mul_inv).symm

private lemma isUnit_smul_one_sub_of_norm_lt {M : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hlam : ‖M‖ < ‖lam‖) :
    IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
  have hlam_pos : 0 < ‖lam‖ := (norm_nonneg M).trans_lt hlam
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hnorm_lt : ‖lam⁻¹ • M‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ hlam_pos).mpr hlam
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm_lt
  have hfac : lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M =
      lam • (u : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hu, smul_sub, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  rw [hfac]
  exact ⟨{ val := lam • (u : Matrix (Fin n) (Fin n) ℂ)
           inv := lam⁻¹ • ((u⁻¹ : Units (Matrix (Fin n) (Fin n) ℂ)) :
             Matrix (Fin n) (Fin n) ℂ)
           val_inv := by
             rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam_ne, one_smul, Units.mul_inv u]
           inv_val := by
             rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam_ne, one_smul, Units.inv_mul u] }, rfl⟩

private lemma isOpen_resolventSet_matrix (M : Matrix (Fin n) (Fin n) ℂ) :
    IsOpen (resolventSet ℂ M) := by
  have hcont : Continuous (fun lam : ℂ ↦ (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det) := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (continuous_id.mul continuous_const).sub continuous_const
  simpa [resolventSet, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] using isOpen_ne.preimage hcont

private lemma differentiableOn_matrix_resolvent (M : Matrix (Fin n) (Fin n) ℂ) :
    DifferentiableOn ℂ (fun lam : ℂ ↦ (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M)⁻¹)
      (resolventSet ℂ M) := by
  intro lam hlam
  have hu : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
    simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hlam
  let f : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ z • (1 : Matrix (Fin n) (Fin n) ℂ) - M
  have hf : DifferentiableAt ℂ f lam :=
    ((differentiableAt_id (𝕜 := ℂ)).smul_const (1 : Matrix (Fin n) (Fin n) ℂ)).sub_const M
  have hinv : DifferentiableAt ℂ (Ring.inverse : Matrix (Fin n) (Fin n) ℂ → _) (f lam) :=
    differentiableAt_inverse hu
  refine (hinv.comp lam hf).differentiableWithinAt.congr (fun z hz ↦ ?_) ?_
  · have huz : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
      simpa [Algebra.algebraMap_eq_smul_one] using spectrum.mem_resolventSet_iff.mp hz
    exact (matrix_ringInverse_eq_nonsing_inv _ huz).symm
  · exact (matrix_ringInverse_eq_nonsing_inv _ hu).symm

private lemma tendsto_matrix_resolvent_cocompact [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun lam : ℂ ↦ (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M)⁻¹)
      (cocompact ℂ) (𝓝 (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub_tend : Tendsto (fun lam : ℂ ↦ ‖lam‖ - ‖M‖) (cocompact ℂ) atTop := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right (cocompact ℂ) (-‖M‖) tendsto_norm_cocompact_atTop
  have hnorm_tend : Tendsto (fun lam : ℂ ↦ (‖lam‖ - ‖M‖)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_tend
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖M‖] with lam hlam
  have hu : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) :=
    isUnit_smul_one_sub_of_norm_lt hlam
  have hudet : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  set R := (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M)⁻¹
  have hmul : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) * R = 1 :=
    Matrix.mul_nonsing_inv _ hudet
  have hsmul : lam • R = 1 + M * R := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hnorm_le : ‖lam‖ * ‖R‖ ≤ 1 + ‖M‖ * ‖R‖ := by
    rw [← norm_smul, hsmul]
    exact (norm_add_le _ _).trans (add_le_add norm_one.le (norm_mul_le _ _))
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hlam)]
  linarith

/-- Completeness criterion via Liouville's theorem: if two right solvents $X$ and $Z$ have disjoint
spectra ($\sigma(X) \cap \sigma(Z) = \varnothing$), then $(X, Z)$ is a complete pair. -/
theorem isCompletePair_of_disjoint_spectrum {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsRightSolvent B C X) (hZ : IsRightSolvent B C Z)
    (hdisj : Disjoint (spectrum ℂ X) (spectrum ℂ Z)) :
    IsCompletePair B C X Z := by
  classical
  refine ⟨hX, hZ, Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun x y _ ↦ Subsingleton.elim x y
  have : NeZero n := ⟨hn.ne'⟩
  have hker : LinearMap.ker (X - Z).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change Matrix.mulVec (X - Z) x = 0 at hx
    let h : ℂ → (Fin n → ℂ) := fun lam ↦
      if lam ∈ resolventSet ℂ X then
        Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ x
      else
        Matrix.mulVec (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹ x
    let mulVecLM : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun A ↦ Matrix.mulVec A x
        map_add' := fun A B ↦ Matrix.add_mulVec A B x
        map_smul' := fun c A ↦ Matrix.smul_mulVec c A x }
    let mulVecCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
      mulVecLM.toContinuousLinearMap
    have h_eq_X : Set.EqOn h (fun lam ↦ mulVecCLM ((lam • 1 - X)⁻¹)) (resolventSet ℂ X) := by
      intro lam hlam
      dsimp only [h, mulVecCLM, mulVecLM]
      split_ifs
      rfl
    have h_eq_Z : Set.EqOn h (fun lam ↦ mulVecCLM ((lam • 1 - Z)⁻¹)) (resolventSet ℂ Z) := by
      intro lam hlam
      dsimp only [h, mulVecCLM, mulVecLM]
      split_ifs with hlamX
      · exact resolvent_eq_on_ker_sub hX hZ hx hlamX hlam
      · rfl
    have hdiff_X : DifferentiableOn ℂ h (resolventSet ℂ X) :=
      (mulVecCLM.differentiable.comp_differentiableOn
        (differentiableOn_matrix_resolvent X)).congr h_eq_X
    have hdiff_Z : DifferentiableOn ℂ h (resolventSet ℂ Z) :=
      (mulVecCLM.differentiable.comp_differentiableOn
        (differentiableOn_matrix_resolvent Z)).congr h_eq_Z
    have huniv : resolventSet ℂ X ∪ resolventSet ℂ Z = Set.univ := by
      ext lam
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      exact Set.disjoint_left.mp hdisj hnot.1 hnot.2
    have hdiff : Differentiable ℂ h := by
      rw [← differentiableOn_univ, ← huniv]
      exact hdiff_X.union_of_isOpen hdiff_Z
        (isOpen_resolventSet_matrix X) (isOpen_resolventSet_matrix Z)
    have htendX : Tendsto (fun lam : ℂ ↦ mulVecCLM ((lam • 1 - X)⁻¹)) (cocompact ℂ) (𝓝 0) := by
      change Tendsto (⇑mulVecCLM ∘ fun lam : ℂ ↦ (lam • 1 - X)⁻¹) (cocompact ℂ) (𝓝 0)
      simpa only [map_zero] using
        mulVecCLM.continuous.continuousAt.tendsto.comp (tendsto_matrix_resolvent_cocompact X)
    have htendZ : Tendsto (fun lam : ℂ ↦ mulVecCLM ((lam • 1 - Z)⁻¹)) (cocompact ℂ) (𝓝 0) := by
      change Tendsto (⇑mulVecCLM ∘ fun lam : ℂ ↦ (lam • 1 - Z)⁻¹) (cocompact ℂ) (𝓝 0)
      simpa only [map_zero] using
        mulVecCLM.continuous.continuousAt.tendsto.comp (tendsto_matrix_resolvent_cocompact Z)
    have htend : Tendsto h (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun lam ↦ ?_)
        (by simpa only [norm_zero, max_self] using htendX.norm.max htendZ.norm)
      dsimp only [h]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hzero : ∀ lam : ℂ, h lam = 0 := fun lam ↦
      hdiff.apply_eq_of_tendsto_cocompact lam htend
    let lam₀ : ℂ := ((‖X‖ + 1 : ℝ) : ℂ)
    have hnorm_lam₀ : ‖X‖ < ‖lam₀‖ := by
      have hnonneg : 0 ≤ ‖X‖ + 1 := add_nonneg (norm_nonneg X) zero_le_one
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      exact lt_add_one ‖X‖
    have hu_lam₀ : IsUnit (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X) :=
      isUnit_smul_one_sub_of_norm_lt hnorm_lam₀
    have hmem_lam₀ : lam₀ ∈ resolventSet ℂ X := by
      simpa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hu_lam₀
    have hudet_lam₀ : IsUnit (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu_lam₀
    have hinv_zero : Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ x = 0 := by
      simpa [h, hmem_lam₀] using hzero lam₀
    calc
      x = Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X)
            (Matrix.mulVec (lam₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet_lam₀, Matrix.one_mulVec]
      _ = 0 := by rw [hinv_zero, Matrix.mulVec_zero]
  exact (LinearMap.ker_eq_bot).mp hker

end FactorizationAndCompleteness

section CompanionMatrix

variable {n : ℕ}

/-- The $2n \times 2n$ block companion matrix
$\mathcal{C}_1 = \begin{pmatrix} \mathbf{0} & \mathbf{1} \\ -C & -B \end{pmatrix}$
of the quadratic pencil $L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$. -/
def companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 1 (-C) (-B)

/-- Unfolding lemma for `companionMatrix`. -/
theorem companionMatrix_def (B C : Matrix (Fin n) (Fin n) ℂ) :
    companionMatrix B C = Matrix.fromBlocks 0 1 (-C) (-B) := rfl

@[simp]
theorem companionMatrix_toBlocks₁₁ (B C : Matrix (Fin n) (Fin n) ℂ) :
    (companionMatrix B C).toBlocks₁₁ = 0 := by
  rw [companionMatrix_def, Matrix.toBlocks_fromBlocks₁₁]

@[simp]
theorem companionMatrix_toBlocks₁₂ (B C : Matrix (Fin n) (Fin n) ℂ) :
    (companionMatrix B C).toBlocks₁₂ = 1 := by
  rw [companionMatrix_def, Matrix.toBlocks_fromBlocks₁₂]

@[simp]
theorem companionMatrix_toBlocks₂₁ (B C : Matrix (Fin n) (Fin n) ℂ) :
    (companionMatrix B C).toBlocks₂₁ = -C := by
  rw [companionMatrix_def, Matrix.toBlocks_fromBlocks₂₁]

@[simp]
theorem companionMatrix_toBlocks₂₂ (B C : Matrix (Fin n) (Fin n) ℂ) :
    (companionMatrix B C).toBlocks₂₂ = -B := by
  rw [companionMatrix_def, Matrix.toBlocks_fromBlocks₂₂]

private lemma smul_one_sub_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C =
      Matrix.fromBlocks (lam • 1) (-1) C (lam • 1 + B) := by
  rw [companionMatrix_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [sub_neg_eq_add]

private lemma det_smul_one_sub_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C).det =
      (quadPencil B C lam).det := by
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 0 (lam • 1) 1
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 0 (lam • 1) 1
  let Q₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 1 0 1
  let Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 (-1) 1
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Q₁ * Q₂ * Q₁
  have hP : P.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hR : R.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hQ₁ : Q₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hQ₂ : Q₂.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hQ : Q.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hQ₁, hQ₂, one_mul, one_mul]
  have hQ_eq : Q = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 (-1) 0 := by
    simp only [Q, Q₁, Q₂, Matrix.fromBlocks_multiply]
    simp
  have hmul :
      P * (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C) *
        R * Q = Matrix.fromBlocks 1 0 (-B) (quadPencil B C lam) := by
    rw [smul_one_sub_companionMatrix, hQ_eq, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · ext i j
      simp [quadPencil_def, sq]
      ring
  have hdet_mul := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hP, hQ, one_mul, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet_mul
  exact hdet_mul

/-- The resolvent set of the companion matrix $\mathcal{C}_1$ coincides with $\rho(B, C)$. -/
theorem resolventSet_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) :
    resolventSet ℂ (companionMatrix B C) = pencilResolventSet B C := by
  ext lam
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, det_smul_one_sub_companionMatrix,
    ← Matrix.isUnit_iff_isUnit_det, mem_pencilResolventSet_iff]

/-- The spectrum of the companion matrix $\mathcal{C}_1$ coincides with $\sigma(B, C)$. -/
theorem spectrum_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) :
    spectrum ℂ (companionMatrix B C) = pencilSpectrum B C := by
  ext lam
  rw [spectrum.mem_iff, ← spectrum.mem_resolventSet_iff, resolventSet_companionMatrix]
  rfl

/-- Explicit block formula for the resolvent of the companion matrix $\mathcal{C}_1$: for every
$\lambda \notin \sigma(B, C)$,
$(\lambda \mathbf{1} - \mathcal{C}_1)^{-1} =
\begin{pmatrix} R_\lambda & \mathbf{0} \\ \mathbf{0} & R_\lambda \end{pmatrix}
\begin{pmatrix} \lambda \mathbf{1} + B & \mathbf{1} \\ -C & \lambda \mathbf{1} \end{pmatrix} =
\begin{pmatrix} R_\lambda(\lambda \mathbf{1} + B) & R_\lambda \\
-R_\lambda C & \lambda R_\lambda \end{pmatrix}$. -/
theorem resolvent_companionMatrix_eq {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hlam : lam ∉ pencilSpectrum B C) :
    (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C)⁻¹ =
      Matrix.fromBlocks (pencilResolvent B C lam) 0 0 (pencilResolvent B C lam) *
        Matrix.fromBlocks (lam • 1 + B) 1 (-C) (lam • 1) ∧
    (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C)⁻¹ =
      Matrix.fromBlocks
        (pencilResolvent B C lam * (lam • 1 + B))
        (pencilResolvent B C lam)
        (-(pencilResolvent B C lam * C))
        (lam • pencilResolvent B C lam) := by
  have hrho : lam ∈ pencilResolventSet B C := by
    rwa [← compl_pencilSpectrum, Set.mem_compl_iff]
  have hL1 : (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + B) * (lam • 1) + C =
      quadPencil B C lam := by
    ext i j
    simp [quadPencil_def, sq]
    ring
  have hL2 : C + lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + B) =
      quadPencil B C lam := by
    ext i j
    simp [quadPencil_def, sq]
    ring
  have hmul :
      Matrix.fromBlocks
          (pencilResolvent B C lam * (lam • 1 + B))
          (pencilResolvent B C lam)
          (-(pencilResolvent B C lam * C))
          (lam • pencilResolvent B C lam) *
        (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - companionMatrix B C) = 1 := by
    rw [smul_one_sub_companionMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc
        pencilResolvent B C lam * (lam • 1 + B) * (lam • 1) + pencilResolvent B C lam * C
            = pencilResolvent B C lam * ((lam • 1 + B) * (lam • 1) + C) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_add]
        _ = pencilResolvent B C lam * quadPencil B C lam := by rw [hL1]
        _ = 1 := pencilResolvent_mul_quadPencil hrho
    · simp [Matrix.mul_add]
    · simp [add_comm]
    · calc
        -(pencilResolvent B C lam * C) * (-1) + (lam • pencilResolvent B C lam) * (lam • 1 + B)
            = pencilResolvent B C lam * (C + lam • (lam • 1 + B)) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one, smul_mul_assoc,
                ← mul_smul_comm, ← Matrix.mul_add]
        _ = pencilResolvent B C lam * quadPencil B C lam := by rw [hL2]
        _ = 1 := pencilResolvent_mul_quadPencil hrho
  have hinv := Matrix.inv_eq_left_inv hmul
  refine ⟨?_, hinv⟩
  rw [hinv, Matrix.fromBlocks_multiply]
  simp

/-- Corner block identity for the resolvent of the companion matrix $\mathcal{C}_1$:
for all $\lambda \notin \sigma(B, C)$,
$(\lambda^2 \mathbf{1} + \lambda B + C)^{-1} =
\begin{pmatrix} \mathbf{1} & \mathbf{0} \end{pmatrix}
(\lambda \mathbf{1} - \mathcal{C}_1)^{-1}
\begin{pmatrix} \mathbf{0} \\ \mathbf{1} \end{pmatrix}$. -/
theorem pencilResolvent_eq_corner_resolvent_companionMatrix
    {B C : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} (hlam : lam ∉ pencilSpectrum B C) :
    pencilResolvent B C lam =
      ((lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
        companionMatrix B C)⁻¹).toBlocks₁₂ := by
  rw [(resolvent_companionMatrix_eq hlam).2, Matrix.toBlocks_fromBlocks₁₂]

end CompanionMatrix

section SharedSubspaceAndJordanDefinitions

/-- The linear span $\mathrm{span}\,\mathcal{A}$ of the columns of a matrix
$\mathcal{A} \in \mathbb{C}^{m \times k}$. -/
def colSpan {m k : Type*} (M : Matrix m k ℂ) : Submodule ℂ (m → ℂ) :=
  Submodule.span ℂ (Set.range fun j : k ↦ fun i : m ↦ M i j)

/-- Unfolding lemma for `colSpan`. -/
theorem colSpan_def {m k : Type*} (M : Matrix m k ℂ) :
    colSpan M = Submodule.span ℂ (Set.range fun j : k ↦ fun i : m ↦ M i j) := rfl

/-- Membership in `colSpan M` is equivalent to lying in the image of `Matrix.mulVec M`. -/
theorem mem_colSpan_iff {m k : Type*} [Fintype k] (M : Matrix m k ℂ) (x : m → ℂ) :
    x ∈ colSpan M ↔ ∃ c : k → ℂ, Matrix.mulVec M c = x := by
  rw [colSpan_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, funext fun i ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨c, funext fun i ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A sequence of vectors $h_0, \dots, h_k \in \mathbb{C}^m$ ($h_0 \neq 0$) is a Jordan chain
of length $k + 1$ for $\mathcal{A} \in \mathbb{C}^{m \times m}$ corresponding to
$\lambda_0 \in \mathbb{C}$ if $\mathcal{A} h_0 = \lambda_0 h_0$ and
$\mathcal{A} h_i = \lambda_0 h_i + h_{i-1}$ for all $1 \le i \le k$. -/
def IsMatrixJordanChain {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (lam₀ : ℂ) {k : ℕ} (h : Fin (k + 1) → (m → ℂ)) : Prop :=
  h ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 ∧
    Matrix.mulVec A (h ⟨0, Nat.zero_lt_succ k⟩) = lam₀ • h ⟨0, Nat.zero_lt_succ k⟩ ∧
    ∀ i : ℕ, (hi : i < k) →
      Matrix.mulVec A (h ⟨i + 1, Nat.succ_lt_succ hi⟩) =
        lam₀ • h ⟨i + 1, Nat.succ_lt_succ hi⟩ + h ⟨i, Nat.lt_succ_of_lt hi⟩

/-- Unfolding lemma for `IsMatrixJordanChain`. -/
theorem isMatrixJordanChain_def {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (lam₀ : ℂ) {k : ℕ} (h : Fin (k + 1) → (m → ℂ)) :
    IsMatrixJordanChain A lam₀ h ↔
      h ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 ∧
        Matrix.mulVec A (h ⟨0, Nat.zero_lt_succ k⟩) = lam₀ • h ⟨0, Nat.zero_lt_succ k⟩ ∧
        ∀ i : ℕ, (hi : i < k) →
          Matrix.mulVec A (h ⟨i + 1, Nat.succ_lt_succ hi⟩) =
            lam₀ • h ⟨i + 1, Nat.succ_lt_succ hi⟩ + h ⟨i, Nat.lt_succ_of_lt hi⟩ :=
  Iff.rfl

/-- A Jordan chain $h_0, \dots, h_k$ for $\mathcal{A}$ corresponding to $\lambda_0$ is maximal
if it cannot be extended to a Jordan chain $h'_0, \dots, h'_{k+1}$ of length $k + 2$ with
$h'_i = h_i$ for $0 \le i \le k$. -/
def IsMaximalMatrixJordanChain {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (lam₀ : ℂ) {k : ℕ} (h : Fin (k + 1) → (m → ℂ)) : Prop :=
  IsMatrixJordanChain A lam₀ h ∧
    ¬∃ h' : Fin (k + 2) → (m → ℂ), IsMatrixJordanChain A lam₀ h' ∧
      ∀ i : Fin (k + 1), h' ⟨i, Nat.lt_succ_of_lt i.isLt⟩ = h i

/-- Unfolding lemma for `IsMaximalMatrixJordanChain`. -/
theorem isMaximalMatrixJordanChain_def {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (lam₀ : ℂ) {k : ℕ} (h : Fin (k + 1) → (m → ℂ)) :
    IsMaximalMatrixJordanChain A lam₀ h ↔
      IsMatrixJordanChain A lam₀ h ∧
        ¬∃ h' : Fin (k + 2) → (m → ℂ), IsMatrixJordanChain A lam₀ h' ∧
          ∀ i : Fin (k + 1), h' ⟨i, Nat.lt_succ_of_lt i.isLt⟩ = h i :=
  Iff.rfl

/-- A sequence of vectors $x_0, \dots, x_k \in \mathbb{C}^n$ ($x_0 \neq 0$) is a Jordan chain
of length $k + 1$ for the quadratic pencil $L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$
corresponding to $\lambda_0 \in \mathbb{C}$ if
$L(\lambda_0) x_i + (2 \lambda_0 \mathbf{1} + B) x_{i-1} + x_{i-2} = 0$ for $0 \le i \le k$
(with $x_{-1} = x_{-2} = 0$). -/
def IsPencilJordanChain {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ) {k : ℕ}
    (x : Fin (k + 1) → (Fin n → ℂ)) : Prop :=
  x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 ∧
    ∀ i : ℕ, (hi : i < k + 1) →
      Matrix.mulVec (quadPencil B C lam₀) (x ⟨i, hi⟩) +
        (if _ : 0 < i then
           Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B)
             (x ⟨i - 1, by omega⟩)
         else 0) +
        (if _ : 1 < i then x ⟨i - 2, by omega⟩ else 0) = 0

/-- Unfolding lemma for `IsPencilJordanChain`. -/
theorem isPencilJordanChain_def {n : ℕ} (B C : Matrix (Fin n) (Fin n) ℂ) (lam₀ : ℂ) {k : ℕ}
    (x : Fin (k + 1) → (Fin n → ℂ)) :
    IsPencilJordanChain B C lam₀ x ↔
      x ⟨0, Nat.zero_lt_succ k⟩ ≠ 0 ∧
        ∀ i : ℕ, (hi : i < k + 1) →
          Matrix.mulVec (quadPencil B C lam₀) (x ⟨i, hi⟩) +
            (if _ : 0 < i then
               Matrix.mulVec ((2 * lam₀) • (1 : Matrix (Fin n) (Fin n) ℂ) + B)
                 (x ⟨i - 1, by omega⟩)
             else 0) +
            (if _ : 1 < i then x ⟨i - 2, by omega⟩ else 0) = 0 :=
  Iff.rfl

end SharedSubspaceAndJordanDefinitions

end Papers.arxiv_2405_07210
