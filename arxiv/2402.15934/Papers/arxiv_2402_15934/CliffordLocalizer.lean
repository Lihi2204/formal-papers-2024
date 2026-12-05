module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Clifford Representations, the Spectral Localizer, and the Clifford Spectrum

This module establishes the finite-dimensional Pauli and Clifford matrix theory, the abstract
unital $C^*$-algebraic spectral localizer, the Clifford spectrum $\Lambda(\mathbb{A})$, and
the foundational properties of Sections 1–2 (lines 93–210) of `arXiv:2402.15934`
(`multvariable_PS.tex`) up to functoriality, spectral permanence,
and unitary invariance. All results in this module are proved under standard Lean axioms.
Representation independence and $O(d)$ symmetry live in
`Papers.«arxiv-2402.15934».CliffordSpectrum`, and the Hilbert-space / Calkin essential Clifford
spectrum lives in `Papers.«arxiv-2402.15934».EssentialCliffordSpectrum`.

## Main declarations

- `pauliX`, `pauliY`, `pauliZ`: the $2 \times 2$ complex Pauli spin matrices
  $\sigma_x, \sigma_y, \sigma_z$, their self-adjointness, involutivity, pairwise anticommutation,
  and product identities.
- `IsCliffordRep`, `oddClifford`, `stdGamma`, `isCliffordRep_stdGamma`: matrix representations of
  the Clifford relations, invariance under unitary conjugation, negation, injective reindexing, and
  $O(d)$ orthogonal transformations, scalar-combination squares, and the canonical
  $2^{\lfloor d / 2 \rfloor} \times 2^{\lfloor d / 2 \rfloor}$ Clifford representation.
- `mapStarAlgHom`: entrywise lifting of unital $*$-homomorphisms to `CStarMatrix`.
- `cstarTensorMatrix`, `isSelfAdjoint_cstarTensorMatrix`, `spectralLocalizerWith`,
  `spectralLocalizer`, `cliffordSpectrum`: tensoring $C^*$-algebra elements with complex matrices,
  the spectral localizer $L_{\boldsymbol{\lambda}}(\mathbb{A})$, its square identity, explicit
  formulas in dimensions $d = 1, 2, 3$, the Clifford spectrum $\Lambda(\mathbb{A})$,
  $*$-homomorphism functoriality, spectral permanence, and unitary invariance.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Sections 1–2
  (lines 93–210):
  - Pauli matrices and canonical gamma matrices (`\label{eq:two_gamma_matrices}`,
    `\label{eq:three_gamma_matrices}`): `pauliX`, `pauliY`, `pauliZ`, `IsCliffordRep`,
    `oddClifford`, `stdGamma`, `isCliffordRep_stdGamma`, `stdGamma_two_zero`, `stdGamma_two_one`,
    `stdGamma_three_zero`, `stdGamma_three_one`, `stdGamma_three_two`.
  - Spectral localizer and Clifford spectrum (`\label{eq:Def_of_Clfford_spectrum}`):
    `cstarTensorMatrix`, `spectralLocalizerWith`, `spectralLocalizer`, `cliffordSpectrum`.
  - Spectral permanence and `\label{eqn:Clifford_gets_smaller}`:
    `cliffordSpectrum_coe_starSubalgebra`, `cliffordSpectrum_comp_starAlgHom_subset`,
    `cliffordSpectrum_comp_starAlgHom_eq_of_injective`.
  - `\label{cor:unitary_invariance}` (unital $C^*$-algebra form): `cliffordSpectrum_conj_unitary`,
    `cliffordSpectrum_conj_of_mem_unitary`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

/-! ### Pauli Matrices and Clifford Representations -/

/-- The Pauli spin matrix $\sigma_x = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ in
$M_2(\mathbb{C})$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)

theorem pauliX_def :
    pauliX = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0) := by rfl

@[simp, grind =] theorem pauliX_apply_zero_zero : pauliX 0 0 = 0 := by rfl
@[simp, grind =] theorem pauliX_apply_zero_one : pauliX 0 1 = 1 := by rfl
@[simp, grind =] theorem pauliX_apply_one_zero : pauliX 1 0 = 1 := by rfl
@[simp, grind =] theorem pauliX_apply_one_one : pauliX 1 1 = 0 := by rfl

/-- The Pauli spin matrix $\sigma_y = \begin{bmatrix} 0 & -i \\ i & 0 \end{bmatrix}$ in
$M_2(\mathbb{C})$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -Complex.I) else (if j = 0 then Complex.I else 0)

theorem pauliY_def :
    pauliY = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -Complex.I) else (if j = 0 then Complex.I else 0) := by
  rfl

@[simp, grind =] theorem pauliY_apply_zero_zero : pauliY 0 0 = 0 := by rfl
@[simp, grind =] theorem pauliY_apply_zero_one : pauliY 0 1 = -Complex.I := by rfl
@[simp, grind =] theorem pauliY_apply_one_zero : pauliY 1 0 = Complex.I := by rfl
@[simp, grind =] theorem pauliY_apply_one_one : pauliY 1 1 = 0 := by rfl

/-- The Pauli spin matrix $\sigma_z = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ in
$M_2(\mathbb{C})$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)

theorem pauliZ_def :
    pauliZ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1) := by rfl

@[simp, grind =] theorem pauliZ_apply_zero_zero : pauliZ 0 0 = 1 := by rfl
@[simp, grind =] theorem pauliZ_apply_zero_one : pauliZ 0 1 = 0 := by rfl
@[simp, grind =] theorem pauliZ_apply_one_zero : pauliZ 1 0 = 0 := by rfl
@[simp, grind =] theorem pauliZ_apply_one_one : pauliZ 1 1 = -1 := by rfl

private lemma ext_fin_two {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption

private lemma mul_ext_fin_two {A B C : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> assumption

/-- The Pauli matrix $\sigma_x$ is self-adjoint ($\sigma_x^* = \sigma_x$). -/
theorem isSelfAdjoint_pauliX : IsSelfAdjoint pauliX := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  exact ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- The Pauli matrix $\sigma_y$ is self-adjoint ($\sigma_y^* = \sigma_y$). -/
theorem isSelfAdjoint_pauliY : IsSelfAdjoint pauliY := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  exact ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- The Pauli matrix $\sigma_z$ is self-adjoint ($\sigma_z^* = \sigma_z$). -/
theorem isSelfAdjoint_pauliZ : IsSelfAdjoint pauliZ := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  exact ext_fin_two (by simp) (by simp) (by simp) (by simp)

@[simp] theorem star_pauliX : star pauliX = pauliX := isSelfAdjoint_pauliX.star_eq
@[simp] theorem star_pauliY : star pauliY = pauliY := isSelfAdjoint_pauliY.star_eq
@[simp] theorem star_pauliZ : star pauliZ = pauliZ := isSelfAdjoint_pauliZ.star_eq

@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

theorem pauliX_sq : pauliX ^ 2 = 1 := by rw [sq, pauliX_mul_self]

@[simp] theorem pauliY_mul_self : pauliY * pauliY = 1 :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

theorem pauliY_sq : pauliY ^ 2 = 1 := by rw [sq, pauliY_mul_self]

@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

theorem pauliZ_sq : pauliZ ^ 2 = 1 := by rw [sq, pauliZ_mul_self]

/-- Product identity $\sigma_x \sigma_y = i \sigma_z$. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Product identity $\sigma_y \sigma_x = -i \sigma_z$. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = -(Complex.I • pauliZ) :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Product identity $\sigma_y \sigma_z = i \sigma_x$. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Product identity $\sigma_z \sigma_y = -i \sigma_x$. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(Complex.I • pauliX) :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Product identity $\sigma_z \sigma_x = i \sigma_y$. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Product identity $\sigma_x \sigma_z = -i \sigma_y$. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(Complex.I • pauliY) :=
  mul_ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Anticommutation $\sigma_x \sigma_y = -\sigma_y \sigma_x$. -/
theorem pauliX_mul_pauliY_eq_neg : pauliX * pauliY = -(pauliY * pauliX) := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, neg_neg]

/-- Anticommutation $\sigma_y \sigma_z = -\sigma_z \sigma_y$. -/
theorem pauliY_mul_pauliZ_eq_neg : pauliY * pauliZ = -(pauliZ * pauliY) := by
  rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY, neg_neg]

/-- Anticommutation $\sigma_z \sigma_x = -\sigma_x \sigma_z$. -/
theorem pauliZ_mul_pauliX_eq_neg : pauliZ * pauliX = -(pauliX * pauliZ) := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, neg_neg]

/-- Unitarity of $\sigma_x$ in $M_2(\mathbb{C})$. -/
theorem pauliX_mem_unitary : pauliX ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, star_pauliX, pauliX_mul_self]; exact ⟨rfl, rfl⟩

/-- Unitarity of $\sigma_y$ in $M_2(\mathbb{C})$. -/
theorem pauliY_mem_unitary : pauliY ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, star_pauliY, pauliY_mul_self]; exact ⟨rfl, rfl⟩

/-- Unitarity of $\sigma_z$ in $M_2(\mathbb{C})$. -/
theorem pauliZ_mem_unitary : pauliZ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, star_pauliZ, pauliZ_mul_self]; exact ⟨rfl, rfl⟩

/-- A $d$-tuple $\Gamma : \mathrm{Fin}\,d \to M_r(\mathbb{C})$ is a *representation of the Clifford
relations* if every $\Gamma_j$ is self-adjoint, squares to $I_r$, and distinct generators
anticommute ($\Gamma_j \Gamma_k = -\Gamma_k \Gamma_j$ for $j \ne k$). -/
def IsCliffordRep {d r : ℕ} (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ j, IsSelfAdjoint (Γ j)) ∧ (∀ j, Γ j * Γ j = 1) ∧ (∀ j k, j ≠ k → Γ j * Γ k = -(Γ k * Γ j))

theorem isCliffordRep_def {d r : ℕ} (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    IsCliffordRep Γ = ((∀ j, IsSelfAdjoint (Γ j)) ∧ (∀ j, Γ j * Γ j = 1) ∧
      (∀ j k, j ≠ k → Γ j * Γ k = -(Γ k * Γ j))) := by rfl

@[simp, grind =]
theorem isCliffordRep_iff {d r : ℕ} {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} :
    IsCliffordRep Γ ↔ (∀ j, IsSelfAdjoint (Γ j)) ∧ (∀ j, Γ j * Γ j = 1) ∧
      (∀ j k, j ≠ k → Γ j * Γ k = -(Γ k * Γ j)) := Iff.rfl

namespace IsCliffordRep

variable {d r : ℕ} {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ}

theorem isSelfAdjoint (hΓ : IsCliffordRep Γ) (j : Fin d) : IsSelfAdjoint (Γ j) := hΓ.1 j
theorem star_eq (hΓ : IsCliffordRep Γ) (j : Fin d) : star (Γ j) = Γ j := (hΓ.1 j).star_eq
theorem conjTranspose_eq (hΓ : IsCliffordRep Γ) (j : Fin d) : (Γ j)ᴴ = Γ j := (hΓ.1 j).star_eq
theorem mul_self (hΓ : IsCliffordRep Γ) (j : Fin d) : Γ j * Γ j = 1 := hΓ.2.1 j
theorem sq (hΓ : IsCliffordRep Γ) (j : Fin d) : Γ j ^ 2 = 1 := by rw [_root_.sq, hΓ.mul_self j]

theorem anticomm (hΓ : IsCliffordRep Γ) {j k : Fin d} (hjk : j ≠ k) :
    Γ j * Γ k = -(Γ k * Γ j) := hΓ.2.2 j k hjk

theorem anticomm_add_eq_zero (hΓ : IsCliffordRep Γ) {j k : Fin d} (hjk : j ≠ k) :
    Γ j * Γ k + Γ k * Γ j = 0 := by rw [hΓ.anticomm hjk, neg_add_cancel]

/-- Every generator $\Gamma_j$ of a Clifford representation is unitary. -/
theorem mem_unitary (hΓ : IsCliffordRep Γ) (j : Fin d) :
    Γ j ∈ unitary (Matrix (Fin r) (Fin r) ℂ) := by
  rw [Unitary.mem_iff, hΓ.star_eq j, hΓ.mul_self j]; exact ⟨rfl, rfl⟩

/-- Every product $\Gamma_j \Gamma_k$ of Clifford generators is unitary. -/
theorem mul_mem_unitary (hΓ : IsCliffordRep Γ) (j k : Fin d) :
    Γ j * Γ k ∈ unitary (Matrix (Fin r) (Fin r) ℂ) :=
  Submonoid.mul_mem _ (hΓ.mem_unitary j) (hΓ.mem_unitary k)

/-- Unitary conjugation $j \mapsto U \Gamma_j U^*$ preserves `IsCliffordRep`. -/
theorem conj_of_mem_unitary (hΓ : IsCliffordRep Γ) {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ unitary (Matrix (Fin r) (Fin r) ℂ)) :
    IsCliffordRep (fun j ↦ U * Γ j * star U) := by
  obtain ⟨hU_left, hU_right⟩ := Unitary.mem_iff.mp hU
  have hmul (A B : Matrix (Fin r) (Fin r) ℂ) :
      (U * A * star U) * (U * B * star U) = U * (A * B) * star U := by
    calc (U * A * star U) * (U * B * star U)
        = U * A * (star U * U) * B * star U := by simp only [Matrix.mul_assoc]
      _ = U * (A * B) * star U := by
        rw [hU_left, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc U A B]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · change star (U * Γ j * star U) = U * Γ j * star U
    rw [star_mul, star_mul, star_star, hΓ.star_eq j, Matrix.mul_assoc]
  · rw [hmul, hΓ.mul_self j, Matrix.mul_one, hU_right]
  · rw [hmul, hmul, hΓ.anticomm hjk, Matrix.mul_neg, Matrix.neg_mul]

/-- Negating all generators preserves `IsCliffordRep`. -/
theorem neg (hΓ : IsCliffordRep Γ) : IsCliffordRep (-Γ) :=
  ⟨fun j ↦ (hΓ.isSelfAdjoint j).neg, fun j ↦ by simp [Pi.neg_apply, hΓ.mul_self j],
    fun _ _ hjk ↦ by simp [Pi.neg_apply, hΓ.anticomm hjk]⟩

/-- Pulling back a Clifford representation along an injective map $f : \mathrm{Fin}\,d' \to
\mathrm{Fin}\,d$ preserves `IsCliffordRep`. -/
theorem comp_of_injective {d' : ℕ} (hΓ : IsCliffordRep Γ) {f : Fin d' → Fin d}
    (hf : Function.Injective f) : IsCliffordRep (Γ ∘ f) :=
  ⟨fun j ↦ hΓ.isSelfAdjoint (f j), fun j ↦ hΓ.mul_self (f j),
    fun _ _ hjk ↦ hΓ.anticomm (hf.ne hjk)⟩

private lemma symm_prod_sum (hΓ : IsCliffordRep Γ) (α β : Fin d → ℂ) :
    (∑ j, α j • Γ j) * (∑ k, β k • Γ k) + (∑ k, β k • Γ k) * (∑ j, α j • Γ j) =
      ((2 : ℂ) * ∑ j, α j * β j) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have h1 : (∑ j, α j • Γ j) * (∑ k, β k • Γ k) = ∑ j, ∑ k, (α j * β k) • (Γ j * Γ k) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_mul_smul_comm _ _ _ _
  have h2 : (∑ k, β k • Γ k) * (∑ j, α j • Γ j) = ∑ j, ∑ k, (α j * β k) • (Γ k * Γ j) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (β k) (α j)]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hinner (j : Fin d) :
      ∑ k, ((α j * β k) • (Γ j * Γ k) + (α j * β k) • (Γ k * Γ j)) =
        (2 * (α j * β j)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    have hterm (k : Fin d) :
        (α j * β k) • (Γ j * Γ k) + (α j * β k) • (Γ k * Γ j) =
          if k = j then (2 * (α j * β j)) • (1 : Matrix (Fin r) (Fin r) ℂ) else 0 := by
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, hΓ.mul_self k, ← add_smul, two_mul]
      · simp only [hkj, ↓reduceIte, ← smul_add, hΓ.anticomm_add_eq_zero (Ne.symm hkj), smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← Finset.sum_add_distrib, hinner, ← Finset.sum_smul, ← Finset.mul_sum]

/-- For a Clifford representation $\Gamma$ and complex scalars $\alpha : \mathrm{Fin}\,d \to
\mathbb{C}$, $(\sum_j \alpha_j \Gamma_j)^2 = (\sum_j \alpha_j^2) I_r$. -/
theorem sum_smul_sq_complex (hΓ : IsCliffordRep Γ) (α : Fin d → ℂ) :
    (∑ j, α j • Γ j) ^ 2 = (∑ j, α j ^ 2) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have h := hΓ.symm_prod_sum α α
  simp_rw [← _root_.sq] at h
  have h2 : (2 : ℂ) • ((∑ j, α j • Γ j) ^ 2) =
      (2 : ℂ) • ((∑ j, α j ^ 2) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
    rw [two_smul, h, mul_smul]
  exact smul_right_injective (M := Matrix (Fin r) (Fin r) ℂ) (two_ne_zero' ℂ) h2

/-- For a Clifford representation $\Gamma$ and real scalars $\alpha : \mathrm{Fin}\,d \to
\mathbb{R}$, $(\sum_j \alpha_j \Gamma_j)^2 = (\sum_j \alpha_j^2) I_r$. -/
theorem sum_smul_sq (hΓ : IsCliffordRep Γ) (α : Fin d → ℝ) :
    (∑ j, (α j : ℂ) • Γ j) ^ 2 = (∑ j, (α j : ℂ) ^ 2) • (1 : Matrix (Fin r) (Fin r) ℂ) :=
  hΓ.sum_smul_sq_complex (fun j ↦ (α j : ℂ))

/-- The orthogonal group $O(d)$ acts on Clifford representations via
$s \mapsto \sum_j U_{j s} \Gamma_j$, preserving `IsCliffordRep`. -/
theorem orthogonalGroup_act_of_mem (hΓ : IsCliffordRep Γ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsCliffordRep (fun s ↦ ∑ j, ((U j s : ℝ) : ℂ) • Γ j) := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (A := U)).mp hU
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hΓ.star_eq j]
  · have hss : (Uᵀ * U) s s = (1 : Matrix (Fin d) (Fin d) ℝ) s s := by rw [hUtU]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hss
    simp only [Matrix.transpose_apply] at hss
    have hcol : ∑ j : Fin d, ((U j s : ℝ) : ℂ) ^ 2 = 1 := by
      calc ∑ j : Fin d, ((U j s : ℝ) : ℂ) ^ 2
          = ((∑ j : Fin d, U j s * U j s : ℝ) : ℂ) := by push_cast; simp [_root_.sq]
        _ = 1 := by rw [hss, Complex.ofReal_one]
    have hsq := hΓ.sum_smul_sq (fun j ↦ U j s)
    rwa [_root_.sq, hcol, one_smul] at hsq
  · have hst_eq : (Uᵀ * U) s t = (1 : Matrix (Fin d) (Fin d) ℝ) s t := by rw [hUtU]
    rw [Matrix.mul_apply, Matrix.one_apply_ne hst] at hst_eq
    simp only [Matrix.transpose_apply] at hst_eq
    have hcol : ∑ j : Fin d, ((U j s : ℝ) : ℂ) * ((U j t : ℝ) : ℂ) = 0 := by
      calc ∑ j : Fin d, ((U j s : ℝ) : ℂ) * ((U j t : ℝ) : ℂ)
          = ((∑ j : Fin d, U j s * U j t : ℝ) : ℂ) := by push_cast; rfl
        _ = 0 := by rw [hst_eq, Complex.ofReal_zero]
    have hsym := hΓ.symm_prod_sum (fun j ↦ (U j s : ℂ)) (fun j ↦ (U j t : ℂ))
    rw [hcol, mul_zero, zero_smul] at hsym
    exact eq_neg_of_add_eq_zero_left hsym

/-- Bundled version of $O(d)$ invariance of `IsCliffordRep` for $U \in O(d)$. -/
theorem orthogonalGroup_act (hΓ : IsCliffordRep Γ) (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    IsCliffordRep (fun s ↦ ∑ j, ((U.1 j s : ℝ) : ℂ) • Γ j) :=
  hΓ.orthogonalGroup_act_of_mem U.2

end IsCliffordRep

/-- Canonical bijection $\mathrm{Fin}\,2 \times \mathrm{Fin}\,(2^m) \simeq
\mathrm{Fin}\,(2^{m + 1})$ sending $(i, j)$ to $i \cdot 2^m + j$. -/
def finTwoMulTwoPowEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun p := ⟨p.1.val * 2 ^ m + p.2.val, by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; dsimp only
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega⟩
  invFun q :=
    (⟨q.val / 2 ^ m, by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
        have hq := q.isLt; have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m; omega⟩,
      ⟨q.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    ext <;> dsimp only
    · rw [Nat.mul_comm i.val (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  right_inv q := Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod])

/-- Kronecker block product $P \otimes Q \in M_{2^{m + 1}}(\mathbb{C})$ of $P \in M_2(\mathbb{C})$
and $Q \in M_{2^m}(\mathbb{C})$ indexed along `finTwoMulTwoPowEquiv m`. -/
def pauliKron {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  Matrix.of fun p q ↦
    P ((finTwoMulTwoPowEquiv m).symm p).1 ((finTwoMulTwoPowEquiv m).symm q).1 *
      Q ((finTwoMulTwoPowEquiv m).symm p).2 ((finTwoMulTwoPowEquiv m).symm q).2

theorem pauliKron_def {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    pauliKron P Q = Matrix.of fun p q ↦
      P ((finTwoMulTwoPowEquiv m).symm p).1 ((finTwoMulTwoPowEquiv m).symm q).1 *
        Q ((finTwoMulTwoPowEquiv m).symm p).2 ((finTwoMulTwoPowEquiv m).symm q).2 := by rfl

@[simp]
theorem pauliKron_apply_equiv {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (i₁ i₂ : Fin 2) (j₁ j₂ : Fin (2 ^ m)) :
    pauliKron P Q (finTwoMulTwoPowEquiv m (i₁, j₁)) (finTwoMulTwoPowEquiv m (i₂, j₂)) =
      P i₁ i₂ * Q j₁ j₂ := by simp [pauliKron]

private lemma pauliKron_mul {m : ℕ} (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (Q₁ Q₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    pauliKron P₁ Q₁ * pauliKron P₂ Q₂ = pauliKron (P₁ * P₂) (Q₁ * Q₂) := by
  refine Matrix.ext fun p q ↦ ?_
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective p
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective q
  have hsum := Fintype.sum_equiv (finTwoMulTwoPowEquiv m)
    (fun x : Fin 2 × Fin (2 ^ m) ↦
      pauliKron P₁ Q₁ (finTwoMulTwoPowEquiv m (i₁, j₁)) (finTwoMulTwoPowEquiv m x) *
        pauliKron P₂ Q₂ (finTwoMulTwoPowEquiv m x) (finTwoMulTwoPowEquiv m (i₂, j₂)))
    (fun y : Fin (2 ^ (m + 1)) ↦
      pauliKron P₁ Q₁ (finTwoMulTwoPowEquiv m (i₁, j₁)) y *
        pauliKron P₂ Q₂ y (finTwoMulTwoPowEquiv m (i₂, j₂))) fun _ ↦ rfl
  rw [Matrix.mul_apply, pauliKron_apply_equiv, ← hsum, Fintype.sum_prod_type]
  simp_rw [pauliKron_apply_equiv]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma pauliKron_one_one {m : ℕ} :
    pauliKron (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) = 1 := by
  refine Matrix.ext fun p q ↦ ?_
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective p
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (finTwoMulTwoPowEquiv m).surjective q
  rw [pauliKron_apply_equiv, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [(finTwoMulTwoPowEquiv m).injective.eq_iff, Prod.mk.injEq]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma star_pauliKron {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    star (pauliKron P Q) = pauliKron (star P) (star Q) :=
  Matrix.ext fun p q ↦ by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, pauliKron,
      Matrix.of_apply, star_mul, mul_comm]

private lemma pauliKron_neg_left {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : pauliKron (-P) Q = -pauliKron P Q :=
  Matrix.ext fun _ _ ↦ by simp [pauliKron]

private lemma pauliKron_neg_right {m : ℕ} (P : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : pauliKron P (-Q) = -pauliKron P Q :=
  Matrix.ext fun _ _ ↦ by simp [pauliKron]

private lemma pauliKron_zero_one (P : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliKron (m := 0) P 1 = P := by
  have heq (p : Fin 2) : (finTwoMulTwoPowEquiv 0).symm p = (p, 0) :=
    (finTwoMulTwoPowEquiv 0).injective (by
      rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finTwoMulTwoPowEquiv])
  refine Matrix.ext fun p q ↦ ?_
  change P ((finTwoMulTwoPowEquiv 0).symm p).1 ((finTwoMulTwoPowEquiv 0).symm q).1 *
    (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ((finTwoMulTwoPowEquiv 0).symm p).2 ((finTwoMulTwoPowEquiv 0).symm q).2 = P p q
  rw [heq p, heq q, Matrix.one_apply_eq, mul_one]

/-- Recursive construction of a canonical $(2m + 1)$-generator Clifford representation in
$M_{2^m}(\mathbb{C})$: at $m = 0$ it is the $1 \times 1$ identity, and at $m + 1$ it places
$\sigma_x \otimes I$, $\sigma_y \otimes I$, and $\sigma_z \otimes \mathrm{oddClifford}(m, k)$. -/
def oddClifford : (m : ℕ) → Fin (2 * m + 1) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0, _ => 1
  | m + 1, s =>
    if s.val = 0 then pauliKron pauliX 1
    else if s.val = 1 then pauliKron pauliY 1
    else pauliKron pauliZ (oddClifford m ⟨s.val - 2, by omega⟩)

@[simp] theorem oddClifford_zero (s : Fin 1) : oddClifford 0 s = 1 := by rfl

@[simp] theorem oddClifford_succ_zero (m : ℕ) :
    oddClifford (m + 1) 0 = pauliKron pauliX 1 := by rfl

@[simp] theorem oddClifford_succ_one (m : ℕ) :
    oddClifford (m + 1) 1 = pauliKron pauliY 1 := by
  change oddClifford (m + 1) ⟨1 % (2 * (m + 1) + 1), _⟩ = pauliKron pauliY 1
  simp [oddClifford, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1) + 1)]

theorem oddClifford_succ_of_ne {m : ℕ} {s : Fin (2 * (m + 1) + 1)}
    (hs0 : s.val ≠ 0) (hs1 : s.val ≠ 1) :
    oddClifford (m + 1) s = pauliKron pauliZ (oddClifford m ⟨s.val - 2, by omega⟩) := by
  simp [oddClifford, hs0, hs1]

/-- `oddClifford m` satisfies the Clifford relations for every $m \in \mathbb{N}$. -/
theorem isCliffordRep_oddClifford : ∀ m : ℕ, IsCliffordRep (oddClifford m)
  | 0 => ⟨fun _ ↦ IsSelfAdjoint.one _, fun _ ↦ Matrix.mul_one 1,
      fun _ _ hjk ↦ absurd (Fin.ext (by omega)) hjk⟩
  | m + 1 => by
    have ih := isCliffordRep_oddClifford m
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun j k hjk ↦ ?_⟩
    · simp only [oddClifford]
      split_ifs <;> rw [IsSelfAdjoint, star_pauliKron]
      · rw [star_pauliX, star_one]
      · rw [star_pauliY, star_one]
      · rw [star_pauliZ, ih.star_eq]
    · simp only [oddClifford]
      split_ifs <;> rw [pauliKron_mul]
      · rw [pauliX_mul_self, Matrix.mul_one, pauliKron_one_one]
      · rw [pauliY_mul_self, Matrix.mul_one, pauliKron_one_one]
      · rw [pauliZ_mul_self, ih.mul_self, pauliKron_one_one]
    · simp only [oddClifford]
      by_cases hj0 : j.val = 0 <;> by_cases hk0 : k.val = 0
      · exact absurd (Fin.ext (by omega)) hjk
      · simp only [hj0, hk0, ↓reduceIte]
        by_cases hk1 : k.val = 1
        · simp only [hk1, ↓reduceIte, pauliKron_mul, pauliX_mul_pauliY_eq_neg, pauliKron_neg_left]
        · simp only [hk1, ↓reduceIte, pauliKron_mul, Matrix.mul_one, Matrix.one_mul,
            pauliX_mul_pauliZ, pauliZ_mul_pauliX, pauliKron_neg_left]
      · simp only [hj0, hk0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceIte, pauliKron_mul, pauliY_mul_pauliX, pauliX_mul_pauliY,
            pauliKron_neg_left]
        · simp only [hj1, ↓reduceIte, pauliKron_mul, Matrix.one_mul, Matrix.mul_one,
            pauliZ_mul_pauliX, pauliX_mul_pauliZ, ← pauliKron_neg_left, neg_neg]
      · simp only [hj0, hk0, ↓reduceIte]
        by_cases hj1 : j.val = 1 <;> by_cases hk1 : k.val = 1
        · exact absurd (Fin.ext (by omega)) hjk
        · simp only [hj1, hk1, ↓reduceIte, pauliKron_mul, Matrix.mul_one, Matrix.one_mul,
            pauliY_mul_pauliZ, pauliZ_mul_pauliY, ← pauliKron_neg_left, neg_neg]
        · simp only [hj1, hk1, ↓reduceIte, pauliKron_mul, Matrix.one_mul, Matrix.mul_one,
            pauliZ_mul_pauliY, pauliY_mul_pauliZ, pauliKron_neg_left]
        · simp only [hj1, hk1, ↓reduceIte]
          have hne : (⟨j.val - 2, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨k.val - 2, by omega⟩ :=
            fun heq ↦ hjk (Fin.ext (by have hv := congrArg Fin.val heq; dsimp only at hv; omega))
          rw [pauliKron_mul, pauliKron_mul, ih.anticomm hne, pauliKron_neg_right]

/-- The standard $d$-generator Clifford representation in
$M_{2^{\lfloor d / 2 \rfloor}}(\mathbb{C})$, obtained by restricting `oddClifford (d / 2)` to the
first $d$ indices. -/
def stdGamma (d : ℕ) (j : Fin d) : Matrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) ℂ :=
  oddClifford (d / 2) ⟨j.val, by omega⟩

theorem stdGamma_def (d : ℕ) (j : Fin d) :
    stdGamma d j = oddClifford (d / 2) ⟨j.val, by omega⟩ := by rfl

/-- `stdGamma d` is a representation of the Clifford relations for every $d \in \mathbb{N}$. -/
theorem isCliffordRep_stdGamma (d : ℕ) : IsCliffordRep (stdGamma d) :=
  (isCliffordRep_oddClifford (d / 2)).comp_of_injective fun _ _ h ↦
    Fin.ext (congrArg (Fin.val : Fin (2 * (d / 2) + 1) → ℕ) h)

@[simp, grind =] theorem stdGamma_one_zero : stdGamma 1 0 = 1 := by rfl

@[simp, grind =] theorem stdGamma_two_zero : stdGamma 2 0 = pauliX := by
  change oddClifford 1 ⟨0, _⟩ = pauliX; simpa [oddClifford] using pauliKron_zero_one pauliX

@[simp, grind =] theorem stdGamma_two_one : stdGamma 2 1 = pauliY := by
  change oddClifford 1 ⟨1, _⟩ = pauliY; simpa [oddClifford] using pauliKron_zero_one pauliY

@[simp, grind =] theorem stdGamma_three_zero : stdGamma 3 0 = pauliX := by
  change oddClifford 1 ⟨0, _⟩ = pauliX; simpa [oddClifford] using pauliKron_zero_one pauliX

@[simp, grind =] theorem stdGamma_three_one : stdGamma 3 1 = pauliY := by
  change oddClifford 1 ⟨1, _⟩ = pauliY; simpa [oddClifford] using pauliKron_zero_one pauliY

@[simp, grind =] theorem stdGamma_three_two : stdGamma 3 2 = pauliZ := by
  change oddClifford 1 ⟨2, _⟩ = pauliZ; simpa [oddClifford] using pauliKron_zero_one pauliZ

/-! ### Lifting Unital $*$-Homomorphisms to `CStarMatrix` -/

section MapStarAlgHomDef

variable {𝒜 ℬ : Type*} [Semiring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
  [Semiring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise lifting of a unital $*$-homomorphism $\varphi : \mathcal{A} \to \mathcal{B}$ to a
unital $*$-homomorphism $M_n(\mathcal{A}) \to M_n(\mathcal{B})$. -/
def mapStarAlgHom (φ : 𝒜 →⋆ₐ[ℂ] ℬ) : CStarMatrix n n 𝒜 →⋆ₐ[ℂ] CStarMatrix n n ℬ where
  toFun M := M.map φ
  map_one' := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [CStarMatrix.map_apply]
    · simp [CStarMatrix.map_apply, CStarMatrix.one_apply_ne hij]
  map_mul' M N := (CStarMatrix.mapₙₐ (R := ℂ) φ.toNonUnitalStarAlgHom).map_mul M N
  map_zero' := (CStarMatrix.mapₙₐ (R := ℂ) φ.toNonUnitalStarAlgHom).map_zero
  map_add' M N := (CStarMatrix.mapₙₐ (R := ℂ) φ.toNonUnitalStarAlgHom).map_add M N
  commutes' c := by
    ext i j
    rw [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply, CStarMatrix.algebraMap_apply]
    by_cases hij : i = j
    · subst hij; simp [AlgHomClass.commutes φ c]
    · simp [hij]
  map_star' M := map_star (CStarMatrix.mapₙₐ (R := ℂ) φ.toNonUnitalStarAlgHom) M

theorem mapStarAlgHom_def (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (M : CStarMatrix n n 𝒜) :
    mapStarAlgHom φ M = M.map φ := by rfl

@[simp, grind =]
theorem mapStarAlgHom_apply (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (M : CStarMatrix n n 𝒜) (i j : n) :
    mapStarAlgHom φ M i j = φ (M i j) := by rfl

/-- If $\varphi$ is injective, then `mapStarAlgHom φ` is injective. -/
theorem mapStarAlgHom_injective {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ) :
    Function.Injective (mapStarAlgHom (n := n) φ) :=
  CStarMatrix.map_injective hφ

end MapStarAlgHomDef

/-! ### Tensoring $C^*$-Algebra Elements with Complex Matrices and the Spectral Localizer -/

/-- Reflecting invertibility along an injective unital $*$-homomorphism between unital
$C^*$-algebras. -/
theorem starAlgHom_isUnit_map_iff {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ]
    {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ) {a : 𝒜} :
    IsUnit (φ a) ↔ IsUnit a := by
  refine ⟨fun ha ↦ ?_, IsUnit.map φ⟩
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let _ : PartialOrder ℬ := CStarAlgebra.spectralOrder ℬ
  let _ : StarOrderedRing ℬ := CStarAlgebra.spectralOrderedRing ℬ
  have ha₁ : IsUnit (φ (star a * a)) := by simpa [map_mul, map_star] using ha.star.mul ha
  have ha₂ : IsUnit (φ (a * star a)) := by simpa [map_mul, map_star] using ha.mul ha.star
  rw [← spectrum.zero_notMem_iff ℝ, (IsSelfAdjoint.star_mul_self a).map_spectrum_real φ hφ,
    spectrum.zero_notMem_iff ℝ] at ha₁
  rw [← spectrum.zero_notMem_iff ℝ, (IsSelfAdjoint.mul_star_self a).map_spectrum_real φ hφ,
    spectrum.zero_notMem_iff ℝ] at ha₂
  have h₁ : ha₁.unit⁻¹ * star a * a = 1 := mul_assoc _ _ a ▸ ha₁.val_inv_mul
  have h₂ : a * (star a * ha₂.unit⁻¹) = 1 := (mul_assoc a _ _).symm ▸ ha₂.mul_val_inv
  exact ⟨⟨a, ha₁.unit⁻¹ * star a, left_inv_eq_right_inv h₁ h₂ ▸ h₂, h₁⟩, rfl⟩

/-- Preservation of the complex spectrum under an injective unital $*$-homomorphism between unital
$C^*$-algebras. -/
theorem starAlgHom_spectrum_map {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ]
    {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ) (a : 𝒜) :
    spectrum ℂ (φ a) = spectrum ℂ a := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, ← AlgHomClass.commutes φ z, ← map_sub,
    starAlgHom_isUnit_map_iff hφ]

section MapStarAlgHomCStar

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ] {n : Type*} [Fintype n] [DecidableEq n]

/-- If $\varphi$ is injective, then `mapStarAlgHom φ` reflects invertibility. -/
theorem isUnit_mapStarAlgHom_iff {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    {M : CStarMatrix n n 𝒜} :
    IsUnit (mapStarAlgHom φ M) ↔ IsUnit M := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let _ : PartialOrder ℬ := CStarAlgebra.spectralOrder ℬ
  let _ : StarOrderedRing ℬ := CStarAlgebra.spectralOrderedRing ℬ
  exact starAlgHom_isUnit_map_iff (a := M) (mapStarAlgHom_injective (n := n) hφ)

/-- If $\varphi$ is injective, then `mapStarAlgHom φ` preserves the complex spectrum. -/
theorem spectrum_mapStarAlgHom {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    (M : CStarMatrix n n 𝒜) :
    spectrum ℂ (mapStarAlgHom φ M) = spectrum ℂ M := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let _ : PartialOrder ℬ := CStarAlgebra.spectralOrder ℬ
  let _ : StarOrderedRing ℬ := CStarAlgebra.spectralOrderedRing ℬ
  exact starAlgHom_spectrum_map (mapStarAlgHom_injective (n := n) hφ) M

/-- If $\varphi$ is injective, then `mapStarAlgHom φ` preserves the $C^*$-matrix operator norm. -/
theorem norm_mapStarAlgHom [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    (M : CStarMatrix n n 𝒜) :
    ‖mapStarAlgHom φ M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (mapStarAlgHom φ) (mapStarAlgHom_injective hφ) M

/-- If $\varphi$ is injective, then `mapStarAlgHom φ` is an isometry. -/
theorem isometry_mapStarAlgHom [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ) :
    Isometry (mapStarAlgHom (n := n) φ) :=
  NonUnitalStarAlgHom.isometry (mapStarAlgHom φ) (mapStarAlgHom_injective hφ)

end MapStarAlgHomCStar

section TensorNonUnital

variable {𝒜 : Type*} [NonUnitalCStarAlgebra 𝒜] {r : ℕ}

/-- Elementary tensor $a \otimes M \in M_r(\mathcal{A})$ of an element $a \in \mathcal{A}$ of a
$C^*$-algebra with a complex matrix $M \in M_r(\mathbb{C})$, having $(p, q)$-entry
$M_{p q} \cdot a$. -/
def cstarTensorMatrix (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) : CStarMatrix (Fin r) (Fin r) 𝒜 :=
  CStarMatrix.ofMatrix fun p q ↦ M p q • a

theorem cstarTensorMatrix_def (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a M = CStarMatrix.ofMatrix fun p q ↦ M p q • a := by rfl

@[simp, grind =]
theorem cstarTensorMatrix_apply (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) (p q : Fin r) :
    cstarTensorMatrix a M p q = M p q • a := by rfl

@[simp] theorem cstarTensorMatrix_zero_left (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (0 : 𝒜) M = 0 := by ext p q; simp

@[simp] theorem cstarTensorMatrix_zero_right (a : 𝒜) :
    cstarTensorMatrix a (0 : Matrix (Fin r) (Fin r) ℂ) = 0 := by ext p q; simp

theorem cstarTensorMatrix_add_left (a b : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (a + b) M = cstarTensorMatrix a M + cstarTensorMatrix b M := by
  ext p q; simp [smul_add]

theorem cstarTensorMatrix_add_right (a : 𝒜) (M N : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a (M + N) = cstarTensorMatrix a M + cstarTensorMatrix a N := by
  ext p q; simp [add_smul]

theorem cstarTensorMatrix_sub_left (a b : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (a - b) M = cstarTensorMatrix a M - cstarTensorMatrix b M := by
  ext p q; simp [smul_sub]

theorem cstarTensorMatrix_sub_right (a : 𝒜) (M N : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a (M - N) = cstarTensorMatrix a M - cstarTensorMatrix a N := by
  ext p q; simp [sub_smul]

@[simp] theorem cstarTensorMatrix_neg_left (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (-a) M = -cstarTensorMatrix a M := by ext p q; simp

@[simp] theorem cstarTensorMatrix_neg_right (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a (-M) = -cstarTensorMatrix a M := by ext p q; simp

theorem cstarTensorMatrix_smul_left (c : ℂ) (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (c • a) M = c • cstarTensorMatrix a M := by
  ext p q; rw [cstarTensorMatrix_apply, CStarMatrix.smul_apply, cstarTensorMatrix_apply, smul_comm]

theorem cstarTensorMatrix_smul_right (c : ℂ) (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a (c • M) = c • cstarTensorMatrix a M := by ext p q; simp [mul_smul]

theorem cstarTensorMatrix_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝒜)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix (∑ i ∈ s, f i) M = ∑ i ∈ s, cstarTensorMatrix (f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cstarTensorMatrix_add_left, ih]

theorem cstarTensorMatrix_sum_right {ι : Type*} (s : Finset ι) (a : 𝒜)
    (f : ι → Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a (∑ i ∈ s, f i) = ∑ i ∈ s, cstarTensorMatrix a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cstarTensorMatrix_add_right, ih]

/-- Multiplicativity $(a \otimes M)(b \otimes N) = (ab) \otimes (MN)$ of `cstarTensorMatrix`. -/
theorem cstarTensorMatrix_mul (a b : 𝒜) (M N : Matrix (Fin r) (Fin r) ℂ) :
    cstarTensorMatrix a M * cstarTensorMatrix b N = cstarTensorMatrix (a * b) (M * N) := by
  ext p q
  simp only [CStarMatrix.mul_apply, cstarTensorMatrix_apply, Matrix.mul_apply, Finset.sum_smul,
    smul_mul_smul_comm]

/-- Involution compatibility $(a \otimes M)^* = a^* \otimes M^*$ of `cstarTensorMatrix`. -/
@[simp]
theorem star_cstarTensorMatrix (a : 𝒜) (M : Matrix (Fin r) (Fin r) ℂ) :
    star (cstarTensorMatrix a M) = cstarTensorMatrix (star a) (star M) := by
  ext p q
  simp only [CStarMatrix.star_apply, cstarTensorMatrix_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_smul]

/-- If $a \in \mathcal{A}$ and $M \in M_r(\mathbb{C})$ are self-adjoint, then $a \otimes M$ is
self-adjoint. -/
theorem isSelfAdjoint_cstarTensorMatrix {a : 𝒜} {M : Matrix (Fin r) (Fin r) ℂ}
    (ha : IsSelfAdjoint a) (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (cstarTensorMatrix a M) := by
  rw [IsSelfAdjoint, star_cstarTensorMatrix, ha.star_eq, hM.star_eq]

end TensorNonUnital

section TensorUnital

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ] {r : ℕ}

@[simp]
theorem cstarTensorMatrix_one_one :
    cstarTensorMatrix (1 : 𝒜) (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [Matrix.one_apply_ne hpq, CStarMatrix.one_apply_ne hpq]

/-- Applying `mapStarAlgHom φ` to $a \otimes M$ yields $\varphi(a) \otimes M$. -/
@[simp]
theorem mapStarAlgHom_cstarTensorMatrix (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (a : 𝒜)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    mapStarAlgHom φ (cstarTensorMatrix a M) = cstarTensorMatrix (φ a) M := by
  ext p q; simp

/-- If $u \in \mathcal{A}$ and $U \in M_r(\mathbb{C})$ are unitary, then $u \otimes U$ is unitary
in $M_r(\mathcal{A})$. -/
theorem cstarTensorMatrix_mem_unitary {u : 𝒜} (hu : u ∈ unitary 𝒜)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ unitary (Matrix (Fin r) (Fin r) ℂ)) :
    cstarTensorMatrix u U ∈ unitary (CStarMatrix (Fin r) (Fin r) 𝒜) := by
  rw [Unitary.mem_iff] at hu hU ⊢
  rw [star_cstarTensorMatrix, cstarTensorMatrix_mul, cstarTensorMatrix_mul, hu.1, hu.2,
    hU.1, hU.2, cstarTensorMatrix_one_one]
  exact ⟨rfl, rfl⟩

private def diagTensorStarAlgHom (r : ℕ) :
    𝒜 →⋆ₐ[ℂ] CStarMatrix (Fin r) (Fin r) 𝒜 where
  toFun a := cstarTensorMatrix a 1
  map_one' := cstarTensorMatrix_one_one
  map_mul' a b := by rw [cstarTensorMatrix_mul, Matrix.mul_one]
  map_zero' := cstarTensorMatrix_zero_left 1
  map_add' a b := cstarTensorMatrix_add_left a b 1
  commutes' z := by
    ext p q
    rw [cstarTensorMatrix_apply, CStarMatrix.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Matrix.one_apply_ne hpq]
  map_star' a := by rw [star_cstarTensorMatrix, star_one]

private lemma diagTensorStarAlgHom_injective [NeZero r] :
    Function.Injective (diagTensorStarAlgHom (𝒜 := 𝒜) r) := fun _ _ hab ↦ by
  simpa [diagTensorStarAlgHom] using congr_fun (congr_fun hab 0) 0

/-- For $r \ge 1$, $a \otimes I_r$ is invertible in $M_r(\mathcal{A})$ if and only if $a$ is
invertible in $\mathcal{A}$. -/
@[simp]
theorem isUnit_cstarTensorMatrix_one_iff [NeZero r] {a : 𝒜} :
    IsUnit (cstarTensorMatrix a (1 : Matrix (Fin r) (Fin r) ℂ)) ↔ IsUnit a := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  exact starAlgHom_isUnit_map_iff (a := a) (diagTensorStarAlgHom_injective (𝒜 := 𝒜) (r := r))

/-- For $r \ge 1$ and any unitary matrix $U \in M_r(\mathbb{C})$, $\|a \otimes U\| = \|a\|$. -/
theorem norm_cstarTensorMatrix_of_mem_unitary [PartialOrder 𝒜] [StarOrderedRing 𝒜] [NeZero r]
    (a : 𝒜) {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ unitary (Matrix (Fin r) (Fin r) ℂ)) :
    ‖cstarTensorMatrix a U‖ = ‖a‖ := by
  have h1 : ‖cstarTensorMatrix a (1 : Matrix (Fin r) (Fin r) ℂ)‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (diagTensorStarAlgHom (𝒜 := 𝒜) r)
      (diagTensorStarAlgHom_injective (𝒜 := 𝒜) (r := r)) a
  have hfac : cstarTensorMatrix a U = cstarTensorMatrix a 1 * cstarTensorMatrix (1 : 𝒜) U := by
    rw [cstarTensorMatrix_mul, mul_one, Matrix.one_mul]
  have hV : cstarTensorMatrix (1 : 𝒜) U ∈ unitary (CStarMatrix (Fin r) (Fin r) 𝒜) :=
    cstarTensorMatrix_mem_unitary (unitary 𝒜).one_mem hU
  have hnormV : ‖cstarTensorMatrix a 1 * cstarTensorMatrix (1 : 𝒜) U‖ =
      ‖cstarTensorMatrix a (1 : Matrix (Fin r) (Fin r) ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← CStarRing.norm_self_mul_star,
      ← CStarRing.norm_self_mul_star]
    congr 1
    rw [star_mul, mul_assoc, ← mul_assoc (cstarTensorMatrix (1 : 𝒜) U), hV.2, one_mul]
  rw [hfac, hnormV, h1]

end TensorUnital

/-! ### Spectral Localizer and Clifford Spectrum -/

section SpectralLocalizer

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ] {d r : ℕ}

/-- The *spectral localizer* $L_{\boldsymbol{\lambda}}^{\Gamma}(\mathbb{A}) = \sum_{j=1}^d
(A_j - \lambda_j I) \otimes \Gamma_j \in M_r(\mathcal{A})$ associated with a matrix family
$\Gamma : \mathrm{Fin}\,d \to M_r(\mathbb{C})$, a $d$-tuple $A : \mathrm{Fin}\,d \to \mathcal{A}$,
and a point $\boldsymbol{\lambda} \in \mathbb{R}^d$. -/
def spectralLocalizerWith (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) : CStarMatrix (Fin r) (Fin r) 𝒜 :=
  ∑ j, cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) (Γ j)

theorem spectralLocalizerWith_def (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizerWith Γ A lam =
      ∑ j, cstarTensorMatrix (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) (Γ j) := by rfl

/-- The canonical *spectral localizer* $L_{\boldsymbol{\lambda}}(\mathbb{A}) \in
M_{2^{\lfloor d / 2 \rfloor}}(\mathcal{A})$ formed using `stdGamma d`. -/
def spectralLocalizer (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜 :=
  spectralLocalizerWith (stdGamma d) A lam

theorem spectralLocalizer_def (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizer A lam = spectralLocalizerWith (stdGamma d) A lam := by rfl

/-- The *Clifford spectrum* $\Lambda(\mathbb{A}) \subseteq \mathbb{R}^d$ of a $d$-tuple
$A : \mathrm{Fin}\,d \to \mathcal{A}$, consisting of all $\boldsymbol{\lambda} \in \mathbb{R}^d$
for which $L_{\boldsymbol{\lambda}}(\mathbb{A})$ is not invertible in
$M_{2^{\lfloor d / 2 \rfloor}}(\mathcal{A})$. -/
def cliffordSpectrum (A : Fin d → 𝒜) : Set (EuclideanSpace ℝ (Fin d)) :=
  {lam | ¬ IsUnit (spectralLocalizer A lam)}

theorem cliffordSpectrum_def (A : Fin d → 𝒜) :
    cliffordSpectrum A = {lam | ¬ IsUnit (spectralLocalizer A lam)} := by rfl

@[simp, grind =]
theorem mem_cliffordSpectrum_iff {A : Fin d → 𝒜} {lam : EuclideanSpace ℝ (Fin d)} :
    lam ∈ cliffordSpectrum A ↔ ¬ IsUnit (spectralLocalizer A lam) := Iff.rfl

@[simp]
theorem mapStarAlgHom_spectralLocalizerWith (φ : 𝒜 →⋆ₐ[ℂ] ℬ)
    (Γ : Fin d → Matrix (Fin r) (Fin r) ℂ) (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    mapStarAlgHom φ (spectralLocalizerWith Γ A lam) = spectralLocalizerWith Γ (φ ∘ A) lam := by
  have halg (t : ℝ) : φ (algebraMap ℝ 𝒜 t) = algebraMap ℝ ℬ t := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, AlgHomClass.commutes,
      ← IsScalarTower.algebraMap_apply ℝ ℂ ℬ]
  simp only [spectralLocalizerWith_def, map_sum, mapStarAlgHom_cstarTensorMatrix, map_sub, halg,
    Function.comp_apply]

@[simp]
theorem mapStarAlgHom_spectralLocalizer (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    mapStarAlgHom φ (spectralLocalizer A lam) = spectralLocalizer (φ ∘ A) lam :=
  mapStarAlgHom_spectralLocalizerWith φ (stdGamma d) A lam

/-- When each $\Gamma_j$ and each $A_j$ is self-adjoint, the spectral localizer
`spectralLocalizerWith Γ A lam` is self-adjoint. -/
theorem isSelfAdjoint_spectralLocalizerWith {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ}
    (hΓ : ∀ j, IsSelfAdjoint (Γ j)) {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (lam : EuclideanSpace ℝ (Fin d)) :
    IsSelfAdjoint (spectralLocalizerWith Γ A lam) := by
  rw [spectralLocalizerWith_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hreal : IsSelfAdjoint (algebraMap ℝ 𝒜 (lam.ofLp j)) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, Complex.star_def,
      Complex.conj_ofReal, star_one]
  exact (isSelfAdjoint_cstarTensorMatrix ((hA j).sub hreal) (hΓ j)).star_eq

/-- When each $A_j$ is self-adjoint, `spectralLocalizer A lam` is self-adjoint. -/
theorem isSelfAdjoint_spectralLocalizer {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (lam : EuclideanSpace ℝ (Fin d)) :
    IsSelfAdjoint (spectralLocalizer A lam) :=
  isSelfAdjoint_spectralLocalizerWith (isCliffordRep_stdGamma d).isSelfAdjoint hA lam

private lemma sum_prod_fin_split {M : Type*} [AddCommGroup M] (F : Fin d → Fin d → M) :
    (∑ j : Fin d, ∑ k : Fin d, F j k) =
      (∑ j : Fin d, F j j) +
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·), (F j k + F k j) := by
  have hpoint (j k : Fin d) :
      F j k = (if j = k then F j k else 0) +
        ((if j < k then F j k else 0) + (if k < j then F j k else 0)) := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt, lt_asymm hlt]
    · simp
    · simp [ne_of_gt hgt, lt_asymm hgt, hgt]
  conv_lhs => arg 2; ext j; arg 2; ext k; rw [hpoint j k]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine congrArg ((∑ j : Fin d, F j j) + ·) ?_
  have hswap : (∑ j : Fin d, ∑ k : Fin d, if k < j then F j k else 0) =
      ∑ j : Fin d, ∑ k : Fin d, if j < k then F k j else 0 := Finset.sum_comm (β := M)
  have hf1 : (∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·), F j k) =
      ∑ j : Fin d, ∑ k : Fin d, if j < k then F j k else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  have hf2 : (∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·), F k j) =
      ∑ j : Fin d, ∑ k : Fin d, if j < k then F k j else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  rw [hswap, ← hf1, ← hf2, ← Finset.sum_add_distrib]

/-- Square identity for the spectral localizer associated with any Clifford representation
$\Gamma$:
$L_{\boldsymbol{\lambda}}^{\Gamma}(\mathbb{A})^2 = \left(\sum_j (A_j - \lambda_j I)^2\right)
\otimes I_r + \sum_{j < k} [A_j, A_k] \otimes \Gamma_j \Gamma_k$. -/
theorem spectralLocalizerWith_sq {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ}
    (hΓ : IsCliffordRep Γ) (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizerWith Γ A lam ^ 2 =
      cstarTensorMatrix (∑ j, (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) ^ 2) 1 +
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·),
          cstarTensorMatrix (A j * A k - A k * A j) (Γ j * Γ k) := by
  rw [sq, spectralLocalizerWith_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, cstarTensorMatrix_mul]
  rw [sum_prod_fin_split, cstarTensorMatrix_sum_left]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [← sq, hΓ.mul_self j]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := ne_of_lt ((Finset.mem_filter.mp hk).2)
    rw [hΓ.anticomm (Ne.symm hjk), cstarTensorMatrix_neg_right, ← sub_eq_add_neg,
      ← cstarTensorMatrix_sub_left]
    congr 1
    have hcj : Commute (algebraMap ℝ 𝒜 (lam.ofLp j)) (A k) := Algebra.commutes _ _
    have hck : Commute (algebraMap ℝ 𝒜 (lam.ofLp k)) (A j) := Algebra.commutes _ _
    have hcc : Commute (algebraMap ℝ 𝒜 (lam.ofLp j)) (algebraMap ℝ 𝒜 (lam.ofLp k)) :=
      Algebra.commutes _ _
    simp only [sub_mul, mul_sub, hcj.eq, hck.eq, hcc.eq]; abel

/-- Square identity for the canonical spectral localizer `spectralLocalizer A lam`. -/
theorem spectralLocalizer_sq (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizer A lam ^ 2 =
      cstarTensorMatrix (∑ j, (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) ^ 2) 1 +
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·),
          cstarTensorMatrix (A j * A k - A k * A j) (stdGamma d j * stdGamma d k) :=
  spectralLocalizerWith_sq (isCliffordRep_stdGamma d) A lam

/-! #### Explicit Localizer Entries for $d = 1, 2, 3$ -/

@[simp] theorem spectralLocalizer_one_apply (A : Fin 1 → 𝒜) (lam : EuclideanSpace ℝ (Fin 1)) :
    spectralLocalizer A lam 0 0 = A 0 - algebraMap ℝ 𝒜 (lam.ofLp 0) := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def]

@[simp]
theorem spectralLocalizer_two_apply_zero_zero (A : Fin 2 → 𝒜) (lam : EuclideanSpace ℝ (Fin 2)) :
    spectralLocalizer A lam 0 0 = 0 := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_two]

@[simp]
theorem spectralLocalizer_two_apply_zero_one (A : Fin 2 → 𝒜) (lam : EuclideanSpace ℝ (Fin 2)) :
    spectralLocalizer A lam 0 1 =
      (A 0 - algebraMap ℝ 𝒜 (lam.ofLp 0)) - Complex.I • (A 1 - algebraMap ℝ 𝒜 (lam.ofLp 1)) := by
  simp only [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_two, Fin.isValue,
    CStarMatrix.add_apply, cstarTensorMatrix_apply, stdGamma_two_zero, pauliX_apply_zero_one,
    one_smul, stdGamma_two_one, pauliY_apply_zero_one, neg_smul]; abel

@[simp]
theorem spectralLocalizer_two_apply_one_zero (A : Fin 2 → 𝒜) (lam : EuclideanSpace ℝ (Fin 2)) :
    spectralLocalizer A lam 1 0 =
      (A 0 - algebraMap ℝ 𝒜 (lam.ofLp 0)) + Complex.I • (A 1 - algebraMap ℝ 𝒜 (lam.ofLp 1)) := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_two]

@[simp]
theorem spectralLocalizer_two_apply_one_one (A : Fin 2 → 𝒜) (lam : EuclideanSpace ℝ (Fin 2)) :
    spectralLocalizer A lam 1 1 = 0 := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_two]

@[simp]
theorem spectralLocalizer_three_apply_zero_zero (A : Fin 3 → 𝒜) (lam : EuclideanSpace ℝ (Fin 3)) :
    spectralLocalizer A lam 0 0 = A 2 - algebraMap ℝ 𝒜 (lam.ofLp 2) := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_three]

@[simp]
theorem spectralLocalizer_three_apply_zero_one (A : Fin 3 → 𝒜) (lam : EuclideanSpace ℝ (Fin 3)) :
    spectralLocalizer A lam 0 1 =
      (A 0 - algebraMap ℝ 𝒜 (lam.ofLp 0)) - Complex.I • (A 1 - algebraMap ℝ 𝒜 (lam.ofLp 1)) := by
  simp only [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_three, Fin.isValue,
    CStarMatrix.add_apply, cstarTensorMatrix_apply, stdGamma_three_zero, pauliX_apply_zero_one,
    one_smul, stdGamma_three_one, pauliY_apply_zero_one, neg_smul, stdGamma_three_two,
    pauliZ_apply_zero_one, zero_smul, add_zero]; abel

@[simp]
theorem spectralLocalizer_three_apply_one_zero (A : Fin 3 → 𝒜) (lam : EuclideanSpace ℝ (Fin 3)) :
    spectralLocalizer A lam 1 0 =
      (A 0 - algebraMap ℝ 𝒜 (lam.ofLp 0)) + Complex.I • (A 1 - algebraMap ℝ 𝒜 (lam.ofLp 1)) := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_three]

@[simp]
theorem spectralLocalizer_three_apply_one_one (A : Fin 3 → 𝒜) (lam : EuclideanSpace ℝ (Fin 3)) :
    spectralLocalizer A lam 1 1 = -(A 2 - algebraMap ℝ 𝒜 (lam.ofLp 2)) := by
  simp [spectralLocalizer_def, spectralLocalizerWith_def, Fin.sum_univ_three]

/-! ### Unital $*$-Homomorphisms, Spectral Permanence, and Unitary Invariance -/

/-- Applying any unital $*$-homomorphism $\varphi : \mathcal{A} \to \mathcal{B}$ between unital
$C^*$-algebras shrinks the Clifford spectrum: $\Lambda(\varphi \circ A) \subseteq \Lambda(A)$. -/
theorem cliffordSpectrum_comp_starAlgHom_subset (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (A : Fin d → 𝒜) :
    cliffordSpectrum (φ ∘ A) ⊆ cliffordSpectrum A := by
  intro lam hlam hu
  exact hlam (mapStarAlgHom_spectralLocalizer φ A lam ▸ hu.map (mapStarAlgHom φ))

/-- An injective unital $*$-homomorphism $\varphi : \mathcal{A} \to \mathcal{B}$ between unital
$C^*$-algebras preserves the Clifford spectrum: $\Lambda(\varphi \circ A) = \Lambda(A)$. -/
theorem cliffordSpectrum_comp_starAlgHom_eq_of_injective {φ : 𝒜 →⋆ₐ[ℂ] ℬ}
    (hφ : Function.Injective φ) (A : Fin d → 𝒜) :
    cliffordSpectrum (φ ∘ A) = cliffordSpectrum A := by
  ext lam
  rw [mem_cliffordSpectrum_iff, mem_cliffordSpectrum_iff, ← mapStarAlgHom_spectralLocalizer,
    isUnit_mapStarAlgHom_iff hφ]

/-- Spectral permanence for the Clifford spectrum: for any closed unital $*$-subalgebra
$S \subseteq \mathcal{A}$ and $A : \mathrm{Fin}\,d \to S$, the Clifford spectrum of $A$ computed in
$M_{2^{\lfloor d / 2 \rfloor}}(\mathcal{A})$ coincides with that computed in
$M_{2^{\lfloor d / 2 \rfloor}}(S)$. -/
theorem cliffordSpectrum_coe_starSubalgebra (S : StarSubalgebra ℂ 𝒜) [IsClosed (S : Set 𝒜)]
    (A : Fin d → S) :
    cliffordSpectrum (fun j ↦ (A j : 𝒜)) = cliffordSpectrum A :=
  cliffordSpectrum_comp_starAlgHom_eq_of_injective (φ := S.subtype) Subtype.val_injective A

private def conjUnitaryStarAlgHom (U : unitary 𝒜) : 𝒜 →⋆ₐ[ℂ] 𝒜 where
  toFun a := U.1 * a * star U.1
  map_one' := by rw [mul_one, U.2.2]
  map_mul' a b := by
    calc U.1 * (a * b) * star U.1
        = U.1 * a * (star U.1 * U.1) * b * star U.1 := by rw [U.2.1, mul_one]; simp only [mul_assoc]
      _ = (U.1 * a * star U.1) * (U.1 * b * star U.1) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, U.2.2]
  map_star' a := by rw [star_mul, star_mul, star_star, mul_assoc]

private lemma conjUnitaryStarAlgHom_injective (U : unitary 𝒜) :
    Function.Injective (conjUnitaryStarAlgHom U) := by
  intro a b hab
  have h : star U.1 * (U.1 * a * star U.1) * U.1 = star U.1 * (U.1 * b * star U.1) * U.1 :=
    congrArg (fun x ↦ star U.1 * x * U.1) hab
  calc a = (star U.1 * U.1) * a * (star U.1 * U.1) := by rw [U.2.1, one_mul, mul_one]
    _ = star U.1 * (U.1 * a * star U.1) * U.1 := by simp only [mul_assoc]
    _ = star U.1 * (U.1 * b * star U.1) * U.1 := h
    _ = (star U.1 * U.1) * b * (star U.1 * U.1) := by simp only [mul_assoc]
    _ = b := by rw [U.2.1, one_mul, mul_one]

/-- Unitary conjugation invariance of the Clifford spectrum in any unital $C^*$-algebra: for
$U \in \mathrm{unitary}\,\mathcal{A}$, $\Lambda(U A_1 U^*, \dots, U A_d U^*) =
\Lambda(A_1, \dots, A_d)$. -/
theorem cliffordSpectrum_conj_unitary (U : unitary 𝒜) (A : Fin d → 𝒜) :
    cliffordSpectrum (fun j ↦ U.1 * A j * star U.1) = cliffordSpectrum A :=
  cliffordSpectrum_comp_starAlgHom_eq_of_injective (conjUnitaryStarAlgHom_injective U) A

/-- Unbundled unitary conjugation invariance of the Clifford spectrum in any unital
$C^*$-algebra. -/
theorem cliffordSpectrum_conj_of_mem_unitary {U : 𝒜} (hU : U ∈ unitary 𝒜) (A : Fin d → 𝒜) :
    cliffordSpectrum (fun j ↦ U * A j * star U) = cliffordSpectrum A :=
  cliffordSpectrum_conj_unitary ⟨U, hU⟩ A

end SpectralLocalizer

end Papers.arxiv_2402_15934
