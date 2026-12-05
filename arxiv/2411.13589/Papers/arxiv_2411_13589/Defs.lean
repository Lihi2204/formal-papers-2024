module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, Chinmay Sharma,
   "Bicomplex Mittag-Leffler Distribution", arXiv:2411.13589, https://arxiv.org/abs/2411.13589.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Normed
public import PaperLib.Algebra.Multicomplex.Perplex
public import Papers.arxiv_2411_13589.ComplexLaplace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Bicomplex Algebra, Idempotent Calculus, and Mittag-Leffler Distribution Definitions

Formalizes Section 1 of Singh and Sharma (`arXiv:2411.13589`), setting up the real bicomplex
algebra `Bicomplex := Multicomplex ℝ 2`, its imaginary and hyperbolic units $i_1, i_2, j$, real
and complex component decompositions, the null cone $\mathbb{NC}$ and canonical orthogonal
idempotents $e_1, e_2$ (Eqs. 1.1–1.2), bicomplex exponential, Gamma, complex-power, and
one-parameter Mittag-Leffler functions (Eqs. 1.3–1.6), and the bicomplex Mittag-Leffler
probability density, moment-generating function, raw moments, mean, and variance
(Eqs. 1.7–1.10), under standard Lean axioms.

## Main declarations

- `Bicomplex`, `i₁`, `i₂`, `j`, `z1Part`, `z2Part`, `rePart`, `imI1`, `imI2`, `imJ`:
  bicomplex algebra, units, complex components $\xi = z_1 + i_2 z_2$, and real components
  $\xi = x_0 + i_1 x_1 + i_2 x_2 + j x_3$.
- `nullCone`, `mem_nullCone_iff_projℂ_eq_zero`, `mem_nullCone_iff_isZeroDivisor`, `e₁`, `e₂`,
  `idem_repr`, `abs_imJ_lt_rePart_iff`: null cone characterization and canonical idempotent
  representation (Eqs. 1.1–1.2).
- `bcGamma`, `bcExp`, `bcCpow`, `bcRpow`, `bcMittagLefflerOne`, `hasSum_bcMittagLefflerOne`:
  bicomplex special functions and power-series expansion (Eqs. 1.3–1.6).
- `bcMLDensity`, `bcMLDensityReal`, `bcMGF`, `bcMGFReal`, `bcRawMoment`, `bcMean`,
  `bcVariance`, `IsValidMLParams`: bicomplex Mittag-Leffler density, MGF, raw moments, mean,
  variance, and Stirling convergence domain (Eqs. 1.7–1.10).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2411_13589

/-! ### 1. Bicomplex Algebra, Units, and Component Decompositions -/

/-- The commutative algebra $\mathbb{T} = \mathbb{C}_2$ of real bicomplex numbers, realized as
`Multicomplex ℝ 2`. -/
abbrev Bicomplex : Type := Multicomplex ℝ 2

/-- First imaginary unit $i_1$ of $\mathbb{T}$ ($i_1^2 = -1$). -/
noncomputable def i₁ : Bicomplex := Multicomplex.unit ℝ 2 0

/-- Second imaginary unit $i_2$ of $\mathbb{T}$ ($i_2^2 = -1$). -/
noncomputable def i₂ : Bicomplex := Multicomplex.unit ℝ 2 1

/-- Hyperbolic unit $j = i_1 i_2$ of $\mathbb{T}$ ($j^2 = 1$). -/
noncomputable def j : Bicomplex := i₁ * i₂

theorem i₁_def : i₁ = Multicomplex.unit ℝ 2 0 := by dsimp [i₁]
theorem i₂_def : i₂ = Multicomplex.unit ℝ 2 1 := by dsimp [i₂]
theorem j_def : j = i₁ * i₂ := by dsimp [j]

@[simp] theorem i₁_sq : i₁ ^ 2 = -1 := by rw [i₁_def, Multicomplex.unit_sq]
@[simp] theorem i₁_mul_i₁ : i₁ * i₁ = -1 := by rw [← sq, i₁_sq]
@[simp] theorem i₂_sq : i₂ ^ 2 = -1 := by rw [i₂_def, Multicomplex.unit_sq]
@[simp] theorem i₂_mul_i₂ : i₂ * i₂ = -1 := by rw [← sq, i₂_sq]
@[simp] theorem i₁_mul_i₂ : i₁ * i₂ = j := j_def.symm
@[simp] theorem i₂_mul_i₁ : i₂ * i₁ = j := by rw [← i₁_mul_i₂, mul_comm]

@[simp]
theorem j_sq : j ^ 2 = 1 := by
  calc
    j ^ 2 = i₁ ^ 2 * i₂ ^ 2 := by rw [j_def]; ring
    _ = (-1) * (-1) := by rw [i₁_sq, i₂_sq]
    _ = 1 := by ring

@[simp] theorem j_mul_j : j * j = 1 := by rw [← sq, j_sq]

theorem i₁_mul_j : i₁ * j = -i₂ := by
  rw [j_def, ← mul_assoc, i₁_mul_i₁, neg_one_mul]

theorem i₂_mul_j : i₂ * j = -i₁ := by
  rw [j_def, mul_left_comm, i₂_mul_i₂, mul_neg_one]

theorem i₁_eq_complexToMulticomplex_I : i₁ = Multicomplex.complexToMulticomplex 1 Complex.I :=
  (Multicomplex.complexToMulticomplex_I 1).symm

theorem i₂_eq_omegaSucc : i₂ = Multicomplex.omegaSucc ℝ 1 :=
  Multicomplex.unit_last 1

/-- First complex coordinate $z_1 \in \mathbb{C}$ in $\xi = z_1 + i_2 z_2$. -/
noncomputable def z1Part (ξ : Bicomplex) : ℂ := Multicomplex.equivComplex ξ.reSucc

/-- Second complex coordinate $z_2 \in \mathbb{C}$ in $\xi = z_1 + i_2 z_2$. -/
noncomputable def z2Part (ξ : Bicomplex) : ℂ := Multicomplex.equivComplex ξ.imSucc

theorem z1Part_def (ξ : Bicomplex) : z1Part ξ = Multicomplex.equivComplex ξ.reSucc := by
  dsimp [z1Part]

theorem z2Part_def (ξ : Bicomplex) : z2Part ξ = Multicomplex.equivComplex ξ.imSucc := by
  dsimp [z2Part]

@[simp] theorem z1Part_zero : z1Part 0 = 0 := by
  rw [z1Part_def, Multicomplex.reSucc_zero, map_zero]
@[simp] theorem z2Part_zero : z2Part 0 = 0 := by
  rw [z2Part_def, Multicomplex.imSucc_zero, map_zero]
@[simp] theorem z1Part_one : z1Part 1 = 1 := by
  rw [z1Part_def, Multicomplex.reSucc_one, map_one]
@[simp] theorem z2Part_one : z2Part 1 = 0 := by
  rw [z2Part_def, Multicomplex.imSucc_one, map_zero]

@[simp]
theorem z1Part_algebraMap (r : ℝ) : z1Part (algebraMap ℝ Bicomplex r) = r := by
  rw [z1Part_def, Multicomplex.reSucc_algebraMap, AlgEquiv.commutes]
  rfl

@[simp]
theorem z2Part_algebraMap (r : ℝ) : z2Part (algebraMap ℝ Bicomplex r) = 0 := by
  rw [z2Part_def, Multicomplex.imSucc_algebraMap, map_zero]

@[simp] theorem z1Part_add (ξ η : Bicomplex) : z1Part (ξ + η) = z1Part ξ + z1Part η := by
  rw [z1Part_def, z1Part_def, z1Part_def, Multicomplex.reSucc_add, map_add]
@[simp] theorem z2Part_add (ξ η : Bicomplex) : z2Part (ξ + η) = z2Part ξ + z2Part η := by
  rw [z2Part_def, z2Part_def, z2Part_def, Multicomplex.imSucc_add, map_add]
@[simp] theorem z1Part_neg (ξ : Bicomplex) : z1Part (-ξ) = -z1Part ξ := by
  rw [z1Part_def, z1Part_def, Multicomplex.reSucc_neg, map_neg]
@[simp] theorem z2Part_neg (ξ : Bicomplex) : z2Part (-ξ) = -z2Part ξ := by
  rw [z2Part_def, z2Part_def, Multicomplex.imSucc_neg, map_neg]
@[simp] theorem z1Part_sub (ξ η : Bicomplex) : z1Part (ξ - η) = z1Part ξ - z1Part η := by
  rw [z1Part_def, z1Part_def, z1Part_def, Multicomplex.reSucc_sub, map_sub]
@[simp] theorem z2Part_sub (ξ η : Bicomplex) : z2Part (ξ - η) = z2Part ξ - z2Part η := by
  rw [z2Part_def, z2Part_def, z2Part_def, Multicomplex.imSucc_sub, map_sub]
@[simp] theorem z1Part_real_smul (r : ℝ) (ξ : Bicomplex) : z1Part (r • ξ) = r • z1Part ξ := by
  rw [z1Part_def, z1Part_def, Multicomplex.reSucc_smul, map_smul]
@[simp] theorem z2Part_real_smul (r : ℝ) (ξ : Bicomplex) : z2Part (r • ξ) = r • z2Part ξ := by
  rw [z2Part_def, z2Part_def, Multicomplex.imSucc_smul, map_smul]

@[simp] theorem z1Part_i₁ : z1Part i₁ = Complex.I := by
  rw [z1Part_def, i₁_def]
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).reSucc = Complex.I
  rw [Multicomplex.unit_castSucc, Multicomplex.reSucc_stepHom, Multicomplex.equivComplex_unit]

@[simp] theorem z2Part_i₁ : z2Part i₁ = 0 := by
  rw [z2Part_def, i₁_def]
  change Multicomplex.equivComplex (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).imSucc = 0
  rw [Multicomplex.unit_castSucc, Multicomplex.imSucc_stepHom, map_zero]
@[simp] theorem z1Part_i₂ : z1Part i₂ = 0 := by
  rw [z1Part_def, i₂_eq_omegaSucc, Multicomplex.reSucc_omegaSucc, map_zero]
@[simp] theorem z2Part_i₂ : z2Part i₂ = 1 := by
  rw [z2Part_def, i₂_eq_omegaSucc, Multicomplex.imSucc_omegaSucc, map_one]

@[simp]
theorem z1Part_complexToMulticomplex (c : ℂ) :
    z1Part (Multicomplex.complexToMulticomplex 1 c) = c := by
  rw [Multicomplex.complexToMulticomplex_re_add_im, ← i₁_def, z1Part_add, z1Part_algebraMap,
    z1Part_real_smul, z1Part_i₁, Complex.real_smul, Complex.re_add_im]

@[simp]
theorem z2Part_complexToMulticomplex (c : ℂ) :
    z2Part (Multicomplex.complexToMulticomplex 1 c) = 0 := by
  rw [Multicomplex.complexToMulticomplex_re_add_im, ← i₁_def, z2Part_add, z2Part_algebraMap,
    z2Part_real_smul, z2Part_i₁, smul_zero, add_zero]

theorem z1Part_mul (ξ η : Bicomplex) :
    z1Part (ξ * η) = z1Part ξ * z1Part η - z2Part ξ * z2Part η := by
  rw [z1Part_def, z1Part_def, z1Part_def, z2Part_def, z2Part_def, Multicomplex.reSucc_mul,
    map_sub, map_mul, map_mul]

theorem z2Part_mul (ξ η : Bicomplex) :
    z2Part (ξ * η) = z1Part ξ * z2Part η + z2Part ξ * z1Part η := by
  rw [z2Part_def, z1Part_def, z1Part_def, z2Part_def, z2Part_def, Multicomplex.imSucc_mul,
    map_add, map_mul, map_mul]

@[simp] theorem z1Part_j : z1Part j = 0 := by
  rw [j_def, z1Part_mul, z1Part_i₁, z1Part_i₂, z2Part_i₁, z2Part_i₂]; ring
@[simp] theorem z2Part_j : z2Part j = Complex.I := by
  rw [j_def, z2Part_mul, z1Part_i₁, z1Part_i₂, z2Part_i₁, z2Part_i₂]; ring

/-- Two bicomplex numbers are equal iff their complex components $(z_1, z_2)$ agree. -/
theorem bicomplex_ext_iff {ξ η : Bicomplex} :
    ξ = η ↔ z1Part ξ = z1Part η ∧ z2Part ξ = z2Part η := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← Multicomplex.mkSucc_reSucc_imSucc ξ, ← Multicomplex.mkSucc_reSucc_imSucc η,
      Multicomplex.equivComplex.injective h1, Multicomplex.equivComplex.injective h2]

/-- Decomposition $\xi = z_1 + i_2 z_2$ into complex components. -/
theorem eq_z1Part_add_i₂_mul_z2Part (ξ : Bicomplex) :
    ξ = Multicomplex.complexToMulticomplex 1 (z1Part ξ) +
      i₂ * Multicomplex.complexToMulticomplex 1 (z2Part ξ) := by
  rw [bicomplex_ext_iff]
  simp [z1Part_mul, z2Part_mul]

/-- Real scalar part $x_0 = \mathrm{Re}(\xi)$ in $\xi = x_0 + i_1 x_1 + i_2 x_2 + j x_3$. -/
noncomputable def rePart (ξ : Bicomplex) : ℝ := (z1Part ξ).re

/-- Coefficient $x_1 = \mathrm{Im}_{i_1}(\xi)$ of $i_1$. -/
noncomputable def imI1 (ξ : Bicomplex) : ℝ := (z1Part ξ).im

/-- Coefficient $x_2 = \mathrm{Im}_{i_2}(\xi)$ of $i_2$. -/
noncomputable def imI2 (ξ : Bicomplex) : ℝ := (z2Part ξ).re

/-- Coefficient $x_3 = \mathrm{Im}_j(\xi)$ of $j = i_1 i_2$. -/
noncomputable def imJ (ξ : Bicomplex) : ℝ := (z2Part ξ).im

theorem rePart_def (ξ : Bicomplex) : rePart ξ = (z1Part ξ).re := by dsimp [rePart]
theorem imI1_def (ξ : Bicomplex) : imI1 ξ = (z1Part ξ).im := by dsimp [imI1]
theorem imI2_def (ξ : Bicomplex) : imI2 ξ = (z2Part ξ).re := by dsimp [imI2]
theorem imJ_def (ξ : Bicomplex) : imJ ξ = (z2Part ξ).im := by dsimp [imJ]

@[simp] theorem rePart_zero : rePart 0 = 0 := by simp [rePart_def]
@[simp] theorem imI1_zero : imI1 0 = 0 := by simp [imI1_def]
@[simp] theorem imI2_zero : imI2 0 = 0 := by simp [imI2_def]
@[simp] theorem imJ_zero : imJ 0 = 0 := by simp [imJ_def]
@[simp] theorem rePart_one : rePart 1 = 1 := by simp [rePart_def]
@[simp] theorem imI1_one : imI1 1 = 0 := by simp [imI1_def]
@[simp] theorem imI2_one : imI2 1 = 0 := by simp [imI2_def]
@[simp] theorem imJ_one : imJ 1 = 0 := by simp [imJ_def]
@[simp] theorem rePart_i₁ : rePart i₁ = 0 := by simp [rePart_def]
@[simp] theorem imI1_i₁ : imI1 i₁ = 1 := by simp [imI1_def]
@[simp] theorem imI2_i₁ : imI2 i₁ = 0 := by simp [imI2_def]
@[simp] theorem imJ_i₁ : imJ i₁ = 0 := by simp [imJ_def]
@[simp] theorem rePart_i₂ : rePart i₂ = 0 := by simp [rePart_def]
@[simp] theorem imI1_i₂ : imI1 i₂ = 0 := by simp [imI1_def]
@[simp] theorem imI2_i₂ : imI2 i₂ = 1 := by simp [imI2_def]
@[simp] theorem imJ_i₂ : imJ i₂ = 0 := by simp [imJ_def]
@[simp] theorem rePart_j : rePart j = 0 := by simp [rePart_def]
@[simp] theorem imI1_j : imI1 j = 0 := by simp [imI1_def]
@[simp] theorem imI2_j : imI2 j = 0 := by simp [imI2_def]
@[simp] theorem imJ_j : imJ j = 1 := by simp [imJ_def]
@[simp] theorem rePart_algebraMap (r : ℝ) : rePart (algebraMap ℝ Bicomplex r) = r := by
  simp [rePart_def]
@[simp] theorem imI1_algebraMap (r : ℝ) : imI1 (algebraMap ℝ Bicomplex r) = 0 := by
  simp [imI1_def]
@[simp] theorem imI2_algebraMap (r : ℝ) : imI2 (algebraMap ℝ Bicomplex r) = 0 := by
  simp [imI2_def]
@[simp] theorem imJ_algebraMap (r : ℝ) : imJ (algebraMap ℝ Bicomplex r) = 0 := by
  simp [imJ_def]
@[simp] theorem rePart_add (ξ η : Bicomplex) : rePart (ξ + η) = rePart ξ + rePart η := by
  simp [rePart_def]
@[simp] theorem imI1_add (ξ η : Bicomplex) : imI1 (ξ + η) = imI1 ξ + imI1 η := by
  simp [imI1_def]
@[simp] theorem imI2_add (ξ η : Bicomplex) : imI2 (ξ + η) = imI2 ξ + imI2 η := by
  simp [imI2_def]
@[simp] theorem imJ_add (ξ η : Bicomplex) : imJ (ξ + η) = imJ ξ + imJ η := by
  simp [imJ_def]
@[simp] theorem rePart_neg (ξ : Bicomplex) : rePart (-ξ) = -rePart ξ := by simp [rePart_def]
@[simp] theorem imI1_neg (ξ : Bicomplex) : imI1 (-ξ) = -imI1 ξ := by simp [imI1_def]
@[simp] theorem imI2_neg (ξ : Bicomplex) : imI2 (-ξ) = -imI2 ξ := by simp [imI2_def]
@[simp] theorem imJ_neg (ξ : Bicomplex) : imJ (-ξ) = -imJ ξ := by simp [imJ_def]
@[simp] theorem rePart_sub (ξ η : Bicomplex) : rePart (ξ - η) = rePart ξ - rePart η := by
  simp [rePart_def]
@[simp] theorem imI1_sub (ξ η : Bicomplex) : imI1 (ξ - η) = imI1 ξ - imI1 η := by
  simp [imI1_def]
@[simp] theorem imI2_sub (ξ η : Bicomplex) : imI2 (ξ - η) = imI2 ξ - imI2 η := by
  simp [imI2_def]
@[simp] theorem imJ_sub (ξ η : Bicomplex) : imJ (ξ - η) = imJ ξ - imJ η := by
  simp [imJ_def]
@[simp] theorem rePart_real_smul (r : ℝ) (ξ : Bicomplex) : rePart (r • ξ) = r * rePart ξ := by
  simp [rePart_def]
@[simp] theorem imI1_real_smul (r : ℝ) (ξ : Bicomplex) : imI1 (r • ξ) = r * imI1 ξ := by
  simp [imI1_def]
@[simp] theorem imI2_real_smul (r : ℝ) (ξ : Bicomplex) : imI2 (r • ξ) = r * imI2 ξ := by
  simp [imI2_def]
@[simp] theorem imJ_real_smul (r : ℝ) (ξ : Bicomplex) : imJ (r • ξ) = r * imJ ξ := by
  simp [imJ_def]

/-- Reconstruction $\xi = x_0 + i_1 x_1 + i_2 x_2 + j x_3$ from real components. -/
theorem eq_rePart_add_units (ξ : Bicomplex) :
    ξ = algebraMap ℝ Bicomplex (rePart ξ) + imI1 ξ • i₁ + imI2 ξ • i₂ + imJ ξ • j := by
  rw [bicomplex_ext_iff]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp [rePart_def, imI1_def, imI2_def, imJ_def]

/-! ### 2. Null Cone and Canonical Orthogonal Idempotents (Eqs. 1.1–1.2) -/

/-- Null cone $\mathbb{NC} = \{\xi = z_1 + i_2 z_2 \in \mathbb{T} \mid z_1^2 + z_2^2 = 0\}$. -/
def nullCone : Set Bicomplex := {ξ | z1Part ξ ^ 2 + z2Part ξ ^ 2 = 0}

theorem nullCone_def : nullCone = {ξ | z1Part ξ ^ 2 + z2Part ξ ^ 2 = 0} := by
  dsimp [nullCone]

@[simp]
theorem mem_nullCone_iff (ξ : Bicomplex) : ξ ∈ nullCone ↔ z1Part ξ ^ 2 + z2Part ξ ^ 2 = 0 := by
  rw [nullCone_def]; rfl

/-- First canonical orthogonal idempotent $e_1 = \frac{1 + j}{2}$ of $\mathbb{T}$. -/
noncomputable def e₁ : Bicomplex := Multicomplex.canonIdem ℝ 1 0

/-- Second canonical orthogonal idempotent $e_2 = \frac{1 - j}{2}$ of $\mathbb{T}$. -/
noncomputable def e₂ : Bicomplex := Multicomplex.canonIdem ℝ 1 1

theorem e₁_def : e₁ = Multicomplex.canonIdem ℝ 1 0 := by dsimp [e₁]
theorem e₂_def : e₂ = Multicomplex.canonIdem ℝ 1 1 := by dsimp [e₂]

@[simp] theorem projℂ_zero_e₁ : Multicomplex.projℂ 1 0 e₁ = 1 := by
  rw [e₁_def, Multicomplex.projℂ_canonIdem]; simp
@[simp] theorem projℂ_one_e₁ : Multicomplex.projℂ 1 1 e₁ = 0 := by
  rw [e₁_def, Multicomplex.projℂ_canonIdem]; simp
@[simp] theorem projℂ_zero_e₂ : Multicomplex.projℂ 1 0 e₂ = 0 := by
  rw [e₂_def, Multicomplex.projℂ_canonIdem]; simp
@[simp] theorem projℂ_one_e₂ : Multicomplex.projℂ 1 1 e₂ = 1 := by
  rw [e₂_def, Multicomplex.projℂ_canonIdem]; simp
@[simp] theorem norm_e₁ : ‖e₁‖ = 1 := by rw [e₁_def]; exact Multicomplex.norm_canonIdem 1 0
@[simp] theorem norm_e₂ : ‖e₂‖ = 1 := by rw [e₂_def]; exact Multicomplex.norm_canonIdem 1 1

theorem projℂ_algebraMap (k : Fin 2) (r : ℝ) :
    Multicomplex.projℂ 1 k (algebraMap ℝ Bicomplex r) = (r : ℂ) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ Bicomplex r, (Multicomplex.projℂ 1 k).commutes]
  simp

@[simp]
theorem projℂ_real_smul (k : Fin 2) (r : ℝ) (ξ : Bicomplex) :
    Multicomplex.projℂ 1 k (r • ξ) = (r : ℂ) * Multicomplex.projℂ 1 k ξ := by
  rw [Algebra.smul_def, map_mul, projℂ_algebraMap]

/-- Eq. (1.2), first component: $\xi_1 = z_1 - i_1 z_2$. -/
theorem projℂ_zero_eq (ξ : Bicomplex) :
    Multicomplex.projℂ 1 0 ξ = z1Part ξ - Complex.I * z2Part ξ := by
  rw [Multicomplex.projℂ_apply]
  change Multicomplex.equivComplex
    (Multicomplex.canonAlgEquiv ℝ 0 (Multicomplex.stdEquivProd ℝ 0 ξ).1 0) = _
  rw [Multicomplex.canonAlgEquiv_zero_apply, Multicomplex.stdEquivProd_apply, map_sub, map_mul,
    Multicomplex.equivComplex_omegaSucc, z1Part_def, z2Part_def]

/-- Eq. (1.2), second component: $\xi_2 = z_1 + i_1 z_2$. -/
theorem projℂ_one_eq (ξ : Bicomplex) :
    Multicomplex.projℂ 1 1 ξ = z1Part ξ + Complex.I * z2Part ξ := by
  rw [Multicomplex.projℂ_apply]
  change Multicomplex.equivComplex
    (Multicomplex.canonAlgEquiv ℝ 0 (Multicomplex.stdEquivProd ℝ 0 ξ).2 0) = _
  rw [Multicomplex.canonAlgEquiv_zero_apply, Multicomplex.stdEquivProd_apply, map_add, map_mul,
    Multicomplex.equivComplex_omegaSucc, z1Part_def, z2Part_def]

/-- Two bicomplex numbers are equal iff their canonical complex projections agree. -/
theorem bicomplex_eq_iff_projℂ {ξ η : Bicomplex} :
    ξ = η ↔ Multicomplex.projℂ 1 0 ξ = Multicomplex.projℂ 1 0 η ∧
      Multicomplex.projℂ 1 1 ξ = Multicomplex.projℂ 1 1 η := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply (Multicomplex.canonComplexEquiv 1).injective
    funext k
    fin_cases k
    · exact h0
    · exact h1

/-- Explicit formula $e_1 = \frac{1 + j}{2}$. -/
theorem e₁_eq : e₁ = (2 : ℝ)⁻¹ • (1 + j) := by
  rw [bicomplex_eq_iff_projℂ, projℂ_zero_e₁, projℂ_one_e₁]
  simp only [projℂ_real_smul, map_add, map_one, projℂ_zero_eq, projℂ_one_eq,
    z1Part_j, z2Part_j, zero_sub, zero_add, Complex.I_mul_I]
  constructor <;> norm_num

/-- Explicit formula $e_2 = \frac{1 - j}{2}$. -/
theorem e₂_eq : e₂ = (2 : ℝ)⁻¹ • (1 - j) := by
  rw [bicomplex_eq_iff_projℂ, projℂ_zero_e₂, projℂ_one_e₂]
  simp only [projℂ_real_smul, map_sub, map_one, projℂ_zero_eq, projℂ_one_eq,
    z1Part_j, z2Part_j, zero_sub, zero_add, Complex.I_mul_I]
  constructor <;> norm_num

/-- Eq. (1.1), orthogonality: $e_1 e_2 = 0$. -/
@[simp] theorem e₁_mul_e₂ : e₁ * e₂ = 0 := by
  rw [bicomplex_eq_iff_projℂ]; simp
@[simp] theorem e₂_mul_e₁ : e₂ * e₁ = 0 := by rw [mul_comm, e₁_mul_e₂]
/-- Eq. (1.1), completeness: $e_1 + e_2 = 1$. -/
@[simp] theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  rw [bicomplex_eq_iff_projℂ]; simp
@[simp] theorem e₂_add_e₁ : e₂ + e₁ = 1 := by rw [add_comm, e₁_add_e₂]
/-- Eq. (1.1), first idempotence: $e_1^2 = e_1$. -/
@[simp] theorem e₁_sq : e₁ ^ 2 = e₁ := by
  rw [bicomplex_eq_iff_projℂ]; simp
/-- Eq. (1.1), second idempotence: $e_2^2 = e_2$. -/
@[simp] theorem e₂_sq : e₂ ^ 2 = e₂ := by
  rw [bicomplex_eq_iff_projℂ]; simp
@[simp] theorem e₁_mul_e₁ : e₁ * e₁ = e₁ := by rw [← sq, e₁_sq]
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by rw [← sq, e₂_sq]

/-- Eq. (1.2): unique idempotent representation $\xi = \xi_1 e_1 + \xi_2 e_2$. -/
theorem idem_repr (ξ : Bicomplex) :
    ξ = Multicomplex.projℂ 1 0 ξ • e₁ + Multicomplex.projℂ 1 1 ξ • e₂ := by
  simpa [Fin.sum_univ_two, e₁_def, e₂_def] using Multicomplex.canonIdem_repr 1 ξ

/-- Multiplication in canonical idempotent coordinates. -/
theorem mul_eq_idem (ξ η : Bicomplex) :
    ξ * η = (Multicomplex.projℂ 1 0 ξ * Multicomplex.projℂ 1 0 η) • e₁ +
      (Multicomplex.projℂ 1 1 ξ * Multicomplex.projℂ 1 1 η) • e₂ := by
  rw [bicomplex_eq_iff_projℂ]; simp

/-- An element belongs to the null cone iff at least one idempotent coordinate vanishes. -/
theorem mem_nullCone_iff_projℂ_eq_zero (ξ : Bicomplex) :
    ξ ∈ nullCone ↔ Multicomplex.projℂ 1 0 ξ = 0 ∨ Multicomplex.projℂ 1 1 ξ = 0 := by
  rw [mem_nullCone_iff, projℂ_zero_eq, projℂ_one_eq, ← mul_eq_zero]
  have hfac : (z1Part ξ - Complex.I * z2Part ξ) * (z1Part ξ + Complex.I * z2Part ξ) =
      z1Part ξ ^ 2 + z2Part ξ ^ 2 := by
    calc
      (z1Part ξ - Complex.I * z2Part ξ) * (z1Part ξ + Complex.I * z2Part ξ)
          = z1Part ξ ^ 2 - (Complex.I * Complex.I) * z2Part ξ ^ 2 := by ring
      _ = z1Part ξ ^ 2 + z2Part ξ ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [hfac]

/-- An element belongs to the null cone iff it is a zero divisor in $\mathbb{T}$. -/
theorem mem_nullCone_iff_isZeroDivisor (ξ : Bicomplex) :
    ξ ∈ nullCone ↔ ∃ ζ : Bicomplex, ζ ≠ 0 ∧ ξ * ζ = 0 := by
  rw [mem_nullCone_iff_projℂ_eq_zero, Multicomplex.isZeroDivisor_iff_exists_projℂ_eq_zero 1 ξ]
  exact (Fin.exists_fin_two (p := fun k : Fin 2 ↦ Multicomplex.projℂ 1 k ξ = 0)).symm

/-- Equivalence between $|Im_j(\alpha)| < Re(\alpha)$ and positive real parts of both
idempotent components $\alpha_1, \alpha_2$. -/
theorem abs_imJ_lt_rePart_iff (α : Bicomplex) :
    |imJ α| < rePart α ↔
      0 < (Multicomplex.projℂ 1 0 α).re ∧ 0 < (Multicomplex.projℂ 1 1 α).re := by
  rw [abs_lt, projℂ_zero_eq, projℂ_one_eq]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, sub_neg_eq_add, rePart_def, imJ_def]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-! ### 3. Bicomplex Special Functions (Eqs. 1.3–1.6) -/

/-- Bicomplex Gamma function $\Gamma(\xi) = \Gamma(\xi_1) e_1 + \Gamma(\xi_2) e_2$. -/
noncomputable def bcGamma (ξ : Bicomplex) : Bicomplex :=
  Multicomplex.evalFunc 1 Complex.Gamma ξ

/-- Bicomplex exponential function $\mathrm{e}^{\xi} = \mathrm{e}^{\xi_1} e_1 +
\mathrm{e}^{\xi_2} e_2$. -/
noncomputable def bcExp (ξ : Bicomplex) : Bicomplex :=
  Multicomplex.evalFunc 1 Complex.exp ξ

/-- Bicomplex power $\xi^{\alpha} = \xi_1^{\alpha_1} e_1 + \xi_2^{\alpha_2} e_2$ via the
principal complex branch in each idempotent component. -/
noncomputable def bcCpow (ξ α : Bicomplex) : Bicomplex :=
  (Multicomplex.projℂ 1 0 ξ ^ Multicomplex.projℂ 1 0 α) • e₁ +
    (Multicomplex.projℂ 1 1 ξ ^ Multicomplex.projℂ 1 1 α) • e₂

/-- Positive-real-base bicomplex power $t^{\alpha} = t^{\alpha_1} e_1 + t^{\alpha_2} e_2$ for
$t \in \mathbb{R}$ and $\alpha \in \mathbb{T}$. -/
noncomputable def bcRpow (t : ℝ) (α : Bicomplex) : Bicomplex :=
  ((t : ℂ) ^ Multicomplex.projℂ 1 0 α) • e₁ + ((t : ℂ) ^ Multicomplex.projℂ 1 1 α) • e₂

/-- One-parameter bicomplex Mittag-Leffler function
$\mathbb{E}_{\alpha}(\xi) = E_{\alpha_1}(\xi_1) e_1 + E_{\alpha_2}(\xi_2) e_2$
(Eqs. 1.3–1.6). -/
noncomputable def bcMittagLefflerOne (α ξ : Bicomplex) : Bicomplex :=
  Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α) (Multicomplex.projℂ 1 0 ξ) • e₁ +
    Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α) (Multicomplex.projℂ 1 1 ξ) • e₂

theorem bcGamma_def (ξ : Bicomplex) : bcGamma ξ = Multicomplex.evalFunc 1 Complex.Gamma ξ := by
  dsimp [bcGamma]

theorem bcExp_def (ξ : Bicomplex) : bcExp ξ = Multicomplex.evalFunc 1 Complex.exp ξ := by
  dsimp [bcExp]

theorem bcCpow_def (ξ α : Bicomplex) :
    bcCpow ξ α = (Multicomplex.projℂ 1 0 ξ ^ Multicomplex.projℂ 1 0 α) • e₁ +
      (Multicomplex.projℂ 1 1 ξ ^ Multicomplex.projℂ 1 1 α) • e₂ := by
  dsimp [bcCpow]

theorem bcRpow_def (t : ℝ) (α : Bicomplex) :
    bcRpow t α = ((t : ℂ) ^ Multicomplex.projℂ 1 0 α) • e₁ +
      ((t : ℂ) ^ Multicomplex.projℂ 1 1 α) • e₂ := by
  dsimp [bcRpow]

theorem bcMittagLefflerOne_def (α ξ : Bicomplex) :
    bcMittagLefflerOne α ξ =
      Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α) (Multicomplex.projℂ 1 0 ξ) • e₁ +
        Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α)
          (Multicomplex.projℂ 1 1 ξ) • e₂ := by
  dsimp [bcMittagLefflerOne]

@[simp]
theorem projℂ_bcGamma (k : Fin 2) (ξ : Bicomplex) :
    Multicomplex.projℂ 1 k (bcGamma ξ) = Complex.Gamma (Multicomplex.projℂ 1 k ξ) := by
  rw [bcGamma_def, Multicomplex.projℂ_evalFunc]

@[simp]
theorem projℂ_bcExp (k : Fin 2) (ξ : Bicomplex) :
    Multicomplex.projℂ 1 k (bcExp ξ) = Complex.exp (Multicomplex.projℂ 1 k ξ) := by
  rw [bcExp_def, Multicomplex.projℂ_evalFunc]

@[simp]
theorem projℂ_bcCpow (k : Fin 2) (ξ α : Bicomplex) :
    Multicomplex.projℂ 1 k (bcCpow ξ α) =
      Multicomplex.projℂ 1 k ξ ^ Multicomplex.projℂ 1 k α := by
  rw [bcCpow_def]; fin_cases k <;> simp

@[simp]
theorem projℂ_bcRpow (k : Fin 2) (t : ℝ) (α : Bicomplex) :
    Multicomplex.projℂ 1 k (bcRpow t α) = (t : ℂ) ^ Multicomplex.projℂ 1 k α := by
  rw [bcRpow_def]; fin_cases k <;> simp

@[simp]
theorem projℂ_bcMittagLefflerOne (k : Fin 2) (α ξ : Bicomplex) :
    Multicomplex.projℂ 1 k (bcMittagLefflerOne α ξ) =
      Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α) (Multicomplex.projℂ 1 k ξ) := by
  rw [bcMittagLefflerOne_def]; fin_cases k <;> simp

@[simp] theorem bcExp_zero : bcExp 0 = 1 := by
  rw [bicomplex_eq_iff_projℂ]; simp

theorem bcExp_add (ξ η : Bicomplex) : bcExp (ξ + η) = bcExp ξ * bcExp η := by
  rw [bicomplex_eq_iff_projℂ]; simp [Complex.exp_add]

@[simp]
theorem bcExp_algebraMap (t : ℝ) :
    bcExp (algebraMap ℝ Bicomplex t) = algebraMap ℝ Bicomplex (Real.exp t) := by
  rw [bicomplex_eq_iff_projℂ]; simp [Complex.ofReal_exp]

theorem bcExp_eq_idem (ξ : Bicomplex) :
    bcExp ξ = Complex.exp (Multicomplex.projℂ 1 0 ξ) • e₁ +
      Complex.exp (Multicomplex.projℂ 1 1 ξ) • e₂ := by
  rw [bicomplex_eq_iff_projℂ]; simp

theorem bcGamma_eq_idem (ξ : Bicomplex) :
    bcGamma ξ = Complex.Gamma (Multicomplex.projℂ 1 0 ξ) • e₁ +
      Complex.Gamma (Multicomplex.projℂ 1 1 ξ) • e₂ := by
  rw [bicomplex_eq_iff_projℂ]; simp

@[simp]
theorem bcCpow_algebraMap (t : ℝ) (α : Bicomplex) :
    bcCpow (algebraMap ℝ Bicomplex t) α = bcRpow t α := by
  rw [bicomplex_eq_iff_projℂ]; simp

theorem bcCpow_algebraMap_of_pos {t : ℝ} (ht : 0 < t) (α : Bicomplex) :
    bcCpow (algebraMap ℝ Bicomplex t) α = bcRpow t α := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [bicomplex_eq_iff_projℂ]
  simp [Complex.cpow_def_of_ne_zero ht_ne]

theorem bcRpow_natCast {t : ℝ} (ht : 0 < t) (α : Bicomplex) (k : ℕ) :
    bcRpow t α ^ k = bcRpow t (α * (k : ℕ)) := by
  have _ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [bicomplex_eq_iff_projℂ]
  simp [← Complex.cpow_nat_mul, mul_comm]

/-- Eq. (1.4): idempotent representation
$\mathbb{E}_{\alpha}(\xi) = E_{\alpha_1}(\xi_1) e_1 + E_{\alpha_2}(\xi_2) e_2$. -/
theorem bcMittagLefflerOne_eq_idem (α ξ : Bicomplex) :
    bcMittagLefflerOne α ξ =
      Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α) (Multicomplex.projℂ 1 0 ξ) • e₁ +
        Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α) (Multicomplex.projℂ 1 1 ξ) • e₂ :=
  bcMittagLefflerOne_def α ξ

/-- Eq. (1.3): convergent bicomplex power series
$\mathbb{E}_{\alpha}(\xi) = \sum_{k=0}^{\infty} \xi^k \Gamma(\alpha k + 1)^{-1}$ whenever
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$. -/
theorem hasSum_bcMittagLefflerOne {α : Bicomplex} (hα : |imJ α| < rePart α) (ξ : Bicomplex) :
    HasSum (fun k : ℕ ↦ ξ ^ k * Ring.inverse (bcGamma (α * (k : ℕ) + 1)))
      (bcMittagLefflerOne α ξ) := by
  obtain ⟨hα0, hα1⟩ := (abs_imJ_lt_rePart_iff α).mp hα
  have hs0 : HasSum
      (fun k : ℕ ↦ (Multicomplex.projℂ 1 0 ξ ^ k /
        Complex.Gamma (Multicomplex.projℂ 1 0 α * k + 1)) • e₁)
      (Complex.mittagLefflerOne (Multicomplex.projℂ 1 0 α) (Multicomplex.projℂ 1 0 ξ) • e₁) :=
    (Complex.hasSum_mittagLeffler hα0 1 (Multicomplex.projℂ 1 0 ξ)).smul_const e₁
  have hs1 : HasSum
      (fun k : ℕ ↦ (Multicomplex.projℂ 1 1 ξ ^ k /
        Complex.Gamma (Multicomplex.projℂ 1 1 α * k + 1)) • e₂)
      (Complex.mittagLefflerOne (Multicomplex.projℂ 1 1 α) (Multicomplex.projℂ 1 1 ξ) • e₂) :=
    (Complex.hasSum_mittagLeffler hα1 1 (Multicomplex.projℂ 1 1 ξ)).smul_const e₂
  refine (hs0.add hs1).congr_fun fun k ↦ ?_
  have hGamma_ne : ∀ i : Fin (2 ^ 1),
      Multicomplex.projℂ 1 i (bcGamma (α * (k : ℕ) + 1)) ≠ 0 := by
    intro i
    rw [projℂ_bcGamma]
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have hi : 0 < (Multicomplex.projℂ 1 i α).re := by
      fin_cases i
      · exact hα0
      · exact hα1
    simp only [map_add, map_mul, map_natCast, map_one, Complex.add_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
    positivity
  rw [Multicomplex.ringInverse_eq_sum_canonIdem 1 hGamma_ne]
  change ξ ^ k * ∑ i : Fin 2,
      (Multicomplex.projℂ 1 i (bcGamma (α * (k : ℕ) + 1)))⁻¹ • Multicomplex.canonIdem ℝ 1 i = _
  rw [Fin.sum_univ_two, bicomplex_eq_iff_projℂ]
  simp [e₁_def, e₂_def, div_eq_mul_inv]

/-! ### 4. Bicomplex Mittag-Leffler Distribution, MGF, and Moments (Eqs. 1.7–1.10) -/

/-- Eq. (1.7): bicomplex Mittag-Leffler density function
$F(\xi) = (1 + a)\mathrm{e}^{-\xi}\mathbb{E}_{\alpha}(-a\xi^{\alpha})$. -/
noncomputable def bcMLDensity (a α ξ : Bicomplex) : Bicomplex :=
  (1 + a) * bcExp (-ξ) * bcMittagLefflerOne α (-a * bcCpow ξ α)

/-- Restriction of the bicomplex Mittag-Leffler density to the positive real axis
$t \mapsto (1 + a)\mathrm{e}^{-t}\mathbb{E}_{\alpha}(-a t^{\alpha})$. -/
noncomputable def bcMLDensityReal (a α : Bicomplex) (t : ℝ) : Bicomplex :=
  (1 + a) * Real.exp (-t) • bcMittagLefflerOne α (-a * bcRpow t α)

theorem bcMLDensity_def (a α ξ : Bicomplex) :
    bcMLDensity a α ξ = (1 + a) * bcExp (-ξ) * bcMittagLefflerOne α (-a * bcCpow ξ α) := by
  dsimp [bcMLDensity]

theorem bcMLDensityReal_def (a α : Bicomplex) (t : ℝ) :
    bcMLDensityReal a α t =
      (1 + a) * Real.exp (-t) • bcMittagLefflerOne α (-a * bcRpow t α) := by
  dsimp [bcMLDensityReal]

@[simp]
theorem bcMLDensity_algebraMap (a α : Bicomplex) (t : ℝ) :
    bcMLDensity a α (algebraMap ℝ Bicomplex t) = bcMLDensityReal a α t := by
  rw [bcMLDensity_def, bcMLDensityReal_def, ← map_neg, bcExp_algebraMap, bcCpow_algebraMap,
    Algebra.smul_def, mul_assoc, mul_comm (algebraMap ℝ Bicomplex (Real.exp (-t)))]

theorem bcMLDensity_algebraMap_of_pos (a α : Bicomplex) {t : ℝ} (ht : 0 < t) :
    bcMLDensity a α (algebraMap ℝ Bicomplex t) = bcMLDensityReal a α t := by
  rw [bcMLDensity_def, bcMLDensityReal_def, ← map_neg, bcExp_algebraMap,
    bcCpow_algebraMap_of_pos ht, Algebra.smul_def, mul_assoc,
    mul_comm (algebraMap ℝ Bicomplex (Real.exp (-t)))]

@[simp]
theorem projℂ_bcMLDensity (k : Fin 2) (a α ξ : Bicomplex) :
    Multicomplex.projℂ 1 k (bcMLDensity a α ξ) =
      (1 + Multicomplex.projℂ 1 k a) * Complex.exp (-Multicomplex.projℂ 1 k ξ) *
        Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
          (-Multicomplex.projℂ 1 k a *
            (Multicomplex.projℂ 1 k ξ ^ Multicomplex.projℂ 1 k α)) := by
  rw [bcMLDensity_def]; simp

@[simp]
theorem projℂ_bcMLDensityReal (k : Fin 2) (a α : Bicomplex) (t : ℝ) :
    Multicomplex.projℂ 1 k (bcMLDensityReal a α t) =
      (1 + Multicomplex.projℂ 1 k a) * Complex.exp (-(t : ℂ)) *
        Complex.mittagLefflerOne (Multicomplex.projℂ 1 k α)
          (-Multicomplex.projℂ 1 k a * (t : ℂ) ^ Multicomplex.projℂ 1 k α) := by
  rw [bcMLDensityReal_def]
  simp [Complex.ofReal_exp]
  ring

/-- Eqs. (1.8)–(1.9): bicomplex moment-generating function on $(0, \infty)$,
$M_{\xi}(t) = \int_0^{\infty} \mathrm{e}^{x t} F(x)\,dx$. -/
noncomputable def bcMGF (a α t : Bicomplex) : Bicomplex :=
  ∫ x in Set.Ioi (0 : ℝ), bcExp (algebraMap ℝ Bicomplex x * t) * bcMLDensityReal a α x

/-- Bicomplex moment-generating function evaluated at a real argument $t \in \mathbb{R}$. -/
noncomputable def bcMGFReal (a α : Bicomplex) (t : ℝ) : Bicomplex :=
  bcMGF a α (algebraMap ℝ Bicomplex t)

/-- Eq. (1.10): $r$-th raw moment about the origin on $(0, \infty)$,
$\mu_r' = \int_0^{\infty} x^r F(x)\,dx$. -/
noncomputable def bcRawMoment (a α : Bicomplex) (r : ℕ) : Bicomplex :=
  ∫ x in Set.Ioi (0 : ℝ), (x ^ r : ℝ) • bcMLDensityReal a α x

/-- Mean $\mu_1'$ of the bicomplex Mittag-Leffler distribution. -/
noncomputable def bcMean (a α : Bicomplex) : Bicomplex :=
  bcRawMoment a α 1

/-- Variance $\mu_2' - (\mu_1')^2$ of the bicomplex Mittag-Leffler distribution. -/
noncomputable def bcVariance (a α : Bicomplex) : Bicomplex :=
  bcRawMoment a α 2 - bcMean a α ^ 2

theorem bcMGF_def (a α t : Bicomplex) :
    bcMGF a α t =
      ∫ x in Set.Ioi (0 : ℝ),
        bcExp (algebraMap ℝ Bicomplex x * t) * bcMLDensityReal a α x := by
  dsimp [bcMGF]

theorem bcMGFReal_def (a α : Bicomplex) (t : ℝ) :
    bcMGFReal a α t = bcMGF a α (algebraMap ℝ Bicomplex t) := by
  dsimp [bcMGFReal]

theorem bcRawMoment_def (a α : Bicomplex) (r : ℕ) :
    bcRawMoment a α r = ∫ x in Set.Ioi (0 : ℝ), (x ^ r : ℝ) • bcMLDensityReal a α x := by
  dsimp [bcRawMoment]

theorem bcMean_def (a α : Bicomplex) : bcMean a α = bcRawMoment a α 1 := by
  dsimp [bcMean]

theorem bcVariance_def (a α : Bicomplex) :
    bcVariance a α = bcRawMoment a α 2 - bcMean a α ^ 2 := by
  dsimp [bcVariance]

/-- Stirling convergence parameter domain for the bicomplex Mittag-Leffler distribution on
$(0, \infty)$: $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and
$\|a_k\|\,\mathrm{laplaceRadius}(\alpha_k) < 1$ in both idempotent components $k = 0, 1$. -/
def IsValidMLParams (a α : Bicomplex) : Prop :=
  |imJ α| < rePart α ∧
    ∀ k : Fin 2, ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) < 1

theorem isValidMLParams_def (a α : Bicomplex) :
    IsValidMLParams a α ↔
      |imJ α| < rePart α ∧
        ∀ k : Fin 2,
          ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) < 1 := by
  dsimp [IsValidMLParams]
  exact Iff.rfl

@[simp]
theorem isValidMLParams_iff (a α : Bicomplex) :
    IsValidMLParams a α ↔
      (0 < (Multicomplex.projℂ 1 0 α).re ∧ 0 < (Multicomplex.projℂ 1 1 α).re) ∧
        ‖Multicomplex.projℂ 1 0 a‖ * laplaceRadius (Multicomplex.projℂ 1 0 α) < 1 ∧
        ‖Multicomplex.projℂ 1 1 a‖ * laplaceRadius (Multicomplex.projℂ 1 1 α) < 1 := by
  rw [isValidMLParams_def, abs_imJ_lt_rePart_iff, Fin.forall_fin_two]

private lemma one_le_laplaceRadius {z : ℂ} (hz : 0 < z.re) : 1 ≤ laplaceRadius z := by
  have hcos : Real.cos z.arg = z.re / ‖z‖ :=
    Complex.cos_arg fun hzero ↦ by simp [hzero] at hz
  have hz_arg : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  let g : ℝ → ℝ := fun θ ↦ z.re * Real.log (Real.cos θ) + z.im * θ
  have hg_deriv : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt g (-z.re * Real.tan θ + z.im) θ := by
    intro θ hθ
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    refine (((Real.hasDerivAt_cos θ).log hc.ne').const_mul _).add
      ((hasDerivAt_id θ).const_mul _) |>.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; ring
  have htan_mono : StrictMonoOn Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo hθ).ne')
      fun θ hθ ↦ ?_
    rw [interior_Ioo] at hθ
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    rw [(Real.hasDerivAt_tan hc.ne').deriv]; positivity
  have hg0 : g 0 ≤ g z.arg := by
    rcases le_total 0 z.arg with hle | hge
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 _) ?_ ?_ ?_
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · refine (continuousOn_const.mul (Real.continuous_cos.continuousOn.log fun θ hθ ↦ ?_)).add
          (continuousOn_const.mul continuousOn_id)
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, (abs_lt.mp hz_arg).2]⟩).ne'
      · intro θ hθ
        rw [interior_Icc] at hθ
        exact (hg_deriv θ ⟨by linarith [hθ.1, Real.pi_pos],
          by linarith [hθ.2, (abs_lt.mp hz_arg).2]⟩).differentiableAt.differentiableWithinAt
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, (abs_lt.mp hz_arg).2]⟩
        rw [(hg_deriv θ hθ').deriv]
        have htan_le := htan_mono.monotoneOn hθ'
          ⟨(abs_lt.mp hz_arg).1, (abs_lt.mp hz_arg).2⟩ hθ.2.le
        rw [Complex.tan_arg] at htan_le
        linarith [(le_div_iff₀ hz).mp htan_le]
    · refine antitoneOn_of_deriv_nonpos (convex_Icc _ 0) ?_ ?_ ?_
        (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
      · refine (continuousOn_const.mul (Real.continuous_cos.continuousOn.log fun θ hθ ↦ ?_)).add
          (continuousOn_const.mul continuousOn_id)
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hθ.1, (abs_lt.mp hz_arg).1], by linarith [hθ.2, Real.pi_pos]⟩).ne'
      · intro θ hθ
        rw [interior_Icc] at hθ
        exact (hg_deriv θ ⟨by linarith [hθ.1, (abs_lt.mp hz_arg).1],
          by linarith [hθ.2, Real.pi_pos]⟩).differentiableAt.differentiableWithinAt
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hz_arg).1], by linarith [hθ.2, Real.pi_pos]⟩
        rw [(hg_deriv θ hθ').deriv]
        have htan_ge := htan_mono.monotoneOn
          ⟨(abs_lt.mp hz_arg).1, (abs_lt.mp hz_arg).2⟩ hθ' hθ.1.le
        rw [Complex.tan_arg] at htan_ge
        linarith [(div_le_iff₀ hz).mp htan_ge]
  rw [laplaceRadius_def, Real.rpow_def_of_pos (div_pos hz
    (lt_of_lt_of_le hz (Complex.re_le_norm _))), ← Real.exp_add]
  dsimp only [g] at hg0
  simp only [Real.cos_zero, Real.log_one, mul_zero, add_zero, hcos] at hg0
  calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (Real.log (z.re / ‖z‖) * z.re + z.im * z.arg) :=
      Real.exp_le_exp.mpr (by linarith)

/-- Every valid parameter pair $(a, \alpha)$ makes $1 + a$ invertible in $\mathbb{T}$. -/
theorem IsValidMLParams.isUnit_one_add {a α : Bicomplex} (h : IsValidMLParams a α) :
    IsUnit (1 + a) := by
  obtain ⟨⟨hα0, hα1⟩, ha0, ha1⟩ := (isValidMLParams_iff a α).mp h
  rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 (1 + a)]
  intro k
  have hk_re : 0 < (Multicomplex.projℂ 1 k α).re := by fin_cases k <;> assumption
  have hk_lt : ‖Multicomplex.projℂ 1 k a‖ * laplaceRadius (Multicomplex.projℂ 1 k α) < 1 := by
    fin_cases k <;> assumption
  have hlr_ge : 1 ≤ laplaceRadius (Multicomplex.projℂ 1 k α) := one_le_laplaceRadius hk_re
  have ha_lt : ‖Multicomplex.projℂ 1 k a‖ < 1 :=
    lt_of_mul_lt_mul_right (hk_lt.trans_le (by linarith)) (by positivity)
  rw [map_add, map_one]
  intro hzero
  have hnorm_eq : ‖Multicomplex.projℂ 1 k a‖ = 1 := by
    have : Multicomplex.projℂ 1 k a = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [this, norm_neg, norm_one]
  linarith

/-- When $\alpha$ lies in the hyperbolic (multiperplex) subalgebra $\mathbb{D}_2$
(`Multicomplex.multiperplex ℝ 2`), `IsValidMLParams a α` reduces to
$|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $\|a\| < 1$. -/
theorem isValidMLParams_of_mem_multiperplex (a : Bicomplex) {α : Bicomplex}
    (hα : α ∈ Multicomplex.multiperplex ℝ 2) :
    IsValidMLParams a α ↔ |imJ α| < rePart α ∧ ‖a‖ < 1 := by
  have him : ∀ k : Fin 2, (Multicomplex.projℂ 1 k α).im = 0 :=
    (Multicomplex.mem_multiperplex_real_iff 1 α).mp hα
  have hnorm_iff : ‖a‖ < 1 ↔
      ‖Multicomplex.projℂ 1 0 a‖ < 1 ∧ ‖Multicomplex.projℂ 1 1 a‖ < 1 := by
    rw [Multicomplex.norm_eq_sup_projℂ 1 a, Finset.sup'_lt_iff]
    constructor
    · intro h
      exact ⟨h 0 (Finset.mem_univ 0), h 1 (Finset.mem_univ 1)⟩
    · rintro ⟨h0, h1⟩ k _
      fin_cases k
      · exact h0
      · exact h1
  rw [isValidMLParams_iff, abs_imJ_lt_rePart_iff, hnorm_iff]
  constructor
  · rintro ⟨⟨hα0, hα1⟩, ha0, ha1⟩
    have hcoe0 : Multicomplex.projℂ 1 0 α = ((Multicomplex.projℂ 1 0 α).re : ℂ) :=
      Complex.ext rfl (him 0)
    have hcoe1 : Multicomplex.projℂ 1 1 α = ((Multicomplex.projℂ 1 1 α).re : ℂ) :=
      Complex.ext rfl (him 1)
    rw [hcoe0, laplaceRadius_ofReal hα0, mul_one] at ha0
    rw [hcoe1, laplaceRadius_ofReal hα1, mul_one] at ha1
    exact ⟨⟨hα0, hα1⟩, ha0, ha1⟩
  · rintro ⟨⟨hα0, hα1⟩, ha0, ha1⟩
    have hcoe0 : Multicomplex.projℂ 1 0 α = ((Multicomplex.projℂ 1 0 α).re : ℂ) :=
      Complex.ext rfl (him 0)
    have hcoe1 : Multicomplex.projℂ 1 1 α = ((Multicomplex.projℂ 1 1 α).re : ℂ) :=
      Complex.ext rfl (him 1)
    refine ⟨⟨hα0, hα1⟩, ?_, ?_⟩
    · rw [hcoe0, laplaceRadius_ofReal hα0, mul_one]; exact ha0
    · rw [hcoe1, laplaceRadius_ofReal hα1, mul_one]; exact ha1

end Papers.arxiv_2411_13589
