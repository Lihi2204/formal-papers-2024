/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.Covariance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dirac Matrices, Chiral Valleys, and Covariant Stripe Reduction

Algebraic and differential foundations for massless Dirac fermions in $(3+1)$-dimensional Minkowski
space-time coupled to a linear electrostatic potential on a hard-wall planar stripe. From
`TauCeti.pauli` and `TauCeti.realCliffordForm 1 3`, we build `Papers.arxiv_2409_04595.Valley`,
Pauli matrices
(`Papers.arxiv_2409_04595.sigmaX`, `Papers.arxiv_2409_04595.sigmaY`,
`Papers.arxiv_2409_04595.sigmaZ`), block Dirac matrices
`Papers.arxiv_2409_04595.paperGamma` and their `Cl(1,3)` morphism
`Papers.arxiv_2409_04595.paperClifford`, velocity and mass
matrices (`Papers.arxiv_2409_04595.paperAlpha`, `Papers.arxiv_2409_04595.paperBeta`), chirality
`Papers.arxiv_2409_04595.paperGamma5`
(matching `TauCeti.diracChirality`), and valley projectors `Papers.arxiv_2409_04595.valleyProj`.
Analytically, we
formalize the $(3+1)$ covariant and Hamiltonian Dirac equations
(`Papers.arxiv_2409_04595.covariantDiracOp`,
`Papers.arxiv_2409_04595.diracHamiltonianOp`, `Papers.arxiv_2409_04595.SolvesCovariantDirac`,
`Papers.arxiv_2409_04595.SolvesHamiltonianDirac`), plane-wave valley spinors
(`Papers.arxiv_2409_04595.embedValleySpinor`), the
reduced $2 \times 2$ valley Dirac ODE (`Papers.arxiv_2409_04595.valleyDiracRes`,
`Papers.arxiv_2409_04595.SolvesValleyDirac`),
canonical $i \sigma_x$ and sublattice ODE forms (`Papers.arxiv_2409_04595.valleyCanonicalRes`),
hard-wall
boundary conditions (`Papers.arxiv_2409_04595.SatisfiesHardWallBC`), confined modes
(`Papers.arxiv_2409_04595.IsValleyDiracMode`), and local spinor norm density
(`Papers.arxiv_2409_04595.spinorNormSq`).

## Main declarations

* `Papers.arxiv_2409_04595.Valley`, `Papers.arxiv_2409_04595.Valley.sign`,
  `Papers.arxiv_2409_04595.Valley.flip`: chiral valleys $\mathbf{K}$,
  $\mathbf{K}'$, their $\pm 1$ signs, and valley exchange.
* `Papers.arxiv_2409_04595.sigmaX`, `Papers.arxiv_2409_04595.sigmaY`,
  `Papers.arxiv_2409_04595.sigmaZ`: Pauli matrices from `TauCeti.pauli`,
  product algebra, Hermiticity, trace, and $\ker(I \mp \sigma_z)$ criteria.
* `Papers.arxiv_2409_04595.paperGamma`, `Papers.arxiv_2409_04595.paperGammaLinear`,
  `Papers.arxiv_2409_04595.paperClifford`: $4 \times 4$
Dirac $\gamma^\mu$ matrices, `Papers.arxiv_2409_04595.paperGamma_mul_add_mul_swap`, and `Cl(1,3)`
  morphism.
* `Papers.arxiv_2409_04595.paperAlpha`, `Papers.arxiv_2409_04595.paperBeta`: Dirac matrices
  $\vec{\alpha}$ and $\beta$,
`Papers.arxiv_2409_04595.paperAlpha_mul_add_mul_swap`, and
  `Papers.arxiv_2409_04595.erratum_alpha_anticomm_not_one`.
* `Papers.arxiv_2409_04595.paperGamma5`, `Papers.arxiv_2409_04595.valleyProj`: chirality
  $\gamma^5$, `Papers.arxiv_2409_04595.paperGamma5_eq`,
`Papers.arxiv_2409_04595.erratum_gamma5_block_sign`, and orthogonal projectors $P_{\pm} = (I \pm
  \gamma^5)/2$.
* `Papers.arxiv_2409_04595.linearGaugeField`, `Papers.arxiv_2409_04595.covariantDiracOp`,
  `Papers.arxiv_2409_04595.diracHamiltonianOp`,
`Papers.arxiv_2409_04595.SolvesCovariantDirac`,
  `Papers.arxiv_2409_04595.SolvesHamiltonianDirac`,
`Papers.arxiv_2409_04595.embedValleySpinor`,
  `Papers.arxiv_2409_04595.solvesCovariantDirac_embedValleySpinor_iff`,
`Papers.arxiv_2409_04595.solvesHamiltonianDirac_embedValleySpinor_iff`: $(3+1)$ Dirac equations
  and plane-wave
  reduction to `Papers.arxiv_2409_04595.SolvesValleyDirac`.
* `Papers.arxiv_2409_04595.valleyDiracRes`, `Papers.arxiv_2409_04595.valleyCanonicalRes`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac`,
`Papers.arxiv_2409_04595.solvesValleyDirac_iff_canonical`,
  `Papers.arxiv_2409_04595.solvesValleyDirac_iff_components`:
  reduced $2 \times 2$ valley Dirac ODE, $i\sigma_x$ form, and sublattice component ODEs.
* `Papers.arxiv_2409_04595.SatisfiesHardWallBC`, `Papers.arxiv_2409_04595.IsValleyDiracMode`,
  `Papers.arxiv_2409_04595.spinorNormSq`,
`Papers.arxiv_2409_04595.exists_nontrivial_valleyDiracMode`: hard-wall boundary condition,
  confined valley
  modes, Hermitian inner-product norm identity, and non-vacuity witness.

## Source correspondence

* `manuscript.tex`:
  - Action, gauge field $A_\mu = (-x F, 0, 0, 0)$ ($q = -1$), covariant and Hamiltonian Dirac
    equations (`\label{eq:action}`, lines 129–136): `Papers.arxiv_2409_04595.linearGaugeField`,
    `Papers.arxiv_2409_04595.covariantDiracOp`, `Papers.arxiv_2409_04595.diracHamiltonianOp`,
    `Papers.arxiv_2409_04595.paperGamma_zero_mulVec_covariantDiracOp`,
    `Papers.arxiv_2409_04595.solvesCovariantDirac_iff_hamiltonian`.
- Block $\gamma^\mu$ matrices and $Cl(1,3)$:
    `Papers.arxiv_2409_04595.paperGamma`,
`Papers.arxiv_2409_04595.paperGamma_mul_add_mul_swap`, `Papers.arxiv_2409_04595.paperClifford`.
  - Explicit $\vec{\alpha}, \beta$, chirality $\gamma^5$, and projectors $P = (I \pm \gamma^5)/2$
(lines 137–160): `Papers.arxiv_2409_04595.paperAlpha`, `Papers.arxiv_2409_04595.paperBeta`,
    `Papers.arxiv_2409_04595.paperGamma5`,
    `Papers.arxiv_2409_04595.valleyProj`.
- Hard-wall boundary condition:
    `Papers.arxiv_2409_04595.SatisfiesHardWallBC`,
    `Papers.arxiv_2409_04595.satisfiesHardWallBC_iff`.
  - Plane-wave ansatz and valley Dirac equation:
    `Papers.arxiv_2409_04595.embedValleySpinor`,
    `Papers.arxiv_2409_04595.valleyDiracRes`, `Papers.arxiv_2409_04595.SolvesValleyDirac`,
    `Papers.arxiv_2409_04595.solvesCovariantDirac_embedValleySpinor_iff`.
  - Left $i \sigma_x$ multiplication:
`Papers.arxiv_2409_04595.valleyCanonicalRes`,
    `Papers.arxiv_2409_04595.smul_sigmaX_mulVec_valleyDiracRes`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_iff_canonical`.
  - Sublattice component ODEs:
    `Papers.arxiv_2409_04595.solvesValleyDirac_iff_components`.

## Formalization Notes

1. `manuscript.tex`, line 152 writes $\{\alpha_i, \alpha_j\} =
   \delta_{ij} I_{4\times 4}$ without $2$; since $\alpha_i^2 = I_{4\times 4}$, we disprove this in
`Papers.arxiv_2409_04595.erratum_alpha_anticomm_not_one` and prove $\{\alpha_i, \alpha_j\} = 2
   \delta_{ij} I_4$
   in `Papers.arxiv_2409_04595.paperAlpha_mul_add_mul_swap`.
2. `manuscript.tex`, lines 153–158 define $\gamma^5 = -i \gamma^0
   \gamma^1 \gamma^2 \gamma^3$ and display $\mathrm{diag}(-I, I)$. For `\label{eq:GammaMatrices}`,
$-i \gamma^0 \gamma^1 \gamma^2 \gamma^3 = \mathrm{diag}(I, -I)$
   (`Papers.arxiv_2409_04595.paperGamma5_eq`,
consistent with `Papers.arxiv_2409_04595.valleyProj_K`), while $+i \gamma^0 \gamma^1 \gamma^2
   \gamma^3 =
\mathrm{diag}(-I, I)$ (`Papers.arxiv_2409_04595.pos_I_gamma_prod_eq`) and
   `Papers.arxiv_2409_04595.erratum_gamma5_block_sign`
   disproves $\gamma^5 = \mathrm{diag}(-I, I)$.
-/

public section

open Matrix Complex
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2409_04595

/-! ## Chiral valleys -/

/-- The two inequivalent Dirac valleys $\mathbf{K}$ and $\mathbf{K}'$ corresponding to the upper
and lower chiral $2 \times 2$ blocks of the $4 \times 4$ Dirac Hamiltonian. -/
inductive Valley : Type | K | KPrime deriving DecidableEq, Inhabited

/-- Finite enumeration of the two Dirac valleys. -/
instance instFintypeValley : Fintype Valley := ⟨{.K, .KPrime}, fun v ↦ by cases v <;> simp⟩

namespace Valley

/-- The valley sign $+1$ on $\mathbf{K}$ and $-1$ on $\mathbf{K}'$. -/
def sign : Valley → ℝ | .K => 1 | .KPrime => -1
/-- Defining match formula for `Papers.arxiv_2409_04595.Valley.sign`. -/
theorem sign_def (v : Valley) : v.sign = match v with | .K => 1 | .KPrime => -1 := (rfl)
@[simp] theorem sign_K : Valley.K.sign = 1 := (rfl)
@[simp] theorem sign_KPrime : Valley.KPrime.sign = -1 := (rfl)
@[simp] theorem sign_mul_self (v : Valley) : v.sign * v.sign = 1 := by cases v <;> norm_num
@[simp] theorem sign_sq (v : Valley) : v.sign ^ 2 = 1 := by cases v <;> norm_num
@[simp] theorem sign_ne_zero (v : Valley) : v.sign ≠ 0 := by cases v <;> norm_num
@[simp] theorem abs_sign (v : Valley) : |v.sign| = 1 := by cases v <;> norm_num

/-- Exchange of the $\mathbf{K}$ and $\mathbf{K}'$ valleys. -/
def flip : Valley → Valley | .K => .KPrime | .KPrime => .K
/-- Defining match formula for `Papers.arxiv_2409_04595.Valley.flip`. -/
theorem flip_def (v : Valley) : v.flip = match v with | .K => .KPrime | .KPrime => .K := (rfl)
@[simp] theorem flip_K : Valley.K.flip = .KPrime := (rfl)
@[simp] theorem flip_KPrime : Valley.KPrime.flip = .K := (rfl)
@[simp] theorem flip_flip (v : Valley) : v.flip.flip = v := by cases v <;> rfl
@[simp] theorem sign_flip (v : Valley) : v.flip.sign = -v.sign := by cases v <;> norm_num

end Valley

/-! ## Pauli matrices from `TauCeti.pauli` -/

/-- The first Pauli matrix $\sigma_x$, defined via `TauCeti.pauli`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 0 1)
/-- The second Pauli matrix $\sigma_y$, defined via `TauCeti.pauli`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 1 1)
/-- The third Pauli matrix $\sigma_z$, defined via `TauCeti.pauli`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 2 1)
/-- Defining formula for `Papers.arxiv_2409_04595.sigmaX`. -/
theorem sigmaX_def : sigmaX = TauCeti.pauli (Pi.single 0 1) := (rfl)
/-- Defining formula for `Papers.arxiv_2409_04595.sigmaY`. -/
theorem sigmaY_def : sigmaY = TauCeti.pauli (Pi.single 1 1) := (rfl)
/-- Defining formula for `Papers.arxiv_2409_04595.sigmaZ`. -/
theorem sigmaZ_def : sigmaZ = TauCeti.pauli (Pi.single 2 1) := (rfl)
/-- Explicit $2 \times 2$ entry presentation of `Papers.arxiv_2409_04595.sigmaX`. -/
theorem sigmaX_eq : sigmaX = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  rw [sigmaX_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit $2 \times 2$ entry presentation of `Papers.arxiv_2409_04595.sigmaY`. -/
theorem sigmaY_eq : sigmaY = Matrix.of ![![(0 : ℂ), -I], ![I, 0]] := by
  rw [sigmaY_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit $2 \times 2$ entry presentation of `Papers.arxiv_2409_04595.sigmaZ`. -/
theorem sigmaZ_eq : sigmaZ = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  rw [sigmaZ_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem sigmaX_apply_zero_zero : sigmaX 0 0 = 0 := by simp [sigmaX_eq]
@[simp] theorem sigmaX_apply_zero_one : sigmaX 0 1 = 1 := by simp [sigmaX_eq]
@[simp] theorem sigmaX_apply_one_zero : sigmaX 1 0 = 1 := by simp [sigmaX_eq]
@[simp] theorem sigmaX_apply_one_one : sigmaX 1 1 = 0 := by simp [sigmaX_eq]
@[simp] theorem sigmaY_apply_zero_zero : sigmaY 0 0 = 0 := by simp [sigmaY_eq]
@[simp] theorem sigmaY_apply_zero_one : sigmaY 0 1 = -I := by simp [sigmaY_eq]
@[simp] theorem sigmaY_apply_one_zero : sigmaY 1 0 = I := by simp [sigmaY_eq]
@[simp] theorem sigmaY_apply_one_one : sigmaY 1 1 = 0 := by simp [sigmaY_eq]
@[simp] theorem sigmaZ_apply_zero_zero : sigmaZ 0 0 = 1 := by simp [sigmaZ_eq]
@[simp] theorem sigmaZ_apply_zero_one : sigmaZ 0 1 = 0 := by simp [sigmaZ_eq]
@[simp] theorem sigmaZ_apply_one_zero : sigmaZ 1 0 = 0 := by simp [sigmaZ_eq]
@[simp] theorem sigmaZ_apply_one_one : sigmaZ 1 1 = -1 := by simp [sigmaZ_eq]
/-- `sigmaX` is Hermitian. -/
theorem isHermitian_sigmaX : sigmaX.IsHermitian := TauCeti.isHermitian_pauli _
/-- `sigmaY` is Hermitian. -/
theorem isHermitian_sigmaY : sigmaY.IsHermitian := TauCeti.isHermitian_pauli _
/-- `sigmaZ` is Hermitian. -/
theorem isHermitian_sigmaZ : sigmaZ.IsHermitian := TauCeti.isHermitian_pauli _
@[simp] theorem conjTranspose_sigmaX : sigmaXᴴ = sigmaX := isHermitian_sigmaX.eq
@[simp] theorem conjTranspose_sigmaY : sigmaYᴴ = sigmaY := isHermitian_sigmaY.eq
@[simp] theorem conjTranspose_sigmaZ : sigmaZᴴ = sigmaZ := isHermitian_sigmaZ.eq
@[simp] theorem trace_sigmaX : sigmaX.trace = 0 := TauCeti.trace_pauli _
@[simp] theorem trace_sigmaY : sigmaY.trace = 0 := TauCeti.trace_pauli _
@[simp] theorem trace_sigmaZ : sigmaZ.trace = 0 := TauCeti.trace_pauli _
private lemma single_dotProduct_self_fin3 (i : Fin 3) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by simp
@[simp] theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  rw [sigmaX_def, TauCeti.pauli_mul_self, single_dotProduct_self_fin3]; simp
@[simp] theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  rw [sigmaY_def, TauCeti.pauli_mul_self, single_dotProduct_self_fin3]; simp
@[simp] theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  rw [sigmaZ_def, TauCeti.pauli_mul_self, single_dotProduct_self_fin3]; simp
private lemma pauli_mul_eq_of_entries (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0) (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) :
    A * B = C := by
  ext i j; fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two]
/-- Pauli product $\sigma_x \sigma_y = i \sigma_z$. -/
@[simp] theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = I • sigmaZ := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Pauli product $\sigma_y \sigma_x = -i \sigma_z$. -/
@[simp] theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = -(I • sigmaZ) := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Pauli product $\sigma_y \sigma_z = i \sigma_x$. -/
@[simp] theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = I • sigmaX := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Pauli product $\sigma_z \sigma_y = -i \sigma_x$. -/
@[simp] theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = -(I • sigmaX) := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Pauli product $\sigma_z \sigma_x = i \sigma_y$. -/
@[simp] theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = I • sigmaY := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Pauli product $\sigma_x \sigma_z = -i \sigma_y$. -/
@[simp] theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = -(I • sigmaY) := by
  apply pauli_mul_eq_of_entries <;> simp
/-- Anticommutation of $\sigma_x$ and $\sigma_y$. -/
theorem sigmaX_mul_add_sigmaY_mul : sigmaX * sigmaY + sigmaY * sigmaX = 0 := by simp
/-- Anticommutation of $\sigma_y$ and $\sigma_z$. -/
theorem sigmaY_mul_add_sigmaZ_mul : sigmaY * sigmaZ + sigmaZ * sigmaY = 0 := by simp
/-- Anticommutation of $\sigma_z$ and $\sigma_x$. -/
theorem sigmaZ_mul_add_sigmaX_mul : sigmaZ * sigmaX + sigmaX * sigmaZ = 0 := by simp
@[simp] theorem sigmaX_mulVec_zero (v : Fin 2 → ℂ) : (sigmaX *ᵥ v) 0 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem sigmaX_mulVec_one (v : Fin 2 → ℂ) : (sigmaX *ᵥ v) 1 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem sigmaY_mulVec_zero (v : Fin 2 → ℂ) : (sigmaY *ᵥ v) 0 = -(I * v 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem sigmaY_mulVec_one (v : Fin 2 → ℂ) : (sigmaY *ᵥ v) 1 = I * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem sigmaZ_mulVec_zero (v : Fin 2 → ℂ) : (sigmaZ *ᵥ v) 0 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem sigmaZ_mulVec_one (v : Fin 2 → ℂ) : (sigmaZ *ᵥ v) 1 = -v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Spinor characterization of $\ker(I - \sigma_z)$ as vanishing of the second component. -/
theorem one_sub_sigmaZ_mulVec_eq_zero_iff (v : Fin 2 → ℂ) : (1 - sigmaZ) *ᵥ v = 0 ↔ v 1 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sigmaZ_mulVec_zero,
    sigmaZ_mulVec_one, sub_self, sub_neg_eq_add, true_and]
  exact ⟨fun h ↦ by linear_combination (1 / 2 : ℂ) * h, fun h ↦ by simp [h]⟩
/-- Spinor characterization of $\ker(I + \sigma_z)$ as vanishing of the first component. -/
theorem one_add_sigmaZ_mulVec_eq_zero_iff (v : Fin 2 → ℂ) : (1 + sigmaZ) *ᵥ v = 0 ↔ v 0 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply, sigmaZ_mulVec_zero,
    sigmaZ_mulVec_one, add_neg_cancel, and_true]
  exact ⟨fun h ↦ by linear_combination (1 / 2 : ℂ) * h, fun h ↦ by simp [h]⟩

/-! ## Dirac $\gamma^\mu$ matrices, $Cl(1,3)$ morphism, $\vec{\alpha}$, $\beta$, and $\gamma^5$ -/

/-- The four $4 \times 4$ Dirac matrices $\gamma^0, \gamma^1, \gamma^2, \gamma^3$ in $2 \times 2$
chiral valley blocks. -/
def paperGamma : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => Matrix.fromBlocks 0 (-sigmaY) (-sigmaY) 0
  | 1 => Matrix.fromBlocks 0 (I • sigmaZ) (I • sigmaZ) 0
  | 2 => Matrix.fromBlocks 0 (-1) 1 0
  | 3 => Matrix.fromBlocks 0 (-(I • sigmaX)) (-(I • sigmaX)) 0
/-- Defining formula for `Papers.arxiv_2409_04595.paperGamma`. -/
theorem paperGamma_def (μ : Fin 4) :
    paperGamma μ = match μ with
      | 0 => Matrix.fromBlocks 0 (-sigmaY) (-sigmaY) 0
      | 1 => Matrix.fromBlocks 0 (I • sigmaZ) (I • sigmaZ) 0
      | 2 => Matrix.fromBlocks 0 (-1) 1 0
      | 3 => Matrix.fromBlocks 0 (-(I • sigmaX)) (-(I • sigmaX)) 0 := (rfl)
@[simp] theorem paperGamma_zero : paperGamma 0 = Matrix.fromBlocks 0 (-sigmaY) (-sigmaY) 0 := (rfl)
@[simp] theorem paperGamma_one :
    paperGamma 1 = Matrix.fromBlocks 0 (I • sigmaZ) (I • sigmaZ) 0 := (rfl)
@[simp] theorem paperGamma_two : paperGamma 2 = Matrix.fromBlocks 0 (-1) 1 0 := (rfl)
@[simp] theorem paperGamma_three :
    paperGamma 3 = Matrix.fromBlocks 0 (-(I • sigmaX)) (-(I • sigmaX)) 0 := (rfl)

private lemma fromBlocks_neg_one_diag :
    Matrix.fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1) =
      (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [← fromBlocks_one, fromBlocks_neg, neg_zero]

/-- Clifford square of each Dirac matrix $\gamma^\mu$: $(\gamma^\mu)^2 = \eta^{\mu\mu} I_4$. -/
theorem paperGamma_mul_self (μ : Fin 4) :
    paperGamma μ * paperGamma μ = (TauCeti.realCliffordWeight 1 3 μ : ℂ) • 1 := by
  rcases μ with ⟨_ | _ | _ | _ | μ, hμ⟩
  · change paperGamma 0 * paperGamma 0 = _; simp [fromBlocks_multiply]
  · change paperGamma 1 * paperGamma 1 = _
    simp [fromBlocks_multiply, smul_smul, fromBlocks_neg_one_diag]
  · change paperGamma 2 * paperGamma 2 = _; simp [fromBlocks_multiply, fromBlocks_neg_one_diag]
  · change paperGamma 3 * paperGamma 3 = _
    simp [fromBlocks_multiply, smul_smul, fromBlocks_neg_one_diag]
  · omega
/-- The zeroth Dirac matrix squares to the identity: $(\gamma^0)^2 = I_4$. -/
theorem paperGamma_zero_mul_self : paperGamma 0 * paperGamma 0 = 1 := by
  simpa [TauCeti.realCliffordWeight_of_lt (p := 1) (q := 3) (i := 0) (by decide)] using
    paperGamma_mul_self 0

private lemma offDiag_anticomm {A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : A₁ * B₂ + A₂ * B₁ = 0) (h₂ : B₁ * A₂ + B₂ * A₁ = 0) :
    Matrix.fromBlocks 0 A₁ B₁ 0 * Matrix.fromBlocks 0 A₂ B₂ 0 +
      Matrix.fromBlocks 0 A₂ B₂ 0 * Matrix.fromBlocks 0 A₁ B₁ 0 = 0 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]; simp [h₁, h₂]

/-- Clifford anticommutation relations $\{\gamma^\mu, \gamma^\nu\} = 2 \eta^{\mu\nu} I_4$ for the
Minkowski signature $(1, 3)$. -/
theorem paperGamma_mul_add_mul_swap (μ ν : Fin 4) :
    paperGamma μ * paperGamma ν + paperGamma ν * paperGamma μ =
      (if μ = ν then 2 * (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • 1 := by
  split_ifs with h
  · subst h; rw [paperGamma_mul_self, ← two_smul ℂ, smul_smul]
  · rw [zero_smul]; fin_cases μ <;> fin_cases ν
    all_goals first | exact False.elim (h rfl) |
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
       try rw [paperGamma_zero]
       try rw [paperGamma_one]
       try rw [paperGamma_two]
       try rw [paperGamma_three]
       apply offDiag_anticomm <;> simp)

/-- Real-linear Feynman slash map $v \mapsto \sum_{\mu=0}^3 v_\mu \gamma^\mu$. -/
def paperGammaLinear : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun v := ∑ μ : Fin 4, (v μ : ℂ) • paperGamma μ
  map_add' v w := by simp [Finset.sum_add_distrib, add_smul]
  map_smul' c v := by
    simp only [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, ← Complex.coe_smul,
      Complex.ofReal_mul, smul_smul, RingHom.id_apply]
/-- Defining formula for `Papers.arxiv_2409_04595.paperGammaLinear`. -/
theorem paperGammaLinear_def (v : Fin 4 → ℝ) :
    paperGammaLinear v = ∑ μ : Fin 4, (v μ : ℂ) • paperGamma μ := (rfl)

/-- Clifford square of `Papers.arxiv_2409_04595.paperGammaLinear` for `TauCeti.realCliffordForm 1
3`. -/
theorem paperGammaLinear_mul_self (v : Fin 4 → ℝ) :
    paperGammaLinear v * paperGammaLinear v =
      algebraMap ℝ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (TauCeti.realCliffordForm 1 3 v) := by
  have hdouble : (2 : ℂ) • (paperGammaLinear v * paperGammaLinear v) =
      (2 : ℂ) • ((TauCeti.realCliffordForm 1 3 v : ℂ) • 1) := by
    calc
      (2 : ℂ) • (paperGammaLinear v * paperGammaLinear v)
          = (∑ i : Fin 4, ∑ j : Fin 4, ((v i : ℂ) * (v j : ℂ)) • (paperGamma i * paperGamma j)) +
            ∑ i : Fin 4, ∑ j : Fin 4, ((v j : ℂ) * (v i : ℂ)) • (paperGamma j * paperGamma i) := by
        rw [two_smul, paperGammaLinear_def, Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_smul_comm]; congr 1; exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ((v i : ℂ) * (v j : ℂ)) •
            (paperGamma i * paperGamma j + paperGamma j * paperGamma i) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (v j : ℂ) (v i : ℂ), ← smul_add]
      _ = ∑ i : Fin 4, ((v i : ℂ) * (v i : ℂ)) •
            ((2 * (TauCeti.realCliffordWeight 1 3 i : ℂ)) • 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
        · rw [paperGamma_mul_add_mul_swap]; simp
        · intro j _ hji; rw [paperGamma_mul_add_mul_swap]; simp [Ne.symm hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      _ = (2 : ℂ) • ((TauCeti.realCliffordForm 1 3 v : ℂ) • 1) := by
        rw [TauCeti.realCliffordForm_apply, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_smul]; congr 1; push_cast; ring
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hdouble

/-- Canonical $\mathbb{R}$-algebra homomorphism from `CliffordAlgebra (TauCeti.realCliffordForm
1 3)` to $M_4(\mathbb{C})$ sending the coordinate basis to `Papers.arxiv_2409_04595.paperGamma`.
-/
noncomputable def paperClifford :
    CliffordAlgebra (TauCeti.realCliffordForm 1 3) →ₐ[ℝ]
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm 1 3) ⟨paperGammaLinear, paperGammaLinear_mul_self⟩
/-- Defining `CliffordAlgebra.lift` characterization of `Papers.arxiv_2409_04595.paperClifford`.
-/
theorem paperClifford_def :
    paperClifford = CliffordAlgebra.lift (TauCeti.realCliffordForm 1 3)
      ⟨paperGammaLinear, paperGammaLinear_mul_self⟩ := (rfl)
@[simp] theorem paperClifford_ι (v : Fin 4 → ℝ) :
    paperClifford (CliffordAlgebra.ι (TauCeti.realCliffordForm 1 3) v) =
      ∑ μ : Fin 4, (v μ : ℂ) • paperGamma μ := by simp [paperClifford_def, paperGammaLinear_def]
/-- On the $\mu$-th coordinate vector, `Papers.arxiv_2409_04595.paperClifford` evaluates to
`paperGamma μ`. -/
theorem paperClifford_ι_single (μ : Fin 4) :
    paperClifford (CliffordAlgebra.ι (TauCeti.realCliffordForm 1 3) (Pi.single μ 1)) =
      paperGamma μ := by
  rw [paperClifford_ι, Finset.sum_eq_single μ]; · simp
  · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
  · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))

/-- The three Dirac velocity matrices $\alpha_i = \gamma^0 \gamma^{i+1}$ ($i \in \{0, 1, 2\}$). -/
def paperAlpha (i : Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  paperGamma 0 * paperGamma i.succ
/-- Defining formula for `Papers.arxiv_2409_04595.paperAlpha`. -/
theorem paperAlpha_def (i : Fin 3) : paperAlpha i = paperGamma 0 * paperGamma i.succ := (rfl)
/-- The Dirac mass matrix $\beta = \gamma^0$. -/
def paperBeta : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := paperGamma 0
/-- Defining formula for `Papers.arxiv_2409_04595.paperBeta`. -/
theorem paperBeta_def : paperBeta = paperGamma 0 := (rfl)
/-- Explicit block formula $\alpha_x = \mathrm{diag}(\sigma_x, \sigma_x)$. -/
@[simp] theorem paperAlpha_zero : paperAlpha 0 = Matrix.fromBlocks sigmaX 0 0 sigmaX := by
  rw [paperAlpha_def]; simp [fromBlocks_multiply, smul_smul]
/-- Explicit block formula $\alpha_y = \mathrm{diag}(-\sigma_y, \sigma_y)$. -/
@[simp] theorem paperAlpha_one : paperAlpha 1 = Matrix.fromBlocks (-sigmaY) 0 0 sigmaY := by
  rw [paperAlpha_def]; simp [fromBlocks_multiply]
/-- Explicit block formula $\alpha_z = \mathrm{diag}(\sigma_z, \sigma_z)$. -/
@[simp] theorem paperAlpha_two : paperAlpha 2 = Matrix.fromBlocks sigmaZ 0 0 sigmaZ := by
  rw [paperAlpha_def]; simp [fromBlocks_multiply, smul_smul]
/-- Explicit block formula for $\beta = \gamma^0$ in terms of $-\sigma_y$. -/
theorem paperBeta_eq : paperBeta = Matrix.fromBlocks 0 (-sigmaY) (-sigmaY) 0 := (rfl)
@[simp] theorem paperAlpha_mul_self (i : Fin 3) : paperAlpha i * paperAlpha i = 1 := by
  fin_cases i <;> simp [fromBlocks_multiply, ← fromBlocks_one]
@[simp] theorem paperBeta_mul_self : paperBeta * paperBeta = 1 := paperGamma_zero_mul_self
/-- Each $\alpha_i$ anticommutes with $\beta = \gamma^0$: $\{\alpha_i, \beta\} = 0$. -/
theorem paperAlpha_mul_add_mul_paperBeta (i : Fin 3) :
    paperAlpha i * paperBeta + paperBeta * paperAlpha i = 0 := by
  rw [paperAlpha_def, paperBeta_def, Matrix.mul_assoc, ← Matrix.mul_add]
  have h := paperGamma_mul_add_mul_swap i.succ 0
  simp only [Fin.succ_ne_zero, ↓reduceIte, zero_smul] at h; rw [h, Matrix.mul_zero]
/-- Sharp anticommutation relations $\{\alpha_i, \alpha_j\} = 2 \delta_{ij} I_4$. -/
theorem paperAlpha_mul_add_mul_swap (i j : Fin 3) :
    paperAlpha i * paperAlpha j + paperAlpha j * paperAlpha i =
      (if i = j then (2 : ℂ) else 0) • 1 := by
  split_ifs with h
  · subst h; rw [paperAlpha_mul_self, two_smul]
  · rw [zero_smul]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp [fromBlocks_multiply, fromBlocks_add]
/-- Disproof of the unscaled anticommutation formula $\{\alpha_i, \alpha_j\} = \delta_{ij} I_4$. -/
theorem erratum_alpha_anticomm_not_one :
    ∃ i j : Fin 3, paperAlpha i * paperAlpha j + paperAlpha j * paperAlpha i ≠
      (if i = j then (1 : ℂ) else 0) • 1 := by
  refine ⟨0, 0, ?_⟩
  rw [paperAlpha_mul_add_mul_swap]; simp only [↓reduceIte, one_smul]; intro h
  have h00 := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h; simp at h00
/-- The chirality matrix $\gamma^5 = -i \gamma^0 \gamma^1 \gamma^2 \gamma^3$. -/
def paperGamma5 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (-I) • (paperGamma 0 * paperGamma 1 * paperGamma 2 * paperGamma 3)
/-- Defining formula for `Papers.arxiv_2409_04595.paperGamma5`. -/
theorem paperGamma5_def :
    paperGamma5 = (-I) • (paperGamma 0 * paperGamma 1 * paperGamma 2 * paperGamma 3) := (rfl)
/-- In $2 \times 2$ valley blocks, $\gamma^5 = \mathrm{diag}(I_2, -I_2)$. -/
theorem paperGamma5_eq : paperGamma5 = Matrix.fromBlocks 1 0 0 (-1) := by
  have h01 : paperGamma 0 * paperGamma 1 = Matrix.fromBlocks sigmaX 0 0 sigmaX := paperAlpha_zero
  have h23 : paperGamma 2 * paperGamma 3 = Matrix.fromBlocks (I • sigmaX) 0 0 (-(I • sigmaX)) := by
    simp [fromBlocks_multiply]
  rw [paperGamma5_def, Matrix.mul_assoc (paperGamma 0 * paperGamma 1), h01, h23,
    fromBlocks_multiply, fromBlocks_smul]; simp [smul_smul]
/-- `Papers.arxiv_2409_04595.paperGamma5` coincides with `TauCeti.diracChirality`. -/
theorem paperGamma5_eq_diracChirality : paperGamma5 = TauCeti.diracChirality := by
  rw [paperGamma5_eq, TauCeti.diracChirality_eq]
@[simp] theorem paperGamma5_mul_self : paperGamma5 * paperGamma5 = 1 := by
  rw [paperGamma5_eq, ← TauCeti.diracChirality_eq, TauCeti.diracChirality_mul_self]
/-- The chirality matrix $\gamma^5$ anticommutes with every $\gamma^\mu$. -/
theorem paperGamma5_mul_paperGamma (μ : Fin 4) :
    paperGamma5 * paperGamma μ = -(paperGamma μ * paperGamma5) := by
  fin_cases μ <;> simp [paperGamma5_eq, fromBlocks_multiply, fromBlocks_neg]
/-- The chirality matrix $\gamma^5$ commutes with every spatial velocity matrix $\alpha_i$. -/
theorem paperGamma5_mul_paperAlpha (i : Fin 3) :
    paperGamma5 * paperAlpha i = paperAlpha i * paperGamma5 := by
  rw [paperAlpha_def, ← Matrix.mul_assoc, paperGamma5_mul_paperGamma 0, neg_mul,
    Matrix.mul_assoc, paperGamma5_mul_paperGamma i.succ, mul_neg, neg_neg, ← Matrix.mul_assoc]
/-- Disproof of the sign-flipped block formula $\gamma^5 = \mathrm{diag}(-I_2, I_2)$. -/
theorem erratum_gamma5_block_sign : paperGamma5 ≠ Matrix.fromBlocks (-1) 0 0 1 := by
  rw [paperGamma5_eq]; intro h
  have h00 := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) h; simp at h00; norm_num at h00
/-- Choosing $+i$ instead of $-i$ in the $\gamma^\mu$ product yields $\mathrm{diag}(-I_2, I_2)$. -/
theorem pos_I_gamma_prod_eq :
    I • (paperGamma 0 * paperGamma 1 * paperGamma 2 * paperGamma 3) =
      Matrix.fromBlocks (-1) 0 0 1 := by
  have h : I • (paperGamma 0 * paperGamma 1 * paperGamma 2 * paperGamma 3) = -paperGamma5 := by
    rw [paperGamma5_def, neg_smul, neg_neg]
  rw [h, paperGamma5_eq, fromBlocks_neg]; simp

/-- Chiral valley projectors $P_{\mathbf{K}} = (I_4 + \gamma^5)/2$ and
$P_{\mathbf{K}'} = (I_4 - \gamma^5)/2$. -/
noncomputable def valleyProj : Valley → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | .K => (2 : ℂ)⁻¹ • (1 + paperGamma5)
  | .KPrime => (2 : ℂ)⁻¹ • (1 - paperGamma5)
/-- Defining formula for `Papers.arxiv_2409_04595.valleyProj`. -/
theorem valleyProj_def (v : Valley) :
    valleyProj v = match v with
      | .K => (2 : ℂ)⁻¹ • (1 + paperGamma5)
      | .KPrime => (2 : ℂ)⁻¹ • (1 - paperGamma5) := (rfl)
/-- Unified sign formula $P_v = \frac{1}{2}(I_4 + \mathrm{sign}(v) \gamma^5)$. -/
theorem valleyProj_eq_sign (v : Valley) :
    valleyProj v = (2 : ℂ)⁻¹ • (1 + (v.sign : ℂ) • paperGamma5) := by
  cases v <;> simp [valleyProj_def, sub_eq_add_neg]

/-- `valleyProj .K` projects onto the upper $2 \times 2$ block. -/
@[simp] theorem valleyProj_K : valleyProj .K = Matrix.fromBlocks 1 0 0 0 := by
  rw [valleyProj_def, paperGamma5_eq, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- `valleyProj .KPrime` projects onto the lower $2 \times 2$ block. -/
@[simp] theorem valleyProj_KPrime : valleyProj .KPrime = Matrix.fromBlocks 0 0 0 1 := by
  rw [valleyProj_def, paperGamma5_eq, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add, fromBlocks_smul]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

@[simp] theorem valleyProj_mul_self (v : Valley) : valleyProj v * valleyProj v = valleyProj v := by
  cases v <;> simp [fromBlocks_multiply]
@[simp] theorem conjTranspose_valleyProj (v : Valley) : (valleyProj v)ᴴ = valleyProj v := by
  cases v <;> simp [fromBlocks_conjTranspose]
/-- Orthogonality of the two chiral valley projectors. -/
theorem valleyProj_mul_of_ne {v w : Valley} (h : v ≠ w) : valleyProj v * valleyProj w = 0 := by
  cases v <;> cases w <;> first | exact False.elim (h rfl) | simp [fromBlocks_multiply]
/-- Completeness of the two chiral valley projectors: $P_{\mathbf{K}} + P_{\mathbf{K}'} = I_4$. -/
theorem valleyProj_K_add_valleyProj_KPrime : valleyProj .K + valleyProj .KPrime = 1 := by
  simp [fromBlocks_add]
/-- Every valley projector commutes with every spatial Dirac matrix $\alpha_i$. -/
theorem valleyProj_mul_paperAlpha (v : Valley) (i : Fin 3) :
    valleyProj v * paperAlpha i = paperAlpha i * valleyProj v := by
  rw [valleyProj_eq_sign, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, paperGamma5_mul_paperAlpha]

/-! ## Reduced $2 \times 2$ valley Dirac equation and covariant $(3+1)$ reduction -/

/-- Residual of the stationary $2 \times 2$ valley Dirac equation
$(-i \sigma_x \partial_x - \mathrm{sign}(v) \kappa_y \sigma_y - (F x + \varepsilon)) \psi = 0$. -/
def valleyDiracRes (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (-I) • (sigmaX *ᵥ ψ') - ((v.sign * κ_y : ℝ) : ℂ) • (sigmaY *ᵥ ψ) - ((F * x + ε : ℝ) : ℂ) • ψ
/-- Defining formula for `Papers.arxiv_2409_04595.valleyDiracRes`. -/
theorem valleyDiracRes_def (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    valleyDiracRes v F κ_y ε ψ ψ' x = (-I) • (sigmaX *ᵥ ψ') -
      ((v.sign * κ_y : ℝ) : ℂ) • (sigmaY *ᵥ ψ) - ((F * x + ε : ℝ) : ℂ) • ψ := (rfl)
@[simp] theorem valleyDiracRes_apply_zero (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    valleyDiracRes v F κ_y ε ψ ψ' x 0 =
      -I * ψ' 1 + ((v.sign * κ_y : ℝ) : ℂ) * (I * ψ 1) - ((F * x + ε : ℝ) : ℂ) * ψ 0 := by
  simp only [valleyDiracRes_def, Pi.sub_apply, Pi.smul_apply, sigmaX_mulVec_zero,
    sigmaY_mulVec_zero, smul_eq_mul, mul_neg, sub_neg_eq_add]
@[simp] theorem valleyDiracRes_apply_one (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    valleyDiracRes v F κ_y ε ψ ψ' x 1 =
      -I * ψ' 0 - ((v.sign * κ_y : ℝ) : ℂ) * (I * ψ 0) - ((F * x + ε : ℝ) : ℂ) * ψ 1 := by
  simp only [valleyDiracRes_def, Pi.sub_apply, Pi.smul_apply, sigmaX_mulVec_one,
    sigmaY_mulVec_one, smul_eq_mul]
@[simp] theorem valleyDiracRes_smul (v : Valley) (F κ_y ε : ℝ) (c : ℂ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    valleyDiracRes v F κ_y ε (c • ψ) (c • ψ') x = c • valleyDiracRes v F κ_y ε ψ ψ' x := by
  ext i; fin_cases i <;> simp <;> ring
@[simp] theorem valleyDiracRes_add (v : Valley) (F κ_y ε : ℝ) (ψ₁ ψ₁' ψ₂ ψ₂' : Fin 2 → ℂ) (x : ℝ) :
    valleyDiracRes v F κ_y ε (ψ₁ + ψ₂) (ψ₁' + ψ₂') x =
      valleyDiracRes v F κ_y ε ψ₁ ψ₁' x + valleyDiracRes v F κ_y ε ψ₂ ψ₂' x := by
  ext i; fin_cases i <;> simp <;> ring

/-- Pointwise differentiability and ODE satisfaction for the $2 \times 2$ valley Dirac equation. -/
def SolvesValleyDirac (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ x : ℝ, ∃ ψ' : Fin 2 → ℂ, HasDerivAt ψ ψ' x ∧ valleyDiracRes v F κ_y ε (ψ x) ψ' x = 0
/-- Defining formula for `Papers.arxiv_2409_04595.SolvesValleyDirac`. -/
theorem solvesValleyDirac_def (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v F κ_y ε ψ = ∀ x : ℝ, ∃ ψ' : Fin 2 → ℂ,
      HasDerivAt ψ ψ' x ∧ valleyDiracRes v F κ_y ε (ψ x) ψ' x = 0 := (rfl)
/-- Logical characterization of `Papers.arxiv_2409_04595.SolvesValleyDirac`. -/
theorem solvesValleyDirac_iff (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v F κ_y ε ψ ↔ ∀ x : ℝ, ∃ ψ' : Fin 2 → ℂ,
      HasDerivAt ψ ψ' x ∧ valleyDiracRes v F κ_y ε (ψ x) ψ' x = 0 := Iff.rfl
/-- Complex scalar multiples of valley Dirac solutions remain solutions. -/
theorem SolvesValleyDirac.smul {v : Valley} {F κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v F κ_y ε ψ) (c : ℂ) : SolvesValleyDirac v F κ_y ε (fun x ↦ c • ψ x) :=
  fun x ↦ let ⟨ψ', hd, hr⟩ := h x
    ⟨c • ψ', hd.const_smul c, by rw [valleyDiracRes_smul, hr, smul_zero]⟩
/-- Sums of valley Dirac solutions remain solutions. -/
theorem SolvesValleyDirac.add {v : Valley} {F κ_y ε : ℝ} {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : SolvesValleyDirac v F κ_y ε ψ₁) (h₂ : SolvesValleyDirac v F κ_y ε ψ₂) :
    SolvesValleyDirac v F κ_y ε (fun x ↦ ψ₁ x + ψ₂ x) :=
  fun x ↦ let ⟨ψ₁', hd₁, hr₁⟩ := h₁ x; let ⟨ψ₂', hd₂, hr₂⟩ := h₂ x
    ⟨ψ₁' + ψ₂', hd₁.add hd₂, by rw [valleyDiracRes_add, hr₁, hr₂, add_zero]⟩
/-- Flipping $\mathbf{K} \leftrightarrow \mathbf{K}'$ while negating $\kappa_y$ preserves the
valley Dirac equation. -/
@[simp] theorem solvesValleyDirac_flip_neg_iff (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v.flip F (-κ_y) ε ψ ↔ SolvesValleyDirac v F κ_y ε ψ := by
  simp [solvesValleyDirac_iff, valleyDiracRes_def]

/-- Embedding of a transverse two-component spinor $\psi : \mathbb{R} \to \mathbb{C}^2$ into a
$(3+1)$-dimensional bispinor plane wave $\exp(i (\kappa_y x_2 - \varepsilon x_0)) \, \iota_v(\psi)$
supported in valley $v$. -/
noncomputable def embedValleySpinor (v : Valley) (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ)
    (x : Fin 4 → ℝ) : Fin 2 ⊕ Fin 2 → ℂ :=
  Complex.exp (I * (κ_y * x 2 - ε * x 0)) • match v with
    | .K => Sum.elim (ψ (x 1)) (0 : Fin 2 → ℂ)
    | .KPrime => Sum.elim (0 : Fin 2 → ℂ) (ψ (x 1))
/-- Defining formula for `Papers.arxiv_2409_04595.embedValleySpinor`. -/
theorem embedValleySpinor_def (v : Valley) (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    embedValleySpinor v κ_y ε ψ x = Complex.exp (I * (κ_y * x 2 - ε * x 0)) • match v with
      | .K => Sum.elim (ψ (x 1)) (0 : Fin 2 → ℂ)
      | .KPrime => Sum.elim (0 : Fin 2 → ℂ) (ψ (x 1)) := (rfl)

@[simp] theorem embedValleySpinor_K (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    embedValleySpinor .K κ_y ε ψ x =
      Complex.exp (I * (κ_y * x 2 - ε * x 0)) • Sum.elim (ψ (x 1)) (0 : Fin 2 → ℂ) := (rfl)
@[simp] theorem embedValleySpinor_KPrime (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    embedValleySpinor .KPrime κ_y ε ψ x =
      Complex.exp (I * (κ_y * x 2 - ε * x 0)) • Sum.elim (0 : Fin 2 → ℂ) (ψ (x 1)) := (rfl)

/-- Every embedded valley plane wave is a chiral $\gamma^5$-eigenstate with eigenvalue
$\mathrm{sign}(v)$. -/
theorem paperGamma5_mulVec_embedValleySpinor (v : Valley) (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ)
    (x : Fin 4 → ℝ) :
    paperGamma5 *ᵥ embedValleySpinor v κ_y ε ψ x =
      (v.sign : ℂ) • embedValleySpinor v κ_y ε ψ x := by
  cases v <;> ext (i | i) <;> simp [paperGamma5_eq, mulVec_smul, fromBlocks_mulVec, neg_mulVec]
/-- `valleyProj v` fixes spinors embedded in valley $v$. -/
@[simp] theorem valleyProj_mulVec_embedValleySpinor_self (v : Valley) (κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    valleyProj v *ᵥ embedValleySpinor v κ_y ε ψ x = embedValleySpinor v κ_y ε ψ x := by
  cases v <;> ext (i | i) <;> simp [mulVec_smul, fromBlocks_mulVec]
/-- `valleyProj w` annihilates spinors embedded in the opposite valley $v \neq w$. -/
theorem valleyProj_mulVec_embedValleySpinor_of_ne {v w : Valley} (h : w ≠ v) (κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    valleyProj w *ᵥ embedValleySpinor v κ_y ε ψ x = 0 := by
  cases v <;> cases w <;>
    first | exact False.elim (h rfl) | (ext (i | i) <;> simp [mulVec_smul, fromBlocks_mulVec])

/-- Four-potential $A_\mu(x) = (-x_1 F, 0, 0, 0)$ of a uniform electric field $F$. -/
def linearGaugeField (F : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = 0 then -(x 1 * F) else 0
/-- Defining formula for `Papers.arxiv_2409_04595.linearGaugeField`. -/
theorem linearGaugeField_def (F : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    linearGaugeField F x μ = if μ = 0 then -(x 1 * F) else 0 := (rfl)
@[simp] theorem linearGaugeField_zero (F : ℝ) (x : Fin 4 → ℝ) :
    linearGaugeField F x 0 = -(x 1 * F) := (rfl)
@[simp] theorem linearGaugeField_succ (F : ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    linearGaugeField F x i.succ = 0 := by simp [linearGaugeField_def, Fin.succ_ne_zero]

/-- Pointwise value of the $(3+1)$-dimensional covariant Dirac operator
$\sum_{\mu=0}^3 i \gamma^\mu (\partial_\mu \Psi(x) - i q A_\mu(x) \Psi(x))$. -/
def covariantDiracOp (q : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (Ψx : Fin 2 ⊕ Fin 2 → ℂ) (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ :=
  ∑ μ : Fin 4, I • (paperGamma μ *ᵥ (dΨ μ - (I * (q * A x μ : ℂ)) • Ψx))
/-- Defining formula for `Papers.arxiv_2409_04595.covariantDiracOp`. -/
theorem covariantDiracOp_def (q : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (Ψx : Fin 2 ⊕ Fin 2 → ℂ) (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) :
    covariantDiracOp q A x Ψx dΨ =
      ∑ μ : Fin 4, I • (paperGamma μ *ᵥ (dΨ μ - (I * (q * A x μ : ℂ)) • Ψx)) := (rfl)

/-- Pointwise value of the $4 \times 4$ Dirac Hamiltonian
$\mathcal{H} \Psi(x) = \sum_{j=1}^3 \alpha_j (-i \partial_j \Psi(x)) - x_1 F \Psi(x)$. -/
def diracHamiltonianOp (F : ℝ) (x : Fin 4 → ℝ) (Ψx : Fin 2 ⊕ Fin 2 → ℂ)
    (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) : Fin 2 ⊕ Fin 2 → ℂ :=
  (∑ i : Fin 3, paperAlpha i *ᵥ ((-I) • dΨ i.succ)) - ((x 1 * F : ℝ) : ℂ) • Ψx
/-- Defining formula for `Papers.arxiv_2409_04595.diracHamiltonianOp`. -/
theorem diracHamiltonianOp_def (F : ℝ) (x : Fin 4 → ℝ) (Ψx : Fin 2 ⊕ Fin 2 → ℂ)
    (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) : diracHamiltonianOp F x Ψx dΨ =
      (∑ i : Fin 3, paperAlpha i *ᵥ ((-I) • dΨ i.succ)) - ((x 1 * F : ℝ) : ℂ) • Ψx := (rfl)
private lemma smul_sum_elim (c : ℂ) (a b : Fin 2 → ℂ) :
    c • Sum.elim a b = Sum.elim (c • a) (c • b) := by ext (i | i) <;> simp
/-- Block-diagonal decoupling $\mathcal{H} = \mathrm{diag}(H_{\mathbf{K}}, H_{\mathbf{K}'})$ of the
$4 \times 4$ Dirac Hamiltonian into independent $\mathbf{K}$ and $\mathbf{K}'$ chiral sectors. -/
theorem diracHamiltonianOp_sum_elim (F : ℝ) (x : Fin 4 → ℝ) (ψK ψK' : Fin 2 → ℂ)
    (dK dK' : Fin 4 → Fin 2 → ℂ) :
    diracHamiltonianOp F x (Sum.elim ψK ψK') (fun μ ↦ Sum.elim (dK μ) (dK' μ)) =
      Sum.elim ((-I) • (sigmaX *ᵥ dK 1) + I • (sigmaY *ᵥ dK 2) + (-I) • (sigmaZ *ᵥ dK 3) -
        ((x 1 * F : ℝ) : ℂ) • ψK)
      ((-I) • (sigmaX *ᵥ dK' 1) + (-I) • (sigmaY *ᵥ dK' 2) + (-I) • (sigmaZ *ᵥ dK' 3) -
        ((x 1 * F : ℝ) : ℂ) • ψK') := by
  rw [diracHamiltonianOp_def, Fin.sum_univ_three]
  simp only [smul_sum_elim, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ext (i | i) <;> simp [fromBlocks_mulVec, neg_mulVec, mulVec_neg, mulVec_smul]
/-- Left multiplication of $i \gamma^\mu D_\mu \Psi$ (for $q = -1$ and $A_\mu = (-x_1 F, 0, 0, 0)$)
by $\gamma^0$ yields $i \partial_0 \Psi - \mathcal{H} \Psi$. -/
theorem paperGamma_zero_mulVec_covariantDiracOp (F : ℝ) (x : Fin 4 → ℝ)
    (Ψx : Fin 2 ⊕ Fin 2 → ℂ) (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) :
    paperGamma 0 *ᵥ covariantDiracOp (-1) (linearGaugeField F) x Ψx dΨ =
      I • dΨ 0 - diracHamiltonianOp F x Ψx dΨ := by
  rw [covariantDiracOp_def, diracHamiltonianOp_def, Fin.sum_univ_succ, mulVec_add, mulVec_sum]
  have h0 : paperGamma 0 *ᵥ (I • (paperGamma 0 *ᵥ
      (dΨ 0 - (I * (((-1 : ℝ) : ℂ) * (linearGaugeField F x 0 : ℂ))) • Ψx))) =
      I • dΨ 0 + ((x 1 * F : ℝ) : ℂ) • Ψx := by
    rw [mulVec_smul, mulVec_mulVec, paperGamma_zero_mul_self, one_mulVec, linearGaugeField_zero]
    ext s; simp; linear_combination -(x 1 : ℂ) * (F : ℂ) * Ψx s * Complex.I_sq
  have hspatial : (∑ i : Fin 3, paperGamma 0 *ᵥ (I • (paperGamma i.succ *ᵥ
      (dΨ i.succ - (I * (((-1 : ℝ) : ℂ) * (linearGaugeField F x i.succ : ℂ))) • Ψx)))) =
      -(∑ i : Fin 3, paperAlpha i *ᵥ ((-I) • dΨ i.succ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linearGaugeField_succ, Complex.ofReal_zero, mul_zero, mul_zero, zero_smul, sub_zero,
      mulVec_smul, mulVec_mulVec, ← paperAlpha_def, mulVec_smul, neg_smul, neg_neg]
  rw [h0, hspatial]; abel
/-- Pointwise equivalence between $i \gamma^\mu D_\mu \Psi = 0$ and $i \partial_0 \Psi =
\mathcal{H} \Psi$. -/
theorem covariantDiracOp_eq_zero_iff_hamiltonian (F : ℝ) (x : Fin 4 → ℝ)
    (Ψx : Fin 2 ⊕ Fin 2 → ℂ) (dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ) :
    covariantDiracOp (-1) (linearGaugeField F) x Ψx dΨ = 0 ↔
      I • dΨ 0 = diracHamiltonianOp F x Ψx dΨ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (paperGamma 0 *ᵥ ·) h
    rwa [paperGamma_zero_mulVec_covariantDiracOp, mulVec_zero, sub_eq_zero] at hmul
  · have hmul : paperGamma 0 *ᵥ covariantDiracOp (-1) (linearGaugeField F) x Ψx dΨ = 0 := by
      rw [paperGamma_zero_mulVec_covariantDiracOp, sub_eq_zero]; exact h
    have hinv := congrArg (paperGamma 0 *ᵥ ·) hmul
    rwa [mulVec_mulVec, paperGamma_zero_mul_self, one_mulVec, mulVec_zero] at hinv
/-- Solution predicate for the $(3+1)$-dimensional covariant Dirac equation $i \gamma^\mu D_\mu \Psi
= 0$ with $q = -1$ and $A_\mu(x) = (-x_1 F, 0, 0, 0)$. -/
def SolvesCovariantDirac (F : ℝ) (Ψ : (Fin 4 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ) : Prop :=
  ∀ x : Fin 4 → ℝ, ∃ dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ,
    (∀ μ : Fin 4, HasDerivAt (fun s ↦ Ψ (Function.update x μ s)) (dΨ μ) (x μ)) ∧
      covariantDiracOp (-1) (linearGaugeField F) x (Ψ x) dΨ = 0
/-- Defining formula for `Papers.arxiv_2409_04595.SolvesCovariantDirac`. -/
theorem solvesCovariantDirac_def (F : ℝ) (Ψ : (Fin 4 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ) :
    SolvesCovariantDirac F Ψ = ∀ x : Fin 4 → ℝ, ∃ dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ,
      (∀ μ : Fin 4, HasDerivAt (fun s ↦ Ψ (Function.update x μ s)) (dΨ μ) (x μ)) ∧
        covariantDiracOp (-1) (linearGaugeField F) x (Ψ x) dΨ = 0 := (rfl)
/-- Solution predicate for the $(3+1)$-dimensional Hamiltonian Dirac equation
$i \partial_t \Psi = \mathcal{H} \Psi$. -/
def SolvesHamiltonianDirac (F : ℝ) (Ψ : (Fin 4 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ) : Prop :=
  ∀ x : Fin 4 → ℝ, ∃ dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ,
    (∀ μ : Fin 4, HasDerivAt (fun s ↦ Ψ (Function.update x μ s)) (dΨ μ) (x μ)) ∧
      I • dΨ 0 = diracHamiltonianOp F x (Ψ x) dΨ
/-- Defining formula for `Papers.arxiv_2409_04595.SolvesHamiltonianDirac`. -/
theorem solvesHamiltonianDirac_def (F : ℝ) (Ψ : (Fin 4 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ) :
    SolvesHamiltonianDirac F Ψ = ∀ x : Fin 4 → ℝ, ∃ dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ,
      (∀ μ : Fin 4, HasDerivAt (fun s ↦ Ψ (Function.update x μ s)) (dΨ μ) (x μ)) ∧
        I • dΨ 0 = diracHamiltonianOp F x (Ψ x) dΨ := (rfl)
/-- Equivalence between `SolvesCovariantDirac` and `SolvesHamiltonianDirac`. -/
theorem solvesCovariantDirac_iff_hamiltonian (F : ℝ) (Ψ : (Fin 4 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ) :
    SolvesCovariantDirac F Ψ ↔ SolvesHamiltonianDirac F Ψ := by
  simp only [solvesCovariantDirac_def, solvesHamiltonianDirac_def,
    covariantDiracOp_eq_zero_iff_hamiltonian]
private def liftValleyVec : Valley → (Fin 2 → ℂ) → Fin 2 ⊕ Fin 2 → ℂ
  | .K, φ => Sum.elim φ (0 : Fin 2 → ℂ) | .KPrime, φ => Sum.elim (0 : Fin 2 → ℂ) φ
private lemma liftValleyVec_injective (v : Valley) : Function.Injective (liftValleyVec v) := by
  intro φ₁ φ₂ h; cases v <;> ext i
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr i)
private lemma hasDerivAt_cexp_affine_mul (a b c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a + b * (s : ℂ)) * c)
      (b * Complex.exp (a + b * (t : ℂ)) * c) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ a + b * z) (0 + b * 1) (t : ℂ) :=
    (hasDerivAt_const (t : ℂ) a).fun_add ((hasDerivAt_id (t : ℂ)).const_mul b)
  simpa [mul_comm (Complex.exp _) b] using (hlin.cexp.mul_const c).comp_ofReal
private lemma hasDerivAt_phase_zero_mul (κ_y ε : ℝ) (x : Fin 4 → ℝ) (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * ((κ_y : ℂ) * (x 2 : ℂ) - (ε : ℂ) * (s : ℂ))) * c)
      ((-I * ε) * Complex.exp (I * ((κ_y : ℂ) * (x 2 : ℂ) - (ε : ℂ) * (x 0 : ℂ))) * c) (x 0) := by
  convert hasDerivAt_cexp_affine_mul (I * (κ_y : ℂ) * (x 2 : ℂ)) (-I * (ε : ℂ)) c (x 0) using 1
  · ext s; congr 2; ring
  · congr 3; ring
private lemma hasDerivAt_phase_two_mul (κ_y ε : ℝ) (x : Fin 4 → ℝ) (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * ((κ_y : ℂ) * (s : ℂ) - (ε : ℂ) * (x 0 : ℂ))) * c)
      ((I * κ_y) * Complex.exp (I * ((κ_y : ℂ) * (x 2 : ℂ) - (ε : ℂ) * (x 0 : ℂ))) * c) (x 2) := by
  convert hasDerivAt_cexp_affine_mul (-(I * (ε : ℂ) * (x 0 : ℂ))) (I * (κ_y : ℂ)) c (x 2) using 1
  · ext s; congr 2; ring
  · congr 3; ring

private lemma hasDerivAt_embedValleySpinor_partials (v : Valley) (κ_y ε : ℝ)
    {ψ : ℝ → Fin 2 → ℂ} {ψ' : Fin 2 → ℂ} (x : Fin 4 → ℝ) (hψ : HasDerivAt ψ ψ' (x 1)) :
    let e := Complex.exp (I * (κ_y * x 2 - ε * x 0))
    let dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ :=
      ![(-I * ε * e) • liftValleyVec v (ψ (x 1)), e • liftValleyVec v ψ',
        (I * κ_y * e) • liftValleyVec v (ψ (x 1)), 0]
    ∀ μ : Fin 4,
      HasDerivAt (fun s ↦ embedValleySpinor v κ_y ε ψ (Function.update x μ s)) (dΨ μ) (x μ) := by
  intro e dΨ μ; rw [hasDerivAt_pi]; intro w; have hψw := hasDerivAt_pi.mp hψ
  rcases μ with ⟨_ | _ | _ | _ | μ, hμ⟩
  · change HasDerivAt (fun s ↦ embedValleySpinor v κ_y ε ψ (Function.update x 0 s) w) _ (x 0)
    have h0 := hasDerivAt_phase_zero_mul κ_y ε x (liftValleyVec v (ψ (x 1)) w)
    cases v <;> simpa [embedValleySpinor_def, dΨ, e, liftValleyVec, mul_assoc] using h0
  · change HasDerivAt (fun s ↦ embedValleySpinor v κ_y ε ψ (Function.update x 1 s) w) _ (x 1)
    rcases w with i | i <;> cases v <;> first
      | simpa [embedValleySpinor_def, dΨ, e, liftValleyVec] using (hψw i).const_mul e
      | simpa [embedValleySpinor_def, dΨ, e, liftValleyVec] using hasDerivAt_const (x 1) (0 : ℂ)
  · change HasDerivAt (fun s ↦ embedValleySpinor v κ_y ε ψ (Function.update x 2 s) w) _ (x 2)
    have h2 := hasDerivAt_phase_two_mul κ_y ε x (liftValleyVec v (ψ (x 1)) w)
    cases v <;> simpa [embedValleySpinor_def, dΨ, e, liftValleyVec, mul_assoc] using h2
  · change HasDerivAt (fun s ↦ embedValleySpinor v κ_y ε ψ (Function.update x 3 s) w) _ (x 3)
    simpa [embedValleySpinor_def, dΨ] using
      hasDerivAt_const (x 3) (embedValleySpinor v κ_y ε ψ x w)
  · omega

private lemma hamiltonian_residual_embedValleySpinor (v : Valley) (F κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (ψ' : Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    let e := Complex.exp (I * (κ_y * x 2 - ε * x 0))
    let dΨ : Fin 4 → Fin 2 ⊕ Fin 2 → ℂ :=
      ![(-I * ε * e) • liftValleyVec v (ψ (x 1)), e • liftValleyVec v ψ',
        (I * κ_y * e) • liftValleyVec v (ψ (x 1)), 0]
    diracHamiltonianOp F x (embedValleySpinor v κ_y ε ψ x) dΨ - I • dΨ 0 =
      e • liftValleyVec v (valleyDiracRes v F κ_y ε (ψ (x 1)) ψ' (x 1)) := by
  intro e dΨ; have he : Complex.exp (I * (κ_y * x 2 - ε * x 0)) = e := rfl
  let dVec : Fin 4 → Fin 2 → ℂ := ![(-I * ε * e) • ψ (x 1), e • ψ', (I * κ_y * e) • ψ (x 1), 0]
  cases v
  · have hΨ : embedValleySpinor .K κ_y ε ψ x = Sum.elim (e • ψ (x 1)) (0 : Fin 2 → ℂ) := by
      rw [embedValleySpinor_K, he, smul_sum_elim, smul_zero]
    have hd : dΨ = fun μ ↦ Sum.elim (dVec μ) (0 : Fin 2 → ℂ) := by
      ext μ (i | i) <;> fin_cases μ <;> simp [dΨ, dVec, liftValleyVec]
    rw [hΨ, hd, diracHamiltonianOp_sum_elim]; ext (i | i)
    · fin_cases i <;> simp [dVec, liftValleyVec, mulVec_smul]
      · linear_combination (-(I * (κ_y : ℂ) * e * ψ (x 1) 1) + (ε : ℂ) * e * ψ (x 1) 0) *
          Complex.I_sq
      · linear_combination (I * (κ_y : ℂ) * e * ψ (x 1) 0 + (ε : ℂ) * e * ψ (x 1) 1) * Complex.I_sq
    · simp [liftValleyVec]
  · have hΨ : embedValleySpinor .KPrime κ_y ε ψ x = Sum.elim (0 : Fin 2 → ℂ) (e • ψ (x 1)) := by
      rw [embedValleySpinor_KPrime, he, smul_sum_elim, smul_zero]
    have hd : dΨ = fun μ ↦ Sum.elim (0 : Fin 2 → ℂ) (dVec μ) := by
      ext μ (i | i) <;> fin_cases μ <;> simp [dΨ, dVec, liftValleyVec]
    rw [hΨ, hd, diracHamiltonianOp_sum_elim]; ext (i | i)
    · simp [liftValleyVec]
    · fin_cases i <;> simp [dVec, liftValleyVec, mulVec_smul]
      · linear_combination (I * (κ_y : ℂ) * e * ψ (x 1) 1 + (ε : ℂ) * e * ψ (x 1) 0) * Complex.I_sq
      · linear_combination (-(I * (κ_y : ℂ) * e * ψ (x 1) 0) + (ε : ℂ) * e * ψ (x 1) 1) *
          Complex.I_sq

/-- **Plane-wave reduction of the $(3+1)$-dimensional Hamiltonian Dirac equation**:
`embedValleySpinor v κ_y ε ψ` solves $i \partial_t \Psi = \mathcal{H} \Psi$ on $\mathbb{R}^{1,3}$
if and only if $\psi$ solves `SolvesValleyDirac v F κ_y ε ψ` on $\mathbb{R}$. -/
theorem solvesHamiltonianDirac_embedValleySpinor_iff (v : Valley) (F κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) :
    SolvesHamiltonianDirac F (embedValleySpinor v κ_y ε ψ) ↔ SolvesValleyDirac v F κ_y ε ψ := by
  constructor
  · intro hH x₁
    let x : Fin 4 → ℝ := Pi.single 1 x₁
    have hx1 : x 1 = x₁ := by simp [x]
    obtain ⟨dΨ, hdΨ, heq⟩ := hH x
    let ψ' : Fin 2 → ℂ := fun i ↦
      match v with | .K => dΨ 1 (Sum.inl i) | .KPrime => dΨ 1 (Sum.inr i)
    have hψ' : HasDerivAt ψ ψ' x₁ := by
      rw [hasDerivAt_pi]; intro i; have hd1 := hasDerivAt_pi.mp (hdΨ 1)
      cases v
      · have hcomp := hd1 (Sum.inl i)
        have hfun : (fun s ↦ embedValleySpinor .K κ_y ε ψ (Function.update x 1 s) (Sum.inl i)) =
            fun s ↦ ψ s i := by ext s; simp [embedValleySpinor_def, x]
        rwa [hfun, hx1] at hcomp
      · have hcomp := hd1 (Sum.inr i)
        have hfun :
            (fun s ↦ embedValleySpinor .KPrime κ_y ε ψ (Function.update x 1 s) (Sum.inr i)) =
              fun s ↦ ψ s i := by ext s; simp [embedValleySpinor_def, x]
        rwa [hfun, hx1] at hcomp
    refine ⟨ψ', hψ', ?_⟩
    have hcanon := hasDerivAt_embedValleySpinor_partials v κ_y ε x (hx1 ▸ hψ')
    have hdΨ_eq : dΨ =
        ![(-I * ε * Complex.exp (I * (κ_y * x 2 - ε * x 0))) • liftValleyVec v (ψ (x 1)),
          Complex.exp (I * (κ_y * x 2 - ε * x 0)) • liftValleyVec v ψ',
          (I * κ_y * Complex.exp (I * (κ_y * x 2 - ε * x 0))) • liftValleyVec v (ψ (x 1)),
          0] := by ext μ w; exact (hdΨ μ).unique (hcanon μ) ▸ rfl
    have hres := hamiltonian_residual_embedValleySpinor v F κ_y ε ψ ψ' x
    dsimp only at hres; rw [← hdΨ_eq, sub_eq_zero.mpr heq.symm] at hres
    have hzero_vec : (0 : Fin 2 ⊕ Fin 2 → ℂ) =
        Complex.exp (I * (κ_y * x 2 - ε * x 0)) • liftValleyVec v 0 := by
      cases v <;> ext (i | i) <;> simp [liftValleyVec]
    rw [hzero_vec] at hres
    simpa [hx1] using
      liftValleyVec_injective v (smul_right_injective _ (Complex.exp_ne_zero _) hres.symm)
  · intro hV x
    obtain ⟨ψ', hψ', hres⟩ := hV (x 1)
    refine ⟨_, hasDerivAt_embedValleySpinor_partials v κ_y ε x hψ', ?_⟩
    have hid := hamiltonian_residual_embedValleySpinor v F κ_y ε ψ ψ' x; dsimp only at hid
    have hzero : Complex.exp (I * (κ_y * x 2 - ε * x 0)) •
        liftValleyVec v (valleyDiracRes v F κ_y ε (ψ (x 1)) ψ' (x 1)) = 0 := by
      rw [hres]; cases v <;> ext (i | i) <;> simp [liftValleyVec]
    rw [hzero, sub_eq_zero] at hid; exact hid.symm

/-- **Plane-wave reduction of the $(3+1)$-dimensional covariant Dirac equation**:
`embedValleySpinor v κ_y ε ψ` solves $i \gamma^\mu D_\mu \Psi = 0$ on $\mathbb{R}^{1,3}$ if and
only if $\psi$ solves `SolvesValleyDirac v F κ_y ε ψ` on $\mathbb{R}$. -/
theorem solvesCovariantDirac_embedValleySpinor_iff (v : Valley) (F κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) :
    SolvesCovariantDirac F (embedValleySpinor v κ_y ε ψ) ↔ SolvesValleyDirac v F κ_y ε ψ := by
  rw [solvesCovariantDirac_iff_hamiltonian, solvesHamiltonianDirac_embedValleySpinor_iff]

/-! ## Canonical $i \sigma_x$-multiplied system and sublattice component ODEs -/

/-- Canonical first-order residual obtained by left multiplication by $i \sigma_x$:
$\psi'(x) + \mathrm{sign}(v) \kappa_y \sigma_z \psi(x) - i (F x + \varepsilon) \sigma_x \psi(x)$. -/
def valleyCanonicalRes (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ψ' + ((v.sign * κ_y : ℝ) : ℂ) • (sigmaZ *ᵥ ψ) - (I * ((F * x + ε : ℝ) : ℂ)) • (sigmaX *ᵥ ψ)
/-- Defining formula for `Papers.arxiv_2409_04595.valleyCanonicalRes`. -/
theorem valleyCanonicalRes_def (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    valleyCanonicalRes v F κ_y ε ψ ψ' x = ψ' + ((v.sign * κ_y : ℝ) : ℂ) • (sigmaZ *ᵥ ψ) -
      (I * ((F * x + ε : ℝ) : ℂ)) • (sigmaX *ᵥ ψ) := (rfl)
@[simp] theorem valleyCanonicalRes_apply_zero (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ)
    (x : ℝ) : valleyCanonicalRes v F κ_y ε ψ ψ' x 0 =
      ψ' 0 + (v.sign * κ_y : ℂ) * ψ 0 - I * ((ε + F * x : ℝ) : ℂ) * ψ 1 := by
  simp only [valleyCanonicalRes_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sigmaZ_mulVec_zero,
    sigmaX_mulVec_zero, smul_eq_mul]; push_cast; ring
@[simp] theorem valleyCanonicalRes_apply_one (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ)
    (x : ℝ) : valleyCanonicalRes v F κ_y ε ψ ψ' x 1 =
      ψ' 1 - (v.sign * κ_y : ℂ) * ψ 1 - I * ((ε + F * x : ℝ) : ℂ) * ψ 0 := by
  simp only [valleyCanonicalRes_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sigmaZ_mulVec_one,
    sigmaX_mulVec_one, smul_eq_mul]; push_cast; ring

/-- Left multiplication of `valleyDiracRes` by $i \sigma_x$ produces `valleyCanonicalRes`. -/
theorem smul_sigmaX_mulVec_valleyDiracRes (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ) (x : ℝ) :
    (I • sigmaX) *ᵥ valleyDiracRes v F κ_y ε ψ ψ' x = valleyCanonicalRes v F κ_y ε ψ ψ' x := by
  rw [funext_iff, Fin.forall_fin_two]; constructor
  · simp only [Matrix.smul_mulVec, Pi.smul_apply, sigmaX_mulVec_zero, valleyDiracRes_apply_one,
      valleyCanonicalRes_apply_zero, smul_eq_mul]
    push_cast; linear_combination (-ψ' 0 - (v.sign : ℂ) * (κ_y : ℂ) * ψ 0) * Complex.I_sq
  · simp only [Matrix.smul_mulVec, Pi.smul_apply, sigmaX_mulVec_one, valleyDiracRes_apply_zero,
      valleyCanonicalRes_apply_one, smul_eq_mul]
    push_cast; linear_combination (-ψ' 1 + (v.sign : ℂ) * (κ_y : ℂ) * ψ 1) * Complex.I_sq
/-- Pointwise equivalence between `valleyDiracRes = 0` and `valleyCanonicalRes = 0`. -/
theorem valleyDiracRes_eq_zero_iff_canonical (v : Valley) (F κ_y ε : ℝ) (ψ ψ' : Fin 2 → ℂ)
    (x : ℝ) : valleyDiracRes v F κ_y ε ψ ψ' x = 0 ↔ valleyCanonicalRes v F κ_y ε ψ ψ' x = 0 := by
  rw [← smul_sigmaX_mulVec_valleyDiracRes]
  refine ⟨fun h ↦ by rw [h, mulVec_zero], fun h ↦ ?_⟩
  have hinv := congrArg (((-I) • sigmaX) *ᵥ ·) h
  have hsq : ((-I) • sigmaX) * (I • sigmaX) = 1 := by
    rw [smul_mul_smul_comm, sigmaX_mul_self, neg_mul, I_mul_I, neg_neg, one_smul]
  rwa [mulVec_mulVec, hsq, one_mulVec, mulVec_zero] at hinv
/-- Equivalence between `SolvesValleyDirac` and the canonical $i \sigma_x$-multiplied ODE. -/
theorem solvesValleyDirac_iff_canonical (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v F κ_y ε ψ ↔ ∀ x : ℝ, ∃ ψ' : Fin 2 → ℂ,
      HasDerivAt ψ ψ' x ∧ valleyCanonicalRes v F κ_y ε (ψ x) ψ' x = 0 := by
  simp only [solvesValleyDirac_iff, valleyDiracRes_eq_zero_iff_canonical]

/-- **Sublattice component ODE equivalence**: `SolvesValleyDirac v F κ_y ε ψ` holds if and only if
$\phi_A(x) = \psi(x)_0$ and $\phi_B(x) = \psi(x)_1$ satisfy the coupled first-order ODEs
$\partial_x \phi_A \pm \kappa_y \phi_A - i (\varepsilon + F x) \phi_B = 0$ and
$\partial_x \phi_B \mp \kappa_y \phi_B - i (\varepsilon + F x) \phi_A = 0$. -/
theorem solvesValleyDirac_iff_components (v : Valley) (F κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v F κ_y ε ψ ↔ ∀ x : ℝ, ∃ φA' φB' : ℂ,
      HasDerivAt (fun t ↦ ψ t 0) φA' x ∧ HasDerivAt (fun t ↦ ψ t 1) φB' x ∧
      φA' + (v.sign * κ_y : ℂ) * ψ x 0 - I * ((ε + F * x : ℝ) : ℂ) * ψ x 1 = 0 ∧
      φB' - (v.sign * κ_y : ℂ) * ψ x 1 - I * ((ε + F * x : ℝ) : ℂ) * ψ x 0 = 0 := by
  rw [solvesValleyDirac_iff_canonical]; refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨ψ', hderiv, hres⟩
    rw [hasDerivAt_pi, Fin.forall_fin_two] at hderiv; rw [funext_iff, Fin.forall_fin_two] at hres
    simp only [valleyCanonicalRes_apply_zero, valleyCanonicalRes_apply_one, Pi.zero_apply] at hres
    exact ⟨ψ' 0, ψ' 1, hderiv.1, hderiv.2, hres.1, hres.2⟩
  · rintro ⟨φA', φB', hdA, hdB, heqA, heqB⟩
    refine ⟨![φA', φB'], (hasDerivAt_pi.mpr <| Fin.forall_fin_two.mpr ⟨hdA, hdB⟩), ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp only [valleyCanonicalRes_apply_zero, valleyCanonicalRes_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]; exact ⟨heqA, heqB⟩

/-! ## Hard-wall boundary conditions, confined valley modes, and spinor norm density -/

/-- Half-bearded hard-wall boundary condition $(I - \sigma_z) \psi(\pm L / 2) = 0$. -/
def SatisfiesHardWallBC (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  (1 - sigmaZ) *ᵥ ψ (-L / 2) = 0 ∧ (1 - sigmaZ) *ᵥ ψ (L / 2) = 0
/-- Defining formula for `Papers.arxiv_2409_04595.SatisfiesHardWallBC`. -/
theorem satisfiesHardWallBC_def (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SatisfiesHardWallBC L ψ =
      ((1 - sigmaZ) *ᵥ ψ (-L / 2) = 0 ∧ (1 - sigmaZ) *ᵥ ψ (L / 2) = 0) := (rfl)
/-- The hard-wall boundary condition is equivalent to $\psi(-L/2)_1 = 0 \wedge \psi(L/2)_1 = 0$. -/
@[simp] theorem satisfiesHardWallBC_iff (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SatisfiesHardWallBC L ψ ↔ ψ (-L / 2) 1 = 0 ∧ ψ (L / 2) 1 = 0 := by
  rw [satisfiesHardWallBC_def, one_sub_sigmaZ_mulVec_eq_zero_iff,
    one_sub_sigmaZ_mulVec_eq_zero_iff]
/-- Complex scalar multiples preserve the hard-wall boundary condition. -/
theorem SatisfiesHardWallBC.smul {L : ℝ} {ψ : ℝ → Fin 2 → ℂ} (h : SatisfiesHardWallBC L ψ)
    (c : ℂ) : SatisfiesHardWallBC L (fun x ↦ c • ψ x) := by
  rw [satisfiesHardWallBC_iff] at h ⊢; simp [h.1, h.2]
/-- Sums preserve the hard-wall boundary condition. -/
theorem SatisfiesHardWallBC.add {L : ℝ} {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : SatisfiesHardWallBC L ψ₁) (h₂ : SatisfiesHardWallBC L ψ₂) :
    SatisfiesHardWallBC L (fun x ↦ ψ₁ x + ψ₂ x) := by
  rw [satisfiesHardWallBC_iff] at h₁ h₂ ⊢; simp [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A confined valley Dirac eigenmode on a stripe of width $L$. -/
def IsValleyDiracMode (v : Valley) (F κ_y ε L : ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  SolvesValleyDirac v F κ_y ε ψ ∧ SatisfiesHardWallBC L ψ
/-- Defining formula for `Papers.arxiv_2409_04595.IsValleyDiracMode`. -/
theorem isValleyDiracMode_def (v : Valley) (F κ_y ε L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    IsValleyDiracMode v F κ_y ε L ψ =
      (SolvesValleyDirac v F κ_y ε ψ ∧ SatisfiesHardWallBC L ψ) := (rfl)
/-- Logical characterization of `Papers.arxiv_2409_04595.IsValleyDiracMode`. -/
theorem isValleyDiracMode_iff (v : Valley) (F κ_y ε L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    IsValleyDiracMode v F κ_y ε L ψ ↔
      SolvesValleyDirac v F κ_y ε ψ ∧ SatisfiesHardWallBC L ψ := Iff.rfl
/-- Scaling closure of confined valley Dirac eigenmodes. -/
theorem IsValleyDiracMode.smul {v : Valley} {F κ_y ε L : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : IsValleyDiracMode v F κ_y ε L ψ) (c : ℂ) :
    IsValleyDiracMode v F κ_y ε L (fun x ↦ c • ψ x) := ⟨h.1.smul c, h.2.smul c⟩
/-- Superposition closure of confined valley Dirac eigenmodes at fixed parameters. -/
theorem IsValleyDiracMode.add {v : Valley} {F κ_y ε L : ℝ} {ψ₁ ψ₂ : ℝ → Fin 2 → ℂ}
    (h₁ : IsValleyDiracMode v F κ_y ε L ψ₁) (h₂ : IsValleyDiracMode v F κ_y ε L ψ₂) :
    IsValleyDiracMode v F κ_y ε L (fun x ↦ ψ₁ x + ψ₂ x) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
@[simp] theorem isValleyDiracMode_flip_neg_iff (v : Valley) (F κ_y ε L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    IsValleyDiracMode v.flip F (-κ_y) ε L ψ ↔ IsValleyDiracMode v F κ_y ε L ψ := by
  simp [isValleyDiracMode_iff]

/-- Pointwise Euclidean norm squared $|\phi_A(x)|^2 + |\phi_B(x)|^2$ of a two-component spinor. -/
noncomputable def spinorNormSq (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : ℝ := ‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2
/-- Defining formula for `Papers.arxiv_2409_04595.spinorNormSq`. -/
theorem spinorNormSq_def (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    spinorNormSq ψ x = ‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2 := (rfl)
@[simp] theorem spinorNormSq_zero (x : ℝ) : spinorNormSq 0 x = 0 := by simp [spinorNormSq_def]
@[simp] theorem spinorNormSq_smul (c : ℂ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    spinorNormSq (fun t ↦ c • ψ t) x = ‖c‖ ^ 2 * spinorNormSq ψ x := by
  simp only [spinorNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul]; ring
/-- `spinorNormSq` is everywhere nonnegative. -/
theorem spinorNormSq_nonneg (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : 0 ≤ spinorNormSq ψ x := by
  rw [spinorNormSq_def]; positivity
@[simp] theorem spinorNormSq_eq_zero_iff (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    spinorNormSq ψ x = 0 ↔ ψ x = 0 := by
  rw [spinorNormSq_def, funext_iff, Fin.forall_fin_two]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  have h0 : ‖ψ x 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ x 0‖, sq_nonneg ‖ψ x 1‖]
  have h1 : ‖ψ x 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ x 0‖, sq_nonneg ‖ψ x 1‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h0), norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
/-- The complex Hermitian inner product `star (ψ x) ⬝ᵥ ψ x` equals `spinorNormSq ψ x`. -/
theorem star_dotProduct_self_eq_spinorNormSq (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    star (ψ x) ⬝ᵥ ψ x = (spinorNormSq ψ x : ℂ) := by
  rw [spinorNormSq_def, dotProduct, Fin.sum_univ_two]; simp [Complex.conj_mul']
/-- The real part of `star (ψ x) ⬝ᵥ ψ x` equals `spinorNormSq ψ x`. -/
theorem re_star_dotProduct_self_eq_spinorNormSq (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    (star (ψ x) ⬝ᵥ ψ x).re = spinorNormSq ψ x := by
  rw [star_dotProduct_self_eq_spinorNormSq, Complex.ofReal_re]

/-- Non-vacuity witness: for every valley $v$, momentum $\kappa_y$, and stripe width $L$, the
sublattice-$A$-polarized zero-energy mode $\psi(x) = (\exp(-\mathrm{sign}(v)\kappa_y x), 0)$ is a
strictly positive-norm confined valley Dirac mode solving the covariant $(3+1)$ Dirac equation. -/
theorem exists_nontrivial_valleyDiracMode (v : Valley) (κ_y L : ℝ) :
    ∃ ψ : ℝ → Fin 2 → ℂ, IsValleyDiracMode v 0 κ_y 0 L ψ ∧
      SolvesCovariantDirac 0 (embedValleySpinor v κ_y 0 ψ) ∧ ∀ x : ℝ, 0 < spinorNormSq ψ x := by
  let ψ : ℝ → Fin 2 → ℂ := fun x ↦ ![Complex.exp (-(v.sign * κ_y : ℂ) * (x : ℂ)), 0]
  have hsolves : SolvesValleyDirac v 0 κ_y 0 ψ := by
    rw [solvesValleyDirac_iff_components]; intro x
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(v.sign * κ_y : ℂ) * (t : ℂ)))
        ((-(v.sign * κ_y : ℂ)) * Complex.exp (-(v.sign * κ_y : ℂ) * (x : ℂ))) x := by
      simpa using hasDerivAt_cexp_affine_mul 0 (-(v.sign * κ_y : ℂ)) 1 x
    refine ⟨(-(v.sign * κ_y : ℂ)) * Complex.exp (-(v.sign * κ_y : ℂ) * (x : ℂ)), 0,
      by simpa [ψ] using hexp, by simpa [ψ] using hasDerivAt_const x (0 : ℂ),
      by simp [ψ], by simp [ψ]⟩
  refine ⟨ψ, ⟨hsolves, by simp [ψ]⟩,
    (solvesCovariantDirac_embedValleySpinor_iff v 0 κ_y 0 ψ).mpr hsolves, fun x ↦ ?_⟩
  rw [spinorNormSq_def]
  have hpos : 0 < ‖ψ x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simp [ψ, Complex.exp_ne_zero]))
  linarith [sq_nonneg ‖ψ x 1‖]

end Papers.arxiv_2409_04595

end
