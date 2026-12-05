module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases

/-!
# Continuous Nonlocal Cahn-Hilliard Model, Mobilities, and Reference Potentials

This module formalizes Sections 1 and 2 (mobilities, microscopic Blume-Capel Hamiltonian, Kac
rescaling, and reference free-energy potentials) of Rainey Lyons, Grigor Nika, and Adrian Muntean,
*A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*
(`arXiv:2404.03990v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03990.kacPotential`: rescaled Kac interaction kernel
  $J_\gamma(r) = \gamma^d J(\gamma r)$, with mass preservation `integral_kacPotential`.
- `Papers.arxiv_2404_03990.blumeCapelHamiltonian`: microscopic Blume-Capel Hamiltonian on a
  finite lattice subset $V \subset \mathbb{Z}^d$.
- `Papers.arxiv_2404_03990.degenerateMobility`: two-phase degenerate mobility
  $M(\rho) = \beta(1 + \rho)(1 - \rho)$.
- `Papers.arxiv_2404_03990.marraMobility`: ternary $2 \times 2$ degenerate mobility matrix
  $\bar{M}(m, \phi)$, its positive-semidefiniteness on $|m| \le \phi \le 1$, and its $\phi = 1$
  reduction to `degenerateMobility`.
- `Papers.arxiv_2404_03990.floryHugginsPotential`, `floryHugginsConvex`,
  `floryHugginsConcavePart`, `floryHugginsConvexDeriv`, `floryHugginsConcaveDeriv`: Flory-Huggins
  potential and convex splitting, with continuity, derivatives, and strict convexity.
- `Papers.arxiv_2404_03990.marraFreeEnergyDensity`: ternary free-energy density $g(m, \phi)$ and
  its exact algebraic link at $\phi = 1$ to `floryHugginsPotential`.
- `Papers.arxiv_2404_03990.ginzburgLandauPotential`, `ginzburgLandauConvex`,
  `ginzburgLandauConcavePart`, `ginzburgLandauConvexDeriv`, `ginzburgLandauConcaveDeriv`:
  Ginzburg-Landau double-well potential and convex splitting.

## Source correspondence

- Section 1, Eq. (2): `marraMobility`, `det_marraMobility`, `marraMobility_quadForm_nonneg`,
  `marraMobility_one`.
- Section 1, unnumbered ternary free-energy density $g(m, \phi)$ and $\phi \equiv 1$ reduction
  (Eq. (6)): `marraFreeEnergyDensity`, `marraFreeEnergyDensity_half_one`,
  `floryHugginsPotential_eq_two_mul_marraFreeEnergyDensity_one`.
- Section 1, Eqs. (3)--(4): `blumeCapelHamiltonian`, `kacPotential`, `integral_kacPotential`.
- Section 2 (following Eq. (7)): `degenerateMobility` and sign/vanishing lemmas.
- Section 2, Eqs. (9)--(10): `floryHugginsPotential`, `ginzburgLandauPotential`, and
  convex-splitting theorems.

## Implementation notes

At $\phi = 1$ the ternary logarithmic entropy terms in Section 1 carry a factor of $1/2$ relative
to the two-phase Flory-Huggins convention in Section 2 (Eq. (9)), so $g(\rho, 1)$ matches the
Flory-Huggins potential upon rescaling $\beta \mapsto \beta / 2$
(`marraFreeEnergyDensity_half_one`).
-/

public section

open MeasureTheory
open scoped Topology Matrix

namespace Papers.arxiv_2404_03990

/-! ### Section 1: Kac Interaction Potential and Blume-Capel Lattice Hamiltonian -/

/-- Rescaled Kac interaction potential $J_\gamma(r) = \gamma^d J(\gamma r)$ on $\mathbb{R}^d$ with
interaction range $\gamma^{-1}$. -/
noncomputable def kacPotential (d : ℕ) (γ : ℝ) (J : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  γ ^ d * J (γ • r)

theorem kacPotential_def (d : ℕ) (γ : ℝ) (J : EuclideanSpace ℝ (Fin d) → ℝ) :
    kacPotential d γ J = fun r ↦ γ ^ d * J (γ • r) := by
  delta kacPotential; rfl

@[simp]
theorem kacPotential_apply (d : ℕ) (γ : ℝ) (J : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    kacPotential d γ J r = γ ^ d * J (γ • r) := by
  delta kacPotential; rfl

/-- Kac rescaling preserves reflection symmetry $J(-r) = J(r)$. -/
theorem kacPotential_neg {d : ℕ} (γ : ℝ) {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : ∀ r, J (-r) = J r) (r : EuclideanSpace ℝ (Fin d)) :
    kacPotential d γ J (-r) = kacPotential d γ J r := by
  simp [smul_neg, hJ]

/-- Kac rescaling preserves nonnegativity for $\gamma \ge 0$. -/
theorem kacPotential_nonneg {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {J : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ : ∀ r, 0 ≤ J r) (r : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kacPotential d γ J r :=
  mul_nonneg (pow_nonneg hγ d) (hJ (γ • r))

/-- If $J$ vanishes outside the open unit ball, then $J_\gamma$ vanishes for $\|r\| \ge \gamma^{-1}$
when $\gamma > 0$. -/
theorem kacPotential_eq_zero_of_inv_le_norm {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {J : EuclideanSpace ℝ (Fin d) → ℝ} (hJ : ∀ r, 1 ≤ ‖r‖ → J r = 0)
    {r : EuclideanSpace ℝ (Fin d)} (hr : γ⁻¹ ≤ ‖r‖) :
    kacPotential d γ J r = 0 := by
  have h1 : 1 ≤ ‖γ • r‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    calc
      1 = γ * γ⁻¹ := (mul_inv_cancel₀ hγ.ne').symm
      _ ≤ γ * ‖r‖ := mul_le_mul_of_nonneg_left hr hγ.le
  simp [hJ _ h1]

/-- Kac rescaling preserves total Lebesgue integral on $\mathbb{R}^d$ for all $\gamma > 0$. -/
theorem integral_kacPotential (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (J : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ r, kacPotential d γ J r) = ∫ r, J r := by
  simp only [kacPotential_apply]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume J γ (hR := hγ.le),
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d hγ.ne'), one_mul]

/-- Microscopic Blume-Capel lattice Hamiltonian on a finite box $V \subset \mathbb{Z}^d$ with
pairwise interaction $J_\gamma$, magnetic field $h_1$, and chemical potential $h_2$. -/
noncomputable def blumeCapelHamiltonian {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₁ h₂ : ℝ) (σ : (Fin d → ℤ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ V, ∑ x' ∈ V.erase x, Jγ (x - x') * (σ x - σ x') ^ 2 -
    ∑ x ∈ V, h₁ * σ x - ∑ x ∈ V, h₂ * (σ x) ^ 2

theorem blumeCapelHamiltonian_def {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₁ h₂ : ℝ) (σ : (Fin d → ℤ) → ℝ) :
    blumeCapelHamiltonian V Jγ h₁ h₂ σ =
      (1 / 2 : ℝ) * ∑ x ∈ V, ∑ x' ∈ V.erase x, Jγ (x - x') * (σ x - σ x') ^ 2 -
        ∑ x ∈ V, h₁ * σ x - ∑ x ∈ V, h₂ * (σ x) ^ 2 := by
  delta blumeCapelHamiltonian; rfl

@[simp]
theorem blumeCapelHamiltonian_zero {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₁ h₂ : ℝ) :
    blumeCapelHamiltonian V Jγ h₁ h₂ 0 = 0 := by
  simp [blumeCapelHamiltonian]

/-- Joint spin-field flip symmetry $(h_1, \sigma) \mapsto (-h_1, -\sigma)$ of the Blume-Capel
Hamiltonian. -/
theorem blumeCapelHamiltonian_neg_field {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₁ h₂ : ℝ) (σ : (Fin d → ℤ) → ℝ) :
    blumeCapelHamiltonian V Jγ (-h₁) h₂ (-σ) = blumeCapelHamiltonian V Jγ h₁ h₂ σ := by
  simp only [blumeCapelHamiltonian, Pi.neg_apply, neg_mul_neg, neg_sq]
  congr 3
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  ring

/-- Spin-flip symmetry $\sigma \mapsto -\sigma$ of the Blume-Capel Hamiltonian at zero external
magnetic field $h_1 = 0$. -/
@[simp]
theorem blumeCapelHamiltonian_neg {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₂ : ℝ) (σ : (Fin d → ℤ) → ℝ) :
    blumeCapelHamiltonian V Jγ 0 h₂ (-σ) = blumeCapelHamiltonian V Jγ 0 h₂ σ := by
  simpa using blumeCapelHamiltonian_neg_field V Jγ 0 h₂ σ

/-- Evaluation of the Blume-Capel Hamiltonian on a spatially constant spin configuration
$\sigma \equiv c$, where pairwise exchange terms vanish identically. -/
@[simp]
theorem blumeCapelHamiltonian_const {d : ℕ} (V : Finset (Fin d → ℤ))
    (Jγ : (Fin d → ℤ) → ℝ) (h₁ h₂ c : ℝ) :
    blumeCapelHamiltonian V Jγ h₁ h₂ (fun _ ↦ c) =
      -(V.card : ℝ) * (h₁ * c + h₂ * c ^ 2) := by
  simp only [blumeCapelHamiltonian, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Sections 1 & 2: Two-Phase Degenerate Mobility and Ternary Marra-Mourragui Mobility -/

/-- Scalar two-phase degenerate mobility $M(\rho) = \beta (1 + \rho)(1 - \rho)$ with inverse
temperature $\beta$. -/
noncomputable def degenerateMobility (β ρ : ℝ) : ℝ :=
  β * (1 + ρ) * (1 - ρ)

theorem degenerateMobility_def (β ρ : ℝ) :
    degenerateMobility β ρ = β * (1 + ρ) * (1 - ρ) := by
  delta degenerateMobility; rfl

theorem degenerateMobility_eq_one_sub_sq (β ρ : ℝ) :
    degenerateMobility β ρ = β * (1 - ρ ^ 2) := by
  rw [degenerateMobility_def]
  ring

@[simp]
theorem degenerateMobility_neg (β ρ : ℝ) :
    degenerateMobility β (-ρ) = degenerateMobility β ρ := by
  rw [degenerateMobility_eq_one_sub_sq, degenerateMobility_eq_one_sub_sq, neg_sq]

@[simp]
theorem degenerateMobility_one (β : ℝ) : degenerateMobility β 1 = 0 := by
  simp [degenerateMobility]

theorem degenerateMobility_neg_one (β : ℝ) : degenerateMobility β (-1) = 0 := by
  simp [degenerateMobility]

@[simp]
theorem degenerateMobility_zero (β : ℝ) : degenerateMobility β 0 = β := by
  simp [degenerateMobility]

/-- The degenerate mobility is nonnegative on the physical phase interval $|\rho| \le 1$ when
$\beta \ge 0$. -/
theorem degenerateMobility_nonneg {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : |ρ| ≤ 1) :
    0 ≤ degenerateMobility β ρ := by
  rcases abs_le.mp hρ with ⟨h1, h2⟩
  rw [degenerateMobility_def]
  exact mul_nonneg (mul_nonneg hβ (by linarith)) (by linarith)

/-- The degenerate mobility is strictly positive in the spinodal interior $|\rho| < 1$ when
$\beta > 0$. -/
theorem degenerateMobility_pos {β ρ : ℝ} (hβ : 0 < β) (hρ : |ρ| < 1) :
    0 < degenerateMobility β ρ := by
  rcases abs_lt.mp hρ with ⟨h1, h2⟩
  rw [degenerateMobility_def]
  exact mul_pos (mul_pos hβ (by linarith)) (by linarith)

/-- Outside the physical phase interval ($|\rho| > 1$), the mobility becomes strictly negative when
$\beta > 0$. -/
theorem degenerateMobility_neg_of_one_lt {β ρ : ℝ} (hβ : 0 < β) (hρ : 1 < |ρ|) :
    degenerateMobility β ρ < 0 := by
  rw [degenerateMobility_eq_one_sub_sq]
  have hsq : 1 < ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith
  exact mul_neg_of_pos_of_neg hβ (by linarith)

/-- Ternary $2 \times 2$ degenerate mobility matrix $\bar{M}(m, \phi)$ of the Marra-Mourragui
system, written polynomially so that $\phi = 1$ is smooth without removable division by zero. -/
noncomputable def marraMobility (β m φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β * ((1 - φ) * φ + (φ ^ 2 - m ^ 2)), β * (1 - φ) * m],
              ![β * (1 - φ) * m, β * (1 - φ) * φ]]

theorem marraMobility_def (β m φ : ℝ) :
    marraMobility β m φ =
      Matrix.of ![![β * ((1 - φ) * φ + (φ ^ 2 - m ^ 2)), β * (1 - φ) * m],
                  ![β * (1 - φ) * m, β * (1 - φ) * φ]] := by
  delta marraMobility; rfl

@[simp]
theorem marraMobility_apply_zero_zero (β m φ : ℝ) :
    marraMobility β m φ 0 0 = β * ((1 - φ) * φ + (φ ^ 2 - m ^ 2)) := by
  delta marraMobility; rfl

@[simp]
theorem marraMobility_apply_zero_one (β m φ : ℝ) :
    marraMobility β m φ 0 1 = β * (1 - φ) * m := by
  delta marraMobility; rfl

@[simp]
theorem marraMobility_apply_one_zero (β m φ : ℝ) :
    marraMobility β m φ 1 0 = β * (1 - φ) * m := by
  delta marraMobility; rfl

@[simp]
theorem marraMobility_apply_one_one (β m φ : ℝ) :
    marraMobility β m φ 1 1 = β * (1 - φ) * φ := by
  delta marraMobility; rfl

theorem marraMobility_zero_zero_eq (β m φ : ℝ) :
    marraMobility β m φ 0 0 = β * (φ - m ^ 2) := by
  rw [marraMobility_apply_zero_zero]
  ring

/-- Away from the pure-solute limit $\phi = 1$, entry $(0, 0)$ of `marraMobility` coincides with
the factored rational expression $\beta (1 - \phi)(\phi + (\phi^2 - m^2)/(1 - \phi))$. -/
theorem marraMobility_zero_zero_eq_div (β m : ℝ) {φ : ℝ} (hφ : φ ≠ 1) :
    marraMobility β m φ 0 0 = β * (1 - φ) * (φ + (φ ^ 2 - m ^ 2) / (1 - φ)) := by
  have h1 : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.symm
  rw [marraMobility_apply_zero_zero]
  field_simp [h1]

/-- The ternary Marra-Mourragui mobility matrix is symmetric. -/
theorem isSymm_marraMobility (β m φ : ℝ) : (marraMobility β m φ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant factorization $\det \bar{M}(m, \phi) = \beta^2 (1 - \phi)(\phi^2 - m^2)$. -/
theorem det_marraMobility (β m φ : ℝ) :
    (marraMobility β m φ).det = β ^ 2 * (1 - φ) * (φ ^ 2 - m ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [marraMobility_apply_zero_zero, marraMobility_apply_zero_one,
    marraMobility_apply_one_zero, marraMobility_apply_one_one]
  ring

/-- Trace of the ternary Marra-Mourragui mobility matrix. -/
theorem trace_marraMobility (β m φ : ℝ) :
    (marraMobility β m φ).trace = β * (2 * φ - φ ^ 2 - m ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, marraMobility_apply_zero_zero,
    marraMobility_apply_one_one]
  ring

/-- Positive-semidefiniteness of the ternary Marra-Mourragui mobility quadratic form throughout
the physical state triangle $|m| \le \phi \le 1$ for $\beta \ge 0$. -/
theorem marraMobility_quadForm_nonneg {β m φ : ℝ} (hβ : 0 ≤ β) (hm : |m| ≤ φ) (hφ : φ ≤ 1)
    (v : Fin 2 → ℝ) :
    0 ≤ dotProduct v (marraMobility β m φ *ᵥ v) := by
  rcases abs_le.mp hm with ⟨hm1, hm2⟩
  have h_id : dotProduct v (marraMobility β m φ *ᵥ v) =
      β * ((φ - m) * (φ + m) * v 0 ^ 2 +
        (1 - φ) / 2 * ((φ - m) * (v 0 - v 1) ^ 2 + (φ + m) * (v 0 + v 1) ^ 2)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, marraMobility_apply_zero_zero,
      marraMobility_apply_zero_one, marraMobility_apply_one_zero, marraMobility_apply_one_one]
    ring
  rw [h_id]
  have h_sub : 0 ≤ φ - m := by linarith
  have h_add : 0 ≤ φ + m := by linarith
  have h_one : 0 ≤ 1 - φ := by linarith
  positivity

/-- At full solute concentration $\phi = 1$, the $(0, 0)$ entry of `marraMobility` reduces to the
two-phase scalar `degenerateMobility`. -/
theorem marraMobility_one_zero_zero (β ρ : ℝ) :
    marraMobility β ρ 1 0 0 = degenerateMobility β ρ := by
  rw [marraMobility_apply_zero_zero, degenerateMobility_eq_one_sub_sq]
  ring

theorem marraMobility_one_zero_one (β ρ : ℝ) : marraMobility β ρ 1 0 1 = 0 := by
  simp

theorem marraMobility_one_one_zero (β ρ : ℝ) : marraMobility β ρ 1 1 0 = 0 := by
  simp

theorem marraMobility_one_one_one (β ρ : ℝ) : marraMobility β ρ 1 1 1 = 0 := by
  simp

/-- Full matrix form of the two-phase reduction $\bar{M}(\rho, 1) = \mathrm{diag}(M(\rho), 0)$. -/
theorem marraMobility_one (β ρ : ℝ) :
    marraMobility β ρ 1 = Matrix.of ![![degenerateMobility β ρ, 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact marraMobility_one_zero_zero β ρ
  · exact marraMobility_one_zero_one β ρ
  · exact marraMobility_one_one_zero β ρ
  · exact marraMobility_one_one_one β ρ

/-! ### Section 2: Flory-Huggins Potential, Convex Splitting, and Ternary Reduction -/

/-- Flory-Huggins logarithmic free-energy potential
$f(\rho) = \beta^{-1}[(1 - \rho)\log((1 - \rho)/2) + (1 + \rho)\log((1 + \rho)/2)] + (1 - \rho^2)$.
-/
noncomputable def floryHugginsPotential (β ρ : ℝ) : ℝ :=
  β⁻¹ * ((1 - ρ) * Real.log ((1 - ρ) / 2) + (1 + ρ) * Real.log ((1 + ρ) / 2)) + (1 - ρ ^ 2)

/-- Convex logarithmic entropy part $f_c(\rho)$ of the Flory-Huggins splitting. -/
noncomputable def floryHugginsConvex (β ρ : ℝ) : ℝ :=
  β⁻¹ * ((1 - ρ) * Real.log ((1 - ρ) / 2) + (1 + ρ) * Real.log ((1 + ρ) / 2))

/-- Convex expansive quadratic part $f_e(\rho) = \rho^2 - 1$ subtracted in the Flory-Huggins
splitting $f = f_c - f_e$. -/
noncomputable def floryHugginsConcavePart (ρ : ℝ) : ℝ :=
  ρ ^ 2 - 1

/-- Derivative $f_c'(\rho) = \beta^{-1} \log((1 + \rho)/(1 - \rho))$ of `floryHugginsConvex` on
$(-1, 1)$. -/
noncomputable def floryHugginsConvexDeriv (β ρ : ℝ) : ℝ :=
  β⁻¹ * Real.log ((1 + ρ) / (1 - ρ))

/-- Derivative $f_e'(\rho) = 2\rho$ of `floryHugginsConcavePart`. -/
noncomputable def floryHugginsConcaveDeriv (ρ : ℝ) : ℝ :=
  2 * ρ

theorem floryHugginsPotential_def (β ρ : ℝ) :
    floryHugginsPotential β ρ =
      β⁻¹ * ((1 - ρ) * Real.log ((1 - ρ) / 2) + (1 + ρ) * Real.log ((1 + ρ) / 2)) +
        (1 - ρ ^ 2) := by
  delta floryHugginsPotential; rfl

theorem floryHugginsConvex_def (β ρ : ℝ) :
    floryHugginsConvex β ρ =
      β⁻¹ * ((1 - ρ) * Real.log ((1 - ρ) / 2) + (1 + ρ) * Real.log ((1 + ρ) / 2)) := by
  delta floryHugginsConvex; rfl

theorem floryHugginsConcavePart_def (ρ : ℝ) :
    floryHugginsConcavePart ρ = ρ ^ 2 - 1 := by
  delta floryHugginsConcavePart; rfl

theorem floryHugginsConvexDeriv_def (β ρ : ℝ) :
    floryHugginsConvexDeriv β ρ = β⁻¹ * Real.log ((1 + ρ) / (1 - ρ)) := by
  delta floryHugginsConvexDeriv; rfl

theorem floryHugginsConcaveDeriv_def (ρ : ℝ) :
    floryHugginsConcaveDeriv ρ = 2 * ρ := by
  delta floryHugginsConcaveDeriv; rfl

/-- Canonical difference-of-convex decomposition $f(\rho) = f_c(\rho) - f_e(\rho)$ for the
Flory-Huggins potential. -/
theorem floryHugginsPotential_eq_sub (β ρ : ℝ) :
    floryHugginsPotential β ρ = floryHugginsConvex β ρ - floryHugginsConcavePart ρ := by
  rw [floryHugginsPotential_def, floryHugginsConvex_def, floryHugginsConcavePart_def]
  ring

@[simp]
theorem floryHugginsConvex_neg (β ρ : ℝ) :
    floryHugginsConvex β (-ρ) = floryHugginsConvex β ρ := by
  simp only [floryHugginsConvex_def, sub_neg_eq_add]
  have h1 : (1 + -ρ : ℝ) = 1 - ρ := by ring
  rw [h1, add_comm]

@[simp]
theorem floryHugginsConcavePart_neg (ρ : ℝ) :
    floryHugginsConcavePart (-ρ) = floryHugginsConcavePart ρ := by
  simp [floryHugginsConcavePart_def]

@[simp]
theorem floryHugginsPotential_neg (β ρ : ℝ) :
    floryHugginsPotential β (-ρ) = floryHugginsPotential β ρ := by
  rw [floryHugginsPotential_eq_sub, floryHugginsPotential_eq_sub, floryHugginsConvex_neg,
    floryHugginsConcavePart_neg]

@[simp]
theorem floryHugginsConvexDeriv_neg (β ρ : ℝ) :
    floryHugginsConvexDeriv β (-ρ) = -floryHugginsConvexDeriv β ρ := by
  simp only [floryHugginsConvexDeriv_def, sub_neg_eq_add]
  have h1 : (1 + -ρ) / (1 + ρ) = ((1 + ρ) / (1 - ρ))⁻¹ := by
    rw [inv_div]
    congr 1
  rw [h1, Real.log_inv, mul_neg]

@[simp]
theorem floryHugginsConcaveDeriv_neg (ρ : ℝ) :
    floryHugginsConcaveDeriv (-ρ) = -floryHugginsConcaveDeriv ρ := by
  simp [floryHugginsConcaveDeriv_def]

@[simp]
theorem floryHugginsConvex_one (β : ℝ) : floryHugginsConvex β 1 = 0 := by
  norm_num [floryHugginsConvex_def]

theorem floryHugginsConvex_neg_one (β : ℝ) : floryHugginsConvex β (-1) = 0 := by
  rw [← floryHugginsConvex_neg, neg_neg, floryHugginsConvex_one]

@[simp]
theorem floryHugginsPotential_one (β : ℝ) : floryHugginsPotential β 1 = 0 := by
  norm_num [floryHugginsPotential_def]

theorem floryHugginsPotential_neg_one (β : ℝ) : floryHugginsPotential β (-1) = 0 := by
  rw [← floryHugginsPotential_neg, neg_neg, floryHugginsPotential_one]

theorem floryHugginsPotential_zero (β : ℝ) :
    floryHugginsPotential β 0 = 1 - 2 * β⁻¹ * Real.log 2 := by
  rw [floryHugginsPotential_def]
  have hlog : Real.log ((1 - 0) / 2) = -Real.log 2 := by
    rw [sub_zero, one_div, Real.log_inv]
  have hlog' : Real.log ((1 + 0) / 2) = -Real.log 2 := by
    rw [add_zero, one_div, Real.log_inv]
  rw [hlog, hlog']
  ring

@[simp]
theorem floryHugginsConvexDeriv_zero (β : ℝ) : floryHugginsConvexDeriv β 0 = 0 := by
  simp [floryHugginsConvexDeriv_def]

/-- Global continuity of `floryHugginsConvex` via continuity of $x \mapsto x \log x$ at $0$. -/
theorem continuous_floryHugginsConvex (β : ℝ) : Continuous (floryHugginsConvex β) := by
  have heq : floryHugginsConvex β = fun ρ ↦
      β⁻¹ * (2 * (((1 - ρ) / 2) * Real.log ((1 - ρ) / 2)) +
        2 * (((1 + ρ) / 2) * Real.log ((1 + ρ) / 2))) := by
    ext ρ
    rw [floryHugginsConvex_def]
    ring
  rw [heq]
  refine continuous_const.mul ?_
  refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
  · exact Real.continuous_mul_log.comp ((continuous_const.sub continuous_id).div_const 2)
  · exact Real.continuous_mul_log.comp ((continuous_const.add continuous_id).div_const 2)

/-- Continuity of `floryHugginsConvex` on $[-1, 1]$ (including the endpoints $\pm 1$). -/
theorem continuousOn_floryHugginsConvex (β : ℝ) :
    ContinuousOn (floryHugginsConvex β) (Set.Icc (-1) 1) :=
  (continuous_floryHugginsConvex β).continuousOn

/-- Global continuity of `floryHugginsPotential`. -/
theorem continuous_floryHugginsPotential (β : ℝ) : Continuous (floryHugginsPotential β) := by
  have heq : floryHugginsPotential β =
      fun ρ ↦ floryHugginsConvex β ρ - floryHugginsConcavePart ρ :=
    funext (floryHugginsPotential_eq_sub β)
  rw [heq]
  exact (continuous_floryHugginsConvex β).sub ((continuous_id.pow 2).sub continuous_const)

/-- Continuity of `floryHugginsPotential` on the physical interval $[-1, 1]$. -/
theorem continuousOn_floryHugginsPotential (β : ℝ) :
    ContinuousOn (floryHugginsPotential β) (Set.Icc (-1) 1) :=
  (continuous_floryHugginsPotential β).continuousOn

/-- Interior derivative of `floryHugginsConvex` on $(-1, 1)$ for any parameter
$\beta \in \mathbb{R}$. -/
theorem hasDerivAt_floryHugginsConvex (β : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    HasDerivAt (floryHugginsConvex β) (floryHugginsConvexDeriv β ρ) ρ := by
  rcases hρ with ⟨h1, h2⟩
  have hm_ne : (1 - ρ) / 2 ≠ 0 := by linarith
  have hp_ne : (1 + ρ) / 2 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) (-1 / 2) ρ := by
    simpa using ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).div_const (2 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) ρ := by
    simpa using ((hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_id ρ)).div_const (2 : ℝ)
  have hlog1 := (Real.hasDerivAt_mul_log hm_ne).comp ρ hd1
  have hlog2 := (Real.hasDerivAt_mul_log hp_ne).comp ρ hd2
  have hcomb : HasDerivAt
      (fun x ↦ β⁻¹ * (2 * (((1 - x) / 2) * Real.log ((1 - x) / 2)) +
        2 * (((1 + x) / 2) * Real.log ((1 + x) / 2))))
      (β⁻¹ * (2 * ((Real.log ((1 - ρ) / 2) + 1) * (-1 / 2)) +
        2 * ((Real.log ((1 + ρ) / 2) + 1) * (1 / 2)))) ρ :=
    ((hlog1.const_mul 2).add (hlog2.const_mul 2)).const_mul β⁻¹
  have hfun : (fun x ↦ β⁻¹ * (2 * (((1 - x) / 2) * Real.log ((1 - x) / 2)) +
      2 * (((1 + x) / 2) * Real.log ((1 + x) / 2)))) = floryHugginsConvex β := by
    ext x
    rw [floryHugginsConvex_def]
    ring
  have hval : β⁻¹ * (2 * ((Real.log ((1 - ρ) / 2) + 1) * (-1 / 2)) +
      2 * ((Real.log ((1 + ρ) / 2) + 1) * (1 / 2))) =
      floryHugginsConvexDeriv β ρ := by
    have hsub : 2 * ((Real.log ((1 - ρ) / 2) + 1) * (-1 / 2)) +
        2 * ((Real.log ((1 + ρ) / 2) + 1) * (1 / 2)) =
        Real.log ((1 + ρ) / 2) - Real.log ((1 - ρ) / 2) := by ring
    rw [hsub, ← Real.log_div hp_ne hm_ne, floryHugginsConvexDeriv_def]
    congr 2
    field_simp
  rwa [hfun, hval] at hcomb

/-- Derivative of `floryHugginsConcavePart` on $\mathbb{R}$. -/
theorem hasDerivAt_floryHugginsConcavePart (ρ : ℝ) :
    HasDerivAt floryHugginsConcavePart (floryHugginsConcaveDeriv ρ) ρ := by
  rw [floryHugginsConcaveDeriv_def]
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).pow 2).sub_const 1
  have hfun : (fun x : ℝ ↦ x ^ 2 - 1) = floryHugginsConcavePart :=
    funext fun x ↦ (floryHugginsConcavePart_def x).symm
  rwa [hfun] at h

/-- Interior derivative of `floryHugginsPotential` on $(-1, 1)$. -/
theorem hasDerivAt_floryHugginsPotential (β : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    HasDerivAt (floryHugginsPotential β)
      (floryHugginsConvexDeriv β ρ - floryHugginsConcaveDeriv ρ) ρ := by
  have heq : floryHugginsPotential β =
      fun x ↦ floryHugginsConvex β x - floryHugginsConcavePart x :=
    funext (floryHugginsPotential_eq_sub β)
  rw [heq]
  exact (hasDerivAt_floryHugginsConvex β hρ).sub (hasDerivAt_floryHugginsConcavePart ρ)

/-- Continuity of `floryHugginsConvexDeriv` on $(-1, 1)$. -/
theorem continuousOn_floryHugginsConvexDeriv (β : ℝ) :
    ContinuousOn (floryHugginsConvexDeriv β) (Set.Ioo (-1) 1) := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
  · exact (continuousOn_const.add continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) fun x hx ↦ by linarith [hx.2]
  · intro x hx
    exact (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

/-- Strict monotonicity of `floryHugginsConvexDeriv` on $(-1, 1)$ for $\beta > 0$. -/
theorem strictMonoOn_floryHugginsConvexDeriv {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (floryHugginsConvexDeriv β) (Set.Ioo (-1) 1) := by
  intro x hx y hy hxy
  rw [floryHugginsConvexDeriv_def, floryHugginsConvexDeriv_def]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hβ)
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hx_pos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) hx1
  refine Real.log_lt_log hx_pos ?_
  rw [div_lt_div_iff₀ hx1 hy1]
  nlinarith

/-- Strict convexity of `floryHugginsConvex` on the closed interval $[-1, 1]$ for $\beta > 0$. -/
theorem strictConvexOn_floryHugginsConvex {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (Set.Icc (-1) 1) (floryHugginsConvex β) := by
  refine ⟨convex_Icc (-1) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx1 : (1 - x) / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hx.2])
  have hy1 : (1 - y) / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hy.2])
  have hx2 : (1 + x) / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hx.1])
  have hy2 : (1 + y) / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [hy.1])
  have hne1 : (1 - x) / 2 ≠ (1 - y) / 2 := fun h ↦ hxy (by linarith)
  have hne2 : (1 + x) / 2 ≠ (1 + y) / 2 := fun h ↦ hxy (by linarith)
  have sc1 := Real.strictConvexOn_mul_log.2 hx1 hy1 hne1 ha hb hab
  have sc2 := Real.strictConvexOn_mul_log.2 hx2 hy2 hne2 ha hb hab
  simp only [smul_eq_mul] at sc1 sc2 ⊢
  have hb' : b = 1 - a := by linarith
  have eq1 : a * ((1 - x) / 2) + b * ((1 - y) / 2) = (1 - (a * x + b * y)) / 2 := by
    subst hb'; ring
  have eq2 : a * ((1 + x) / 2) + b * ((1 + y) / 2) = (1 + (a * x + b * y)) / 2 := by
    subst hb'; ring
  rw [eq1] at sc1
  rw [eq2] at sc2
  have hsum := add_lt_add sc1 sc2
  have hpos : 0 < 2 * β⁻¹ := mul_pos two_pos (inv_pos.mpr hβ)
  have hmul := mul_lt_mul_of_pos_left hsum hpos
  calc
    floryHugginsConvex β (a * x + b * y) =
        2 * β⁻¹ * (((1 - (a * x + b * y)) / 2) * Real.log ((1 - (a * x + b * y)) / 2) +
          ((1 + (a * x + b * y)) / 2) * Real.log ((1 + (a * x + b * y)) / 2)) := by
      rw [floryHugginsConvex_def]; ring
    _ < 2 * β⁻¹ * ((a * (((1 - x) / 2) * Real.log ((1 - x) / 2)) +
          b * (((1 - y) / 2) * Real.log ((1 - y) / 2))) +
        (a * (((1 + x) / 2) * Real.log ((1 + x) / 2)) +
          b * (((1 + y) / 2) * Real.log ((1 + y) / 2)))) := hmul
    _ = a * floryHugginsConvex β x + b * floryHugginsConvex β y := by
      rw [floryHugginsConvex_def, floryHugginsConvex_def]; ring

/-- Convexity of `floryHugginsConvex` on $[-1, 1]$ for $\beta \ge 0$. -/
theorem convexOn_floryHugginsConvex {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Icc (-1) 1) (floryHugginsConvex β) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hzero : floryHugginsConvex 0 = 0 := by
      ext ρ
      simp [floryHugginsConvex_def]
    rw [hzero]
    exact convexOn_const 0 (convex_Icc (-1) 1)
  · exact (strictConvexOn_floryHugginsConvex hβ_pos).convexOn

/-- Convexity of `floryHugginsConvex` on the open interval $(-1, 1)$ for $\beta \ge 0$. -/
theorem convexOn_Ioo_floryHugginsConvex {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Ioo (-1) 1) (floryHugginsConvex β) :=
  (convexOn_floryHugginsConvex hβ).subset Set.Ioo_subset_Icc_self (convex_Ioo (-1) 1)

/-- Global convexity of `floryHugginsConcavePart` on $\mathbb{R}$. -/
theorem convexOn_floryHugginsConcavePart : ConvexOn ℝ Set.univ floryHugginsConcavePart := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [floryHugginsConcavePart_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hnonneg : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
  linarith [show a * (x ^ 2 - 1) + (1 - a) * (y ^ 2 - 1) -
      ((a * x + (1 - a) * y) ^ 2 - 1) = a * (1 - a) * (x - y) ^ 2 by ring]

/-- Ternary Marra-Mourragui local free-energy density $g(m, \phi)$ for magnetization $m$ and
solute volume fraction $\phi$. -/
noncomputable def marraFreeEnergyDensity (β m φ : ℝ) : ℝ :=
  φ - m ^ 2 + β⁻¹ * ((1 / 2 : ℝ) * (φ + m) * Real.log (φ + m) +
    (1 / 2 : ℝ) * (φ - m) * Real.log (φ - m) + (1 - φ) * Real.log (1 - φ) - φ * Real.log 2)

theorem marraFreeEnergyDensity_def (β m φ : ℝ) :
    marraFreeEnergyDensity β m φ =
      φ - m ^ 2 + β⁻¹ * ((1 / 2 : ℝ) * (φ + m) * Real.log (φ + m) +
        (1 / 2 : ℝ) * (φ - m) * Real.log (φ - m) +
        (1 - φ) * Real.log (1 - φ) - φ * Real.log 2) := by
  delta marraFreeEnergyDensity; rfl

@[simp]
theorem marraFreeEnergyDensity_neg_mag (β m φ : ℝ) :
    marraFreeEnergyDensity β (-m) φ = marraFreeEnergyDensity β m φ := by
  simp only [marraFreeEnergyDensity_def, neg_sq, sub_neg_eq_add]
  have h1 : φ + -m = φ - m := by ring
  rw [h1]
  ring

private theorem mul_log_div_two_eq (x : ℝ) :
    x * Real.log (x / 2) = x * Real.log x - x * Real.log 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.log_div hx two_ne_zero]
    ring

/-- At full solute concentration $\phi = 1$, the ternary free-energy density with parameter
$\beta / 2$ coincides identically with `floryHugginsPotential β ρ`. -/
theorem marraFreeEnergyDensity_half_one (β ρ : ℝ) :
    marraFreeEnergyDensity (β / 2) ρ 1 = floryHugginsPotential β ρ := by
  rw [marraFreeEnergyDensity_def, floryHugginsPotential_def, mul_log_div_two_eq (1 - ρ),
    mul_log_div_two_eq (1 + ρ), sub_self, zero_mul, add_zero, inv_div]
  ring

/-- Algebraic relation between `marraFreeEnergyDensity β ρ 1` and `floryHugginsPotential β ρ` at
the same inverse temperature $\beta$. -/
theorem floryHugginsPotential_eq_two_mul_marraFreeEnergyDensity_one (β ρ : ℝ) :
    2 * marraFreeEnergyDensity β ρ 1 - 1 + ρ ^ 2 = floryHugginsPotential β ρ := by
  rw [marraFreeEnergyDensity_def, floryHugginsPotential_def, mul_log_div_two_eq (1 - ρ),
    mul_log_div_two_eq (1 + ρ), sub_self, zero_mul, add_zero]
  ring

/-- Global continuity of `marraFreeEnergyDensity β` on $\mathbb{R}^2$. -/
theorem continuous_marraFreeEnergyDensity (β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ marraFreeEnergyDensity β p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ marraFreeEnergyDensity β p.1 p.2) = fun p ↦
      p.2 - p.1 ^ 2 + β⁻¹ * ((1 / 2 : ℝ) * ((p.2 + p.1) * Real.log (p.2 + p.1)) +
        (1 / 2 : ℝ) * ((p.2 - p.1) * Real.log (p.2 - p.1)) +
        (1 - p.2) * Real.log (1 - p.2) - p.2 * Real.log 2) := by
    ext p
    rw [marraFreeEnergyDensity_def]
    ring
  rw [heq]
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ (p.2 + p.1) * Real.log (p.2 + p.1)) :=
    Real.continuous_mul_log.comp (continuous_snd.add continuous_fst)
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ (p.2 - p.1) * Real.log (p.2 - p.1)) :=
    Real.continuous_mul_log.comp (continuous_snd.sub continuous_fst)
  have hc3 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) * Real.log (1 - p.2)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_snd)
  refine (continuous_snd.sub (continuous_fst.pow 2)).add (continuous_const.mul ?_)
  exact (((continuous_const.mul hc1).add (continuous_const.mul hc2)).add hc3).sub
    (continuous_snd.mul continuous_const)

/-! ### Section 2: Ginzburg-Landau Quartic Potential and Convex Splitting -/

/-- Ginzburg-Landau quartic double-well potential $f(\rho) = \frac{1}{4}(\rho^2 - 1)^2$. -/
noncomputable def ginzburgLandauPotential (ρ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (ρ ^ 2 - 1) ^ 2

/-- Convex quartic part $f_c(\rho) = (\rho^4 + 1)/4$ of the Ginzburg-Landau splitting. -/
noncomputable def ginzburgLandauConvex (ρ : ℝ) : ℝ :=
  (ρ ^ 4 + 1) / 4

/-- Convex quadratic part $f_e(\rho) = \rho^2 / 2$ subtracted in the Ginzburg-Landau splitting
$f = f_c - f_e$. -/
noncomputable def ginzburgLandauConcavePart (ρ : ℝ) : ℝ :=
  ρ ^ 2 / 2

/-- Derivative $f_c'(\rho) = \rho^3$ of `ginzburgLandauConvex`. -/
noncomputable def ginzburgLandauConvexDeriv (ρ : ℝ) : ℝ :=
  ρ ^ 3

/-- Derivative $f_e'(\rho) = \rho$ of `ginzburgLandauConcavePart`. -/
noncomputable def ginzburgLandauConcaveDeriv (ρ : ℝ) : ℝ :=
  ρ

theorem ginzburgLandauPotential_def (ρ : ℝ) :
    ginzburgLandauPotential ρ = (1 / 4 : ℝ) * (ρ ^ 2 - 1) ^ 2 := by
  delta ginzburgLandauPotential; rfl

theorem ginzburgLandauConvex_def (ρ : ℝ) :
    ginzburgLandauConvex ρ = (ρ ^ 4 + 1) / 4 := by
  delta ginzburgLandauConvex; rfl

theorem ginzburgLandauConcavePart_def (ρ : ℝ) :
    ginzburgLandauConcavePart ρ = ρ ^ 2 / 2 := by
  delta ginzburgLandauConcavePart; rfl

theorem ginzburgLandauConvexDeriv_def (ρ : ℝ) :
    ginzburgLandauConvexDeriv ρ = ρ ^ 3 := by
  delta ginzburgLandauConvexDeriv; rfl

theorem ginzburgLandauConcaveDeriv_def (ρ : ℝ) :
    ginzburgLandauConcaveDeriv ρ = ρ := by
  delta ginzburgLandauConcaveDeriv; rfl

/-- Canonical difference-of-convex decomposition $f(\rho) = f_c(\rho) - f_e(\rho)$ for the
Ginzburg-Landau potential. -/
theorem ginzburgLandauPotential_eq_sub (ρ : ℝ) :
    ginzburgLandauPotential ρ = ginzburgLandauConvex ρ - ginzburgLandauConcavePart ρ := by
  rw [ginzburgLandauPotential_def, ginzburgLandauConvex_def, ginzburgLandauConcavePart_def]
  ring

theorem ginzburgLandauPotential_nonneg (ρ : ℝ) : 0 ≤ ginzburgLandauPotential ρ := by
  rw [ginzburgLandauPotential_def]
  positivity

@[simp]
theorem ginzburgLandauPotential_neg (ρ : ℝ) :
    ginzburgLandauPotential (-ρ) = ginzburgLandauPotential ρ := by
  simp [ginzburgLandauPotential_def]

@[simp]
theorem ginzburgLandauConvex_neg (ρ : ℝ) :
    ginzburgLandauConvex (-ρ) = ginzburgLandauConvex ρ := by
  have h4 : (-ρ) ^ 4 = ρ ^ 4 := by ring
  rw [ginzburgLandauConvex_def, ginzburgLandauConvex_def, h4]

@[simp]
theorem ginzburgLandauConcavePart_neg (ρ : ℝ) :
    ginzburgLandauConcavePart (-ρ) = ginzburgLandauConcavePart ρ := by
  simp [ginzburgLandauConcavePart_def]

@[simp]
theorem ginzburgLandauConvexDeriv_neg (ρ : ℝ) :
    ginzburgLandauConvexDeriv (-ρ) = -ginzburgLandauConvexDeriv ρ := by
  rw [ginzburgLandauConvexDeriv_def, ginzburgLandauConvexDeriv_def]
  ring

@[simp]
theorem ginzburgLandauConcaveDeriv_neg (ρ : ℝ) :
    ginzburgLandauConcaveDeriv (-ρ) = -ginzburgLandauConcaveDeriv ρ := by
  rw [ginzburgLandauConcaveDeriv_def, ginzburgLandauConcaveDeriv_def]

@[simp]
theorem ginzburgLandauPotential_one : ginzburgLandauPotential 1 = 0 := by
  norm_num [ginzburgLandauPotential_def]

theorem ginzburgLandauPotential_neg_one : ginzburgLandauPotential (-1) = 0 := by
  norm_num [ginzburgLandauPotential_def]

/-- The Ginzburg-Landau potential vanishes precisely at the pure-phase equilibria $\rho = \pm 1$. -/
theorem ginzburgLandauPotential_eq_zero_iff (ρ : ℝ) :
    ginzburgLandauPotential ρ = 0 ↔ ρ = 1 ∨ ρ = -1 := by
  rw [ginzburgLandauPotential_def, mul_eq_zero, sq_eq_zero_iff]
  norm_num
  rw [sub_eq_zero, sq_eq_one_iff]

/-- Smoothness (and real-analyticity) of `ginzburgLandauPotential` to arbitrary order $n$. -/
theorem contDiff_ginzburgLandauPotential {n : WithTop ℕ∞} :
    ContDiff ℝ n ginzburgLandauPotential := by
  unfold ginzburgLandauPotential
  fun_prop

/-- Smoothness of `ginzburgLandauConvex` to arbitrary order $n$. -/
theorem contDiff_ginzburgLandauConvex {n : WithTop ℕ∞} :
    ContDiff ℝ n ginzburgLandauConvex := by
  unfold ginzburgLandauConvex
  fun_prop

/-- Smoothness of `ginzburgLandauConcavePart` to arbitrary order $n$. -/
theorem contDiff_ginzburgLandauConcavePart {n : WithTop ℕ∞} :
    ContDiff ℝ n ginzburgLandauConcavePart := by
  unfold ginzburgLandauConcavePart
  fun_prop

/-- Smoothness of `ginzburgLandauConvexDeriv` to arbitrary order $n$. -/
theorem contDiff_ginzburgLandauConvexDeriv {n : WithTop ℕ∞} :
    ContDiff ℝ n ginzburgLandauConvexDeriv := by
  unfold ginzburgLandauConvexDeriv
  fun_prop

/-- Smoothness of `ginzburgLandauConcaveDeriv` to arbitrary order $n$. -/
theorem contDiff_ginzburgLandauConcaveDeriv {n : WithTop ℕ∞} :
    ContDiff ℝ n ginzburgLandauConcaveDeriv := by
  unfold ginzburgLandauConcaveDeriv
  fun_prop

/-- Derivative of `ginzburgLandauConvex` on $\mathbb{R}$. -/
theorem hasDerivAt_ginzburgLandauConvex (ρ : ℝ) :
    HasDerivAt ginzburgLandauConvex (ginzburgLandauConvexDeriv ρ) ρ := by
  have h : HasDerivAt (fun x : ℝ ↦ (x ^ 4 + 1) / 4) (ρ ^ 3) ρ := by
    have h0 := (((hasDerivAt_id ρ).pow 4).add_const 1).div_const 4
    have hval : (4 : ℕ) * id ρ ^ (4 - 1) * 1 / 4 = ρ ^ 3 := by
      simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one]
      ring
    rwa [hval] at h0
  have hfun : (fun x : ℝ ↦ (x ^ 4 + 1) / 4) = ginzburgLandauConvex :=
    funext fun x ↦ (ginzburgLandauConvex_def x).symm
  rw [ginzburgLandauConvexDeriv_def]
  rwa [hfun] at h

/-- Derivative of `ginzburgLandauConcavePart` on $\mathbb{R}$. -/
theorem hasDerivAt_ginzburgLandauConcavePart (ρ : ℝ) :
    HasDerivAt ginzburgLandauConcavePart (ginzburgLandauConcaveDeriv ρ) ρ := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ρ ρ := by
    have h0 := ((hasDerivAt_id ρ).pow 2).div_const 2
    have hval : (2 : ℕ) * id ρ ^ (2 - 1) * 1 / 2 = ρ := by
      simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one]
      ring
    rwa [hval] at h0
  have hfun : (fun x : ℝ ↦ x ^ 2 / 2) = ginzburgLandauConcavePart :=
    funext fun x ↦ (ginzburgLandauConcavePart_def x).symm
  rw [ginzburgLandauConcaveDeriv_def]
  rwa [hfun] at h

/-- Derivative of `ginzburgLandauPotential` on $\mathbb{R}$. -/
theorem hasDerivAt_ginzburgLandauPotential (ρ : ℝ) :
    HasDerivAt ginzburgLandauPotential
      (ginzburgLandauConvexDeriv ρ - ginzburgLandauConcaveDeriv ρ) ρ := by
  have heq : ginzburgLandauPotential =
      fun x ↦ ginzburgLandauConvex x - ginzburgLandauConcavePart x :=
    funext ginzburgLandauPotential_eq_sub
  rw [heq]
  exact (hasDerivAt_ginzburgLandauConvex ρ).sub (hasDerivAt_ginzburgLandauConcavePart ρ)

/-- Global convexity of `ginzburgLandauConvex` on $\mathbb{R}$. -/
theorem convexOn_ginzburgLandauConvex : ConvexOn ℝ Set.univ ginzburgLandauConvex := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [ginzburgLandauConvex_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq1 : (a * x + (1 - a) * y) ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
    have h0 : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    linarith [show a * x ^ 2 + (1 - a) * y ^ 2 - (a * x + (1 - a) * y) ^ 2 =
        a * (1 - a) * (x - y) ^ 2 by ring]
  have hsq2 : (a * x ^ 2 + (1 - a) * y ^ 2) ^ 2 ≤ a * x ^ 4 + (1 - a) * y ^ 4 := by
    have h0 : 0 ≤ a * (1 - a) * (x ^ 2 - y ^ 2) ^ 2 := by positivity
    linarith [show a * x ^ 4 + (1 - a) * y ^ 4 - (a * x ^ 2 + (1 - a) * y ^ 2) ^ 2 =
        a * (1 - a) * (x ^ 2 - y ^ 2) ^ 2 by ring]
  have hpow4 : (a * x + (1 - a) * y) ^ 4 ≤ (a * x ^ 2 + (1 - a) * y ^ 2) ^ 2 := by
    have hlhs : (a * x + (1 - a) * y) ^ 4 = ((a * x + (1 - a) * y) ^ 2) ^ 2 := by ring
    rw [hlhs]
    exact sq_le_sq' (by nlinarith [sq_nonneg (a * x + (1 - a) * y)]) hsq1
  linarith

/-- Global convexity of `ginzburgLandauConcavePart` on $\mathbb{R}$. -/
theorem convexOn_ginzburgLandauConcavePart : ConvexOn ℝ Set.univ ginzburgLandauConcavePart := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [ginzburgLandauConcavePart_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h0 : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
  linarith [show a * (x ^ 2 / 2) + (1 - a) * (y ^ 2 / 2) - (a * x + (1 - a) * y) ^ 2 / 2 =
      a * (1 - a) * (x - y) ^ 2 / 2 by ring]

end Papers.arxiv_2404_03990
