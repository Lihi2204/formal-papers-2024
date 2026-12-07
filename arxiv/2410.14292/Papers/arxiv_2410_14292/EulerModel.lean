module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v4), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2410_14292.QuadraticRatio
public import Papers.arxiv_2410_14292.ScalarScheme

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Compressible Euler Equations: GQL Representation and Eigensystem Splitting

Foundational model of the 1D ideal-gas compressible Euler system, Geometric Quasilinearization
(GQL), exact flux-Jacobian Fréchet differentiability and eigensystem splitting, and first-order
local Lax–Friedrichs invariant-domain preservation from `arXiv:2410.14292v4` in Lean with standard
axioms:

1. **Physical state, GQL equivalence, and convexity (`Section 1`, `Subsection 3.4`)**:
   Conserved state vectors $\mathbf{u} = (\rho, m, E)^T \in \mathbb{R}^3$, derived velocity $v$,
   internal energy $e$, pressure $p = (\gamma - 1)e$, sound speed $c$, enthalpy $H$, and Euler
   flux $\mathbf{f}(\mathbf{u})$, together with `eulerInvariantDomain`, GQL representations
   `eulerGqlDomain` and `eulerGqlDomainParam`, exact equivalence
   (`eulerInvariantDomain_eq_eulerGqlDomain`, `eulerInvariantDomain_eq_eulerGqlDomainParam`),
   positive-definiteness link `posDef_quadMatrix_of_mem_eulerInvariantDomain`, and convexity
   (`convex_eulerInvariantDomain`).
2. **Euler flux Jacobian and eigensystem splitting (`Section 2`)**:
   Exact Fréchet differentiability of $\mathbf{f}$ (`hasFDerivAt_eulerFlux`), explicit right and
   left eigenvector matrices `eulerRightEigenvectors` and `eulerLeftEigenvectors`, spectral
   diagonalization (`eulerJacobian_mul_rightEigenvectors`, `eulerJacobian_eq_conj_diagonal`), and
   positive/negative Jacobian splittings `eulerJacobianPos` and `eulerJacobianNeg` summing to
   `eulerJacobian`.
3. **1D Euler LLF positivity and semi-discrete residual operators (`Sections 2 & 3.4`)**:
   Acoustic wave speed `eulerWaveSpeed`, universal GQL acoustic flux bound
   `abs_eulerFlux_dotProduct_gqlNormal_lt`, LLF intermediate-state positivity
   (`eulerRiemannInterm_mem_eulerInvariantDomain`), and low/high-order residual operators.

## Main declarations

- State & GQL: `eulerDensity`, `eulerMomentum`, `eulerEnergy`, `eulerVelocity`,
  `eulerInternalEnergy`, `eulerPressure`, `eulerSoundSpeed`, `eulerEnthalpy`, `eulerFlux`,
  `eulerInvariantDomain`, `gqlNormal`, `gqlNormalSet`, `eulerGqlDomain`, `eulerGqlDomainParam`,
  `eulerInvariantDomain_eq_eulerGqlDomain`, `eulerInvariantDomain_eq_eulerGqlDomainParam`,
  `posDef_quadMatrix_of_mem_eulerInvariantDomain`, `convex_eulerInvariantDomain`,
  `eulerClosedGqlCone`, `eulerStateOfPrimitive`.
- Jacobian & eigensystem: `eulerJacobian`, `hasFDerivAt_eulerFlux`, `eulerEigenvalues`,
  `eulerRightEigenvectors`, `eulerLeftEigenvectors`, `det_eulerRightEigenvectors`,
  `eulerRightEigenvectors_mul_left`, `eulerLeftEigenvectors_mul_right`,
  `eulerJacobian_mul_rightEigenvectors`, `eulerJacobian_eq_conj_diagonal`, `eulerJacobianPos`,
  `eulerJacobianNeg`, `eulerJacobianPos_add_neg`.
- LLF positivity & residuals: `eulerWaveSpeed`, `abs_eulerFlux_dotProduct_gqlNormal_lt`,
  `eulerLlfFlux`, `eulerRiemannInterm`, `eulerRiemannInterm_mem_eulerInvariantDomain`,
  `eulerLoResRight`, `eulerLoResLeft`, `eulerHoResRight`, `eulerHoResLeft`.

## Source correspondence

- Section 1 (Eqs. `(1.2)`–`(1.3)` `\label{Euler_IDP}`, lines 87–103, 127–136 of
  `PAMPA_blending.tex`, `arXiv:2410.14292v4`): `eulerFlux`, `eulerInvariantDomain`, `gqlNormal`,
  `gqlNormalSet`, `eulerGqlDomain`.
- Section 2 (`line 230` of `PAMPA_blending.tex`, `arXiv:2410.14292v4`): `eulerJacobian`,
  `eulerEigenvalues`, `eulerRightEigenvectors`, `eulerLeftEigenvectors`, `eulerJacobianPos`,
  `eulerJacobianNeg`, `eulerHoResRight`, `eulerHoResLeft`.
- Subsection 3.4 (`\label{EulerGQL}`, Eq. `(3.19)` `\label{GQL_D}`, lines 532–544 of
  `PAMPA_blending.tex`, `arXiv:2410.14292v4`): `eulerGqlDomainParam`,
  `eulerInvariantDomain_eq_eulerGqlDomainParam`.

## Formalization Notes

- **Velocity symbol typo (line 539 of `PAMPA_blending.tex`, `arXiv:2410.14292v4`)**:
  Line 539 writes `(u - \nu)^2` instead of `(v - \nu)^2` where $m = \rho v$.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

open Matrix
open scoped MatrixOrder

/-! ### 1. 1D Ideal-Gas Compressible Euler States and GQL Equivalence -/

/-- Fluid density $\rho = u_0$ of a 1D Euler conservative state $u = (\rho, m, E)^T$. -/
def eulerDensity (u : Fin 3 → ℝ) : ℝ := u 0

/-- Fluid momentum $m = u_1$ of a 1D Euler conservative state $u = (\rho, m, E)^T$. -/
def eulerMomentum (u : Fin 3 → ℝ) : ℝ := u 1

/-- Total energy $E = u_2$ of a 1D Euler conservative state $u = (\rho, m, E)^T$. -/
def eulerEnergy (u : Fin 3 → ℝ) : ℝ := u 2

/-- Fluid velocity $v = m / \rho$ of a 1D Euler state $u$. -/
noncomputable def eulerVelocity (u : Fin 3 → ℝ) : ℝ := u 1 / u 0

/-- Internal energy $e = E - m^2 / (2 \rho)$ of a 1D Euler state $u$. -/
noncomputable def eulerInternalEnergy (u : Fin 3 → ℝ) : ℝ := u 2 - u 1 ^ 2 / (2 * u 0)

/-- Ideal-gas pressure $p = (\gamma - 1) e$. -/
noncomputable def eulerPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ := (γ - 1) * eulerInternalEnergy u

/-- Acoustic sound speed $c = \sqrt{\gamma p / \rho}$. -/
noncomputable def eulerSoundSpeed (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressure γ u / u 0)

/-- Specific total enthalpy $H = (E + p) / \rho$. -/
noncomputable def eulerEnthalpy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ := (u 2 + eulerPressure γ u) / u 0

/-- Physical flux vector $\mathbf{f}(\mathbf{u}) = (m, m^2 / \rho + p, m(E + p) / \rho)^T$. -/
noncomputable def eulerFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 1 ^ 2 / u 0 + eulerPressure γ u, u 1 * (u 2 + eulerPressure γ u) / u 0]

theorem eulerDensity_def (u : Fin 3 → ℝ) : eulerDensity u = u 0 := rfl
theorem eulerMomentum_def (u : Fin 3 → ℝ) : eulerMomentum u = u 1 := rfl
theorem eulerEnergy_def (u : Fin 3 → ℝ) : eulerEnergy u = u 2 := rfl
theorem eulerVelocity_def (u : Fin 3 → ℝ) : eulerVelocity u = u 1 / u 0 := rfl
theorem eulerInternalEnergy_def (u : Fin 3 → ℝ) :
    eulerInternalEnergy u = u 2 - u 1 ^ 2 / (2 * u 0) := rfl
theorem eulerPressure_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (γ - 1) * eulerInternalEnergy u := rfl
theorem eulerSoundSpeed_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerSoundSpeed γ u = Real.sqrt (γ * eulerPressure γ u / u 0) := rfl
theorem eulerEnthalpy_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEnthalpy γ u = (u 2 + eulerPressure γ u) / u 0 := rfl
theorem eulerFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u =
      ![u 1, u 1 ^ 2 / u 0 + eulerPressure γ u, u 1 * (u 2 + eulerPressure γ u) / u 0] := rfl

@[simp, grind =] theorem eulerFlux_zero (γ : ℝ) (u : Fin 3 → ℝ) : eulerFlux γ u 0 = u 1 := rfl
@[simp, grind =] theorem eulerFlux_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 1 = u 1 ^ 2 / u 0 + eulerPressure γ u := rfl
@[simp, grind =] theorem eulerFlux_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 2 = u 1 * (u 2 + eulerPressure γ u) / u 0 := rfl

/-- Physical invariant domain $\mathcal{D} = \{(\rho, m, E)^T \mid \rho > 0 \text{ and }
E - m^2 / (2\rho) > 0\}$. -/
def eulerInvariantDomain : Set (Fin 3 → ℝ) :=
  {u | 0 < u 0 ∧ 0 < eulerInternalEnergy u}

theorem eulerInvariantDomain_def :
    eulerInvariantDomain = {u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < eulerInternalEnergy u} := rfl

theorem mem_eulerInvariantDomain_iff {u : Fin 3 → ℝ} :
    u ∈ eulerInvariantDomain ↔ 0 < u 0 ∧ 0 < eulerInternalEnergy u := Iff.rfl

/-- GQL normal vector $\bm{\nu} = (\nu^2 / 2, -\nu, 1)^T$. -/
noncomputable def gqlNormal (ν : ℝ) : Fin 3 → ℝ := ![ν ^ 2 / 2, -ν, 1]

theorem gqlNormal_def (ν : ℝ) : gqlNormal ν = ![ν ^ 2 / 2, -ν, 1] := rfl

@[simp, grind =] theorem gqlNormal_zero (ν : ℝ) : gqlNormal ν 0 = ν ^ 2 / 2 := rfl
@[simp, grind =] theorem gqlNormal_one (ν : ℝ) : gqlNormal ν 1 = -ν := rfl
@[simp, grind =] theorem gqlNormal_two (ν : ℝ) : gqlNormal ν 2 = 1 := rfl

/-- Full GQL normal collection $\mathcal{N} = \{(1, 0, 0)^T\} \cup \{(\nu^2 / 2, -\nu, 1)^T :
\nu \in \mathbb{R}\}$. -/
noncomputable def gqlNormalSet : Set (Fin 3 → ℝ) := {![1, 0, 0]} ∪ Set.range gqlNormal

/-- GQL invariant domain $\mathcal{D}_\nu = \{\mathbf{u} \in \mathbb{R}^3 \mid \forall n \in
\mathcal{N},\; \mathbf{u} \cdot n > 0\}$. -/
def eulerGqlDomain : Set (Fin 3 → ℝ) := {u | ∀ n ∈ gqlNormalSet, 0 < u ⬝ᵥ n}

/-- Parametric GQL invariant domain $\{\mathbf{u} \in \mathbb{R}^3 \mid \rho > 0 \text{ and }
\forall \nu \in \mathbb{R},\; \mathbf{u} \cdot \bm{\nu} > 0\}$. -/
def eulerGqlDomainParam : Set (Fin 3 → ℝ) := {u | 0 < u 0 ∧ ∀ ν : ℝ, 0 < u ⬝ᵥ gqlNormal ν}

theorem gqlNormalSet_def :
    gqlNormalSet = {![(1 : ℝ), 0, 0]} ∪ Set.range gqlNormal := rfl
theorem eulerGqlDomain_def :
    eulerGqlDomain = {u : Fin 3 → ℝ | ∀ n ∈ gqlNormalSet, 0 < u ⬝ᵥ n} := rfl
theorem eulerGqlDomainParam_def :
    eulerGqlDomainParam = {u : Fin 3 → ℝ | 0 < u 0 ∧ ∀ ν : ℝ, 0 < u ⬝ᵥ gqlNormal ν} := rfl

/-- Explicit expansion $\mathbf{u} \cdot \bm{\nu} = u_0 \frac{\nu^2}{2} - u_1 \nu + u_2$. -/
theorem dotProduct_gqlNormal_eq (u : Fin 3 → ℝ) (ν : ℝ) :
    u ⬝ᵥ gqlNormal ν = u 0 * (ν ^ 2 / 2) - u 1 * ν + u 2 := by
  simp only [dotProduct, Fin.sum_univ_three, gqlNormal_zero, gqlNormal_one, gqlNormal_two]
  ring

/-- Twice the GQL inner product equals `quadPoly (u 0) (u 1) (u 2) ν`. -/
theorem two_mul_dotProduct_gqlNormal (u : Fin 3 → ℝ) (ν : ℝ) :
    2 * (u ⬝ᵥ gqlNormal ν) = quadPoly (u 0) (u 1) (u 2) ν := by
  rw [dotProduct_gqlNormal_eq, quadPoly_def]
  ring

/-- Key completing-the-square identity for the Euler GQL representation: when $\rho = u_0 \neq 0$,
$\mathbf{u} \cdot \bm{\nu} = e + \frac{\rho}{2}(v - \nu)^2$. -/
theorem dotProduct_gqlNormal_eq_internalEnergy_add {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (ν : ℝ) :
    u ⬝ᵥ gqlNormal ν = eulerInternalEnergy u + (u 0 / 2) * (eulerVelocity u - ν) ^ 2 := by
  rw [dotProduct_gqlNormal_eq, eulerInternalEnergy_def, eulerVelocity_def]
  field_simp
  ring

private theorem dotProduct_basisZero (u : Fin 3 → ℝ) : u ⬝ᵥ ![1, 0, 0] = u 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Equivalence between `eulerGqlDomain` and `eulerGqlDomainParam`. -/
theorem eulerGqlDomain_eq_eulerGqlDomainParam : eulerGqlDomain = eulerGqlDomainParam := by
  ext u
  rw [eulerGqlDomain_def, eulerGqlDomainParam_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨?_, fun ν ↦ h (gqlNormal ν) (Set.mem_union_right _ ⟨ν, rfl⟩)⟩
    have h0 := h ![1, 0, 0] (Set.mem_union_left _ rfl)
    rwa [dotProduct_basisZero] at h0
  · rintro ⟨hu0, hν⟩ n (rfl | ⟨ν, rfl⟩)
    · rw [dotProduct_basisZero]; exact hu0
    · exact hν ν

/-- Equivalence between `eulerInvariantDomain` and `eulerGqlDomainParam`. -/
theorem eulerInvariantDomain_eq_eulerGqlDomainParam :
    eulerInvariantDomain = eulerGqlDomainParam := by
  ext u
  rw [eulerInvariantDomain_def, eulerGqlDomainParam_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hu0 ↦ ⟨fun he ν ↦ ?_, fun hν ↦ ?_⟩
  · rw [dotProduct_gqlNormal_eq_internalEnergy_add hu0.ne' ν]
    exact add_pos_of_pos_of_nonneg he (mul_nonneg (by linarith) (sq_nonneg _))
  · have h := hν (eulerVelocity u)
    rwa [dotProduct_gqlNormal_eq_internalEnergy_add hu0.ne' (eulerVelocity u), sub_self, sq,
      mul_zero, mul_zero, add_zero] at h

/-- Exact Wu–Shu GQL equivalence $\mathcal{D} = \mathcal{D}_\nu$. -/
theorem eulerInvariantDomain_eq_eulerGqlDomain : eulerInvariantDomain = eulerGqlDomain :=
  eulerInvariantDomain_eq_eulerGqlDomainParam.trans eulerGqlDomain_eq_eulerGqlDomainParam.symm

/-- Equivalence between membership $\mathbf{u} \in \mathcal{D}$ and positive definiteness of
$\mathrm{quadMatrix}(u_0, u_1, u_2)$. -/
theorem posDef_quadMatrix_of_mem_eulerInvariantDomain_iff (u : Fin 3 → ℝ) :
    u ∈ eulerInvariantDomain ↔ (quadMatrix (u 0) (u 1) (u 2)).PosDef := by
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam, eulerGqlDomainParam_def, Set.mem_ofPred_eq,
    posDef_quadMatrix_iff_forall_quadPoly_pos]
  refine and_congr_right fun _ ↦ forall_congr' fun ν ↦ ?_
  rw [← two_mul_dotProduct_gqlNormal]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every state $\mathbf{u} \in \mathcal{D}$ induces a positive-definite $2 \times 2$ symmetric
matrix $\mathrm{quadMatrix}(u_0, u_1, u_2)$. -/
theorem posDef_quadMatrix_of_mem_eulerInvariantDomain {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    (quadMatrix (u 0) (u 1) (u 2)).PosDef :=
  (posDef_quadMatrix_of_mem_eulerInvariantDomain_iff u).mp hu

/-- Convexity of `eulerInvariantDomain`, proved from its GQL linear-halfspace representation. -/
theorem convex_eulerInvariantDomain : Convex ℝ eulerInvariantDomain := by
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam]
  intro u hu v hv a b ha hb hab
  refine ⟨?_, fun ν ↦ ?_⟩
  · have hu0 : 0 < u 0 := hu.1
    have hv0 : 0 < v 0 := hv.1
    change 0 < a * u 0 + b * v 0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [zero_add] using mul_pos (by linarith) hv0
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu0) (mul_nonneg hb hv0.le)
  · have hlin : (a • u + b • v) ⬝ᵥ gqlNormal ν =
        a * (u ⬝ᵥ gqlNormal ν) + b * (v ⬝ᵥ gqlNormal ν) := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [zero_add] using mul_pos (by linarith) (hv.2 ν)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu.2 ν)) (mul_nonneg hb (hv.2 ν).le)

/-- Positive scalar invariance of `eulerInvariantDomain`. -/
theorem smul_mem_eulerInvariantDomain {c : ℝ} (hc : 0 < c) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) : c • u ∈ eulerInvariantDomain := by
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam] at hu ⊢
  refine ⟨mul_pos hc hu.1, fun ν ↦ ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_pos hc (hu.2 ν)

/-- Non-strict (closed) GQL cone $\{w \in \mathbb{R}^3 \mid 0 \le w_0 \text{ and } \forall \nu,\;
0 \le w \cdot \bm{\nu}\}$. -/
def eulerClosedGqlCone : Set (Fin 3 → ℝ) := {w | 0 ≤ w 0 ∧ ∀ ν : ℝ, 0 ≤ w ⬝ᵥ gqlNormal ν}

theorem eulerClosedGqlCone_def :
    eulerClosedGqlCone = {w : Fin 3 → ℝ | 0 ≤ w 0 ∧ ∀ ν : ℝ, 0 ≤ w ⬝ᵥ gqlNormal ν} := rfl

theorem mem_eulerClosedGqlCone_of_mem_invariantDomain {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) : u ∈ eulerClosedGqlCone := by
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam] at hu
  exact ⟨hu.1.le, fun ν ↦ (hu.2 ν).le⟩

/-- Any strict convex combination of states with strictly positive weight on a state in
`eulerInvariantDomain` and all other states in `eulerClosedGqlCone` lies strictly inside
`eulerInvariantDomain`. -/
theorem convex3_mem_eulerInvariantDomain_of_closed {c₀ c₁ c₂ : ℝ} {u₀ u₁ u₂ : Fin 3 → ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hu₀ : u₀ ∈ eulerInvariantDomain) (hu₁ : u₁ ∈ eulerClosedGqlCone)
    (hu₂ : u₂ ∈ eulerClosedGqlCone) :
    c₀ • u₀ + c₁ • u₁ + c₂ • u₂ ∈ eulerInvariantDomain := by
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam] at hu₀ ⊢
  refine ⟨?_, fun ν ↦ ?_⟩
  · have h0 : 0 < c₀ * u₀ 0 := mul_pos hc₀ hu₀.1
    have h1 : 0 ≤ c₁ * u₁ 0 := mul_nonneg hc₁ hu₁.1
    have h2 : 0 ≤ c₂ * u₂ 0 := mul_nonneg hc₂ hu₂.1
    change 0 < c₀ * u₀ 0 + c₁ * u₁ 0 + c₂ * u₂ 0
    linarith
  · rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h0 : 0 < c₀ * (u₀ ⬝ᵥ gqlNormal ν) := mul_pos hc₀ (hu₀.2 ν)
    have h1 : 0 ≤ c₁ * (u₁ ⬝ᵥ gqlNormal ν) := mul_nonneg hc₁ (hu₁.2 ν)
    have h2 : 0 ≤ c₂ * (u₂ ⬝ᵥ gqlNormal ν) := mul_nonneg hc₂ (hu₂.2 ν)
    linarith

/-- Any convex combination of three states in `eulerInvariantDomain` belongs to
`eulerInvariantDomain`. -/
theorem linear_comb3_mem_eulerInvariantDomain {c₀ c₁ c₂ : ℝ} {u₀ u₁ u₂ : Fin 3 → ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₀ + c₁ + c₂ = 1)
    (hu₀ : u₀ ∈ eulerInvariantDomain) (hu₁ : u₁ ∈ eulerInvariantDomain)
    (hu₂ : u₂ ∈ eulerInvariantDomain) :
    c₀ • u₀ + c₁ • u₁ + c₂ • u₂ ∈ eulerInvariantDomain := by
  rcases eq_or_lt_of_le hc₀ with rfl | hc₀_pos
  · rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · have hc₂_one : c₂ = 1 := by linarith
      simpa [hc₂_one] using hu₂
    · have hsum' : c₁ + c₂ = 1 := by linarith
      simpa using convex_eulerInvariantDomain hu₁ hu₂ hc₁_pos.le hc₂ hsum'
  · exact convex3_mem_eulerInvariantDomain_of_closed hc₀_pos hc₁ hc₂ hu₀
      (mem_eulerClosedGqlCone_of_mem_invariantDomain hu₁)
      (mem_eulerClosedGqlCone_of_mem_invariantDomain hu₂)

/-- Construct conservative state $(\rho, \rho v, p / (\gamma - 1) + \rho v^2 / 2)^T$ from
primitive variables $(\rho, v, p)$. -/
noncomputable def eulerStateOfPrimitive (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2]

theorem eulerStateOfPrimitive_def (γ ρ v p : ℝ) :
    eulerStateOfPrimitive γ ρ v p = ![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2] := rfl

@[simp, grind =] theorem eulerDensity_eulerStateOfPrimitive (γ ρ v p : ℝ) :
    eulerDensity (eulerStateOfPrimitive γ ρ v p) = ρ := rfl

@[simp, grind =] theorem eulerMomentum_eulerStateOfPrimitive (γ ρ v p : ℝ) :
    eulerMomentum (eulerStateOfPrimitive γ ρ v p) = ρ * v := rfl

@[simp, grind =] theorem eulerEnergy_eulerStateOfPrimitive (γ ρ v p : ℝ) :
    eulerEnergy (eulerStateOfPrimitive γ ρ v p) = p / (γ - 1) + ρ * v ^ 2 / 2 := rfl

@[simp, grind =] theorem eulerVelocity_eulerStateOfPrimitive (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v p : ℝ) : eulerVelocity (eulerStateOfPrimitive γ ρ v p) = v := by
  rw [eulerVelocity_def, eulerStateOfPrimitive_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp

@[simp, grind =] theorem eulerInternalEnergy_eulerStateOfPrimitive (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v p : ℝ) : eulerInternalEnergy (eulerStateOfPrimitive γ ρ v p) = p / (γ - 1) := by
  rw [eulerInternalEnergy_def, eulerStateOfPrimitive_def]
  have h1 : (![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2] : Fin 3 → ℝ) 1 = ρ * v := rfl
  have h2 : (![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2] : Fin 3 → ℝ) 2 =
      p / (γ - 1) + ρ * v ^ 2 / 2 := rfl
  have h0 : (![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2] : Fin 3 → ℝ) 0 = ρ := rfl
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero (by norm_num) hρ
  rw [h2, h1, h0]
  field_simp [h2ρ]
  ring

@[simp, grind =] theorem eulerPressure_eulerStateOfPrimitive {γ : ℝ} (hγ : γ ≠ 1) {ρ : ℝ}
    (hρ : ρ ≠ 0) (v p : ℝ) : eulerPressure γ (eulerStateOfPrimitive γ ρ v p) = p := by
  rw [eulerPressure_def, eulerInternalEnergy_eulerStateOfPrimitive γ hρ v p]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp

theorem eulerStateOfPrimitive_mem_eulerInvariantDomain {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hp : 0 < p) (v : ℝ) : eulerStateOfPrimitive γ ρ v p ∈ eulerInvariantDomain := by
  rw [mem_eulerInvariantDomain_iff]
  refine ⟨hρ, ?_⟩
  rw [eulerInternalEnergy_eulerStateOfPrimitive γ hρ.ne' v p]
  exact div_pos hp (sub_pos.mpr hγ)

/-- Strict positivity of pressure and sound speed for states in `eulerInvariantDomain`. -/
theorem eulerPressure_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) : 0 < eulerPressure γ u :=
  mul_pos (sub_pos.mpr hγ) hu.2

theorem eulerSoundSpeed_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) : 0 < eulerSoundSpeed γ u := by
  rw [eulerSoundSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (eulerPressure_pos hγ hu)) hu.1)

theorem sq_eulerSoundSpeed {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerSoundSpeed γ u ^ 2 = γ * eulerPressure γ u / u 0 := by
  rw [eulerSoundSpeed_def, Real.sq_sqrt]
  exact (div_pos (mul_pos (by linarith) (eulerPressure_pos hγ hu)) hu.1).le

/-- Fundamental thermodynamic relation $H = c^2 / (\gamma - 1) + v^2 / 2$. -/
theorem eulerEnthalpy_eq_soundSpeed_sq_div_add {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerEnthalpy γ u = eulerSoundSpeed γ u ^ 2 / (γ - 1) + eulerVelocity u ^ 2 / 2 := by
  rw [sq_eulerSoundSpeed hγ hu, eulerEnthalpy_def, eulerPressure_def, eulerInternalEnergy_def,
    eulerVelocity_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hu0 : u 0 ≠ 0 := hu.1.ne'
  field_simp
  ring

/-! ### 2. Euler Flux Jacobian, Fréchet Differentiability, and Eigensystem Splitting -/

/-- The $3 \times 3$ compressible Euler flux Jacobian matrix
$\mathbf{J}(\mathbf{u}) = \frac{\partial \mathbf{f}(\mathbf{u})}{\partial \mathbf{u}}$. -/
noncomputable def eulerJacobian (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := eulerVelocity u
  let H := eulerEnthalpy γ u
  Matrix.of
    ![![0, 1, 0],
      ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
      ![(γ - 1) / 2 * v ^ 3 - v * H, H - (γ - 1) * v ^ 2, γ * v]]

theorem eulerJacobian_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerJacobian γ u =
      let v := eulerVelocity u
      let H := eulerEnthalpy γ u
      Matrix.of
        ![![0, 1, 0],
          ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
          ![(γ - 1) / 2 * v ^ 3 - v * H, H - (γ - 1) * v ^ 2, γ * v]] := rfl

private noncomputable def coordCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

private theorem hasFDerivAt_coord (u : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ x i) (coordCLM i) u :=
  (coordCLM i).hasFDerivAt

private theorem coordCLM_apply (i : Fin 3) (h : Fin 3 → ℝ) : coordCLM i h = h i := rfl

private theorem hasFDerivAt_eulerFlux_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun x ↦ eulerFlux γ x 0) (coordCLM 1) u := by
  simpa [eulerFlux_zero] using hasFDerivAt_coord u 1

private theorem hasFDerivAt_inv_comp {g : (Fin 3 → ℝ) → ℝ} {g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {u : Fin 3 → ℝ} (hg : HasFDerivAt g g' u) (hgz : g u ≠ 0) :
    HasFDerivAt (fun x ↦ (g x)⁻¹) (-(g u ^ 2)⁻¹ • g') u := by
  have hinv := (hasFDerivAt_inv hgz).comp u hg
  refine hinv.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_div_comp {f g : (Fin 3 → ℝ) → ℝ} {f' g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {u : Fin 3 → ℝ} (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hgz : g u ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((g u)⁻¹ • f' - (f u / g u ^ 2) • g') u := by
  have hfun : (fun x ↦ f x / g x) = f * fun x ↦ (g x)⁻¹ := by
    ext x; exact div_eq_mul_inv (f x) (g x)
  rw [hfun]
  have hm := hf.mul (hasFDerivAt_inv_comp hg hgz)
  refine hm.congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem hasFDerivAt_eulerFlux_one (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (fun x ↦ eulerFlux γ x 1)
      (((γ - 3) / 2 * eulerVelocity u ^ 2) • coordCLM 0 +
        ((3 - γ) * eulerVelocity u) • coordCLM 1 + (γ - 1) • coordCLM 2) u := by
  have hfun : (fun x : Fin 3 → ℝ ↦ eulerFlux γ x 1) =
      fun x ↦ ((3 - γ) / 2) * (x 1 ^ 2 / x 0) + (γ - 1) * x 2 := by
    ext x; rw [eulerFlux_one, eulerPressure_def, eulerInternalEnergy_def]; ring
  rw [hfun]
  have hx1_sq : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1 ^ 2) ((2 * u 1) • coordCLM 1) u := by
    have hmul := (hasFDerivAt_coord u 1).mul (hasFDerivAt_coord u 1)
    have hfun_sq : (fun x : Fin 3 → ℝ ↦ x 1 ^ 2) = (fun x ↦ x 1) * fun x ↦ x 1 := by
      ext x; simp [sq]
    rw [hfun_sq]
    refine hmul.congr_fderiv ?_
    ext h; simp [coordCLM_apply]; ring
  have hdiv := hasFDerivAt_div_comp hx1_sq (hasFDerivAt_coord u 0) hu0
  have hcomb := (hdiv.const_mul ((3 - γ) / 2)).add ((hasFDerivAt_coord u 2).const_mul (γ - 1))
  refine hcomb.congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, smul_apply, coordCLM_apply, smul_eq_mul, eulerVelocity_def]
  field_simp; ring

private theorem hasFDerivAt_eulerFlux_two (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (fun x ↦ eulerFlux γ x 2)
      (((γ - 1) / 2 * eulerVelocity u ^ 3 - eulerVelocity u * eulerEnthalpy γ u) • coordCLM 0 +
        (eulerEnthalpy γ u - (γ - 1) * eulerVelocity u ^ 2) • coordCLM 1 +
        (γ * eulerVelocity u) • coordCLM 2) u := by
  have hfun : (fun x : Fin 3 → ℝ ↦ eulerFlux γ x 2) =
      fun x ↦ γ * (x 1 * x 2 / x 0) - ((γ - 1) / 2) * (x 1 ^ 3 / x 0 ^ 2) := by
    ext x
    rw [eulerFlux_two, eulerPressure_def, eulerInternalEnergy_def]
    rcases eq_or_ne (x 0) 0 with hx0 | hx0
    · simp [hx0]
    · field_simp; ring
  rw [hfun]
  have hx1x2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1 * x 2)
      (u 1 • coordCLM 2 + u 2 • coordCLM 1) u :=
    (hasFDerivAt_coord u 1).mul (hasFDerivAt_coord u 2)
  have hterm1 := hasFDerivAt_div_comp hx1x2 (hasFDerivAt_coord u 0) hu0
  have hx1_cube : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1 ^ 3) ((3 * u 1 ^ 2) • coordCLM 1) u := by
    have hmul := ((hasFDerivAt_coord u 1).mul (hasFDerivAt_coord u 1)).mul
      (hasFDerivAt_coord u 1)
    have hfun_cube : (fun x : Fin 3 → ℝ ↦ x 1 ^ 3) =
        ((fun x ↦ x 1) * fun x ↦ x 1) * fun x ↦ x 1 := by
      ext x; simp [pow_three]; ring
    rw [hfun_cube]
    refine hmul.congr_fderiv ?_
    ext h; simp [coordCLM_apply]; ring
  have hx0_sq : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 ^ 2) ((2 * u 0) • coordCLM 0) u := by
    have hmul := (hasFDerivAt_coord u 0).mul (hasFDerivAt_coord u 0)
    have hfun_sq : (fun x : Fin 3 → ℝ ↦ x 0 ^ 2) = (fun x ↦ x 0) * fun x ↦ x 0 := by
      ext x; simp [sq]
    rw [hfun_sq]
    refine hmul.congr_fderiv ?_
    ext h; simp [coordCLM_apply]; ring
  have hterm2 := hasFDerivAt_div_comp hx1_cube hx0_sq (pow_ne_zero 2 hu0)
  have hcomb := (hterm1.const_mul γ).sub (hterm2.const_mul ((γ - 1) / 2))
  refine hcomb.congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, smul_apply, coordCLM_apply, smul_eq_mul, eulerEnthalpy_def,
    eulerPressure_def, eulerInternalEnergy_def, eulerVelocity_def]
  field_simp; ring

/-- Genuine Fréchet differentiability of `eulerFlux γ`: for every state $u$ with $u_0 \neq 0$,
the Fréchet derivative of `eulerFlux γ` at $u$ is `eulerJacobian γ u`. -/
theorem hasFDerivAt_eulerFlux (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (eulerFlux γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (eulerJacobian γ u))) u := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (hasFDerivAt_eulerFlux_zero γ u).congr_fderiv ?_
    ext h
    have hrow : (eulerJacobian γ u *ᵥ h) 0 = h 1 := by
      rw [eulerJacobian_def, mulVec, dotProduct, Fin.sum_univ_three]
      change 0 * h 0 + 1 * h 1 + 0 * h 2 = h 1
      ring
    simpa [coordCLM_apply] using hrow.symm
  · refine (hasFDerivAt_eulerFlux_one γ hu0).congr_fderiv ?_
    ext h
    have hrow : (eulerJacobian γ u *ᵥ h) 1 =
        ((γ - 3) / 2 * eulerVelocity u ^ 2) * h 0 +
          ((3 - γ) * eulerVelocity u) * h 1 + (γ - 1) * h 2 := by
      rw [eulerJacobian_def, mulVec, dotProduct, Fin.sum_univ_three]; rfl
    simpa [coordCLM_apply] using hrow.symm
  · refine (hasFDerivAt_eulerFlux_two γ hu0).congr_fderiv ?_
    ext h
    have hrow : (eulerJacobian γ u *ᵥ h) 2 =
        ((γ - 1) / 2 * eulerVelocity u ^ 3 - eulerVelocity u * eulerEnthalpy γ u) * h 0 +
          (eulerEnthalpy γ u - (γ - 1) * eulerVelocity u ^ 2) * h 1 +
          (γ * eulerVelocity u) * h 2 := by
      rw [eulerJacobian_def, mulVec, dotProduct, Fin.sum_univ_three]; rfl
    simpa [coordCLM_apply] using hrow.symm

/-- Characteristic eigenvalues $\Lambda(\mathbf{u}) = (v - c, v, v + c)$ of `eulerJacobian`. -/
noncomputable def eulerEigenvalues (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![eulerVelocity u - eulerSoundSpeed γ u, eulerVelocity u, eulerVelocity u + eulerSoundSpeed γ u]

/-- Right eigenvector matrix $R(\mathbf{u})$ of `eulerJacobian`. -/
noncomputable def eulerRightEigenvectors (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := eulerVelocity u
  let c := eulerSoundSpeed γ u
  let H := eulerEnthalpy γ u
  Matrix.of ![![1, 1, 1], ![v - c, v, v + c], ![H - v * c, v ^ 2 / 2, H + v * c]]

/-- Explicit inverse (left eigenvector) matrix $L(\mathbf{u}) = R(\mathbf{u})^{-1}$. -/
noncomputable def eulerLeftEigenvectors (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := eulerVelocity u
  let c := eulerSoundSpeed γ u
  let b1 := (γ - 1) / c ^ 2
  let b2 := b1 * v ^ 2 / 2
  Matrix.of
    ![![(b2 + v / c) / 2, -(b1 * v + 1 / c) / 2, b1 / 2],
      ![1 - b2, b1 * v, -b1],
      ![(b2 - v / c) / 2, -(b1 * v - 1 / c) / 2, b1 / 2]]

theorem eulerEigenvalues_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEigenvalues γ u = ![eulerVelocity u - eulerSoundSpeed γ u, eulerVelocity u,
      eulerVelocity u + eulerSoundSpeed γ u] := rfl

@[simp, grind =] theorem eulerEigenvalues_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEigenvalues γ u 0 = eulerVelocity u - eulerSoundSpeed γ u := rfl
@[simp, grind =] theorem eulerEigenvalues_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEigenvalues γ u 1 = eulerVelocity u := rfl
@[simp, grind =] theorem eulerEigenvalues_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEigenvalues γ u 2 = eulerVelocity u + eulerSoundSpeed γ u := rfl

theorem eulerRightEigenvectors_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerRightEigenvectors γ u =
      let v := eulerVelocity u
      let c := eulerSoundSpeed γ u
      let H := eulerEnthalpy γ u
      Matrix.of ![![1, 1, 1], ![v - c, v, v + c], ![H - v * c, v ^ 2 / 2, H + v * c]] := rfl

theorem eulerLeftEigenvectors_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerLeftEigenvectors γ u =
      let v := eulerVelocity u
      let c := eulerSoundSpeed γ u
      let b1 := (γ - 1) / c ^ 2
      let b2 := b1 * v ^ 2 / 2
      Matrix.of
        ![![(b2 + v / c) / 2, -(b1 * v + 1 / c) / 2, b1 / 2],
          ![1 - b2, b1 * v, -b1],
          ![(b2 - v / c) / 2, -(b1 * v - 1 / c) / 2, b1 / 2]] := rfl

private theorem eulerRight_entry (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerRightEigenvectors γ u 0 0 = 1 ∧ eulerRightEigenvectors γ u 0 1 = 1 ∧
    eulerRightEigenvectors γ u 0 2 = 1 ∧
    eulerRightEigenvectors γ u 1 0 = eulerVelocity u - eulerSoundSpeed γ u ∧
    eulerRightEigenvectors γ u 1 1 = eulerVelocity u ∧
    eulerRightEigenvectors γ u 1 2 = eulerVelocity u + eulerSoundSpeed γ u ∧
    eulerRightEigenvectors γ u 2 0 = eulerEnthalpy γ u - eulerVelocity u * eulerSoundSpeed γ u ∧
    eulerRightEigenvectors γ u 2 1 = eulerVelocity u ^ 2 / 2 ∧
    eulerRightEigenvectors γ u 2 2 = eulerEnthalpy γ u + eulerVelocity u * eulerSoundSpeed γ u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eulerLeft_entry (γ : ℝ) (u : Fin 3 → ℝ) :
    let v := eulerVelocity u
    let c := eulerSoundSpeed γ u
    let b1 := (γ - 1) / c ^ 2
    let b2 := b1 * v ^ 2 / 2
    eulerLeftEigenvectors γ u 0 0 = (b2 + v / c) / 2 ∧
    eulerLeftEigenvectors γ u 0 1 = -(b1 * v + 1 / c) / 2 ∧
    eulerLeftEigenvectors γ u 0 2 = b1 / 2 ∧
    eulerLeftEigenvectors γ u 1 0 = 1 - b2 ∧
    eulerLeftEigenvectors γ u 1 1 = b1 * v ∧
    eulerLeftEigenvectors γ u 1 2 = -b1 ∧
    eulerLeftEigenvectors γ u 2 0 = (b2 - v / c) / 2 ∧
    eulerLeftEigenvectors γ u 2 1 = -(b1 * v - 1 / c) / 2 ∧
    eulerLeftEigenvectors γ u 2 2 = b1 / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eulerJac_entry (γ : ℝ) (u : Fin 3 → ℝ) :
    let v := eulerVelocity u
    let H := eulerEnthalpy γ u
    eulerJacobian γ u 0 0 = 0 ∧ eulerJacobian γ u 0 1 = 1 ∧ eulerJacobian γ u 0 2 = 0 ∧
    eulerJacobian γ u 1 0 = (γ - 3) / 2 * v ^ 2 ∧
    eulerJacobian γ u 1 1 = (3 - γ) * v ∧ eulerJacobian γ u 1 2 = γ - 1 ∧
    eulerJacobian γ u 2 0 = (γ - 1) / 2 * v ^ 3 - v * H ∧
    eulerJacobian γ u 2 1 = H - (γ - 1) * v ^ 2 ∧ eulerJacobian γ u 2 2 = γ * v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact determinant $\det(R) = 2 c^3 / (\gamma - 1) \neq 0$ for $\gamma > 1$ and
$u \in \mathcal{D}$. -/
theorem det_eulerRightEigenvectors {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    (eulerRightEigenvectors γ u).det = 2 * eulerSoundSpeed γ u ^ 3 / (γ - 1) := by
  have hH := eulerEnthalpy_eq_soundSpeed_sq_div_add hγ hu
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  obtain ⟨r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ := eulerRight_entry γ u
  rw [Matrix.det_fin_three, r00, r01, r02, r10, r11, r12, r20, r21, r22, hH]
  field_simp
  ring

theorem det_eulerRightEigenvectors_ne_zero {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) : (eulerRightEigenvectors γ u).det ≠ 0 := by
  rw [det_eulerRightEigenvectors hγ hu]
  have hc := eulerSoundSpeed_pos hγ hu
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc.ne')) hγ1

/-- Exact right-inverse identity $R(\mathbf{u}) L(\mathbf{u}) = I_3$. -/
theorem eulerRightEigenvectors_mul_left {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerRightEigenvectors γ u * eulerLeftEigenvectors γ u = 1 := by
  have hH := eulerEnthalpy_eq_soundSpeed_sq_div_add hγ hu
  have hc := (eulerSoundSpeed_pos hγ hu).ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  obtain ⟨r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ := eulerRight_entry γ u
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := eulerLeft_entry γ u
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · simp only [Fin.reduceFinMk, r00, r01, r02, l00, l10, l20, Matrix.one_apply_eq]
    field_simp; ring
  · simp only [Fin.reduceFinMk, r00, r01, r02, l01, l11, l21]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r00, r01, r02, l02, l12, l22]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r10, r11, r12, l00, l10, l20]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r10, r11, r12, l01, l11, l21, Matrix.one_apply_eq]
    field_simp; ring
  · simp only [Fin.reduceFinMk, r10, r11, r12, l02, l12, l22]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r20, r21, r22, l00, l10, l20, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r20, r21, r22, l01, l11, l21, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, r20, r21, r22, l02, l12, l22, hH, Matrix.one_apply_eq]
    field_simp; ring

/-- Exact left-inverse identity $L(\mathbf{u}) R(\mathbf{u}) = I_3$. -/
theorem eulerLeftEigenvectors_mul_right {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerLeftEigenvectors γ u * eulerRightEigenvectors γ u = 1 := by
  have hH := eulerEnthalpy_eq_soundSpeed_sq_div_add hγ hu
  have hc := (eulerSoundSpeed_pos hγ hu).ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  obtain ⟨r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ := eulerRight_entry γ u
  obtain ⟨l00, l01, l02, l10, l11, l12, l20, l21, l22⟩ := eulerLeft_entry γ u
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · simp only [Fin.reduceFinMk, l00, l01, l02, r00, r10, r20, hH, Matrix.one_apply_eq]
    field_simp; ring
  · simp only [Fin.reduceFinMk, l00, l01, l02, r01, r11, r21]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l00, l01, l02, r02, r12, r22, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l10, l11, l12, r00, r10, r20, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l10, l11, l12, r01, r11, r21, Matrix.one_apply_eq]
    field_simp; ring
  · simp only [Fin.reduceFinMk, l10, l11, l12, r02, r12, r22, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l20, l21, l22, r00, r10, r20, hH]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l20, l21, l22, r01, r11, r21]
    rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · simp only [Fin.reduceFinMk, l20, l21, l22, r02, r12, r22, hH, Matrix.one_apply_eq]
    field_simp; ring

/-- Exact right-eigenvector spectral identity $J(\mathbf{u}) R(\mathbf{u}) =
R(\mathbf{u}) \mathrm{diag}(\Lambda(\mathbf{u}))$. -/
theorem eulerJacobian_mul_rightEigenvectors {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerJacobian γ u * eulerRightEigenvectors γ u =
      eulerRightEigenvectors γ u * Matrix.diagonal (eulerEigenvalues γ u) := by
  have hH := eulerEnthalpy_eq_soundSpeed_sq_div_add hγ hu
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  obtain ⟨r00, r01, r02, r10, r11, r12, r20, r21, r22⟩ := eulerRight_entry γ u
  obtain ⟨j00, j01, j02, j10, j11, j12, j20, j21, j22⟩ := eulerJac_entry γ u
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j
  · simp only [Fin.reduceFinMk, j00, j01, j02, r00, r10, r20, eulerEigenvalues_zero]; ring
  · simp only [Fin.reduceFinMk, j00, j01, j02, r01, r11, r21, eulerEigenvalues_one]; ring
  · simp only [Fin.reduceFinMk, j00, j01, j02, r02, r12, r22, eulerEigenvalues_two]; ring
  · simp only [Fin.reduceFinMk, j10, j11, j12, r00, r10, r20, hH, eulerEigenvalues_zero]
    field_simp; ring
  · simp only [Fin.reduceFinMk, j10, j11, j12, r01, r11, r21, eulerEigenvalues_one]; ring
  · simp only [Fin.reduceFinMk, j10, j11, j12, r02, r12, r22, hH, eulerEigenvalues_two]
    field_simp; ring
  · simp only [Fin.reduceFinMk, j20, j21, j22, r00, r10, r20, hH, eulerEigenvalues_zero]
    field_simp; ring
  · simp only [Fin.reduceFinMk, j20, j21, j22, r01, r11, r21, hH, eulerEigenvalues_one]
    field_simp; ring
  · simp only [Fin.reduceFinMk, j20, j21, j22, r02, r12, r22, hH, eulerEigenvalues_two]
    field_simp; ring

/-- Exact spectral diagonalization $J(\mathbf{u}) = R(\mathbf{u}) \mathrm{diag}(\Lambda(\mathbf{u}))
L(\mathbf{u})$ for $\gamma > 1$ and $\mathbf{u} \in \mathcal{D}$. -/
theorem eulerJacobian_eq_conj_diagonal {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerJacobian γ u =
      eulerRightEigenvectors γ u * Matrix.diagonal (eulerEigenvalues γ u) *
        eulerLeftEigenvectors γ u := by
  calc
    eulerJacobian γ u
        = eulerJacobian γ u * (eulerRightEigenvectors γ u * eulerLeftEigenvectors γ u) := by
          rw [eulerRightEigenvectors_mul_left hγ hu, Matrix.mul_one]
    _ = (eulerJacobian γ u * eulerRightEigenvectors γ u) * eulerLeftEigenvectors γ u := by
          rw [Matrix.mul_assoc]
    _ = eulerRightEigenvectors γ u * Matrix.diagonal (eulerEigenvalues γ u) *
          eulerLeftEigenvectors γ u := by
          rw [eulerJacobian_mul_rightEigenvectors hγ hu]

/-- Positive Jacobian splitting $(J(\mathbf{u}))^+ = R \Lambda^+ R^{-1}$. -/
noncomputable def eulerJacobianPos (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerRightEigenvectors γ u * Matrix.diagonal (fun i ↦ posPart (eulerEigenvalues γ u i)) *
    eulerLeftEigenvectors γ u

/-- Negative Jacobian splitting $(J(\mathbf{u}))^- = R \Lambda^- R^{-1}$. -/
noncomputable def eulerJacobianNeg (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerRightEigenvectors γ u * Matrix.diagonal (fun i ↦ negPart (eulerEigenvalues γ u i)) *
    eulerLeftEigenvectors γ u

theorem eulerJacobianPos_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerJacobianPos γ u =
      eulerRightEigenvectors γ u * Matrix.diagonal (fun i ↦ posPart (eulerEigenvalues γ u i)) *
        eulerLeftEigenvectors γ u := rfl

theorem eulerJacobianNeg_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerJacobianNeg γ u =
      eulerRightEigenvectors γ u * Matrix.diagonal (fun i ↦ negPart (eulerEigenvalues γ u i)) *
        eulerLeftEigenvectors γ u := rfl

/-- Exact consistency of the Jacobian splitting: $(J(\mathbf{u}))^+ + (J(\mathbf{u}))^- =
J(\mathbf{u})$ for all $\gamma > 1$ and $\mathbf{u} \in \mathcal{D}$. -/
theorem eulerJacobianPos_add_neg {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    eulerJacobianPos γ u + eulerJacobianNeg γ u = eulerJacobian γ u := by
  have hdiag : Matrix.diagonal (fun i ↦ posPart (eulerEigenvalues γ u i)) +
      Matrix.diagonal (fun i ↦ negPart (eulerEigenvalues γ u i)) =
        Matrix.diagonal (eulerEigenvalues γ u) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs with h
    · exact posPart_add_negPart _
    · ring
  rw [eulerJacobianPos_def, eulerJacobianNeg_def, ← Matrix.add_mul, ← Matrix.mul_add, hdiag,
    ← eulerJacobian_eq_conj_diagonal hγ hu]

/-! ### 3. Euler PAMPA Scheme and LLF Wave-Speed Invariant-Domain Preservation -/

/-- Exact spectral-radius acoustic wave-speed estimate
$\alpha(\mathbf{u}_L, \mathbf{u}_R) = \max(|v_L| + c_L,\; |v_R| + c_R)$ for 1D ideal-gas Euler. -/
noncomputable def eulerWaveSpeed (γ : ℝ) (uL uR : Fin 3 → ℝ) : ℝ :=
  max (|eulerVelocity uL| + eulerSoundSpeed γ uL) (|eulerVelocity uR| + eulerSoundSpeed γ uR)

theorem eulerWaveSpeed_def (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    eulerWaveSpeed γ uL uR =
      max (|eulerVelocity uL| + eulerSoundSpeed γ uL)
        (|eulerVelocity uR| + eulerSoundSpeed γ uR) := rfl

theorem eulerWaveSpeed_pos {γ : ℝ} (hγ : 1 < γ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ eulerInvariantDomain) : 0 < eulerWaveSpeed γ uL uR :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg _) (eulerSoundSpeed_pos hγ huL))
    (le_max_left _ _)

theorem eulerWaveSpeed_symm (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    eulerWaveSpeed γ uL uR = eulerWaveSpeed γ uR uL := max_comm _ _

/-- Equality of $|v| + c$ with $\max_i |\lambda_i|$ for eigenvalues $(v - c, v, v + c)$. -/
theorem abs_velocity_add_soundSpeed_eq_sup_eigenvalues {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) :
    |eulerVelocity u| + eulerSoundSpeed γ u =
      max |eulerEigenvalues γ u 0| (max |eulerEigenvalues γ u 1| |eulerEigenvalues γ u 2|) := by
  have hc := (eulerSoundSpeed_pos hγ hu).le
  simp only [eulerEigenvalues_zero, eulerEigenvalues_one, eulerEigenvalues_two]
  rcases le_total 0 (eulerVelocity u) with hv | hv
  · rw [abs_of_nonneg hv, abs_of_nonneg (by linarith : 0 ≤ eulerVelocity u + eulerSoundSpeed γ u)]
    have h0 : |eulerVelocity u - eulerSoundSpeed γ u| ≤ eulerVelocity u + eulerSoundSpeed γ u := by
      rw [abs_le]; constructor <;> linarith
    have h1 : eulerVelocity u ≤ eulerVelocity u + eulerSoundSpeed γ u := by linarith
    exact le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _))
      (max_le h0 (max_le h1 le_rfl))
  · rw [abs_of_nonpos hv, abs_of_nonpos (by linarith : eulerVelocity u - eulerSoundSpeed γ u ≤ 0)]
    have h0 : -(eulerVelocity u - eulerSoundSpeed γ u) ≤
        -eulerVelocity u + eulerSoundSpeed γ u := by linarith
    have h1 : -eulerVelocity u ≤ -eulerVelocity u + eulerSoundSpeed γ u := by linarith
    have h2 : |eulerVelocity u + eulerSoundSpeed γ u| ≤
        -eulerVelocity u + eulerSoundSpeed γ u := by
      rw [abs_le]; constructor <;> linarith
    have hhi : max (-(eulerVelocity u - eulerSoundSpeed γ u))
        (max (-eulerVelocity u) |eulerVelocity u + eulerSoundSpeed γ u|) ≤
        -eulerVelocity u + eulerSoundSpeed γ u := max_le h0 (max_le h1 h2)
    have hlo : -eulerVelocity u + eulerSoundSpeed γ u ≤
        max (-(eulerVelocity u - eulerSoundSpeed γ u))
          (max (-eulerVelocity u) |eulerVelocity u + eulerSoundSpeed γ u|) := by
      have : -eulerVelocity u + eulerSoundSpeed γ u = -(eulerVelocity u - eulerSoundSpeed γ u) := by
        ring
      rw [this]
      exact le_max_left _ _
    exact le_antisymm hlo hhi

/-- Key GQL flux identity: $\mathbf{f}(\mathbf{u}) \cdot \bm{\nu} =
v (\mathbf{u} \cdot \bm{\nu}) + p (v - \nu)$ for $u_0 \neq 0$. -/
theorem eulerFlux_dotProduct_gqlNormal (γ : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) (ν : ℝ) :
    eulerFlux γ u ⬝ᵥ gqlNormal ν =
      eulerVelocity u * (u ⬝ᵥ gqlNormal ν) + eulerPressure γ u * (eulerVelocity u - ν) := by
  rw [dotProduct, Fin.sum_univ_three, eulerFlux_zero, eulerFlux_one, eulerFlux_two, gqlNormal_zero,
    gqlNormal_one, gqlNormal_two, dotProduct_gqlNormal_eq, eulerVelocity_def]
  field_simp
  ring

/-- Universal GQL acoustic flux bound: for every $\gamma > 1$, $u \in \mathcal{D}$, and
$\nu \in \mathbb{R}$,
$|\mathbf{f}(\mathbf{u}) \cdot \bm{\nu}| < (|v| + c)(\mathbf{u} \cdot \bm{\nu})$. -/
theorem abs_eulerFlux_dotProduct_gqlNormal_lt {γ : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) (ν : ℝ) :
    |eulerFlux γ u ⬝ᵥ gqlNormal ν| <
      (|eulerVelocity u| + eulerSoundSpeed γ u) * (u ⬝ᵥ gqlNormal ν) := by
  have hu0 : u 0 ≠ 0 := hu.1.ne'
  have he : 0 < eulerInternalEnergy u := hu.2
  have hc : 0 < eulerSoundSpeed γ u := eulerSoundSpeed_pos hγ hu
  have hgu : 0 < u ⬝ᵥ gqlNormal ν := by
    rw [eulerInvariantDomain_eq_eulerGqlDomainParam] at hu
    exact hu.2 ν
  rw [eulerFlux_dotProduct_gqlNormal γ hu0 ν]
  have ham : 2 * Real.sqrt (eulerInternalEnergy u * (u 0 / 2)) * |eulerVelocity u - ν| ≤
      u ⬝ᵥ gqlNormal ν := by
    rw [dotProduct_gqlNormal_eq_internalEnergy_add hu0 ν]
    have hsq : 0 ≤ (Real.sqrt (eulerInternalEnergy u) -
        Real.sqrt (u 0 / 2) * |eulerVelocity u - ν|) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (eulerInternalEnergy u) ^ 2 = eulerInternalEnergy u := Real.sq_sqrt he.le
    have hs2 : Real.sqrt (u 0 / 2) ^ 2 = u 0 / 2 := Real.sq_sqrt (by linarith [hu.1])
    have hs3 : Real.sqrt (eulerInternalEnergy u * (u 0 / 2)) =
        Real.sqrt (eulerInternalEnergy u) * Real.sqrt (u 0 / 2) :=
      Real.sqrt_mul he.le (u 0 / 2)
    rw [hs3]
    nlinarith [sq_abs (eulerVelocity u - ν)]
  have hp_sq : eulerPressure γ u ^ 2 * (eulerVelocity u - ν) ^ 2 <
      eulerSoundSpeed γ u ^ 2 * (u ⬝ᵥ gqlNormal ν) ^ 2 := by
    have hsq_bound : 4 * (eulerInternalEnergy u * (u 0 / 2)) * (eulerVelocity u - ν) ^ 2 ≤
        (u ⬝ᵥ gqlNormal ν) ^ 2 := by
      have hid : 4 * (eulerInternalEnergy u * (u 0 / 2)) * (eulerVelocity u - ν) ^ 2 =
          (2 * Real.sqrt (eulerInternalEnergy u * (u 0 / 2)) * |eulerVelocity u - ν|) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg he.le (by linarith [hu.1])), sq_abs]
        ring
      rw [hid]
      exact pow_le_pow_left₀ (by positivity) ham 2
    have hc_eq : eulerSoundSpeed γ u ^ 2 = γ * (γ - 1) * eulerInternalEnergy u / u 0 := by
      rw [sq_eulerSoundSpeed hγ hu, eulerPressure_def]; ring
    have hcoef_lt : eulerPressure γ u ^ 2 <
        eulerSoundSpeed γ u ^ 2 * (4 * (eulerInternalEnergy u * (u 0 / 2))) := by
      rw [hc_eq, eulerPressure_def]
      have hdiff : (γ * (γ - 1) * eulerInternalEnergy u / u 0) *
            (4 * (eulerInternalEnergy u * (u 0 / 2))) -
            ((γ - 1) * eulerInternalEnergy u) ^ 2 =
          (γ + 1) * (γ - 1) * eulerInternalEnergy u ^ 2 := by
        field_simp [hu0]; ring
      have hpos : 0 < (γ + 1) * (γ - 1) * eulerInternalEnergy u ^ 2 := by
        have h1 : 0 < γ + 1 := by linarith
        have h2 : 0 < γ - 1 := by linarith
        have h3 : 0 < eulerInternalEnergy u ^ 2 := sq_pos_of_pos he
        positivity
      linarith
    rcases eq_or_lt_of_le (sq_nonneg (eulerVelocity u - ν)) with h0 | hpos
    · rw [← h0, mul_zero]; exact mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hgu)
    · calc
        eulerPressure γ u ^ 2 * (eulerVelocity u - ν) ^ 2
            < (eulerSoundSpeed γ u ^ 2 * (4 * (eulerInternalEnergy u * (u 0 / 2)))) *
                (eulerVelocity u - ν) ^ 2 := mul_lt_mul_of_pos_right hcoef_lt hpos
        _ = eulerSoundSpeed γ u ^ 2 *
              (4 * (eulerInternalEnergy u * (u 0 / 2)) * (eulerVelocity u - ν) ^ 2) := by ring
        _ ≤ eulerSoundSpeed γ u ^ 2 * (u ⬝ᵥ gqlNormal ν) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_bound (sq_nonneg _)
  have hp_lt : |eulerPressure γ u * (eulerVelocity u - ν)| <
      eulerSoundSpeed γ u * (u ⬝ᵥ gqlNormal ν) := by
    have hsq_lt : |eulerPressure γ u * (eulerVelocity u - ν)| ^ 2 <
        (eulerSoundSpeed γ u * (u ⬝ᵥ gqlNormal ν)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow]
      exact hp_sq
    exact (abs_lt_of_sq_lt_sq' hsq_lt (mul_pos hc hgu).le).2
  calc
    |eulerVelocity u * (u ⬝ᵥ gqlNormal ν) + eulerPressure γ u * (eulerVelocity u - ν)|
        ≤ |eulerVelocity u * (u ⬝ᵥ gqlNormal ν)| +
            |eulerPressure γ u * (eulerVelocity u - ν)| := abs_add_le _ _
    _ = |eulerVelocity u| * (u ⬝ᵥ gqlNormal ν) +
          |eulerPressure γ u * (eulerVelocity u - ν)| := by rw [abs_mul, abs_of_pos hgu]
    _ < |eulerVelocity u| * (u ⬝ᵥ gqlNormal ν) + eulerSoundSpeed γ u * (u ⬝ᵥ gqlNormal ν) := by
          linarith
    _ = (|eulerVelocity u| + eulerSoundSpeed γ u) * (u ⬝ᵥ gqlNormal ν) := by ring

/-- Wave-shifted Euler states $u \pm \alpha^{-1} \mathbf{f}(u)$ belong strictly to
`eulerInvariantDomain` whenever $|v| + c \le \alpha$. -/
theorem add_inv_smul_eulerFlux_mem_eulerInvariantDomain {γ α : ℝ} (hγ : 1 < γ) {u : Fin 3 → ℝ}
    (hu : u ∈ eulerInvariantDomain) (hα : |eulerVelocity u| + eulerSoundSpeed γ u ≤ α) :
    u + α⁻¹ • eulerFlux γ u ∈ eulerInvariantDomain ∧
      u - α⁻¹ • eulerFlux γ u ∈ eulerInvariantDomain := by
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg _) (eulerSoundSpeed_pos hγ hu)) hα
  have hc_pos : 0 < eulerSoundSpeed γ u := eulerSoundSpeed_pos hγ hu
  have hu0_pos : 0 < u 0 := hu.1
  have hv_lt : |eulerVelocity u| < α := by linarith
  have hm_lt : |u 1| < α * u 0 := by
    rw [eulerVelocity_def, abs_div, abs_of_pos hu0_pos, div_lt_iff₀ hu0_pos] at hv_lt; exact hv_lt
  obtain ⟨hm_lo, hm_hi⟩ := abs_lt.mp hm_lt
  have hd_pos : 0 < u 0 + α⁻¹ * u 1 := by
    have : 0 < α⁻¹ * (α * u 0 + u 1) := mul_pos (inv_pos.mpr hα_pos) (by linarith)
    calc 0 < α⁻¹ * (α * u 0 + u 1) := this
      _ = u 0 + α⁻¹ * u 1 := by field_simp [hα_pos.ne']
  have hd_neg : 0 < u 0 - α⁻¹ * u 1 := by
    have : 0 < α⁻¹ * (α * u 0 - u 1) := mul_pos (inv_pos.mpr hα_pos) (by linarith)
    calc 0 < α⁻¹ * (α * u 0 - u 1) := this
      _ = u 0 - α⁻¹ * u 1 := by field_simp [hα_pos.ne']
  have hν_bounds : ∀ ν : ℝ,
      0 < (u + α⁻¹ • eulerFlux γ u) ⬝ᵥ gqlNormal ν ∧
        0 < (u - α⁻¹ • eulerFlux γ u) ⬝ᵥ gqlNormal ν := fun ν ↦ by
    have hf_lt := abs_eulerFlux_dotProduct_gqlNormal_lt hγ hu ν
    have hgu : 0 < u ⬝ᵥ gqlNormal ν := by
      rw [eulerInvariantDomain_eq_eulerGqlDomainParam] at hu; exact hu.2 ν
    have hαf : |eulerFlux γ u ⬝ᵥ gqlNormal ν| < α * (u ⬝ᵥ gqlNormal ν) :=
      lt_of_lt_of_le hf_lt (mul_le_mul_of_nonneg_right hα hgu.le)
    obtain ⟨hf_lo, hf_hi⟩ := abs_lt.mp hαf
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    constructor
    · have : 0 < α⁻¹ * (α * (u ⬝ᵥ gqlNormal ν) + eulerFlux γ u ⬝ᵥ gqlNormal ν) :=
        mul_pos (inv_pos.mpr hα_pos) (by linarith)
      calc 0 < α⁻¹ * (α * (u ⬝ᵥ gqlNormal ν) + eulerFlux γ u ⬝ᵥ gqlNormal ν) := this
        _ = u ⬝ᵥ gqlNormal ν + α⁻¹ * (eulerFlux γ u ⬝ᵥ gqlNormal ν) := by field_simp [hα_pos.ne']
    · have : 0 < α⁻¹ * (α * (u ⬝ᵥ gqlNormal ν) - eulerFlux γ u ⬝ᵥ gqlNormal ν) :=
        mul_pos (inv_pos.mpr hα_pos) (by linarith)
      calc 0 < α⁻¹ * (α * (u ⬝ᵥ gqlNormal ν) - eulerFlux γ u ⬝ᵥ gqlNormal ν) := this
        _ = u ⬝ᵥ gqlNormal ν - α⁻¹ * (eulerFlux γ u ⬝ᵥ gqlNormal ν) := by field_simp [hα_pos.ne']
  rw [eulerInvariantDomain_eq_eulerGqlDomainParam]
  exact ⟨⟨by simpa [eulerFlux_zero] using hd_pos, fun ν ↦ (hν_bounds ν).1⟩,
    ⟨by simpa [eulerFlux_zero] using hd_neg, fun ν ↦ (hν_bounds ν).2⟩⟩

/-- Vector local Lax–Friedrichs numerical flux for 1D ideal-gas Euler. -/
noncomputable def eulerLlfFlux (γ α : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (eulerFlux γ uL + eulerFlux γ uR) - (α / 2) • (uR - uL)

/-- First-order LLF Riemann intermediate state. -/
noncomputable def eulerRiemannInterm (γ α : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (uL + uR) - (1 / (2 * α)) • (eulerFlux γ uR - eulerFlux γ uL)

theorem eulerLlfFlux_def (γ α : ℝ) (uL uR : Fin 3 → ℝ) :
    eulerLlfFlux γ α uL uR =
      (1 / 2 : ℝ) • (eulerFlux γ uL + eulerFlux γ uR) - (α / 2) • (uR - uL) := rfl

theorem eulerRiemannInterm_def (γ α : ℝ) (uL uR : Fin 3 → ℝ) :
    eulerRiemannInterm γ α uL uR =
      (1 / 2 : ℝ) • (uL + uR) - (1 / (2 * α)) • (eulerFlux γ uR - eulerFlux γ uL) := rfl

@[simp, grind =] theorem eulerLlfFlux_self (γ α : ℝ) (u : Fin 3 → ℝ) :
    eulerLlfFlux γ α u u = eulerFlux γ u := by
  ext i; simp [eulerLlfFlux_def]; ring

@[simp, grind =] theorem eulerRiemannInterm_self (γ α : ℝ) (u : Fin 3 → ℝ) :
    eulerRiemannInterm γ α u u = u := by
  ext i; simp [eulerRiemannInterm_def]; ring

/-- Midpoint identity for `eulerRiemannInterm`. -/
theorem eulerRiemannInterm_eq_midpoint (γ α : ℝ) (uL uR : Fin 3 → ℝ) :
    eulerRiemannInterm γ α uL uR =
      (1 / 2 : ℝ) • (uL + α⁻¹ • eulerFlux γ uL) +
        (1 / 2 : ℝ) • (uR - α⁻¹ • eulerFlux γ uR) := by
  ext i; simp [eulerRiemannInterm_def, div_eq_mul_inv]; ring

/-- **Euler LLF Intermediate-State Invariant-Domain Preservation**: for $\gamma > 1$,
$\mathbf{u}_L, \mathbf{u}_R \in \mathcal{D}$, and $\alpha \ge \max(|v_L| + c_L, |v_R| + c_R)$,
the LLF Riemann intermediate state lies strictly inside $\mathcal{D}$. -/
theorem eulerRiemannInterm_mem_eulerInvariantDomain {γ α : ℝ} (hγ : 1 < γ) {uL uR : Fin 3 → ℝ}
    (huL : uL ∈ eulerInvariantDomain) (huR : uR ∈ eulerInvariantDomain)
    (hα : eulerWaveSpeed γ uL uR ≤ α) :
    eulerRiemannInterm γ α uL uR ∈ eulerInvariantDomain := by
  have hαL : |eulerVelocity uL| + eulerSoundSpeed γ uL ≤ α := le_trans (le_max_left _ _) hα
  have hαR : |eulerVelocity uR| + eulerSoundSpeed γ uR ≤ α := le_trans (le_max_right _ _) hα
  have hL := (add_inv_smul_eulerFlux_mem_eulerInvariantDomain hγ huL hαL).1
  have hR := (add_inv_smul_eulerFlux_mem_eulerInvariantDomain hγ huR hαR).2
  rw [eulerRiemannInterm_eq_midpoint]
  exact convex_eulerInvariantDomain hL hR (by norm_num) (by norm_num) (by norm_num)

/-- First-order vector rightward point residual $\overrightarrow{\Phi}_{j-1/2}^{\mathrm{LO}}$. -/
noncomputable def eulerLoResRight (γ β : ℝ) (uAvgLeft uPtMid : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (eulerFlux γ uPtMid - eulerFlux γ uAvgLeft) - (β / 2) • (uAvgLeft - uPtMid)

/-- First-order vector leftward point residual $\overleftarrow{\Phi}_{j+1/2}^{\mathrm{LO}}$. -/
noncomputable def eulerLoResLeft (γ β : ℝ) (uPtMid uAvgRight : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (eulerFlux γ uAvgRight - eulerFlux γ uPtMid) - (β / 2) • (uAvgRight - uPtMid)

/-- Third-order Euler PAMPA rightward residual
$(J(\mathbf{u}_j))^+(\mathbf{u}_{j-1} - 3\bar{\mathbf{u}}_{j-1/2} + 2\mathbf{u}_j)$. -/
noncomputable def eulerHoResRight (γ : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  eulerJacobianPos γ (uPt j) *ᵥ (uPt (j - 1) - (3 : ℝ) • uAvg (j - 1) + (2 : ℝ) • uPt j)

/-- Third-order Euler PAMPA leftward residual
$(J(\mathbf{u}_j))^-(-2\mathbf{u}_j + 3\bar{\mathbf{u}}_{j+1/2} - \mathbf{u}_{j+1})$. -/
noncomputable def eulerHoResLeft (γ : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  eulerJacobianNeg γ (uPt j) *ᵥ (-(2 : ℝ) • uPt j + (3 : ℝ) • uAvg j - uPt (j + 1))

theorem eulerLoResRight_def (γ β : ℝ) (uAvgLeft uPtMid : Fin 3 → ℝ) :
    eulerLoResRight γ β uAvgLeft uPtMid =
      (1 / 2 : ℝ) • (eulerFlux γ uPtMid - eulerFlux γ uAvgLeft) - (β / 2) • (uAvgLeft - uPtMid) :=
  rfl

theorem eulerLoResLeft_def (γ β : ℝ) (uPtMid uAvgRight : Fin 3 → ℝ) :
    eulerLoResLeft γ β uPtMid uAvgRight =
      (1 / 2 : ℝ) • (eulerFlux γ uAvgRight - eulerFlux γ uPtMid) - (β / 2) • (uAvgRight - uPtMid) :=
  rfl

theorem eulerHoResRight_def (γ : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerHoResRight γ uAvg uPt j =
      eulerJacobianPos γ (uPt j) *ᵥ (uPt (j - 1) - (3 : ℝ) • uAvg (j - 1) + (2 : ℝ) • uPt j) :=
  rfl

theorem eulerHoResLeft_def (γ : ℝ) (uAvg uPt : ℤ → Fin 3 → ℝ) (j : ℤ) :
    eulerHoResLeft γ uAvg uPt j =
      eulerJacobianNeg γ (uPt j) *ᵥ (-(2 : ℝ) • uPt j + (3 : ℝ) • uAvg j - uPt (j + 1)) :=
  rfl

end Papers.arxiv_2410_14292
