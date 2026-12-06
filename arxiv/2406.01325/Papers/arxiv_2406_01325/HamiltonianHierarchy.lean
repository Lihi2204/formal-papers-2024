module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei V. Talalov, "The system of the
   vortex-like structures: the viewpoint on a turbulence modelling", arXiv:2406.01325 (v1),
   https://arxiv.org/abs/2406.01325, DOI: https://doi.org/10.1016/j.chaos.2024.115097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_01325.FilamentGeometry

/-!
# AKNS Vortex Hamiltonian Hierarchy, Frenet–Serret Representation, and Lie–Poisson Bracket

This module formalizes the second half of Section 2 of Sergei V. Talalov, *"The system of the
vortex-like structures: the viewpoint on a turbulence modelling"* (`arXiv:2406.01325v1`):

1. **AKNS / CHSC conserved integrals and hierarchy Hamiltonians**: the first two conserved
   integrals `I₁[j]` and `I₂[j]` of the continuous Heisenberg spin chain, the local-induction
   internal Hamiltonian `H_{int} = ℰ₀ ∫₀^{2π} ‖∂_ξ j‖² dξ = 4 ℰ₀ I₁`, the two-parameter
   core-flow extension `H_{int}[j; α₁, α₂]`, the `N`-mode AKNS hierarchy Hamiltonian
   `H^ϰ_{int}[j; α₁, …, α_N] = 4 ℰ₀ ∑_{k=1}^N α_k I_k[j]`, and the full Galilei-invariant
   filament Hamiltonian `H₀(p; j) = (1 / (2 m₀)) ‖p‖² + H_{int}`.
2. **Frenet–Serret geometric representation**: rewriting `‖∂_ξ j‖²` and
   `⟪∂_ξ j, j × ∂_ξ² j⟫` for a constant-speed space curve `γ` (`‖γ'(ξ)‖ = R`) in terms of the
   Frenet curvature `InnerProductGeometry.frenetCurvature γ ξ` and Frenet torsion
   `InnerProductGeometry.frenetTorsion γ ξ`.
3. **Kirillov–Kostant Lie–Poisson bracket and Casimir leaves**: the phase-space Poisson
   bracket on `(p, q; j)`, canonical `{p_a, q_b} = δ_{ab}` relations, annihilation of all
   brackets by `‖j(ξ)‖²` (indexing the symplectic leaves `‖j‖ = 1`), and recovery of the CHSC
   flow `∂_τ j = (4 / t₀) j × ∂_ξ² j` from `H_{int} = 4 ℰ₀ I₁`.
4. **Binary hierarchy selector `ϰ ∈ [0, 1]`**: the binary fraction
   `ϰ = ∑_{k=0}^{N-1} b_k 2^{-(k+1)}` encoding nonzero AKNS parameters `α_{k+1} ≠ 0`, proving
   `ϰ ∈ [0, 1]` and that `ϰ` assumes precisely `2^N` distinct values.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_01325

open MeasureTheory intervalIntegral
open scoped ContDiff Real Matrix RealInnerProductSpace

/-! ### AKNS / CHSC Conserved Integrals and Hierarchy Hamiltonians -/

/-- First conserved integral `I₁[j] = (1 / 4) ∫₀^{2π} ‖∂_ξ j(ξ)‖² dξ` of the continuous
Heisenberg spin chain / AKNS hierarchy. -/
def chscIntegral1 (j : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2

theorem chscIntegral1_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    chscIntegral1 j = (1 / 4 : ℝ) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2 := by
  exact chscIntegral1.eq_def j

/-- Second conserved integral `I₂[j] = (1 / 4) ∫₀^{2π} ⟪∂_ξ j(ξ), j(ξ) × ∂_ξ² j(ξ)⟫ dξ` of the
continuous Heisenberg spin chain / AKNS hierarchy. -/
def chscIntegral2 (j : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) *
    ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ⟪deriv j ξ, crossVec3 (j ξ) (iteratedDeriv 2 j ξ)⟫

theorem chscIntegral2_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    chscIntegral2 j =
      (1 / 4 : ℝ) *
        ∫ ξ in (0 : ℝ)..(2 * Real.pi),
          ⟪deriv j ξ, crossVec3 (j ξ) (iteratedDeriv 2 j ξ)⟫ := by
  exact chscIntegral2.eq_def j

/-- Internal Hamiltonian `H_{int} = ℰ₀ ∫₀^{2π} ‖∂_ξ j(ξ)‖² dξ` generating the pure local
induction dynamics. -/
def lieInternalHamiltonian (E₀ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  E₀ * ∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2

theorem lieInternalHamiltonian_def (E₀ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lieInternalHamiltonian E₀ j = E₀ * ∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2 := by
  exact lieInternalHamiltonian.eq_def E₀ j

/-- Relation `H_{int} = 4 ℰ₀ I₁[j]` between the local-induction internal Hamiltonian and the
first AKNS conserved integral. -/
theorem lieInternalHamiltonian_eq_four_mul (E₀ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lieInternalHamiltonian E₀ j = 4 * E₀ * chscIntegral1 j := by
  rw [lieInternalHamiltonian_def, chscIntegral1_def]
  ring

/-- Two-parameter internal Hamiltonian `H_{int}[j; α₁, α₂]` combining the first two AKNS
integrals `I₁` and `I₂` for a vortex filament with axial core flow. -/
def extendedInternalHamiltonian (E₀ α₁ α₂ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  E₀ *
    (α₁ * (∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2) +
      α₂ *
        ∫ ξ in (0 : ℝ)..(2 * Real.pi),
          ⟪deriv j ξ, crossVec3 (j ξ) (iteratedDeriv 2 j ξ)⟫)

theorem extendedInternalHamiltonian_def (E₀ α₁ α₂ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    extendedInternalHamiltonian E₀ α₁ α₂ j =
      E₀ *
        (α₁ * (∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv j ξ‖ ^ 2) +
          α₂ *
            ∫ ξ in (0 : ℝ)..(2 * Real.pi),
              ⟪deriv j ξ, crossVec3 (j ξ) (iteratedDeriv 2 j ξ)⟫) := by
  exact extendedInternalHamiltonian.eq_def E₀ α₁ α₂ j

/-- Expression `H_{int}[j; α₁, α₂] = 4 ℰ₀ (α₁ I₁[j] + α₂ I₂[j])` in terms of the first two
AKNS conserved integrals. -/
theorem extendedInternalHamiltonian_eq_four_mul
    (E₀ α₁ α₂ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    extendedInternalHamiltonian E₀ α₁ α₂ j =
      4 * E₀ * (α₁ * chscIntegral1 j + α₂ * chscIntegral2 j) := by
  rw [extendedInternalHamiltonian_def, chscIntegral1_def, chscIntegral2_def]
  ring

/-- Specializing `(α₁, α₂) = (1, 0)` in `extendedInternalHamiltonian` recovers the pure LIE
internal Hamiltonian `lieInternalHamiltonian`. -/
theorem extendedInternalHamiltonian_one_zero (E₀ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    extendedInternalHamiltonian E₀ 1 0 j = lieInternalHamiltonian E₀ j := by
  rw [extendedInternalHamiltonian_def, lieInternalHamiltonian_def]
  simp

/-- `N`-mode AKNS hierarchy internal Hamiltonian
`H^ϰ_{int}[j; α₁, …, α_N] = 4 ℰ₀ ∑_{k=1}^N α_k I_k[j]`. -/
def hierarchyInternalHamiltonian {N : ℕ} (E₀ : ℝ) (α : Fin N → ℝ)
    (I : Fin N → (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * E₀ * ∑ k : Fin N, α k * I k j

theorem hierarchyInternalHamiltonian_def {N : ℕ} (E₀ : ℝ) (α : Fin N → ℝ)
    (I : Fin N → (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    hierarchyInternalHamiltonian E₀ α I j = 4 * E₀ * ∑ k : Fin N, α k * I k j := by
  exact hierarchyInternalHamiltonian.eq_def E₀ α I j

/-- For `N = 2` with `(I₁, I₂) = (chscIntegral1, chscIntegral2)`, `hierarchyInternalHamiltonian`
specializes to `extendedInternalHamiltonian`. -/
theorem hierarchyInternalHamiltonian_two_eq_extended
    (E₀ α₁ α₂ : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    hierarchyInternalHamiltonian E₀ ![α₁, α₂] ![chscIntegral1, chscIntegral2] j =
      extendedInternalHamiltonian E₀ α₁ α₂ j := by
  rw [hierarchyInternalHamiltonian_def, Fin.sum_univ_two, extendedInternalHamiltonian_eq_four_mul]
  simp

/-- Full central-extended Galilei-invariant filament Hamiltonian
`H₀(p₁, p₂, p₃; j) = (1 / (2 m₀)) ‖p‖² + H_{int}`. -/
def fullFilamentHamiltonian (m₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (H_int : ℝ) : ℝ :=
  (1 / (2 * m₀)) * ‖p‖ ^ 2 + H_int

theorem fullFilamentHamiltonian_def (m₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (H_int : ℝ) :
    fullFilamentHamiltonian m₀ p H_int = (1 / (2 * m₀)) * ‖p‖ ^ 2 + H_int := by
  exact fullFilamentHamiltonian.eq_def m₀ p H_int

/-- Coordinate expansion `H₀(p₁, p₂, p₃; j) = (1 / (2 m₀)) ∑_{i=1}^3 p_i² + H_{int}`. -/
theorem fullFilamentHamiltonian_eq_sum_sq
    (m₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (H_int : ℝ) :
    fullFilamentHamiltonian m₀ p H_int =
      (1 / (2 * m₀)) * ∑ i : Fin 3, (WithLp.ofLp p i) ^ 2 + H_int := by
  rw [fullFilamentHamiltonian_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-! ### Frenet–Serret Geometric Representation -/

private lemma inner_deriv_deriv_of_constSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R ξ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ ξ) (hspeed : ∀ s, ‖deriv γ s‖ = R) :
    ⟪deriv (deriv γ) ξ, deriv γ ξ⟫ = 0 := by
  have hd1 : DifferentiableAt ℝ (deriv γ) ξ :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsq : (fun s ↦ ‖deriv γ s‖ ^ 2) = fun _ ↦ R ^ 2 := funext fun s ↦ by simp [hspeed s]
  have h2 := hd1.hasDerivAt.norm_sq.unique
    ((hasDerivAt_const ξ (R ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun hsq)))
  rw [real_inner_comm]
  linarith

private lemma deriv_scaled_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R ξ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ ξ) :
    deriv (fun s ↦ R⁻¹ • deriv γ s) ξ = R⁻¹ • deriv (deriv γ) ξ := by
  have hd1 : DifferentiableAt ℝ (deriv γ) ξ :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hd1.hasDerivAt.const_smul R⁻¹).deriv

private lemma iteratedDeriv_two_scaled_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R ξ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ ξ) :
    iteratedDeriv 2 (fun s ↦ R⁻¹ • deriv γ s) ξ = R⁻¹ • deriv (deriv (deriv γ)) ξ := by
  have h_ev : deriv (fun s ↦ R⁻¹ • deriv γ s) =ᶠ[nhds ξ] fun s ↦ R⁻¹ • deriv (deriv γ) s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_scaled_tangent (hs.of_le (by norm_num))
  have hd2 : DifferentiableAt ℝ (deriv (deriv γ)) ξ :=
    ((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedDeriv_succ, iteratedDeriv_one, h_ev.deriv_eq]
  exact (hd2.hasDerivAt.const_smul R⁻¹).deriv

private lemma inner_crossVec3_cycle_neg (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossVec3 u w⟫ = -⟪crossVec3 u v, w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct_comm (WithLp.ofLp (crossVec3 u w)), crossVec3_def,
    crossVec3_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp, triple_product_permutation,
    ← cross_anticomm, dotProduct_neg, triple_product_permutation, triple_product_permutation]

/-- For a `C²` curve `γ` with constant speed `R > 0`, the squared norm of the derivative of the
unit tangent `j(ξ) = R⁻¹ γ'(ξ)` equals `R² κ_γ(ξ)²`. -/
theorem norm_deriv_tangent_sq_eq_frenetCurvature_sq
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R ξ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ ξ) (hR : 0 < R) (hspeed : ∀ s, ‖deriv γ s‖ = R) :
    ‖deriv (fun s ↦ R⁻¹ • deriv γ s) ξ‖ ^ 2 =
      R ^ 2 * InnerProductGeometry.frenetCurvature γ ξ ^ 2 := by
  have hcurv : InnerProductGeometry.frenetCurvature γ ξ =
      (R ^ 2)⁻¹ * ‖deriv (deriv γ) ξ‖ := by
    rw [InnerProductGeometry.frenetCurvature_def, InnerProductGeometry.curveNormalAccel_def,
      inner_deriv_deriv_of_constSpeed hγ hspeed, hspeed ξ]
    simp
  rw [deriv_scaled_tangent hγ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hcurv]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0]

/-- For a `C³` curve `γ` with constant speed `R > 0` and nonvanishing normal acceleration at `ξ`,
the scalar triple product `⟪j'(ξ), j(ξ) × j''(ξ)⟫` of the unit tangent `j(ξ) = R⁻¹ γ'(ξ)`
equals `-R³ κ_γ(ξ)² τ_γ(ξ)`. -/
theorem inner_deriv_cross_second_eq_frenetTorsion
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R ξ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ ξ) (hR : 0 < R) (hspeed : ∀ s, ‖deriv γ s‖ = R)
    (hacc : InnerProductGeometry.curveNormalAccel γ ξ ≠ 0) :
    ⟪deriv (fun s ↦ R⁻¹ • deriv γ s) ξ,
        crossVec3 (R⁻¹ • deriv γ ξ) (iteratedDeriv 2 (fun s ↦ R⁻¹ • deriv γ s) ξ)⟫ =
      -(R ^ 3 * InnerProductGeometry.frenetCurvature γ ξ ^ 2 *
        InnerProductGeometry.frenetTorsion γ ξ) := by
  have hR0 : R ≠ 0 := hR.ne'
  have hreg : deriv γ ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hspeed ξ]; exact hR0)
  let W : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (WithLp.ofLp (deriv γ ξ) ⨯₃ WithLp.ofLp (deriv (deriv γ) ξ))
  have hW_norm : ‖W‖ = R ^ 3 * InnerProductGeometry.frenetCurvature γ ξ := by
    have hk := InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div γ ξ
    dsimp only [W]
    rw [hspeed ξ] at hk
    rw [hk]
    field_simp [hR0]
  have hW_inner :
      ⟪W, deriv (deriv (deriv γ)) ξ⟫ =
        InnerProductGeometry.frenetTorsion γ ξ *
          (R ^ 3 * InnerProductGeometry.frenetCurvature γ ξ) ^ 2 := by
    have ht := InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div hγ hreg hacc
    have hW0 : ‖W‖ ≠ 0 :=
      norm_ne_zero_iff.mpr
        ((InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc)
    have hinner : ⟪W, deriv (deriv (deriv γ)) ξ⟫ =
        InnerProductGeometry.frenetTorsion γ ξ * ‖W‖ ^ 2 := by
      dsimp only [W] at ht ⊢
      rw [ht, div_mul_cancel₀ _ (pow_ne_zero 2 hW0)]
    rw [hinner, hW_norm]
  rw [deriv_scaled_tangent (hγ.of_le (by norm_num)), iteratedDeriv_two_scaled_tangent hγ,
    crossVec3_smul_left, crossVec3_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, inner_crossVec3_cycle_neg, crossVec3_def]
  change R⁻¹ * (R⁻¹ * (R⁻¹ * -⟪W, deriv (deriv (deriv γ)) ξ⟫)) = _
  rw [hW_inner]
  field_simp [hR0]

/-- Frenet–Serret geometric representation of the two-parameter internal Hamiltonian
`H_{int}[j; α₁, α₂]` for a `C³` curve `γ` with constant speed `R > 0` and nonvanishing normal
acceleration on `[0, 2π]`. -/
theorem extendedInternalHamiltonian_eq_frenet_integral
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {E₀ α₁ α₂ R : ℝ}
    (hγ : ∀ ξ ∈ Set.uIcc 0 (2 * Real.pi), ContDiffAt ℝ 3 γ ξ)
    (hR : 0 < R) (hspeed : ∀ s, ‖deriv γ s‖ = R)
    (hacc : ∀ ξ ∈ Set.uIcc 0 (2 * Real.pi), InnerProductGeometry.curveNormalAccel γ ξ ≠ 0) :
    extendedInternalHamiltonian E₀ α₁ α₂ (fun s ↦ R⁻¹ • deriv γ s) =
      E₀ *
        (α₁ * R ^ 2 *
            (∫ ξ in (0 : ℝ)..(2 * Real.pi), InnerProductGeometry.frenetCurvature γ ξ ^ 2) -
          α₂ * R ^ 3 *
            ∫ ξ in (0 : ℝ)..(2 * Real.pi),
              InnerProductGeometry.frenetCurvature γ ξ ^ 2 *
                InnerProductGeometry.frenetTorsion γ ξ) := by
  have h1 :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s ↦ R⁻¹ • deriv γ s) ξ‖ ^ 2) =
        R ^ 2 *
          ∫ ξ in (0 : ℝ)..(2 * Real.pi), InnerProductGeometry.frenetCurvature γ ξ ^ 2 := by
    have hcongr :
        (∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun s ↦ R⁻¹ • deriv γ s) ξ‖ ^ 2) =
          ∫ ξ in (0 : ℝ)..(2 * Real.pi), R ^ 2 * InnerProductGeometry.frenetCurvature γ ξ ^ 2 :=
      intervalIntegral.integral_congr fun ξ hξ ↦
        norm_deriv_tangent_sq_eq_frenetCurvature_sq ((hγ ξ hξ).of_le (by norm_num)) hR hspeed
    rw [hcongr, intervalIntegral.integral_const_mul]
  have h2 :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi),
          ⟪deriv (fun s ↦ R⁻¹ • deriv γ s) ξ,
            crossVec3 (R⁻¹ • deriv γ ξ)
              (iteratedDeriv 2 (fun s ↦ R⁻¹ • deriv γ s) ξ)⟫) =
        -(R ^ 3) *
          ∫ ξ in (0 : ℝ)..(2 * Real.pi),
            InnerProductGeometry.frenetCurvature γ ξ ^ 2 *
              InnerProductGeometry.frenetTorsion γ ξ := by
    have hcongr :
        (∫ ξ in (0 : ℝ)..(2 * Real.pi),
            ⟪deriv (fun s ↦ R⁻¹ • deriv γ s) ξ,
              crossVec3 (R⁻¹ • deriv γ ξ)
                (iteratedDeriv 2 (fun s ↦ R⁻¹ • deriv γ s) ξ)⟫) =
          ∫ ξ in (0 : ℝ)..(2 * Real.pi),
            -(R ^ 3) *
              (InnerProductGeometry.frenetCurvature γ ξ ^ 2 *
                InnerProductGeometry.frenetTorsion γ ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [inner_deriv_cross_second_eq_frenetTorsion (hγ ξ hξ) hR hspeed (hacc ξ hξ)]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [extendedInternalHamiltonian_def, h1, h2]
  ring

/-- Unit-speed (`R = 1`) Frenet–Serret geometric representation of `extendedInternalHamiltonian`
for a `C³` unit-speed space curve `γ`. -/
theorem extendedInternalHamiltonian_unitRadius_frenet
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {E₀ α₁ α₂ : ℝ}
    (hγ : ∀ ξ ∈ Set.uIcc 0 (2 * Real.pi), ContDiffAt ℝ 3 γ ξ)
    (hspeed : ∀ s, ‖deriv γ s‖ = 1)
    (hacc : ∀ ξ ∈ Set.uIcc 0 (2 * Real.pi), InnerProductGeometry.curveNormalAccel γ ξ ≠ 0) :
    extendedInternalHamiltonian E₀ α₁ α₂ (deriv γ) =
      E₀ *
        (α₁ *
            (∫ ξ in (0 : ℝ)..(2 * Real.pi), InnerProductGeometry.frenetCurvature γ ξ ^ 2) -
          α₂ *
            ∫ ξ in (0 : ℝ)..(2 * Real.pi),
              InnerProductGeometry.frenetCurvature γ ξ ^ 2 *
                InnerProductGeometry.frenetTorsion γ ξ) := by
  have hfun : deriv γ = fun s ↦ (1 : ℝ)⁻¹ • deriv γ s := by
    funext s
    simp
  rw [hfun, extendedInternalHamiltonian_eq_frenet_integral hγ zero_lt_one hspeed hacc]
  simp only [one_pow, mul_one]

/-! ### Kirillov–Kostant Lie–Poisson Bracket and Casimir Leaves -/

/-- Phase-space Poisson bracket `{F, G}` on `(p, q; j)` combining canonical `(p, q)` brackets
with the Kirillov–Kostant Lie–Poisson bracket on `j`. -/
def filamentPoissonBracket (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3))
    (dFp dFq : EuclideanSpace ℝ (Fin 3))
    (dFj : ℝ → EuclideanSpace ℝ (Fin 3))
    (dGp dGq : EuclideanSpace ℝ (Fin 3))
    (dGj : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪dFp, dGq⟫ - ⟪dFq, dGp⟫ -
    (2 / (R₀ * m₀ * v₀)) *
      ∫ ξ in (0 : ℝ)..(2 * Real.pi), ⟪j ξ, crossVec3 (dFj ξ) (dGj ξ)⟫

theorem filamentPoissonBracket_def (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3))
    (dFp dFq : EuclideanSpace ℝ (Fin 3))
    (dFj : ℝ → EuclideanSpace ℝ (Fin 3))
    (dGp dGq : EuclideanSpace ℝ (Fin 3))
    (dGj : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentPoissonBracket R₀ m₀ v₀ j dFp dFq dFj dGp dGq dGj =
      ⟪dFp, dGq⟫ - ⟪dFq, dGp⟫ -
        (2 / (R₀ * m₀ * v₀)) *
          ∫ ξ in (0 : ℝ)..(2 * Real.pi), ⟪j ξ, crossVec3 (dFj ξ) (dGj ξ)⟫ := by
  exact filamentPoissonBracket.eq_def R₀ m₀ v₀ j dFp dFq dFj dGp dGq dGj

/-- Antisymmetry `{F, G} = -{G, F}` of the filament phase-space Poisson bracket. -/
theorem filamentPoissonBracket_antisymm (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3))
    (dFp dFq : EuclideanSpace ℝ (Fin 3))
    (dFj : ℝ → EuclideanSpace ℝ (Fin 3))
    (dGp dGq : EuclideanSpace ℝ (Fin 3))
    (dGj : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentPoissonBracket R₀ m₀ v₀ j dFp dFq dFj dGp dGq dGj =
      -filamentPoissonBracket R₀ m₀ v₀ j dGp dGq dGj dFp dFq dFj := by
  have hint :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), ⟪j ξ, crossVec3 (dFj ξ) (dGj ξ)⟫) =
        -∫ ξ in (0 : ℝ)..(2 * Real.pi), ⟪j ξ, crossVec3 (dGj ξ) (dFj ξ)⟫ := by
    have hfun :
        (fun ξ ↦ ⟪j ξ, crossVec3 (dFj ξ) (dGj ξ)⟫) =
          fun ξ ↦ -⟪j ξ, crossVec3 (dGj ξ) (dFj ξ)⟫ := by
      funext ξ
      rw [← crossVec3_anticomm (dGj ξ) (dFj ξ), inner_neg_right]
    rw [hfun, intervalIntegral.integral_neg]
  rw [filamentPoissonBracket_def, filamentPoissonBracket_def, hint, real_inner_comm dFp dGq,
    real_inner_comm dFq dGp]
  ring

/-- Canonical coordinate bracket `{p_a, q_b} = δ_{ab}`. -/
theorem filamentPoissonBracket_coord_pq (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    filamentPoissonBracket R₀ m₀ v₀ j
      (EuclideanSpace.single a 1) 0 0
      0 (EuclideanSpace.single b 1) 0 =
      if a = b then 1 else 0 := by
  rw [filamentPoissonBracket_def]
  simp only [Pi.zero_apply, crossVec3_zero_left, inner_zero_right, intervalIntegral.integral_zero,
    mul_zero, sub_zero, EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial]
  by_cases hab : a = b <;> simp [hab]

/-- Vanishing canonical bracket `{p_a, p_b} = 0`. -/
theorem filamentPoissonBracket_coord_pp (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    filamentPoissonBracket R₀ m₀ v₀ j
      (EuclideanSpace.single a 1) 0 0
      (EuclideanSpace.single b 1) 0 0 = 0 := by
  rw [filamentPoissonBracket_def]
  simp

/-- Vanishing canonical bracket `{q_a, q_b} = 0`. -/
theorem filamentPoissonBracket_coord_qq (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    filamentPoissonBracket R₀ m₀ v₀ j
      0 (EuclideanSpace.single a 1) 0
      0 (EuclideanSpace.single b 1) 0 = 0 := by
  rw [filamentPoissonBracket_def]
  simp

/-- Pointwise Casimir identity `⟪j(ξ), (2 f(ξ) j(ξ)) × φ(ξ)⟫ = 0`. -/
theorem inner_crossVec3_casimir (j φ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) (ξ : ℝ) :
    ⟪j ξ, crossVec3 ((2 * f ξ) • j ξ) (φ ξ)⟫ = 0 := by
  rw [crossVec3_smul_left, real_inner_smul_right, inner_crossVec3_self_left, mul_zero]

/-- Symplectic-leaf Casimir property: any functional `C[j] = ∫₀^{2π} f(ξ) ‖j(ξ)‖² dξ` with
variational derivative `δC / δj(ξ) = 2 f(ξ) j(ξ)` has vanishing Poisson bracket with every
phase-space functional `G`. -/
theorem filamentPoissonBracket_casimir_normSq (R₀ m₀ v₀ : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ)
    (dGp dGq : EuclideanSpace ℝ (Fin 3))
    (dGj : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentPoissonBracket R₀ m₀ v₀ j
      0 0 (fun ξ ↦ (2 * f ξ) • j ξ)
      dGp dGq dGj = 0 := by
  rw [filamentPoissonBracket_def]
  simp only [inner_zero_left, sub_self, inner_crossVec3_casimir,
    intervalIntegral.integral_zero, mul_zero]

/-- Unit-length symplectic leaf predicate `‖j(ξ)‖ = 1` for all `ξ ∈ ℝ`. -/
def IsUnitTangentField (j : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ ξ : ℝ, ‖j ξ‖ = 1

theorem isUnitTangentField_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsUnitTangentField j = (∀ ξ : ℝ, ‖j ξ‖ = 1) := by
  exact IsUnitTangentField.eq_def j

/-- Kirillov–Kostant Lie–Poisson Hamiltonian vector field
`{H_{int}, j(ξ)} = -(2 / (R₀ m₀ v₀)) j(ξ) × (δH_{int} / δj(ξ))`. -/
def liePoissonVectorField (R₀ m₀ v₀ : ℝ)
    (j dHj : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -(2 / (R₀ * m₀ * v₀)) • crossVec3 (j ξ) (dHj ξ)

theorem liePoissonVectorField_def (R₀ m₀ v₀ : ℝ)
    (j dHj : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    liePoissonVectorField R₀ m₀ v₀ j dHj ξ =
      -(2 / (R₀ * m₀ * v₀)) • crossVec3 (j ξ) (dHj ξ) := by
  exact liePoissonVectorField.eq_def R₀ m₀ v₀ j dHj ξ

/-- Substituting the variational derivative `δH_{int} / δj(ξ) = -2 ℰ₀ ∂_ξ² j(ξ)` of the LIE
Hamiltonian `H_{int} = 4 ℰ₀ I₁[j]` into the Kirillov–Kostant Lie–Poisson vector field produces
the CHSC right-hand side `(4 / t₀) j(ξ) × ∂_ξ² j(ξ)`. -/
theorem lieHamiltonianFlow_eq_chsc {m₀ ϱ₀ v₀ : ℝ}
    (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    liePoissonVectorField (scaleRadius m₀ ϱ₀) m₀ v₀ j
        (fun η ↦ (-2 * scaleEnergy m₀ v₀) • iteratedDeriv 2 j η) ξ =
      (4 / scaleTime m₀ ϱ₀ v₀) • crossVec3 (j ξ) (iteratedDeriv 2 j ξ) := by
  rw [liePoissonVectorField_def, crossVec3_smul_right, smul_smul]
  congr 1
  have hscale := scaleEnergy_div_action hm hϱ hv
  have hR : scaleRadius m₀ ϱ₀ ≠ 0 := (scaleRadius_pos hm hϱ).ne'
  have hm' : m₀ ≠ 0 := hm.ne'
  have hv' : v₀ ≠ 0 := hv.ne'
  have ht' : scaleTime m₀ ϱ₀ v₀ ≠ 0 := by
    rw [scaleTime_def]
    exact div_ne_zero hR hv'
  calc
    -(2 / (scaleRadius m₀ ϱ₀ * m₀ * v₀)) * (-2 * scaleEnergy m₀ v₀) =
        4 * (scaleEnergy m₀ v₀ / (m₀ * scaleRadius m₀ ϱ₀ * v₀)) := by
      field_simp [hR, hm', hv']
      ring
    _ = 4 * (1 / scaleTime m₀ ϱ₀ v₀) := by rw [hscale]
    _ = 4 / scaleTime m₀ ϱ₀ v₀ := by field_simp [ht']

/-- A time-dependent tangent field `j(τ, ξ)` evolving via the Lie–Poisson Hamiltonian vector field
of `H_{int} = 4 ℰ₀ I₁[j]` satisfies `SolvesCHSC (4 / t₀) j`. -/
theorem lieHamiltonianFlow_solvesCHSC {m₀ ϱ₀ v₀ : ℝ}
    (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀)
    {j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjτ : ∀ τ ξ : ℝ, DifferentiableAt ℝ (fun τ' ↦ j τ' ξ) τ)
    (hjξ₁ : ∀ τ ξ : ℝ, DifferentiableAt ℝ (fun ξ' ↦ j τ ξ') ξ)
    (hjξ₂ : ∀ τ ξ : ℝ, DifferentiableAt ℝ (deriv (fun ξ' ↦ j τ ξ')) ξ)
    (hflow : ∀ τ ξ : ℝ,
      deriv (fun τ' ↦ j τ' ξ) τ =
        liePoissonVectorField (scaleRadius m₀ ϱ₀) m₀ v₀ (j τ)
          (fun η ↦ (-2 * scaleEnergy m₀ v₀) • iteratedDeriv 2 (fun ξ' ↦ j τ ξ') η) ξ) :
    SolvesCHSC (4 / scaleTime m₀ ϱ₀ v₀) j := by
  rw [solvesCHSC_def]
  intro τ ξ
  refine ⟨hjτ τ ξ, hjξ₁ τ ξ, hjξ₂ τ ξ, ?_⟩
  rw [hflow τ ξ, lieHamiltonianFlow_eq_chsc hm hϱ hv]

/-- Poisson bracket `{H_{int}, r(ξ)} = R ∫₀^{2π} [ξ - η] {H_{int}, j(η)} dη` governing the
evolution `∂_τ r = {H^ϰ_{int}, r}` of the reconstructed closed filament. -/
def reconstructedFilamentBracket (R₀ m₀ v₀ R : ℝ)
    (j dHj : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  R •
    ∫ η in (0 : ℝ)..(2 * Real.pi),
      (floorPartTwoPi (ξ - η) : ℝ) • liePoissonVectorField R₀ m₀ v₀ j dHj η

theorem reconstructedFilamentBracket_def (R₀ m₀ v₀ R : ℝ)
    (j dHj : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    reconstructedFilamentBracket R₀ m₀ v₀ R j dHj ξ =
      R •
        ∫ η in (0 : ℝ)..(2 * Real.pi),
          (floorPartTwoPi (ξ - η) : ℝ) • liePoissonVectorField R₀ m₀ v₀ j dHj η := by
  exact reconstructedFilamentBracket.eq_def R₀ m₀ v₀ R j dHj ξ

/-- For `H_{int} = 4 ℰ₀ I₁[j]`, `{H_{int}, r(ξ)}` evaluates to the reconstructed CHSC velocity
`R ∫₀^{2π} [ξ - η] ((4 / t₀) j(η) × ∂_η² j(η)) dη`. -/
theorem reconstructedFilamentBracket_lie_eq {m₀ ϱ₀ v₀ : ℝ}
    (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀)
    (R : ℝ) (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    reconstructedFilamentBracket (scaleRadius m₀ ϱ₀) m₀ v₀ R j
        (fun η ↦ (-2 * scaleEnergy m₀ v₀) • iteratedDeriv 2 j η) ξ =
      R •
        ∫ η in (0 : ℝ)..(2 * Real.pi),
          (floorPartTwoPi (ξ - η) : ℝ) •
            ((4 / scaleTime m₀ ϱ₀ v₀) • crossVec3 (j η) (iteratedDeriv 2 j η)) := by
  rw [reconstructedFilamentBracket_def]
  congr 1
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [lieHamiltonianFlow_eq_chsc hm hϱ hv]

/-! ### Binary Hierarchy Parameter `ϰ ∈ [0, 1]` -/

/-- Binary activity bit `b_{k-1} ∈ {0, 1}` associated with an AKNS hierarchy coefficient `α_k`:
`0` if `α_k = 0` and `1` otherwise. -/
def activeModeBit (α : ℝ) : ℕ :=
  if α = 0 then 0 else 1

theorem activeModeBit_def (α : ℝ) :
    activeModeBit α = if α = 0 then 0 else 1 := by
  exact activeModeBit.eq_def α

@[simp]
theorem activeModeBit_zero : activeModeBit 0 = 0 := by
  simp [activeModeBit_def]

theorem activeModeBit_of_ne_zero {α : ℝ} (hα : α ≠ 0) : activeModeBit α = 1 := by
  simp [activeModeBit_def, hα]

theorem activeModeBit_le_one (α : ℝ) : activeModeBit α ≤ 1 := by
  by_cases hα : α = 0 <;> simp [activeModeBit_def, hα]

/-- Binary parameter `ϰ = ∑_{k=0}^{N-1} b_k 2^{-(k+1)} ∈ [0, 1]` encoding which integrals
`I_{k+1}` participate in the `N`-mode AKNS hierarchy Hamiltonian. -/
def hierarchyKappa {N : ℕ} (α : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (activeModeBit (α k) : ℝ) * (2 : ℝ) ^ (-(k.1 + 1 : ℤ))

theorem hierarchyKappa_def {N : ℕ} (α : Fin N → ℝ) :
    hierarchyKappa α =
      ∑ k : Fin N, (activeModeBit (α k) : ℝ) * (2 : ℝ) ^ (-(k.1 + 1 : ℤ)) := by
  exact hierarchyKappa.eq_def α

/-- Nonnegativity `0 ≤ ϰ` of the binary hierarchy parameter. -/
theorem hierarchyKappa_nonneg {N : ℕ} (α : Fin N → ℝ) : 0 ≤ hierarchyKappa α := by
  rw [hierarchyKappa_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  positivity

private lemma sum_two_zpow_neg_succ (N : ℕ) :
    (∑ k : Fin N, (2 : ℝ) ^ (-(k.1 + 1 : ℤ))) = 1 - (2 : ℝ) ^ (-(N : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    have hpow : (2 : ℝ) ^ (-(N : ℤ)) = 2 * (2 : ℝ) ^ (-((N : ℤ) + 1)) := by
      have h1 : (-(N : ℤ)) = 1 + (-((N : ℤ) + 1)) := by ring
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith

/-- Sharp upper bound `ϰ ≤ 1 - 2^{-N}` for an `N`-mode AKNS hierarchy parameter. -/
theorem hierarchyKappa_le_one_sub_pow {N : ℕ} (α : Fin N → ℝ) :
    hierarchyKappa α ≤ 1 - (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [hierarchyKappa_def, ← sum_two_zpow_neg_succ]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hb : (activeModeBit (α k) : ℝ) ≤ 1 := by exact_mod_cast activeModeBit_le_one (α k)
  exact mul_le_of_le_one_left (by positivity) hb

/-- Upper bound `ϰ ≤ 1` of the binary hierarchy parameter. -/
theorem hierarchyKappa_le_one {N : ℕ} (α : Fin N → ℝ) : hierarchyKappa α ≤ 1 := by
  have h1 := hierarchyKappa_le_one_sub_pow α
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  linarith

/-- Membership `ϰ ∈ [0, 1]` of the binary hierarchy parameter. -/
theorem hierarchyKappa_mem_Icc {N : ℕ} (α : Fin N → ℝ) :
    hierarchyKappa α ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hierarchyKappa_nonneg α, hierarchyKappa_le_one α⟩

private def binaryFraction {N : ℕ} (b : Fin N → Bool) : ℝ :=
  ∑ k : Fin N, (if b k then (1 : ℝ) else 0) * (2 : ℝ) ^ (-(k.1 + 1 : ℤ))

private lemma binaryFraction_nonneg {N : ℕ} (b : Fin N → Bool) :
    0 ≤ binaryFraction b := by
  unfold binaryFraction
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs <;> positivity

private lemma binaryFraction_lt_one {N : ℕ} (b : Fin N → Bool) :
    binaryFraction b < 1 := by
  have hle : binaryFraction b ≤ 1 - (2 : ℝ) ^ (-(N : ℤ)) := by
    unfold binaryFraction
    rw [← sum_two_zpow_neg_succ]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hb : (if b k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    exact mul_le_of_le_one_left (by positivity) hb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  linarith

private lemma binaryFraction_cons {N : ℕ} (b₀ : Bool) (b : Fin N → Bool) :
    binaryFraction (Fin.cons b₀ b) =
      (if b₀ then (1 : ℝ) else 0) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * binaryFraction b := by
  unfold binaryFraction
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_add]
  have h0 : (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num
  rw [h0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (2 : ℝ) ^ (-((k.1 + 1 : ℕ) + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k.1 + 1 : ℤ)) := by
    have heq : (-((k.1 + 1 : ℕ) + 1 : ℤ)) = -(1 : ℤ) + (-(k.1 + 1 : ℤ)) := by
      push_cast
      ring
    rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h0]
  rw [hk]
  ring

private lemma binaryFraction_injective : ∀ {N : ℕ}, Function.Injective (binaryFraction (N := N))
  | 0, b₁, b₂, _ => Subsingleton.elim b₁ b₂
  | N + 1, b₁, b₂, h => by
    have h1 := binaryFraction_cons (b₁ 0) (Fin.tail b₁)
    have h2 := binaryFraction_cons (b₂ 0) (Fin.tail b₂)
    rw [Fin.cons_self_tail] at h1 h2
    rw [h1, h2] at h
    have hnn1 := binaryFraction_nonneg (Fin.tail b₁)
    have hlt1 := binaryFraction_lt_one (Fin.tail b₁)
    have hnn2 := binaryFraction_nonneg (Fin.tail b₂)
    have hlt2 := binaryFraction_lt_one (Fin.tail b₂)
    have hb0 : b₁ 0 = b₂ 0 := by
      cases hb₁ : b₁ 0 <;> cases hb₂ : b₂ 0 <;> simp only [hb₁, hb₂, Bool.false_eq_true,
        ↓reduceIte, zero_mul, zero_add, one_mul] at h ⊢ <;> linarith
    have htail_eq : binaryFraction (Fin.tail b₁) = binaryFraction (Fin.tail b₂) := by
      rw [hb0] at h
      linarith
    have htail : Fin.tail b₁ = Fin.tail b₂ := binaryFraction_injective htail_eq
    funext i
    refine Fin.cases hb0 (fun j ↦ ?_) i
    exact congrFun htail j

private lemma range_hierarchyKappa_eq_range_binaryFraction (N : ℕ) :
    Set.range (hierarchyKappa (N := N)) = Set.range (binaryFraction (N := N)) := by
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨fun k ↦ decide (α k ≠ 0), ?_⟩
    rw [hierarchyKappa_def]
    unfold binaryFraction
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hα : α k = 0 <;> simp [activeModeBit_def, hα]
  · rintro ⟨b, rfl⟩
    refine ⟨fun k ↦ if b k then (1 : ℝ) else 0, ?_⟩
    rw [hierarchyKappa_def]
    unfold binaryFraction
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases b k <;> simp [activeModeBit_def]

/-- Exact cardinality theorem: for `N` AKNS hierarchy parameters `(α₁, …, α_N)`, the binary
selector `ϰ` assumes precisely `2^N` distinct values. -/
theorem card_range_hierarchyKappa_eq (N : ℕ) :
    (Set.range (hierarchyKappa (N := N))).ncard = 2 ^ N := by
  rw [range_hierarchyKappa_eq_range_binaryFraction, ← Set.image_univ,
    Set.ncard_image_of_injective _ binaryFraction_injective, Set.ncard_univ]
  simp

/-- Appending a trailing zero parameter `α_{N+1} = 0` leaves `ϰ` unchanged. -/
theorem hierarchyKappa_snoc_zero {N : ℕ} (α : Fin N → ℝ) :
    hierarchyKappa (Fin.snoc α 0) = hierarchyKappa α := by
  rw [hierarchyKappa_def, hierarchyKappa_def, Fin.sum_univ_castSucc]
  simp

/-- Padding an `N`-tuple of hierarchy parameters with trailing zeros to length `M ≥ N` leaves
the binary selector `ϰ` invariant. -/
theorem hierarchyKappa_append_zeros {N M : ℕ} (hNM : N ≤ M) (α : Fin N → ℝ) :
    hierarchyKappa (fun k : Fin M ↦ if h : k.1 < N then α ⟨k.1, h⟩ else 0) =
      hierarchyKappa α := by
  induction M, hNM using Nat.le_induction with
  | base =>
    congr 1
    funext k
    simp [k.2]
  | succ M hNM ih =>
    have hsnoc :
        (fun k : Fin (M + 1) ↦ if h : k.1 < N then α ⟨k.1, h⟩ else 0) =
          Fin.snoc (fun k : Fin M ↦ if h : k.1 < N then α ⟨k.1, h⟩ else 0) 0 := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · have hnot : ¬ M < N := not_lt.mpr hNM
        simp [hnot]
      · simp
    rw [hsnoc, hierarchyKappa_snoc_zero, ih]

end Papers.arxiv_2406_01325

end
