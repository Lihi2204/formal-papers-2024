module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2404_11775.RelaxationMatching

/-!
# Implicit Moment Update, GST Iteration, and 1D Conservative Velocity Discretization

Backward Euler moment equations, discrete conservation, Gauss-Seidel-type (GST) iterative
conservation, 1D cell-centered conservative velocity discretization, tridiagonal collision
matrices $G_{i,j}^{n+1}$, discrete mass conservation, discrete equilibrium kernels, and strict
column-diagonal dominance and nonsingularity of the implicit linear system
(`arXiv:2404.11775v1`, Section 6).

## Main declarations

* `densityUpdate_eq_of_sub_div_eq_zero`, `numberDensityUpdate_eq_of_sub_div_eq_zero`,
  `beMomentumLHS`, `beMomentumRHS`, `beEnergyLHS`, `beEnergyRHS`, `IsBEMomentStep`,
  `beEnergyRHS_eq_ode_matched`, `beMomentStep_conserves_momentum_and_energy`, `IsGSTIterStep`,
  `gstIterStep_conserves_momentum_and_energy`, `gstIterStep_coulomb_conserves_momentum_and_energy`,
  `cellSize`, `gridPoint`, `interfacePoint`, `discreteMaxwellian1D`, `Mhalf`, `stencilA`,
  `stencilB`, `stencilC`, `collisionMatrixG`, `interfaceFlux`, `discreteFPOp`,
  `neg_collisionMatrixG_mulVec_eq_discreteFPOp`, `sum_col_collisionMatrixG`,
  `sum_collisionMatrixG_mulVec`, `sum_discreteFPOp`, `collisionMatrixG_mulVec_self`,
  `implicitUpdateMatrix`, `sum_col_implicitUpdateMatrix`, `implicitUpdateMatrix_conserves_mass`,
  `implicitUpdateMatrix_mulVec_eq_self`, `implicitUpdateMatrix_diagDom_estimates`,
  `implicitUpdateMatrix_isStrictlyColDiagDominant`,
  `implicitUpdateMatrix_transpose_isStrictlyRowDiagDominant`,
  `implicitUpdateMatrix_transpose_mulVec_ne_zero`, `implicitUpdateMatrix_transpose_isUnit`,
  `implicitUpdateMatrix_isUnit`, `implicitUpdateMatrix_det_ne_zero`,
  `implicitUpdateMatrix_mulVec_bijective`, `implicitUpdateMatrix_existsUnique_sol`,
  `mixtureCoeff_nonneg`, `exists_implicitNumerics_coulomb_witness`.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`): Section 6,
  `\label{eq:implicitUpdateMatrixEq}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open Matrix Real
open scoped RealInnerProductSpace

/-! ### 1. Backward Euler Moment Update, Discrete Conservation, and GST Iteration -/

section MomentNumerics
variable {d N : ℕ} {dt : ℝ} {m n : Fin N → ℝ} {lam : Fin N → Fin N → ℝ}
  {u0 u1 : Fin N → Vel d} {T0 T1 : Fin N → ℝ} {α β : Fin N → Fin N → ℝ}

/-- Constant-density backward Euler update `(rho1 - rho0) / dt = 0` gives `rho1 = rho0`. -/
theorem densityUpdate_eq_of_sub_div_eq_zero {rho0 rho1 : ℝ} (hdt : dt ≠ 0)
    (h : (rho1 - rho0) / dt = 0) : rho1 = rho0 :=
  sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hdt)
/-- For `m₀ ≠ 0` and `dt ≠ 0`, `(m₀ * n1 - m₀ * n0) / dt = 0` gives `n1 = n0`. -/
theorem numberDensityUpdate_eq_of_sub_div_eq_zero {m₀ n0 n1 : ℝ} (hdt : dt ≠ 0) (hm : m₀ ≠ 0)
    (h : (m₀ * n1 - m₀ * n0) / dt = 0) : n1 = n0 :=
  mul_left_cancel₀ hm (densityUpdate_eq_of_sub_div_eq_zero hdt h)
/-- Left-hand side of the backward Euler momentum update. -/
def beMomentumLHS (dt : ℝ) (m n : Fin N → ℝ) (u0 u1 : Fin N → Vel d) (i : Fin N) : Vel d :=
  (m i * n i) • (dt⁻¹ • (u1 i - u0 i))
theorem beMomentumLHS_def (dt : ℝ) (m n : Fin N → ℝ) (u0 u1 : Fin N → Vel d) (i : Fin N) :
    beMomentumLHS dt m n u0 u1 i = (m i * n i) • (dt⁻¹ • (u1 i - u0 i)) := rfl
/-- Right-hand side of the backward Euler momentum update. -/
def beMomentumRHS (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (u1 : Fin N → Vel d)
    (α : Fin N → Fin N → ℝ) (i : Fin N) : Vel d :=
  ∑ j : Fin N, (m i * n i * lam i j * (1 - α i j)) • (u1 j - u1 i)
theorem beMomentumRHS_def (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (u1 : Fin N → Vel d)
    (α : Fin N → Fin N → ℝ) (i : Fin N) : beMomentumRHS m n lam u1 α i =
      ∑ j : Fin N, (m i * n i * lam i j * (1 - α i j)) • (u1 j - u1 i) := rfl
/-- Expression of `beMomentumRHS` in terms of `deltaParam`. -/
theorem beMomentumRHS_eq_sum_deltaParam (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (u1 : Fin N → Vel d) (α : Fin N → Fin N → ℝ) (i : Fin N) :
    beMomentumRHS m n lam u1 α i = ∑ j : Fin N, deltaParam m n lam α i j • (u1 j - u1 i) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [deltaParam_def]
/-- Left-hand side of the backward Euler energy update. -/
def beEnergyLHS (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ) (u0 u1 : Fin N → Vel d)
    (T0 T1 : Fin N → ℝ) (i : Fin N) : ℝ :=
  m i * n i * (‖u1 i‖ ^ 2 - ‖u0 i‖ ^ 2) / dt + (d : ℝ) * n i * (T1 i - T0 i) / dt
theorem beEnergyLHS_def (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ) (u0 u1 : Fin N → Vel d)
    (T0 T1 : Fin N → ℝ) (i : Fin N) : beEnergyLHS d N dt m n u0 u1 T0 T1 i =
      m i * n i * (‖u1 i‖ ^ 2 - ‖u0 i‖ ^ 2) / dt + (d : ℝ) * n i * (T1 i - T0 i) / dt := rfl
/-- Right-hand side of the backward Euler energy update. -/
def beEnergyRHS (d N : ℕ) (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (u1 : Fin N → Vel d)
    (T1 : Fin N → ℝ) (β : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  2 * (d : ℝ) * ∑ j : Fin N, n i * lam i j * (1 - β i j) * (T1 j - T1 i) +
    2 * ∑ j : Fin N, n i * lam i j * (1 - β i j) *
      (m j * (‖u1 j‖ ^ 2 - ⟪u1 i, u1 j⟫) - m i * (‖u1 i‖ ^ 2 - ⟪u1 i, u1 j⟫))
theorem beEnergyRHS_def (d N : ℕ) (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (u1 : Fin N → Vel d)
    (T1 : Fin N → ℝ) (β : Fin N → Fin N → ℝ) (i : Fin N) : beEnergyRHS d N m n lam u1 T1 β i =
      2 * (d : ℝ) * ∑ j : Fin N, n i * lam i j * (1 - β i j) * (T1 j - T1 i) +
        2 * ∑ j : Fin N, n i * lam i j * (1 - β i j) *
          (m j * (‖u1 j‖ ^ 2 - ⟪u1 i, u1 j⟫) - m i * (‖u1 i‖ ^ 2 - ⟪u1 i, u1 j⟫)) := rfl
/-- Backward Euler moment step equating `(beMomentumLHS, beEnergyLHS)` and
`(beMomentumRHS, beEnergyRHS)` across all species. -/
def IsBEMomentStep (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (u0 u1 : Fin N → Vel d) (T0 T1 : Fin N → ℝ) (α β : Fin N → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, beMomentumLHS dt m n u0 u1 i = beMomentumRHS m n lam u1 α i) ∧
    (∀ i : Fin N, beEnergyLHS d N dt m n u0 u1 T0 T1 i = beEnergyRHS d N m n lam u1 T1 β i)
@[simp] theorem isBEMomentStep_iff (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (u0 u1 : Fin N → Vel d) (T0 T1 : Fin N → ℝ)
    (α β : Fin N → Fin N → ℝ) : IsBEMomentStep d N dt m n lam u0 u1 T0 T1 α β ↔
      (∀ i : Fin N, beMomentumLHS dt m n u0 u1 i = beMomentumRHS m n lam u1 α i) ∧
        (∀ i : Fin N,
          beEnergyLHS d N dt m n u0 u1 T0 T1 i = beEnergyRHS d N m n lam u1 T1 β i) := Iff.rfl

/-- Consistency of `beEnergyRHS` with twice the continuous energy ODE RHS under matched parameters
`(matchedAlpha, matchedBeta, matchedGamma)` and pairwise `β`-symmetry. -/
theorem beEnergyRHS_eq_ode_matched {xi : Fin N → Fin N → ℝ} (u1 : Fin N → Vel d) (T1 : Fin N → ℝ)
    (i : Fin N) (hm : ∀ k, m k ≠ 0) (hn : ∀ k, n k ≠ 0) (hlam : ∀ r s, lam r s ≠ 0)
    (hβ_symm : ∀ j, n i * lam i j * (1 - matchedBeta n xi lam i j) =
      n j * lam j i * (1 - matchedBeta n xi lam j i)) :
    let α := matchedAlpha m n xi lam; let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    beEnergyRHS d N m n lam u1 T1 β i =
      2 * (∑ j : Fin N, (d : ℝ) * n i * lam i j * (1 - β i j) * (T1 j - T1 i) +
        ∑ j : Fin N, ((deltaParam m n lam α i j - n i * lam i j * γ i j) *
          ⟪u1 i, u1 j - u1 i⟫ -
          (deltaParam m n lam α j i - n j * lam j i * γ j i) * ⟪u1 j, u1 i - u1 j⟫)) := by
  intro α β γ
  have hterm : ∀ j : Fin N, (deltaParam m n lam α i j - n i * lam i j * γ i j) *
        ⟪u1 i, u1 j - u1 i⟫ -
      (deltaParam m n lam α j i - n j * lam j i * γ j i) * ⟪u1 j, u1 i - u1 j⟫ =
      n i * lam i j * (1 - β i j) *
        (m j * (‖u1 j‖ ^ 2 - ⟪u1 i, u1 j⟫) - m i * (‖u1 i‖ ^ 2 - ⟪u1 i, u1 j⟫)) := fun j ↦ by
    dsimp only [α, β, γ]
    rw [deltaParam_matchedAlpha_eq (hm i), mul_matchedGamma_matchedAlpha_eq (hm i) (hn i)
      (hlam i j), deltaParam_matchedAlpha_eq (hm j), mul_matchedGamma_matchedAlpha_eq (hm j) (hn j)
      (hlam j i), ← hβ_symm j, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (u1 j) (u1 i)]; ring
  rw [beEnergyRHS_def, mul_assoc 2 (d : ℝ), ← mul_add]
  refine congrArg (2 * ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ (hterm j).symm))
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Consistency specialization when the interaction matrix satisfies `xi i j = xi j i`. -/
theorem beEnergyRHS_eq_ode_matched_of_xi_symm {xi : Fin N → Fin N → ℝ} (u1 : Fin N → Vel d)
    (T1 : Fin N → ℝ) (i : Fin N) (hm : ∀ k, m k ≠ 0) (hn : ∀ k, n k ≠ 0)
    (hlam : ∀ r s, lam r s ≠ 0) (hxi : ∀ j, xi i j = xi j i) :
    let α := matchedAlpha m n xi lam; let β := matchedBeta n xi lam
    let γ := matchedGamma m n xi lam α
    beEnergyRHS d N m n lam u1 T1 β i =
      2 * (∑ j : Fin N, (d : ℝ) * n i * lam i j * (1 - β i j) * (T1 j - T1 i) +
        ∑ j : Fin N, ((deltaParam m n lam α i j - n i * lam i j * γ i j) *
          ⟪u1 i, u1 j - u1 i⟫ -
          (deltaParam m n lam α j i - n j * lam j i * γ j i) * ⟪u1 j, u1 i - u1 j⟫)) := by
  refine beEnergyRHS_eq_ode_matched u1 T1 i hm hn hlam fun j ↦ ?_
  rw [matchedBeta_def, matchedBeta_def, hxi j]; field_simp [hn i, hlam i j, hn j, hlam j i]; ring

private lemma sum_symm_smul_sub_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : Fin N → Fin N → ℝ) (hc : ∀ i j, c i j = c j i) (v : Fin N → E) :
    ∑ i : Fin N, ∑ j : Fin N, c i j • (v j - v i) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, c i j • v j = ∑ i : Fin N, ∑ j : Fin N, c i j • v i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hc i j]
  rw [hswap, sub_self]
private lemma sum_symm_energy_vel_eq_zero (c : Fin N → Fin N → ℝ) (hc : ∀ i j, c i j = c j i)
    (m : Fin N → ℝ) (u : Fin N → Vel d) : ∑ i : Fin N, ∑ j : Fin N, c i j *
      (m j * (‖u j‖ ^ 2 - ⟪u i, u j⟫) - m i * (‖u i‖ ^ 2 - ⟪u i, u j⟫)) = 0 := by
  simp_rw [mul_sub (c _ _), Finset.sum_sub_distrib]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, c i j * (m j * (‖u j‖ ^ 2 - ⟪u i, u j⟫)) =
      ∑ i : Fin N, ∑ j : Fin N, c i j * (m i * (‖u i‖ ^ 2 - ⟪u i, u j⟫)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hc i j, real_inner_comm]
  rw [hswap, sub_self]

/-- Discrete conservation of total momentum and energy for a backward Euler moment step. -/
theorem beMomentStep_conserves_momentum_and_energy (hdt : dt ≠ 0)
    (hstep : IsBEMomentStep d N dt m n lam u0 u1 T0 T1 α β)
    (δ_symm : ∀ i j, m i * n i * lam i j * (1 - α i j) = m j * n j * lam j i * (1 - α j i))
    (β_symm : ∀ i j, n i * lam i j * (1 - β i j) = n j * lam j i * (1 - β j i)) :
    (∑ i : Fin N, (m i * n i) • u1 i = ∑ i : Fin N, (m i * n i) • u0 i) ∧
      (∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u1 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T1 i) =
        ∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u0 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T0 i)) := by
  rcases hstep with ⟨hmom, hener⟩; refine ⟨?_, ?_⟩
  · have hsum_lhs : ∑ i : Fin N, beMomentumLHS dt m n u0 u1 i =
        dt⁻¹ • (∑ i : Fin N, (m i * n i) • u1 i - ∑ i : Fin N, (m i * n i) • u0 i) := by
      simp_rw [beMomentumLHS_def, smul_comm (m _ * n _) dt⁻¹, ← Finset.smul_sum, smul_sub,
        Finset.sum_sub_distrib, smul_sub]
    have hsum_rhs : ∑ i : Fin N, beMomentumRHS m n lam u1 α i = 0 := by
      simp_rw [beMomentumRHS_def]; exact sum_symm_smul_sub_eq_zero _ δ_symm u1
    have heq : dt⁻¹ • (∑ i : Fin N, (m i * n i) • u1 i - ∑ i : Fin N, (m i * n i) • u0 i) = 0 := by
      rw [← hsum_lhs, Finset.sum_congr rfl fun i _ ↦ hmom i, hsum_rhs]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left (inv_ne_zero hdt))
  · have hsum_lhs : ∑ i : Fin N, beEnergyLHS d N dt m n u0 u1 T0 T1 i = (2 / dt) *
        (∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u1 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T1 i) -
          ∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u0 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T0 i)) := by
      simp_rw [beEnergyLHS_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdt]; ring
    have hsum_rhs : ∑ i : Fin N, beEnergyRHS d N m n lam u1 T1 β i = 0 := by
      simp_rw [beEnergyRHS_def, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hT : ∑ i : Fin N, ∑ j : Fin N, n i * lam i j * (1 - β i j) * (T1 j - T1 i) = 0 := by
        simpa [smul_eq_mul] using sum_symm_smul_sub_eq_zero _ β_symm T1
      rw [hT, sum_symm_energy_vel_eq_zero _ β_symm m u1]; ring
    have heq : (2 / dt) *
        (∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u1 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T1 i) -
          ∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u0 i‖ ^ 2 +
            ((d : ℝ) / 2) * n i * T0 i)) = 0 := by
      rw [← hsum_lhs, Finset.sum_congr rfl fun i _ ↦ hener i, hsum_rhs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (div_ne_zero two_ne_zero hdt))

/-- Gauss-Seidel-type (GST) inner iterative update using frozen collision frequencies
`lamIter` from the previous iterate. -/
def IsGSTIterStep (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ) (lamIter : Fin N → Fin N → ℝ)
    (u0 uNext : Fin N → Vel d) (T0 TNext : Fin N → ℝ) (α β : Fin N → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, beMomentumLHS dt m n u0 uNext i = beMomentumRHS m n lamIter uNext α i) ∧
    (∀ i : Fin N, beEnergyLHS d N dt m n u0 uNext T0 TNext i =
      beEnergyRHS d N m n lamIter uNext TNext β i)
@[simp] theorem isGSTIterStep_iff (d N : ℕ) (dt : ℝ) (m n : Fin N → ℝ)
    (lamIter : Fin N → Fin N → ℝ) (u0 uNext : Fin N → Vel d) (T0 TNext : Fin N → ℝ)
    (α β : Fin N → Fin N → ℝ) : IsGSTIterStep d N dt m n lamIter u0 uNext T0 TNext α β ↔
      IsBEMomentStep d N dt m n lamIter u0 uNext T0 TNext α β := Iff.rfl
/-- Every GST inner iterate preserves total momentum and energy relative to `(u0, T0)`. -/
theorem gstIterStep_conserves_momentum_and_energy {lamIter : Fin N → Fin N → ℝ}
    {uNext : Fin N → Vel d} {TNext : Fin N → ℝ} (hdt : dt ≠ 0)
    (hstep : IsGSTIterStep d N dt m n lamIter u0 uNext T0 TNext α β)
    (δ_symm : ∀ i j, m i * n i * lamIter i j * (1 - α i j) =
      m j * n j * lamIter j i * (1 - α j i))
    (β_symm : ∀ i j, n i * lamIter i j * (1 - β i j) = n j * lamIter j i * (1 - β j i)) :
    (∑ i : Fin N, (m i * n i) • uNext i = ∑ i : Fin N, (m i * n i) • u0 i) ∧
      (∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖uNext i‖ ^ 2 + ((d : ℝ) / 2) * n i * TNext i) =
        ∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u0 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T0 i)) :=
  beMomentStep_conserves_momentum_and_energy hdt ((isGSTIterStep_iff ..).mp hstep) δ_symm β_symm
/-- Exact conservation of total momentum and energy at every GST inner iterate when frozen
collision frequencies and weights are evaluated from `coulombXi` at positive `TPrev`. -/
theorem gstIterStep_coulomb_conserves_momentum_and_energy {eps0 : ℝ}
    {logLambda kappa : Fin N → Fin N → ℝ} {q TPrev TNext : Fin N → ℝ} {uNext : Fin N → Vel d}
    (hdt : dt ≠ 0) (heps0 : eps0 ≠ 0) (hlog_symm : ∀ i j, |logLambda i j| = |logLambda j i|)
    (hlog_ne : ∀ i j, logLambda i j ≠ 0) (hq : ∀ i, q i ≠ 0) (hm : ∀ i, 0 < m i)
    (hn : ∀ i, 0 < n i) (hTprev : ∀ i, 0 < TPrev i) (hkappa : ∀ i j, kappa i j ≠ 0)
    (hstep : let xi := coulombXi eps0 logLambda q m n TPrev
      let lamIter := proposedCollisionFreq n kappa xi
      IsGSTIterStep d N dt m n lamIter u0 uNext T0 TNext
        (matchedAlpha m n xi lamIter) (matchedBeta n xi lamIter)) :
    (∑ i : Fin N, (m i * n i) • uNext i = ∑ i : Fin N, (m i * n i) • u0 i) ∧
      (∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖uNext i‖ ^ 2 + ((d : ℝ) / 2) * n i * TNext i) =
        ∑ i : Fin N, ((1 / 2 : ℝ) * (m i * n i) * ‖u0 i‖ ^ 2 + ((d : ℝ) / 2) * n i * T0 i)) := by
  let xi := coulombXi eps0 logLambda q m n TPrev
  have hxi_ne : ∀ i j, xi i j ≠ 0 := fun i j ↦ (coulombXi_pos heps0 (hlog_ne i j) (hq i) (hq j)
    (hm i) (hm j) (hn i) (hn j) (hTprev i) (hTprev j)).ne'
  have hxi_symm : ∀ i j, xi i j = xi j i := fun i j ↦ coulombXi_symm (hlog_symm i j)
  refine gstIterStep_conserves_momentum_and_energy hdt hstep (fun i j ↦ ?_) (fun i j ↦ ?_)
  · have hi := deltaParam_proposedCollisionFreq (m := m) (n := n) (kappa := kappa) (xi := xi)
      (hm i).ne' (hn i).ne' (hxi_ne i j) (hkappa i j)
    have hj := deltaParam_proposedCollisionFreq (m := m) (n := n) (kappa := kappa) (xi := xi)
      (hm j).ne' (hn j).ne' (hxi_ne j i) (hkappa j i)
    rw [deltaParam_def] at hi hj; rw [hi, hj, hxi_symm i j, add_comm]
  · rw [mul_one_sub_matchedBeta_proposedCollisionFreq (hn i).ne' (hxi_ne i j) (hkappa i j),
      mul_one_sub_matchedBeta_proposedCollisionFreq (hn j).ne' (hxi_ne j i) (hkappa j i),
      hxi_symm i j]
end MomentNumerics

/-! ### 2. 1D Conservative Velocity Discretization and Tridiagonal Matrix `G` -/

section VelocityDiscretization
variable {Nv : ℕ}

/-- Uniform grid spacing $h_v = 2 v_{\max} / N_v$ on $[-v_{\max}, v_{\max}]$. -/
def cellSize (vMax : ℝ) (Nv : ℕ) : ℝ := 2 * vMax / Nv
theorem cellSize_def (vMax : ℝ) (Nv : ℕ) : cellSize vMax Nv = 2 * vMax / Nv := rfl
/-- Cell center $v_{k+1} = -v_{\max} + (k + 1/2) h_v$ in 0-based `Fin Nv` indexing. -/
def gridPoint (vMax : ℝ) (Nv : ℕ) (k : Fin Nv) : ℝ := -vMax + ((k : ℝ) + 1 / 2) * (2 * vMax / Nv)
theorem gridPoint_def (vMax : ℝ) (Nv : ℕ) (k : Fin Nv) :
    gridPoint vMax Nv k = -vMax + ((k : ℝ) + 1 / 2) * (2 * vMax / Nv) := rfl
/-- Cell-interface coordinate $v_{r+1/2} = -v_{\max} + r h_v$ for $0 \le r \le N_v$. -/
def interfacePoint (vMax : ℝ) (Nv : ℕ) (r : ℕ) : ℝ := -vMax + (r : ℝ) * (2 * vMax / Nv)
theorem interfacePoint_def (vMax : ℝ) (Nv : ℕ) (r : ℕ) :
    interfacePoint vMax Nv r = -vMax + (r : ℝ) * (2 * vMax / Nv) := rfl
@[simp] theorem interfacePoint_zero (vMax : ℝ) (Nv : ℕ) :
    interfacePoint vMax Nv 0 = -vMax := by simp [interfacePoint_def]
/-- Right boundary interface point $v_{N_v + 1/2} = v_{\max}$ when $N_v \neq 0$. -/
theorem interfacePoint_end {vMax : ℝ} (hN : Nv ≠ 0) : interfacePoint vMax Nv Nv = vMax := by
  have hN' : (Nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [interfacePoint_def]; field_simp [hN']; ring
/-- Each cell center is the midpoint of its adjacent cell interfaces. -/
theorem gridPoint_eq_midpoint (vMax : ℝ) (k : Fin Nv) : gridPoint vMax Nv k =
    (interfacePoint vMax Nv k.val + interfacePoint vMax Nv (k.val + 1)) / 2 := by
  rw [gridPoint_def, interfacePoint_def, interfacePoint_def, Nat.cast_add, Nat.cast_one]; ring
/-- For `0 < vMax`, every cell center `gridPoint vMax Nv k` lies strictly inside `(-vMax, vMax)`. -/
theorem gridPoint_mem_Ioo {vMax : ℝ} (hv : 0 < vMax) (k : Fin Nv) :
    -vMax < gridPoint vMax Nv k ∧ gridPoint vMax Nv k < vMax := by
  have hN : (0 : ℝ) < Nv := Nat.cast_pos.mpr (Fin.pos k)
  have hk2 : (k : ℝ) + 1 / 2 < Nv := by
    have hk_nat : (k : ℝ) + 1 ≤ Nv := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    linarith
  have hpos : 0 < ((k : ℝ) + 1 / 2) * (2 * vMax / Nv) := by positivity
  have hmul : ((k : ℝ) + 1 / 2) * (2 * vMax / Nv) < (Nv : ℝ) * (2 * vMax / Nv) :=
    mul_lt_mul_of_pos_right hk2 (by positivity)
  have hcancel : (Nv : ℝ) * (2 * vMax / Nv) = 2 * vMax := by field_simp [hN.ne']
  rw [gridPoint_def]; exact ⟨by linarith, by linarith⟩
/-- Discrete 1D Maxwellian evaluated at the cell centers `gridPoint vMax Nv k`. -/
def discreteMaxwellian1D (n u θ vMax : ℝ) (Nv : ℕ) (k : Fin Nv) : ℝ :=
  maxwellian n (EuclideanSpace.single (0 : Fin 1) u) θ
    (EuclideanSpace.single (0 : Fin 1) (gridPoint vMax Nv k))
theorem discreteMaxwellian1D_def (n u θ vMax : ℝ) (Nv : ℕ) (k : Fin Nv) :
    discreteMaxwellian1D n u θ vMax Nv k = maxwellian n (EuclideanSpace.single (0 : Fin 1) u) θ
      (EuclideanSpace.single (0 : Fin 1) (gridPoint vMax Nv k)) := rfl
/-- Positivity of `discreteMaxwellian1D` when `0 < n` and `0 < θ`. -/
theorem discreteMaxwellian1D_pos {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u vMax : ℝ) (k : Fin Nv) :
    0 < discreteMaxwellian1D n u θ vMax Nv k := by
  rw [discreteMaxwellian1D_def]; exact maxwellian_pos hn hθ _ _
/-- Interface Maxwellian values with zero-flux boundaries (`Mhalf 0 = 0`, `Mhalf Nv = 0`). -/
def Mhalf (Mvals : Fin Nv → ℝ) (r : ℕ) : ℝ :=
  if h : 0 < r ∧ r < Nv then (Mvals ⟨r - 1, by omega⟩ + Mvals ⟨r, h.2⟩) / 2 else 0
theorem Mhalf_def (Mvals : Fin Nv → ℝ) (r : ℕ) : Mhalf Mvals r =
    if h : 0 < r ∧ r < Nv then (Mvals ⟨r - 1, by omega⟩ + Mvals ⟨r, h.2⟩) / 2 else 0 := rfl
@[simp] theorem Mhalf_zero (Mvals : Fin Nv → ℝ) : Mhalf Mvals 0 = 0 := by simp [Mhalf_def]
@[simp] theorem Mhalf_end (Mvals : Fin Nv → ℝ) : Mhalf Mvals Nv = 0 := by simp [Mhalf_def]
/-- Interior interface evaluation of `Mhalf` for `0 < r` and `r < Nv`. -/
theorem Mhalf_interior (Mvals : Fin Nv → ℝ) {r : ℕ} (hr0 : 0 < r) (hrN : r < Nv) :
    Mhalf Mvals r = (Mvals ⟨r - 1, by omega⟩ + Mvals ⟨r, hrN⟩) / 2 := by
  rw [Mhalf_def]; simp only [hr0, hrN, and_self, ↓reduceDIte]
/-- Nonnegativity of `Mhalf` when all cell values `Mvals` are nonnegative. -/
theorem Mhalf_nonneg {Mvals : Fin Nv → ℝ} (hM : ∀ k, 0 ≤ Mvals k) (r : ℕ) :
    0 ≤ Mhalf Mvals r := by
  rw [Mhalf_def]; split_ifs
  · exact div_nonneg (add_nonneg (hM _) (hM _)) zero_le_two
  · exact le_rfl
/-- Subdiagonal stencil coefficient $a_{k+1} = [M]_{k+3/2} / [M]_{k+1}$ in 0-based `Fin Nv`. -/
def stencilA (Mvals : Fin Nv → ℝ) (k : Fin Nv) : ℝ := Mhalf Mvals (k.val + 1) / Mvals k
theorem stencilA_def (Mvals : Fin Nv → ℝ) (k : Fin Nv) :
    stencilA Mvals k = Mhalf Mvals (k.val + 1) / Mvals k := rfl
/-- Diagonal stencil coefficient $b_{k+1} = ([M]_{k+1/2} + [M]_{k+3/2}) / [M]_{k+1}$. -/
def stencilB (Mvals : Fin Nv → ℝ) (k : Fin Nv) : ℝ :=
  (Mhalf Mvals k.val + Mhalf Mvals (k.val + 1)) / Mvals k
theorem stencilB_def (Mvals : Fin Nv → ℝ) (k : Fin Nv) :
    stencilB Mvals k = (Mhalf Mvals k.val + Mhalf Mvals (k.val + 1)) / Mvals k := rfl
/-- Superdiagonal stencil coefficient $c_{k+1} = [M]_{k+1/2} / [M]_{k+1}$ in 0-based `Fin Nv`. -/
def stencilC (Mvals : Fin Nv → ℝ) (k : Fin Nv) : ℝ := Mhalf Mvals k.val / Mvals k
theorem stencilC_def (Mvals : Fin Nv → ℝ) (k : Fin Nv) :
    stencilC Mvals k = Mhalf Mvals k.val / Mvals k := rfl
/-- Nonnegativity of `stencilA`, `stencilB`, and `stencilC` when `∀ r, 0 ≤ Mvals r`. -/
theorem stencil_nonneg {Mvals : Fin Nv → ℝ} (hM : ∀ r, 0 ≤ Mvals r) (k : Fin Nv) :
    0 ≤ stencilA Mvals k ∧ 0 ≤ stencilB Mvals k ∧ 0 ≤ stencilC Mvals k :=
  ⟨div_nonneg (Mhalf_nonneg hM _) (hM k),
   div_nonneg (add_nonneg (Mhalf_nonneg hM _) (Mhalf_nonneg hM _)) (hM k),
   div_nonneg (Mhalf_nonneg hM _) (hM k)⟩
/-- Left-boundary zero-flux condition `stencilC` vanishes at index `0`. -/
theorem stencilC_zero (Mvals : Fin Nv → ℝ) (hN : 0 < Nv) :
    stencilC Mvals ⟨0, hN⟩ = 0 := by simp [stencilC_def]
/-- Right-boundary zero-flux condition `stencilA` vanishes at index `Nv - 1`. -/
theorem stencilA_last (Mvals : Fin Nv → ℝ) (hN : 0 < Nv) :
    stencilA Mvals ⟨Nv - 1, Nat.sub_lt hN zero_lt_one⟩ = 0 := by
  rw [stencilA_def]; dsimp only; rw [show Nv - 1 + 1 = Nv by omega, Mhalf_end, zero_div]
/-- Diagonal stencil coefficient decomposes as `stencilB = stencilC + stencilA`. -/
theorem stencilB_eq_stencilC_add_stencilA (Mvals : Fin Nv → ℝ) (k : Fin Nv) :
    stencilB Mvals k = stencilC Mvals k + stencilA Mvals k := by
  rw [stencilB_def, stencilC_def, stencilA_def, add_div]
/-- Explicit $N_v \times N_v$ tridiagonal collision matrix $G$ in 0-based `Fin Nv` indexing. -/
def collisionMatrixG (Mvals : Fin Nv → ℝ) : Matrix (Fin Nv) (Fin Nv) ℝ := Matrix.of fun k j ↦
  if k = j then stencilB Mvals k else if k.val + 1 = j.val then -stencilC Mvals j
  else if j.val + 1 = k.val then -stencilA Mvals j else 0
theorem collisionMatrixG_def (Mvals : Fin Nv → ℝ) : collisionMatrixG Mvals =
    Matrix.of fun k j ↦ if k = j then stencilB Mvals k else if k.val + 1 = j.val then
      -stencilC Mvals j else if j.val + 1 = k.val then -stencilA Mvals j else 0 := rfl
private lemma collisionMatrixG_split (Mvals : Fin Nv → ℝ) (k j : Fin Nv) :
    collisionMatrixG Mvals k j = (if k = j then stencilB Mvals k else 0) +
      (if k.val + 1 = j.val then -stencilC Mvals j else 0) +
      (if j.val + 1 = k.val then -stencilA Mvals j else 0) := by
  rw [collisionMatrixG_def, Matrix.of_apply]
  by_cases h0 : k = j
  · subst h0; simp
  · by_cases h1 : k.val + 1 = j.val
    · simp [h0, h1, show j.val + 1 ≠ k.val by omega]
    · by_cases h2 : j.val + 1 = k.val <;> simp [h0, h1, h2]
/-- Discrete cell-interface flux $M_r ((f/M)_r - (f/M)_{r-1})$, zero at `0` and `Nv`. -/
def interfaceFlux (Mvals f : Fin Nv → ℝ) (r : ℕ) : ℝ :=
  if h : 0 < r ∧ r < Nv then Mhalf Mvals r *
    (f ⟨r, h.2⟩ / Mvals ⟨r, h.2⟩ - f ⟨r - 1, by omega⟩ / Mvals ⟨r - 1, by omega⟩) else 0
theorem interfaceFlux_def (Mvals f : Fin Nv → ℝ) (r : ℕ) : interfaceFlux Mvals f r =
    if h : 0 < r ∧ r < Nv then Mhalf Mvals r *
      (f ⟨r, h.2⟩ / Mvals ⟨r, h.2⟩ - f ⟨r - 1, by omega⟩ / Mvals ⟨r - 1, by omega⟩) else 0 := rfl
@[simp] theorem interfaceFlux_zero (Mvals f : Fin Nv → ℝ) :
    interfaceFlux Mvals f 0 = 0 := by simp [interfaceFlux_def]
@[simp] theorem interfaceFlux_end (Mvals f : Fin Nv → ℝ) :
    interfaceFlux Mvals f Nv = 0 := by simp [interfaceFlux_def]

/-- Conservative central-difference discrete Fokker-Planck flux operator with no-flux BCs. -/
def discreteFPOp (Mvals f : Fin Nv → ℝ) (k : Fin Nv) : ℝ :=
  interfaceFlux Mvals f (k.val + 1) - interfaceFlux Mvals f k.val
theorem discreteFPOp_def (Mvals f : Fin Nv → ℝ) (k : Fin Nv) :
    discreteFPOp Mvals f k = interfaceFlux Mvals f (k.val + 1) - interfaceFlux Mvals f k.val := rfl

private lemma sum_fin_eq_val_succ (k : Fin Nv) (g : Fin Nv → ℝ) :
    (∑ j : Fin Nv, if k.val + 1 = j.val then g j else 0) =
      if h : k.val + 1 < Nv then g ⟨k.val + 1, h⟩ else 0 := by
  by_cases h : k.val + 1 < Nv
  · simp only [h, ↓reduceDIte]
    have hc : ∀ j : Fin Nv, (k.val + 1 = j.val) ↔ (j = ⟨k.val + 1, h⟩) := fun j ↦
      ⟨fun hj ↦ Fin.ext hj.symm, fun hj ↦ by subst hj; rfl⟩
    simp_rw [hc, Finset.sum_ite_eq']; simp
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ (h (heq ▸ j.isLt)).elim

private lemma sum_fin_eq_val_pred (k : Fin Nv) (g : Fin Nv → ℝ) :
    (∑ j : Fin Nv, if j.val + 1 = k.val then g j else 0) =
      if h : 0 < k.val then g ⟨k.val - 1, by omega⟩ else 0 := by
  by_cases h : 0 < k.val
  · simp only [h, ↓reduceDIte]
    have hc : ∀ j : Fin Nv, (j.val + 1 = k.val) ↔ (j = ⟨k.val - 1, by omega⟩) := fun j ↦
      ⟨fun hj ↦ Fin.ext (by dsimp; omega), fun hj ↦ by subst hj; dsimp; omega⟩
    simp_rw [hc, Finset.sum_ite_eq']; simp
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ (h (by omega)).elim

/-- Equivalence between `-(collisionMatrixG Mvals *ᵥ f)` and `discreteFPOp Mvals f`. -/
theorem neg_collisionMatrixG_mulVec_eq_discreteFPOp {Mvals : Fin Nv → ℝ}
    (hM : ∀ k, Mvals k ≠ 0) (f : Fin Nv → ℝ) (k : Fin Nv) :
    -(collisionMatrixG Mvals *ᵥ f) k = discreteFPOp Mvals f k := by
  have hrow : (collisionMatrixG Mvals *ᵥ f) k = stencilB Mvals k * f k -
      (if h1 : k.val + 1 < Nv then stencilC Mvals ⟨k.val + 1, h1⟩ * f ⟨k.val + 1, h1⟩ else 0) -
      (if h0 : 0 < k.val then stencilA Mvals ⟨k.val - 1, by omega⟩ *
        f ⟨k.val - 1, by omega⟩ else 0) := by
    rw [Matrix.mulVec, dotProduct]
    have hexp : ∀ j : Fin Nv, collisionMatrixG Mvals k j * f j =
        (if j = k then stencilB Mvals k * f k else 0) +
        (if k.val + 1 = j.val then -(stencilC Mvals j * f j) else 0) +
        (if j.val + 1 = k.val then -(stencilA Mvals j * f j) else 0) := fun j ↦ by
      rw [collisionMatrixG_split, add_mul, add_mul]
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases h1 : k.val + 1 = j.val
        · simp [hkj, Ne.symm hkj, h1, show j.val + 1 ≠ k.val by omega]
        · by_cases h2 : j.val + 1 = k.val <;> simp [hkj, Ne.symm hkj, h1, h2]
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ k (fun _ ↦ stencilB Mvals k * f k),
      sum_fin_eq_val_succ k (fun j ↦ -(stencilC Mvals j * f j)),
      sum_fin_eq_val_pred k (fun j ↦ -(stencilA Mvals j * f j))]
    simp only [Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
  have hleft : stencilC Mvals k * f k - (if h0 : 0 < k.val then
      stencilA Mvals ⟨k.val - 1, by omega⟩ * f ⟨k.val - 1, by omega⟩ else 0) =
      interfaceFlux Mvals f k.val := by
    rw [interfaceFlux_def]; by_cases h0 : 0 < k.val
    · simp only [h0, k.isLt, and_self, ↓reduceDIte, stencilC_def, stencilA_def, Fin.eta]
      rw [show (⟨k.val - 1, by omega⟩ : Fin Nv).val + 1 = k.val by dsimp; omega]
      have h1 := hM ⟨k.val - 1, by omega⟩; have h2 := hM k; field_simp [h1, h2]
    · have hM0 : Mhalf Mvals k.val = 0 := by rw [show k.val = 0 by omega, Mhalf_zero]
      simp [h0, stencilC_def, hM0]
  have hright : stencilA Mvals k * f k - (if h1 : k.val + 1 < Nv then
      stencilC Mvals ⟨k.val + 1, h1⟩ * f ⟨k.val + 1, h1⟩ else 0) =
      -interfaceFlux Mvals f (k.val + 1) := by
    rw [interfaceFlux_def]; by_cases h1 : k.val + 1 < Nv
    · simp only [h1, Nat.succ_pos, and_self, ↓reduceDIte, stencilA_def, stencilC_def]
      have hk_id : (⟨k.val + 1 - 1, by omega⟩ : Fin Nv) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
      have h2 := hM ⟨k.val + 1, h1⟩; have h3 := hM k; rw [hk_id]; field_simp [h2, h3]; ring
    · have hMN : Mhalf Mvals (k.val + 1) = 0 := by rw [show k.val + 1 = Nv by omega, Mhalf_end]
      simp [h1, stencilA_def, hMN]
  rw [hrow, discreteFPOp_def, stencilB_eq_stencilC_add_stencilA]; linarith

/-- Every column of `collisionMatrixG Mvals` sums to `0`. -/
theorem sum_col_collisionMatrixG (Mvals : Fin Nv → ℝ) (j : Fin Nv) :
    ∑ k : Fin Nv, collisionMatrixG Mvals k j = 0 := by
  have hcol : ∀ k : Fin Nv, collisionMatrixG Mvals k j =
      (if k = j then stencilB Mvals j else 0) +
      (if k.val + 1 = j.val then -stencilC Mvals j else 0) +
      (if j.val + 1 = k.val then -stencilA Mvals j else 0) := fun k ↦ by
    rw [collisionMatrixG_split]; by_cases hkj : k = j <;> simp [hkj]
  simp_rw [hcol, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ stencilB Mvals j),
    sum_fin_eq_val_pred j (fun _ ↦ -stencilC Mvals j),
    sum_fin_eq_val_succ j (fun _ ↦ -stencilA Mvals j)]
  simp only [Finset.mem_univ, ↓reduceIte, stencilB_eq_stencilC_add_stencilA]
  have h0 : stencilC Mvals j + (if h : 0 < j.val then -stencilC Mvals j else 0) = 0 := by
    by_cases hj : 0 < j.val
    · simp [hj]
    · have hM0 : Mhalf Mvals j.val = 0 := by rw [show j.val = 0 by omega, Mhalf_zero]
      simp [hj, stencilC_def, hM0]
  have h1 : stencilA Mvals j + (if h : j.val + 1 < Nv then -stencilA Mvals j else 0) = 0 := by
    by_cases hj : j.val + 1 < Nv
    · simp [hj]
    · have hMN : Mhalf Mvals (j.val + 1) = 0 := by rw [show j.val + 1 = Nv by omega, Mhalf_end]
      simp [hj, stencilA_def, hMN]
  linarith

/-- Discrete mass conservation of `collisionMatrixG`: `∑ k, (collisionMatrixG Mvals *ᵥ f) k = 0`. -/
theorem sum_collisionMatrixG_mulVec (Mvals f : Fin Nv → ℝ) :
    ∑ k : Fin Nv, (collisionMatrixG Mvals *ᵥ f) k = 0 := by
  simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, sum_col_collisionMatrixG, zero_mul]

/-- Discrete divergence telescopes to zero: `∑ k, discreteFPOp Mvals f k = 0`. -/
theorem sum_discreteFPOp (Mvals f : Fin Nv → ℝ) : ∑ k : Fin Nv, discreteFPOp Mvals f k = 0 := by
  simp_rw [discreteFPOp_def, Fin.sum_univ_eq_sum_range (fun r ↦ interfaceFlux Mvals f (r + 1) -
    interfaceFlux Mvals f r)]
  rw [Finset.sum_range_sub (interfaceFlux Mvals f) Nv, interfaceFlux_end, interfaceFlux_zero,
    sub_zero]

/-- Any nowhere-vanishing profile `Mvals` satisfies `collisionMatrixG Mvals *ᵥ Mvals = 0`. -/
theorem collisionMatrixG_mulVec_self {Mvals : Fin Nv → ℝ} (hM : ∀ k, Mvals k ≠ 0) :
    collisionMatrixG Mvals *ᵥ Mvals = 0 := by
  ext k; rw [Pi.zero_apply, ← neg_eq_zero, neg_collisionMatrixG_mulVec_eq_discreteFPOp hM Mvals k,
    discreteFPOp_def, interfaceFlux_def, interfaceFlux_def]
  split_ifs <;> simp [div_self (hM _)]

/-- Implicit update system matrix $I + \frac{\Delta t}{\Delta v^2} \sum_j c_{i,j} G_{i,j}$. -/
def implicitUpdateMatrix {N Nv : ℕ} (dt dv : ℝ) (coeff : Fin N → Fin N → ℝ)
    (G : Fin N → Fin N → Matrix (Fin Nv) (Fin Nv) ℝ) (i : Fin N) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  1 + (dt / dv ^ 2) • ∑ j : Fin N, coeff i j • G i j
theorem implicitUpdateMatrix_def {N Nv : ℕ} (dt dv : ℝ) (coeff : Fin N → Fin N → ℝ)
    (G : Fin N → Fin N → Matrix (Fin Nv) (Fin Nv) ℝ) (i : Fin N) :
    implicitUpdateMatrix dt dv coeff G i =
      1 + (dt / dv ^ 2) • ∑ j : Fin N, coeff i j • G i j := rfl

private lemma collisionMatrixG_diag_nonneg {Mvals : Fin Nv → ℝ} (hM : ∀ k, 0 ≤ Mvals k)
    (k : Fin Nv) : 0 ≤ collisionMatrixG Mvals k k := by
  rw [collisionMatrixG_def, Matrix.of_apply]; simp [(stencil_nonneg hM k).2.1]
private lemma collisionMatrixG_offDiag_nonpos {Mvals : Fin Nv → ℝ} (hM : ∀ k, 0 ≤ Mvals k)
    {r k : Fin Nv} (hrk : r ≠ k) : collisionMatrixG Mvals r k ≤ 0 := by
  rw [collisionMatrixG_def, Matrix.of_apply]; simp only [hrk, ↓reduceIte]
  split_ifs
  · exact neg_nonpos.mpr (stencil_nonneg hM k).2.2
  · exact neg_nonpos.mpr (stencil_nonneg hM k).1
  · exact le_rfl

/-- Off-diagonal column absolute sum of `collisionMatrixG Mvals` equals its diagonal entry. -/
theorem sum_abs_erase_collisionMatrixG {Mvals : Fin Nv → ℝ} (hM : ∀ r, 0 ≤ Mvals r) (k : Fin Nv) :
    ∑ r ∈ Finset.univ.erase k, |collisionMatrixG Mvals r k| = collisionMatrixG Mvals k k := by
  rw [Finset.sum_congr rfl fun r hr ↦
      abs_of_nonpos (collisionMatrixG_offDiag_nonpos hM (Finset.mem_erase.mp hr).1),
    Finset.sum_neg_distrib]
  have hcol := sum_col_collisionMatrixG Mvals k
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ collisionMatrixG Mvals r k)
    (Finset.mem_univ k)] at hcol; linarith

section ImplicitSystem
variable {N : ℕ} {dt dv : ℝ} {coeff : Fin N → Fin N → ℝ}
variable {G : Fin N → Fin N → Matrix (Fin Nv) (Fin Nv) ℝ} {Mvals : Fin N → Fin Nv → ℝ} {i : Fin N}

/-- Every column of `implicitUpdateMatrix dt dv coeff G i` sums to `1`. -/
theorem sum_col_implicitUpdateMatrix (dt dv : ℝ) (coeff : Fin N → Fin N → ℝ)
    (G : Fin N → Fin N → Matrix (Fin Nv) (Fin Nv) ℝ) (Mvals : Fin N → Fin Nv → ℝ) (i : Fin N)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) (k : Fin Nv) :
    ∑ r : Fin Nv, implicitUpdateMatrix dt dv coeff G i r k = 1 := by
  simp_rw [implicitUpdateMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ r : Fin Nv, (1 : Matrix (Fin Nv) (Fin Nv) ℝ) r k = 1 := by
    rw [Finset.sum_eq_single k (fun r _ hr ↦ Matrix.one_apply_ne hr) (by simp), Matrix.one_apply_eq]
  have h2 : ∑ r : Fin Nv, ∑ j : Fin N, coeff i j * G i j r k = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.mul_sum, hG j, sum_col_collisionMatrixG, mul_zero]
  rw [h1, h2, mul_zero, add_zero]

/-- Any solution `f1` of `implicitUpdateMatrix dt dv coeff G i *ᵥ f1 = f0` preserves total mass. -/
theorem implicitUpdateMatrix_conserves_mass (hG : ∀ j, G i j = collisionMatrixG (Mvals j))
    {f0 f1 : Fin Nv → ℝ} (hsol : implicitUpdateMatrix dt dv coeff G i *ᵥ f1 = f0) :
    ∑ k : Fin Nv, f1 k = ∑ k : Fin Nv, f0 k := by
  rw [← hsol]; simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  rw [← Finset.sum_mul, sum_col_implicitUpdateMatrix dt dv coeff G Mvals i hG j, one_mul]

/-- Any nowhere-vanishing common Maxwellian `M` is a fixed point of `implicitUpdateMatrix`. -/
theorem implicitUpdateMatrix_mulVec_eq_self (dt dv : ℝ) (coeff : Fin N → Fin N → ℝ)
    (G : Fin N → Fin N → Matrix (Fin Nv) (Fin Nv) ℝ) (M : Fin Nv → ℝ) (i : Fin N)
    (hM : ∀ k, M k ≠ 0) (hG : ∀ j, G i j = collisionMatrixG M) :
    implicitUpdateMatrix dt dv coeff G i *ᵥ M = M := by
  rw [implicitUpdateMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.sum_mulVec]
  have hsum : ∑ j : Fin N, (coeff i j • G i j) *ᵥ M = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [Matrix.smul_mulVec, hG j, collisionMatrixG_mulVec_self hM, smul_zero]
  rw [hsum, smul_zero, add_zero]

/-- Diagonal dominance margin, M-matrix sign structure, and strict column-diagonal dominance
of `implicitUpdateMatrix dt dv coeff G i`. -/
theorem implicitUpdateMatrix_diagDom_estimates (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) (k : Fin Nv) :
    let A := implicitUpdateMatrix dt dv coeff G i
    1 ≤ A k k ∧ (∀ r, r ≠ k → A r k ≤ 0) ∧
      ∑ r ∈ Finset.univ.erase k, |A r k| = A k k - 1 ∧
      ∑ r ∈ Finset.univ.erase k, |A r k| < |A k k| := by
  intro A; have hc : 0 ≤ dt / dv ^ 2 := div_nonneg hdt (sq_pos_of_ne_zero hdv).le
  have hM_nn : ∀ j r, 0 ≤ Mvals j r := fun j r ↦ (hM j r).le
  have hdiag : 1 ≤ A k k := by
    dsimp only [A]; rw [implicitUpdateMatrix_def, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum_nn : 0 ≤ ∑ j : Fin N, (coeff i j • G i j) k k := Finset.sum_nonneg fun j _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, hG j]
      exact mul_nonneg (hcoeff j) (collisionMatrixG_diag_nonneg (hM_nn j) k)
    linarith [mul_nonneg hc hsum_nn]
  have hoff : ∀ r, r ≠ k → A r k ≤ 0 := fun r hrk ↦ by
    dsimp only [A]; rw [implicitUpdateMatrix_def, Matrix.add_apply, Matrix.one_apply_ne hrk,
      zero_add, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos hc (Finset.sum_nonpos fun j _ ↦ ?_)
    rw [Matrix.smul_apply, smul_eq_mul, hG j]
    exact mul_nonpos_of_nonneg_of_nonpos (hcoeff j) (collisionMatrixG_offDiag_nonpos (hM_nn j) hrk)
  have habs_sum : ∑ r ∈ Finset.univ.erase k, |A r k| = A k k - 1 := by
    rw [Finset.sum_congr rfl fun r hr ↦ abs_of_nonpos (hoff r (Finset.mem_erase.mp hr).1),
      Finset.sum_neg_distrib]
    have hcol := sum_col_implicitUpdateMatrix dt dv coeff G Mvals i hG k
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ A r k) (Finset.mem_univ k)] at hcol; linarith
  exact ⟨hdiag, hoff, habs_sum, by rw [habs_sum, abs_of_pos (by linarith)]; linarith⟩

/-- Strict column-diagonal dominance of `implicitUpdateMatrix dt dv coeff G i`. -/
theorem implicitUpdateMatrix_isStrictlyColDiagDominant (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    (implicitUpdateMatrix dt dv coeff G i).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]; intro k; rw [Matrix.offDiagColSum_def]
  simp_rw [Real.norm_eq_abs]
  exact (implicitUpdateMatrix_diagDom_estimates hdt hdv hcoeff hM hG k).2.2.2
/-- Strict row-diagonal dominance of the transpose `(implicitUpdateMatrix dt dv coeff G i)ᵀ`. -/
theorem implicitUpdateMatrix_transpose_isStrictlyRowDiagDominant (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    (implicitUpdateMatrix dt dv coeff G i)ᵀ.IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyColDiagDominant_iff_transpose.mp
    (implicitUpdateMatrix_isStrictlyColDiagDominant hdt hdv hcoeff hM hG)
/-- Injectivity on nonzero vectors of `(implicitUpdateMatrix dt dv coeff G i)ᵀ`. -/
theorem implicitUpdateMatrix_transpose_mulVec_ne_zero (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) (x : Fin Nv → ℝ) (hx : x ≠ 0) :
    (implicitUpdateMatrix dt dv coeff G i)ᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <|
  (implicitUpdateMatrix_transpose_isStrictlyRowDiagDominant hdt hdv hcoeff hM hG).mulVec_injective
    (by rw [h0, Matrix.mulVec_zero])
/-- Invertibility (`IsUnit`) of `(implicitUpdateMatrix dt dv coeff G i)ᵀ`. -/
theorem implicitUpdateMatrix_transpose_isUnit (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    IsUnit (implicitUpdateMatrix dt dv coeff G i)ᵀ :=
  (implicitUpdateMatrix_transpose_isStrictlyRowDiagDominant hdt hdv hcoeff hM hG).isUnit
/-- Invertibility (`IsUnit`) of `implicitUpdateMatrix dt dv coeff G i` via Levy-Desplanques. -/
theorem implicitUpdateMatrix_isUnit (hdt : 0 ≤ dt) (hdv : dv ≠ 0) (hcoeff : ∀ j, 0 ≤ coeff i j)
    (hM : ∀ j k, 0 < Mvals j k) (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    IsUnit (implicitUpdateMatrix dt dv coeff G i) :=
  (implicitUpdateMatrix_isStrictlyColDiagDominant hdt hdv hcoeff hM hG).isUnit
/-- Nonvanishing determinant of `implicitUpdateMatrix dt dv coeff G i`. -/
theorem implicitUpdateMatrix_det_ne_zero (hdt : 0 ≤ dt) (hdv : dv ≠ 0) (hcoeff : ∀ j, 0 ≤ coeff i j)
    (hM : ∀ j k, 0 < Mvals j k) (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    (implicitUpdateMatrix dt dv coeff G i).det ≠ 0 :=
  (implicitUpdateMatrix_isStrictlyColDiagDominant hdt hdv hcoeff hM hG).det_ne_zero
/-- Bijectivity of `mulVec` for `implicitUpdateMatrix dt dv coeff G i`. -/
theorem implicitUpdateMatrix_mulVec_bijective (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) :
    Function.Bijective (implicitUpdateMatrix dt dv coeff G i).mulVec :=
  (implicitUpdateMatrix_isStrictlyColDiagDominant hdt hdv hcoeff hM hG).mulVec_bijective
/-- Unique mass-conserving solution `f1 = A⁻¹ *ᵥ f0` to `A *ᵥ f1 = f0`. -/
theorem implicitUpdateMatrix_existsUnique_sol (hdt : 0 ≤ dt) (hdv : dv ≠ 0)
    (hcoeff : ∀ j, 0 ≤ coeff i j) (hM : ∀ j k, 0 < Mvals j k)
    (hG : ∀ j, G i j = collisionMatrixG (Mvals j)) (f0 : Fin Nv → ℝ) :
    let A := implicitUpdateMatrix dt dv coeff G i
    A *ᵥ (A⁻¹ *ᵥ f0) = f0 ∧ (∀ f1, A *ᵥ f1 = f0 → f1 = A⁻¹ *ᵥ f0) ∧
      ∑ k : Fin Nv, (A⁻¹ *ᵥ f0) k = ∑ k : Fin Nv, f0 k := by
  intro A
  have hdet_unit : IsUnit A.det := (implicitUpdateMatrix_det_ne_zero hdt hdv hcoeff hM hG).isUnit
  have hsol : A *ᵥ (A⁻¹ *ᵥ f0) = f0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet_unit, Matrix.one_mulVec]
  refine ⟨hsol, fun f1 hf1 ↦ ?_, implicitUpdateMatrix_conserves_mass hG hsol⟩
  rw [← hf1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet_unit, Matrix.one_mulVec]
end ImplicitSystem

/-- Nonnegativity of `lam i j * θ_{i,j}` under physical admissibility and positive moments. -/
theorem mixtureCoeff_nonneg {d N : ℕ} {m T : Fin N → ℝ} {u : Fin N → Vel d}
    {lam α β γ : Fin N → Fin N → ℝ} (hm : ∀ k, 0 < m k) (hT : ∀ k, 0 < T k)
    (hlam : ∀ r s, 0 ≤ lam r s) (hadm : IsPhysicallyAdmissibleParams α β γ) (i j : Fin N) :
    0 ≤ lam i j * mixtureTheta (m i) (mixtureTemperature d β γ u T i j) := by
  obtain ⟨_, ⟨hβ0, hβ1⟩, hγ0⟩ := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm i j
  have hTij : 0 ≤ mixtureTemperature d β γ u T i j := by
    rw [mixtureTemperature_def]
    have h1 : 0 ≤ β i j * T i := mul_nonneg hβ0 (hT i).le
    have h2 : 0 ≤ (1 - β i j) * T j := mul_nonneg (sub_nonneg.mpr hβ1) (hT j).le
    have h3 : 0 ≤ (1 / (d : ℝ)) * γ i j * ‖u i - u j‖ ^ 2 := by positivity
    linarith
  rw [mixtureTheta_def]; exact mul_nonneg (hlam i j) (div_nonneg hTij (hm i).le)

/-- Concrete two-species 1D Coulomb plasma witness confirming joint satisfiability of GST
conservation, zero column sums and equilibrium kernel of `collisionMatrixG`, and strict
column-diagonal dominance and invertibility of `implicitUpdateMatrix` on `[-4, 4]`. -/
theorem exists_implicitNumerics_coulomb_witness :
    ∃ (m n T0 : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) (α β : Fin 2 → Fin 2 → ℝ)
      (coeff : Fin 2 → Fin 2 → ℝ) (Mvals : Fin 2 → Fin 4 → ℝ),
      (∀ i j, 0 ≤ coeff i j) ∧ (∀ j k, 0 < Mvals j k) ∧
      (let A := implicitUpdateMatrix (0.2 : ℝ) (cellSize 4 4) coeff
        (fun _ j ↦ collisionMatrixG (Mvals j)) 0;
        IsUnit A ∧ A.det ≠ 0 ∧ A.IsStrictlyColDiagDominant ∧
          (∀ j k, ∑ r : Fin 4, collisionMatrixG (Mvals j) r k = 0) ∧
          (∀ j, collisionMatrixG (Mvals j) *ᵥ Mvals j = 0) ∧
          (∀ (u0 u1 : Fin 2 → Vel 1) (T1 : Fin 2 → ℝ),
            IsGSTIterStep 1 2 (0.2 : ℝ) m n lam u0 u1 T0 T1 α β →
            ∑ i : Fin 2, (m i * n i) • u1 i = ∑ i : Fin 2, (m i * n i) • u0 i)) := by
  let m : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else 1; let n : Fin 2 → ℝ := fun _ ↦ 1
  let T0 : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else 1
  let xi := coulombXi 1 (fun _ _ ↦ 1) (fun _ ↦ 1) m n T0
  let lam := proposedCollisionFreq n (massThresholdMu m) xi
  let α := matchedAlpha m n xi lam; let β := matchedBeta n xi lam
  let γ := matchedGamma m n xi lam α
  let u : Fin 2 → Vel 1 := fun i ↦ EuclideanSpace.single 0 (if i.val = 0 then 0.5 else -0.25)
  let coeff : Fin 2 → Fin 2 → ℝ := fun i j ↦
    lam i j * mixtureTheta (m i) (mixtureTemperature 1 β γ u T0 i j)
  let Mvals : Fin 2 → Fin 4 → ℝ := fun j k ↦
    discreteMaxwellian1D (n 0) (if j.val = 0 then 0.5 else 0.25)
      (mixtureTheta (m 0) (mixtureTemperature 1 β γ u T0 0 j)) 4 4 k
  have hm : ∀ i, 0 < m i := fun i ↦ by dsimp [m]; split_ifs <;> norm_num
  have hn : ∀ i, 0 < n i := fun _ ↦ zero_lt_one
  have hT : ∀ i, 0 < T0 i := fun i ↦ by dsimp [T0]; split_ifs <;> norm_num
  rcases coulombXi_proposedCollisionFreq_matching (N := 2) (logLambda := fun _ _ ↦ 1)
      (kappa := massThresholdMu m) one_ne_zero (fun _ _ ↦ rfl) (fun _ _ ↦ one_ne_zero)
      (fun _ ↦ one_ne_zero) hm hn hT (fun _ _ ↦ le_rfl) with ⟨hpos, hadm, _, hsym, _⟩
  have hcoeff : ∀ i j, 0 ≤ coeff i j := fun i j ↦
    mixtureCoeff_nonneg hm hT (fun r s ↦ (hpos r s).2.le) hadm i j
  have hθ_pos : ∀ j, 0 < mixtureTheta (m 0) (mixtureTemperature 1 β γ u T0 0 j) := fun j ↦ by
    obtain ⟨_, ⟨hβ0, hβ1⟩, _⟩ := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm 0 j
    have hTij : 0 < mixtureTemperature 1 β γ u T0 0 j := by
      rw [mixtureTemperature_def]; simp only [Nat.cast_one]
      have h2 : 0 ≤ (1 - β 0 j) * T0 j := mul_nonneg (sub_nonneg.mpr hβ1) (hT j).le
      have h3 : 0 ≤ (1 / (1 : ℝ)) * γ 0 j * ‖u 0 - u j‖ ^ 2 := by positivity
      have hpos_sum : 0 < β 0 j * T0 0 + (1 - β 0 j) * T0 j := by
        by_cases hβz : β 0 j = 0
        · rw [hβz, zero_mul, zero_add, sub_zero, one_mul]; exact hT j
        · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hβ0 (Ne.symm hβz)) (hT 0)) h2
      linarith
    rw [mixtureTheta_def]; exact div_pos hTij (hm 0)
  have hM : ∀ j k, 0 < Mvals j k := fun j k ↦ discreteMaxwellian1D_pos (hn 0) (hθ_pos j) _ 4 k
  have hdv : cellSize 4 4 ≠ 0 := by rw [cellSize_def]; norm_num
  have hdt : (0 : ℝ) ≤ 0.2 := by norm_num
  refine ⟨m, n, T0, lam, α, β, coeff, Mvals, hcoeff, hM,
    implicitUpdateMatrix_isUnit hdt hdv (hcoeff 0) hM (fun _ ↦ rfl),
    implicitUpdateMatrix_det_ne_zero hdt hdv (hcoeff 0) hM (fun _ ↦ rfl),
    implicitUpdateMatrix_isStrictlyColDiagDominant hdt hdv (hcoeff 0) hM (fun _ ↦ rfl),
    fun j k ↦ sum_col_collisionMatrixG (Mvals j) k,
    fun j ↦ collisionMatrixG_mulVec_self (fun k ↦ (hM j k).ne'), fun u0 u1 T1 hgst ↦ ?_⟩
  exact (gstIterStep_conserves_momentum_and_energy (by norm_num) hgst
    (fun i j ↦ hsym.delta_symm i j) (fun i j ↦ hsym.beta_symm i j)).1
end VelocityDiscretization
end Papers.arxiv_2404_11775
