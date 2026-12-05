module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_03147.Quadrature2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Spatially Varying Discrete-Ordinate Transport and Diffusion Limits in 1D and 2D

Formalizes spatially varying 1D and 2D discrete-ordinate radiative transport equations, inflow
boundary conditions, stationary diffusion-limit PDEs, directional second moments of the 2D $S_N$
quadrature rule, formal Hilbert asymptotic expansions, and non-constant exponential diffusion
solutions from Section 2.1 and Appendix A.1–A.2 of `arXiv:2401.03147v1` (`main.tex`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03147.sn2D_moment_c_sq`, `sn2D_moment_s_sq`, `snBalanced2D_moment_c_sq`,
  `snBalanced2D_moment_s_sq`: directional second moments `1 / 3` for `sn2D` and `snBalanced2D`.
- `Papers.arxiv_2401_03147.transportResidual1D`, `SolvesDiscreteOrdinate1D`, `InflowBoundary1D`,
  `SolvesDiffusion1D`, `fickianCorr1D`, `hilbertAnsatz1D`, `orderEpsCoeff1D`,
  `hilbert1D_diffusion_iff`, `hilbert1D_solvesDiffusion1D_iff`,
  `gaussLegendre1D_hilbert_diffusion_iff`, `gaussLegendre1D_truncated_scaled_residual_le`.
- `Papers.arxiv_2401_03147.transportResidual2D`, `SolvesDiscreteOrdinate2D`, `SolvesDiffusion2D`,
  `fickianCorr2D`, `hilbertAnsatz2D`, `orderEpsCoeff2D`, `hilbert2D_diffusion_iff`,
  `hilbert2D_solvesDiffusion2D_iff`, `sn2D_fickianCorr2D_order_one_balance`,
  `sn2D_hilbert_diffusion_iff`.
- `Papers.arxiv_2401_03147.expDiffusionSol1D`, `expDiffusionSol1D_solvesDiffusion1D`,
  `expDiffusionSol2D`, `expDiffusionSol2D_solvesDiffusion2D`, `printed2DEqResidual`,
  `errata_2deq_missing_eps_hilbert`, `continuumAvg2D`, `continuum2DEqResidual`,
  `printedContinuum2DEqResidual`, `printedContinuum2DEqResidual_sub_continuum2DEqResidual`,
  `errata_2deq_continuum_missing_eps_hilbert`.

## Source correspondence

- Section 2.1: `transportResidual1D`, `SolvesDiscreteOrdinate1D`,
  `InflowBoundary1D`, `SolvesDiffusion1D`, `continuumAvg2D`, `continuum2DEqResidual`,
  `transportResidual2D`, `SolvesDiscreteOrdinate2D`, `SolvesDiffusion2D`.
- Appendix A.1 (`\label{cons1}`, `main.tex:1804–1806`): `fickianCorr1D`,
  `hilbert1D_diffusion_iff`, `gaussLegendre1D_hilbert_diffusion_iff`,
  `gaussLegendre1D_truncated_scaled_residual_le`.
- Appendix A.2 (`main.tex:1827–1838`): `sn2D_moment_c_sq`, `sn2D_moment_s_sq`, `fickianCorr2D`,
  `hilbert2D_diffusion_iff`, `sn2D_hilbert_diffusion_iff`.

## Formalization Notes

- Section 2.1 (`main.tex:255`, `\eqref{2deq}`, `arXiv:2401.03147v1`): the displayed 2D continuum
  transport equation writes `σ_S / ε + σ_a`, omitting the factor `ε` multiplying `σ_a` present in
  `\eqref{3deq}` (`223`), `\eqref{1deq}` (`236`), and `\eqref{eqad2}` (`270`).
  `errata_2deq_missing_eps_hilbert` and `errata_2deq_continuum_missing_eps_hilbert` witness the
  resulting `O(1)` absorption discrepancy on `expDiffusionSol2D` (`σ_S = 1, σ_a = 2/3`) in both
  the discrete-ordinate (`sn2D`) and continuum spherical-integral (`continuumAvg2D`)
  formulations. (Quadrature normalization discrepancies in Appendix A.1–A.2 are witnessed in
  `Quadrature1D.lean` and `Quadrature2D.lean`.)
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators
open Real Finset

/-! ### 1. Directional Second Moments of the 2D $S_N$ Quadrature Rule -/

private lemma four_quadrant_cos_sq_eq_sin_sq (a r θ : ℝ) :
    ∑ q : Fin 4, a * (r * Real.cos (θ + (q.val : ℝ) * (π / 2))) ^ 2 =
      ∑ q : Fin 4, a * (r * Real.sin (θ + (q.val : ℝ) * (π / 2))) ^ 2 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h2 : θ + ((2 : Fin 4).val : ℝ) * (π / 2) = θ + π := by norm_num; ring
  have h3 : θ + ((3 : Fin 4).val : ℝ) * (π / 2) = (θ + π) + π / 2 := by norm_num; ring
  rw [h2, h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_add_pi, Real.sin_add_pi]; ring

private lemma sn2D_moment_c_sq_eq_s_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).c k ^ 2 =
      ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).s k ^ 2 := by
  let e : Fin 4 × Fin (N * (N + 1) / 2) ≃ Fin (2 * N * (N + 1)) :=
    (quad4Equiv (N * (N + 1) / 2)).trans
      (Fin.castOrderIso (four_mul_half_mul_succ N).symm).toEquiv
  have he (qj : Fin 4 × Fin (N * (N + 1) / 2)) :
      (quad4Equiv (N * (N + 1) / 2)).symm ((e qj).cast (four_mul_half_mul_succ N)) = qj := by
    have hcast : (e qj).cast (four_mul_half_mul_succ N) = quad4Equiv (N * (N + 1) / 2) qj := by
      ext; rfl
    rw [hcast, (quad4Equiv (N * (N + 1) / 2)).symm_apply_apply]
  have hc_sum : ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).c k ^ 2 =
      ∑ qj : Fin 4 × Fin (N * (N + 1) / 2), snQuadWeight hN ((snTriEquiv N).symm qj.2).1 *
        (Real.sqrt (1 - snZeta hN ((snTriEquiv N).symm qj.2).1 ^ 2) *
          Real.cos (snTheta ((snTriEquiv N).symm qj.2).1 ((snTriEquiv N).symm qj.2).2 +
            (qj.1.val : ℝ) * (π / 2))) ^ 2 :=
    (Fintype.sum_equiv e _ _ fun qj ↦ by simp only [sn2D_omega, sn2D_c]; rw [he qj]).symm
  have hs_sum : ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).s k ^ 2 =
      ∑ qj : Fin 4 × Fin (N * (N + 1) / 2), snQuadWeight hN ((snTriEquiv N).symm qj.2).1 *
        (Real.sqrt (1 - snZeta hN ((snTriEquiv N).symm qj.2).1 ^ 2) *
          Real.sin (snTheta ((snTriEquiv N).symm qj.2).1 ((snTriEquiv N).symm qj.2).2 +
            (qj.1.val : ℝ) * (π / 2))) ^ 2 :=
    (Fintype.sum_equiv e _ _ fun qj ↦ by simp only [sn2D_omega, sn2D_s]; rw [he qj]).symm
  rw [hc_sum, hs_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let p := (snTriEquiv N).symm j
  exact four_quadrant_cos_sq_eq_sin_sq (snQuadWeight hN p.1)
    (Real.sqrt (1 - snZeta hN p.1 ^ 2)) (snTheta p.1 p.2)

/-- Horizontal directional second moment `∑ k, ω_k c_k^2 = 1 / 3` for `sn2D hN` (`1 ≤ N`). -/
theorem sn2D_moment_c_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).c k ^ 2 = 1 / 3 := by
  have hsum := sn2D_second_moment hN
  simp_rw [mul_add] at hsum; rw [Finset.sum_add_distrib] at hsum
  linarith [sn2D_moment_c_sq_eq_s_sq hN]

/-- Vertical directional second moment `∑ k, ω_k s_k^2 = 1 / 3` for `sn2D hN` (`1 ≤ N`). -/
theorem sn2D_moment_s_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).s k ^ 2 = 1 / 3 :=
  (sn2D_moment_c_sq_eq_s_sq hN).symm.trans (sn2D_moment_c_sq hN)

/-- Horizontal directional second moment `∑ k, ω_k c_k^2 = 1 / 3` for `snBalanced2D hN`. -/
theorem snBalanced2D_moment_c_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))), (snBalanced2D hN).omega k * (snBalanced2D hN).c k ^ 2 =
      1 / 3 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_c]
  exact (Fintype.sum_equiv (Fin.castOrderIso (mul_assoc 2 N (N + 1)).symm).toEquiv _ _
    fun _ ↦ rfl).trans (sn2D_moment_c_sq hN)

/-- Vertical directional second moment `∑ k, ω_k s_k^2 = 1 / 3` for `snBalanced2D hN`. -/
theorem snBalanced2D_moment_s_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))), (snBalanced2D hN).omega k * (snBalanced2D hN).s k ^ 2 =
      1 / 3 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_s]
  exact (Fintype.sum_equiv (Fin.castOrderIso (mul_assoc 2 N (N + 1)).symm).toEquiv _ _
    fun _ ↦ rfl).trans (sn2D_moment_s_sq hN)

/-! ### 2. Spatially Varying 1D Discrete-Ordinate Transport and 1D Diffusion Limit -/

section Defs1D

variable {M : ℕ} (Q : Quad1D M) (sigmaS : ℝ → ℝ)

/-- First-order 1D Fickian Hilbert correction `ψ₁(x, μ_m) = -(μ_m / σ_S(x)) ∂_x φ(x)`. -/
noncomputable def fickianCorr1D (dphi : ℝ → ℝ) (x : ℝ) (m : Fin (2 * M)) : ℝ :=
  -(Q.mu m / sigmaS x) * dphi x

/-- Unfolding formula for `fickianCorr1D`. -/
theorem fickianCorr1D_def (dphi : ℝ → ℝ) (x : ℝ) (m : Fin (2 * M)) :
    fickianCorr1D Q sigmaS dphi x m = -(Q.mu m / sigmaS x) * dphi x := rfl

/-- Second-order 1D Hilbert ansatz `φ(x) + ε ψ₁(x, μ_m) + ε² ψ₂(x, μ_m)` with Fickian `ψ₁`. -/
noncomputable def hilbertAnsatz1D (phi dphi : ℝ → ℝ) (psi2 : ℝ → Fin (2 * M) → ℝ) (eps x : ℝ)
    (m : Fin (2 * M)) : ℝ :=
  phi x + eps * fickianCorr1D Q sigmaS dphi x m + eps ^ 2 * psi2 x m

/-- Unfolding formula for `hilbertAnsatz1D`. -/
theorem hilbertAnsatz1D_def (phi dphi : ℝ → ℝ) (psi2 : ℝ → Fin (2 * M) → ℝ) (eps x : ℝ)
    (m : Fin (2 * M)) : hilbertAnsatz1D Q sigmaS phi dphi psi2 eps x m =
      phi x + eps * fickianCorr1D Q sigmaS dphi x m + eps ^ 2 * psi2 x m := rfl

variable (sigmaA : ℝ → ℝ)

/-- Pointwise residual of the 1D discrete-ordinate radiative transport equation. -/
noncomputable def transportResidual1D (eps : ℝ) (psi dpsi : ℝ → Fin (2 * M) → ℝ) (x : ℝ)
    (m : Fin (2 * M)) : ℝ :=
  Q.mu m * dpsi x m + (sigmaS x / eps + eps * sigmaA x) * psi x m -
    (sigmaS x / eps) * ∑ k : Fin (2 * M), Q.omega k * psi x k

/-- Unfolding formula for `transportResidual1D`. -/
theorem transportResidual1D_def (eps : ℝ) (psi dpsi : ℝ → Fin (2 * M) → ℝ) (x : ℝ)
    (m : Fin (2 * M)) : transportResidual1D Q sigmaS sigmaA eps psi dpsi x m =
      Q.mu m * dpsi x m + (sigmaS x / eps + eps * sigmaA x) * psi x m -
        (sigmaS x / eps) * ∑ k : Fin (2 * M), Q.omega k * psi x k := rfl

@[simp, grind =]
theorem transportResidual1D_zero (eps x : ℝ) (m : Fin (2 * M)) :
    transportResidual1D Q sigmaS sigmaA eps 0 0 x m = 0 := by simp [transportResidual1D]

/-- Satisfaction of the spatially varying 1D discrete-ordinate transport equation on `U : Set ℝ`. -/
def SolvesDiscreteOrdinate1D (eps : ℝ → ℝ) (psi : ℝ → Fin (2 * M) → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, 0 < eps x) ∧ ∃ dpsi : ℝ → Fin (2 * M) → ℝ,
    (∀ x ∈ U, ∀ m, HasDerivAt (fun t ↦ psi t m) (dpsi x m) x) ∧
    (∀ x ∈ U, ∀ m, transportResidual1D Q sigmaS sigmaA (eps x) psi dpsi x m = 0)

@[simp, grind =]
theorem solvesDiscreteOrdinate1D_iff (eps : ℝ → ℝ) (psi : ℝ → Fin (2 * M) → ℝ) (U : Set ℝ) :
    SolvesDiscreteOrdinate1D Q sigmaS sigmaA eps psi U ↔
      (∀ x ∈ U, 0 < eps x) ∧ ∃ dpsi : ℝ → Fin (2 * M) → ℝ,
        (∀ x ∈ U, ∀ m, HasDerivAt (fun t ↦ psi t m) (dpsi x m) x) ∧
        (∀ x ∈ U, ∀ m, transportResidual1D Q sigmaS sigmaA (eps x) psi dpsi x m = 0) := Iff.rfl

/-- Directional `O(ε)` coefficient `μ_m ∂_x ψ₁ + σ_a φ + σ_S (ψ₂ - ∑_k ω_k ψ₂)` in 1D. -/
noncomputable def orderEpsCoeff1D (phi : ℝ → ℝ) (dfick psi2 : ℝ → Fin (2 * M) → ℝ) (x : ℝ)
    (m : Fin (2 * M)) : ℝ :=
  Q.mu m * dfick x m + sigmaA x * phi x +
    sigmaS x * (psi2 x m - ∑ k : Fin (2 * M), Q.omega k * psi2 x k)

/-- Unfolding formula for `orderEpsCoeff1D`. -/
theorem orderEpsCoeff1D_def (phi : ℝ → ℝ) (dfick psi2 : ℝ → Fin (2 * M) → ℝ) (x : ℝ)
    (m : Fin (2 * M)) : orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m =
      Q.mu m * dfick x m + sigmaA x * phi x +
        sigmaS x * (psi2 x m - ∑ k : Fin (2 * M), Q.omega k * psi2 x k) := rfl

end Defs1D

/-- Inflow boundary conditions on `[xL, xR]` (`xL < xR`) for `μ_m > 0` at `xL` and `μ_m < 0` at
`xR`. -/
def InflowBoundary1D {M : ℕ} (Q : Quad1D M) (xL xR : ℝ) (psiL psiR : Fin (2 * M) → ℝ)
    (psi : ℝ → Fin (2 * M) → ℝ) : Prop :=
  xL < xR ∧ (∀ m, 0 < Q.mu m → psi xL m = psiL m) ∧ (∀ m, Q.mu m < 0 → psi xR m = psiR m)

@[simp, grind =]
theorem inflowBoundary1D_iff {M : ℕ} (Q : Quad1D M) (xL xR : ℝ) (psiL psiR : Fin (2 * M) → ℝ)
    (psi : ℝ → Fin (2 * M) → ℝ) : InflowBoundary1D Q xL xR psiL psiR psi ↔
      xL < xR ∧ (∀ m, 0 < Q.mu m → psi xL m = psiL m) ∧
        (∀ m, Q.mu m < 0 → psi xR m = psiR m) := Iff.rfl

/-- Equivalence between `InflowBoundary1D` and half-range matching on `posIdx` and `negIdx`. -/
theorem inflowBoundary1D_iff_halfIdx {M : ℕ} (Q : Quad1D M) (xL xR : ℝ)
    (psiL psiR : Fin (2 * M) → ℝ) (psi : ℝ → Fin (2 * M) → ℝ) :
    InflowBoundary1D Q xL xR psiL psiR psi ↔
      xL < xR ∧ (∀ i : Fin M, psi xL (Quad1D.posIdx i) = psiL (Quad1D.posIdx i)) ∧
        (∀ i : Fin M, psi xR (Quad1D.negIdx i) = psiR (Quad1D.negIdx i)) := by
  refine ⟨fun ⟨hx, hL, hR⟩ ↦ ⟨hx, fun i ↦ hL _ (Q.mu_posIdx_pos i),
    fun i ↦ hR _ (Q.mu_negIdx_neg i)⟩, fun ⟨hx, hL, hR⟩ ↦ ⟨hx, fun m hm ↦ ?_, fun m hm ↦ ?_⟩⟩
  · rw [← Quad1D.posIdx_of_not_lt fun hlt ↦ (not_lt_of_gt hm) (Q.mu_sign m hlt)]; exact hL _
  · by_cases hlt : m.val < M
    · rw [← Quad1D.negIdx_of_lt hlt]; exact hR _
    · rw [← Quad1D.posIdx_of_not_lt hlt] at hm; exact absurd hm (not_lt_of_gt (Q.mu_posIdx_pos _))

/-- Satisfaction of the 1D stationary diffusion limit `-∂_x (∂_x φ / (3 σ_S)) + σ_a φ = 0`. -/
def SolvesDiffusion1D (sigmaS sigmaA phi : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, 0 < sigmaS x) ∧ ∃ dphi fluxDeriv : ℝ → ℝ,
    (∀ x ∈ U, HasDerivAt phi (dphi x) x) ∧
    (∀ x ∈ U, HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxDeriv x) x) ∧
    (∀ x ∈ U, -fluxDeriv x + sigmaA x * phi x = 0)

@[simp, grind =]
theorem solvesDiffusion1D_iff (sigmaS sigmaA phi : ℝ → ℝ) (U : Set ℝ) :
    SolvesDiffusion1D sigmaS sigmaA phi U ↔
      (∀ x ∈ U, 0 < sigmaS x) ∧ ∃ dphi fluxDeriv : ℝ → ℝ,
        (∀ x ∈ U, HasDerivAt phi (dphi x) x) ∧
        (∀ x ∈ U, HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxDeriv x) x) ∧
        (∀ x ∈ U, -fluxDeriv x + sigmaA x * phi x = 0) := Iff.rfl

/-- Unit weight normalization `∑_k ω_k = 1` implies an isotropic leading term `φ(x)` annihilates
the `O(1 / ε)` discrete-ordinate scattering operator. -/
theorem isotropic_scat_zero_1D {M : ℕ} {Q : Quad1D M} (hω0 : ∑ k : Fin (2 * M), Q.omega k = 1)
    (sigmaS : ℝ → ℝ) (eps : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    (sigmaS x / eps) * phi x - (sigmaS x / eps) * ∑ k : Fin (2 * M), Q.omega k * phi x = 0 := by
  rw [← Finset.sum_mul, hω0, one_mul, sub_self]

/-- Vanishing first moment `∑_k ω_k μ_k = 0` implies `fickianCorr1D` has zero angular average and
annihilates the `O(1)` discrete-ordinate transport balance when `σ_S(x) ≠ 0`. -/
theorem fickianCorr1D_order_one_balance {M : ℕ} {Q : Quad1D M}
    (hω1 : ∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0) {sigmaS : ℝ → ℝ} (dphi : ℝ → ℝ) {x : ℝ}
    (hσ : sigmaS x ≠ 0) (m : Fin (2 * M)) :
    (∑ k : Fin (2 * M), Q.omega k * fickianCorr1D Q sigmaS dphi x k = 0) ∧
      Q.mu m * dphi x + sigmaS x * (fickianCorr1D Q sigmaS dphi x m -
        ∑ k : Fin (2 * M), Q.omega k * fickianCorr1D Q sigmaS dphi x k) = 0 := by
  have havg : ∑ k : Fin (2 * M), Q.omega k * fickianCorr1D Q sigmaS dphi x k = 0 := by
    have hterm (k : Fin (2 * M)) : Q.omega k * fickianCorr1D Q sigmaS dphi x k =
        -(dphi x / sigmaS x) * (Q.omega k * Q.mu k) := by rw [fickianCorr1D_def]; ring
    simp_rw [hterm, ← Finset.mul_sum, hω1, mul_zero]
  refine ⟨havg, ?_⟩; rw [havg, sub_zero, fickianCorr1D_def]; field_simp [hσ]; ring

/-- Spatial derivative of `fickianCorr1D` via `∂_x (∂_x φ / (3 σ_S))`. -/
theorem hasDerivAt_fickianCorr1D {M : ℕ} (Q : Quad1D M) {sigmaS dphi : ℝ → ℝ} {fluxDeriv x : ℝ}
    (hflux : HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) fluxDeriv x) (m : Fin (2 * M)) :
    HasDerivAt (fun t ↦ fickianCorr1D Q sigmaS dphi t m) ((-3 * Q.mu m) * fluxDeriv) x := by
  rw [show (fun t ↦ fickianCorr1D Q sigmaS dphi t m) =
      fun t ↦ (-3 * Q.mu m) * (dphi t / (3 * sigmaS t)) by
    funext t; rw [fickianCorr1D_def, div_mul_eq_div_div]; ring]
  exact hflux.const_mul (-3 * Q.mu m)

/-- Exact asymptotic expansion of `transportResidual1D` on `hilbertAnsatz1D`, cancelling the
`O(1 / ε)` and `O(1)` balances and isolating the `O(ε)` and `O(ε²)` terms. -/
theorem transportResidual1D_hilbertAnsatz1D {M : ℕ} {Q : Quad1D M}
    (hω0 : ∑ k : Fin (2 * M), Q.omega k = 1) (hω1 : ∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0)
    {sigmaS : ℝ → ℝ} (sigmaA phi dphi : ℝ → ℝ) (dfick psi2 dpsi2 : ℝ → Fin (2 * M) → ℝ)
    {eps x : ℝ} (hσ : sigmaS x ≠ 0) (hε : eps ≠ 0) (m : Fin (2 * M)) :
    transportResidual1D Q sigmaS sigmaA eps (hilbertAnsatz1D Q sigmaS phi dphi psi2 eps)
        (fun t k ↦ dphi t + eps * dfick t k + eps ^ 2 * dpsi2 t k) x m =
      eps * orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m +
        eps ^ 2 * (Q.mu m * dpsi2 x m + sigmaA x * fickianCorr1D Q sigmaS dphi x m +
          eps * (sigmaA x * psi2 x m)) := by
  obtain ⟨havg1, hbal1⟩ := fickianCorr1D_order_one_balance hω1 dphi hσ m
  rw [transportResidual1D_def, orderEpsCoeff1D_def]; simp only [hilbertAnsatz1D_def]
  have hsum : ∑ k : Fin (2 * M),
      Q.omega k * (phi x + eps * fickianCorr1D Q sigmaS dphi x k + eps ^ 2 * psi2 x k) =
      phi x + eps ^ 2 * ∑ k : Fin (2 * M), Q.omega k * psi2 x k := by
    simp only [mul_add, mul_left_comm (Q.omega _) eps, mul_left_comm (Q.omega _) (eps ^ 2),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hω0, havg1]; ring
  rw [hsum]
  have hfick : sigmaS x * fickianCorr1D Q sigmaS dphi x m = -(Q.mu m * dphi x) := by
    rw [havg1, sub_zero] at hbal1; linarith
  field_simp [hε]; linear_combination eps * hfick

private lemma orderEpsCoeff1D_avg_eq {M : ℕ} {Q : Quad1D M} (hω0 : ∑ k : Fin (2 * M), Q.omega k = 1)
    (hω2 : ∑ k : Fin (2 * M), Q.omega k * Q.mu k ^ 2 = 1 / 3)
    {sigmaS sigmaA phi dphi fluxDeriv : ℝ → ℝ} {dfick psi2 : ℝ → Fin (2 * M) → ℝ} {x : ℝ}
    (hflux : HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxDeriv x) x)
    (hfick : ∀ m, HasDerivAt (fun t ↦ fickianCorr1D Q sigmaS dphi t m) (dfick x m) x) :
    ∑ m : Fin (2 * M), Q.omega m * orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m =
      -fluxDeriv x + sigmaA x * phi x := by
  have hterm (m : Fin (2 * M)) :
      Q.omega m * orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m =
        (-3 * fluxDeriv x) * (Q.omega m * Q.mu m ^ 2) + Q.omega m * (sigmaA x * phi x) +
          sigmaS x * (Q.omega m * psi2 x m) -
          (sigmaS x * ∑ k : Fin (2 * M), Q.omega k * psi2 x k) * Q.omega m := by
    rw [orderEpsCoeff1D_def, (hfick m).unique (hasDerivAt_fickianCorr1D Q hflux m)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hω2, hω0]; ring

/-- **1D Hilbert expansion theorem**: under `∑ ω_k = 1` and `∑ ω_k μ_k² = 1 / 3`, the angularly
averaged `O(ε)` residual vanishes on `U` iff `-fluxDeriv x + σ_a(x) φ(x) = 0` on `U`. -/
theorem hilbert1D_diffusion_iff {M : ℕ} {Q : Quad1D M}
    (hω0 : ∑ k : Fin (2 * M), Q.omega k = 1)
    (hω2 : ∑ k : Fin (2 * M), Q.omega k * Q.mu k ^ 2 = 1 / 3)
    {sigmaS sigmaA phi dphi fluxDeriv : ℝ → ℝ} {dfick psi2 : ℝ → Fin (2 * M) → ℝ} {U : Set ℝ}
    (hflux : ∀ x ∈ U, HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxDeriv x) x)
    (hfick : ∀ x ∈ U, ∀ m, HasDerivAt (fun t ↦ fickianCorr1D Q sigmaS dphi t m) (dfick x m) x) :
    (∀ x ∈ U,
      ∑ m : Fin (2 * M), Q.omega m * orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m = 0) ↔
      (∀ x ∈ U, -fluxDeriv x + sigmaA x * phi x = 0) :=
  ⟨fun h x hx ↦ orderEpsCoeff1D_avg_eq hω0 hω2 (hflux x hx) (hfick x hx) ▸ h x hx,
   fun h x hx ↦ (orderEpsCoeff1D_avg_eq hω0 hω2 (hflux x hx) (hfick x hx)).trans (h x hx)⟩

/-- Equivalence between vanishing of the `O(ε)` angular average and `SolvesDiffusion1D` on any open
domain `U : Set ℝ`. -/
theorem hilbert1D_solvesDiffusion1D_iff {M : ℕ} {Q : Quad1D M}
    (hω0 : ∑ k : Fin (2 * M), Q.omega k = 1)
    (hω2 : ∑ k : Fin (2 * M), Q.omega k * Q.mu k ^ 2 = 1 / 3)
    {sigmaS sigmaA phi dphi : ℝ → ℝ} {dfick psi2 : ℝ → Fin (2 * M) → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hσ : ∀ x ∈ U, 0 < sigmaS x) (hphi : ∀ x ∈ U, HasDerivAt phi (dphi x) x)
    (hfick : ∀ x ∈ U, ∀ m, HasDerivAt (fun t ↦ fickianCorr1D Q sigmaS dphi t m) (dfick x m) x) :
    (∀ x ∈ U,
      ∑ m : Fin (2 * M), Q.omega m * orderEpsCoeff1D Q sigmaS sigmaA phi dfick psi2 x m = 0) ↔
      SolvesDiffusion1D sigmaS sigmaA phi U := by
  let fluxD : ℝ → ℝ := fun x ↦ ∑ m : Fin (2 * M), Q.omega m * (-Q.mu m * dfick x m)
  have hfluxD : ∀ x ∈ U, HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxD x) x := fun x hx ↦ by
    have hfun : (fun t ↦ dphi t / (3 * sigmaS t)) =
        fun t ↦ ∑ m : Fin (2 * M), Q.omega m * (-Q.mu m * fickianCorr1D Q sigmaS dphi t m) := by
      funext t
      have hterm (m : Fin (2 * M)) : Q.omega m * (-Q.mu m * fickianCorr1D Q sigmaS dphi t m) =
          (Q.omega m * Q.mu m ^ 2) * (dphi t / sigmaS t) := by rw [fickianCorr1D_def]; ring
      simp_rw [hterm, ← Finset.sum_mul, hω2, div_mul_eq_div_div]; ring
    exact hfun ▸ HasDerivAt.fun_sum fun m _ ↦
      ((hfick x hx m).const_mul (-Q.mu m)).const_mul (Q.omega m)
  refine ⟨fun havg ↦ ⟨hσ, dphi, fluxD, hphi, hfluxD, fun x hx ↦
    orderEpsCoeff1D_avg_eq hω0 hω2 (hfluxD x hx) (hfick x hx) ▸ havg x hx⟩, ?_⟩
  rintro ⟨_, dphi', fluxDeriv', hphi', hflux', hdiff⟩ x hx
  have hev : (fun t ↦ dphi t / (3 * sigmaS t)) =ᶠ[nhds x] fun t ↦ dphi' t / (3 * sigmaS t) := by
    filter_upwards [hU.mem_nhds hx] with t ht; rw [(hphi t ht).unique (hphi' t ht)]
  exact (orderEpsCoeff1D_avg_eq hω0 hω2 ((hflux' x hx).congr_of_eventuallyEq hev)
    (hfick x hx)).trans (hdiff x hx)

/-- Unconditional specialization of the 1D Hilbert diffusion characterization to
`gaussLegendre1D hM`. -/
theorem gaussLegendre1D_hilbert_diffusion_iff {M : ℕ} (hM : 1 ≤ M)
    {sigmaS sigmaA phi dphi fluxDeriv : ℝ → ℝ} {dfick psi2 : ℝ → Fin (2 * M) → ℝ} {U : Set ℝ}
    (hflux : ∀ x ∈ U, HasDerivAt (fun t ↦ dphi t / (3 * sigmaS t)) (fluxDeriv x) x)
    (hfick : ∀ x ∈ U, ∀ m,
      HasDerivAt (fun t ↦ fickianCorr1D (gaussLegendre1D hM) sigmaS dphi t m) (dfick x m) x) :
    (∀ x ∈ U, ∑ m : Fin (2 * M), (gaussLegendre1D hM).omega m *
      orderEpsCoeff1D (gaussLegendre1D hM) sigmaS sigmaA phi dfick psi2 x m = 0) ↔
      (∀ x ∈ U, -fluxDeriv x + sigmaA x * phi x = 0) :=
  hilbert1D_diffusion_iff (gaussLegendre1D_sum_weights hM)
    (gaussLegendre1D_second_moment hM) hflux hfick

/-- Uniform `O(ε²)` collision-scaled residual bound on `U` for the truncated expansion
`φ(x) + ε fickianCorr1D` on `gaussLegendre1D hM`. -/
theorem gaussLegendre1D_truncated_scaled_residual_le {M : ℕ} (hM : 1 ≤ M)
    {sigmaS sigmaA phi dphi : ℝ → ℝ} {dfick : ℝ → Fin (2 * M) → ℝ} {U : Set ℝ} {B : ℝ}
    (hσ : ∀ x ∈ U, 0 < sigmaS x)
    (hB : ∀ x ∈ U, ∀ m, |orderEpsCoeff1D (gaussLegendre1D hM) sigmaS sigmaA phi dfick 0 x m| +
      |sigmaA x * fickianCorr1D (gaussLegendre1D hM) sigmaS dphi x m| ≤ B)
    {eps : ℝ} (hε0 : 0 < eps) (hε1 : eps ≤ 1) {x : ℝ} (hx : x ∈ U) (m : Fin (2 * M)) :
    |eps * transportResidual1D (gaussLegendre1D hM) sigmaS sigmaA eps
        (fun t k ↦ phi t + eps * fickianCorr1D (gaussLegendre1D hM) sigmaS dphi t k)
        (fun t k ↦ dphi t + eps * dfick t k) x m| ≤ B * eps ^ 2 := by
  let Q := gaussLegendre1D hM
  have hexp := transportResidual1D_hilbertAnsatz1D (gaussLegendre1D_sum_weights hM)
    (gaussLegendre1D_first_moment hM) sigmaA phi dphi dfick 0 0 (hσ x hx).ne' hε0.ne' m
  have h1 : hilbertAnsatz1D Q sigmaS phi dphi 0 eps =
      fun t k ↦ phi t + eps * fickianCorr1D Q sigmaS dphi t k := by
    funext t k; simp [hilbertAnsatz1D_def]
  have h2 : (fun t k ↦ dphi t + eps * dfick t k + eps ^ 2 * (0 : ℝ → Fin (2 * M) → ℝ) t k) =
      fun t k ↦ dphi t + eps * dfick t k := by funext t k; simp
  rw [h1, h2] at hexp; rw [hexp]; simp only [Pi.zero_apply, mul_zero, zero_add, add_zero]
  rw [show eps * (eps * orderEpsCoeff1D Q sigmaS sigmaA phi dfick 0 x m +
      eps ^ 2 * (sigmaA x * fickianCorr1D Q sigmaS dphi x m)) =
      (orderEpsCoeff1D Q sigmaS sigmaA phi dfick 0 x m +
        eps * (sigmaA x * fickianCorr1D Q sigmaS dphi x m)) * eps ^ 2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg eps)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg eps)
  have htri := abs_add_le (orderEpsCoeff1D Q sigmaS sigmaA phi dfick 0 x m)
    (eps * (sigmaA x * fickianCorr1D Q sigmaS dphi x m))
  rw [abs_mul, abs_of_pos hε0] at htri
  nlinarith [hB x hx m, abs_nonneg (sigmaA x * fickianCorr1D Q sigmaS dphi x m)]

/-! ### 3. Spatially Varying 2D Discrete-Ordinate Transport and 2D Diffusion Limit -/

section Defs2D

variable {n : ℕ} (Q : Quad2D n) (sigmaS : ℝ × ℝ → ℝ)

/-- First-order 2D Fickian Hilbert correction `-(c_m ∂_x φ + s_m ∂_y φ) / σ_S(x, y)`. -/
noncomputable def fickianCorr2D (dxPhi dyPhi : ℝ → ℝ → ℝ) (x y : ℝ) (m : Fin n) : ℝ :=
  -(Q.c m * dxPhi x y + Q.s m * dyPhi x y) / sigmaS (x, y)

/-- Unfolding formula for `fickianCorr2D`. -/
theorem fickianCorr2D_def (dxPhi dyPhi : ℝ → ℝ → ℝ) (x y : ℝ) (m : Fin n) :
    fickianCorr2D Q sigmaS dxPhi dyPhi x y m =
      -(Q.c m * dxPhi x y + Q.s m * dyPhi x y) / sigmaS (x, y) := rfl

/-- Second-order 2D Hilbert ansatz `φ(x, y) + ε ψ₁(x, y, m) + ε² ψ₂(x, y, m)`. -/
noncomputable def hilbertAnsatz2D (phi dxPhi dyPhi : ℝ → ℝ → ℝ) (psi2 : ℝ → ℝ → Fin n → ℝ)
    (eps x y : ℝ) (m : Fin n) : ℝ :=
  phi x y + eps * fickianCorr2D Q sigmaS dxPhi dyPhi x y m + eps ^ 2 * psi2 x y m

/-- Unfolding formula for `hilbertAnsatz2D`. -/
theorem hilbertAnsatz2D_def (phi dxPhi dyPhi : ℝ → ℝ → ℝ) (psi2 : ℝ → ℝ → Fin n → ℝ) (eps x y : ℝ)
    (m : Fin n) : hilbertAnsatz2D Q sigmaS phi dxPhi dyPhi psi2 eps x y m =
      phi x y + eps * fickianCorr2D Q sigmaS dxPhi dyPhi x y m + eps ^ 2 * psi2 x y m := rfl

variable (sigmaA : ℝ × ℝ → ℝ)

/-- Pointwise residual of the 2D discrete-ordinate radiative transport equation. -/
noncomputable def transportResidual2D (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ) (x y : ℝ)
    (m : Fin n) : ℝ :=
  Q.c m * dxPsi x y m + Q.s m * dyPsi x y m +
    (sigmaS (x, y) / eps + eps * sigmaA (x, y)) * psi x y m -
    (sigmaS (x, y) / eps) * ∑ k : Fin n, Q.omega k * psi x y k

/-- Unfolding formula for `transportResidual2D`. -/
theorem transportResidual2D_def (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ) (x y : ℝ)
    (m : Fin n) : transportResidual2D Q sigmaS sigmaA eps psi dxPsi dyPsi x y m =
      Q.c m * dxPsi x y m + Q.s m * dyPsi x y m +
        (sigmaS (x, y) / eps + eps * sigmaA (x, y)) * psi x y m -
        (sigmaS (x, y) / eps) * ∑ k : Fin n, Q.omega k * psi x y k := rfl

/-- Satisfaction of the spatially varying 2D discrete-ordinate transport PDE on `U`. -/
def SolvesDiscreteOrdinate2D (eps : ℝ × ℝ → ℝ) (psi : ℝ → ℝ → Fin n → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ U, 0 < eps p) ∧ ∃ dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ,
    (∀ p ∈ U, ∀ m, HasDerivAt (fun t ↦ psi t p.2 m) (dxPsi p.1 p.2 m) p.1) ∧
    (∀ p ∈ U, ∀ m, HasDerivAt (fun t ↦ psi p.1 t m) (dyPsi p.1 p.2 m) p.2) ∧
    (∀ p ∈ U, ∀ m, transportResidual2D Q sigmaS sigmaA (eps p) psi dxPsi dyPsi p.1 p.2 m = 0)

@[simp, grind =]
theorem solvesDiscreteOrdinate2D_iff (eps : ℝ × ℝ → ℝ) (psi : ℝ → ℝ → Fin n → ℝ)
    (U : Set (ℝ × ℝ)) : SolvesDiscreteOrdinate2D Q sigmaS sigmaA eps psi U ↔
      (∀ p ∈ U, 0 < eps p) ∧ ∃ dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ,
        (∀ p ∈ U, ∀ m, HasDerivAt (fun t ↦ psi t p.2 m) (dxPsi p.1 p.2 m) p.1) ∧
        (∀ p ∈ U, ∀ m, HasDerivAt (fun t ↦ psi p.1 t m) (dyPsi p.1 p.2 m) p.2) ∧
        (∀ p ∈ U, ∀ m,
          transportResidual2D Q sigmaS sigmaA (eps p) psi dxPsi dyPsi p.1 p.2 m = 0) := Iff.rfl

/-- Directional `O(ε)` coefficient `c_m ∂_x ψ₁ + s_m ∂_y ψ₁ + σ_a φ + σ_S (ψ₂ - ∑_k ω_k ψ₂)`. -/
noncomputable def orderEpsCoeff2D (phi : ℝ → ℝ → ℝ) (dxFick dyFick psi2 : ℝ → ℝ → Fin n → ℝ)
    (x y : ℝ) (m : Fin n) : ℝ :=
  Q.c m * dxFick x y m + Q.s m * dyFick x y m + sigmaA (x, y) * phi x y +
    sigmaS (x, y) * (psi2 x y m - ∑ k : Fin n, Q.omega k * psi2 x y k)

/-- Unfolding formula for `orderEpsCoeff2D`. -/
theorem orderEpsCoeff2D_def (phi : ℝ → ℝ → ℝ) (dxFick dyFick psi2 : ℝ → ℝ → Fin n → ℝ)
    (x y : ℝ) (m : Fin n) : orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 x y m =
      Q.c m * dxFick x y m + Q.s m * dyFick x y m + sigmaA (x, y) * phi x y +
        sigmaS (x, y) * (psi2 x y m - ∑ k : Fin n, Q.omega k * psi2 x y k) := rfl

end Defs2D

/-- Satisfaction of the 2D stationary diffusion limit
`-∂_x (∂_x φ / (3 σ_S)) - ∂_y (∂_y φ / (3 σ_S)) + σ_a φ = 0` on `U` with `0 < σ_S`. -/
def SolvesDiffusion2D (sigmaS sigmaA : ℝ × ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ U, 0 < sigmaS p) ∧ ∃ dxPhi dyPhi fluxDerivXX fluxDerivYY : ℝ → ℝ → ℝ,
    (∀ p ∈ U, HasDerivAt (fun t ↦ phi t p.2) (dxPhi p.1 p.2) p.1) ∧
    (∀ p ∈ U, HasDerivAt (fun t ↦ phi p.1 t) (dyPhi p.1 p.2) p.2) ∧
    (∀ p ∈ U, HasDerivAt (fun t ↦ dxPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXX p.1 p.2) p.1) ∧
    (∀ p ∈ U, HasDerivAt (fun t ↦ dyPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYY p.1 p.2) p.2) ∧
    (∀ p ∈ U, -fluxDerivXX p.1 p.2 - fluxDerivYY p.1 p.2 + sigmaA p * phi p.1 p.2 = 0)

@[simp, grind =]
theorem solvesDiffusion2D_iff (sigmaS sigmaA : ℝ × ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    SolvesDiffusion2D sigmaS sigmaA phi U ↔
      (∀ p ∈ U, 0 < sigmaS p) ∧ ∃ dxPhi dyPhi fluxDerivXX fluxDerivYY : ℝ → ℝ → ℝ,
        (∀ p ∈ U, HasDerivAt (fun t ↦ phi t p.2) (dxPhi p.1 p.2) p.1) ∧
        (∀ p ∈ U, HasDerivAt (fun t ↦ phi p.1 t) (dyPhi p.1 p.2) p.2) ∧
        (∀ p ∈ U,
          HasDerivAt (fun t ↦ dxPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXX p.1 p.2) p.1) ∧
        (∀ p ∈ U,
          HasDerivAt (fun t ↦ dyPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYY p.1 p.2) p.2) ∧
        (∀ p ∈ U, -fluxDerivXX p.1 p.2 - fluxDerivYY p.1 p.2 + sigmaA p * phi p.1 p.2 = 0) :=
  Iff.rfl

/-- Vanishing first moments `∑ ω_k c_k = 0` and `∑ ω_k s_k = 0` imply `fickianCorr2D` has zero
angular average and cancels the `O(1)` 2D streaming-scattering balance when `σ_S(x, y) ≠ 0`. -/
theorem fickianCorr2D_order_one_balance {n : ℕ} {Q : Quad2D n}
    (hc : ∑ k : Fin n, Q.omega k * Q.c k = 0) (hs : ∑ k : Fin n, Q.omega k * Q.s k = 0)
    {sigmaS : ℝ × ℝ → ℝ} (dxPhi dyPhi : ℝ → ℝ → ℝ) {x y : ℝ} (hσ : sigmaS (x, y) ≠ 0)
    (m : Fin n) :
    (∑ k : Fin n, Q.omega k * fickianCorr2D Q sigmaS dxPhi dyPhi x y k = 0) ∧
      Q.c m * dxPhi x y + Q.s m * dyPhi x y +
        sigmaS (x, y) * (fickianCorr2D Q sigmaS dxPhi dyPhi x y m -
          ∑ k : Fin n, Q.omega k * fickianCorr2D Q sigmaS dxPhi dyPhi x y k) = 0 := by
  have havg : ∑ k : Fin n, Q.omega k * fickianCorr2D Q sigmaS dxPhi dyPhi x y k = 0 := by
    have hterm (k : Fin n) : Q.omega k * fickianCorr2D Q sigmaS dxPhi dyPhi x y k =
        -(dxPhi x y / sigmaS (x, y)) * (Q.omega k * Q.c k) -
          (dyPhi x y / sigmaS (x, y)) * (Q.omega k * Q.s k) := by rw [fickianCorr2D_def]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hs, mul_zero, sub_self]
  refine ⟨havg, ?_⟩; rw [havg, sub_zero, fickianCorr2D_def]; field_simp [hσ]; ring

/-- Exact asymptotic expansion of `transportResidual2D` on `hilbertAnsatz2D`, cancelling the
`O(1 / ε)` and `O(1)` balances under `∑ ω_k = 1`, `∑ ω_k c_k = 0`, and `∑ ω_k s_k = 0`. -/
theorem transportResidual2D_hilbertAnsatz2D {n : ℕ} {Q : Quad2D n}
    (hω0 : ∑ k : Fin n, Q.omega k = 1) (hc : ∑ k : Fin n, Q.omega k * Q.c k = 0)
    (hs : ∑ k : Fin n, Q.omega k * Q.s k = 0) {sigmaS : ℝ × ℝ → ℝ} (sigmaA : ℝ × ℝ → ℝ)
    (phi dxPhi dyPhi : ℝ → ℝ → ℝ) (dxFick dyFick psi2 dxPsi2 dyPsi2 : ℝ → ℝ → Fin n → ℝ)
    {eps x y : ℝ} (hσ : sigmaS (x, y) ≠ 0) (hε : eps ≠ 0) (m : Fin n) :
    transportResidual2D Q sigmaS sigmaA eps (hilbertAnsatz2D Q sigmaS phi dxPhi dyPhi psi2 eps)
        (fun x' y' k ↦ dxPhi x' y' + eps * dxFick x' y' k + eps ^ 2 * dxPsi2 x' y' k)
        (fun x' y' k ↦ dyPhi x' y' + eps * dyFick x' y' k + eps ^ 2 * dyPsi2 x' y' k) x y m =
      eps * orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 x y m +
        eps ^ 2 * (Q.c m * dxPsi2 x y m + Q.s m * dyPsi2 x y m +
          sigmaA (x, y) * fickianCorr2D Q sigmaS dxPhi dyPhi x y m +
          eps * (sigmaA (x, y) * psi2 x y m)) := by
  obtain ⟨havg1, hbal1⟩ := fickianCorr2D_order_one_balance hc hs dxPhi dyPhi hσ m
  rw [transportResidual2D_def, orderEpsCoeff2D_def]; simp only [hilbertAnsatz2D_def]
  have hsum : ∑ k : Fin n,
      Q.omega k * (phi x y + eps * fickianCorr2D Q sigmaS dxPhi dyPhi x y k +
        eps ^ 2 * psi2 x y k) = phi x y + eps ^ 2 * ∑ k : Fin n, Q.omega k * psi2 x y k := by
    simp only [mul_add, mul_left_comm (Q.omega _) eps, mul_left_comm (Q.omega _) (eps ^ 2),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hω0, havg1]; ring
  rw [hsum]
  have hfick : sigmaS (x, y) * fickianCorr2D Q sigmaS dxPhi dyPhi x y m =
      -(Q.c m * dxPhi x y + Q.s m * dyPhi x y) := by rw [havg1, sub_zero] at hbal1; linarith
  field_simp [hε]; linear_combination eps * hfick

section Hilbert2DDomain

variable {n : ℕ} {Q : Quad2D n}
  (hω0 : ∑ k : Fin n, Q.omega k = 1) (hcs : ∑ k : Fin n, Q.omega k * Q.c k * Q.s k = 0)
  (hc2 : ∑ k : Fin n, Q.omega k * Q.c k ^ 2 = 1 / 3)
  (hs2 : ∑ k : Fin n, Q.omega k * Q.s k ^ 2 = 1 / 3) {sigmaS sigmaA : ℝ × ℝ → ℝ}
  {phi dxPhi dyPhi fluxDerivXX fluxDerivXY fluxDerivYX fluxDerivYY : ℝ → ℝ → ℝ}
  {dxFick dyFick psi2 : ℝ → ℝ → Fin n → ℝ} {U : Set (ℝ × ℝ)}
  (hfluxXX : ∀ p ∈ U,
    HasDerivAt (fun t ↦ dxPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXX p.1 p.2) p.1)
  (hfluxXY : ∀ p ∈ U,
    HasDerivAt (fun t ↦ dyPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXY p.1 p.2) p.1)
  (hfluxYX : ∀ p ∈ U,
    HasDerivAt (fun t ↦ dxPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYX p.1 p.2) p.2)
  (hfluxYY : ∀ p ∈ U,
    HasDerivAt (fun t ↦ dyPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYY p.1 p.2) p.2)
  (hdxFick : ∀ p ∈ U, ∀ m,
    HasDerivAt (fun t ↦ fickianCorr2D Q sigmaS dxPhi dyPhi t p.2 m) (dxFick p.1 p.2 m) p.1)
  (hdyFick : ∀ p ∈ U, ∀ m,
    HasDerivAt (fun t ↦ fickianCorr2D Q sigmaS dxPhi dyPhi p.1 t m) (dyFick p.1 p.2 m) p.2)

include hω0 hcs hc2 hs2 hfluxXX hfluxXY hfluxYX hfluxYY hdxFick hdyFick in
/-- **2D Hilbert expansion theorem**: under `∑ ω_k = 1`, `∑ ω_k c_k s_k = 0`, `∑ ω_k c_k² = 1 / 3`,
and `∑ ω_k s_k² = 1 / 3`, `∑ ω_k c_k s_k = 0` eliminates mixed cross-derivatives so the `O(ε)`
angular average vanishes on `U` iff `-fluxDerivXX - fluxDerivYY + σ_a φ = 0` on `U`. -/
theorem hilbert2D_diffusion_iff :
    (∀ p ∈ U, ∑ m : Fin n,
      Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 p.1 p.2 m = 0) ↔
      (∀ p ∈ U, -fluxDerivXX p.1 p.2 - fluxDerivYY p.1 p.2 + sigmaA p * phi p.1 p.2 = 0) := by
  have hfick_eq (x y : ℝ) (m : Fin n) : fickianCorr2D Q sigmaS dxPhi dyPhi x y m =
      (-3 * Q.c m) * (dxPhi x y / (3 * sigmaS (x, y))) +
        (-3 * Q.s m) * (dyPhi x y / (3 * sigmaS (x, y))) := by
    rw [fickianCorr2D_def, div_mul_eq_div_div, div_mul_eq_div_div]; ring
  have hpt (p : ℝ × ℝ) (hp : p ∈ U) :
      ∑ m : Fin n, Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 p.1 p.2 m =
        -fluxDerivXX p.1 p.2 - fluxDerivYY p.1 p.2 + sigmaA p * phi p.1 p.2 := by
    have hx_eq (m : Fin n) : dxFick p.1 p.2 m =
        (-3 * Q.c m) * fluxDerivXX p.1 p.2 + (-3 * Q.s m) * fluxDerivXY p.1 p.2 :=
      (hdxFick p hp m).unique ((funext fun t ↦ hfick_eq t p.2 m) ▸
        ((hfluxXX p hp).const_mul (-3 * Q.c m)).add ((hfluxXY p hp).const_mul (-3 * Q.s m)))
    have hy_eq (m : Fin n) : dyFick p.1 p.2 m =
        (-3 * Q.c m) * fluxDerivYX p.1 p.2 + (-3 * Q.s m) * fluxDerivYY p.1 p.2 :=
      (hdyFick p hp m).unique ((funext fun t ↦ hfick_eq p.1 t m) ▸
        ((hfluxYX p hp).const_mul (-3 * Q.c m)).add ((hfluxYY p hp).const_mul (-3 * Q.s m)))
    have hterm (m : Fin n) :
        Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 p.1 p.2 m =
          (-3 * fluxDerivXX p.1 p.2) * (Q.omega m * Q.c m ^ 2) +
            (-3 * (fluxDerivXY p.1 p.2 + fluxDerivYX p.1 p.2)) * (Q.omega m * Q.c m * Q.s m) +
            (-3 * fluxDerivYY p.1 p.2) * (Q.omega m * Q.s m ^ 2) +
            Q.omega m * (sigmaA p * phi p.1 p.2) + sigmaS p * (Q.omega m * psi2 p.1 p.2 m) -
            (sigmaS p * ∑ k : Fin n, Q.omega k * psi2 p.1 p.2 k) * Q.omega m := by
      rw [orderEpsCoeff2D_def, Prod.mk.eta, hx_eq m, hy_eq m]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hc2, hcs, hs2, hω0]; ring
  exact ⟨fun h p hp ↦ hpt p hp ▸ h p hp, fun h p hp ↦ (hpt p hp).trans (h p hp)⟩

include hω0 hcs hc2 hs2 hfluxXX hfluxXY hfluxYX hfluxYY hdxFick hdyFick in
/-- Equivalence between vanishing of the `O(ε)` 2D angular average and `SolvesDiffusion2D` on any
open domain `U : Set (ℝ × ℝ)`. -/
theorem hilbert2D_solvesDiffusion2D_iff (hU : IsOpen U) (hσ : ∀ p ∈ U, 0 < sigmaS p)
    (hdxPhi : ∀ p ∈ U, HasDerivAt (fun t ↦ phi t p.2) (dxPhi p.1 p.2) p.1)
    (hdyPhi : ∀ p ∈ U, HasDerivAt (fun t ↦ phi p.1 t) (dyPhi p.1 p.2) p.2) :
    (∀ p ∈ U, ∑ m : Fin n,
      Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA phi dxFick dyFick psi2 p.1 p.2 m = 0) ↔
      SolvesDiffusion2D sigmaS sigmaA phi U := by
  rw [hilbert2D_diffusion_iff hω0 hcs hc2 hs2 hfluxXX hfluxXY hfluxYX hfluxYY hdxFick hdyFick]
  refine ⟨fun hdiff ↦ ⟨hσ, dxPhi, dyPhi, fluxDerivXX, fluxDerivYY, hdxPhi, hdyPhi,
    hfluxXX, hfluxYY, hdiff⟩, ?_⟩
  rintro ⟨_, dxPhi', dyPhi', fluxDerivXX', fluxDerivYY', hdxPhi', hdyPhi',
    hfluxXX', hfluxYY', hdiff'⟩ p hp
  have hevX : (fun t ↦ dxPhi t p.2 / (3 * sigmaS (t, p.2))) =ᶠ[nhds p.1]
      fun t ↦ dxPhi' t p.2 / (3 * sigmaS (t, p.2)) := by
    filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (by simpa using hp)] with t ht
    rw [(hdxPhi (t, p.2) ht).unique (hdxPhi' (t, p.2) ht)]
  have hevY : (fun t ↦ dyPhi p.1 t / (3 * sigmaS (p.1, t))) =ᶠ[nhds p.2]
      fun t ↦ dyPhi' p.1 t / (3 * sigmaS (p.1, t)) := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (by simpa using hp)] with t ht
    rw [(hdyPhi (p.1, t) ht).unique (hdyPhi' (p.1, t) ht)]
  rw [(hfluxXX p hp).unique ((hfluxXX' p hp).congr_of_eventuallyEq hevX),
    (hfluxYY p hp).unique ((hfluxYY' p hp).congr_of_eventuallyEq hevY)]
  exact hdiff' p hp

end Hilbert2DDomain

/-- Unconditional `O(1)` streaming-scattering balance cancellation for `fickianCorr2D` on `sn2D`. -/
theorem sn2D_fickianCorr2D_order_one_balance {N : ℕ} (hN : 1 ≤ N) {sigmaS : ℝ × ℝ → ℝ}
    (dxPhi dyPhi : ℝ → ℝ → ℝ) {x y : ℝ} (hσ : sigmaS (x, y) ≠ 0) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).c m * dxPhi x y + (sn2D hN).s m * dyPhi x y +
      sigmaS (x, y) * (fickianCorr2D (sn2D hN) sigmaS dxPhi dyPhi x y m -
        ∑ k, (sn2D hN).omega k * fickianCorr2D (sn2D hN) sigmaS dxPhi dyPhi x y k) = 0 :=
  (fickianCorr2D_order_one_balance (sn2D_moment_c hN) (sn2D_moment_s hN) dxPhi dyPhi hσ m).2

/-- Unconditional specialization of the 2D Hilbert diffusion equivalence to `sn2D hN`. -/
theorem sn2D_hilbert_diffusion_iff {N : ℕ} (hN : 1 ≤ N) {sigmaS sigmaA : ℝ × ℝ → ℝ}
    {phi dxPhi dyPhi fluxDerivXX fluxDerivXY fluxDerivYX fluxDerivYY : ℝ → ℝ → ℝ}
    {dxFick dyFick psi2 : ℝ → ℝ → Fin (2 * N * (N + 1)) → ℝ} {U : Set (ℝ × ℝ)}
    (hfluxXX : ∀ p ∈ U,
      HasDerivAt (fun t ↦ dxPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXX p.1 p.2) p.1)
    (hfluxXY : ∀ p ∈ U,
      HasDerivAt (fun t ↦ dyPhi t p.2 / (3 * sigmaS (t, p.2))) (fluxDerivXY p.1 p.2) p.1)
    (hfluxYX : ∀ p ∈ U,
      HasDerivAt (fun t ↦ dxPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYX p.1 p.2) p.2)
    (hfluxYY : ∀ p ∈ U,
      HasDerivAt (fun t ↦ dyPhi p.1 t / (3 * sigmaS (p.1, t))) (fluxDerivYY p.1 p.2) p.2)
    (hdxFick : ∀ p ∈ U, ∀ m,
      HasDerivAt (fun t ↦ fickianCorr2D (sn2D hN) sigmaS dxPhi dyPhi t p.2 m)
        (dxFick p.1 p.2 m) p.1)
    (hdyFick : ∀ p ∈ U, ∀ m,
      HasDerivAt (fun t ↦ fickianCorr2D (sn2D hN) sigmaS dxPhi dyPhi p.1 t m)
        (dyFick p.1 p.2 m) p.2) :
    (∀ p ∈ U, ∑ m : Fin (2 * N * (N + 1)), (sn2D hN).omega m *
      orderEpsCoeff2D (sn2D hN) sigmaS sigmaA phi dxFick dyFick psi2 p.1 p.2 m = 0) ↔
      (∀ p ∈ U, -fluxDerivXX p.1 p.2 - fluxDerivYY p.1 p.2 + sigmaA p * phi p.1 p.2 = 0) :=
  hilbert2D_diffusion_iff (sn2D_sum_weights hN) (sn2D_moment_cs hN)
    (sn2D_moment_c_sq hN) (sn2D_moment_s_sq hN) hfluxXX hfluxXY hfluxYX hfluxYY hdxFick hdyFick

/-! ### 4. Non-Degenerate Concrete Exponential Diffusion Solutions -/

/-- Non-constant 1D exponential diffusion solution `φ(x) = exp(√3 x)`. -/
noncomputable def expDiffusionSol1D (x : ℝ) : ℝ := Real.exp (Real.sqrt 3 * x)

/-- Unfolding formula for `expDiffusionSol1D`. -/
theorem expDiffusionSol1D_def (x : ℝ) : expDiffusionSol1D x = Real.exp (Real.sqrt 3 * x) := rfl

/-- `expDiffusionSol1D` is non-constant on `Set.Icc 0 1` and solves `SolvesDiffusion1D` on
`Set.Icc 0 1` with `σ_S = 1` and `σ_a = 1`. -/
theorem expDiffusionSol1D_solvesDiffusion1D :
    expDiffusionSol1D 0 ≠ expDiffusionSol1D 1 ∧
      SolvesDiffusion1D (fun _ ↦ 1) (fun _ ↦ 1) expDiffusionSol1D (Set.Icc 0 1) := by
  have hderiv1 (x : ℝ) : HasDerivAt expDiffusionSol1D (Real.sqrt 3 * expDiffusionSol1D x) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt 3 * t) (Real.sqrt 3) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt 3)
    change HasDerivAt (fun t ↦ Real.exp (Real.sqrt 3 * t))
      (Real.sqrt 3 * Real.exp (Real.sqrt 3 * x)) x
    simpa only [mul_comm (Real.exp _)] using hlin.exp
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, fun _ _ ↦ zero_lt_one, fun x ↦ Real.sqrt 3 * expDiffusionSol1D x,
    expDiffusionSol1D, fun x _ ↦ hderiv1 x, fun x _ ↦ ?_, fun x _ ↦ by ring⟩
  · simp only [expDiffusionSol1D_def, mul_zero, mul_one, Real.exp_zero]
    exact (Real.one_lt_exp_iff.mpr (by positivity)).ne
  · rw [show (fun t : ℝ ↦ Real.sqrt 3 * expDiffusionSol1D t / (3 * 1)) =
      fun t ↦ (Real.sqrt 3 / 3) * expDiffusionSol1D t by funext t; ring]
    have hval : (Real.sqrt 3 / 3) * (Real.sqrt 3 * expDiffusionSol1D x) = expDiffusionSol1D x := by
      calc (Real.sqrt 3 / 3) * (Real.sqrt 3 * expDiffusionSol1D x)
          = (Real.sqrt 3 ^ 2 / 3) * expDiffusionSol1D x := by ring
        _ = expDiffusionSol1D x := by rw [hsq3]; ring
    exact hval ▸ (hderiv1 x).const_mul (Real.sqrt 3 / 3)

/-- Non-constant 2D exponential diffusion solution `φ(x, y) = exp(x + y)`. -/
noncomputable def expDiffusionSol2D (x y : ℝ) : ℝ := Real.exp (x + y)

/-- Unfolding formula for `expDiffusionSol2D`. -/
theorem expDiffusionSol2D_def (x y : ℝ) : expDiffusionSol2D x y = Real.exp (x + y) := rfl

/-- `expDiffusionSol2D` is non-constant on `[0, 1] × [0, 1]` and solves `SolvesDiffusion2D` with
`σ_S = 1` and `σ_a = 2 / 3`. -/
theorem expDiffusionSol2D_solvesDiffusion2D :
    expDiffusionSol2D 0 0 ≠ expDiffusionSol2D 1 1 ∧
      SolvesDiffusion2D (fun _ ↦ 1) (fun _ ↦ 2 / 3) expDiffusionSol2D
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hx (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D t y) (expDiffusionSol2D x y) x := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id x).add_const y).exp
  have hy (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D x t) (expDiffusionSol2D x y) y := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id y).const_add x).exp
  refine ⟨?_, fun _ _ ↦ zero_lt_one, expDiffusionSol2D, expDiffusionSol2D,
    fun x y ↦ (1 / 3) * expDiffusionSol2D x y, fun x y ↦ (1 / 3) * expDiffusionSol2D x y,
    fun p _ ↦ hx p.1 p.2, fun p _ ↦ hy p.1 p.2, fun p _ ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ by ring⟩
  · simp only [expDiffusionSol2D_def, add_zero, Real.exp_zero]
    exact (Real.one_lt_exp_iff.mpr (by norm_num)).ne
  · rw [show (fun t ↦ expDiffusionSol2D t p.2 / (3 * (1 : ℝ))) =
      fun t ↦ (1 / 3) * expDiffusionSol2D t p.2 by funext t; ring]
    exact (hx p.1 p.2).const_mul (1 / 3)
  · rw [show (fun t ↦ expDiffusionSol2D p.1 t / (3 * (1 : ℝ))) =
      fun t ↦ (1 / 3) * expDiffusionSol2D p.1 t by funext t; ring]
    exact (hy p.1 p.2).const_mul (1 / 3)

/-! ### 5. Witness for Section 2.1 Printed `\eqref{2deq}` Missing-`ε` Discrepancy -/

/-- Literal printed 2D transport residual from `\eqref{2deq}` (`main.tex:255`), omitting the
factor `ε` multiplying the absorption coefficient `σ_a(x, y)`. -/
noncomputable def printed2DEqResidual {n : ℕ} (Q : Quad2D n) (sigmaS sigmaA : ℝ × ℝ → ℝ)
    (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ) (x y : ℝ) (m : Fin n) : ℝ :=
  Q.c m * dxPsi x y m + Q.s m * dyPsi x y m +
    (sigmaS (x, y) / eps + sigmaA (x, y)) * psi x y m -
    (sigmaS (x, y) / eps) * ∑ k : Fin n, Q.omega k * psi x y k

/-- Unfolding formula for `printed2DEqResidual`. -/
theorem printed2DEqResidual_def {n : ℕ} (Q : Quad2D n) (sigmaS sigmaA : ℝ × ℝ → ℝ)
    (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ) (x y : ℝ) (m : Fin n) :
    printed2DEqResidual Q sigmaS sigmaA eps psi dxPsi dyPsi x y m =
      Q.c m * dxPsi x y m + Q.s m * dyPsi x y m +
        (sigmaS (x, y) / eps + sigmaA (x, y)) * psi x y m -
        (sigmaS (x, y) / eps) * ∑ k : Fin n, Q.omega k * psi x y k := rfl

/-- Exact pointwise discrepancy `(1 - ε) σ_a ψ_m` between `printed2DEqResidual` (`\eqref{2deq}`)
and `transportResidual2D` (`\eqref{eqad2}`). -/
theorem printed2DEqResidual_sub_transportResidual2D {n : ℕ} (Q : Quad2D n)
    (sigmaS sigmaA : ℝ × ℝ → ℝ) (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → Fin n → ℝ)
    (x y : ℝ) (m : Fin n) :
    printed2DEqResidual Q sigmaS sigmaA eps psi dxPsi dyPsi x y m -
      transportResidual2D Q sigmaS sigmaA eps psi dxPsi dyPsi x y m =
      (1 - eps) * sigmaA (x, y) * psi x y m := by
  rw [printed2DEqResidual_def, transportResidual2D_def]; ring

/-- Concrete Hilbert-expansion witness showing that omitting `ε` before `σ_a` in `\eqref{2deq}`
(`main.tex:255`) breaks the `O(1)` asymptotic balance on the non-constant exponential diffusion
solution `expDiffusionSol2D` (`σ_S = 1`, `σ_a = 2/3`) under `sn2D (N := 1) le_rfl`: for every
`eps ≠ 0`, the weighted `transportResidual2D` of the truncated Hilbert ansatz vanishes identically,
whereas the weighted `printed2DEqResidual` equals `(1 - eps) * (2 / 3) * exp(x + y)`, which stays
strictly bounded away from `0` as `eps → 0⁺`. -/
theorem errata_2deq_missing_eps_hilbert :
    let Q := sn2D (N := 1) le_rfl
    let sigmaS : ℝ × ℝ → ℝ := fun _ ↦ 1
    let sigmaA : ℝ × ℝ → ℝ := fun _ ↦ 2 / 3
    let psi : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun eps ↦
      hilbertAnsatz2D Q sigmaS expDiffusionSol2D expDiffusionSol2D expDiffusionSol2D 0 eps
    let dpsi : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun eps x y m ↦
      expDiffusionSol2D x y +
        eps * fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m
    SolvesDiffusion2D sigmaS sigmaA expDiffusionSol2D
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ eps x y m, HasDerivAt (fun t ↦ psi eps t y m) (dpsi eps x y m) x ∧
      HasDerivAt (fun t ↦ psi eps x t m) (dpsi eps x y m) y) ∧
    (∀ {eps : ℝ}, eps ≠ 0 → ∀ x y : ℝ,
      (∑ m : Fin 4, Q.omega m *
        transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m = 0) ∧
      (∑ m : Fin 4, Q.omega m *
        printed2DEqResidual Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m =
          (1 - eps) * (2 / 3) * expDiffusionSol2D x y)) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 →
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        1 / 3 < ∑ m : Fin 4, Q.omega m *
          printed2DEqResidual Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) p.1 p.2 m) := by
  intro Q sigmaS sigmaA psi dpsi
  have hQω : ∑ k : Fin 4, Q.omega k = 1 := sn2D_sum_weights le_rfl
  have hQc : ∑ k : Fin 4, Q.omega k * Q.c k = 0 := sn2D_moment_c le_rfl
  have hQs : ∑ k : Fin 4, Q.omega k * Q.s k = 0 := sn2D_moment_s le_rfl
  have hQcs : ∑ k : Fin 4, Q.omega k * Q.c k * Q.s k = 0 := sn2D_moment_cs le_rfl
  have hQc2 : ∑ k : Fin 4, Q.omega k * Q.c k ^ 2 = 1 / 3 := sn2D_moment_c_sq le_rfl
  have hQs2 : ∑ k : Fin 4, Q.omega k * Q.s k ^ 2 = 1 / 3 := sn2D_moment_s_sq le_rfl
  have hx (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D t y) (expDiffusionSol2D x y) x := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id x).add_const y).exp
  have hy (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D x t) (expDiffusionSol2D x y) y := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id y).const_add x).exp
  have hfick_x (x y : ℝ) (m : Fin 4) :
      HasDerivAt (fun t ↦ fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D t y m)
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m) x := by
    have hfun : (fun t ↦ fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D t y m) =
        fun t ↦ -(Q.c m + Q.s m) * expDiffusionSol2D t y := by
      funext t; simp [fickianCorr2D_def, sigmaS]; ring
    rw [hfun, congrFun hfun x]; exact (hx x y).const_mul (-(Q.c m + Q.s m))
  have hfick_y (x y : ℝ) (m : Fin 4) :
      HasDerivAt (fun t ↦ fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x t m)
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m) y := by
    have hfun : (fun t ↦ fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x t m) =
        fun t ↦ -(Q.c m + Q.s m) * expDiffusionSol2D x t := by
      funext t; simp [fickianCorr2D_def, sigmaS]; ring
    rw [hfun, congrFun hfun y]; exact (hy x y).const_mul (-(Q.c m + Q.s m))
  have hderiv : ∀ eps x y m, HasDerivAt (fun t ↦ psi eps t y m) (dpsi eps x y m) x ∧
      HasDerivAt (fun t ↦ psi eps x t m) (dpsi eps x y m) y := fun eps x y m ↦ by
    have hpsi : ∀ t s, psi eps t s m = expDiffusionSol2D t s +
        eps * fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D t s m := fun t s ↦ by
      simp [psi, hilbertAnsatz2D_def]
    refine ⟨?_, ?_⟩
    · simp_rw [hpsi]; exact (hx x y).add ((hfick_x x y m).const_mul eps)
    · simp_rw [hpsi]; exact (hy x y).add ((hfick_y x y m).const_mul eps)
  have hres : ∀ {eps : ℝ}, eps ≠ 0 → ∀ x y : ℝ,
      (∑ m : Fin 4, Q.omega m *
        transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m = 0) ∧
      (∑ m : Fin 4, Q.omega m *
        printed2DEqResidual Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m =
          (1 - eps) * (2 / 3) * expDiffusionSol2D x y) := by
    intro eps hε x y
    have hdiff : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        -((1 / 3 : ℝ) * expDiffusionSol2D p.1 p.2) - ((1 / 3 : ℝ) * expDiffusionSol2D p.1 p.2) +
          sigmaA p * expDiffusionSol2D p.1 p.2 = 0 := fun p _ ↦ by dsimp [sigmaA]; ring
    have hfluxX (p : ℝ × ℝ) (_ : p ∈ (Set.univ : Set (ℝ × ℝ))) :
        HasDerivAt (fun t ↦ expDiffusionSol2D t p.2 / (3 * sigmaS (t, p.2)))
          ((1 / 3 : ℝ) * expDiffusionSol2D p.1 p.2) p.1 := by
      rw [show (fun t ↦ expDiffusionSol2D t p.2 / (3 * sigmaS (t, p.2))) =
        fun t ↦ (1 / 3 : ℝ) * expDiffusionSol2D t p.2 by funext t; simp [sigmaS]; ring]
      exact (hx p.1 p.2).const_mul (1 / 3)
    have hfluxY (p : ℝ × ℝ) (_ : p ∈ (Set.univ : Set (ℝ × ℝ))) :
        HasDerivAt (fun t ↦ expDiffusionSol2D p.1 t / (3 * sigmaS (p.1, t)))
          ((1 / 3 : ℝ) * expDiffusionSol2D p.1 p.2) p.2 := by
      rw [show (fun t ↦ expDiffusionSol2D p.1 t / (3 * sigmaS (p.1, t))) =
        fun t ↦ (1 / 3 : ℝ) * expDiffusionSol2D p.1 t by funext t; simp [sigmaS]; ring]
      exact (hy p.1 p.2).const_mul (1 / 3)
    have hOeps : ∑ m : Fin 4, Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA expDiffusionSol2D
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D)
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D) 0 x y m = 0 :=
      (hilbert2D_diffusion_iff
        (fluxDerivXX := fun x' y' ↦ (1 / 3 : ℝ) * expDiffusionSol2D x' y')
        (fluxDerivXY := fun x' y' ↦ (1 / 3 : ℝ) * expDiffusionSol2D x' y')
        (fluxDerivYX := fun x' y' ↦ (1 / 3 : ℝ) * expDiffusionSol2D x' y')
        (fluxDerivYY := fun x' y' ↦ (1 / 3 : ℝ) * expDiffusionSol2D x' y')
        hQω hQcs hQc2 hQs2 hfluxX hfluxX hfluxY hfluxY
        (fun p _ ↦ hfick_x p.1 p.2) (fun p _ ↦ hfick_y p.1 p.2)).mpr hdiff
        (x, y) (Set.mem_univ _)
    have havg_fick := (fickianCorr2D_order_one_balance hQc hQs expDiffusionSol2D expDiffusionSol2D
      (show sigmaS (x, y) ≠ 0 by norm_num [sigmaS]) 0).1
    have htr : ∀ m : Fin 4,
        transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m =
          eps * orderEpsCoeff2D Q sigmaS sigmaA expDiffusionSol2D
            (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D)
            (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D) 0 x y m +
          eps ^ 2 * (sigmaA (x, y) *
            fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m) := fun m ↦ by
      have hexp := transportResidual2D_hilbertAnsatz2D hQω hQc hQs sigmaA expDiffusionSol2D
        expDiffusionSol2D expDiffusionSol2D
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D)
        (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D) 0 0 0
        (show sigmaS (x, y) ≠ 0 by norm_num [sigmaS]) hε m
      have hd_eq : (fun x' y' k ↦ expDiffusionSol2D x' y' +
          eps * fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x' y' k +
          eps ^ 2 * (0 : ℝ → ℝ → Fin 4 → ℝ) x' y' k) = dpsi eps := by
        funext x' y' k; simp [dpsi]
      rw [hd_eq] at hexp
      simpa [psi] using hexp
    have hsum_tr : ∑ m : Fin 4, Q.omega m *
        transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m = 0 := by
      have hcongr : (∑ m : Fin 4, Q.omega m *
          transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m) =
          eps * (∑ m : Fin 4, Q.omega m * orderEpsCoeff2D Q sigmaS sigmaA expDiffusionSol2D
            (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D)
            (fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D) 0 x y m) +
          eps ^ 2 * sigmaA (x, y) *
            ∑ m : Fin 4, Q.omega m *
              fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m := by
        simp_rw [htr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hcongr, hOeps, havg_fick, mul_zero, mul_zero, zero_add]
    have hsum_psi : ∑ m : Fin 4, Q.omega m * psi eps x y m = expDiffusionSol2D x y := by
      have hterm (m : Fin 4) : Q.omega m * psi eps x y m =
          Q.omega m * expDiffusionSol2D x y +
            eps * (Q.omega m *
              fickianCorr2D Q sigmaS expDiffusionSol2D expDiffusionSol2D x y m) := by
        simp [psi, hilbertAnsatz2D_def]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQω,
        havg_fick, one_mul, mul_zero, add_zero]
    have hsum_pr : ∑ m : Fin 4, Q.omega m *
        printed2DEqResidual Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m =
        (1 - eps) * (2 / 3) * expDiffusionSol2D x y := by
      have hdiff_pt (m : Fin 4) : Q.omega m *
          printed2DEqResidual Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m =
          Q.omega m *
            transportResidual2D Q sigmaS sigmaA eps (psi eps) (dpsi eps) (dpsi eps) x y m +
          ((1 - eps) * sigmaA (x, y)) * (Q.omega m * psi eps x y m) := by
        have hsub := printed2DEqResidual_sub_transportResidual2D Q sigmaS sigmaA eps
          (psi eps) (dpsi eps) (dpsi eps) x y m
        linear_combination Q.omega m * hsub
      simp_rw [hdiff_pt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_tr, hsum_psi, zero_add]
      dsimp [sigmaA]
    exact ⟨hsum_tr, hsum_pr⟩
  refine ⟨expDiffusionSol2D_solvesDiffusion2D.2, hderiv, @hres, ?_⟩
  intro eps hε0 hεhalf p hp
  rw [(hres hε0.ne' p.1 p.2).2]
  have h1le : 1 ≤ expDiffusionSol2D p.1 p.2 := by
    rw [expDiffusionSol2D_def, Real.one_le_exp_iff]
    linarith [hp.1.1, hp.2.1]
  nlinarith

/-- Continuum hemispherical angular average
`(1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ∫ ζ in (0 : ℝ)..1, f ζ θ` from `\eqref{2deq}`. -/
noncomputable def continuumAvg2D (f : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ∫ ζ in (0 : ℝ)..1, f ζ θ

/-- Unfolding formula for `continuumAvg2D`. -/
theorem continuumAvg2D_def (f : ℝ → ℝ → ℝ) :
    continuumAvg2D f = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ∫ ζ in (0 : ℝ)..1, f ζ θ := rfl

/-- Continuum 2D radiative transport residual from `\eqref{2deq}` (`main.tex:255–257`) with the
asymptotic `ε σ_a(x, y)` scaling matching `\eqref{3deq}`, `\eqref{1deq}`, and `\eqref{eqad2}`,
using `c(ζ, θ) = √(1 - ζ^2) cos θ` and `s(ζ, θ) = √(1 - ζ^2) sin θ`. -/
noncomputable def continuum2DEqResidual (sigmaS sigmaA : ℝ × ℝ → ℝ) (eps : ℝ)
    (psi dxPsi dyPsi : ℝ → ℝ → ℝ → ℝ → ℝ) (x y zeta theta : ℝ) : ℝ :=
  Real.sqrt (1 - zeta ^ 2) * Real.cos theta * dxPsi x y zeta theta +
    Real.sqrt (1 - zeta ^ 2) * Real.sin theta * dyPsi x y zeta theta +
    (sigmaS (x, y) / eps + eps * sigmaA (x, y)) * psi x y zeta theta -
    (sigmaS (x, y) / eps) * continuumAvg2D (psi x y)

/-- Unfolding formula for `continuum2DEqResidual`. -/
theorem continuum2DEqResidual_def (sigmaS sigmaA : ℝ × ℝ → ℝ) (eps : ℝ)
    (psi dxPsi dyPsi : ℝ → ℝ → ℝ → ℝ → ℝ) (x y zeta theta : ℝ) :
    continuum2DEqResidual sigmaS sigmaA eps psi dxPsi dyPsi x y zeta theta =
      Real.sqrt (1 - zeta ^ 2) * Real.cos theta * dxPsi x y zeta theta +
        Real.sqrt (1 - zeta ^ 2) * Real.sin theta * dyPsi x y zeta theta +
        (sigmaS (x, y) / eps + eps * sigmaA (x, y)) * psi x y zeta theta -
        (sigmaS (x, y) / eps) * continuumAvg2D (psi x y) := rfl

/-- Literal printed continuum 2D transport residual from `\eqref{2deq}` (`main.tex:255–257`),
omitting the factor `ε` multiplying the absorption coefficient `σ_a(x, y)`. -/
noncomputable def printedContinuum2DEqResidual (sigmaS sigmaA : ℝ × ℝ → ℝ) (eps : ℝ)
    (psi dxPsi dyPsi : ℝ → ℝ → ℝ → ℝ → ℝ) (x y zeta theta : ℝ) : ℝ :=
  Real.sqrt (1 - zeta ^ 2) * Real.cos theta * dxPsi x y zeta theta +
    Real.sqrt (1 - zeta ^ 2) * Real.sin theta * dyPsi x y zeta theta +
    (sigmaS (x, y) / eps + sigmaA (x, y)) * psi x y zeta theta -
    (sigmaS (x, y) / eps) * continuumAvg2D (psi x y)

/-- Unfolding formula for `printedContinuum2DEqResidual`. -/
theorem printedContinuum2DEqResidual_def (sigmaS sigmaA : ℝ × ℝ → ℝ) (eps : ℝ)
    (psi dxPsi dyPsi : ℝ → ℝ → ℝ → ℝ → ℝ) (x y zeta theta : ℝ) :
    printedContinuum2DEqResidual sigmaS sigmaA eps psi dxPsi dyPsi x y zeta theta =
      Real.sqrt (1 - zeta ^ 2) * Real.cos theta * dxPsi x y zeta theta +
        Real.sqrt (1 - zeta ^ 2) * Real.sin theta * dyPsi x y zeta theta +
        (sigmaS (x, y) / eps + sigmaA (x, y)) * psi x y zeta theta -
        (sigmaS (x, y) / eps) * continuumAvg2D (psi x y) := rfl

/-- Exact pointwise discrepancy `(1 - ε) σ_a ψ` between `printedContinuum2DEqResidual`
(`\eqref{2deq}`) and `continuum2DEqResidual`. -/
theorem printedContinuum2DEqResidual_sub_continuum2DEqResidual (sigmaS sigmaA : ℝ × ℝ → ℝ)
    (eps : ℝ) (psi dxPsi dyPsi : ℝ → ℝ → ℝ → ℝ → ℝ) (x y zeta theta : ℝ) :
    printedContinuum2DEqResidual sigmaS sigmaA eps psi dxPsi dyPsi x y zeta theta -
      continuum2DEqResidual sigmaS sigmaA eps psi dxPsi dyPsi x y zeta theta =
      (1 - eps) * sigmaA (x, y) * psi x y zeta theta := by
  rw [printedContinuum2DEqResidual_def, continuum2DEqResidual_def]; ring

private lemma integral_zeta_one_sub_sq : (∫ ζ in (0 : ℝ)..1, (1 - ζ ^ 2)) = 2 / 3 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun ζ : ℝ ↦ ζ ^ 2)
    (continuous_const.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
    integral_one, integral_pow]
  norm_num

private lemma integral_zeta_const_add_mul_sqrt (a b : ℝ) :
    (∫ ζ in (0 : ℝ)..1, (a + b * Real.sqrt (1 - ζ ^ 2))) =
      a + b * ∫ ζ in (0 : ℝ)..1, Real.sqrt (1 - ζ ^ 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ a) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun ζ : ℝ ↦ b * Real.sqrt (1 - ζ ^ 2)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul
      (continuous_const.sub (continuous_id.pow 2)).sqrt).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  simp

private lemma integral_zeta_hilbert_terms (c₀ c₁ c₂ : ℝ) :
    (∫ ζ in (0 : ℝ)..1,
      (c₀ * (2 / 3 - (1 - ζ ^ 2)) + c₁ * (1 - ζ ^ 2) + c₂ * Real.sqrt (1 - ζ ^ 2))) =
      c₁ * (2 / 3) + c₂ * ∫ ζ in (0 : ℝ)..1, Real.sqrt (1 - ζ ^ 2) := by
  have h1 : IntervalIntegrable (fun ζ : ℝ ↦ c₀ * (2 / 3 - (1 - ζ ^ 2)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_const.sub
      (continuous_const.sub (continuous_id.pow 2)))).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun ζ : ℝ ↦ c₁ * (1 - ζ ^ 2)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun ζ : ℝ ↦ c₂ * Real.sqrt (1 - ζ ^ 2))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul
      (continuous_const.sub (continuous_id.pow 2)).sqrt).intervalIntegrable 0 1
  have hzero : (∫ ζ in (0 : ℝ)..1, (2 / 3 - (1 - ζ ^ 2))) = 0 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 / 3 : ℝ))
      (g := fun ζ : ℝ ↦ 1 - ζ ^ 2) (continuous_const.intervalIntegrable 0 1)
      ((continuous_const.sub (continuous_id.pow 2)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_zeta_one_sub_sq]
    simp
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hzero, integral_zeta_one_sub_sq]
  ring

private lemma integral_theta_trig_avg (a b₁ b₂ b₃ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      (a + b₁ * Real.cos θ + b₂ * Real.sin θ + b₃ * (Real.sin θ * Real.cos θ))) =
      2 * π * a := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ a) MeasureTheory.volume 0 (2 * π) :=
    continuous_const.intervalIntegrable 0 (2 * π)
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ b₁ * Real.cos θ) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * π)
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ b₂ * Real.sin θ) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (2 * π)
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ b₃ * (Real.sin θ * Real.cos θ))
      MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable
      0 (2 * π)
  have hcos : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hsin : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ = 0 := by
    rw [integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self]
  have hsc : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * Real.cos θ = 0 := by
    rw [integral_sin_mul_cos₁, Real.sin_two_pi, Real.sin_zero]; norm_num
  rw [intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2,
    intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos, hsin, hsc]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]

/-- Continuum spherical-integral Hilbert witness showing that omitting `ε` before `σ_a` in
`\eqref{2deq}` (`main.tex:255`) breaks the `O(1)` asymptotic balance on the non-constant
exponential diffusion solution `expDiffusionSol2D` (`σ_S = 1`, `σ_a = 2/3`): for every `eps ≠ 0`,
the hemispherical `continuumAvg2D` average of `continuum2DEqResidual` on the continuous truncated
Hilbert ansatz `φ - ε (c φ + s φ)` vanishes identically, whereas the average of
`printedContinuum2DEqResidual` equals `(1 - eps) * (2 / 3) * exp(x + y) > 1 / 3` on `[0, 1]^2`
for `0 < eps < 1 / 2`. -/
theorem errata_2deq_continuum_missing_eps_hilbert :
    let sigmaS : ℝ × ℝ → ℝ := fun _ ↦ 1
    let sigmaA : ℝ × ℝ → ℝ := fun _ ↦ 2 / 3
    let c : ℝ → ℝ → ℝ := fun zeta theta ↦ Real.sqrt (1 - zeta ^ 2) * Real.cos theta
    let s : ℝ → ℝ → ℝ := fun zeta theta ↦ Real.sqrt (1 - zeta ^ 2) * Real.sin theta
    let psi : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun eps x y zeta theta ↦
      expDiffusionSol2D x y -
        eps * (c zeta theta * expDiffusionSol2D x y + s zeta theta * expDiffusionSol2D x y)
    SolvesDiffusion2D sigmaS sigmaA expDiffusionSol2D
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ eps x y zeta theta,
      HasDerivAt (fun t ↦ psi eps t y zeta theta) (psi eps x y zeta theta) x ∧
      HasDerivAt (fun t ↦ psi eps x t zeta theta) (psi eps x y zeta theta) y) ∧
    (∀ {eps : ℝ}, eps ≠ 0 → ∀ x y : ℝ,
      continuumAvg2D
        (continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y) = 0 ∧
      continuumAvg2D
        (printedContinuum2DEqResidual sigmaS sigmaA eps
          (psi eps) (psi eps) (psi eps) x y) =
          (1 - eps) * (2 / 3) * expDiffusionSol2D x y) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 →
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        1 / 3 < continuumAvg2D
          (printedContinuum2DEqResidual sigmaS sigmaA eps
            (psi eps) (psi eps) (psi eps) p.1 p.2)) := by
  intro sigmaS sigmaA c s psi
  have hx (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D t y) (expDiffusionSol2D x y) x := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id x).add_const y).exp
  have hy (x y : ℝ) : HasDerivAt (fun t ↦ expDiffusionSol2D x t) (expDiffusionSol2D x y) y := by
    simpa [expDiffusionSol2D_def] using ((hasDerivAt_id y).const_add x).exp
  have hderiv : ∀ eps x y zeta theta,
      HasDerivAt (fun t ↦ psi eps t y zeta theta) (psi eps x y zeta theta) x ∧
      HasDerivAt (fun t ↦ psi eps x t zeta theta) (psi eps x y zeta theta) y := by
    intro eps x y zeta theta
    have hpsi_eq (t u : ℝ) : psi eps t u zeta theta =
        (1 - eps * (c zeta theta + s zeta theta)) * expDiffusionSol2D t u := by
      simp [psi]; ring
    simp_rw [hpsi_eq]
    exact ⟨(hx x y).const_mul _, (hy x y).const_mul _⟩
  let I_r : ℝ := ∫ ζ in (0 : ℝ)..1, Real.sqrt (1 - ζ ^ 2)
  have hinner_psi (eps x y theta : ℝ) :
      (∫ ζ in (0 : ℝ)..1, psi eps x y ζ theta) =
        expDiffusionSol2D x y +
          (-eps * expDiffusionSol2D x y * I_r) * Real.cos theta +
          (-eps * expDiffusionSol2D x y * I_r) * Real.sin theta +
          0 * (Real.sin theta * Real.cos theta) := by
    have hfun : (fun ζ : ℝ ↦ psi eps x y ζ theta) =
        fun ζ ↦ expDiffusionSol2D x y +
          (-eps * expDiffusionSol2D x y * (Real.cos theta + Real.sin theta)) *
            Real.sqrt (1 - ζ ^ 2) := by
      funext ζ; simp [psi, c, s]; ring
    rw [hfun, integral_zeta_const_add_mul_sqrt]
    change expDiffusionSol2D x y +
      (-eps * expDiffusionSol2D x y * (Real.cos theta + Real.sin theta)) * I_r = _
    ring
  have havg_psi (eps x y : ℝ) : continuumAvg2D (psi eps x y) = expDiffusionSol2D x y := by
    rw [continuumAvg2D_def]
    simp_rw [hinner_psi]
    rw [integral_theta_trig_avg]
    have hpi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hpi]
  have hinner_res {eps : ℝ} (hε : eps ≠ 0) (x y theta : ℝ) :
      (∫ ζ in (0 : ℝ)..1,
        continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y ζ theta) =
        0 + (-(2 / 3) * eps ^ 2 * expDiffusionSol2D x y * I_r) * Real.cos theta +
          (-(2 / 3) * eps ^ 2 * expDiffusionSol2D x y * I_r) * Real.sin theta +
          (-(4 / 3) * eps * expDiffusionSol2D x y) * (Real.sin theta * Real.cos theta) := by
    let φ := expDiffusionSol2D x y
    have hcongr : Set.EqOn
        (fun ζ : ℝ ↦
          continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y ζ theta)
        (fun ζ : ℝ ↦
          (eps * φ) * (2 / 3 - (1 - ζ ^ 2)) +
            (-2 * eps * φ * (Real.sin theta * Real.cos theta)) * (1 - ζ ^ 2) +
            (-(2 / 3) * eps ^ 2 * φ * (Real.cos theta + Real.sin theta)) *
              Real.sqrt (1 - ζ ^ 2))
        (Set.uIcc (0 : ℝ) 1) := by
      intro ζ hζ
      dsimp only
      rw [Set.uIcc_of_le zero_le_one] at hζ
      have hnonneg : 0 ≤ 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
      have hr2 : Real.sqrt (1 - ζ ^ 2) ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt hnonneg
      rw [continuum2DEqResidual_def, havg_psi]
      dsimp [sigmaS, sigmaA, psi, c, s]
      field_simp [hε]; ring_nf; rw [hr2, Real.cos_sq']; ring
    rw [intervalIntegral.integral_congr hcongr, integral_zeta_hilbert_terms]
    change (-2 * eps * φ * (Real.sin theta * Real.cos theta)) * (2 / 3) +
      (-(2 / 3) * eps ^ 2 * φ * (Real.cos theta + Real.sin theta)) * I_r = _
    ring
  have hres : ∀ {eps : ℝ}, eps ≠ 0 → ∀ x y : ℝ,
      continuumAvg2D
        (continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y) = 0 ∧
      continuumAvg2D
        (printedContinuum2DEqResidual sigmaS sigmaA eps
          (psi eps) (psi eps) (psi eps) x y) =
          (1 - eps) * (2 / 3) * expDiffusionSol2D x y := by
    intro eps hε x y
    have hzero_res : continuumAvg2D
        (continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y) = 0 := by
      rw [continuumAvg2D_def]
      simp_rw [hinner_res hε]
      rw [integral_theta_trig_avg]
      ring
    have hpr_inner (theta : ℝ) :
        (∫ ζ in (0 : ℝ)..1,
          printedContinuum2DEqResidual sigmaS sigmaA eps
            (psi eps) (psi eps) (psi eps) x y ζ theta) =
          (1 - eps) * (2 / 3) * expDiffusionSol2D x y +
            (-(2 / 3) * eps ^ 2 * expDiffusionSol2D x y * I_r -
              (1 - eps) * (2 / 3) * eps * expDiffusionSol2D x y * I_r) * Real.cos theta +
            (-(2 / 3) * eps ^ 2 * expDiffusionSol2D x y * I_r -
              (1 - eps) * (2 / 3) * eps * expDiffusionSol2D x y * I_r) * Real.sin theta +
            (-(4 / 3) * eps * expDiffusionSol2D x y) * (Real.sin theta * Real.cos theta) := by
      have hpt : (fun ζ : ℝ ↦
          printedContinuum2DEqResidual sigmaS sigmaA eps
            (psi eps) (psi eps) (psi eps) x y ζ theta) =
          fun ζ ↦
            continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y ζ theta +
              ((1 - eps) * (2 / 3)) * psi eps x y ζ theta := by
        funext ζ
        have hsub := printedContinuum2DEqResidual_sub_continuum2DEqResidual sigmaS sigmaA eps
          (psi eps) (psi eps) (psi eps) x y ζ theta
        dsimp [sigmaA] at hsub
        linarith
      have hc_sqrt : Continuous fun ζ : ℝ ↦ Real.sqrt (1 - ζ ^ 2) :=
        (continuous_const.sub (continuous_id.pow 2)).sqrt
      have hc_psi : Continuous fun ζ : ℝ ↦ psi eps x y ζ theta := by
        have hpsi_fun : (fun ζ : ℝ ↦ psi eps x y ζ theta) =
            fun ζ ↦ expDiffusionSol2D x y -
              eps * ((Real.cos theta + Real.sin theta) * expDiffusionSol2D x y) *
                Real.sqrt (1 - ζ ^ 2) := by
          funext ζ; simp [psi, c, s]; ring
        rw [hpsi_fun]
        exact continuous_const.sub (continuous_const.mul hc_sqrt)
      have hc_res : Continuous fun ζ : ℝ ↦
          continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y ζ theta := by
        simp_rw [continuum2DEqResidual_def]
        exact (((hc_sqrt.mul continuous_const).mul hc_psi).add
          ((hc_sqrt.mul continuous_const).mul hc_psi)).add
          (continuous_const.mul hc_psi) |>.sub continuous_const
      rw [hpt, intervalIntegral.integral_add
        (f := fun ζ ↦
          continuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y ζ theta)
        (g := fun ζ ↦ ((1 - eps) * (2 / 3)) * psi eps x y ζ theta)
        (hc_res.intervalIntegrable 0 1)
        ((continuous_const.mul hc_psi).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, hinner_res hε, hinner_psi]
      ring
    have hpr_res : continuumAvg2D
        (printedContinuum2DEqResidual sigmaS sigmaA eps (psi eps) (psi eps) (psi eps) x y) =
        (1 - eps) * (2 / 3) * expDiffusionSol2D x y := by
      rw [continuumAvg2D_def]
      simp_rw [hpr_inner]
      rw [integral_theta_trig_avg]
      have hpi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hpi]
    exact ⟨hzero_res, hpr_res⟩
  refine ⟨expDiffusionSol2D_solvesDiffusion2D.2, hderiv, @hres, ?_⟩
  intro eps hε0 hεhalf p hp
  rw [(hres hε0.ne' p.1 p.2).2]
  have h1le : 1 ≤ expDiffusionSol2D p.1 p.2 := by
    rw [expDiffusionSol2D_def, Real.one_le_exp_iff]
    linarith [hp.1.1, hp.2.1]
  nlinarith

end Papers.arxiv_2401_03147
