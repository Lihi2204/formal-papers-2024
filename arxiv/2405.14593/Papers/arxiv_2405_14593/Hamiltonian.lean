module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.Constants
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Secular, Coplanar, and $h$-Averaged Hamiltonians in Delaunay and Poincaré Coordinates

This module formalizes the hierarchical Hamiltonian models of `arXiv:2405.14593v1` (Sections 2,
4.1, and Appendix A), including the slow-fast Delaunay and Poincaré symplectic coordinate maps,
the coplanar and $h$-averaged Hamiltonians in both coordinate charts, the exact polynomial rewriting
`(P_0, P_1, Q_0, Q_1, \widetilde{Q}_1, \mathcal{A}, \mathcal{B})` of Section 4.1, and explicit
`HasDerivAt` / `HasFDerivAt` proofs identifying the Hamiltonian vector fields.

## Main declarations

* `UDelaunay`, `UDelaunayInv`, `yPoincare`, `poincareOfSlowFast`: slow-fast Delaunay and Poincaré
  coordinate transformations (`\eqref{eq:xy}`, Section 2.1, Appendix A).
* `rHK`, `rHtilde0`, `rH0`, `calH0`: Keplerian and Earth-oblateness (`J_2`) secular terms.
* `DDelaunay`, `psiMP0`, `rHCP1`, `rHCP`, `rHAV1`, `rHAV`: coplanar and $h$-averaged Hamiltonians
  in slow-fast Delaunay variables (Table `\ref{tab:functionsDelaunay}`,
  `\eqref{eq:expansionsH1averagedDelaunay}`).
* `calDPoincare`, `calHCP1`, `calHCP`, `calHAV1`, `calHAV`: coplanar and $h$-averaged Hamiltonians
  in Poincaré variables (Table `\ref{tab:functionsPoincare}`, `\eqref{eq:expressionPoincareHCP1}`,
  `\eqref{def:Ham:AV1}`).
* `rHCP_h_average_eq`, `calHCP_h_average_eq`: exact $h$-averaging integral identities over
  `[0, 2π]`.
* `P0`, `P1`, `Q0`, `Q1`, `Qt1`, `calA0Alpha`, `calA1`, `B0`, `B1`, `calB0Alpha`, `calB1`,
  `calBt1`: Section 4.1 polynomial functions and derivatives (`\eqref{Eq:EMotMoy}`,
  `\eqref{Eq:EMotMoyorigin}`).
* `rHAV_eq_poly`, `calHAV_eq_poly`: exact equivalence with the Section 4.1 polynomial expressions.

## Source notes

- Section 4.1 (`\eqref{def:rho}`) sets `ρ := ρ₁ / ρ₀ = 1.762157978551987e-18` and uses
  `d_0 = 2 U_2^{0,0} ρ`, `d_1 = 20 U_2^{1,0} ρ`, and `δ = ρ α^3 L^4`. We define
  `rho1Model := rho * rho0` as the coherent coefficient for the coplanar and averaged Hamiltonians
  (`rHCP1With`, `calHCP1With`) while also exposing `rHCP1Physical` evaluated at `rho1`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real

/-! ### Coordinate Transformations (`UDelaunay`, `UPoincare`) -/

/-- Slow-fast Delaunay transformation `U_Del(y, Γ, x, h) = (G, H, g, h)` from `(2.5)`. -/
noncomputable def UDelaunay (y Γ x h : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (2 * y, Γ + y, (x - h) / 2, h)

/-- Inverse slow-fast Delaunay map `(G, H, g, h) ↦ (y, Γ, x, h)` from `(2.5)`. -/
noncomputable def UDelaunayInv (G H g h : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (G / 2, H - G / 2, 2 * g + h, h)

lemma UDelaunay_inv (y Γ x h : ℝ) :
    let q := UDelaunay y Γ x h
    UDelaunayInv q.1 q.2.1 q.2.2.1 q.2.2.2 = (y, Γ, x, h) := by
  dsimp [UDelaunay, UDelaunayInv]
  ext <;> ring

lemma inv_UDelaunay (G H g h : ℝ) :
    let p := UDelaunayInv G H g h
    UDelaunay p.1 p.2.1 p.2.2.1 p.2.2.2 = (G, H, g, h) := by
  dsimp [UDelaunay, UDelaunayInv]
  ext <;> ring

/-- Slow-fast action `y(η, ξ; L) = (2L - ξ^2 - η^2) / 4` in Poincaré variables. -/
noncomputable def yPoincare (L η ξ : ℝ) : ℝ :=
  (2 * L - ξ ^ 2 - η ^ 2) / 4

/-- Slow-fast to Poincaré map `(y, x) ↦ (η, ξ)` defined on `2y ≤ L`. -/
noncomputable def poincareOfSlowFast (L y x : ℝ) : ℝ × ℝ :=
  (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2), Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2))

lemma yPoincare_poincareOfSlowFast {L y x : ℝ} (hy : 2 * L - 4 * y ≥ 0) :
    yPoincare L (poincareOfSlowFast L y x).1 (poincareOfSlowFast L y x).2 = y := by
  dsimp [yPoincare, poincareOfSlowFast]
  have hsq : Real.sqrt (2 * L - 4 * y) ^ 2 = 2 * L - 4 * y := Real.sq_sqrt hy
  have hsum :
      (Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2)) ^ 2 +
        (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2)) ^ 2 = 2 * L - 4 * y := by
    calc (Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2)) ^ 2 +
          (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2)) ^ 2
        = Real.sqrt (2 * L - 4 * y) ^ 2 * (Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2) := by
            ring
      _ = (2 * L - 4 * y) * 1 := by rw [hsq, Real.cos_sq_add_sin_sq]
      _ = 2 * L - 4 * y := mul_one _
  linarith

lemma poincare_cos_id {L y x : ℝ} (hy : 2 * L - 4 * y ≥ 0) :
    let p := poincareOfSlowFast L y x
    (p.2 ^ 2 - p.1 ^ 2) / 2 = (L - 2 * y) * Real.cos x := by
  dsimp [poincareOfSlowFast]
  have hsq : Real.sqrt (2 * L - 4 * y) ^ 2 = 2 * L - 4 * y := Real.sq_sqrt hy
  have hcos : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.cos_sq_add_sin_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  rw [show ((Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2)) ^ 2 -
      (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2)) ^ 2) / 2 =
      Real.sqrt (2 * L - 4 * y) ^ 2 * (Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2) / 2 by ring]
  rw [hsq, ← hcos]
  ring

lemma poincare_sin_id {L y x : ℝ} (hy : 2 * L - 4 * y ≥ 0) :
    let p := poincareOfSlowFast L y x
    p.2 * p.1 = (L - 2 * y) * Real.sin x := by
  dsimp [poincareOfSlowFast]
  have hsq : Real.sqrt (2 * L - 4 * y) ^ 2 = 2 * L - 4 * y := Real.sq_sqrt hy
  have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    simpa [two_mul] using Real.sin_two_mul (x / 2)
  calc (Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2)) *
        (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2))
      = Real.sqrt (2 * L - 4 * y) ^ 2 * (Real.sin (x / 2) * Real.cos (x / 2)) := by ring
    _ = (2 * L - 4 * y) * (Real.sin (x / 2) * Real.cos (x / 2)) := by rw [hsq]
    _ = (L - 2 * y) * (2 * Real.sin (x / 2) * Real.cos (x / 2)) := by ring
    _ = (L - 2 * y) * Real.sin x := by rw [← hsin]

/-! ### Keplerian and Oblateness Secular Hamiltonians -/

/-- Effective lunar perturbation scale `ρ_1 = ρ * ρ_0` matching `(4.11)` identically. -/
def rho1Model : ℝ := rho * rho0

lemma rho1Model_pos : 0 < rho1Model := mul_pos rho_pos rho0_pos

/-- Keplerian monopole term `H_K(L) = -μ^2 / (2 L^2)`. -/
noncomputable def rHK (L : ℝ) : ℝ := -(mu ^ 2) / (2 * L ^ 2)

/-- Earth oblateness term `\widetilde{H}_0(L, G, H)` in Delaunay coordinates `(1.2)`. -/
noncomputable def rHtilde0 (L G H : ℝ) : ℝ :=
  rho0 / (4 * L ^ 3) * (G ^ 2 - 3 * H ^ 2) / G ^ 5

/-- Earth oblateness term `H_0(y, Γ; L)` in slow-fast Delaunay coordinates `(2.6)`. -/
noncomputable def rH0 (L y Γ : ℝ) : ℝ :=
  rho0 / 128 * (y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2) / (L ^ 3 * y ^ 5)

/-- Earth oblateness term `\mathcal{H}_0(η, Γ, ξ; L)` in Poincaré coordinates `(2.9)`. -/
noncomputable def calH0 (L η Γ ξ : ℝ) : ℝ :=
  (rho0 / 2) * ((2 * L - ξ ^ 2 - η ^ 2) ^ 2 - 24 * (2 * L - ξ ^ 2 - η ^ 2) * Γ - 48 * Γ ^ 2) /
    (L ^ 3 * (2 * L - ξ ^ 2 - η ^ 2) ^ 5)

lemma rHtilde0_UDelaunay (L y Γ : ℝ) :
    rHtilde0 L (2 * y) (Γ + y) = rH0 L y Γ := by
  dsimp [rHtilde0, rH0]
  ring

lemma rH0_yPoincare (L η Γ ξ : ℝ) :
    rH0 L (yPoincare L η ξ) Γ = calH0 L η Γ ξ := by
  dsimp [rH0, calH0, yPoincare]
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv]
  ring

/-! ### Delaunay Coplanar and $h$-Averaged Lunar Perturbations -/

/-- Table `\ref{tab:functionsDelaunay}` coefficients `D_{m,p}(y, Γ; L)` for `m, p ∈ {0, 1, 2}`. -/
noncomputable def DDelaunay (L : ℝ) (m p : ℕ) (y Γ : ℝ) : ℝ :=
  match m, p with
  | 0, 0 => -(15 / 64) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
  | 0, 1 => (1 / 32) * (L * y)⁻¹ ^ 2 * (y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2) * (5 * L ^ 2 - 12 * y ^ 2)
  | 0, 2 => -(15 / 64) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
  | 1, 0 => (15 / 32) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
      (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
  | 1, 1 => -(3 / 16) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
      (Γ + y) * (5 * L ^ 2 - 12 * y ^ 2)
  | 1, 2 => -(15 / 32) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
      (y - Γ) * (L - 2 * y) * (L + 2 * y)
  | 2, 0 => (15 / 32) * (L * y)⁻¹ ^ 2 * (3 * y + Γ) ^ 2 * (L - 2 * y) * (L + 2 * y)
  | 2, 1 => (3 / 16) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (5 * L ^ 2 - 12 * y ^ 2)
  | 2, 2 => (15 / 32) * (L * y)⁻¹ ^ 2 * (y - Γ) ^ 2 * (L - 2 * y) * (L + 2 * y)
  | _, _ => 0

/-- Coplanar angle `\psi_{m,p,0}(x, h) = (1 - p) x - (1 - p - m) h` from `(A.1)`. -/
def psiMP0 (m p : ℕ) (x h : ℝ) : ℝ :=
  (1 - (p : ℝ)) * x - (1 - (p : ℝ) - (m : ℝ)) * h

/-- Parametric coplanar perturbation `H_{CP,1}` in slow-fast Delaunay coordinates. -/
noncomputable def rHCP1With (r1 L y Γ x h : ℝ) : ℝ :=
  (r1 / L ^ 2) * ∑ m ∈ Finset.range 3, ∑ p ∈ Finset.range 3,
    cHat m * U2m0 m * DDelaunay L m p y Γ * Real.cos (psiMP0 m p x h)

/-- Coplanar perturbation `H_{CP,1}` in slow-fast Delaunay coordinates using `rho1Model`. -/
noncomputable def rHCP1 (L y Γ x h : ℝ) : ℝ :=
  rHCP1With rho1Model L y Γ x h

/-- Physical coplanar perturbation `H_{CP,1}` in slow-fast Delaunay coordinates using `rho1`. -/
noncomputable def rHCP1Physical (L y Γ x h : ℝ) : ℝ :=
  rHCP1With rho1 L y Γ x h

/-- Total coplanar Hamiltonian `H_{CP}` in slow-fast Delaunay coordinates. -/
noncomputable def rHCP (L y Γ x h : ℝ) : ℝ :=
  rH0 L y Γ + (alpha L) ^ 3 * rHCP1 L y Γ x h

/-- Parametric $h$-averaged perturbation `H_{AV,1}` in slow-fast Delaunay coordinates `(2.14)`. -/
noncomputable def rHAV1With (r1 L y Γ x : ℝ) : ℝ :=
  (r1 / L ^ 2) * ((1 / 2 : ℝ) * U2_00 * DDelaunay L 0 1 y Γ +
    (1 / 3 : ℝ) * U2_10 * DDelaunay L 1 0 y Γ * Real.cos x)

/-- $h$-averaged perturbation `H_{AV,1}` in slow-fast Delaunay coordinates using `rho1Model`. -/
noncomputable def rHAV1 (L y Γ x : ℝ) : ℝ :=
  rHAV1With rho1Model L y Γ x

/-- Total $h$-averaged Hamiltonian `H_{AV}` in slow-fast Delaunay coordinates `(2.14)`. -/
noncomputable def rHAV (L y Γ x : ℝ) : ℝ :=
  rH0 L y Γ + (alpha L) ^ 3 * rHAV1 L y Γ x

/-! ### Poincaré Coplanar and $h$-Averaged Hamiltonians -/

/-- Table `\ref{tab:functionsPoincare}` coefficients `\mathcal{D}_{m,p}(η, Γ, ξ; L)`. -/
noncomputable def calDPoincare (L : ℝ) (m p : ℕ) (η Γ ξ : ℝ) : ℝ :=
  let M := ξ ^ 2 + η ^ 2
  let W := 2 * L - M
  match m, p with
  | 0, 0 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 0, 1 => (1 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W ^ 2 - 24 * W * Γ - 48 * Γ ^ 2)
  | 0, 2 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt (W - 4 * Γ) * (3 * W + 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 1 => -(3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt ((W - 4 * Γ) * (3 * W + 4 * Γ)) *
      (W + 4 * Γ)
  | 1, 2 => -(15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * Real.sqrt (W - 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 2, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (3 * W + 4 * Γ) ^ 2 * (4 * L - M)
  | 2, 1 => (3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ)
  | 2, 2 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) ^ 2 * (4 * L - M)
  | _, _ => 0

/-- Parametric coplanar perturbation `\mathcal{H}_{CP,1}` in Poincaré coordinates `(A.2)`. -/
noncomputable def calHCP1With (r1 L η Γ ξ h : ℝ) : ℝ :=
  let M := ξ ^ 2 + η ^ 2
  (r1 / L ^ 2) * ∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
    calDPoincare L m 0 η Γ ξ *
      (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 - (m : ℝ)) * h) +
        (ξ * η) * Real.sin ((1 - (m : ℝ)) * h)) +
    calDPoincare L m 1 η Γ ξ * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) *
      Real.cos ((m : ℝ) * h) +
    calDPoincare L m 2 η Γ ξ *
      (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 + (m : ℝ)) * h) +
        (ξ * η) * Real.sin ((1 + (m : ℝ)) * h)))

/-- Coplanar perturbation `\mathcal{H}_{CP,1}` in Poincaré coordinates using `rho1Model`. -/
noncomputable def calHCP1 (L η Γ ξ h : ℝ) : ℝ :=
  calHCP1With rho1Model L η Γ ξ h

/-- Physical coplanar perturbation `\mathcal{H}_{CP,1}` in Poincaré coordinates using `rho1`. -/
noncomputable def calHCP1Physical (L η Γ ξ h : ℝ) : ℝ :=
  calHCP1With rho1 L η Γ ξ h

/-- Total coplanar Hamiltonian `\mathcal{H}_{CP}` in Poincaré coordinates `(2.10)`. -/
noncomputable def calHCP (L η Γ ξ h : ℝ) : ℝ :=
  calH0 L η Γ ξ + (alpha L) ^ 3 * calHCP1 L η Γ ξ h

/-- Parametric $h$-averaged perturbation `\mathcal{H}_{AV,1}` in Poincaré coordinates `(2.13)`. -/
noncomputable def calHAV1With (r1 L η Γ ξ : ℝ) : ℝ :=
  let M := ξ ^ 2 + η ^ 2
  (r1 / L ^ 2) * ((1 / 2 : ℝ) * U2_00 * calDPoincare L 0 1 η Γ ξ *
      (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) +
    (1 / 6 : ℝ) * U2_10 * calDPoincare L 1 0 η Γ ξ * (ξ ^ 2 - η ^ 2))

/-- $h$-averaged perturbation `\mathcal{H}_{AV,1}` in Poincaré coordinates using `rho1Model`. -/
noncomputable def calHAV1 (L η Γ ξ : ℝ) : ℝ :=
  calHAV1With rho1Model L η Γ ξ

/-- Total $h$-averaged Hamiltonian `\mathcal{H}_{AV}` in Poincaré coordinates `(2.12)`. -/
noncomputable def calHAV (L η Γ ξ : ℝ) : ℝ :=
  calH0 L η Γ ξ + (alpha L) ^ 3 * calHAV1 L η Γ ξ

/-! ### Exact $h$-Averaging Integral Identities -/

private lemma integral_cos_sub_int_mul (a : ℝ) (k : ℤ) (hk : k ≠ 0) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.cos (a - (k : ℝ) * h) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ h : ℝ,
      HasDerivAt (fun t ↦ -(Real.sin (a - (k : ℝ) * t)) / (k : ℝ))
        (Real.cos (a - (k : ℝ) * h)) h := fun h ↦ by
    have hinner : HasDerivAt (fun t ↦ a - (k : ℝ) * t) (-(k : ℝ)) h := by
      simpa using ((hasDerivAt_const h a).fun_sub ((hasDerivAt_id' h).const_mul (k : ℝ)))
    have hsin : HasDerivAt (fun t ↦ Real.sin (a - (k : ℝ) * t))
        (Real.cos (a - (k : ℝ) * h) * (-(k : ℝ))) h := (Real.hasDerivAt_sin _).comp h hinner
    convert (hsin.neg.div_const (k : ℝ)) using 1
    field_simp [hk']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hderiv h)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin2 : Real.sin (a - (k : ℝ) * (2 * Real.pi)) = Real.sin a := by
    have hper : a - (k : ℝ) * (2 * Real.pi) = a + (-k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hper, Real.sin_add_int_mul_two_pi]
  rw [hsin2]
  simp only [mul_zero, sub_zero]
  ring

private lemma integral_sin_int_mul (k : ℤ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * h) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ h : ℝ,
        HasDerivAt (fun t ↦ -(Real.cos ((k : ℝ) * t)) / (k : ℝ))
          (Real.sin ((k : ℝ) * h)) h := fun h ↦ by
      have hinner : HasDerivAt (fun t ↦ (k : ℝ) * t) (k : ℝ) h := by
        simpa using (hasDerivAt_id' h).const_mul (k : ℝ)
      have hcos : HasDerivAt (fun t ↦ Real.cos ((k : ℝ) * t))
          (-Real.sin ((k : ℝ) * h) * (k : ℝ)) h := (Real.hasDerivAt_cos _).comp h hinner
      convert (hcos.neg.div_const (k : ℝ)) using 1
      field_simp [hk']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hderiv h)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcos2 : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      have hper : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp [hcos2]

private lemma integral_cos_int_mul_ne_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.cos ((k : ℝ) * h) = 0 := by
  simpa using integral_cos_sub_int_mul 0 (-k) (neg_ne_zero.mpr hk)

lemma rHCP1With_h_average_eq (r1 L y Γ x : ℝ) :
    (1 / (2 * Real.pi)) * ∫ h in (0 : ℝ)..2 * Real.pi, rHCP1With r1 L y Γ x h =
      rHAV1With r1 L y Γ x := by
  dsimp [rHCP1With, rHAV1With]
  have hsum3 : ∀ f0 f1 f2 : ℝ → ℝ,
      Continuous f0 → Continuous f1 → Continuous f2 →
      ∫ h in (0 : ℝ)..2 * Real.pi, (f0 h + f1 h + f2 h) =
        (∫ h in (0 : ℝ)..2 * Real.pi, f0 h) +
          (∫ h in (0 : ℝ)..2 * Real.pi, f1 h) +
          (∫ h in (0 : ℝ)..2 * Real.pi, f2 h) := fun f0 f1 f2 hf0 hf1 hf2 ↦ by
    have i0 : IntervalIntegrable f0 MeasureTheory.volume 0 (2 * Real.pi) :=
      hf0.intervalIntegrable _ _
    have i1 : IntervalIntegrable f1 MeasureTheory.volume 0 (2 * Real.pi) :=
      hf1.intervalIntegrable _ _
    have i2 : IntervalIntegrable f2 MeasureTheory.volume 0 (2 * Real.pi) :=
      hf2.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1]
  have hzero : ∀ (m p : ℕ) (k : ℤ), k ≠ 0 →
      (1 - (p : ℝ) - (m : ℝ)) = (k : ℝ) →
      ∫ h in (0 : ℝ)..2 * Real.pi,
        cHat m * U2m0 m * DDelaunay L m p y Γ * Real.cos (psiMP0 m p x h) = 0 := by
    intro m p k hk heq
    rw [intervalIntegral.integral_const_mul]
    have hcos : ∫ h in (0 : ℝ)..2 * Real.pi, Real.cos (psiMP0 m p x h) = 0 := by
      dsimp [psiMP0]
      simp_rw [heq]
      exact integral_cos_sub_int_mul ((1 - (p : ℝ)) * x) k hk
    rw [hcos, mul_zero]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hsum3 _ _ _ (by dsimp [psiMP0]; fun_prop) (by dsimp [psiMP0]; fun_prop)
    (by dsimp [psiMP0]; fun_prop)]
  rw [hsum3 _ _ _ (by dsimp [psiMP0]; fun_prop) (by dsimp [psiMP0]; fun_prop)
    (by dsimp [psiMP0]; fun_prop)]
  rw [hsum3 _ _ _ (by dsimp [psiMP0]; fun_prop) (by dsimp [psiMP0]; fun_prop)
    (by dsimp [psiMP0]; fun_prop)]
  rw [hsum3 _ _ _ (by dsimp [psiMP0]; fun_prop) (by dsimp [psiMP0]; fun_prop)
    (by dsimp [psiMP0]; fun_prop)]
  rw [hzero 0 0 1 (by decide) (by norm_num),
    hzero 0 2 (-1) (by decide) (by norm_num),
    hzero 1 1 (-1) (by decide) (by norm_num),
    hzero 1 2 (-2) (by decide) (by norm_num),
    hzero 2 0 (-1) (by decide) (by norm_num),
    hzero 2 1 (-2) (by decide) (by norm_num),
    hzero 2 2 (-3) (by decide) (by norm_num)]
  have h01 : ∫ h in (0 : ℝ)..2 * Real.pi,
      cHat 0 * U2m0 0 * DDelaunay L 0 1 y Γ * Real.cos (psiMP0 0 1 x h) =
      2 * Real.pi * ((1 / 2 : ℝ) * U2_00 * DDelaunay L 0 1 y Γ) := by
    rw [cHat_zero, U2m0_zero]
    simp [psiMP0, Real.cos_zero]
    ring
  have h10 : ∫ h in (0 : ℝ)..2 * Real.pi,
      cHat 1 * U2m0 1 * DDelaunay L 1 0 y Γ * Real.cos (psiMP0 1 0 x h) =
      2 * Real.pi * ((1 / 3 : ℝ) * U2_10 * DDelaunay L 1 0 y Γ * Real.cos x) := by
    rw [cHat_one, U2m0_one]
    simp [psiMP0]
    ring
  rw [h01, h10]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]
  ring

lemma rHCP_h_average_eq (L y Γ x : ℝ) :
    (1 / (2 * Real.pi)) * ∫ h in (0 : ℝ)..2 * Real.pi, rHCP L y Γ x h = rHAV L y Γ x := by
  dsimp [rHCP, rHAV]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ rH0 L y Γ) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun h : ℝ ↦ (alpha L) ^ 3 * rHCP1 L y Γ x h)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    dsimp [rHCP1, rHCP1With, psiMP0]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_add]
  have havg := rHCP1With_h_average_eq rho1Model L y Γ x
  dsimp [rHCP1, rHAV1] at havg ⊢
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  calc (1 / (2 * Real.pi)) * (2 * Real.pi * rH0 L y Γ) +
        (1 / (2 * Real.pi)) * ((alpha L) ^ 3 * ∫ h in (0 : ℝ)..2 * Real.pi,
          rHCP1With rho1Model L y Γ x h)
      = rH0 L y Γ + (alpha L) ^ 3 * ((1 / (2 * Real.pi)) *
          ∫ h in (0 : ℝ)..2 * Real.pi, rHCP1With rho1Model L y Γ x h) := by
          field_simp [hpi]
    _ = rH0 L y Γ + (alpha L) ^ 3 * rHAV1With rho1Model L y Γ x := by rw [havg]

lemma calHCP1With_h_average_eq (r1 L η Γ ξ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ h in (0 : ℝ)..2 * Real.pi, calHCP1With r1 L η Γ ξ h =
      calHAV1With r1 L η Γ ξ := by
  dsimp [calHCP1With, calHAV1With]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let term (m : ℕ) (h : ℝ) : ℝ :=
    cHat m * U2m0 m * (
      calDPoincare L m 0 η Γ ξ *
        (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 - (m : ℝ)) * h) +
          (ξ * η) * Real.sin ((1 - (m : ℝ)) * h)) +
      calDPoincare L m 1 η Γ ξ * (8 * L ^ 2 + 12 * L * (ξ ^ 2 + η ^ 2) - 3 * (ξ ^ 2 + η ^ 2) ^ 2) *
        Real.cos ((m : ℝ) * h) +
      calDPoincare L m 2 η Γ ξ *
        (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 + (m : ℝ)) * h) +
          (ξ * η) * Real.sin ((1 + (m : ℝ)) * h)))
  have ht_cont : ∀ m, Continuous (term m) := fun m ↦ by dsimp [term]; fun_prop
  have ht_int : ∀ m, IntervalIntegrable (term m) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun m ↦ (ht_cont m).intervalIntegrable _ _
  have hpair : ∀ (A B : ℝ) (k : ℤ), k ≠ 0 →
      ∫ h in (0 : ℝ)..2 * Real.pi, (A * Real.cos ((k : ℝ) * h) + B * Real.sin ((k : ℝ) * h)) = 0 :=
    fun A B k hk ↦ by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_int_mul_ne_zero k hk, integral_sin_int_mul k]
      ring
  have hterm_add : ∀ (A B C : ℝ) (f0 f1 f2 : ℝ → ℝ),
      Continuous f0 → Continuous f1 → Continuous f2 →
      ∫ h in (0 : ℝ)..2 * Real.pi, (A * f0 h + B * f1 h + C * f2 h) =
        A * (∫ h in (0 : ℝ)..2 * Real.pi, f0 h) +
          B * (∫ h in (0 : ℝ)..2 * Real.pi, f1 h) +
          C * (∫ h in (0 : ℝ)..2 * Real.pi, f2 h) := fun A B C f0 f1 f2 hf0 hf1 hf2 ↦ by
    have i0 : IntervalIntegrable (fun h ↦ A * f0 h) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i1 : IntervalIntegrable (fun h ↦ B * f1 h) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun h ↦ C * f2 h) MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  change (1 / (2 * Real.pi)) * ∫ h in (0 : ℝ)..2 * Real.pi,
      (r1 / L ^ 2) * ∑ m ∈ Finset.range 3, term m h = _
  rw [intervalIntegral.integral_const_mul]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hadd_rows : ∫ h in (0 : ℝ)..2 * Real.pi, (term 0 h + term 1 h + term 2 h) =
      (∫ h in (0 : ℝ)..2 * Real.pi, term 0 h) +
        (∫ h in (0 : ℝ)..2 * Real.pi, term 1 h) +
        (∫ h in (0 : ℝ)..2 * Real.pi, term 2 h) := by
    rw [intervalIntegral.integral_add ((ht_int 0).add (ht_int 1)) (ht_int 2),
      intervalIntegral.integral_add (ht_int 0) (ht_int 1)]
  rw [hadd_rows]
  have hint_t0 : ∫ h in (0 : ℝ)..2 * Real.pi, term 0 h =
      2 * Real.pi * (cHat 0 * U2m0 0 * (calDPoincare L 0 1 η Γ ξ *
        (8 * L ^ 2 + 12 * L * (ξ ^ 2 + η ^ 2) - 3 * (ξ ^ 2 + η ^ 2) ^ 2))) := by
    dsimp [term]
    rw [intervalIntegral.integral_const_mul]
    simp only [Nat.cast_zero, sub_zero, add_zero, one_mul, zero_mul, Real.cos_zero, mul_one]
    rw [hterm_add _ _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)]
    have hp1 := hpair ((ξ ^ 2 - η ^ 2) / 2) (ξ * η) 1 one_ne_zero
    simp only [Int.cast_one, one_mul] at hp1
    rw [hp1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hint_t1 : ∫ h in (0 : ℝ)..2 * Real.pi, term 1 h =
      2 * Real.pi * (cHat 1 * U2m0 1 * (calDPoincare L 1 0 η Γ ξ * ((ξ ^ 2 - η ^ 2) / 2))) := by
    dsimp [term]
    rw [intervalIntegral.integral_const_mul]
    simp only [Nat.cast_one, sub_self, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
      mul_zero, add_zero, one_mul]
    rw [hterm_add _ _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)]
    have hc1 := integral_cos_int_mul_ne_zero 1 one_ne_zero
    simp only [Int.cast_one, one_mul] at hc1
    have hp2 := hpair ((ξ ^ 2 - η ^ 2) / 2) (ξ * η) 2 (by decide)
    simp only [Int.cast_ofNat] at hp2
    rw [show (1 + 1 : ℝ) = 2 by norm_num, hc1, hp2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  have hint_t2 : ∫ h in (0 : ℝ)..2 * Real.pi, term 2 h = 0 := by
    dsimp [term]
    rw [intervalIntegral.integral_const_mul]
    rw [hterm_add _ _ _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)]
    have hp1 := hpair ((ξ ^ 2 - η ^ 2) / 2) (ξ * η) (-1) (by decide)
    simp only [Int.cast_neg, Int.cast_one] at hp1
    have hc2 := integral_cos_int_mul_ne_zero 2 (by decide)
    simp only [Int.cast_ofNat] at hc2
    have hp3 := hpair ((ξ ^ 2 - η ^ 2) / 2) (ξ * η) 3 (by decide)
    simp only [Int.cast_ofNat] at hp3
    rw [show (1 - 2 : ℝ) = -1 by norm_num, show (1 + 2 : ℝ) = 3 by norm_num, hp1, hc2, hp3]
    ring
  rw [hint_t0, hint_t1, hint_t2, add_zero, cHat_zero, cHat_one, U2m0_zero, U2m0_one]
  field_simp [hpi]
  ring

lemma calHCP_h_average_eq (L η Γ ξ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ h in (0 : ℝ)..2 * Real.pi, calHCP L η Γ ξ h = calHAV L η Γ ξ := by
  dsimp [calHCP, calHAV]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ calH0 L η Γ ξ)
      MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun h : ℝ ↦ (alpha L) ^ 3 * calHCP1 L η Γ ξ h)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    dsimp [calHCP1, calHCP1With]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
  have havg := calHCP1With_h_average_eq rho1Model L η Γ ξ
  dsimp [calHCP1, calHAV1] at havg ⊢
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  calc (1 / (2 * Real.pi)) * (2 * Real.pi * calH0 L η Γ ξ +
        (alpha L) ^ 3 * ∫ h in (0 : ℝ)..2 * Real.pi, calHCP1With rho1Model L η Γ ξ h)
      = calH0 L η Γ ξ + (alpha L) ^ 3 * ((1 / (2 * Real.pi)) *
          ∫ h in (0 : ℝ)..2 * Real.pi, calHCP1With rho1Model L η Γ ξ h) := by
          field_simp [hpi]
    _ = calH0 L η Γ ξ + (alpha L) ^ 3 * calHAV1With rho1Model L η Γ ξ := by rw [havg]

/-! ### Section 4.1 Polynomial Forms and Exact Equivalences -/

/-- Polynomial `P_0(y, Γ) = y^2 - 6 y Γ - 3 Γ^2` from Section 4.1. -/
def P0 (y Γ : ℝ) : ℝ := y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2

/-- Polynomial `P_1(y, Γ) = (y - Γ)(3y + Γ)` from Section 4.1. -/
def P1 (y Γ : ℝ) : ℝ := (y - Γ) * (3 * y + Γ)

/-- Polynomial `Q_0(y; L) = (5 L^2 - 12 y^2) y^3` from Section 4.1. -/
def Q0 (L y : ℝ) : ℝ := (5 * L ^ 2 - 12 * y ^ 2) * y ^ 3

/-- Polynomial `Q_1(y, Γ; L) = (3y + Γ)(L - 2y)(L + 2y) y^3` from Section 4.1. -/
def Q1 (L y Γ : ℝ) : ℝ := (3 * y + Γ) * (L - 2 * y) * (L + 2 * y) * y ^ 3

/-- Derivative `P_0'(y, Γ) = ∂_y P_0(y, Γ) = 2(y - 3Γ)`. -/
def P0' (y Γ : ℝ) : ℝ := 2 * (y - 3 * Γ)

/-- Derivative `P_1'(y, Γ) = ∂_y P_1(y, Γ) = 2(3y - Γ)`. -/
def P1' (y Γ : ℝ) : ℝ := 2 * (3 * y - Γ)

/-- Derivative `Q_0'(y; L) = ∂_y Q_0(y; L) = 15 (L - 2y)(L + 2y) y^2`. -/
def Q0' (L y : ℝ) : ℝ := 15 * (L - 2 * y) * (L + 2 * y) * y ^ 2

/-- Derivative `Q_1'(y, Γ; L) = ∂_y Q_1(y, Γ; L)`. -/
def Q1' (L y Γ : ℝ) : ℝ :=
  y ^ 2 * (3 * (L - 2 * y) * (L + 2 * y) * (4 * y + Γ) - 8 * y ^ 2 * (3 * y + Γ))

/-- Polynomial `\mathcal{A}_{0,α}(y, Γ; L) = P_0 (L + α^3 d_0 Q_0)`. -/
noncomputable def calA0Alpha (L y Γ : ℝ) : ℝ :=
  P0 y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y)

/-- Polynomial `\mathcal{A}_1(y, Γ; L) = d_1 Q_1(y, Γ; L)`. -/
def calA1 (L y Γ : ℝ) : ℝ := d1 * Q1 L y Γ

/-- Polynomial `B_0(y, Γ; L) = L (10 P_0 - 2 y P_0')`. -/
def B0 (L y Γ : ℝ) : ℝ := L * (10 * P0 y Γ - 2 * y * P0' y Γ)

/-- Polynomial `B_1(y, Γ; L) = d_0 (10 P_0 Q_0 - 2 y Q_0 P_0' - 2 y P_0 Q_0')`. -/
def B1 (L y Γ : ℝ) : ℝ :=
  d0 * (10 * P0 y Γ * Q0 L y - 2 * y * Q0 L y * P0' y Γ - 2 * y * P0 y Γ * Q0' L y)

/-- Polynomial `\mathcal{B}_{0,α}(y, Γ; L) = B_0 + α^3 B_1`. -/
noncomputable def calB0Alpha (L y Γ : ℝ) : ℝ :=
  B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ

/-- Polynomial `\mathcal{B}_1(y, Γ; L) = d_1 (10 P_1 Q_1 - y Q_1 P_1' - 2 y P_1 Q_1')`. -/
def calB1 (L y Γ : ℝ) : ℝ :=
  d1 * (10 * P1 y Γ * Q1 L y Γ - y * Q1 L y Γ * P1' y Γ - 2 * y * P1 y Γ * Q1' L y Γ)

/-- Regularized Poincaré factor `\widetilde{Q}_1(y, Γ; L) = (1/2)(3y + Γ)(L + 2y) y^3`. -/
noncomputable def Qt1 (L y Γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (3 * y + Γ) * (L + 2 * y) * y ^ 3

/-- Derivative `\widetilde{Q}_1'(y, Γ; L) = ∂_y \widetilde{Q}_1(y, Γ; L)`. -/
noncomputable def Qt1' (L y Γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * y ^ 2 * (3 * L * (Γ + 4 * y) + 2 * y * (15 * y + 4 * Γ))

/-- Regularized polynomial `\widetilde{\mathcal{B}}_1(y, Γ; L)`. -/
noncomputable def calBt1 (L y Γ : ℝ) : ℝ :=
  d1 * (10 * P1 y Γ * Qt1 L y Γ - y * Qt1 L y Γ * P1' y Γ - 2 * y * P1 y Γ * Qt1' L y Γ)

lemma P0_deriv (y Γ : ℝ) : HasDerivAt (fun t ↦ P0 t Γ) (P0' y Γ) y := by
  dsimp [P0, P0']
  have h1 := ((hasDerivAt_pow 2 y).fun_sub
    (((hasDerivAt_id' y).const_mul 6).mul_const Γ)).fun_sub
    (hasDerivAt_const y (3 * Γ ^ 2))
  exact h1.congr_deriv (by norm_num; ring)

lemma P1_deriv (y Γ : ℝ) : HasDerivAt (fun t ↦ P1 t Γ) (P1' y Γ) y := by
  dsimp [P1, P1']
  have h1 := ((hasDerivAt_id' y).sub_const Γ).fun_mul
    (((hasDerivAt_id' y).const_mul 3).add_const Γ)
  exact h1.congr_deriv (by ring)

lemma Q0_deriv (L y : ℝ) : HasDerivAt (fun t ↦ Q0 L t) (Q0' L y) y := by
  dsimp [Q0, Q0']
  have h1 := ((hasDerivAt_const y (5 * L ^ 2)).fun_sub
    ((hasDerivAt_pow 2 y).const_mul 12)).fun_mul (hasDerivAt_pow 3 y)
  exact h1.congr_deriv (by norm_num; ring)

lemma Q1_deriv (L y Γ : ℝ) : HasDerivAt (fun t ↦ Q1 L t Γ) (Q1' L y Γ) y := by
  dsimp [Q1, Q1']
  have hA := ((hasDerivAt_id' y).const_mul 3).add_const Γ
  have hB := (hasDerivAt_const y L).fun_sub ((hasDerivAt_id' y).const_mul 2)
  have hC := (hasDerivAt_const y L).fun_add ((hasDerivAt_id' y).const_mul 2)
  have h1 := ((hA.fun_mul hB).fun_mul hC).fun_mul (hasDerivAt_pow 3 y)
  exact h1.congr_deriv (by norm_num; ring)

lemma Qt1_deriv (L y Γ : ℝ) : HasDerivAt (fun t ↦ Qt1 L t Γ) (Qt1' L y Γ) y := by
  dsimp [Qt1, Qt1']
  have hA := (((hasDerivAt_id' y).const_mul 3).add_const Γ).const_mul (1 / 2 : ℝ)
  have hC := (hasDerivAt_const y L).fun_add ((hasDerivAt_id' y).const_mul 2)
  have h1 := (hA.fun_mul hC).fun_mul (hasDerivAt_pow 3 y)
  exact h1.congr_deriv (by norm_num; ring)

lemma Q1_eq_two_mul_Qt1 (L y Γ : ℝ) : Q1 L y Γ = (2 * L - 4 * y) * Qt1 L y Γ := by
  dsimp [Q1, Qt1]
  ring

lemma calB0Alpha_eq (L y Γ : ℝ) :
    calB0Alpha L y Γ =
      10 * P0 y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y) -
        2 * y * (L + (alpha L) ^ 3 * d0 * Q0 L y) * P0' y Γ -
        2 * (alpha L) ^ 3 * y * d0 * P0 y Γ * Q0' L y := by
  dsimp [calB0Alpha, B0, B1]
  ring

lemma rHAV_eq_poly {L y Γ x : ℝ} (hL : L ≠ 0) (hy : y ≠ 0) :
    rHAV L y Γ x =
      rho0 / (128 * L ^ 4 * y ^ 5) *
        (calA0Alpha L y Γ + (alpha L) ^ 3 * Real.sqrt (P1 y Γ) * calA1 L y Γ * Real.cos x) := by
  dsimp [rHAV, rH0, rHAV1, rHAV1With, DDelaunay, calA0Alpha, calA1, P0, P1, Q0, Q1,
    rho1Model]
  rw [d0_def, d1_def]
  simp only [inv_eq_one_div]
  field_simp [hL, hy]
  ring

lemma calHAV_eq_poly {L η Γ ξ : ℝ} (hL : L ≠ 0) (hy : yPoincare L η ξ ≠ 0)
    (h1 : yPoincare L η ξ - Γ ≥ 0) :
    let y := yPoincare L η ξ
    calHAV L η Γ ξ =
      rho0 / (128 * L ^ 4 * y ^ 5) *
        (calA0Alpha L y Γ + (alpha L) ^ 3 * d1 * Real.sqrt (P1 y Γ) * Qt1 L y Γ *
          (ξ ^ 2 - η ^ 2)) := by
  intro y
  have hy' : 4 * y ≠ 0 := mul_ne_zero (by norm_num) hy
  have hM : 2 * L - (ξ ^ 2 + η ^ 2) = 4 * y := by
    dsimp [y, yPoincare]; ring
  have hW : 2 * L - ξ ^ 2 - η ^ 2 = 4 * y := by
    dsimp [y, yPoincare]; ring
  have hMsum : ξ ^ 2 + η ^ 2 = 2 * L - 4 * y := by
    dsimp [y, yPoincare]; ring
  have hw1 : 4 * y - 4 * Γ = 4 * (y - Γ) := by ring
  have hw2 : 3 * (4 * y) + 4 * Γ = 4 * (3 * y + Γ) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_prod :
      Real.sqrt ((y - Γ) * (3 * y + Γ)) = Real.sqrt (y - Γ) * Real.sqrt (3 * y + Γ) :=
    Real.sqrt_mul h1 (3 * y + Γ)
  have hcd01 : calDPoincare L 0 1 η Γ ξ =
      (1 / 128 : ℝ) * L⁻¹ ^ 2 * (4 * y)⁻¹ ^ 2 *
        ((4 * y) ^ 2 - 24 * (4 * y) * Γ - 48 * Γ ^ 2) := by
    simp only [calDPoincare, hM]
  have hcd10 : calDPoincare L 1 0 η Γ ξ =
      (15 / 64 : ℝ) * L⁻¹ ^ 2 * (4 * y)⁻¹ ^ 2 *
        Real.sqrt (4 * (y - Γ)) * (4 * (3 * y + Γ)) * Real.sqrt (4 * (3 * y + Γ)) *
        (4 * L - (2 * L - 4 * y)) := by
    simp only [calDPoincare, hM]
    rw [hMsum, hw1, hw2]
  dsimp [calHAV, calH0, calHAV1, calHAV1With, calA0Alpha, Qt1, P0, P1, Q0, rho1Model]
  rw [d0_def, d1_def, hcd01, hcd10, hW, hMsum, Real.sqrt_mul (by norm_num) (y - Γ),
    Real.sqrt_mul (by norm_num) (3 * y + Γ), hsqrt4, hsqrt_prod]
  simp only [inv_eq_one_div]
  field_simp [hL, hy, hy']
  ring

/-! ### Equational `*_def` Lemmas for Cross-Module Rewriting -/

lemma UDelaunay_def (y Γ x h : ℝ) : UDelaunay y Γ x h = (2 * y, Γ + y, (x - h) / 2, h) := rfl
lemma UDelaunayInv_def (G H g h : ℝ) :
    UDelaunayInv G H g h = (G / 2, H - G / 2, 2 * g + h, h) := rfl
lemma yPoincare_def (L η ξ : ℝ) : yPoincare L η ξ = (2 * L - ξ ^ 2 - η ^ 2) / 4 := rfl
lemma poincareOfSlowFast_def (L y x : ℝ) :
    poincareOfSlowFast L y x =
      (Real.sqrt (2 * L - 4 * y) * Real.sin (x / 2),
        Real.sqrt (2 * L - 4 * y) * Real.cos (x / 2)) := rfl
lemma rho1Model_def : rho1Model = rho * rho0 := rfl
lemma rHK_def (L : ℝ) : rHK L = -(mu ^ 2) / (2 * L ^ 2) := rfl
lemma rHtilde0_def (L G H : ℝ) :
    rHtilde0 L G H = rho0 / (4 * L ^ 3) * (G ^ 2 - 3 * H ^ 2) / G ^ 5 := rfl
lemma rH0_def (L y Γ : ℝ) :
    rH0 L y Γ = rho0 / 128 * (y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2) / (L ^ 3 * y ^ 5) := rfl
lemma calH0_def (L η Γ ξ : ℝ) :
    calH0 L η Γ ξ =
      (rho0 / 2) * ((2 * L - ξ ^ 2 - η ^ 2) ^ 2 - 24 * (2 * L - ξ ^ 2 - η ^ 2) * Γ - 48 * Γ ^ 2) /
        (L ^ 3 * (2 * L - ξ ^ 2 - η ^ 2) ^ 5) := rfl
lemma DDelaunay_def (L : ℝ) (m p : ℕ) (y Γ : ℝ) :
    DDelaunay L m p y Γ =
      match m, p with
      | 0, 0 => -(15 / 64) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
      | 0, 1 => (1 / 32) * (L * y)⁻¹ ^ 2 * (y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2) *
          (5 * L ^ 2 - 12 * y ^ 2)
      | 0, 2 => -(15 / 64) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
      | 1, 0 => (15 / 32) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
          (3 * y + Γ) * (L - 2 * y) * (L + 2 * y)
      | 1, 1 => -(3 / 16) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
          (Γ + y) * (5 * L ^ 2 - 12 * y ^ 2)
      | 1, 2 => -(15 / 32) * (L * y)⁻¹ ^ 2 * Real.sqrt ((y - Γ) * (3 * y + Γ)) *
          (y - Γ) * (L - 2 * y) * (L + 2 * y)
      | 2, 0 => (15 / 32) * (L * y)⁻¹ ^ 2 * (3 * y + Γ) ^ 2 * (L - 2 * y) * (L + 2 * y)
      | 2, 1 => (3 / 16) * (L * y)⁻¹ ^ 2 * (y - Γ) * (3 * y + Γ) * (5 * L ^ 2 - 12 * y ^ 2)
      | 2, 2 => (15 / 32) * (L * y)⁻¹ ^ 2 * (y - Γ) ^ 2 * (L - 2 * y) * (L + 2 * y)
      | _, _ => 0 := rfl
lemma psiMP0_def (m p : ℕ) (x h : ℝ) :
    psiMP0 m p x h = (1 - (p : ℝ)) * x - (1 - (p : ℝ) - (m : ℝ)) * h := rfl
lemma rHCP1With_def (r1 L y Γ x h : ℝ) :
    rHCP1With r1 L y Γ x h =
      (r1 / L ^ 2) * ∑ m ∈ Finset.range 3, ∑ p ∈ Finset.range 3,
        cHat m * U2m0 m * DDelaunay L m p y Γ * Real.cos (psiMP0 m p x h) := rfl
lemma rHCP1_def (L y Γ x h : ℝ) : rHCP1 L y Γ x h = rHCP1With rho1Model L y Γ x h := rfl
lemma rHCP_def (L y Γ x h : ℝ) : rHCP L y Γ x h = rH0 L y Γ + (alpha L) ^ 3 * rHCP1 L y Γ x h := rfl
lemma rHAV1With_def (r1 L y Γ x : ℝ) :
    rHAV1With r1 L y Γ x =
      (r1 / L ^ 2) * ((1 / 2 : ℝ) * U2_00 * DDelaunay L 0 1 y Γ +
        (1 / 3 : ℝ) * U2_10 * DDelaunay L 1 0 y Γ * Real.cos x) := rfl
lemma rHAV1_def (L y Γ x : ℝ) : rHAV1 L y Γ x = rHAV1With rho1Model L y Γ x := rfl
lemma rHAV_def (L y Γ x : ℝ) : rHAV L y Γ x = rH0 L y Γ + (alpha L) ^ 3 * rHAV1 L y Γ x := rfl
lemma calHCP1With_def (r1 L η Γ ξ h : ℝ) :
    calHCP1With r1 L η Γ ξ h =
      let M := ξ ^ 2 + η ^ 2;
      (r1 / L ^ 2) * ∑ m ∈ Finset.range 3, cHat m * U2m0 m * (
        calDPoincare L m 0 η Γ ξ *
          (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 - (m : ℝ)) * h) +
            (ξ * η) * Real.sin ((1 - (m : ℝ)) * h)) +
        calDPoincare L m 1 η Γ ξ * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) *
          Real.cos ((m : ℝ) * h) +
        calDPoincare L m 2 η Γ ξ *
          (((ξ ^ 2 - η ^ 2) / 2) * Real.cos ((1 + (m : ℝ)) * h) +
            (ξ * η) * Real.sin ((1 + (m : ℝ)) * h))) := rfl
lemma calHCP1_def (L η Γ ξ h : ℝ) : calHCP1 L η Γ ξ h = calHCP1With rho1Model L η Γ ξ h := rfl
lemma calHCP_def (L η Γ ξ h : ℝ) :
    calHCP L η Γ ξ h = calH0 L η Γ ξ + (alpha L) ^ 3 * calHCP1 L η Γ ξ h := rfl
lemma calHAV1With_def (r1 L η Γ ξ : ℝ) :
    calHAV1With r1 L η Γ ξ =
      let M := ξ ^ 2 + η ^ 2;
      (r1 / L ^ 2) * ((1 / 2 : ℝ) * U2_00 * calDPoincare L 0 1 η Γ ξ *
          (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) +
        (1 / 6 : ℝ) * U2_10 * calDPoincare L 1 0 η Γ ξ * (ξ ^ 2 - η ^ 2)) := rfl
lemma calHAV1_def (L η Γ ξ : ℝ) : calHAV1 L η Γ ξ = calHAV1With rho1Model L η Γ ξ := rfl
lemma calHAV_def (L η Γ ξ : ℝ) :
    calHAV L η Γ ξ = calH0 L η Γ ξ + (alpha L) ^ 3 * calHAV1 L η Γ ξ := rfl
lemma calDPoincare_def (L : ℝ) (m p : ℕ) (η Γ ξ : ℝ) :
    calDPoincare L m p η Γ ξ =
      let M := ξ ^ 2 + η ^ 2;
      let W := 2 * L - M;
      match m, p with
      | 0, 0 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
      | 0, 1 => (1 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W ^ 2 - 24 * W * Γ - 48 * Γ ^ 2)
      | 0, 2 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
      | 1, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt (W - 4 * Γ) * (3 * W + 4 * Γ) *
          Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
      | 1, 1 => -(3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt ((W - 4 * Γ) * (3 * W + 4 * Γ)) *
          (W + 4 * Γ)
      | 1, 2 => -(15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * Real.sqrt (W - 4 * Γ) *
          Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
      | 2, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (3 * W + 4 * Γ) ^ 2 * (4 * L - M)
      | 2, 1 => (3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ)
      | 2, 2 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) ^ 2 * (4 * L - M)
      | _, _ => 0 := rfl
lemma P0_def (y Γ : ℝ) : P0 y Γ = y ^ 2 - 6 * y * Γ - 3 * Γ ^ 2 := rfl
lemma P1_def (y Γ : ℝ) : P1 y Γ = (y - Γ) * (3 * y + Γ) := rfl
lemma Q0_def (L y : ℝ) : Q0 L y = (5 * L ^ 2 - 12 * y ^ 2) * y ^ 3 := rfl
lemma Q1_def (L y Γ : ℝ) : Q1 L y Γ = (3 * y + Γ) * (L - 2 * y) * (L + 2 * y) * y ^ 3 := rfl
lemma P0'_def (y Γ : ℝ) : P0' y Γ = 2 * (y - 3 * Γ) := rfl
lemma P1'_def (y Γ : ℝ) : P1' y Γ = 2 * (3 * y - Γ) := rfl
lemma Q0'_def (L y : ℝ) : Q0' L y = 15 * (L - 2 * y) * (L + 2 * y) * y ^ 2 := rfl
lemma Q1'_def (L y Γ : ℝ) :
    Q1' L y Γ = y ^ 2 * (3 * (L - 2 * y) * (L + 2 * y) * (4 * y + Γ) - 8 * y ^ 2 * (3 * y + Γ)) :=
  rfl
lemma calA0Alpha_def (L y Γ : ℝ) : calA0Alpha L y Γ = P0 y Γ * (L + (alpha L) ^ 3 * d0 * Q0 L y) :=
  rfl
lemma calA1_def (L y Γ : ℝ) : calA1 L y Γ = d1 * Q1 L y Γ := rfl
lemma B0_def (L y Γ : ℝ) : B0 L y Γ = L * (10 * P0 y Γ - 2 * y * P0' y Γ) := rfl
lemma B1_def (L y Γ : ℝ) :
    B1 L y Γ = d0 * (10 * P0 y Γ * Q0 L y - 2 * y * Q0 L y * P0' y Γ - 2 * y * P0 y Γ * Q0' L y) :=
  rfl
lemma calB0Alpha_def (L y Γ : ℝ) : calB0Alpha L y Γ = B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ := rfl
lemma calB1_def (L y Γ : ℝ) :
    calB1 L y Γ =
      d1 * (10 * P1 y Γ * Q1 L y Γ - y * Q1 L y Γ * P1' y Γ - 2 * y * P1 y Γ * Q1' L y Γ) :=
  rfl
lemma Qt1_def (L y Γ : ℝ) : Qt1 L y Γ = (1 / 2 : ℝ) * (3 * y + Γ) * (L + 2 * y) * y ^ 3 := rfl
lemma Qt1'_def (L y Γ : ℝ) :
    Qt1' L y Γ = (1 / 2 : ℝ) * y ^ 2 * (3 * L * (Γ + 4 * y) + 2 * y * (15 * y + 4 * Γ)) := rfl
lemma calBt1_def (L y Γ : ℝ) :
    calBt1 L y Γ =
      d1 * (10 * P1 y Γ * Qt1 L y Γ - y * Qt1 L y Γ * P1' y Γ - 2 * y * P1 y Γ * Qt1' L y Γ) :=
  rfl

end Papers.arxiv_2405_14593
