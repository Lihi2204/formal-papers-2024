module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., "A positivity-preserving second-order
scheme for multi-dimensional systems of non-local conservation laws", arXiv:2412.18475v1
(2024-12-24), https://arxiv.org/abs/2412.18475v1. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2412_18475.Grid
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal 2D System Hypotheses, Generalized Minmod MUSCL, and Lax–Friedrichs Schemes

Continuous flux and kernel hypotheses **(H0)**–**(H2)**, continuous nonlocal convolutions,
mean-value increment estimates, `TauCeti.W1p` Sobolev bridge for $W^{1,\infty}(\mathbb{R}^2)$
kernels, generalized `minmod` slope limiter, cell-wise linear MUSCL $\theta$-reconstructions,
discrete midpoint convolutions, first/second-order Lax–Friedrichs schemes, and CFL conditions for
`arXiv:2412.18475v1`.

## Main declarations

- `Papers.arxiv_2412_18475.FluxInput`, `halfTimeDomain`, `partialX`, `partialY`,
  `partialRho`, `gradA`: flux input space and coordinate partial derivatives.
- `Papers.arxiv_2412_18475.NonlocalFluxReg` **(H0)**,
  `NonlocalFluxGrowth` **(H1)**, `KernelReg` **(H2)**, and `exists_w1p_of_kernelReg_component`.
- `Papers.arxiv_2412_18475.fluxDerivRhoNorm`, `kernelDxNorm`, `kernelDyNorm`,
  `kernelSupNorm`, `nonlocalConv`, `integrable_nonlocalConv_term`,
  `integrable_nonlocalConv_nu_term`, `norm_nonlocalConv_le`, `norm_nonlocalConv_nu_le`: genuine
  $L^\infty$ norms, MVT bounds, and continuous nonlocal convolutions.
- `Papers.arxiv_2412_18475.minmodFin`, `minmod3`, `minmod3_mid_eq_minmod`,
  `slopeX`, `slopeY`, `slopeX_half`, `slopeY_half`, `faceXMinus`, `faceXPlus`, `faceYMinus`,
  `faceYPlus`, `faceXMinus_half_eq_musclRightMinus`, `faceXPlus_half_eq_musclLeftPlus`,
  `faceYMinus_half_eq_musclRightMinus`, `faceYPlus_half_eq_musclLeftPlus`, `reconCellPoly`,
  `dx_mul_deriv_reconCellPoly_x`, `dy_mul_deriv_reconCellPoly_y`, `reconCellPoly_right_face`,
  `reconCellPoly_left_face`, `reconCellPoly_top_face`, `reconCellPoly_bottom_face`,
  `cellAvg_reconCellPoly`: generalized minmod, 2D MUSCL linear reconstruction, and $\theta = 1/2$
  specialization to `SlopeLimiter`.
- `Papers.arxiv_2412_18475.convA`, `convB`, `convA_eq_midpoint_diff`,
  `convB_eq_midpoint_diff`, `summable_convA_series`, `summable_convB_series`, `numFluxX`,
  `numFluxY`, `xSweep`, `ySweep`, `eulerStep`, `foStep`, `foState`, `foApprox`, `rk2Stage1`,
  `rk2Stage2`, `soStep`, `soState`, `soApprox`, `CFL2D`, `CFLFO`: discrete convolutions, schemes,
  and CFL bounds.

## Source correspondence

- `final.tex` (`arXiv:2412.18475v1`):
  - Section 2 (lines 330–365): `FluxInput`, `halfTimeDomain`, `nonlocalConv`,
    `integrable_nonlocalConv_term`, `norm_nonlocalConv_le`, `NonlocalFluxReg`,
    `NonlocalFluxGrowth`, `KernelReg`, `kernelDxNorm`, `kernelDyNorm`, `kernelSupNorm`.
  - Section 3 (lines 379–415): `convA`, `convB`, `convA_eq_midpoint_diff`,
    `convB_eq_midpoint_diff`, `summable_convA_series`, `summable_convB_series`, `numFluxX`,
    `numFluxY`, `foStep`, `foState`, `foApprox`.
  - Section 4 (lines 449–498): `minmodFin`, `minmod3`, `slopeX`, `slopeY`, `slopeX_half`,
    `slopeY_half`, `faceXMinus`, `faceXPlus`, `faceYMinus`, `faceYPlus`, `reconCellPoly`,
    `cellAvg_reconCellPoly`, `rk2Stage1`, `rk2Stage2`, `soStep`, `soState`, `soApprox`.
  - Section 5 (lines 503–513, 534–539, 666–676): `xSweep`, `ySweep`, `eulerStep`, `CFL2D`, `CFLFO`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_18475

open MeasureTheory Set NumericalAnalysis.FiniteVolume

/-! ### 1. Flux Input Domain, Partial Derivatives, and Hypotheses **(H0)**–**(H2)** -/

section Hypotheses

/-- Argument tuple `(t, x, y, ρ, A)` for component fluxes $f^k, g^k$. -/
abbrev FluxInput (m : ℕ) : Type :=
  ℝ × ℝ × ℝ × ℝ × (Fin m → ℝ)

/-- Closed half-space domain $\mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R} \times
\mathbb{R}^m$ (`t ≥ 0`). -/
def halfTimeDomain (m : ℕ) : Set (FluxInput m) :=
  Ici (0 : ℝ) ×ˢ univ

theorem halfTimeDomain_def (m : ℕ) :
    halfTimeDomain m = Ici (0 : ℝ) ×ˢ univ := rfl

@[simp, grind =]
theorem mem_halfTimeDomain_iff {m : ℕ} (p : FluxInput m) :
    p ∈ halfTimeDomain m ↔ 0 ≤ p.1 := by
  simp [halfTimeDomain_def]

/-- `halfTimeDomain m` is a `UniqueDiffOn ℝ` set. -/
theorem uniqueDiffOn_halfTimeDomain (m : ℕ) : UniqueDiffOn ℝ (halfTimeDomain m) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Spatial partial derivative $\partial_x \varphi(t, x, y, \rho, A)$. -/
def partialX {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) : ℝ :=
  deriv (fun x' ↦ φ (p.1, x', p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.2.1

/-- Spatial partial derivative $\partial_y \varphi(t, x, y, \rho, A)$. -/
def partialY {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) : ℝ :=
  deriv (fun y' ↦ φ (p.1, p.2.1, y', p.2.2.2.1, p.2.2.2.2)) p.2.2.1

/-- State partial derivative $\partial_\rho \varphi(t, x, y, \rho, A)$. -/
def partialRho {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) : ℝ :=
  deriv (fun ρ' ↦ φ (p.1, p.2.1, p.2.2.1, ρ', p.2.2.2.2)) p.2.2.2.1

/-- Convolution-argument gradient $\nabla_A \varphi(t, x, y, \rho, A) \in \mathbb{R}^m$. -/
def gradA {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) : Fin m → ℝ :=
  fun q ↦ fderiv ℝ (fun A' ↦ φ (p.1, p.2.1, p.2.2.1, p.2.2.2.1, A')) p.2.2.2.2 (Pi.single q 1)

theorem partialX_def {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) :
    partialX φ p = deriv (fun x' ↦ φ (p.1, x', p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.2.1 := rfl

theorem partialY_def {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) :
    partialY φ p = deriv (fun y' ↦ φ (p.1, p.2.1, y', p.2.2.2.1, p.2.2.2.2)) p.2.2.1 := rfl

theorem partialRho_def {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) :
    partialRho φ p = deriv (fun ρ' ↦ φ (p.1, p.2.1, p.2.2.1, ρ', p.2.2.2.2)) p.2.2.2.1 := rfl

theorem gradA_def {m : ℕ} (φ : FluxInput m → ℝ) (p : FluxInput m) (q : Fin m) :
    gradA φ p q =
      fderiv ℝ (fun A' ↦ φ (p.1, p.2.1, p.2.2.1, p.2.2.2.1, A')) p.2.2.2.2 (Pi.single q 1) :=
  rfl

/-- $L^\infty$ norm $\|\partial_\rho \varphi\|_{L^\infty(\mathbb{R}_+ \times \mathbb{R}^2 \times
\mathbb{R} \times \mathbb{R}^m)}$. -/
def fluxDerivRhoNorm {m : ℕ} (φ : FluxInput m → ℝ) : ℝ :=
  (eLpNorm (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m))).toReal

theorem fluxDerivRhoNorm_def {m : ℕ} (φ : FluxInput m → ℝ) :
    fluxDerivRhoNorm φ =
      (eLpNorm (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m))).toReal := rfl

theorem fluxDerivRhoNorm_nonneg {m : ℕ} (φ : FluxInput m → ℝ) : 0 ≤ fluxDerivRhoNorm φ :=
  ENNReal.toReal_nonneg

/-- Kernel $x$-derivative norm $\|\partial_x \boldsymbol{\eta}\| := \max_{q, k}
\|\partial_x \eta^{q,k}\|_{L^\infty(\mathbb{R}^2)}$. -/
def kernelDxNorm {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η p.1 p.2) z (1, 0)) ⊤ volume).toReal)

/-- Kernel $y$-derivative norm $\|\partial_y \boldsymbol{\nu}\| := \max_{q, k}
\|\partial_y \nu^{q,k}\|_{L^\infty(\mathbb{R}^2)}$. -/
def kernelDyNorm {m N : ℕ} [NeZero m] [NeZero N] (ν : Fin m → Fin N → ℝ × ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν p.1 p.2) z (0, 1)) ⊤ volume).toReal)

/-- Kernel $L^\infty$ supremum norm $\max_{q, k} \|\eta^{q,k}\|_{L^\infty(\mathbb{R}^2)}$. -/
def kernelSupNorm {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin m × Fin N ↦ (eLpNorm (η p.1 p.2) ⊤ volume).toReal)

theorem kernelDxNorm_def {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) :
    kernelDxNorm η = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin m × Fin N ↦
        (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η p.1 p.2) z (1, 0)) ⊤ volume).toReal) := rfl

theorem kernelDyNorm_def {m N : ℕ} [NeZero m] [NeZero N] (ν : Fin m → Fin N → ℝ × ℝ → ℝ) :
    kernelDyNorm ν = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin m × Fin N ↦
        (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν p.1 p.2) z (0, 1)) ⊤ volume).toReal) := rfl

theorem kernelSupNorm_def {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) :
    kernelSupNorm η = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin m × Fin N ↦ (eLpNorm (η p.1 p.2) ⊤ volume).toReal) := rfl

theorem kernelDxNorm_nonneg {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) :
    0 ≤ kernelDxNorm η := by
  have hmem : (0, 0) ∈ (Finset.univ : Finset (Fin m × Fin N)) := Finset.mem_univ _
  exact ENNReal.toReal_nonneg.trans
    (Finset.le_sup' (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η p.1 p.2) z (1, 0)) ⊤ volume).toReal) hmem)

theorem kernelDyNorm_nonneg {m N : ℕ} [NeZero m] [NeZero N] (ν : Fin m → Fin N → ℝ × ℝ → ℝ) :
    0 ≤ kernelDyNorm ν := by
  have hmem : (0, 0) ∈ (Finset.univ : Finset (Fin m × Fin N)) := Finset.mem_univ _
  exact ENNReal.toReal_nonneg.trans
    (Finset.le_sup' (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν p.1 p.2) z (0, 1)) ⊤ volume).toReal) hmem)

theorem kernelSupNorm_nonneg {m N : ℕ} [NeZero m] [NeZero N] (η : Fin m → Fin N → ℝ × ℝ → ℝ) :
    0 ≤ kernelSupNorm η := by
  have hmem : (0, 0) ∈ (Finset.univ : Finset (Fin m × Fin N)) := Finset.mem_univ _
  exact ENNReal.toReal_nonneg.trans
    (Finset.le_sup' (fun p : Fin m × Fin N ↦ (eLpNorm (η p.1 p.2) ⊤ volume).toReal) hmem)

/-- Regularity and zero-density vanishing condition on the nonlocal flux functions:
$f^k, g^k \in C^2(\mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R}^m;
\mathbb{R})$, $\partial_\rho f^k, \partial_\rho g^k \in L^\infty$, and
$f^k(t,x,y,0,\boldsymbol{A}) = g^k(t,x,y,0,\boldsymbol{B}) = 0$. -/
def NonlocalFluxReg {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) : Prop :=
  ∀ k : Fin N,
    ContDiffOn ℝ 2 (f k) (halfTimeDomain m) ∧
    ContDiffOn ℝ 2 (g k) (halfTimeDomain m) ∧
    MemLp (partialRho (f k)) ⊤ (volume.restrict (halfTimeDomain m)) ∧
    MemLp (partialRho (g k)) ⊤ (volume.restrict (halfTimeDomain m)) ∧
    (∀ (t x y : ℝ) (A B : Fin m → ℝ), 0 ≤ t →
      f k (t, x, y, 0, A) = 0 ∧ g k (t, x, y, 0, B) = 0)

theorem nonlocalFluxReg_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) :
    NonlocalFluxReg f g ↔ ∀ k : Fin N,
      ContDiffOn ℝ 2 (f k) (halfTimeDomain m) ∧
      ContDiffOn ℝ 2 (g k) (halfTimeDomain m) ∧
      MemLp (partialRho (f k)) ⊤ (volume.restrict (halfTimeDomain m)) ∧
      MemLp (partialRho (g k)) ⊤ (volume.restrict (halfTimeDomain m)) ∧
      (∀ (t x y : ℝ) (A B : Fin m → ℝ), 0 ≤ t →
        f k (t, x, y, 0, A) = 0 ∧ g k (t, x, y, 0, B) = 0) := Iff.rfl

theorem NonlocalFluxReg.contDiffOn_f {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) : ContDiffOn ℝ 2 (f k) (halfTimeDomain m) := (h k).1

theorem NonlocalFluxReg.contDiffOn_g {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) : ContDiffOn ℝ 2 (g k) (halfTimeDomain m) := (h k).2.1

theorem NonlocalFluxReg.memLp_partialRho_f {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) :
    MemLp (partialRho (f k)) ⊤ (volume.restrict (halfTimeDomain m)) := (h k).2.2.1

theorem NonlocalFluxReg.memLp_partialRho_g {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) :
    MemLp (partialRho (g k)) ⊤ (volume.restrict (halfTimeDomain m)) := (h k).2.2.2.1

theorem NonlocalFluxReg.f_zero {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) {t x y : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) :
    f k (t, x, y, 0, A) = 0 := ((h k).2.2.2.2 t x y A A ht).1

theorem NonlocalFluxReg.g_zero {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    (h : NonlocalFluxReg f g) (k : Fin N) {t x y : ℝ} (ht : 0 ≤ t) (B : Fin m → ℝ) :
    g k (t, x, y, 0, B) = 0 := ((h k).2.2.2.2 t x y B B ht).2

/-- Linear-in-$|\rho|$ growth condition on the spatial and convolution-argument derivatives of
the nonlocal fluxes with constant $M > 0$. -/
def NonlocalFluxGrowth {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ (k : Fin N) (t x y ρ : ℝ) (A B : Fin m → ℝ), 0 ≤ t →
    |partialX (f k) (t, x, y, ρ, A)| ≤ M * |ρ| ∧
    ‖gradA (f k) (t, x, y, ρ, A)‖ ≤ M * |ρ| ∧
    |partialY (g k) (t, x, y, ρ, B)| ≤ M * |ρ| ∧
    ‖gradA (g k) (t, x, y, ρ, B)‖ ≤ M * |ρ|

theorem nonlocalFluxGrowth_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (M : ℝ) :
    NonlocalFluxGrowth f g M ↔ 0 < M ∧ ∀ (k : Fin N) (t x y ρ : ℝ) (A B : Fin m → ℝ), 0 ≤ t →
      |partialX (f k) (t, x, y, ρ, A)| ≤ M * |ρ| ∧
      ‖gradA (f k) (t, x, y, ρ, A)‖ ≤ M * |ρ| ∧
      |partialY (g k) (t, x, y, ρ, B)| ≤ M * |ρ| ∧
      ‖gradA (g k) (t, x, y, ρ, B)‖ ≤ M * |ρ| := Iff.rfl

theorem NonlocalFluxGrowth.m_pos {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {M : ℝ}
    (h : NonlocalFluxGrowth f g M) : 0 < M := h.1

theorem NonlocalFluxGrowth.abs_partialX_le {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {M : ℝ}
    (h : NonlocalFluxGrowth f g M) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (x y ρ : ℝ)
    (A : Fin m → ℝ) : |partialX (f k) (t, x, y, ρ, A)| ≤ M * |ρ| :=
  (h.2 k t x y ρ A A ht).1

theorem NonlocalFluxGrowth.norm_gradA_f_le {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {M : ℝ}
    (h : NonlocalFluxGrowth f g M) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (x y ρ : ℝ)
    (A : Fin m → ℝ) : ‖gradA (f k) (t, x, y, ρ, A)‖ ≤ M * |ρ| :=
  (h.2 k t x y ρ A A ht).2.1

theorem NonlocalFluxGrowth.abs_partialY_le {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {M : ℝ}
    (h : NonlocalFluxGrowth f g M) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (x y ρ : ℝ)
    (B : Fin m → ℝ) : |partialY (g k) (t, x, y, ρ, B)| ≤ M * |ρ| :=
  (h.2 k t x y ρ B B ht).2.2.1

theorem NonlocalFluxGrowth.norm_gradA_g_le {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {M : ℝ}
    (h : NonlocalFluxGrowth f g M) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (x y ρ : ℝ)
    (B : Fin m → ℝ) : ‖gradA (g k) (t, x, y, ρ, B)‖ ≤ M * |ρ| :=
  (h.2 k t x y ρ B B ht).2.2.2

/-- Smoothness and Sobolev regularity $\boldsymbol{\eta}, \boldsymbol{\nu} \in (C^2 \cap
W^{1,\infty})(\mathbb{R}^2; \mathbb{R}^{m \times N})$ for the convolution kernel matrices. -/
def KernelReg {m N : ℕ} (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) : Prop :=
  ∀ (q : Fin m) (k : Fin N),
    ContDiff ℝ 2 (η q k) ∧ MemLp (η q k) ⊤ volume ∧ MemLp (fderiv ℝ (η q k)) ⊤ volume ∧
    ContDiff ℝ 2 (ν q k) ∧ MemLp (ν q k) ⊤ volume ∧ MemLp (fderiv ℝ (ν q k)) ⊤ volume

theorem kernelReg_def {m N : ℕ} (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) :
    KernelReg η ν ↔ ∀ (q : Fin m) (k : Fin N),
      ContDiff ℝ 2 (η q k) ∧ MemLp (η q k) ⊤ volume ∧ MemLp (fderiv ℝ (η q k)) ⊤ volume ∧
      ContDiff ℝ 2 (ν q k) ∧ MemLp (ν q k) ⊤ volume ∧ MemLp (fderiv ℝ (ν q k)) ⊤ volume :=
  Iff.rfl

/-- Bridge from `KernelReg` component regularity to `TauCeti.W1p` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_w1p_of_kernelReg_component {u : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ 2 u)
    (hu : MemLp u ⊤ volume) (hdu : MemLp (fderiv ℝ u) ⊤ volume) :
    let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z.1 else z.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          ext i; fin_cases i <;> rfl
        right_inv := fun z ↦ by
          ext <;> rfl
        continuous_toFun :=
          ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).prodMk
            ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
        continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]) }
    ∃ U : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ⊤,
      TauCeti.W1p.value U =ᵐ[volume] u ∘ e2 := by
  intro e2
  have hbdd : ∀ {E : Type} [NormedAddCommGroup E] {v : ℝ × ℝ → E},
      Continuous v → MemLp v ⊤ volume → ∀ z₀ : ℝ × ℝ, ‖v z₀‖ ≤ (eLpNorm v ⊤ volume).toReal := by
    intro E _ v hc hv z₀; by_contra! hlt
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hc.continuousAt
      (‖v z₀‖ - (eLpNorm v ⊤ volume).toReal) (sub_pos.mpr hlt)
    have hae : ∀ᵐ z ∂volume, ‖v z‖ₑ ≤ eLpNorm v ⊤ volume := by
      rw [eLpNorm_exponent_top hv.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
    have hsub : Metric.ball z₀ r ⊆ {z | ¬ ‖v z‖ₑ ≤ eLpNorm v ⊤ volume} := fun z hz ↦ by
      have hdist : ‖v z - v z₀‖ < ‖v z₀‖ - (eLpNorm v ⊤ volume).toReal := by
        simpa [dist_eq_norm] using hr_ball hz
      have hgt : (eLpNorm v ⊤ volume).toReal < ‖v z‖ := by
        have := norm_sub_norm_le (v z₀) (v z); rw [norm_sub_rev] at this; linarith
      rwa [Set.mem_ofPred_eq, not_le, eNorm_eq_nnNorm,
        ← ENNReal.toReal_lt_toReal hv.eLpNorm_ne_top ENNReal.coe_ne_top,
        ENNReal.coe_toReal, coe_nnNorm]
    exact (Metric.isOpen_ball.measure_pos _ ⟨z₀, Metric.mem_ball_self hr_pos⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hae))
  have hbdd_u : ∀ z : ℝ × ℝ, |u z| ≤ (eLpNorm u ⊤ volume).toReal := fun z ↦ by
    simpa [Real.norm_eq_abs] using hbdd hcd.continuous hu z
  have hbdd_du : ∀ z : ℝ × ℝ, ‖fderiv ℝ u z‖ ≤ (eLpNorm (fderiv ℝ u) ⊤ volume).toReal :=
    hbdd (hcd.continuous_fderiv (by simp)) hdu
  have hcd_comp : ContDiff ℝ 1 (u ∘ e2) :=
    (hcd.of_le (by norm_num)).comp e2.contDiff
  have hmem_v : MemLp (u ∘ e2) ⊤
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    rw [MemLp, eLpNorm_exponent_top hcd_comp.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_lt_top_of_ae_bound (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hbdd_u (e2 x))
  have hgrad_cont : Continuous (gradient (u ∘ e2)) := by
    have h1 := hcd_comp.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp h1
  have hmem_g : MemLp (gradient (u ∘ e2)) ⊤
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
    rw [MemLp, eLpNorm_exponent_top hgrad_cont.aestronglyMeasurable]
    refine eLpNormEssSup_lt_top_of_ae_bound
      (C := (eLpNorm (fderiv ℝ u) ⊤ volume).toReal *
        ‖(e2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)‖)
      (.of_forall fun x ↦ ?_)
    have hnorm_g : ‖gradient (u ∘ e2) x‖ = ‖fderiv ℝ (u ∘ e2) x‖ := by
      simp [gradient]
    rw [hnorm_g]
    have hfderiv_eq : fderiv ℝ (u ∘ e2) x = (fderiv ℝ u (e2 x)).comp (e2 : _ →L[ℝ] _) :=
      ((hcd.differentiable (by simp)) (e2 x)).hasFDerivAt.comp x
        e2.hasFDerivAt |>.fderiv
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hbdd_du (e2 x)) (norm_nonneg _))
  obtain ⟨U, hU_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hcd_comp.contDiffOn hmem_v hmem_g
  refine ⟨U, ?_⟩
  simpa using hU_val

end Hypotheses

/-! ### 2. Continuous Pointwise Bounds and Mean-Value Estimates -/

section CalculusBounds

/-- For `p ∈ halfTimeDomain m` (`0 ≤ p.1`) and `φ ∈ C^2(halfTimeDomain m)`, `partialRho φ` agrees
on `halfTimeDomain m` with `fun p ↦ fderivWithin ℝ φ (halfTimeDomain m) p (0, 0, 0, 1, 0)`. -/
theorem partialRho_eq_fderivWithin {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {p : FluxInput m} (hp : p ∈ halfTimeDomain m) :
    partialRho φ p = fderivWithin ℝ φ (halfTimeDomain m) p (0, 0, 0, 1, 0) := by
  let γ : ℝ → FluxInput m := fun r ↦ (p.1, p.2.1, p.2.2.1, r, p.2.2.2.2)
  have hmaps : ∀ r : ℝ, γ r ∈ halfTimeDomain m := fun _ ↦ hp
  have hγ : HasDerivAt γ (0, 0, 0, 1, 0) p.2.2.2.1 := by
    have h0 := (hasDerivAt_const p.2.2.2.1 p.1).prodMk
      ((hasDerivAt_const p.2.2.2.1 p.2.1).prodMk
        ((hasDerivAt_const p.2.2.2.1 p.2.2.1).prodMk
          ((hasDerivAt_id p.2.2.2.1).prodMk (hasDerivAt_const p.2.2.2.1 p.2.2.2.2))))
    exact h0
  have hfd : HasFDerivWithinAt φ (fderivWithin ℝ φ (halfTimeDomain m) p) (halfTimeDomain m) p :=
    (hφ.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hd : HasDerivAt (φ ∘ γ) (fderivWithin ℝ φ (halfTimeDomain m) p (0, 0, 0, 1, 0)) p.2.2.2.1 :=
    hfd.comp_hasDerivAt p.2.2.2.1 hγ (.of_forall hmaps)
  rw [partialRho_def]
  exact hd.deriv

/-- `partialRho φ` is continuous on `halfTimeDomain m` whenever `φ ∈ C^2(halfTimeDomain m)`. -/
theorem continuousOn_partialRho {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) :
    ContinuousOn (partialRho φ) (halfTimeDomain m) := by
  have hfd := hφ.continuousOn_fderivWithin (uniqueDiffOn_halfTimeDomain m) (by norm_num)
  have happly : ContinuousOn
      (fun p ↦ fderivWithin ℝ φ (halfTimeDomain m) p (0, 0, 0, 1, 0)) (halfTimeDomain m) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 0, 0, 1, 0) : FluxInput m)).continuous.comp_continuousOn
      hfd
  exact happly.congr fun _ hp ↦ partialRho_eq_fderivWithin hφ hp

/-- Pointwise bound $|\partial_\rho \varphi(p)| \le \|\partial_\rho \varphi\|_{L^\infty}$ for
every $p \in \mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R}^m$ when
$\varphi \in C^2$ and $\partial_\rho \varphi \in L^\infty$. -/
theorem abs_partialRho_le_fluxDerivRhoNorm {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m))
    (hMem : MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)))
    {p : FluxInput m} (hp : p ∈ halfTimeDomain m) :
    |partialRho φ p| ≤ fluxDerivRhoNorm φ := by
  have hcont := continuousOn_partialRho hφ
  by_contra! hlt
  have hc_within : ContinuousWithinAt (partialRho φ) (halfTimeDomain m) p := hcont p hp
  rw [Metric.continuousWithinAt_iff] at hc_within
  obtain ⟨r, hr_pos, hr_ball⟩ := hc_within (|partialRho φ p| - fluxDerivRhoNorm φ)
    (sub_pos.mpr hlt)
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) one_pos
  have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let I₁ : Set ℝ := Ioo p.1 (p.1 + δ)
  let I₂ : Set ℝ := Ioo (p.2.1 - δ) (p.2.1 + δ)
  let I₃ : Set ℝ := Ioo (p.2.2.1 - δ) (p.2.2.1 + δ)
  let I₄ : Set ℝ := Ioo (p.2.2.2.1 - δ) (p.2.2.2.1 + δ)
  let I₅ : Set (Fin m → ℝ) :=
    Set.univ.pi fun q ↦ Ioo (p.2.2.2.2 q - δ) (p.2.2.2.2 q + δ)
  let B : Set (FluxInput m) := I₁ ×ˢ I₂ ×ˢ I₃ ×ˢ I₄ ×ˢ I₅
  have hB_meas : MeasurableSet B :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod
      (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))))
  have hB_sub : B ⊆ halfTimeDomain m := fun z hz ↦
    (mem_halfTimeDomain_iff _).mpr (((mem_halfTimeDomain_iff p).mp hp).trans hz.1.1.le)
  have hB_ball : B ⊆ Metric.ball p r := by
    intro z hz
    have h1 : dist z.1 p.1 < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1.1)]
      exact (sub_lt_iff_lt_add'.mpr hz.1.2).trans hδ_lt
    have h2 : dist z.2.1 p.2.1 < r :=
      (Real.dist_eq _ _).trans_lt (abs_lt.mpr ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩)
    have h3 : dist z.2.2.1 p.2.2.1 < r :=
      (Real.dist_eq _ _).trans_lt (abs_lt.mpr ⟨by linarith [hz.2.2.1.1], by linarith [hz.2.2.1.2]⟩)
    have h4 : dist z.2.2.2.1 p.2.2.2.1 < r := (Real.dist_eq _ _).trans_lt
      (abs_lt.mpr ⟨by linarith [hz.2.2.2.1.1], by linarith [hz.2.2.2.1.2]⟩)
    have h5 : dist z.2.2.2.2 p.2.2.2.2 < r := (dist_pi_lt_iff hr_pos).mpr fun q ↦ by
      have hq := hz.2.2.2.2 q (mem_univ q)
      exact (Real.dist_eq _ _).trans_lt (abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    simp [Prod.dist_eq, max_lt_iff, h1, h2, h3, h4, h5]
  have hB_pos : 0 < volume B := by
    have hI1 : 0 < volume I₁ := by simp [I₁, Real.volume_Ioo, hδ_pos]
    have hI2 : 0 < volume I₂ := by simp only [I₂, Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    have hI3 : 0 < volume I₃ := by simp only [I₃, Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    have hI4 : 0 < volume I₄ := by simp only [I₄, Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    have hI5 : 0 < volume I₅ := by
      dsimp only [I₅]; rw [volume_pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro q _; simp only [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    have hvol : volume B = volume I₁ * (volume I₂ * (volume I₃ * (volume I₄ * volume I₅))) := by
      simp only [B, Measure.volume_eq_prod, Measure.prod_prod]
    rw [hvol]
    exact ENNReal.mul_pos hI1.ne' (ENNReal.mul_pos hI2.ne'
      (ENNReal.mul_pos hI3.ne' (ENNReal.mul_pos hI4.ne' hI5.ne').ne').ne').ne'
  have hB_restrict_pos : 0 < (volume.restrict (halfTimeDomain m)) B := by
    rw [Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub]
    exact hB_pos
  have hae : ∀ᵐ z ∂volume.restrict (halfTimeDomain m),
      ‖partialRho φ z‖ₑ ≤ eLpNorm (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)) := by
    rw [eLpNorm_exponent_top hMem.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hB_bad : B ⊆ {z | ¬ ‖partialRho φ z‖ₑ ≤
      eLpNorm (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m))} := by
    intro z hz
    have hz_dom : z ∈ halfTimeDomain m := hB_sub hz
    have hdist : |partialRho φ z - partialRho φ p| < |partialRho φ p| - fluxDerivRhoNorm φ := by
      simpa [Real.dist_eq] using hr_ball hz_dom (hB_ball hz)
    have hgt : fluxDerivRhoNorm φ < |partialRho φ z| := by
      have := abs_sub_abs_le_abs_sub (partialRho φ p) (partialRho φ z)
      rw [abs_sub_comm] at this
      linarith
    rw [Set.mem_ofPred_eq, not_le, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.toReal_lt_toReal hMem.eLpNorm_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    exact hgt
  have hnull := measure_mono_null hB_bad (ae_iff.mp hae)
  exact hB_restrict_pos.ne' hnull

/-- Pointwise bound $|u(z)| \le \|u\|_{L^\infty}$ for continuous $u \in L^\infty(\mathbb{R}^2)$. -/
theorem abs_le_eLpNorm_toReal_of_continuous {E : Type*} [NormedAddCommGroup E]
    {u : ℝ × ℝ → E} (hc : Continuous u) (hMem : MemLp u ⊤ volume) (z₀ : ℝ × ℝ) :
    ‖u z₀‖ ≤ (eLpNorm u ⊤ volume).toReal := by
  by_contra! hlt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hc.continuousAt
    (‖u z₀‖ - (eLpNorm u ⊤ volume).toReal) (sub_pos.mpr hlt)
  have hae : ∀ᵐ z ∂volume, ‖u z‖ₑ ≤ eLpNorm u ⊤ volume := by
    rw [eLpNorm_exponent_top hMem.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hsub : Metric.ball z₀ r ⊆ {z | ¬ ‖u z‖ₑ ≤ eLpNorm u ⊤ volume} := by
    intro z hz
    have hdist : ‖u z - u z₀‖ < ‖u z₀‖ - (eLpNorm u ⊤ volume).toReal := by
      simpa [dist_eq_norm] using hr_ball hz
    have hgt : (eLpNorm u ⊤ volume).toReal < ‖u z‖ := by
      have := norm_sub_norm_le (u z₀) (u z)
      rw [norm_sub_rev] at this
      linarith
    rw [Set.mem_ofPred_eq, not_le, eNorm_eq_nnNorm,
      ← ENNReal.toReal_lt_toReal hMem.eLpNorm_ne_top ENNReal.coe_ne_top,
      ENNReal.coe_toReal, coe_nnNorm]
    exact hgt
  have hpos : 0 < volume (Metric.ball z₀ r) :=
    Metric.isOpen_ball.measure_pos _ ⟨z₀, Metric.mem_ball_self hr_pos⟩
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- For `t ≥ 0` and `φ ∈ C^2(halfTimeDomain m)`, the $x$-slice `x' ↦ φ (t, x', y, ρ, A)` is
everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_flux_x {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t y ρ : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) :
    Differentiable ℝ (fun x' ↦ φ (t, x', y, ρ, A)) := by
  have hslice : ContDiff ℝ 1 (fun x' : ℝ ↦ (t, x', y, ρ, A)) :=
    contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_const)))
  have hcomp : ContDiffOn ℝ 1 (fun x' : ℝ ↦ φ (t, x', y, ρ, A)) univ :=
    (hφ.of_le (by norm_num)).comp hslice.contDiffOn fun _ _ ↦ (mem_halfTimeDomain_iff _).mpr ht
  exact fun x ↦ (hcomp.differentiableOn one_ne_zero x (mem_univ x)).differentiableAt Filter.univ_mem

/-- For `t ≥ 0` and `φ ∈ C^2(halfTimeDomain m)`, the $y$-slice `y' ↦ φ (t, x, y', ρ, A)` is
everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_flux_y {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t x ρ : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) :
    Differentiable ℝ (fun y' ↦ φ (t, x, y', ρ, A)) := by
  have hslice : ContDiff ℝ 1 (fun y' : ℝ ↦ (t, x, y', ρ, A)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
      (contDiff_const.prodMk contDiff_const)))
  have hcomp : ContDiffOn ℝ 1 (fun y' : ℝ ↦ φ (t, x, y', ρ, A)) univ :=
    (hφ.of_le (by norm_num)).comp hslice.contDiffOn fun _ _ ↦ (mem_halfTimeDomain_iff _).mpr ht
  exact fun y ↦ (hcomp.differentiableOn one_ne_zero y (mem_univ y)).differentiableAt Filter.univ_mem

/-- For `t ≥ 0` and `φ ∈ C^2(halfTimeDomain m)`, the $\rho$-slice `ρ' ↦ φ (t, x, y, ρ', A)` is
everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_flux_rho {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t x y : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) :
    Differentiable ℝ (fun ρ' ↦ φ (t, x, y, ρ', A)) := by
  have hslice : ContDiff ℝ 1 (fun ρ' : ℝ ↦ (t, x, y, ρ', A)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_id.prodMk contDiff_const)))
  have hcomp : ContDiffOn ℝ 1 (fun ρ' : ℝ ↦ φ (t, x, y, ρ', A)) univ :=
    (hφ.of_le (by norm_num)).comp hslice.contDiffOn fun _ _ ↦ (mem_halfTimeDomain_iff _).mpr ht
  exact fun ρ ↦ (hcomp.differentiableOn one_ne_zero ρ (mem_univ ρ)).differentiableAt Filter.univ_mem

/-- For `t ≥ 0` and `φ ∈ C^2(halfTimeDomain m)`, the convolution slice `A' ↦ φ (t, x, y, ρ, A')`
is everywhere Fréchet differentiable on `Fin m → ℝ`. -/
theorem differentiable_flux_A {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t x y ρ : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (fun A' : Fin m → ℝ ↦ φ (t, x, y, ρ, A')) := by
  have hslice : ContDiff ℝ 1 (fun A' : Fin m → ℝ ↦ (t, x, y, ρ, A')) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id)))
  have hcomp : ContDiffOn ℝ 1 (fun A' : Fin m → ℝ ↦ φ (t, x, y, ρ, A')) univ :=
    (hφ.of_le (by norm_num)).comp hslice.contDiffOn fun _ _ ↦ (mem_halfTimeDomain_iff _).mpr ht
  exact fun A ↦ (hcomp.differentiableOn one_ne_zero A (mem_univ A)).differentiableAt Filter.univ_mem

/-- MVT bound in $\rho$: $|\varphi(t, x, y, \rho_2, A) - \varphi(t, x, y, \rho_1, A)| \le
\|\partial_\rho \varphi\|_{L^\infty} |\rho_2 - \rho_1|$. -/
theorem abs_flux_rho_sub_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m))
    (hMem : MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)))
    {t x y : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) (ρ₁ ρ₂ : ℝ) :
    |φ (t, x, y, ρ₂, A) - φ (t, x, y, ρ₁, A)| ≤ fluxDerivRhoNorm φ * |ρ₂ - ρ₁| := by
  have hdiff := differentiable_flux_rho hφ (x := x) (y := y) ht A
  have hbd : ∀ ρ : ℝ, ‖deriv (fun ρ' ↦ φ (t, x, y, ρ', A)) ρ‖ ≤ fluxDerivRhoNorm φ := fun ρ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_partialRho_le_fluxDerivRhoNorm hφ hMem
      ((mem_halfTimeDomain_iff (t, x, y, ρ, A)).mpr ht)
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun ρ _ ↦ hdiff ρ) (fun ρ _ ↦ hbd ρ)
      (mem_univ ρ₁) (mem_univ ρ₂)

/-- Linear growth bound
$|\varphi(t, x, y, \rho, A)| \le \|\partial_\rho \varphi\|_{L^\infty} |\rho|$
when $\varphi(t, x, y, 0, A) = 0$. -/
theorem abs_flux_eval_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m))
    (hMem : MemLp (partialRho φ) ⊤ (volume.restrict (halfTimeDomain m)))
    {t x y : ℝ} (ht : 0 ≤ t) (A : Fin m → ℝ) (h0 : φ (t, x, y, 0, A) = 0) (ρ : ℝ) :
    |φ (t, x, y, ρ, A)| ≤ fluxDerivRhoNorm φ * |ρ| := by
  simpa [h0] using abs_flux_rho_sub_le hφ hMem (x := x) (y := y) ht A 0 ρ

/-- MVT bound in $x$:
$|f^k(t, x_2, y, \rho, A) - f^k(t, x_1, y, \rho, A)| \le M |\rho| |x_2 - x_1|$. -/
theorem abs_flux_x_sub_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t y ρ : ℝ} (A : Fin m → ℝ) {M : ℝ}
    (hbd : ∀ x : ℝ, |partialX φ (t, x, y, ρ, A)| ≤ M * |ρ|) (ht : 0 ≤ t) (x₁ x₂ : ℝ) :
    |φ (t, x₂, y, ρ, A) - φ (t, x₁, y, ρ, A)| ≤ (M * |ρ|) * |x₂ - x₁| := by
  have hdiff := differentiable_flux_x hφ ht (y := y) (ρ := ρ) A
  simpa [Real.norm_eq_abs, partialX_def] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hbd x) (mem_univ x₁) (mem_univ x₂)

/-- MVT bound in $y$:
$|g^k(t, x, y_2, \rho, B) - g^k(t, x, y_1, \rho, B)| \le M |\rho| |y_2 - y_1|$. -/
theorem abs_flux_y_sub_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t x ρ : ℝ} (B : Fin m → ℝ) {M : ℝ}
    (hbd : ∀ y : ℝ, |partialY φ (t, x, y, ρ, B)| ≤ M * |ρ|) (ht : 0 ≤ t) (y₁ y₂ : ℝ) :
    |φ (t, x, y₂, ρ, B) - φ (t, x, y₁, ρ, B)| ≤ (M * |ρ|) * |y₂ - y₁| := by
  have hdiff := differentiable_flux_y hφ ht (x := x) (ρ := ρ) B
  simpa [Real.norm_eq_abs, partialY_def] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ hbd y) (mem_univ y₁) (mem_univ y₂)

/-- Operator-norm bound from componentwise `gradA` bound:
$\|D_A \varphi\| \le m \|\nabla_A \varphi\|_\infty$. -/
theorem opNorm_fderiv_A_le {m : ℕ} {φ : FluxInput m → ℝ} {t x y ρ : ℝ} (A : Fin m → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ‖gradA φ (t, x, y, ρ, A)‖ ≤ C) :
    ‖fderiv ℝ (fun A' ↦ φ (t, x, y, ρ, A')) A‖ ≤ (m : ℝ) * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg m) hC) fun v ↦ ?_
  let L := fderiv ℝ (fun A' ↦ φ (t, x, y, ρ, A')) A
  have hv : v = ∑ q : Fin m, v q • Pi.single q (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hLv : L v = ∑ q : Fin m, v q * gradA φ (t, x, y, ρ, A) q := by
    conv_lhs => rw [hv]
    simp [L, gradA_def, map_sum, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hLv]
  calc |∑ q : Fin m, v q * gradA φ (t, x, y, ρ, A) q|
      ≤ ∑ q : Fin m, |v q * gradA φ (t, x, y, ρ, A) q| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin m, |v q| * |gradA φ (t, x, y, ρ, A) q| := by
        simp_rw [abs_mul]
    _ ≤ ∑ _q : Fin m, ‖v‖ * C := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        exact mul_le_mul (norm_le_pi_norm v q)
          ((norm_le_pi_norm (gradA φ (t, x, y, ρ, A)) q).trans hbd) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * C * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- MVT bound in the convolution vector $\boldsymbol{A} \in \mathbb{R}^m$:
$|\varphi(t, x, y, \rho, \boldsymbol{A}_2) - \varphi(t, x, y, \rho, \boldsymbol{A}_1)| \le
m M |\rho| \|\boldsymbol{A}_2 - \boldsymbol{A}_1\|$. -/
theorem abs_flux_A_sub_le {m : ℕ} {φ : FluxInput m → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (halfTimeDomain m)) {t x y ρ : ℝ} (ht : 0 ≤ t)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ A : Fin m → ℝ, ‖gradA φ (t, x, y, ρ, A)‖ ≤ M * |ρ|)
    (A₁ A₂ : Fin m → ℝ) :
    |φ (t, x, y, ρ, A₂) - φ (t, x, y, ρ, A₁)| ≤ ((m : ℝ) * (M * |ρ|)) * ‖A₂ - A₁‖ := by
  have hdiff := differentiable_flux_A hφ ht (x := x) (y := y) (ρ := ρ)
  have hC : 0 ≤ M * |ρ| := mul_nonneg hM (abs_nonneg ρ)
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun A _ ↦ hdiff A) (fun A _ ↦ opNorm_fderiv_A_le A hC (hbd A)) (mem_univ A₁) (mem_univ A₂)

/-- Kernel MVT bound in $x$: $|\eta^{q,k}(x_2, y) - \eta^{q,k}(x_1, y)| \le
\|\partial_x \boldsymbol{\eta}\| |x_2 - x_1|$. -/
theorem abs_kernel_x_sub_le {m N : ℕ} [NeZero m] [NeZero N] {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    (hKer : KernelReg η ν) (q : Fin m) (k : Fin N) (y x₁ x₂ : ℝ) :
    |η q k (x₂, y) - η q k (x₁, y)| ≤ kernelDxNorm η * |x₂ - x₁| := by
  have hcd := (hKer q k).1
  have hmem_f := (hKer q k).2.2.1
  have hdx_cont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ (η q k) z (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous).comp
      (hcd.continuous_fderiv (by simp))
  have hdx_mem : MemLp (fun z : ℝ × ℝ ↦ fderiv ℝ (η q k) z (1, 0)) ⊤ volume := by
    have hcomp : MemLp (fun z : ℝ × ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ (η q k) z)) ⊤ volume :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).lipschitzWith.comp_memLp
        (by simp) hmem_f
    exact hcomp
  have hdx_sup : (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η q k) z (1, 0)) ⊤ volume).toReal ≤
      kernelDxNorm η :=
    Finset.le_sup' (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η p.1 p.2) z (1, 0)) ⊤ volume).toReal)
      (Finset.mem_univ (q, k))
  let s : ℝ → ℝ := fun x ↦ η q k (x, y)
  have hs_diff : ∀ x : ℝ, HasDerivAt s (fderiv ℝ (η q k) (x, y) (1, 0)) x := fun x ↦ by
    have hx : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hcd.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x hx
  have hbd : ∀ x : ℝ, ‖deriv s x‖ ≤ kernelDxNorm η := fun x ↦ by
    rw [(hs_diff x).deriv, Real.norm_eq_abs]
    have hpt : |fderiv ℝ (η q k) (x, y) (1, 0)| ≤
        (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (η q k) z (1, 0)) ⊤ volume).toReal := by
      simpa [Real.norm_eq_abs] using abs_le_eLpNorm_toReal_of_continuous hdx_cont hdx_mem (x, y)
    exact hpt.trans hdx_sup
  simpa [s, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hs_diff x).differentiableAt) (fun x _ ↦ hbd x) (mem_univ x₁) (mem_univ x₂)

/-- Kernel MVT bound in $y$: $|\nu^{q,k}(x, y_2) - \nu^{q,k}(x, y_1)| \le
\|\partial_y \boldsymbol{\nu}\| |y_2 - y_1|$. -/
theorem abs_kernel_y_sub_le {m N : ℕ} [NeZero m] [NeZero N] {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    (hKer : KernelReg η ν) (q : Fin m) (k : Fin N) (x y₁ y₂ : ℝ) :
    |ν q k (x, y₂) - ν q k (x, y₁)| ≤ kernelDyNorm ν * |y₂ - y₁| := by
  have hcd := (hKer q k).2.2.2.1
  have hmem_f := (hKer q k).2.2.2.2.2
  have hdy_cont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ (ν q k) z (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous).comp
      (hcd.continuous_fderiv (by simp))
  have hdy_mem : MemLp (fun z : ℝ × ℝ ↦ fderiv ℝ (ν q k) z (0, 1)) ⊤ volume :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).lipschitzWith.comp_memLp (by simp) hmem_f
  have hdy_sup : (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν q k) z (0, 1)) ⊤ volume).toReal ≤
      kernelDyNorm ν :=
    Finset.le_sup' (fun p : Fin m × Fin N ↦
      (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν p.1 p.2) z (0, 1)) ⊤ volume).toReal)
      (Finset.mem_univ (q, k))
  let s : ℝ → ℝ := fun y ↦ ν q k (x, y)
  have hs_diff : ∀ y : ℝ, HasDerivAt s (fderiv ℝ (ν q k) (x, y) (0, 1)) y := fun y ↦ by
    have hy : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hcd.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt y hy
  have hbd : ∀ y : ℝ, ‖deriv s y‖ ≤ kernelDyNorm ν := fun y ↦ by
    rw [(hs_diff y).deriv, Real.norm_eq_abs]
    have hpt : |fderiv ℝ (ν q k) (x, y) (0, 1)| ≤
        (eLpNorm (fun z : ℝ × ℝ ↦ fderiv ℝ (ν q k) z (0, 1)) ⊤ volume).toReal := by
      simpa [Real.norm_eq_abs] using abs_le_eLpNorm_toReal_of_continuous hdy_cont hdy_mem (x, y)
    exact hpt.trans hdy_sup
  simpa [s, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hs_diff y).differentiableAt) (fun y _ ↦ hbd y) (mem_univ y₁) (mem_univ y₂)

/-- Pointwise kernel bound $|\eta^{q,k}(z)| \le \|\boldsymbol{\eta}\|_\infty$. -/
theorem abs_kernel_le_kernelSupNorm {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν) (q : Fin m) (k : Fin N)
    (z : ℝ × ℝ) : |η q k z| ≤ kernelSupNorm η := by
  have hpt : |η q k z| ≤ (eLpNorm (η q k) ⊤ volume).toReal := by
    simpa [Real.norm_eq_abs] using
      abs_le_eLpNorm_toReal_of_continuous (hKer q k).1.continuous (hKer q k).2.1 z
  exact hpt.trans (Finset.le_sup' (fun p : Fin m × Fin N ↦
    (eLpNorm (η p.1 p.2) ⊤ volume).toReal) (Finset.mem_univ (q, k)))

/-- Pointwise kernel bound $|\nu^{q,k}(z)| \le \|\boldsymbol{\nu}\|_\infty$. -/
theorem abs_kernel_nu_le_kernelSupNorm {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν) (q : Fin m) (k : Fin N)
    (z : ℝ × ℝ) : |ν q k z| ≤ kernelSupNorm ν := by
  have hpt : |ν q k z| ≤ (eLpNorm (ν q k) ⊤ volume).toReal := by
    simpa [Real.norm_eq_abs] using
      abs_le_eLpNorm_toReal_of_continuous (hKer q k).2.2.2.1.continuous (hKer q k).2.2.2.2.1 z
  exact hpt.trans (Finset.le_sup' (fun p : Fin m × Fin N ↦
    (eLpNorm (ν p.1 p.2) ⊤ volume).toReal) (Finset.mem_univ (q, k)))

private lemma KernelReg.symm {m N : ℕ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    (h : KernelReg η ν) : KernelReg ν η := fun q k ↦
  ⟨(h q k).2.2.2.1, (h q k).2.2.2.2.1, (h q k).2.2.2.2.2, (h q k).1, (h q k).2.1, (h q k).2.2.1⟩

/-- Continuous nonlocal convolution $(\boldsymbol{\eta} * \boldsymbol{\rho})(z)$. -/
def nonlocalConv {m N : ℕ} (η : Fin m → Fin N → ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    Fin m → ℝ := fun q ↦ ∑ k : Fin N, ∫ w : ℝ × ℝ, η q k (z.1 - w.1, z.2 - w.2) * ρ k w
theorem nonlocalConv_def {m N : ℕ} (η : Fin m → Fin N → ℝ × ℝ → ℝ) (ρ : Fin N → ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) (q : Fin m) :
    nonlocalConv η ρ z q = ∑ k : Fin N, ∫ w : ℝ × ℝ, η q k (z.1 - w.1, z.2 - w.2) * ρ k w := rfl

/-- Integrability of `w ↦ η q k (z - w) * ρ₀ k w` under `KernelReg` and `InitialDensityReg`. -/
theorem integrable_nonlocalConv_term {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {ρ₀ : Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν)
    (hInit : InitialDensityReg ρ₀) (q : Fin m) (k : Fin N) (z : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ ↦ η q k (z.1 - w.1, z.2 - w.2) * ρ₀ k w) volume :=
  (hInit.integrable k).bdd_mul (((hKer q k).1.continuous.comp
    ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd))).aestronglyMeasurable)
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using abs_kernel_le_kernelSupNorm hKer q k _)
/-- Integrability of `w ↦ ν q k (z - w) * ρ₀ k w` under `KernelReg` and `InitialDensityReg`. -/
theorem integrable_nonlocalConv_nu_term {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {ρ₀ : Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν)
    (hInit : InitialDensityReg ρ₀) (q : Fin m) (k : Fin N) (z : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ ↦ ν q k (z.1 - w.1, z.2 - w.2) * ρ₀ k w) volume :=
  integrable_nonlocalConv_term hKer.symm hInit q k z

/-- Uniform $L^\infty$–$L^1$ bound on `nonlocalConv η ρ₀ z`. -/
theorem norm_nonlocalConv_le {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {ρ₀ : Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν)
    (hInit : InitialDensityReg ρ₀) (z : ℝ × ℝ) :
    ‖nonlocalConv η ρ₀ z‖ ≤ kernelSupNorm η * densityVecL1Norm ρ₀ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (kernelSupNorm_nonneg η) (densityVecL1Norm_nonneg ρ₀))]
  intro q; rw [nonlocalConv_def, densityVecL1Norm_def, Finset.mul_sum]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  calc ‖∫ w : ℝ × ℝ, η q k (z.1 - w.1, z.2 - w.2) * ρ₀ k w‖
      ≤ ∫ w : ℝ × ℝ, ‖η q k (z.1 - w.1, z.2 - w.2) * ρ₀ k w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ × ℝ, kernelSupNorm η * |ρ₀ k w| :=
        integral_mono (integrable_nonlocalConv_term hKer hInit q k z).norm
          ((hInit.integrable k).abs.const_mul _) fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_kernel_le_kernelSupNorm hKer q k _) (abs_nonneg _)
    _ = kernelSupNorm η * ∫ w : ℝ × ℝ, |ρ₀ k w| := integral_const_mul _ _
/-- Uniform $L^\infty$–$L^1$ bound on `nonlocalConv ν ρ₀ z`. -/
theorem norm_nonlocalConv_nu_le {m N : ℕ} [NeZero m] [NeZero N]
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {ρ₀ : Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν)
    (hInit : InitialDensityReg ρ₀) (z : ℝ × ℝ) :
    ‖nonlocalConv ν ρ₀ z‖ ≤ kernelSupNorm ν * densityVecL1Norm ρ₀ :=
  norm_nonlocalConv_le hKer.symm hInit z

end CalculusBounds

/-! ### 3. Generalized Minmod Slope Limiter and 2D MUSCL Reconstruction -/

section MinmodAndMUSCL

/-- Generalized $(r+1)$-argument `minmod` function matching the paper definition:
$\mathrm{minmod}(a_1, \dots, a_m) = \mathrm{sgn}(a_1) \min_k |a_k|$ if all signs agree,
else $0$. -/
def minmodFin {r : ℕ} (a : Fin (r + 1) → ℝ) : ℝ :=
  if ∀ k : Fin (r + 1), Real.sign (a k) = Real.sign (a 0) then
    Real.sign (a 0) * Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |a k|)
  else 0

theorem minmodFin_def {r : ℕ} (a : Fin (r + 1) → ℝ) :
    minmodFin a =
      if ∀ k : Fin (r + 1), Real.sign (a k) = Real.sign (a 0) then
        Real.sign (a 0) * Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |a k|)
      else 0 := rfl

/-- Three-argument `minmod` specialized from `minmodFin` (`Fin 3 → ℝ`). -/
def minmod3 (a b c : ℝ) : ℝ :=
  minmodFin (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c)

theorem minmod3_def (a b c : ℝ) :
    minmod3 a b c = minmodFin (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c) := rfl

/-- Sign-split characterization of `minmod3`. -/
theorem minmod3_eq_cases (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by
  let v : Fin 3 → ℝ := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ |v k|) =
      min |a| (min |b| |c|) := by
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ |v k|) ≤
        min |a| (min |b| |c|) := by
      refine le_min (Finset.inf'_le (fun k : Fin 3 ↦ |v k|) (Finset.mem_univ (0 : Fin 3)))
        (le_min (Finset.inf'_le (fun k : Fin 3 ↦ |v k|) (Finset.mem_univ (1 : Fin 3)))
          (Finset.inf'_le (fun k : Fin 3 ↦ |v k|) (Finset.mem_univ (2 : Fin 3))))
    have hge : min |a| (min |b| |c|) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ |v k|) := by
      refine Finset.le_inf' _ _ fun k _ ↦ ?_
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact le_antisymm hle hge
  rw [minmod3_def, minmodFin_def]
  change (if ∀ k : Fin 3, Real.sign (v k) = Real.sign (v 0) then
    Real.sign (v 0) * Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |v k|) else 0) = _
  rw [hinf]
  by_cases hpos : 0 < a ∧ 0 < b ∧ 0 < c
  · have hall : ∀ k : Fin 3, Real.sign (v k) = Real.sign (v 0) := fun k ↦ by
      fin_cases k <;> simp [v, Real.sign_of_pos hpos.1, Real.sign_of_pos hpos.2.1,
        Real.sign_of_pos hpos.2.2]
    rw [ite_eq_left hall, ite_eq_left hpos]
    simp [v, Real.sign_of_pos hpos.1, abs_of_pos hpos.1, abs_of_pos hpos.2.1,
      abs_of_pos hpos.2.2]
  · by_cases hneg : a < 0 ∧ b < 0 ∧ c < 0
    · have hall : ∀ k : Fin 3, Real.sign (v k) = Real.sign (v 0) := fun k ↦ by
        fin_cases k <;> simp [v, Real.sign_of_neg hneg.1, Real.sign_of_neg hneg.2.1,
          Real.sign_of_neg hneg.2.2]
      rw [ite_eq_left hall, ite_eq_right hpos, ite_eq_left hneg]
      simp only [v, Real.sign_of_neg hneg.1, abs_of_neg hneg.1, abs_of_neg hneg.2.1,
        abs_of_neg hneg.2.2, neg_one_mul]
      rw [min_neg_neg, min_neg_neg, neg_neg]
    · rw [ite_eq_right hpos, ite_eq_right hneg]
      by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0
      · have hmin0 : min |a| (min |b| |c|) = 0 := by
          rcases hzero with rfl | rfl | rfl
          · simp
          · exact le_antisymm (min_le_of_right_le (by simp))
              (le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _)))
          · exact le_antisymm (min_le_of_right_le (by simp))
              (le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _)))
        rw [hmin0, mul_zero, ite_self]
      · push Not at hzero
        refine ite_eq_right fun hall ↦ ?_
        have h1 := hall 1; have h2 := hall 2
        rcases lt_or_gt_of_ne hzero.1 with ha | ha <;>
          rcases lt_or_gt_of_ne hzero.2.1 with hb | hb <;>
          rcases lt_or_gt_of_ne hzero.2.2 with hc | hc
        · exact hneg ⟨ha, hb, hc⟩
        · simp [v, Real.sign_of_neg ha, Real.sign_of_pos hc] at h2; norm_num at h2
        · simp [v, Real.sign_of_neg ha, Real.sign_of_pos hb] at h1; norm_num at h1
        · simp [v, Real.sign_of_neg ha, Real.sign_of_pos hb] at h1; norm_num at h1
        · simp [v, Real.sign_of_pos ha, Real.sign_of_neg hb] at h1; norm_num at h1
        · simp [v, Real.sign_of_pos ha, Real.sign_of_neg hb] at h1; norm_num at h1
        · simp [v, Real.sign_of_pos ha, Real.sign_of_neg hc] at h2; norm_num at h2
        · exact hpos ⟨ha, hb, hc⟩

/-- Equivalence between `minmod3 a ((a + c) / 2) c` and the two-argument `minmod a c`. -/
theorem minmod3_mid_eq_minmod (a c : ℝ) :
    minmod3 a ((a + c) / 2) c = minmod a c := by
  rw [minmod3_eq_cases, minmod_def]
  by_cases hpos : 0 < a ∧ 0 < c
  · have hmid : 0 < (a + c) / 2 := half_pos (add_pos hpos.1 hpos.2)
    simp only [hpos, hmid, and_self, ↓reduceIte]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, min_eq_left (le_min (by linarith) hac)]
    · rw [min_eq_right ((min_le_right ((a + c) / 2) c).trans hca), min_eq_right (by linarith),
        min_eq_right hca]
  · by_cases hneg : a < 0 ∧ c < 0
    · have hmid : (a + c) / 2 < 0 := by linarith [hneg.1, hneg.2]
      have hnotpos : ¬ (0 < a ∧ 0 < (a + c) / 2 ∧ 0 < c) := fun h ↦ by linarith [h.1, hneg.1]
      have hnotpos2 : ¬ (0 < a ∧ 0 < c) := fun h ↦ by linarith [h.1, hneg.1]
      simp only [hnotpos, hnotpos2, ↓reduceIte, hneg, hmid, and_self]
      rcases le_total a c with hac | hca
      · rw [max_eq_right hac, max_eq_right (le_max_of_le_right (by linarith))]
        rw [max_eq_right (by linarith)]
      · rw [max_eq_left hca, max_eq_left (max_le (by linarith) hca)]
    · have hp1 : ¬ (0 < a ∧ 0 < (a + c) / 2 ∧ 0 < c) := fun h ↦ hpos ⟨h.1, h.2.2⟩
      have hn1 : ¬ (a < 0 ∧ (a + c) / 2 < 0 ∧ c < 0) := fun h ↦ hneg ⟨h.1, h.2.2⟩
      rw [ite_eq_right hp1, ite_eq_right hn1, ite_eq_right hpos, ite_eq_right hneg]

@[simp, grind =]
theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by
  rw [minmod3_eq_cases]; simp

@[simp, grind =]
theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by
  rw [minmod3_eq_cases]; simp

/-- MUSCL $x$-slope $\sigma_{ij}^x = 2\theta\,\mathrm{minmod}(\rho_{i,j}-\rho_{i-1,j},
\frac{1}{2}(\rho_{i+1,j}-\rho_{i-1,j}), \rho_{i+1,j}-\rho_{i,j})$. -/
def slopeX (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  2 * θ * minmod3 (u i j - u (i - 1) j) ((u (i + 1) j - u (i - 1) j) / 2) (u (i + 1) j - u i j)

/-- MUSCL $y$-slope $\sigma_{ij}^y = 2\theta\,\mathrm{minmod}(\rho_{i,j}-\rho_{i,j-1},
\frac{1}{2}(\rho_{i,j+1}-\rho_{i,j-1}), \rho_{i,j+1}-\rho_{i,j})$. -/
def slopeY (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  2 * θ * minmod3 (u i j - u i (j - 1)) ((u i (j + 1) - u i (j - 1)) / 2) (u i (j + 1) - u i j)

theorem slopeX_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeX θ u i j =
      2 * θ * minmod3 (u i j - u (i - 1) j) ((u (i + 1) j - u (i - 1) j) / 2)
        (u (i + 1) j - u i j) := rfl

theorem slopeY_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeY θ u i j =
      2 * θ * minmod3 (u i j - u i (j - 1)) ((u i (j + 1) - u i (j - 1)) / 2)
        (u i (j + 1) - u i j) := rfl

/-- Reduction of `slopeX` and `slopeY` to `2 * θ * minmod` of adjacent differences. -/
theorem slopeX_eq_minmod (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeX θ u i j = 2 * θ * minmod (u i j - u (i - 1) j) (u (i + 1) j - u i j) := by
  rw [slopeX_def,
    show (u (i + 1) j - u (i - 1) j) / 2 = ((u i j - u (i - 1) j) + (u (i + 1) j - u i j)) / 2
      by ring,
    minmod3_mid_eq_minmod]

theorem slopeY_eq_minmod (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeY θ u i j = 2 * θ * minmod (u i j - u i (j - 1)) (u i (j + 1) - u i j) := by
  rw [slopeY_def,
    show (u i (j + 1) - u i (j - 1)) / 2 = ((u i j - u i (j - 1)) + (u i (j + 1) - u i j)) / 2
      by ring,
    minmod3_mid_eq_minmod]

@[simp, grind =]
theorem slopeX_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : slopeX 0 u i j = 0 := by simp [slopeX]

@[simp, grind =]
theorem slopeY_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : slopeY 0 u i j = 0 := by simp [slopeY]

/-- Right $x$-face reconstructed value $\rho_{i+1/2,j}^- = \rho_{i,j} + \frac{1}{2}\sigma_{i,j}^x$.
-/
def faceXMinus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  u i j + slopeX θ u i j / 2

/-- Left $x$-face reconstructed value $\rho_{i-1/2,j}^+ = \rho_{i,j} - \frac{1}{2}\sigma_{i,j}^x$.
-/
def faceXPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  u i j - slopeX θ u i j / 2

/-- Top $y$-face reconstructed value $\rho_{i,j+1/2}^- = \rho_{i,j} + \frac{1}{2}\sigma_{i,j}^y$. -/
def faceYMinus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  u i j + slopeY θ u i j / 2

/-- Bottom $y$-face reconstructed value
$\rho_{i,j-1/2}^+ = \rho_{i,j} - \frac{1}{2}\sigma_{i,j}^y$. -/
def faceYPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  u i j - slopeY θ u i j / 2

theorem faceXMinus_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXMinus θ u i j = u i j + slopeX θ u i j / 2 := rfl

theorem faceXPlus_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXPlus θ u i j = u i j - slopeX θ u i j / 2 := rfl

theorem faceYMinus_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYMinus θ u i j = u i j + slopeY θ u i j / 2 := rfl

theorem faceYPlus_def (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYPlus θ u i j = u i j - slopeY θ u i j / 2 := rfl

@[simp, grind =]
theorem faceXMinus_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : faceXMinus 0 u i j = u i j := by
  simp [faceXMinus]

@[simp, grind =]
theorem faceXPlus_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : faceXPlus 0 u i j = u i j := by
  simp [faceXPlus]

@[simp, grind =]
theorem faceYMinus_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : faceYMinus 0 u i j = u i j := by
  simp [faceYMinus]

@[simp, grind =]
theorem faceYPlus_zero (u : ℤ → ℤ → ℝ) (i j : ℤ) : faceYPlus 0 u i j = u i j := by
  simp [faceYPlus]

theorem faceXMinus_add_faceXPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXMinus θ u i j + faceXPlus θ u i j = 2 * u i j := by
  rw [faceXMinus_def, faceXPlus_def]; ring

theorem faceXMinus_sub_faceXPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXMinus θ u i j - faceXPlus θ u i j = slopeX θ u i j := by
  rw [faceXMinus_def, faceXPlus_def]; ring

theorem faceYMinus_add_faceYPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYMinus θ u i j + faceYPlus θ u i j = 2 * u i j := by
  rw [faceYMinus_def, faceYPlus_def]; ring

theorem faceYMinus_sub_faceYPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYMinus θ u i j - faceYPlus θ u i j = slopeY θ u i j := by
  rw [faceYMinus_def, faceYPlus_def]; ring

/-- Specialization of `slopeX` at $\theta = 1/2$ to the standard two-argument `minmod` limiter. -/
theorem slopeX_half (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeX (1 / 2) u i j = minmod (u i j - u (i - 1) j) (u (i + 1) j - u i j) := by
  rw [slopeX_eq_minmod]; ring
/-- Specialization of `slopeY` at $\theta = 1/2$ to the standard two-argument `minmod` limiter. -/
theorem slopeY_half (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    slopeY (1 / 2) u i j = minmod (u i j - u i (j - 1)) (u i (j + 1) - u i j) := by
  rw [slopeY_eq_minmod]; ring
/-- At $\theta = 1/2$, `faceXMinus` coincides with `musclRightMinus` along row $j$. -/
theorem faceXMinus_half_eq_musclRightMinus (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXMinus (1 / 2) u i j = musclRightMinus (u (i - 1) j) (u i j) (u (i + 1) j) := by
  rw [faceXMinus_def, slopeX_half, musclRightMinus_def]; ring
/-- At $\theta = 1/2$, `faceXPlus` coincides with `musclLeftPlus` along row $j$. -/
theorem faceXPlus_half_eq_musclLeftPlus (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXPlus (1 / 2) u i j = musclLeftPlus (u (i - 1) j) (u i j) (u (i + 1) j) := by
  rw [faceXPlus_def, slopeX_half, musclLeftPlus_def]; ring
/-- At $\theta = 1/2$, `faceYMinus` coincides with `musclRightMinus` along column $i$. -/
theorem faceYMinus_half_eq_musclRightMinus (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYMinus (1 / 2) u i j = musclRightMinus (u i (j - 1)) (u i j) (u i (j + 1)) := by
  rw [faceYMinus_def, slopeY_half, musclRightMinus_def]; ring
/-- At $\theta = 1/2$, `faceYPlus` coincides with `musclLeftPlus` along column $i$. -/
theorem faceYPlus_half_eq_musclLeftPlus (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYPlus (1 / 2) u i j = musclLeftPlus (u i (j - 1)) (u i j) (u i (j + 1)) := by
  rw [faceYPlus_def, slopeY_half, musclLeftPlus_def]; ring

/-- Cell-wise linear MUSCL reconstruction polynomial on control volume $(i, j)$. -/
def reconCellPoly (dx dy θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) (z : ℝ × ℝ) : ℝ :=
  u i j + (slopeX θ u i j / dx) * (z.1 - cellCenter dx i) +
    (slopeY θ u i j / dy) * (z.2 - cellCenter dy j)
theorem reconCellPoly_def (dx dy θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) (z : ℝ × ℝ) :
    reconCellPoly dx dy θ u i j z = u i j + (slopeX θ u i j / dx) * (z.1 - cellCenter dx i) +
      (slopeY θ u i j / dy) * (z.2 - cellCenter dy j) := rfl
@[simp, grind =] theorem reconCellPoly_center (dx dy θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconCellPoly dx dy θ u i j (cellCenter dx i, cellCenter dy j) = u i j := by
  simp [reconCellPoly]

/-- Scaled $x$-derivative $\Delta x\,\partial_x \tilde{u}_{ij} = \sigma_{ij}^x$ (`dx ≠ 0`). -/
theorem dx_mul_deriv_reconCellPoly_x {dx : ℝ} (hdx : dx ≠ 0) (dy θ : ℝ)
    (u : ℤ → ℤ → ℝ) (i j : ℤ) (x₀ y : ℝ) :
    dx * deriv (fun x ↦ reconCellPoly dx dy θ u i j (x, y)) x₀ = slopeX θ u i j := by
  simp_rw [reconCellPoly_def]
  have hd : HasDerivAt (fun x ↦ u i j + slopeX θ u i j / dx * (x - cellCenter dx i) +
      slopeY θ u i j / dy * (y - cellCenter dy j)) (0 + slopeX θ u i j / dx * (1 - 0) + 0) x₀ :=
    ((hasDerivAt_const x₀ _).fun_add (((hasDerivAt_id x₀).fun_sub
      (hasDerivAt_const x₀ _)).const_mul _)).fun_add (hasDerivAt_const x₀ _)
  rw [hd.deriv]; field_simp [hdx]; ring
/-- Scaled $y$-derivative $\Delta y\,\partial_y \tilde{u}_{ij} = \sigma_{ij}^y$ (`dy ≠ 0`). -/
theorem dy_mul_deriv_reconCellPoly_y (dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0) (θ : ℝ)
    (u : ℤ → ℤ → ℝ) (i j : ℤ) (x y₀ : ℝ) :
    dy * deriv (fun y ↦ reconCellPoly dx dy θ u i j (x, y)) y₀ = slopeY θ u i j := by
  simp_rw [reconCellPoly_def]
  have hd : HasDerivAt (fun y ↦ u i j + slopeX θ u i j / dx * (x - cellCenter dx i) +
      slopeY θ u i j / dy * (y - cellCenter dy j)) (0 + (slopeY θ u i j / dy) * (1 - 0)) y₀ :=
    (hasDerivAt_const y₀ _).fun_add
      (((hasDerivAt_id y₀).fun_sub (hasDerivAt_const y₀ _)).const_mul _)
  rw [hd.deriv]; field_simp [hdy]; ring

/-- Evaluation of `reconCellPoly` at $(x_{i+1/2}, y_j)$ recovers `faceXMinus` (`dx ≠ 0`). -/
theorem reconCellPoly_right_face {dx : ℝ} (hdx : dx ≠ 0) (dy θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconCellPoly dx dy θ u i j (xHalf dx i, cellCenter dy j) = faceXMinus θ u i j := by
  rw [reconCellPoly_def]; dsimp only
  rw [sub_self, mul_zero, add_zero, faceXMinus_def, xHalf_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdx]; ring
/-- Evaluation of `reconCellPoly` at $(x_{i-1/2}, y_j)$ recovers `faceXPlus` (`dx ≠ 0`). -/
theorem reconCellPoly_left_face {dx : ℝ} (hdx : dx ≠ 0) (dy θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconCellPoly dx dy θ u i j (xHalf dx (i - 1), cellCenter dy j) = faceXPlus θ u i j := by
  rw [reconCellPoly_def]; dsimp only
  rw [sub_self, mul_zero, add_zero, faceXPlus_def, xHalf_sub_one_eq_cellLeftEdge, cellLeftEdge_def,
    cellCenter_def]; field_simp [hdx]; ring
/-- Evaluation of `reconCellPoly` at $(x_i, y_{j+1/2})$ recovers `faceYMinus` (`dy ≠ 0`). -/
theorem reconCellPoly_top_face (dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0) (θ : ℝ)
    (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconCellPoly dx dy θ u i j (cellCenter dx i, yHalf dy j) = faceYMinus θ u i j := by
  rw [reconCellPoly_def]; dsimp only
  rw [sub_self, mul_zero, add_zero, faceYMinus_def, yHalf_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdy]; ring
/-- Evaluation of `reconCellPoly` at $(x_i, y_{j-1/2})$ recovers `faceYPlus` (`dy ≠ 0`). -/
theorem reconCellPoly_bottom_face (dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0) (θ : ℝ)
    (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    reconCellPoly dx dy θ u i j (cellCenter dx i, yHalf dy (j - 1)) = faceYPlus θ u i j := by
  rw [reconCellPoly_def]; dsimp only
  rw [sub_self, mul_zero, add_zero, faceYPlus_def, yHalf_sub_one_eq_cellLeftEdge, cellLeftEdge_def,
    cellCenter_def]; field_simp [hdy]; ring

private lemma setIntegral_Ico_affine_cell {d : ℝ} (hd : 0 < d) (c s : ℝ) (k : ℤ) :
    (∫ x in Ico (cellLeftEdge d k) (cellRightEdge d k), (c + s * (x - cellCenter d k))) =
      d * c := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (cellLeftEdge_lt_cellRightEdge hd k).le]
  have hdF : ∀ x ∈ uIcc (cellLeftEdge d k) (cellRightEdge d k),
      HasDerivAt (fun x ↦ c * x + s * ((x - cellCenter d k) * (x - cellCenter d k) / 2))
        (c + s * (x - cellCenter d k)) x := fun x _ ↦ by
    let d1 : HasDerivAt (fun y ↦ y - cellCenter d k) (1 - 0) x :=
      (hasDerivAt_id x).sub (hasDerivAt_const x (cellCenter d k))
    exact (((hasDerivAt_id x).const_mul c).add
      (((d1.mul d1).div_const 2).const_mul s)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF ((continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _),
    cellLeftEdge_def, cellRightEdge_def, cellCenter_def]; ring

/-- Exact 2D cell-average conservation of `reconCellPoly` on `cellBox dx dy i j` (`dx, dy > 0`). -/
theorem cellAvg_reconCellPoly {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (θ : ℝ)
    (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    IntegrableOn (reconCellPoly dx dy θ u i j) (cellBox dx dy i j) volume ∧
      (dx * dy)⁻¹ * ∫ z in cellBox dx dy i j, reconCellPoly dx dy θ u i j z = u i j := by
  have hc : Continuous (reconCellPoly dx dy θ u i j) :=
    continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_const)) |>.add
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hint : IntegrableOn (reconCellPoly dx dy θ u i j) (cellBox dx dy i j) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (by rw [cellBox_def]; exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  refine ⟨hint, ?_⟩
  rw [cellBox_def, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [reconCellPoly_def, setIntegral_Ico_affine_cell hdy]
  have hx : (fun x : ℝ ↦ dy * (u i j + slopeX θ u i j / dx * (x - cellCenter dx i))) =
      fun x : ℝ ↦ dy * u i j + (dy * (slopeX θ u i j / dx)) * (x - cellCenter dx i) := by
    ext x; ring
  rw [hx, setIntegral_Ico_affine_cell hdx]; field_simp [hdx.ne', hdy.ne']

end MinmodAndMUSCL

/-! ### 4. Discrete Convolutions, Numerical Fluxes, FO/SO Schemes, and CFL Conditions -/

section SchemesAndCFL

/-- Midpoint-quadrature discrete $x$-convolution $\boldsymbol{A}_{i+1/2,j}$ at $(x_{i+1/2}, y_j)$.
-/
def convA {m N : ℕ} (dx dy : ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) : Fin m → ℝ :=
  fun q ↦ dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
    η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2

/-- Midpoint-quadrature discrete $y$-convolution $\boldsymbol{B}_{i,j+1/2}$ at $(x_i, y_{j+1/2})$.
-/
def convB {m N : ℕ} (dx dy : ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) : Fin m → ℝ :=
  fun q ↦ dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
    ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2

theorem convA_def {m N : ℕ} (dx dy : ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) (q : Fin m) :
    convA dx dy η u i j q = dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
      η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2 := rfl

theorem convB_def {m N : ℕ} (dx dy : ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) (q : Fin m) :
    convB dx dy ν u i j q = dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
      ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2 := rfl

/-- Midpoint-quadrature difference form of `convA` with $(x_{i+1/2} - x_l, y_j - y_p)$. -/
theorem convA_eq_midpoint_diff {m N : ℕ} (dx dy : ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) (q : Fin m) :
    convA dx dy η u i j q = dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
      η q k (xHalf dx i - cellCenter dx p.1, cellCenter dy j - cellCenter dy p.2) *
        u k p.1 p.2 := by
  rw [convA_def]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ tsum_congr fun p ↦ congrArg (· * _) ?_)
  congr 1; ext <;> simp only [xHalf_def, cellRightEdge_def, cellCenter_def, Int.cast_sub] <;> ring
/-- Midpoint-quadrature difference form of `convB` with $(x_i - x_l, y_{j+1/2} - y_p)$. -/
theorem convB_eq_midpoint_diff {m N : ℕ} (dx dy : ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (i j : ℤ) (q : Fin m) :
    convB dx dy ν u i j q = dx * dy * ∑ k : Fin N, ∑' p : ℤ × ℤ,
      ν q k (cellCenter dx i - cellCenter dx p.1, yHalf dy j - cellCenter dy p.2) *
        u k p.1 p.2 := by
  rw [convB_def]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ tsum_congr fun p ↦ congrArg (· * _) ?_)
  congr 1; ext <;> simp only [yHalf_def, cellRightEdge_def, cellCenter_def, Int.cast_sub] <;> ring

/-- Summability of each `convA` series under `KernelReg` and summable $|u^k|$. -/
theorem summable_convA_series {m N : ℕ} [NeZero m] [NeZero N] (dx dy : ℝ)
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν) {u : Fin N → ℤ → ℤ → ℝ} {k : Fin N}
    (hsum : Summable fun p : ℤ × ℤ ↦ |u k p.1 p.2|) (q : Fin m) (i j : ℤ) :
    Summable (fun p : ℤ × ℤ ↦
      η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2) :=
  Summable.of_norm_bounded (hsum.mul_left (kernelSupNorm η)) fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_kernel_le_kernelSupNorm hKer q k _) (abs_nonneg _)
/-- Summability of each `convB` series under `KernelReg` and summable $|u^k|$. -/
theorem summable_convB_series {m N : ℕ} [NeZero m] [NeZero N] (dx dy : ℝ)
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} (hKer : KernelReg η ν) {u : Fin N → ℤ → ℤ → ℝ} {k : Fin N}
    (hsum : Summable fun p : ℤ × ℤ ↦ |u k p.1 p.2|) (q : Fin m) (i j : ℤ) :
    Summable (fun p : ℤ × ℤ ↦
      ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2) :=
  Summable.of_norm_bounded (hsum.mul_left (kernelSupNorm ν)) fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_kernel_nu_le_kernelSupNorm hKer q k _) (abs_nonneg _)

/-- Lax–Friedrichs $x$-interface numerical flux $F_{i+1/2,j}^k(u, v)$, built directly on
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
def numFluxX {m N : ℕ} (f : Fin N → FluxInput m → ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) (uL uR : ℝ) : ℝ :=
  laxFriedrichsFlux (fun ρ ↦ f k (t, xHalf dx i, cellCenter dy j, ρ, convA dx dy η u i j))
    (α / (dt / dx)) uL uR

/-- Lax–Friedrichs $y$-interface numerical flux $G_{i,j+1/2}^k(u, v)$, built directly on
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
def numFluxY {m N : ℕ} (g : Fin N → FluxInput m → ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) (uL uR : ℝ) : ℝ :=
  laxFriedrichsFlux (fun ρ ↦ g k (t, cellCenter dx i, yHalf dy j, ρ, convB dx dy ν u i j))
    (β / (dt / dy)) uL uR

theorem numFluxX_def {m N : ℕ} (f : Fin N → FluxInput m → ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) (uL uR : ℝ) :
    numFluxX f η dx dy dt α t u k i j uL uR =
      (f k (t, xHalf dx i, cellCenter dy j, uL, convA dx dy η u i j) +
        f k (t, xHalf dx i, cellCenter dy j, uR, convA dx dy η u i j)) / 2 -
        α * (uR - uL) / (2 * (dt / dx)) := by
  rw [numFluxX, laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]; ring

theorem numFluxY_def {m N : ℕ} (g : Fin N → FluxInput m → ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) (uL uR : ℝ) :
    numFluxY g ν dx dy dt β t u k i j uL uR =
      (g k (t, cellCenter dx i, yHalf dy j, uL, convB dx dy ν u i j) +
        g k (t, cellCenter dx i, yHalf dy j, uR, convB dx dy ν u i j)) / 2 -
        β * (uR - uL) / (2 * (dt / dy)) := by
  rw [numFluxY, laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]; ring

/-- Dimensional $x$-sweep $V_{ij}^k$ with doubled mesh ratio $2 \Delta t / \Delta x$. -/
def xSweep {m N : ℕ} (f : Fin N → FluxInput m → ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  u k i j - 2 * (dt / dx) *
    (numFluxX f η dx dy dt α t u k i j (faceXMinus θ (u k) i j) (faceXPlus θ (u k) (i + 1) j) -
      numFluxX f η dx dy dt α t u k (i - 1) j (faceXMinus θ (u k) (i - 1) j)
        (faceXPlus θ (u k) i j))

/-- Dimensional $y$-sweep $W_{ij}^k$ with doubled mesh ratio $2 \Delta t / \Delta y$. -/
def ySweep {m N : ℕ} (g : Fin N → FluxInput m → ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  u k i j - 2 * (dt / dy) *
    (numFluxY g ν dx dy dt β t u k i j (faceYMinus θ (u k) i j) (faceYPlus θ (u k) i (j + 1)) -
      numFluxY g ν dx dy dt β t u k i (j - 1) (faceYMinus θ (u k) i (j - 1))
        (faceYPlus θ (u k) i j))

/-- Forward Euler MUSCL update expressed as the arithmetic mean `(V + W) / 2` of the dimensional
sweeps. -/
def eulerStep {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  (xSweep f η dx dy dt θ α t u k i j + ySweep g ν dx dy dt θ β t u k i j) / 2

theorem xSweep_def {m N : ℕ} (f : Fin N → FluxInput m → ℝ) (η : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    xSweep f η dx dy dt θ α t u k i j = u k i j - 2 * (dt / dx) *
      (numFluxX f η dx dy dt α t u k i j (faceXMinus θ (u k) i j) (faceXPlus θ (u k) (i + 1) j) -
        numFluxX f η dx dy dt α t u k (i - 1) j (faceXMinus θ (u k) (i - 1) j)
          (faceXPlus θ (u k) i j)) := rfl

theorem ySweep_def {m N : ℕ} (g : Fin N → FluxInput m → ℝ) (ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    ySweep g ν dx dy dt θ β t u k i j = u k i j - 2 * (dt / dy) *
      (numFluxY g ν dx dy dt β t u k i j (faceYMinus θ (u k) i j) (faceYPlus θ (u k) i (j + 1)) -
        numFluxY g ν dx dy dt β t u k i (j - 1) (faceYMinus θ (u k) i (j - 1))
          (faceYPlus θ (u k) i j)) := rfl

theorem eulerStep_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    eulerStep f g η ν dx dy dt θ α β t u k i j =
      (xSweep f η dx dy dt θ α t u k i j + ySweep g ν dx dy dt θ β t u k i j) / 2 := rfl

/-- Exact equality between `(V + W) / 2` and the unsplit 2D forward Euler MUSCL step. -/
theorem eulerStep_eq_explicit {m N : ℕ} (f g : Fin N → FluxInput m → ℝ)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (dx dy dt θ α β : ℝ) (t : ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    eulerStep f g η ν dx dy dt θ α β t u k i j =
      u k i j - (dt / dx) *
        (numFluxX f η dx dy dt α t u k i j (faceXMinus θ (u k) i j) (faceXPlus θ (u k) (i + 1) j) -
          numFluxX f η dx dy dt α t u k (i - 1) j (faceXMinus θ (u k) (i - 1) j)
            (faceXPlus θ (u k) i j)) -
      (dt / dy) *
        (numFluxY g ν dx dy dt β t u k i j (faceYMinus θ (u k) i j) (faceYPlus θ (u k) i (j + 1)) -
          numFluxY g ν dx dy dt β t u k i (j - 1) (faceYMinus θ (u k) i (j - 1))
            (faceYPlus θ (u k) i j)) := by
  rw [eulerStep_def, xSweep_def, ySweep_def]; ring

/-- First-order 2D Lax–Friedrichs finite-volume update operator. -/
def foStep {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  u k i j - (dt / dx) *
      (numFluxX f η dx dy dt α t u k i j (u k i j) (u k (i + 1) j) -
        numFluxX f η dx dy dt α t u k (i - 1) j (u k (i - 1) j) (u k i j)) -
    (dt / dy) *
      (numFluxY g ν dx dy dt β t u k i j (u k i j) (u k i (j + 1)) -
        numFluxY g ν dx dy dt β t u k i (j - 1) (u k i (j - 1)) (u k i j))

theorem foStep_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    foStep f g η ν dx dy dt α β t u k i j =
      u k i j - (dt / dx) *
          (numFluxX f η dx dy dt α t u k i j (u k i j) (u k (i + 1) j) -
            numFluxX f η dx dy dt α t u k (i - 1) j (u k (i - 1) j) (u k i j)) -
        (dt / dy) *
          (numFluxY g ν dx dy dt β t u k i j (u k i j) (u k i (j + 1)) -
            numFluxY g ν dx dy dt β t u k i (j - 1) (u k i (j - 1)) (u k i j)) := rfl

/-- Setting $\theta = 0$ in `eulerStep` recovers the first-order update `foStep`. -/
@[simp, grind =]
theorem eulerStep_zero_theta_eq_foStep {m N : ℕ} (f g : Fin N → FluxInput m → ℝ)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (dx dy dt α β : ℝ) (t : ℝ)
    (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    eulerStep f g η ν dx dy dt 0 α β t u k i j =
      foStep f g η ν dx dy dt α β t u k i j := by
  rw [eulerStep_eq_explicit, foStep_def]
  simp only [faceXMinus_zero, faceXPlus_zero, faceYMinus_zero, faceYPlus_zero]

/-- Discrete solution sequence of the first-order finite-volume scheme. -/
def foState {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) : ℕ → Fin N → ℤ → ℤ → ℝ
  | 0 => initCellAvg dx dy ρ₀
  | n + 1 => foStep f g η ν dx dy dt α β (timePoint dt n)
      (foState f g η ν dx dy dt α β ρ₀ n)

/-- Piecewise-constant space-time approximate solution for the first-order scheme. -/
def foApprox {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  piecewiseConstApprox dx dy dt (foState f g η ν dx dy dt α β ρ₀) k t z

/-- Two-stage SSP-RK2 update advancing one time step $\Delta t$. -/
def soStep {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  (u k i j + eulerStep f g η ν dx dy dt θ α β (t + dt)
    (eulerStep f g η ν dx dy dt θ α β t u) k i j) / 2

theorem soStep_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (t : ℝ) (u : Fin N → ℤ → ℤ → ℝ) (k : Fin N) (i j : ℤ) :
    soStep f g η ν dx dy dt θ α β t u k i j =
      (u k i j + eulerStep f g η ν dx dy dt θ α β (t + dt)
        (eulerStep f g η ν dx dy dt θ α β t u) k i j) / 2 := rfl

/-- Discrete solution sequence of the second-order MUSCL SSP-RK2 scheme. -/
def soState {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) : ℕ → Fin N → ℤ → ℤ → ℝ
  | 0 => initCellAvg dx dy ρ₀
  | n + 1 => soStep f g η ν dx dy dt θ α β (timePoint dt n)
      (soState f g η ν dx dy dt θ α β ρ₀ n)

/-- First Runge–Kutta stage $\rho^{(1)}$ at time level $n$. -/
def rk2Stage1 {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (n : ℕ) : Fin N → ℤ → ℤ → ℝ :=
  eulerStep f g η ν dx dy dt θ α β (timePoint dt n)
    (soState f g η ν dx dy dt θ α β ρ₀ n)

/-- Second Runge–Kutta stage $\rho^{(2)}$ at time level $n$. -/
def rk2Stage2 {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (n : ℕ) : Fin N → ℤ → ℤ → ℝ :=
  eulerStep f g η ν dx dy dt θ α β (timePoint dt (n + 1))
    (rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n)

@[simp, grind =]
theorem foState_zero {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    foState f g η ν dx dy dt α β ρ₀ 0 = initCellAvg dx dy ρ₀ := rfl

@[simp, grind =]
theorem foState_succ {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (n : ℕ) :
    foState f g η ν dx dy dt α β ρ₀ (n + 1) =
      foStep f g η ν dx dy dt α β (timePoint dt n) (foState f g η ν dx dy dt α β ρ₀ n) := rfl

@[simp, grind =]
theorem soState_zero {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    soState f g η ν dx dy dt θ α β ρ₀ 0 = initCellAvg dx dy ρ₀ := rfl

theorem soState_succ_eq_avg {m N : ℕ} (f g : Fin N → FluxInput m → ℝ)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ)
    (n : ℕ) (k : Fin N) (i j : ℤ) :
    soState f g η ν dx dy dt θ α β ρ₀ (n + 1) k i j =
      (soState f g η ν dx dy dt θ α β ρ₀ n k i j +
        rk2Stage2 f g η ν dx dy dt θ α β ρ₀ n k i j) / 2 := by
  change soStep f g η ν dx dy dt θ α β (timePoint dt n) _ k i j = _
  rw [soStep_def, ← timePoint_succ]
  rfl

/-- Piecewise-constant space-time approximation $\boldsymbol{\rho}_\Delta$ for the second-order
scheme. -/
def soApprox {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  piecewiseConstApprox dx dy dt (soState f g η ν dx dy dt θ α β ρ₀) k t z

theorem soApprox_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (t : ℝ) (z : ℝ × ℝ) :
    soApprox f g η ν dx dy dt θ α β ρ₀ k t z =
      piecewiseConstApprox dx dy dt (soState f g η ν dx dy dt θ α β ρ₀) k t z := rfl

theorem foApprox_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (t : ℝ) (z : ℝ × ℝ) :
    foApprox f g η ν dx dy dt α β ρ₀ k t z =
      piecewiseConstApprox dx dy dt (foState f g η ν dx dy dt α β ρ₀) k t z := rfl

/-- Two-dimensional positivity CFL condition for the second-order MUSCL SSP-RK2 scheme
(`2 * (dt / dx)` and `2 * (dt / dy)` bounded in terms of `α`, `β`, `θ`, and `fluxDerivRhoNorm`). -/
def CFL2D {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (dt dx dy θ α β : ℝ) : Prop :=
  ∀ k : Fin N,
    2 * (dt / dx) ≤
      min 1 (min (4 - 6 * (2 * α) * (1 + θ)) (6 * (2 * α))) /
        (6 * (1 + θ) * fluxDerivRhoNorm (f k) + 1) ∧
    2 * (dt / dy) ≤
      min 1 (min (4 - 6 * (2 * β) * (1 + θ)) (6 * (2 * β))) /
        (6 * (1 + θ) * fluxDerivRhoNorm (g k) + 1)

theorem cfl2D_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (dt dx dy θ α β : ℝ) :
    CFL2D f g dt dx dy θ α β ↔ ∀ k : Fin N,
      2 * (dt / dx) ≤
        min 1 (min (4 - 6 * (2 * α) * (1 + θ)) (6 * (2 * α))) /
          (6 * (1 + θ) * fluxDerivRhoNorm (f k) + 1) ∧
      2 * (dt / dy) ≤
        min 1 (min (4 - 6 * (2 * β) * (1 + θ)) (6 * (2 * β))) /
          (6 * (1 + θ) * fluxDerivRhoNorm (g k) + 1) := Iff.rfl

/-- Two-dimensional positivity CFL condition for the first-order scheme ($\theta = 0$). -/
def CFLFO {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (dt dx dy α β : ℝ) : Prop :=
  CFL2D f g dt dx dy 0 α β

theorem cflFO_iff {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (dt dx dy α β : ℝ) :
    CFLFO f g dt dx dy α β ↔ ∀ k : Fin N,
      2 * (dt / dx) ≤
        min 1 (min (4 - 6 * (2 * α)) (6 * (2 * α))) / (6 * fluxDerivRhoNorm (f k) + 1) ∧
      2 * (dt / dy) ≤
        min 1 (min (4 - 6 * (2 * β)) (6 * (2 * β))) / (6 * fluxDerivRhoNorm (g k) + 1) := by
  simp [CFLFO, CFL2D]

theorem rk2Stage1_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (n : ℕ) :
    rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n =
      eulerStep f g η ν dx dy dt θ α β (timePoint dt n)
        (soState f g η ν dx dy dt θ α β ρ₀ n) := rfl

theorem rk2Stage2_def {m N : ℕ} (f g : Fin N → FluxInput m → ℝ) (η ν : Fin m → Fin N → ℝ × ℝ → ℝ)
    (dx dy dt θ α β : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (n : ℕ) :
    rk2Stage2 f g η ν dx dy dt θ α β ρ₀ n =
      eulerStep f g η ν dx dy dt θ α β (timePoint dt (n + 1))
        (rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n) := rfl

theorem CFL2D.x {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {dt dx dy θ α β : ℝ}
    (h : CFL2D f g dt dx dy θ α β) (k : Fin N) :
    2 * (dt / dx) ≤
      min 1 (min (4 - 6 * (2 * α) * (1 + θ)) (6 * (2 * α))) /
        (6 * (1 + θ) * fluxDerivRhoNorm (f k) + 1) := (h k).1

theorem CFL2D.y {m N : ℕ} {f g : Fin N → FluxInput m → ℝ} {dt dx dy θ α β : ℝ}
    (h : CFL2D f g dt dx dy θ α β) (k : Fin N) :
    2 * (dt / dy) ≤
      min 1 (min (4 - 6 * (2 * β) * (1 + θ)) (6 * (2 * β))) /
        (6 * (1 + θ) * fluxDerivRhoNorm (g k) + 1) := (h k).2

end SchemesAndCFL

end Papers.arxiv_2412_18475
