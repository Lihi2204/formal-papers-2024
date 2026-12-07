module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2401_15941.LDGBasisFluxes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\mathcal{Q}^{\mathbf{k}}$ and $\mathcal{Q}^0$ LDG Bilinear Operators and Marshak Fluxes

Formalization under standard Lean axioms of the general $\mathcal{Q}^{\mathbf{k}}$ ($k = 0, 1, 2$)
and $\mathcal{Q}^0$ discrete LDG bilinear operators $\mathcal{K}_h, \mathcal{L}_h, \mathcal{C}_h,
\mathcal{F}_h, \mathcal{D}_h$, conservative flux telescoping against `1`, non-conservative predictor
volume residuals, and Remark 2 Marshak boundary flux consistency on 1D/2D periodic and homogeneous
Neumann grids from Sections 3.1–3.2 and 3.6 of Zheng, Tang, Zhang, and Xiong
(`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- Gradient and divergence $\mathcal{Q}^0$ bilinear forms:
  `ldgKPeriodic1D`, `ldgLPeriodic1D`, `ldgKNeumann1D`, `ldgLNeumann1D`, `ldgFluxDivPeriodic2D`,
  `ldgFluxDivNeumann2D`, `ldgKPeriodic2D`, `ldgLPeriodic2D`, `ldgKNeumann2D`, `ldgLNeumann2D`.
- Nonlinear diffusion and non-conservative predictor $\mathcal{Q}^0$ bilinear forms:
  `ldgCPeriodic2D`, `ldgFPeriodic2D`, `ldgDPeriodic2D`, `ldgCNeumann2D`, `ldgFNeumann2D`,
  `ldgDNeumann2D`.
- General $\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$) space, $L^2$ inner product, and
  LDG operators:
  `QkCellCoeff`, `constQkCellCoeff`, `cellBasis1DDeriv`, `hasDerivAt_cellBasis1D`,
  `evalLocalQk`, `gradXLocalQk`, `gradYLocalQk`, `l2InnerQk`, `l2InnerQk_eq_sum_coeff`,
  `l2InnerQk_const_one`, `ldgFluxDivPeriodic2DQk`, `ldgFluxDivNeumann2DQk`,
  `ldgLPeriodic2DQk`, `ldgKPeriodic2DQk`, `ldgCPeriodic2DQk`, `ldgFPeriodic2DQk`,
  `ldgDPeriodic2DQk`, `ldgLNeumann2DQk`, `ldgKNeumann2DQk`, `ldgCNeumann2DQk`,
  `ldgFNeumann2DQk`, `ldgDNeumann2DQk`, `ldgLPeriodic2DQk_const_one`,
  `ldgCPeriodic2DQk_const_one`, `ldgFPeriodic2DQk_const_one`, `ldgDPeriodic2DQk_const_one`,
  `ldgLNeumann2DQk_const_one`, `ldgCNeumann2DQk_const_one`, `ldgFNeumann2DQk_const_one`,
  `ldgDNeumann2DQk_const_one`, and $\mathcal{Q}^0$ specialization bridges `*_q0_eq`.
- Conservative telescoping identities and non-conservative residual separation:
  `ldgFluxDivPeriodic2D_const_one`, `ldgFluxDivNeumann2D_const_one`,
  `ldgLPeriodic2D_const_one`, `ldgLNeumann2D_const_one`, `ldgCPeriodic2D_const_one`,
  `ldgFPeriodic2D_const_one`, `ldgCNeumann2D_const_one`, `ldgFNeumann2D_const_one`,
  `ldgDPeriodic2D_const_one`, `ldgDNeumann2D_const_one`, `witness_ldgDPeriodic2D_nonconservative`.
- Remark 2 Marshak numerical boundary fluxes:
  `marshakLeftScalarFlux`, `marshakLeftNormalFlux`, `marshakRightScalarFlux`,
  `marshakRightNormalFlux`, `marshakCorrectorNormalFlux`, `marshakLeft_consistency`,
  `marshakRight_consistency`, `marshakCorrector_consistency`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.1–3.2 (Eqs. (3.1)–(3.2) and unnumbered operator definitions, lines 445–540):
    $W_h^{\mathbf{k}}$ expansion, $\pmb{\mathcal{L}}_h, \pmb{\mathcal{K}}_h, \pmb{\mathcal{C}}_h,
    \pmb{\mathcal{F}}_h, \pmb{\mathcal{D}}_h$.
  - Remark 2 (Eq. (3.13), lines 839–871): numerical boundary fluxes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators

/-! ### $\mathcal{Q}^0$ Gradient, Divergence, and Nonlinear Diffusion Forms -/

section LDGBilinearForms

/-- 1D periodic $\mathcal{Q}^0$ LDG gradient bilinear form `K_h(u, v)` on `ZMod N`. -/
def ldgKPeriodic1D {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, (altScalarFlux (u (i + 1)) (u i) - altScalarFlux (u i) (u (i - 1))) * v i

/-- Definitional unfolding of `ldgKPeriodic1D`. -/
theorem ldgKPeriodic1D_def {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) : ldgKPeriodic1D u v =
    ∑ i : ZMod N, (altScalarFlux (u (i + 1)) (u i) - altScalarFlux (u i) (u (i - 1))) * v i := by
  rfl

/-- 1D periodic $\mathcal{Q}^0$ LDG divergence bilinear form `L_h(p, μ)` on `ZMod N`. -/
def ldgLPeriodic1D {N : ℕ} [NeZero N] (p μ : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N,
    (altVectorNormalFlux (p (i + 1)) (p i) - altVectorNormalFlux (p i) (p (i - 1))) * μ i

/-- Definitional unfolding of `ldgLPeriodic1D`. -/
theorem ldgLPeriodic1D_def {N : ℕ} [NeZero N] (p μ : ZMod N → ℝ) : ldgLPeriodic1D p μ =
    ∑ i : ZMod N,
      (altVectorNormalFlux (p (i + 1)) (p i) - altVectorNormalFlux (p i) (p (i - 1))) * μ i := by
  rfl

/-- 1D homogeneous Neumann $\mathcal{Q}^0$ LDG gradient bilinear form `K_h(u, v)` on `Fin N`. -/
def ldgKNeumann1D {N : ℕ} (u v : Fin N → ℝ) : ℝ := ∑ i : Fin N,
  ((if h : i.1 + 1 < N then altScalarFlux (u ⟨i.1 + 1, h⟩) (u i) else u i) -
   (if h : 0 < i.1 then altScalarFlux (u i) (u ⟨i.1 - 1, by omega⟩) else u i)) * v i

/-- Definitional unfolding of `ldgKNeumann1D`. -/
theorem ldgKNeumann1D_def {N : ℕ} (u v : Fin N → ℝ) : ldgKNeumann1D u v = ∑ i : Fin N,
  ((if h : i.1 + 1 < N then altScalarFlux (u ⟨i.1 + 1, h⟩) (u i) else u i) -
   (if h : 0 < i.1 then altScalarFlux (u i) (u ⟨i.1 - 1, by omega⟩) else u i)) * v i := by rfl

/-- 1D homogeneous Neumann $\mathcal{Q}^0$ LDG divergence bilinear form `L_h(p, μ)` on `Fin N`. -/
def ldgLNeumann1D {N : ℕ} (p μ : Fin N → ℝ) : ℝ := ∑ i : Fin N,
  ((if h : i.1 + 1 < N then altVectorNormalFlux (p ⟨i.1 + 1, h⟩) (p i) else 0) -
   (if h : 0 < i.1 then altVectorNormalFlux (p i) (p ⟨i.1 - 1, by omega⟩) else 0)) * μ i

/-- Definitional unfolding of `ldgLNeumann1D`. -/
theorem ldgLNeumann1D_def {N : ℕ} (p μ : Fin N → ℝ) : ldgLNeumann1D p μ = ∑ i : Fin N,
  ((if h : i.1 + 1 < N then altVectorNormalFlux (p ⟨i.1 + 1, h⟩) (p i) else 0) -
   (if h : 0 < i.1 then altVectorNormalFlux (p i) (p ⟨i.1 - 1, by omega⟩) else 0)) * μ i := by
  rfl

/-- General 2D periodic conservative numerical-flux divergence form on `ZMod Nx × ZMod Ny`. -/
def ldgFluxDivPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Fx Fy : ZMod Nx × ZMod Ny → ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) : ℝ := ∑ c : ZMod Nx × ZMod Ny,
  (hy * (Fx c - Fx (c.1 - 1, c.2)) + hx * (Fy c - Fy (c.1, c.2 - 1))) * μ c

/-- Definitional unfolding of `ldgFluxDivPeriodic2D`. -/
theorem ldgFluxDivPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Fx Fy μ : ZMod Nx × ZMod Ny → ℝ) : ldgFluxDivPeriodic2D hx hy Fx Fy μ =
  ∑ c : ZMod Nx × ZMod Ny,
    (hy * (Fx c - Fx (c.1 - 1, c.2)) + hx * (Fy c - Fy (c.1, c.2 - 1))) * μ c := by rfl

/-- General 2D homogeneous Neumann conservative numerical-flux divergence form on
`Fin Nx × Fin Ny`. -/
def ldgFluxDivNeumann2D {Nx Ny : ℕ} (hx hy : ℝ)
    (Fx Fy : Fin Nx × Fin Ny → ℝ) (μ : Fin Nx × Fin Ny → ℝ) : ℝ := ∑ c : Fin Nx × Fin Ny,
  (hy * ((if c.1.1 + 1 < Nx then Fx c else 0) -
      (if h : 0 < c.1.1 then Fx (⟨c.1.1 - 1, by omega⟩, c.2) else 0)) +
   hx * ((if c.2.1 + 1 < Ny then Fy c else 0) -
      (if h : 0 < c.2.1 then Fy (c.1, ⟨c.2.1 - 1, by omega⟩) else 0))) * μ c

/-- Definitional unfolding of `ldgFluxDivNeumann2D`. -/
theorem ldgFluxDivNeumann2D_def {Nx Ny : ℕ} (hx hy : ℝ) (Fx Fy μ : Fin Nx × Fin Ny → ℝ) :
    ldgFluxDivNeumann2D hx hy Fx Fy μ = ∑ c : Fin Nx × Fin Ny,
      (hy * ((if c.1.1 + 1 < Nx then Fx c else 0) -
          (if h : 0 < c.1.1 then Fx (⟨c.1.1 - 1, by omega⟩, c.2) else 0)) +
       hx * ((if c.2.1 + 1 < Ny then Fy c else 0) -
          (if h : 0 < c.2.1 then Fy (c.1, ⟨c.2.1 - 1, by omega⟩) else 0))) * μ c := by rfl

/-- 2D periodic $\mathcal{Q}^0$ LDG gradient bilinear form `K_h(u, υ)` on `ZMod Nx × ZMod Ny`. -/
def ldgKPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (υ : ZMod Nx × ZMod Ny → ℝ × ℝ) : ℝ := ∑ c : ZMod Nx × ZMod Ny,
  (hy * (altScalarFlux (u (c.1 + 1, c.2)) (u c) - altScalarFlux (u c) (u (c.1 - 1, c.2))) *
      (υ c).1 +
   hx * (altScalarFlux (u (c.1, c.2 + 1)) (u c) - altScalarFlux (u c) (u (c.1, c.2 - 1))) *
      (υ c).2)

/-- Definitional unfolding of `ldgKPeriodic2D`. -/
theorem ldgKPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (υ : ZMod Nx × ZMod Ny → ℝ × ℝ) : ldgKPeriodic2D hx hy u υ =
  ∑ c : ZMod Nx × ZMod Ny,
    (hy * (altScalarFlux (u (c.1 + 1, c.2)) (u c) - altScalarFlux (u c) (u (c.1 - 1, c.2))) *
        (υ c).1 +
     hx * (altScalarFlux (u (c.1, c.2 + 1)) (u c) - altScalarFlux (u c) (u (c.1, c.2 - 1))) *
        (υ c).2) := by rfl

/-- 2D periodic $\mathcal{Q}^0$ LDG divergence bilinear form `L_h(p, μ)` on `ZMod Nx × ZMod Ny`.
-/
def ldgLPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → ℝ × ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) : ℝ := ∑ c : ZMod Nx × ZMod Ny,
  (hy * (altVectorNormalFlux (p (c.1 + 1, c.2)).1 (p c).1 -
      altVectorNormalFlux (p c).1 (p (c.1 - 1, c.2)).1) +
   hx * (altVectorNormalFlux (p (c.1, c.2 + 1)).2 (p c).2 -
      altVectorNormalFlux (p c).2 (p (c.1, c.2 - 1)).2)) * μ c

/-- Definitional unfolding of `ldgLPeriodic2D`. -/
theorem ldgLPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → ℝ × ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) : ldgLPeriodic2D hx hy p μ =
  ∑ c : ZMod Nx × ZMod Ny,
    (hy * (altVectorNormalFlux (p (c.1 + 1, c.2)).1 (p c).1 -
        altVectorNormalFlux (p c).1 (p (c.1 - 1, c.2)).1) +
     hx * (altVectorNormalFlux (p (c.1, c.2 + 1)).2 (p c).2 -
        altVectorNormalFlux (p c).2 (p (c.1, c.2 - 1)).2)) * μ c := by rfl

/-- 2D homogeneous Neumann $\mathcal{Q}^0$ LDG gradient bilinear form `K_h(u, υ)` on
`Fin Nx × Fin Ny`. -/
def ldgKNeumann2D {Nx Ny : ℕ} (hx hy : ℝ) (u : Fin Nx × Fin Ny → ℝ)
    (υ : Fin Nx × Fin Ny → ℝ × ℝ) : ℝ := ∑ c : Fin Nx × Fin Ny,
  (hy * ((if h : c.1.1 + 1 < Nx then altScalarFlux (u (⟨c.1.1 + 1, h⟩, c.2)) (u c) else u c) -
      (if h : 0 < c.1.1 then altScalarFlux (u c) (u (⟨c.1.1 - 1, by omega⟩, c.2)) else u c)) *
      (υ c).1 +
   hx * ((if h : c.2.1 + 1 < Ny then altScalarFlux (u (c.1, ⟨c.2.1 + 1, h⟩)) (u c) else u c) -
      (if h : 0 < c.2.1 then altScalarFlux (u c) (u (c.1, ⟨c.2.1 - 1, by omega⟩)) else u c)) *
      (υ c).2)

/-- Definitional unfolding of `ldgKNeumann2D`. -/
theorem ldgKNeumann2D_def {Nx Ny : ℕ} (hx hy : ℝ) (u : Fin Nx × Fin Ny → ℝ)
    (υ : Fin Nx × Fin Ny → ℝ × ℝ) : ldgKNeumann2D hx hy u υ = ∑ c : Fin Nx × Fin Ny,
  (hy * ((if h : c.1.1 + 1 < Nx then altScalarFlux (u (⟨c.1.1 + 1, h⟩, c.2)) (u c) else u c) -
      (if h : 0 < c.1.1 then altScalarFlux (u c) (u (⟨c.1.1 - 1, by omega⟩, c.2)) else u c)) *
      (υ c).1 +
   hx * ((if h : c.2.1 + 1 < Ny then altScalarFlux (u (c.1, ⟨c.2.1 + 1, h⟩)) (u c) else u c) -
      (if h : 0 < c.2.1 then altScalarFlux (u c) (u (c.1, ⟨c.2.1 - 1, by omega⟩)) else u c)) *
      (υ c).2) := by rfl

/-- 2D homogeneous Neumann $\mathcal{Q}^0$ LDG divergence bilinear form `L_h(p, μ)` on
`Fin Nx × Fin Ny`. -/
def ldgLNeumann2D {Nx Ny : ℕ} (hx hy : ℝ) (p : Fin Nx × Fin Ny → ℝ × ℝ)
    (μ : Fin Nx × Fin Ny → ℝ) : ℝ := ∑ c : Fin Nx × Fin Ny,
  (hy * ((if h : c.1.1 + 1 < Nx then altVectorNormalFlux (p (⟨c.1.1 + 1, h⟩, c.2)).1 (p c).1
      else 0) - (if h : 0 < c.1.1 then
        altVectorNormalFlux (p c).1 (p (⟨c.1.1 - 1, by omega⟩, c.2)).1 else 0)) +
   hx * ((if h : c.2.1 + 1 < Ny then altVectorNormalFlux (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (p c).2
      else 0) - (if h : 0 < c.2.1 then
        altVectorNormalFlux (p c).2 (p (c.1, ⟨c.2.1 - 1, by omega⟩)).2 else 0))) * μ c

/-- Definitional unfolding of `ldgLNeumann2D`. -/
theorem ldgLNeumann2D_def {Nx Ny : ℕ} (hx hy : ℝ) (p : Fin Nx × Fin Ny → ℝ × ℝ)
    (μ : Fin Nx × Fin Ny → ℝ) : ldgLNeumann2D hx hy p μ = ∑ c : Fin Nx × Fin Ny,
  (hy * ((if h : c.1.1 + 1 < Nx then altVectorNormalFlux (p (⟨c.1.1 + 1, h⟩, c.2)).1 (p c).1
      else 0) - (if h : 0 < c.1.1 then
        altVectorNormalFlux (p c).1 (p (⟨c.1.1 - 1, by omega⟩, c.2)).1 else 0)) +
   hx * ((if h : c.2.1 + 1 < Ny then altVectorNormalFlux (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (p c).2
      else 0) - (if h : 0 < c.2.1 then
        altVectorNormalFlux (p c).2 (p (c.1, ⟨c.2.1 - 1, by omega⟩)).2 else 0))) * μ c := by rfl

/-- 2D periodic $\mathcal{Q}^0$ radiation diffusion operator `C_h((D_r, p), μ)`. -/
noncomputable def ldgCPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ) (p : ZMod Nx × ZMod Ny → ℝ × ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) :
    ℝ := ldgFluxDivPeriodic2D hx hy
  (fun c ↦ centralDiffusionFlux (Dr (c.1 + 1, c.2)) (Dr c) *
    altVectorNormalFlux (p (c.1 + 1, c.2)).1 (p c).1)
  (fun c ↦ centralDiffusionFlux (Dr (c.1, c.2 + 1)) (Dr c) *
    altVectorNormalFlux (p (c.1, c.2 + 1)).2 (p c).2) μ

/-- Definitional unfolding of `ldgCPeriodic2D`. -/
theorem ldgCPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ) (p : ZMod Nx × ZMod Ny → ℝ × ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) :
    ldgCPeriodic2D hx hy Dr p μ = ldgFluxDivPeriodic2D hx hy
      (fun c ↦ centralDiffusionFlux (Dr (c.1 + 1, c.2)) (Dr c) *
        altVectorNormalFlux (p (c.1 + 1, c.2)).1 (p c).1)
      (fun c ↦ centralDiffusionFlux (Dr (c.1, c.2 + 1)) (Dr c) *
        altVectorNormalFlux (p (c.1, c.2 + 1)).2 (p c).2) μ := by rfl

/-- 2D periodic $\mathcal{Q}^0$ material conduction operator `F_h((D_t, r), φ)`. -/
noncomputable def ldgFPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) (φ : ZMod Nx × ZMod Ny → ℝ) :
    ℝ := ldgFluxDivPeriodic2D hx hy
  (fun c ↦ materialDiffusionFlux κ (T (c.1 + 1, c.2)) (T c) *
    altVectorNormalFlux (r (c.1 + 1, c.2)).1 (r c).1)
  (fun c ↦ materialDiffusionFlux κ (T (c.1, c.2 + 1)) (T c) *
    altVectorNormalFlux (r (c.1, c.2 + 1)).2 (r c).2) φ

/-- Definitional unfolding of `ldgFPeriodic2D`. -/
theorem ldgFPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) (φ : ZMod Nx × ZMod Ny → ℝ) :
    ldgFPeriodic2D hx hy κ T r φ = ldgFluxDivPeriodic2D hx hy
      (fun c ↦ materialDiffusionFlux κ (T (c.1 + 1, c.2)) (T c) *
        altVectorNormalFlux (r (c.1 + 1, c.2)).1 (r c).1)
      (fun c ↦ materialDiffusionFlux κ (T (c.1, c.2 + 1)) (T c) *
        altVectorNormalFlux (r (c.1, c.2 + 1)).2 (r c).2) φ := by rfl

/-- 2D periodic $\mathcal{Q}^0$ non-conservative predictor diffusion operator `D_h(T, r, ν)`. -/
noncomputable def ldgDPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) (ν : ZMod Nx × ZMod Ny → ℝ) :
    ℝ := -12 * κ * (hx * hy) *
    (∑ c : ZMod Nx × ZMod Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) * ν c) +
  4 * κ * ldgFluxDivPeriodic2D hx hy
    (fun c ↦ conductionFluxAux (T (c.1 + 1, c.2)) (T c) *
      altVectorNormalFlux (r (c.1 + 1, c.2)).1 (r c).1)
    (fun c ↦ conductionFluxAux (T (c.1, c.2 + 1)) (T c) *
      altVectorNormalFlux (r (c.1, c.2 + 1)).2 (r c).2) ν

/-- Definitional unfolding of `ldgDPeriodic2D`. -/
theorem ldgDPeriodic2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) (ν : ZMod Nx × ZMod Ny → ℝ) :
    ldgDPeriodic2D hx hy κ T r ν = -12 * κ * (hx * hy) *
        (∑ c : ZMod Nx × ZMod Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) * ν c) +
      4 * κ * ldgFluxDivPeriodic2D hx hy
        (fun c ↦ conductionFluxAux (T (c.1 + 1, c.2)) (T c) *
          altVectorNormalFlux (r (c.1 + 1, c.2)).1 (r c).1)
        (fun c ↦ conductionFluxAux (T (c.1, c.2 + 1)) (T c) *
          altVectorNormalFlux (r (c.1, c.2 + 1)).2 (r c).2) ν := by rfl

/-- 2D homogeneous Neumann $\mathcal{Q}^0$ radiation diffusion operator `C_h((D_r, p), μ)`. -/
noncomputable def ldgCNeumann2D {Nx Ny : ℕ} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny → ℝ × ℝ) (μ : Fin Nx × Fin Ny → ℝ) : ℝ :=
  ldgFluxDivNeumann2D hx hy
    (fun c ↦ if h : c.1.1 + 1 < Nx then centralDiffusionFlux (Dr (⟨c.1.1 + 1, h⟩, c.2)) (Dr c) *
      altVectorNormalFlux (p (⟨c.1.1 + 1, h⟩, c.2)).1 (p c).1 else 0)
    (fun c ↦ if h : c.2.1 + 1 < Ny then centralDiffusionFlux (Dr (c.1, ⟨c.2.1 + 1, h⟩)) (Dr c) *
      altVectorNormalFlux (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (p c).2 else 0) μ

/-- Definitional unfolding of `ldgCNeumann2D`. -/
theorem ldgCNeumann2D_def {Nx Ny : ℕ} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny → ℝ × ℝ) (μ : Fin Nx × Fin Ny → ℝ) :
    ldgCNeumann2D hx hy Dr p μ = ldgFluxDivNeumann2D hx hy
      (fun c ↦ if h : c.1.1 + 1 < Nx then
          centralDiffusionFlux (Dr (⟨c.1.1 + 1, h⟩, c.2)) (Dr c) *
            altVectorNormalFlux (p (⟨c.1.1 + 1, h⟩, c.2)).1 (p c).1
        else 0)
      (fun c ↦ if h : c.2.1 + 1 < Ny then
          centralDiffusionFlux (Dr (c.1, ⟨c.2.1 + 1, h⟩)) (Dr c) *
            altVectorNormalFlux (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (p c).2
        else 0) μ := by rfl

/-- 2D homogeneous Neumann $\mathcal{Q}^0$ material conduction operator `F_h((D_t, r), φ)`. -/
noncomputable def ldgFNeumann2D {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) (φ : Fin Nx × Fin Ny → ℝ) : ℝ :=
  ldgFluxDivNeumann2D hx hy
    (fun c ↦ if h : c.1.1 + 1 < Nx then materialDiffusionFlux κ (T (⟨c.1.1 + 1, h⟩, c.2)) (T c) *
      altVectorNormalFlux (r (⟨c.1.1 + 1, h⟩, c.2)).1 (r c).1 else 0)
    (fun c ↦ if h : c.2.1 + 1 < Ny then materialDiffusionFlux κ (T (c.1, ⟨c.2.1 + 1, h⟩)) (T c) *
      altVectorNormalFlux (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (r c).2 else 0) φ

/-- Definitional unfolding of `ldgFNeumann2D`. -/
theorem ldgFNeumann2D_def {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) (φ : Fin Nx × Fin Ny → ℝ) :
    ldgFNeumann2D hx hy κ T r φ = ldgFluxDivNeumann2D hx hy
      (fun c ↦ if h : c.1.1 + 1 < Nx then
          materialDiffusionFlux κ (T (⟨c.1.1 + 1, h⟩, c.2)) (T c) *
            altVectorNormalFlux (r (⟨c.1.1 + 1, h⟩, c.2)).1 (r c).1
        else 0)
      (fun c ↦ if h : c.2.1 + 1 < Ny then
          materialDiffusionFlux κ (T (c.1, ⟨c.2.1 + 1, h⟩)) (T c) *
            altVectorNormalFlux (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (r c).2
        else 0) φ := by rfl

/-- 2D homogeneous Neumann $\mathcal{Q}^0$ non-conservative predictor diffusion operator
`D_h(T, r, ν)`. -/
noncomputable def ldgDNeumann2D {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) (ν : Fin Nx × Fin Ny → ℝ) : ℝ :=
  -12 * κ * (hx * hy) *
    (∑ c : Fin Nx × Fin Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) * ν c) +
  4 * κ * ldgFluxDivNeumann2D hx hy
    (fun c ↦ if h : c.1.1 + 1 < Nx then conductionFluxAux (T (⟨c.1.1 + 1, h⟩, c.2)) (T c) *
      altVectorNormalFlux (r (⟨c.1.1 + 1, h⟩, c.2)).1 (r c).1 else 0)
    (fun c ↦ if h : c.2.1 + 1 < Ny then conductionFluxAux (T (c.1, ⟨c.2.1 + 1, h⟩)) (T c) *
      altVectorNormalFlux (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (r c).2 else 0) ν

/-- Definitional unfolding of `ldgDNeumann2D`. -/
theorem ldgDNeumann2D_def {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) (ν : Fin Nx × Fin Ny → ℝ) :
    ldgDNeumann2D hx hy κ T r ν = -12 * κ * (hx * hy) *
        (∑ c : Fin Nx × Fin Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) * ν c) +
      4 * κ * ldgFluxDivNeumann2D hx hy
        (fun c ↦ if h : c.1.1 + 1 < Nx then conductionFluxAux (T (⟨c.1.1 + 1, h⟩, c.2)) (T c) *
          altVectorNormalFlux (r (⟨c.1.1 + 1, h⟩, c.2)).1 (r c).1 else 0)
        (fun c ↦ if h : c.2.1 + 1 < Ny then conductionFluxAux (T (c.1, ⟨c.2.1 + 1, h⟩)) (T c) *
          altVectorNormalFlux (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (r c).2 else 0) ν := by rfl

end LDGBilinearForms

/-! ### Conservative Telescoping Identities and Marshak Boundary Fluxes -/

section ConservationAndMarshak

private lemma sum_fin_shift_sub_eq_zero {N : ℕ} (g : Fin N → ℝ) :
    ∑ i : Fin N, ((if i.1 + 1 < N then g i else 0) -
      (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0)) = 0 := by
  let G : ℕ → ℝ := fun k ↦ if h : 0 < k ∧ k < N then g ⟨k - 1, by omega⟩ else 0
  have hstep : ∀ i : Fin N, ((if i.1 + 1 < N then g i else 0) -
      (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0)) = G (i.1 + 1) - G i.1 := fun i ↦ by
    have h1 : G (i.1 + 1) = if i.1 + 1 < N then g i else 0 := by
      dsimp only [G]
      by_cases hlt : i.1 + 1 < N
      · rw [dite_eq_left ⟨Nat.succ_pos _, hlt⟩, ite_eq_left hlt]
        exact congrArg g (Fin.ext rfl)
      · rw [dite_eq_right (fun h ↦ hlt h.2), ite_eq_right hlt]
    have h2 : G i.1 = if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0 := by
      dsimp only [G]
      by_cases hpos : 0 < i.1
      · rw [dite_eq_left ⟨hpos, i.isLt⟩, dite_eq_left hpos]
      · rw [dite_eq_right (fun h ↦ hpos h.1), dite_eq_right hpos]
    rw [h1, h2]
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i,
    Fin.sum_univ_eq_sum_range (fun r ↦ G (r + 1) - G r), Finset.sum_range_sub G]
  dsimp only [G]
  rw [dite_eq_right (fun h ↦ Nat.lt_irrefl N h.2),
    dite_eq_right (fun h ↦ Nat.lt_irrefl 0 h.1), sub_self]

/-- Conservative flux telescoping in 2D periodic geometry: testing any edge-flux divergence against
the constant function `1` vanishes identically. -/
theorem ldgFluxDivPeriodic2D_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Fx Fy : ZMod Nx × ZMod Ny → ℝ) : ldgFluxDivPeriodic2D hx hy Fx Fy (fun _ ↦ 1) = 0 := by
  rw [ldgFluxDivPeriodic2D_def]
  simp_rw [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  have hx0 : ∀ j : ZMod Ny, ∑ i : ZMod Nx, Fx (i - 1, j) = ∑ i : ZMod Nx, Fx (i, j) := fun j ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod Nx)) (fun i ↦ Fx (i, j))
  have hy0 : ∀ i : ZMod Nx, ∑ j : ZMod Ny, Fy (i, j - 1) = ∑ j : ZMod Ny, Fy (i, j) := fun i ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod Ny)) (fun j ↦ Fy (i, j))
  have hx_sum : (∑ i : ZMod Nx, ∑ j : ZMod Ny, Fx (i, j)) -
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, Fx (i - 1, j) = 0 := by
    rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [hx0, sub_self]
  have hy_sum : (∑ i : ZMod Nx, ∑ j : ZMod Ny, Fy (i, j)) -
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, Fy (i, j - 1) = 0 := by simp only [hy0, sub_self]
  rw [hx_sum, hy_sum, mul_zero, mul_zero, add_zero]

/-- Conservative flux telescoping in 2D homogeneous Neumann geometry: testing any interior edge-flux
divergence (with zero boundary flux) against `1` vanishes identically. -/
theorem ldgFluxDivNeumann2D_const_one {Nx Ny : ℕ} (hx hy : ℝ)
    (Fx Fy : Fin Nx × Fin Ny → ℝ) : ldgFluxDivNeumann2D hx hy Fx Fy (fun _ ↦ 1) = 0 := by
  rw [ldgFluxDivNeumann2D_def]
  simp_rw [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hx_sum : ∑ i : Fin Nx, ∑ j : Fin Ny, ((if i.1 + 1 < Nx then Fx (i, j) else 0) -
      (if h : 0 < i.1 then Fx (⟨i.1 - 1, by omega⟩, j) else 0)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ sum_fin_shift_sub_eq_zero (fun i ↦ Fx (i, j))
  have hy_sum : ∑ i : Fin Nx, ∑ j : Fin Ny, ((if j.1 + 1 < Ny then Fy (i, j) else 0) -
      (if h : 0 < j.1 then Fy (i, ⟨j.1 - 1, by omega⟩) else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_fin_shift_sub_eq_zero (fun j ↦ Fy (i, j))
  rw [hx_sum, hy_sum, mul_zero, mul_zero, add_zero]

private lemma ldgLPeriodic2D_eq_ldgFluxDivPeriodic2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (p : ZMod Nx × ZMod Ny → ℝ × ℝ) (μ : ZMod Nx × ZMod Ny → ℝ) :
    ldgLPeriodic2D hx hy p μ = ldgFluxDivPeriodic2D hx hy
      (fun c ↦ (p (c.1 + 1, c.2)).1) (fun c ↦ (p (c.1, c.2 + 1)).2) μ := by
  rw [ldgLPeriodic2D_def, ldgFluxDivPeriodic2D_def]
  exact Finset.sum_congr rfl fun c _ ↦ by simp only [altVectorNormalFlux_apply, sub_add_cancel]

private lemma ldgLNeumann2D_eq_ldgFluxDivNeumann2D {Nx Ny : ℕ} (hx hy : ℝ)
    (p : Fin Nx × Fin Ny → ℝ × ℝ) (μ : Fin Nx × Fin Ny → ℝ) :
    ldgLNeumann2D hx hy p μ = ldgFluxDivNeumann2D hx hy
      (fun c ↦ if h : c.1.1 + 1 < Nx then (p (⟨c.1.1 + 1, h⟩, c.2)).1 else 0)
      (fun c ↦ if h : c.2.1 + 1 < Ny then (p (c.1, ⟨c.2.1 + 1, h⟩)).2 else 0) μ := by
  rw [ldgLNeumann2D_def, ldgFluxDivNeumann2D_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hxr : (if c.1.1 + 1 < Nx then if h : c.1.1 + 1 < Nx then (p (⟨c.1.1 + 1, h⟩, c.2)).1
      else 0 else 0) = if h : c.1.1 + 1 < Nx then (p (⟨c.1.1 + 1, h⟩, c.2)).1 else 0 := by
    by_cases h : c.1.1 + 1 < Nx <;> simp [h]
  have hyt : (if c.2.1 + 1 < Ny then if h : c.2.1 + 1 < Ny then (p (c.1, ⟨c.2.1 + 1, h⟩)).2
      else 0 else 0) = if h : c.2.1 + 1 < Ny then (p (c.1, ⟨c.2.1 + 1, h⟩)).2 else 0 := by
    by_cases h : c.2.1 + 1 < Ny <;> simp [h]
  have hxl : (if h : 0 < c.1.1 then if h' : c.1.1 - 1 + 1 < Nx then
      (p (⟨c.1.1 - 1 + 1, h'⟩, c.2)).1 else 0 else 0) = if _ : 0 < c.1.1 then (p c).1 else 0 := by
    by_cases h1 : 0 < c.1.1
    · rw [dite_eq_left h1, dite_eq_left (by omega : c.1.1 - 1 + 1 < Nx), dite_eq_left h1]
      exact congrArg (fun x : Fin Nx ↦ (p (x, c.2)).1) (Fin.ext (by dsimp; omega))
    · rw [dite_eq_right h1, dite_eq_right h1]
  have hyb : (if h : 0 < c.2.1 then if h' : c.2.1 - 1 + 1 < Ny then
      (p (c.1, ⟨c.2.1 - 1 + 1, h'⟩)).2 else 0 else 0) = if _ : 0 < c.2.1 then (p c).2 else 0 := by
    by_cases h1 : 0 < c.2.1
    · rw [dite_eq_left h1, dite_eq_left (by omega : c.2.1 - 1 + 1 < Ny), dite_eq_left h1]
      exact congrArg (fun y : Fin Ny ↦ (p (c.1, y)).2) (Fin.ext (by dsimp; omega))
    · rw [dite_eq_right h1, dite_eq_right h1]
  simp only [altVectorNormalFlux_apply]
  rw [hxr, hyt, hxl, hyb]

/-- Conservative telescoping of `ldgLPeriodic2D` against constant test function `1`. -/
@[simp]
theorem ldgLPeriodic2D_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → ℝ × ℝ) : ldgLPeriodic2D hx hy p (fun _ ↦ 1) = 0 := by
  rw [ldgLPeriodic2D_eq_ldgFluxDivPeriodic2D, ldgFluxDivPeriodic2D_const_one]

/-- Conservative telescoping of `ldgLNeumann2D` against constant test function `1`. -/
@[simp]
theorem ldgLNeumann2D_const_one {Nx Ny : ℕ} (hx hy : ℝ)
    (p : Fin Nx × Fin Ny → ℝ × ℝ) : ldgLNeumann2D hx hy p (fun _ ↦ 1) = 0 := by
  rw [ldgLNeumann2D_eq_ldgFluxDivNeumann2D, ldgFluxDivNeumann2D_const_one]

/-- Conservative telescoping of `ldgCPeriodic2D` against constant test function `1`. -/
@[simp]
theorem ldgCPeriodic2D_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ) (p : ZMod Nx × ZMod Ny → ℝ × ℝ) :
    ldgCPeriodic2D hx hy Dr p (fun _ ↦ 1) = 0 := by
  rw [ldgCPeriodic2D_def, ldgFluxDivPeriodic2D_const_one]

/-- Conservative telescoping of `ldgFPeriodic2D` against constant test function `1`. -/
@[simp]
theorem ldgFPeriodic2D_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) :
    ldgFPeriodic2D hx hy κ T r (fun _ ↦ 1) = 0 := by
  rw [ldgFPeriodic2D_def, ldgFluxDivPeriodic2D_const_one]

/-- Conservative telescoping of `ldgCNeumann2D` against constant test function `1`. -/
@[simp]
theorem ldgCNeumann2D_const_one {Nx Ny : ℕ} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ) (p : Fin Nx × Fin Ny → ℝ × ℝ) :
    ldgCNeumann2D hx hy Dr p (fun _ ↦ 1) = 0 := by
  rw [ldgCNeumann2D_def, ldgFluxDivNeumann2D_const_one]

/-- Conservative telescoping of `ldgFNeumann2D` against constant test function `1`. -/
@[simp]
theorem ldgFNeumann2D_const_one {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) :
    ldgFNeumann2D hx hy κ T r (fun _ ↦ 1) = 0 := by
  rw [ldgFNeumann2D_def, ldgFluxDivNeumann2D_const_one]

/-- Evaluation of `ldgDPeriodic2D` against constant test function `1`: the edge-flux integral
telescopes to `0`, leaving the non-conservative volume gradient-squared residual. -/
theorem ldgDPeriodic2D_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → ℝ) (r : ZMod Nx × ZMod Ny → ℝ × ℝ) :
    ldgDPeriodic2D hx hy κ T r (fun _ ↦ 1) = -12 * κ * (hx * hy) *
      ∑ c : ZMod Nx × ZMod Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) := by
  rw [ldgDPeriodic2D_def, ldgFluxDivPeriodic2D_const_one]
  simp

/-- Evaluation of `ldgDNeumann2D` against constant test function `1`: the edge-flux integral
telescopes to `0`, leaving the non-conservative volume gradient-squared residual. -/
theorem ldgDNeumann2D_const_one {Nx Ny : ℕ} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → ℝ) (r : Fin Nx × Fin Ny → ℝ × ℝ) :
    ldgDNeumann2D hx hy κ T r (fun _ ↦ 1) = -12 * κ * (hx * hy) *
      ∑ c : Fin Nx × Fin Ny, T c ^ ((9 : ℝ) / 2) * ((r c).1 ^ 2 + (r c).2 ^ 2) := by
  rw [ldgDNeumann2D_def, ldgFluxDivNeumann2D_const_one]
  simp

/-- Sharpness witness distinguishing the conservative corrector operators `ldgCPeriodic2D` and
`ldgFPeriodic2D` (which vanish against `1`) from the non-conservative predictor operator
`ldgDPeriodic2D` on `ZMod 2 × ZMod 2`. -/
theorem witness_ldgDPeriodic2D_nonconservative :
    ldgCPeriodic2D (Nx := 2) (Ny := 2) 1 1 (fun _ ↦ 1) (fun _ ↦ (1, 0)) (fun _ ↦ 1) = 0 ∧
      ldgFPeriodic2D (Nx := 2) (Ny := 2) 1 1 1 (fun _ ↦ 1) (fun _ ↦ (1, 0)) (fun _ ↦ 1) = 0 ∧
      ldgDPeriodic2D (Nx := 2) (Ny := 2) 1 1 1 (fun _ ↦ 1) (fun _ ↦ (1, 0)) (fun _ ↦ 1) = -48 := by
  refine ⟨ldgCPeriodic2D_const_one 1 1 _ _, ldgFPeriodic2D_const_one 1 1 1 _ _, ?_⟩
  rw [ldgDPeriodic2D_const_one]
  norm_num

/-- Marshak left-boundary scalar numerical flux at `x = 0`: `Ê_L = E^+`. -/
def marshakLeftScalarFlux (EPlus : ℝ) : ℝ := EPlus

/-- Marshak left-boundary diffusive flux at `x = 0`: `D̂_r p̂ = Ê_L / 2 - 2`. -/
noncomputable def marshakLeftNormalFlux (EPlus : ℝ) : ℝ := marshakLeftScalarFlux EPlus / 2 - 2

/-- Marshak right-boundary scalar numerical flux at `x = 1`: `Ê_R = E^-`. -/
def marshakRightScalarFlux (EMinus : ℝ) : ℝ := EMinus

/-- Marshak right-boundary diffusive flux at `x = 1`: `D̂_r p̂ = -Ê_R / 2`. -/
noncomputable def marshakRightNormalFlux (EMinus : ℝ) : ℝ := -(marshakRightScalarFlux EMinus / 2)

/-- Marshak corrector-step total-energy boundary normal flux: `ŵ = 3 σ(T̂) D̂_r p̂`. -/
def marshakCorrectorNormalFlux (σThat DrpHat : ℝ) : ℝ := 3 * σThat * DrpHat

/-- Exact consistency of the Marshak left-boundary flux with `E / 4 - (1 / 2) D_r ∂_x E = 1`. -/
theorem marshakLeft_consistency (EPlus : ℝ) :
    marshakLeftScalarFlux EPlus / 4 - (1 / 2 : ℝ) * marshakLeftNormalFlux EPlus = 1 := by
  dsimp [marshakLeftScalarFlux, marshakLeftNormalFlux]
  ring

/-- Exact consistency of the Marshak right-boundary flux with `E / 4 + (1 / 2) D_r ∂_x E = 0`. -/
theorem marshakRight_consistency (EMinus : ℝ) :
    marshakRightScalarFlux EMinus / 4 + (1 / 2 : ℝ) * marshakRightNormalFlux EMinus = 0 := by
  dsimp [marshakRightScalarFlux, marshakRightNormalFlux]
  ring

/-- Exact consistency of the Marshak corrector-step flux when `D_r = 1 / (3 σ)` with `σ ≠ 0`. -/
theorem marshakCorrector_consistency {σ p : ℝ} (hσ : σ ≠ 0) :
    marshakCorrectorNormalFlux σ ((1 / (3 * σ)) * p) = p := by
  dsimp [marshakCorrectorNormalFlux]
  field_simp [hσ]

end ConservationAndMarshak

/-! ### General $\mathcal{Q}^{\mathbf{k}}$ ($k = 0, 1, 2$) Space and LDG Bilinear Operators -/

section GeneralQkBilinearForms

/-- Local modal coefficient vector for a 2D $\mathcal{Q}^{(k_1, k_2)}$ polynomial on a cell with
degrees `k₁, k₂ : Fin 3` (`k = 0, 1, 2`), indexed by `(m, n) ∈ Fin (k₁ + 1) × Fin (k₂ + 1)`. -/
abbrev QkCellCoeff (k₁ k₂ : Fin 3) := Fin (k₁.1 + 1) × Fin (k₂.1 + 1) → ℝ

/-- Constant cell mode `v` embedded into `QkCellCoeff k₁ k₂`. -/
def constQkCellCoeff {k₁ k₂ : Fin 3} (v : ℝ) : QkCellCoeff k₁ k₂ :=
  fun mn ↦ if mn = (0, 0) then v else 0

@[simp, grind =]
theorem constQkCellCoeff_apply {k₁ k₂ : Fin 3} (v : ℝ) (mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1)) :
    constQkCellCoeff v mn = if mn = (0, 0) then v else 0 := by rfl

@[grind =]
theorem constQkCellCoeff_zero {k₁ k₂ : Fin 3} (v : ℝ) :
    constQkCellCoeff (k₁ := k₁) (k₂ := k₂) v (0, 0) = v := by simp

/-- Derivative of the 1D local orthogonal basis functions `cellBasis1D` up to degree 2. -/
noncomputable def cellBasis1DDeriv (x_c h : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 1 / h
  | 2 => fun x ↦ 2 * (x - x_c) / h ^ 2

@[simp, grind =]
theorem cellBasis1DDeriv_zero (x_c h x : ℝ) : cellBasis1DDeriv x_c h 0 x = 0 := by rfl

@[simp, grind =]
theorem cellBasis1DDeriv_one (x_c h x : ℝ) : cellBasis1DDeriv x_c h 1 x = 1 / h := by rfl

@[simp, grind =]
theorem cellBasis1DDeriv_two (x_c h x : ℝ) :
    cellBasis1DDeriv x_c h 2 x = 2 * (x - x_c) / h ^ 2 := by rfl

/-- Exact differentiation of `cellBasis1D x_c h m` for `h ≠ 0`. -/
theorem hasDerivAt_cellBasis1D (x_c : ℝ) {h : ℝ} (hh : h ≠ 0) (m : Fin 3) (x : ℝ) :
    HasDerivAt (cellBasis1D x_c h m) (cellBasis1DDeriv x_c h m x) x := by
  fin_cases m <;> dsimp
  · rw [show cellBasis1D x_c h 0 = fun _ ↦ 1 from funext (cellBasis1D_zero x_c h)]
    simpa [cellBasis1DDeriv_zero] using hasDerivAt_const x (1 : ℝ)
  · rw [show cellBasis1D x_c h 1 = fun t ↦ (t - x_c) / h from funext (cellBasis1D_one x_c h)]
    simpa [cellBasis1DDeriv_one] using ((hasDerivAt_id x).sub_const x_c).div_const h
  · rw [show cellBasis1D x_c h 2 = fun t ↦ ((t - x_c) / h) ^ 2 - 1 / 12 from
      funext (cellBasis1D_two x_c h)]
    have h1 : HasDerivAt (fun t ↦ (t - x_c) / h) (1 / h) x := by
      simpa using ((hasDerivAt_id x).sub_const x_c).div_const h
    convert (h1.pow 2).sub_const (1 / 12 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, cellBasis1DDeriv_two]; field_simp [hh]

private lemma continuous_cellBasis1D (x_c h : ℝ) (m : Fin 3) :
    Continuous (cellBasis1D x_c h m) := by
  fin_cases m <;> dsimp
  · rw [show cellBasis1D x_c h 0 = fun _ ↦ 1 from funext (cellBasis1D_zero x_c h)]
    exact continuous_const
  · rw [show cellBasis1D x_c h 1 = fun x ↦ (x - x_c) / h from funext (cellBasis1D_one x_c h)]
    exact (continuous_id.sub continuous_const).div_const h
  · rw [show cellBasis1D x_c h 2 = fun x ↦ ((x - x_c) / h) ^ 2 - 1 / 12 from
      funext (cellBasis1D_two x_c h)]
    exact (((continuous_id.sub continuous_const).div_const h).pow 2).sub continuous_const

/-- Evaluation of a local $\mathcal{Q}^{(k_1, k_2)}$ cell polynomial in local coordinates
`(ξ, η) ∈ [-hx / 2, hx / 2] × [-hy / 2, hy / 2]`. -/
noncomputable def evalLocalQk {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂)
    (p : ℝ × ℝ) : ℝ :=
  ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
    a mn * cellBasis2D 0 0 hx hy ⟨mn.1.1, by omega⟩ ⟨mn.2.1, by omega⟩ p

/-- Definitional unfolding of `evalLocalQk`. -/
theorem evalLocalQk_def {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    evalLocalQk hx hy a p = ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
      a mn * cellBasis2D 0 0 hx hy ⟨mn.1.1, by omega⟩ ⟨mn.2.1, by omega⟩ p := by rfl

/-- Partial derivative `∂_x` of a local $\mathcal{Q}^{(k_1, k_2)}$ cell polynomial in local
coordinates `(ξ, η)`. -/
noncomputable def gradXLocalQk {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂)
    (p : ℝ × ℝ) : ℝ :=
  ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
    a mn * cellBasis1DDeriv 0 hx ⟨mn.1.1, by omega⟩ p.1 *
      cellBasis1D 0 hy ⟨mn.2.1, by omega⟩ p.2

/-- Partial derivative `∂_y` of a local $\mathcal{Q}^{(k_1, k_2)}$ cell polynomial in local
coordinates `(ξ, η)`. -/
noncomputable def gradYLocalQk {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂)
    (p : ℝ × ℝ) : ℝ :=
  ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
    a mn * cellBasis1D 0 hx ⟨mn.1.1, by omega⟩ p.1 *
      cellBasis1DDeriv 0 hy ⟨mn.2.1, by omega⟩ p.2

@[simp, grind =]
theorem evalLocalQk_const {k₁ k₂ : Fin 3} (hx hy v : ℝ) (p : ℝ × ℝ) :
    evalLocalQk (k₁ := k₁) (k₂ := k₂) hx hy (constQkCellCoeff v) p = v := by
  simp [evalLocalQk, constQkCellCoeff]

@[simp, grind =]
theorem gradXLocalQk_const {k₁ k₂ : Fin 3} (hx hy v : ℝ) (p : ℝ × ℝ) :
    gradXLocalQk (k₁ := k₁) (k₂ := k₂) hx hy (constQkCellCoeff v) p = 0 := by
  simp [gradXLocalQk, constQkCellCoeff]

@[simp, grind =]
theorem gradYLocalQk_const {k₁ k₂ : Fin 3} (hx hy v : ℝ) (p : ℝ × ℝ) :
    gradYLocalQk (k₁ := k₁) (k₂ := k₂) hx hy (constQkCellCoeff v) p = 0 := by
  simp [gradYLocalQk, constQkCellCoeff]

@[simp]
theorem evalLocalQk_q0 (hx hy : ℝ) (a : QkCellCoeff 0 0) (p : ℝ × ℝ) :
    evalLocalQk hx hy a p = a (0, 0) := by
  simp [evalLocalQk, Fintype.sum_prod_type]

@[simp]
theorem gradXLocalQk_q0 (hx hy : ℝ) (a : QkCellCoeff 0 0) (p : ℝ × ℝ) :
    gradXLocalQk hx hy a p = 0 := by
  simp [gradXLocalQk]

@[simp]
theorem gradYLocalQk_q0 (hx hy : ℝ) (a : QkCellCoeff 0 0) (p : ℝ × ℝ) :
    gradYLocalQk hx hy a p = 0 := by
  simp [gradYLocalQk]

theorem evalLocalQk_add {k₁ k₂ : Fin 3} (hx hy : ℝ) (a b : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    evalLocalQk hx hy (fun mn ↦ a mn + b mn) p =
      evalLocalQk hx hy a p + evalLocalQk hx hy b p := by
  simp only [evalLocalQk, add_mul, Finset.sum_add_distrib]

theorem evalLocalQk_sub {k₁ k₂ : Fin 3} (hx hy : ℝ) (a b : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    evalLocalQk hx hy (fun mn ↦ a mn - b mn) p =
      evalLocalQk hx hy a p - evalLocalQk hx hy b p := by
  simp only [evalLocalQk, sub_mul, Finset.sum_sub_distrib]

theorem evalLocalQk_smul {k₁ k₂ : Fin 3} (hx hy c : ℝ) (a : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    evalLocalQk hx hy (fun mn ↦ c * a mn) p = c * evalLocalQk hx hy a p := by
  simp only [evalLocalQk, mul_assoc, ← Finset.mul_sum]

private lemma cellBasis1D_shift (x_c h ξ : ℝ) (m : Fin 3) :
    cellBasis1D x_c h m (x_c + ξ) = cellBasis1D 0 h m ξ := by
  rcases m with ⟨m, hm⟩
  interval_cases m
  · exact (cellBasis1D_zero x_c h (x_c + ξ)).trans (cellBasis1D_zero 0 h ξ).symm
  · change cellBasis1D x_c h 1 (x_c + ξ) = cellBasis1D 0 h 1 ξ
    rw [cellBasis1D_one, cellBasis1D_one, sub_zero, add_sub_cancel_left]
  · change cellBasis1D x_c h 2 (x_c + ξ) = cellBasis1D 0 h 2 ξ
    rw [cellBasis1D_two, cellBasis1D_two, sub_zero, add_sub_cancel_left]

/-- Shifted evaluation of `cellBasis2D x_c y_c hx hy` at `(x_c + ξ, y_c + η)` equals local
evaluation `evalLocalQk hx hy`. -/
theorem evalCellQk_shift {k₁ k₂ : Fin 3} (x_c y_c hx hy : ℝ) (a : QkCellCoeff k₁ k₂)
    (ξ η : ℝ) :
    (∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
      a mn * cellBasis2D x_c y_c hx hy ⟨mn.1.1, by omega⟩ ⟨mn.2.1, by omega⟩
        (x_c + ξ, y_c + η)) =
      evalLocalQk hx hy a (ξ, η) := by
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [cellBasis2D_apply, cellBasis2D_apply, cellBasis1D_shift, cellBasis1D_shift]

private lemma intervalIntegrable_finset_sum {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) =
        fun x ↦ f i x + ∑ j ∈ s, f j x := funext fun x ↦ Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) =
        fun x ↦ f i x + ∑ j ∈ s, f j x := funext fun x ↦ Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
      (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- `L^2(Ω)` inner product `(u_h, v_h)` on the discrete piecewise polynomial space
$W_h^{(k_1, k_2)}$ over uniform rectangular cells of size `hx × hy`. -/
noncomputable def l2InnerQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u v : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
    evalLocalQk hx hy (u c) (ξ, η) * evalLocalQk hx hy (v c) (ξ, η)

private lemma intervalIntegrable_cellBasis1D_mul (c₀ : ℝ) {h : ℝ} (m n : Fin 3) :
    IntervalIntegrable (fun x ↦ c₀ * (cellBasis1D 0 h m x * cellBasis1D 0 h n x))
      MeasureTheory.volume (-h / 2) (h / 2) :=
  (continuous_const.mul ((continuous_cellBasis1D 0 h m).mul
    (continuous_cellBasis1D 0 h n))).intervalIntegrable (-h / 2) (h / 2)

/-- Exact modal diagonal expansion of `l2InnerQk` using `L^2` orthogonality of `cellBasis2D`
(`integral_cellBasis1D_mul`) for `0 < hx, 0 < hy`. -/
theorem l2InnerQk_eq_sum_coeff {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (u v : ι → QkCellCoeff k₁ k₂) :
    l2InnerQk hx hy u v =
      ∑ c : ι, ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
        u c mn * v c mn *
          (cellNormSq1D hx ⟨mn.1.1, by omega⟩ * cellNormSq1D hy ⟨mn.2.1, by omega⟩) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hint_inner : ∀ ξ : ℝ,
      (∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (u c) (ξ, η) * evalLocalQk hx hy (v c) (ξ, η)) =
      ∑ mn₁ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), ∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
        (u c mn₁ * v c mn₂ * cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
          cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) *
          (if (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩ then
            cellNormSq1D hy ⟨mn₁.2.1, by omega⟩ else 0) := fun ξ ↦ by
    have hexp : ∀ η, evalLocalQk hx hy (u c) (ξ, η) * evalLocalQk hx hy (v c) (ξ, η) =
        ∑ mn₁ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), ∑ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1),
          (u c mn₁ * v c mn₂ * cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
            cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) *
            (cellBasis1D 0 hy ⟨mn₁.2.1, by omega⟩ η *
              cellBasis1D 0 hy ⟨mn₂.2.1, by omega⟩ η) := fun η ↦ by
      simp only [evalLocalQk, cellBasis2D_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun mn₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun mn₂ _ ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum _ fun mn₁ _ ↦
        intervalIntegrable_finset_sum _ fun mn₂ _ ↦ intervalIntegrable_cellBasis1D_mul _ _ _]
    refine Finset.sum_congr rfl fun mn₁ _ ↦ ?_
    rw [intervalIntegral_finset_sum _ fun mn₂ _ ↦ intervalIntegrable_cellBasis1D_mul _ _ _]
    refine Finset.sum_congr rfl fun mn₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hy0 := integral_cellBasis1D_mul (0 : ℝ) hhy ⟨mn₁.2.1, by omega⟩ ⟨mn₂.2.1, by omega⟩
    simp only [zero_sub, zero_add, ← neg_div] at hy0
    rw [hy0]
  simp_rw [hint_inner]
  have hcx : ∀ mn₁ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), IntervalIntegrable (fun ξ ↦
      (u c mn₁ * v c mn₂ * cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
        cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) *
        (if (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩ then
          cellNormSq1D hy ⟨mn₁.2.1, by omega⟩ else 0)) MeasureTheory.volume (-hx / 2) (hx / 2) :=
    fun _ _ ↦ (((continuous_const.mul (continuous_cellBasis1D 0 hx _)).mul
      (continuous_cellBasis1D 0 hx _)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral_finset_sum _ fun mn₁ _ ↦
      intervalIntegrable_finset_sum _ fun mn₂ _ ↦ hcx mn₁ mn₂]
  refine Finset.sum_congr rfl fun mn₁ _ ↦ ?_
  rw [intervalIntegral_finset_sum _ fun mn₂ _ ↦ hcx mn₁ mn₂]
  have hterm : ∀ mn₂ : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), (∫ ξ in (-hx / 2)..(hx / 2),
      (u c mn₁ * v c mn₂ * cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
        cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) *
        (if (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩ then
          cellNormSq1D hy ⟨mn₁.2.1, by omega⟩ else 0)) =
      if mn₁ = mn₂ then u c mn₁ * v c mn₁ *
        (cellNormSq1D hx ⟨mn₁.1.1, by omega⟩ * cellNormSq1D hy ⟨mn₁.2.1, by omega⟩) else 0 :=
    fun mn₂ ↦ by
      have hrew : ∀ ξ, (u c mn₁ * v c mn₂ * cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
          cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) *
          (if (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩ then
            cellNormSq1D hy ⟨mn₁.2.1, by omega⟩ else 0) =
          (u c mn₁ * v c mn₂ * (if (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩ then
            cellNormSq1D hy ⟨mn₁.2.1, by omega⟩ else 0)) *
            (cellBasis1D 0 hx ⟨mn₁.1.1, by omega⟩ ξ *
              cellBasis1D 0 hx ⟨mn₂.1.1, by omega⟩ ξ) := fun ξ ↦ by ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      have hx0 := integral_cellBasis1D_mul (0 : ℝ) hhx ⟨mn₁.1.1, by omega⟩ ⟨mn₂.1.1, by omega⟩
      simp only [zero_sub, zero_add, ← neg_div] at hx0
      rw [hx0]
      by_cases h12 : mn₁ = mn₂
      · subst h12; simp [mul_assoc, mul_left_comm, mul_comm]
      · have hne : ¬ ((⟨mn₁.1.1, by omega⟩ : Fin 3) = ⟨mn₂.1.1, by omega⟩ ∧
            (⟨mn₁.2.1, by omega⟩ : Fin 3) = ⟨mn₂.2.1, by omega⟩) := by
          rintro ⟨h1, h2⟩
          exact h12 (Prod.ext (Fin.ext (by simpa using h1)) (Fin.ext (by simpa using h2)))
        by_cases hf : (⟨mn₁.1.1, by omega⟩ : Fin 3) = ⟨mn₂.1.1, by omega⟩
        · have hs : (⟨mn₁.2.1, by omega⟩ : Fin 3) ≠ ⟨mn₂.2.1, by omega⟩ := fun hs ↦ hne ⟨hf, hs⟩
          simp [h12, hs]
        · simp [h12, hf]
  simp_rw [hterm]
  simp

/-- Testing `u_h ∈ W_h^k` against the constant function `1` extracts the total cell-average
integral `∑ c, (hx * hy) * u c (0, 0)`. -/
theorem l2InnerQk_const_one {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (u : ι → QkCellCoeff k₁ k₂) :
    l2InnerQk hx hy u (fun _ ↦ constQkCellCoeff 1) =
      ∑ c : ι, (hx * hy) * u c (0, 0) := by
  rw [l2InnerQk_eq_sum_coeff hhx hhy]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [constQkCellCoeff_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Fin.mk_zero, cellNormSq1D_zero]
  ring

/-- Left subtraction linearity of `l2InnerQk` for `0 < hx, 0 < hy`. -/
theorem l2InnerQk_sub_left {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (u v w : ι → QkCellCoeff k₁ k₂) :
    l2InnerQk hx hy (fun c mn ↦ u c mn - v c mn) w =
      l2InnerQk hx hy u w - l2InnerQk hx hy v w := by
  simp only [l2InnerQk_eq_sum_coeff hhx hhy, sub_mul, Finset.sum_sub_distrib]

/-- Left scalar linearity of `l2InnerQk` for `0 < hx, 0 < hy`. -/
theorem l2InnerQk_smul_left {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3}
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (a : ℝ) (u v : ι → QkCellCoeff k₁ k₂) :
    l2InnerQk hx hy (fun c mn ↦ a * u c mn) v = a * l2InnerQk hx hy u v := by
  simp only [l2InnerQk_eq_sum_coeff hhx hhy, mul_assoc, ← Finset.mul_sum]

/-- General 2D periodic $\mathcal{Q}^{\mathbf{k}}$ flux-divergence and volume-gradient form:
`-∑_K ∫_K volVec · ∇μ + ∑_K ∫_{∂K} (n^e · F̂) μ ds`. -/
noncomputable def ldgFluxDivPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (volVec : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ × ℝ)
    (fx fy : ZMod Nx × ZMod Ny → ℝ → ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ZMod Nx × ZMod Ny,
    (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        (volVec c (ξ, η)).1 * gradXLocalQk hx hy (μ c) (ξ, η) +
        (volVec c (ξ, η)).2 * gradYLocalQk hx hy (μ c) (ξ, η)) +
     ((∫ η in (-hy / 2)..(hy / 2), fx c η * evalLocalQk hx hy (μ c) (hx / 2, η)) -
      (∫ η in (-hy / 2)..(hy / 2),
        fx (c.1 - 1, c.2) η * evalLocalQk hx hy (μ c) (-hx / 2, η)) +
      (∫ ξ in (-hx / 2)..(hx / 2), fy c ξ * evalLocalQk hx hy (μ c) (ξ, hy / 2)) -
      (∫ ξ in (-hx / 2)..(hx / 2),
        fy (c.1, c.2 - 1) ξ * evalLocalQk hx hy (μ c) (ξ, -hy / 2))))

/-- General 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ flux-divergence and volume-gradient
form: `-∑_K ∫_K volVec · ∇μ + ∑_K ∫_{∂K} (n^e · F̂) μ ds` with zero boundary flux on `∂Ω`. -/
noncomputable def ldgFluxDivNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (volVec : Fin Nx × Fin Ny → ℝ × ℝ → ℝ × ℝ)
    (fx fy : Fin Nx × Fin Ny → ℝ → ℝ)
    (μ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : Fin Nx × Fin Ny,
    (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        (volVec c (ξ, η)).1 * gradXLocalQk hx hy (μ c) (ξ, η) +
        (volVec c (ξ, η)).2 * gradYLocalQk hx hy (μ c) (ξ, η)) +
     ((if c.1.1 + 1 < Nx then
         ∫ η in (-hy / 2)..(hy / 2), fx c η * evalLocalQk hx hy (μ c) (hx / 2, η)
       else 0) -
      (if h : 0 < c.1.1 then
         ∫ η in (-hy / 2)..(hy / 2),
           fx (⟨c.1.1 - 1, by omega⟩, c.2) η * evalLocalQk hx hy (μ c) (-hx / 2, η)
       else 0) +
      (if c.2.1 + 1 < Ny then
         ∫ ξ in (-hx / 2)..(hx / 2), fy c ξ * evalLocalQk hx hy (μ c) (ξ, hy / 2)
       else 0) -
      (if h : 0 < c.2.1 then
         ∫ ξ in (-hx / 2)..(hx / 2),
           fy (c.1, ⟨c.2.1 - 1, by omega⟩) ξ * evalLocalQk hx hy (μ c) (ξ, -hy / 2)
       else 0)))

/-- Conservative flux telescoping for general $\mathcal{Q}^{\mathbf{k}}$ in 2D periodic geometry:
testing `ldgFluxDivPeriodic2DQk` against constant `1` vanishes identically for all `k₁, k₂`. -/
theorem ldgFluxDivPeriodic2DQk_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (volVec : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ × ℝ)
    (fx fy : ZMod Nx × ZMod Ny → ℝ → ℝ) :
    ldgFluxDivPeriodic2DQk (k₁ := k₁) (k₂ := k₂) hx hy volVec fx fy
      (fun _ ↦ constQkCellCoeff 1) = 0 := by
  simp only [ldgFluxDivPeriodic2DQk, gradXLocalQk_const, gradYLocalQk_const,
    mul_zero, add_zero, intervalIntegral.integral_zero, neg_zero, zero_add,
    evalLocalQk_const, mul_one]
  simp only [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  have hx0 : ∀ j : ZMod Ny, ∑ i : ZMod Nx, ∫ η in (-hy / 2)..(hy / 2), fx (i - 1, j) η =
      ∑ i : ZMod Nx, ∫ η in (-hy / 2)..(hy / 2), fx (i, j) η := fun j ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod Nx))
      (fun i ↦ ∫ η in (-hy / 2)..(hy / 2), fx (i, j) η)
  have hy0 : ∀ i : ZMod Nx, ∑ j : ZMod Ny, ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j - 1) ξ =
      ∑ j : ZMod Ny, ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j) ξ := fun i ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod Ny))
      (fun j ↦ ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j) ξ)
  have hxs : (∑ i : ZMod Nx, ∑ j : ZMod Ny, ∫ η in (-hy / 2)..(hy / 2), fx (i, j) η) -
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, ∫ η in (-hy / 2)..(hy / 2), fx (i - 1, j) η = 0 := by
    rw [Finset.sum_comm]; conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [hx0, sub_self]
  have hys : (∑ i : ZMod Nx, ∑ j : ZMod Ny, ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j) ξ) -
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j - 1) ξ = 0 := by
    simp only [hy0, sub_self]
  linarith [hxs, hys]

/-- Conservative flux telescoping for general $\mathcal{Q}^{\mathbf{k}}$ in 2D homogeneous Neumann
geometry: testing `ldgFluxDivNeumann2DQk` against constant `1` vanishes identically for all
`k₁, k₂`. -/
theorem ldgFluxDivNeumann2DQk_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (volVec : Fin Nx × Fin Ny → ℝ × ℝ → ℝ × ℝ) (fx fy : Fin Nx × Fin Ny → ℝ → ℝ) :
    ldgFluxDivNeumann2DQk (k₁ := k₁) (k₂ := k₂) hx hy volVec fx fy
      (fun _ ↦ constQkCellCoeff 1) = 0 := by
  simp only [ldgFluxDivNeumann2DQk, gradXLocalQk_const, gradYLocalQk_const, mul_zero, add_zero,
    intervalIntegral.integral_zero, neg_zero, zero_add, evalLocalQk_const, mul_one]
  have hsplit : ∀ c : Fin Nx × Fin Ny, ((if c.1.1 + 1 < Nx then
        ∫ η in (-hy / 2)..(hy / 2), fx c η else 0) -
       (if h : 0 < c.1.1 then
          ∫ η in (-hy / 2)..(hy / 2), fx (⟨c.1.1 - 1, by omega⟩, c.2) η else 0) +
       (if c.2.1 + 1 < Ny then ∫ ξ in (-hx / 2)..(hx / 2), fy c ξ else 0) -
       (if h : 0 < c.2.1 then
          ∫ ξ in (-hx / 2)..(hx / 2), fy (c.1, ⟨c.2.1 - 1, by omega⟩) ξ else 0)) =
      ((if c.1.1 + 1 < Nx then ∫ η in (-hy / 2)..(hy / 2), fx c η else 0) -
       (if h : 0 < c.1.1 then
          ∫ η in (-hy / 2)..(hy / 2), fx (⟨c.1.1 - 1, by omega⟩, c.2) η else 0)) +
      ((if c.2.1 + 1 < Ny then ∫ ξ in (-hx / 2)..(hx / 2), fy c ξ else 0) -
       (if h : 0 < c.2.1 then
          ∫ ξ in (-hx / 2)..(hx / 2), fy (c.1, ⟨c.2.1 - 1, by omega⟩) ξ else 0)) :=
    fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hxs : ∑ i : Fin Nx, ∑ j : Fin Ny,
      ((if i.1 + 1 < Nx then ∫ η in (-hy / 2)..(hy / 2), fx (i, j) η else 0) -
       (if h : 0 < i.1 then
          ∫ η in (-hy / 2)..(hy / 2), fx (⟨i.1 - 1, by omega⟩, j) η else 0)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ sum_fin_shift_sub_eq_zero _
  have hys : ∑ i : Fin Nx, ∑ j : Fin Ny,
      ((if j.1 + 1 < Ny then ∫ ξ in (-hx / 2)..(hx / 2), fy (i, j) ξ else 0) -
       (if h : 0 < j.1 then
          ∫ ξ in (-hx / 2)..(hx / 2), fy (i, ⟨j.1 - 1, by omega⟩) ξ else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_fin_shift_sub_eq_zero _
  rw [hxs, hys, add_zero]

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`) with constant edge fluxes `Fx, Fy`, `ldgFluxDivPeriodic2DQk`
specializes identically to `ldgFluxDivPeriodic2D`. -/
theorem ldgFluxDivPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (volVec : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ × ℝ)
    (Fx Fy : ZMod Nx × ZMod Ny → ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgFluxDivPeriodic2DQk hx hy volVec (fun c _ ↦ Fx c) (fun c _ ↦ Fy c) μ =
      ldgFluxDivPeriodic2D hx hy Fx Fy (fun c ↦ μ c (0, 0)) := by
  rw [ldgFluxDivPeriodic2DQk, ldgFluxDivPeriodic2D_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hhy : hy / 2 - -hy / 2 = hy := by ring
  have hhx : hx / 2 - -hx / 2 = hx := by ring
  simp only [gradXLocalQk_q0, gradYLocalQk_q0, mul_zero, add_zero, intervalIntegral.integral_zero,
    neg_zero, zero_add, evalLocalQk_q0, intervalIntegral.integral_const, smul_eq_mul,
    hhy, hhx]
  ring

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`) with constant edge fluxes `Fx, Fy`, `ldgFluxDivNeumann2DQk`
specializes identically to `ldgFluxDivNeumann2D`. -/
theorem ldgFluxDivNeumann2DQk_q0_eq {Nx Ny : ℕ} (hx hy : ℝ)
    (volVec : Fin Nx × Fin Ny → ℝ × ℝ → ℝ × ℝ)
    (Fx Fy : Fin Nx × Fin Ny → ℝ)
    (μ : Fin Nx × Fin Ny → QkCellCoeff 0 0) :
    ldgFluxDivNeumann2DQk hx hy volVec (fun c _ ↦ Fx c) (fun c _ ↦ Fy c) μ =
      ldgFluxDivNeumann2D hx hy Fx Fy (fun c ↦ μ c (0, 0)) := by
  rw [ldgFluxDivNeumann2DQk, ldgFluxDivNeumann2D_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hhy : hy / 2 - -hy / 2 = hy := by ring
  have hhx : hx / 2 - -hx / 2 = hx := by ring
  simp only [gradXLocalQk_q0, gradYLocalQk_q0, mul_zero, add_zero, intervalIntegral.integral_zero,
    neg_zero, zero_add, evalLocalQk_q0, intervalIntegral.integral_const, smul_eq_mul,
    hhy, hhx]
  split_ifs <;> ring

/-- 2D periodic $\mathcal{Q}^{\mathbf{k}}$ LDG divergence bilinear operator
$\pmb{\mathcal{L}}_h(\mathbf{p}_h, \mu)$ matching Section 3.2. -/
noncomputable def ldgLPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivPeriodic2DQk hx hy
    (fun c q ↦ (evalLocalQk hx hy (p c).1 q, evalLocalQk hx hy (p c).2 q))
    (fun c η ↦ altVectorNormalFlux
      (evalLocalQk hx hy (p (c.1 + 1, c.2)).1 (-hx / 2, η))
      (evalLocalQk hx hy (p c).1 (hx / 2, η)))
    (fun c ξ ↦ altVectorNormalFlux
      (evalLocalQk hx hy (p (c.1, c.2 + 1)).2 (ξ, -hy / 2))
      (evalLocalQk hx hy (p c).2 (ξ, hy / 2)))
    μ

/-- 2D periodic $\mathcal{Q}^{\mathbf{k}}$ LDG gradient bilinear operator
$\pmb{\mathcal{K}}_h(u_h, \pmb{\upsilon})$ matching Section 3.2. -/
noncomputable def ldgKPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (υ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ZMod Nx × ZMod Ny,
    (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (u c) (ξ, η) *
          (gradXLocalQk hx hy (υ c).1 (ξ, η) + gradYLocalQk hx hy (υ c).2 (ξ, η))) +
     ((∫ η in (-hy / 2)..(hy / 2),
        altScalarFlux (evalLocalQk hx hy (u (c.1 + 1, c.2)) (-hx / 2, η))
          (evalLocalQk hx hy (u c) (hx / 2, η)) *
          evalLocalQk hx hy (υ c).1 (hx / 2, η)) -
      (∫ η in (-hy / 2)..(hy / 2),
        altScalarFlux (evalLocalQk hx hy (u c) (-hx / 2, η))
          (evalLocalQk hx hy (u (c.1 - 1, c.2)) (hx / 2, η)) *
          evalLocalQk hx hy (υ c).1 (-hx / 2, η)) +
      (∫ ξ in (-hx / 2)..(hx / 2),
        altScalarFlux (evalLocalQk hx hy (u (c.1, c.2 + 1)) (ξ, -hy / 2))
          (evalLocalQk hx hy (u c) (ξ, hy / 2)) *
          evalLocalQk hx hy (υ c).2 (ξ, hy / 2)) -
      (∫ ξ in (-hx / 2)..(hx / 2),
        altScalarFlux (evalLocalQk hx hy (u c) (ξ, -hy / 2))
          (evalLocalQk hx hy (u (c.1, c.2 - 1)) (ξ, hy / 2)) *
          evalLocalQk hx hy (υ c).2 (ξ, -hy / 2))))

/-- 2D periodic $\mathcal{Q}^{\mathbf{k}}$ radiation diffusion operator
$\pmb{\mathcal{C}}_h(D_{r,h} \mathbf{p}_h, \mu)$ matching Section 3.2. -/
noncomputable def ldgCPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivPeriodic2DQk hx hy
    (fun c q ↦ (Dr c q * evalLocalQk hx hy (p c).1 q,
      Dr c q * evalLocalQk hx hy (p c).2 q))
    (fun c η ↦ centralDiffusionFlux (Dr (c.1 + 1, c.2) (-hx / 2, η)) (Dr c (hx / 2, η)) *
      altVectorNormalFlux (evalLocalQk hx hy (p (c.1 + 1, c.2)).1 (-hx / 2, η))
        (evalLocalQk hx hy (p c).1 (hx / 2, η)))
    (fun c ξ ↦ centralDiffusionFlux (Dr (c.1, c.2 + 1) (ξ, -hy / 2)) (Dr c (ξ, hy / 2)) *
      altVectorNormalFlux (evalLocalQk hx hy (p (c.1, c.2 + 1)).2 (ξ, -hy / 2))
        (evalLocalQk hx hy (p c).2 (ξ, hy / 2)))
    μ

/-- 2D periodic $\mathcal{Q}^{\mathbf{k}}$ material conduction operator
$\pmb{\mathcal{F}}_h((D_t \mathbf{r})_h, \phi)$ matching Section 3.2. -/
noncomputable def ldgFPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (φ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivPeriodic2DQk hx hy
    (fun c q ↦ (κ * evalLocalQk hx hy (T c) q ^ ((5 : ℝ) / 2) * evalLocalQk hx hy (r c).1 q,
      κ * evalLocalQk hx hy (T c) q ^ ((5 : ℝ) / 2) * evalLocalQk hx hy (r c).2 q))
    (fun c η ↦ materialDiffusionFlux κ (evalLocalQk hx hy (T (c.1 + 1, c.2)) (-hx / 2, η))
        (evalLocalQk hx hy (T c) (hx / 2, η)) *
      altVectorNormalFlux (evalLocalQk hx hy (r (c.1 + 1, c.2)).1 (-hx / 2, η))
        (evalLocalQk hx hy (r c).1 (hx / 2, η)))
    (fun c ξ ↦ materialDiffusionFlux κ (evalLocalQk hx hy (T (c.1, c.2 + 1)) (ξ, -hy / 2))
        (evalLocalQk hx hy (T c) (ξ, hy / 2)) *
      altVectorNormalFlux (evalLocalQk hx hy (r (c.1, c.2 + 1)).2 (ξ, -hy / 2))
        (evalLocalQk hx hy (r c).2 (ξ, hy / 2)))
    φ

/-- 2D periodic $\mathcal{Q}^{\mathbf{k}}$ non-conservative predictor diffusion operator
$\pmb{\mathcal{D}}_h(T_h, \mathbf{r}_h, \nu)$ matching Section 3.2. -/
noncomputable def ldgDPeriodic2DQk {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (ν : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ℝ :=
  -12 * κ * (∑ c : ZMod Nx × ZMod Ny,
      ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (T c) (ξ, η) ^ ((9 : ℝ) / 2) *
          (evalLocalQk hx hy (r c).1 (ξ, η) ^ 2 + evalLocalQk hx hy (r c).2 (ξ, η) ^ 2) *
          evalLocalQk hx hy (ν c) (ξ, η)) +
  4 * κ * ldgFluxDivPeriodic2DQk hx hy
    (fun c q ↦ (evalLocalQk hx hy (T c) q ^ ((11 : ℝ) / 2) * evalLocalQk hx hy (r c).1 q,
      evalLocalQk hx hy (T c) q ^ ((11 : ℝ) / 2) * evalLocalQk hx hy (r c).2 q))
    (fun c η ↦ conductionFluxAux (evalLocalQk hx hy (T (c.1 + 1, c.2)) (-hx / 2, η))
        (evalLocalQk hx hy (T c) (hx / 2, η)) *
      altVectorNormalFlux (evalLocalQk hx hy (r (c.1 + 1, c.2)).1 (-hx / 2, η))
        (evalLocalQk hx hy (r c).1 (hx / 2, η)))
    (fun c ξ ↦ conductionFluxAux (evalLocalQk hx hy (T (c.1, c.2 + 1)) (ξ, -hy / 2))
        (evalLocalQk hx hy (T c) (ξ, hy / 2)) *
      altVectorNormalFlux (evalLocalQk hx hy (r (c.1, c.2 + 1)).2 (ξ, -hy / 2))
        (evalLocalQk hx hy (r c).2 (ξ, hy / 2)))
    ν

/-- 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ LDG divergence bilinear operator
$\pmb{\mathcal{L}}_h(\mathbf{p}_h, \mu)$. -/
noncomputable def ldgLNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivNeumann2DQk hx hy
    (fun c q ↦ (evalLocalQk hx hy (p c).1 q, evalLocalQk hx hy (p c).2 q))
    (fun c η ↦ if h : c.1.1 + 1 < Nx then
      altVectorNormalFlux (evalLocalQk hx hy (p (⟨c.1.1 + 1, h⟩, c.2)).1 (-hx / 2, η))
        (evalLocalQk hx hy (p c).1 (hx / 2, η)) else 0)
    (fun c ξ ↦ if h : c.2.1 + 1 < Ny then
      altVectorNormalFlux (evalLocalQk hx hy (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (ξ, -hy / 2))
        (evalLocalQk hx hy (p c).2 (ξ, hy / 2)) else 0)
    μ

/-- 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ LDG gradient bilinear operator
$\pmb{\mathcal{K}}_h(u_h, \pmb{\upsilon})$. -/
noncomputable def ldgKNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (υ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : Fin Nx × Fin Ny,
    (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (u c) (ξ, η) *
          (gradXLocalQk hx hy (υ c).1 (ξ, η) + gradYLocalQk hx hy (υ c).2 (ξ, η))) +
     ((∫ η in (-hy / 2)..(hy / 2),
        (if h : c.1.1 + 1 < Nx then
          altScalarFlux (evalLocalQk hx hy (u (⟨c.1.1 + 1, h⟩, c.2)) (-hx / 2, η))
            (evalLocalQk hx hy (u c) (hx / 2, η))
         else evalLocalQk hx hy (u c) (hx / 2, η)) *
          evalLocalQk hx hy (υ c).1 (hx / 2, η)) -
      (∫ η in (-hy / 2)..(hy / 2),
        (if h : 0 < c.1.1 then
          altScalarFlux (evalLocalQk hx hy (u c) (-hx / 2, η))
            (evalLocalQk hx hy (u (⟨c.1.1 - 1, by omega⟩, c.2)) (hx / 2, η))
         else evalLocalQk hx hy (u c) (-hx / 2, η)) *
          evalLocalQk hx hy (υ c).1 (-hx / 2, η)) +
      (∫ ξ in (-hx / 2)..(hx / 2),
        (if h : c.2.1 + 1 < Ny then
          altScalarFlux (evalLocalQk hx hy (u (c.1, ⟨c.2.1 + 1, h⟩)) (ξ, -hy / 2))
            (evalLocalQk hx hy (u c) (ξ, hy / 2))
         else evalLocalQk hx hy (u c) (ξ, hy / 2)) *
          evalLocalQk hx hy (υ c).2 (ξ, hy / 2)) -
      (∫ ξ in (-hx / 2)..(hx / 2),
        (if h : 0 < c.2.1 then
          altScalarFlux (evalLocalQk hx hy (u c) (ξ, -hy / 2))
            (evalLocalQk hx hy (u (c.1, ⟨c.2.1 - 1, by omega⟩)) (ξ, hy / 2))
         else evalLocalQk hx hy (u c) (ξ, -hy / 2)) *
          evalLocalQk hx hy (υ c).2 (ξ, -hy / 2))))

/-- 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ radiation diffusion operator
$\pmb{\mathcal{C}}_h(D_{r,h} \mathbf{p}_h, \mu)$. -/
noncomputable def ldgCNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ)
    (p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivNeumann2DQk hx hy
    (fun c q ↦ (Dr c q * evalLocalQk hx hy (p c).1 q,
      Dr c q * evalLocalQk hx hy (p c).2 q))
    (fun c η ↦ if h : c.1.1 + 1 < Nx then
      centralDiffusionFlux (Dr (⟨c.1.1 + 1, h⟩, c.2) (-hx / 2, η)) (Dr c (hx / 2, η)) *
        altVectorNormalFlux (evalLocalQk hx hy (p (⟨c.1.1 + 1, h⟩, c.2)).1 (-hx / 2, η))
          (evalLocalQk hx hy (p c).1 (hx / 2, η))
      else 0)
    (fun c ξ ↦ if h : c.2.1 + 1 < Ny then
      centralDiffusionFlux (Dr (c.1, ⟨c.2.1 + 1, h⟩) (ξ, -hy / 2)) (Dr c (ξ, hy / 2)) *
        altVectorNormalFlux (evalLocalQk hx hy (p (c.1, ⟨c.2.1 + 1, h⟩)).2 (ξ, -hy / 2))
          (evalLocalQk hx hy (p c).2 (ξ, hy / 2))
      else 0)
    μ

/-- 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ material conduction operator
$\pmb{\mathcal{F}}_h((D_t \mathbf{r})_h, \phi)$. -/
noncomputable def ldgFNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (φ : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  ldgFluxDivNeumann2DQk hx hy
    (fun c q ↦ (κ * evalLocalQk hx hy (T c) q ^ ((5 : ℝ) / 2) * evalLocalQk hx hy (r c).1 q,
      κ * evalLocalQk hx hy (T c) q ^ ((5 : ℝ) / 2) * evalLocalQk hx hy (r c).2 q))
    (fun c η ↦ if h : c.1.1 + 1 < Nx then
      materialDiffusionFlux κ (evalLocalQk hx hy (T (⟨c.1.1 + 1, h⟩, c.2)) (-hx / 2, η))
          (evalLocalQk hx hy (T c) (hx / 2, η)) *
        altVectorNormalFlux (evalLocalQk hx hy (r (⟨c.1.1 + 1, h⟩, c.2)).1 (-hx / 2, η))
          (evalLocalQk hx hy (r c).1 (hx / 2, η))
      else 0)
    (fun c ξ ↦ if h : c.2.1 + 1 < Ny then
      materialDiffusionFlux κ (evalLocalQk hx hy (T (c.1, ⟨c.2.1 + 1, h⟩)) (ξ, -hy / 2))
          (evalLocalQk hx hy (T c) (ξ, hy / 2)) *
        altVectorNormalFlux (evalLocalQk hx hy (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (ξ, -hy / 2))
          (evalLocalQk hx hy (r c).2 (ξ, hy / 2))
      else 0)
    φ

/-- 2D homogeneous Neumann $\mathcal{Q}^{\mathbf{k}}$ non-conservative predictor diffusion
operator $\pmb{\mathcal{D}}_h(T_h, \mathbf{r}_h, \nu)$. -/
noncomputable def ldgDNeumann2DQk {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (ν : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂) : ℝ :=
  -12 * κ * (∑ c : Fin Nx × Fin Ny,
      ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (T c) (ξ, η) ^ ((9 : ℝ) / 2) *
          (evalLocalQk hx hy (r c).1 (ξ, η) ^ 2 + evalLocalQk hx hy (r c).2 (ξ, η) ^ 2) *
          evalLocalQk hx hy (ν c) (ξ, η)) +
  4 * κ * ldgFluxDivNeumann2DQk hx hy
    (fun c q ↦ (evalLocalQk hx hy (T c) q ^ ((11 : ℝ) / 2) * evalLocalQk hx hy (r c).1 q,
      evalLocalQk hx hy (T c) q ^ ((11 : ℝ) / 2) * evalLocalQk hx hy (r c).2 q))
    (fun c η ↦ if h : c.1.1 + 1 < Nx then
      conductionFluxAux (evalLocalQk hx hy (T (⟨c.1.1 + 1, h⟩, c.2)) (-hx / 2, η))
          (evalLocalQk hx hy (T c) (hx / 2, η)) *
        altVectorNormalFlux (evalLocalQk hx hy (r (⟨c.1.1 + 1, h⟩, c.2)).1 (-hx / 2, η))
          (evalLocalQk hx hy (r c).1 (hx / 2, η))
      else 0)
    (fun c ξ ↦ if h : c.2.1 + 1 < Ny then
      conductionFluxAux (evalLocalQk hx hy (T (c.1, ⟨c.2.1 + 1, h⟩)) (ξ, -hy / 2))
          (evalLocalQk hx hy (T c) (ξ, hy / 2)) *
        altVectorNormalFlux (evalLocalQk hx hy (r (c.1, ⟨c.2.1 + 1, h⟩)).2 (ξ, -hy / 2))
          (evalLocalQk hx hy (r c).2 (ξ, hy / 2))
      else 0)
    ν

/-- Conservative telescoping of `ldgLPeriodic2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgLPeriodic2DQk_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgLPeriodic2DQk hx hy p (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivPeriodic2DQk_const_one hx hy _ _ _

/-- Conservative telescoping of `ldgCPeriodic2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgCPeriodic2DQk_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy : ℝ) (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgCPeriodic2DQk hx hy Dr p (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivPeriodic2DQk_const_one hx hy _ _ _

/-- Conservative telescoping of `ldgFPeriodic2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgFPeriodic2DQk_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy κ : ℝ) (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgFPeriodic2DQk hx hy κ T r (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivPeriodic2DQk_const_one hx hy _ _ _

/-- Evaluation of `ldgDPeriodic2DQk` against `1`: the edge-flux divergence telescopes to `0`,
leaving the non-conservative volume gradient-squared integral. -/
theorem ldgDPeriodic2DQk_const_one {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} (hx hy κ : ℝ) (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgDPeriodic2DQk hx hy κ T r (fun _ ↦ constQkCellCoeff 1) =
      -12 * κ * (∑ c : ZMod Nx × ZMod Ny,
        ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
          evalLocalQk hx hy (T c) (ξ, η) ^ ((9 : ℝ) / 2) *
            (evalLocalQk hx hy (r c).1 (ξ, η) ^ 2 + evalLocalQk hx hy (r c).2 (ξ, η) ^ 2)) := by
  rw [ldgDPeriodic2DQk, ldgFluxDivPeriodic2DQk_const_one]
  simp [evalLocalQk_const]

/-- Conservative telescoping of `ldgLNeumann2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgLNeumann2DQk_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgLNeumann2DQk hx hy p (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivNeumann2DQk_const_one hx hy _ _ _

/-- Conservative telescoping of `ldgCNeumann2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgCNeumann2DQk_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : Fin Nx × Fin Ny → ℝ × ℝ → ℝ)
    (p : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgCNeumann2DQk hx hy Dr p (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivNeumann2DQk_const_one hx hy _ _ _

/-- Conservative telescoping of `ldgFNeumann2DQk` against `1` for all `k₁, k₂ : Fin 3`. -/
@[simp]
theorem ldgFNeumann2DQk_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgFNeumann2DQk hx hy κ T r (fun _ ↦ constQkCellCoeff 1) = 0 :=
  ldgFluxDivNeumann2DQk_const_one hx hy _ _ _

/-- Evaluation of `ldgDNeumann2DQk` against `1`: the edge-flux divergence telescopes to `0`,
leaving the non-conservative volume gradient-squared integral. -/
theorem ldgDNeumann2DQk_const_one {Nx Ny : ℕ} {k₁ k₂ : Fin 3} (hx hy κ : ℝ)
    (T : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂)
    (r : Fin Nx × Fin Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgDNeumann2DQk hx hy κ T r (fun _ ↦ constQkCellCoeff 1) =
      -12 * κ * (∑ c : Fin Nx × Fin Ny,
        ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
          evalLocalQk hx hy (T c) (ξ, η) ^ ((9 : ℝ) / 2) *
            (evalLocalQk hx hy (r c).1 (ξ, η) ^ 2 + evalLocalQk hx hy (r c).2 (ξ, η) ^ 2)) := by
  rw [ldgDNeumann2DQk, ldgFluxDivNeumann2DQk_const_one]
  simp [evalLocalQk_const]

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), `ldgLPeriodic2DQk` equals `ldgLPeriodic2D`. -/
theorem ldgLPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgLPeriodic2DQk hx hy p μ =
      ldgLPeriodic2D hx hy (fun c ↦ ((p c).1 (0, 0), (p c).2 (0, 0))) (fun c ↦ μ c (0, 0)) := by
  rw [ldgLPeriodic2DQk]
  simp only [evalLocalQk_q0]
  rw [ldgFluxDivPeriodic2DQk_q0_eq, ldgLPeriodic2D_eq_ldgFluxDivPeriodic2D]
  simp only [altVectorNormalFlux_apply]

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), `ldgKPeriodic2DQk` equals `ldgKPeriodic2D`. -/
theorem ldgKPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → QkCellCoeff 0 0)
    (υ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0) :
    ldgKPeriodic2DQk hx hy u υ =
      ldgKPeriodic2D hx hy (fun c ↦ u c (0, 0)) (fun c ↦ ((υ c).1 (0, 0), (υ c).2 (0, 0))) := by
  rw [ldgKPeriodic2DQk]
  simp only [gradXLocalQk_q0, gradYLocalQk_q0, add_zero, mul_zero,
    intervalIntegral.integral_zero, neg_zero, zero_add, evalLocalQk_q0,
    intervalIntegral.integral_const, smul_eq_mul, show hy / 2 - -hy / 2 = hy from by ring,
    show hx / 2 - -hx / 2 = hx from by ring]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change _ = (hy * (altScalarFlux (u (c.1 + 1, c.2) (0, 0)) (u c (0, 0)) -
      altScalarFlux (u c (0, 0)) (u (c.1 - 1, c.2) (0, 0))) * (υ c).1 (0, 0) +
    hx * (altScalarFlux (u (c.1, c.2 + 1) (0, 0)) (u c (0, 0)) -
      altScalarFlux (u c (0, 0)) (u (c.1, c.2 - 1) (0, 0))) * (υ c).2 (0, 0))
  ring

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), `ldgCPeriodic2DQk` with cellwise-constant `Dr` equals
`ldgCPeriodic2D`. -/
theorem ldgCPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgCPeriodic2DQk hx hy (fun c _ ↦ Dr c) p μ = ldgCPeriodic2D hx hy Dr
      (fun c ↦ ((p c).1 (0, 0), (p c).2 (0, 0))) (fun c ↦ μ c (0, 0)) := by
  rw [ldgCPeriodic2DQk]; simp only [evalLocalQk_q0]; rw [ldgFluxDivPeriodic2DQk_q0_eq]; rfl

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), `ldgFPeriodic2DQk` equals `ldgFPeriodic2D`. -/
theorem ldgFPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff 0 0)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0)
    (φ : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgFPeriodic2DQk hx hy κ T r φ = ldgFPeriodic2D hx hy κ (fun c ↦ T c (0, 0))
      (fun c ↦ ((r c).1 (0, 0), (r c).2 (0, 0))) (fun c ↦ φ c (0, 0)) := by
  rw [ldgFPeriodic2DQk]; simp only [evalLocalQk_q0]; rw [ldgFluxDivPeriodic2DQk_q0_eq]; rfl

/-- On $\mathcal{Q}^0$ (`k₁ = k₂ = 0`), `ldgDPeriodic2DQk` equals `ldgDPeriodic2D`. -/
theorem ldgDPeriodic2DQk_q0_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (hx hy κ : ℝ)
    (T : ZMod Nx × ZMod Ny → QkCellCoeff 0 0)
    (r : ZMod Nx × ZMod Ny → QkCellCoeff 0 0 × QkCellCoeff 0 0)
    (ν : ZMod Nx × ZMod Ny → QkCellCoeff 0 0) :
    ldgDPeriodic2DQk hx hy κ T r ν = ldgDPeriodic2D hx hy κ (fun c ↦ T c (0, 0))
      (fun c ↦ ((r c).1 (0, 0), (r c).2 (0, 0))) (fun c ↦ ν c (0, 0)) := by
  rw [ldgDPeriodic2DQk]
  simp only [evalLocalQk_q0, intervalIntegral.integral_const, smul_eq_mul,
    ldgFluxDivPeriodic2DQk_q0_eq, show hy / 2 - -hy / 2 = hy from by ring,
    show hx / 2 - -hx / 2 = hx from by ring, ldgDPeriodic2D_def]
  have hsum : (∑ c : ZMod Nx × ZMod Ny, hx * (hy * (T c (0, 0) ^ ((9 : ℝ) / 2) *
      ((r c).1 (0, 0) ^ 2 + (r c).2 (0, 0) ^ 2) * ν c (0, 0)))) = (hx * hy) *
      ∑ c : ZMod Nx × ZMod Ny, T c (0, 0) ^ ((9 : ℝ) / 2) *
        ((r c).1 (0, 0) ^ 2 + (r c).2 (0, 0) ^ 2) * ν c (0, 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]; ring

/-- Non-vacuity witness on $\mathcal{Q}^1$ (`k₁ = 1, k₂ = 1`) over `ZMod 2 × ZMod 2` with
non-constant linear modes: `l2InnerQk` captures both the mean and linear modes, while
`ldgCPeriodic2DQk` and `ldgFPeriodic2DQk` still vanish against `1`. -/
theorem witness_ldgPeriodic2DQ1_nonconstant :
    let u : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 := fun _ mn ↦ if mn = (0, 0) then 2 else
      if mn = (1, 0) then 3 else 0
    let p : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 := fun c ↦ (u c, u c)
    l2InnerQk 1 1 u u = 19 ∧
      ldgCPeriodic2DQk 1 1 (fun _ _ ↦ 1) p (fun _ ↦ constQkCellCoeff 1) = 0 ∧
      ldgFPeriodic2DQk 1 1 1 u p (fun _ ↦ constQkCellCoeff 1) = 0 := by
  intro u p
  refine ⟨?_, ldgCPeriodic2DQk_const_one 1 1 _ _, ldgFPeriodic2DQk_const_one 1 1 1 u p⟩
  rw [l2InnerQk_eq_sum_coeff zero_lt_one zero_lt_one]
  have hcell : ∀ c : ZMod 2 × ZMod 2,
      (∑ mn : Fin ((1 : Fin 3).1 + 1) × Fin ((1 : Fin 3).1 + 1), u c mn * u c mn *
        (cellNormSq1D 1 ⟨mn.1.1, by omega⟩ * cellNormSq1D 1 ⟨mn.2.1, by omega⟩)) = 19 / 4 := by
    intro c; rw [Fintype.sum_prod_type]
    change ∑ m : Fin 2, ∑ n : Fin 2, u c (m, n) * u c (m, n) *
      (cellNormSq1D 1 ⟨m.1, by omega⟩ * cellNormSq1D 1 ⟨n.1, by omega⟩) = 19 / 4
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, u, Prod.mk.injEq,
      Fin.ext_iff]; norm_num [cellNormSq1D_zero, cellNormSq1D_one]
  simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  norm_num

/-- Definitional unfolding of `gradXLocalQk`. -/
theorem gradXLocalQk_def {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    gradXLocalQk hx hy a p = ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), a mn *
      cellBasis1DDeriv 0 hx ⟨mn.1.1, by omega⟩ p.1 *
        cellBasis1D 0 hy ⟨mn.2.1, by omega⟩ p.2 := by rfl

/-- Definitional unfolding of `gradYLocalQk`. -/
theorem gradYLocalQk_def {k₁ k₂ : Fin 3} (hx hy : ℝ) (a : QkCellCoeff k₁ k₂) (p : ℝ × ℝ) :
    gradYLocalQk hx hy a p = ∑ mn : Fin (k₁.1 + 1) × Fin (k₂.1 + 1), a mn *
      cellBasis1D 0 hx ⟨mn.1.1, by omega⟩ p.1 *
        cellBasis1DDeriv 0 hy ⟨mn.2.1, by omega⟩ p.2 := by rfl

/-- Definitional unfolding of `ldgFluxDivPeriodic2DQk`. -/
theorem ldgFluxDivPeriodic2DQk_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy : ℝ) (volVec : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ × ℝ)
    (fx fy : ZMod Nx × ZMod Ny → ℝ → ℝ) (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    ldgFluxDivPeriodic2DQk hx hy volVec fx fy μ = ∑ c : ZMod Nx × ZMod Ny,
      (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
          (volVec c (ξ, η)).1 * gradXLocalQk hx hy (μ c) (ξ, η) +
          (volVec c (ξ, η)).2 * gradYLocalQk hx hy (μ c) (ξ, η)) +
       ((∫ η in (-hy / 2)..(hy / 2), fx c η * evalLocalQk hx hy (μ c) (hx / 2, η)) -
        (∫ η in (-hy / 2)..(hy / 2),
          fx (c.1 - 1, c.2) η * evalLocalQk hx hy (μ c) (-hx / 2, η)) +
        (∫ ξ in (-hx / 2)..(hx / 2), fy c ξ * evalLocalQk hx hy (μ c) (ξ, hy / 2)) -
        (∫ ξ in (-hx / 2)..(hx / 2),
          fy (c.1, c.2 - 1) ξ * evalLocalQk hx hy (μ c) (ξ, -hy / 2)))) := by rfl

/-- Definitional unfolding of `ldgLPeriodic2DQk`. -/
theorem ldgLPeriodic2DQk_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    ldgLPeriodic2DQk hx hy p μ = ldgFluxDivPeriodic2DQk hx hy
      (fun c q ↦ (evalLocalQk hx hy (p c).1 q, evalLocalQk hx hy (p c).2 q))
      (fun c η ↦ altVectorNormalFlux (evalLocalQk hx hy (p (c.1 + 1, c.2)).1 (-hx / 2, η))
        (evalLocalQk hx hy (p c).1 (hx / 2, η)))
      (fun c ξ ↦ altVectorNormalFlux (evalLocalQk hx hy (p (c.1, c.2 + 1)).2 (ξ, -hy / 2))
        (evalLocalQk hx hy (p c).2 (ξ, hy / 2))) μ := by rfl

/-- Definitional unfolding of `ldgKPeriodic2DQk`. -/
theorem ldgKPeriodic2DQk_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (υ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    ldgKPeriodic2DQk hx hy u υ = ∑ c : ZMod Nx × ZMod Ny,
      (-(∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2), evalLocalQk hx hy (u c) (ξ, η) *
          (gradXLocalQk hx hy (υ c).1 (ξ, η) + gradYLocalQk hx hy (υ c).2 (ξ, η))) +
       ((∫ η in (-hy / 2)..(hy / 2), altScalarFlux
          (evalLocalQk hx hy (u (c.1 + 1, c.2)) (-hx / 2, η))
          (evalLocalQk hx hy (u c) (hx / 2, η)) * evalLocalQk hx hy (υ c).1 (hx / 2, η)) -
        (∫ η in (-hy / 2)..(hy / 2), altScalarFlux (evalLocalQk hx hy (u c) (-hx / 2, η))
          (evalLocalQk hx hy (u (c.1 - 1, c.2)) (hx / 2, η)) *
          evalLocalQk hx hy (υ c).1 (-hx / 2, η)) +
        (∫ ξ in (-hx / 2)..(hx / 2), altScalarFlux
          (evalLocalQk hx hy (u (c.1, c.2 + 1)) (ξ, -hy / 2))
          (evalLocalQk hx hy (u c) (ξ, hy / 2)) * evalLocalQk hx hy (υ c).2 (ξ, hy / 2)) -
        (∫ ξ in (-hx / 2)..(hx / 2), altScalarFlux (evalLocalQk hx hy (u c) (ξ, -hy / 2))
          (evalLocalQk hx hy (u (c.1, c.2 - 1)) (ξ, hy / 2)) *
          evalLocalQk hx hy (υ c).2 (ξ, -hy / 2)))) := by rfl

/-- Definitional unfolding of `ldgCPeriodic2DQk`. -/
theorem ldgCPeriodic2DQk_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (Dr : ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    ldgCPeriodic2DQk hx hy Dr p μ = ldgFluxDivPeriodic2DQk hx hy
      (fun c q ↦ (Dr c q * evalLocalQk hx hy (p c).1 q, Dr c q * evalLocalQk hx hy (p c).2 q))
      (fun c η ↦ centralDiffusionFlux (Dr (c.1 + 1, c.2) (-hx / 2, η)) (Dr c (hx / 2, η)) *
        altVectorNormalFlux (evalLocalQk hx hy (p (c.1 + 1, c.2)).1 (-hx / 2, η))
          (evalLocalQk hx hy (p c).1 (hx / 2, η)))
      (fun c ξ ↦ centralDiffusionFlux (Dr (c.1, c.2 + 1) (ξ, -hy / 2)) (Dr c (ξ, hy / 2)) *
        altVectorNormalFlux (evalLocalQk hx hy (p (c.1, c.2 + 1)).2 (ξ, -hy / 2))
          (evalLocalQk hx hy (p c).2 (ξ, hy / 2))) μ := by rfl

/-- `ldgFPeriodic2DQk` vanishes identically when `r = 0`. -/
@[simp]
theorem ldgFPeriodic2DQk_zero_grad {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy κ : ℝ) (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (φ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ldgFPeriodic2DQk hx hy κ T 0 φ = 0 := by
  rw [ldgFPeriodic2DQk, ldgFluxDivPeriodic2DQk]; simp [evalLocalQk]

/-- `ldgDPeriodic2DQk` vanishes identically when `r = 0`. -/
@[simp]
theorem ldgDPeriodic2DQk_zero_grad {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy κ : ℝ) (T : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (ν : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) : ldgDPeriodic2DQk hx hy κ T 0 ν = 0 := by
  rw [ldgDPeriodic2DQk, ldgFluxDivPeriodic2DQk]; simp [evalLocalQk]

end GeneralQkBilinearForms

end Papers.arxiv_2401_15941
