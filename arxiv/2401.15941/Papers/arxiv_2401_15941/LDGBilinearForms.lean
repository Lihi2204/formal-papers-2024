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

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2401_15941.LDGBasisFluxes

/-!
# $\mathcal{Q}^0$ LDG Bilinear Operators, Conservation Laws, and Marshak Fluxes

Formalization under standard Lean axioms of the discrete $\mathcal{Q}^0$ LDG bilinear operators
$\mathcal{K}_h, \mathcal{L}_h, \mathcal{C}_h, \mathcal{F}_h, \mathcal{D}_h$, conservative flux
telescoping, and Remark 2 Marshak boundary flux consistency on 1D/2D periodic and homogeneous
Neumann grids from Sections 3.2 and 3.6 of Zheng, Tang, Zhang, and Xiong
(`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- Gradient and divergence $\mathcal{Q}^0$ bilinear forms:
  `ldgKPeriodic1D`, `ldgLPeriodic1D`, `ldgKNeumann1D`, `ldgLNeumann1D`, `ldgFluxDivPeriodic2D`,
  `ldgFluxDivNeumann2D`, `ldgKPeriodic2D`, `ldgLPeriodic2D`, `ldgKNeumann2D`, `ldgLNeumann2D`.
- Nonlinear diffusion and non-conservative predictor bilinear forms:
  `ldgCPeriodic2D`, `ldgFPeriodic2D`, `ldgDPeriodic2D`, `ldgCNeumann2D`, `ldgFNeumann2D`,
  `ldgDNeumann2D`.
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
  - Section 3.2 (, , lines
    513–540): $\pmb{\mathcal{L}}_h, \pmb{\mathcal{K}}_h, \pmb{\mathcal{C}}_h,
    \pmb{\mathcal{F}}_h, \pmb{\mathcal{D}}_h$.
  - Remark 2 (, lines 839–871): numerical boundary fluxes.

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

end Papers.arxiv_2401_15941
