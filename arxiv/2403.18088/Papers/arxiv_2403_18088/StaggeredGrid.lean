module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Staggered-Grid Finite-Volume Spatial Discretization

This module formalizes the periodic staggered Cartesian finite-volume spatial discretization,
discrete divergence and gradient adjoint duality, diffusive dissipation, symmetry-preserving
convection, and unforced kinetic energy evolution under standard Lean axioms from
Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter next: learning
divergence-consistent closure models for large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Periodic staggered Cartesian grid and finite-volume geometry**:
  `StaggeredGrid`, `StaggeredGrid.CellIdx`, `StaggeredGrid.PressureField`,
  `StaggeredGrid.VelocityField`, `StaggeredGrid.uniform`, `unitUniformGrid2D`,
  `unitUniformGrid3D`, `nonuniformGrid2D`, `StaggeredGrid.shift`, `StaggeredGrid.shiftPos`,
  `StaggeredGrid.shiftNeg`, `StaggeredGrid.shiftEquiv`, `StaggeredGrid.cellVol`,
  `StaggeredGrid.faceArea`, `StaggeredGrid.dualWidth`, `StaggeredGrid.velVol`.
- **Scaling operators, inner products, discrete divergence, and discrete gradient**:
  `StaggeredGrid.omegaP`, `StaggeredGrid.omegaPInv`, `StaggeredGrid.omegaU`,
  `StaggeredGrid.omegaUInv`, `StaggeredGrid.pressureDot`, `StaggeredGrid.velDot`,
  `StaggeredGrid.pressureInner`, `StaggeredGrid.velInner`, `StaggeredGrid.kineticEnergy`,
  `StaggeredGrid.divOp`, `StaggeredGrid.gradOp`, `StaggeredGrid.divTranspose`,
  `StaggeredGrid.velInner_gradOp_eq_neg_pressureInner_divOp`,
  `StaggeredGrid.gradOp_eq_neg_omegaUInv_divTranspose_omegaP`,
  `StaggeredGrid.sum_omegaP_divOp`, `StaggeredGrid.gradOp_eq_zero_iff`.
- **Discrete diffusion, symmetry-preserving convection, and kinetic energy evolution**:
  `StaggeredGrid.diffOp`, `StaggeredGrid.velInner_diffOp_symm`,
  `StaggeredGrid.velInner_diffOp_nonpos`, `StaggeredGrid.convMassFlux`, `StaggeredGrid.convOp`,
  `StaggeredGrid.uniform_convOp_apply`, `StaggeredGrid.velInner_convOp_skew`,
  `StaggeredGrid.velInner_convOp_self`, `StaggeredGrid.momentumRhs`,
  `StaggeredGrid.hasDerivAt_kineticEnergy_of_unforced`,
  `StaggeredGrid.deriv_kineticEnergy_nonpos_of_unforced`, `exists_velInner_convOp_self_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 2.2 & Appendix A (`\label{sec:spatial_discretization}`, `\label{sec:discretization}`,
    `\label{eq:mass}`, `\label{eq:momentum}`, `\label{eq:mass_discrete}`,
    `\label{eq:momentum_discrete}`):
    `StaggeredGrid`, `StaggeredGrid.omegaP`, `StaggeredGrid.omegaU`, `StaggeredGrid.divOp`,
    `StaggeredGrid.gradOp`, `StaggeredGrid.divTranspose`,
    `StaggeredGrid.velInner_gradOp_eq_neg_pressureInner_divOp`,
    `StaggeredGrid.gradOp_eq_neg_omegaUInv_divTranspose_omegaP`,
    `StaggeredGrid.gradOp_eq_zero_iff`, `StaggeredGrid.diffOp`, `StaggeredGrid.convOp`,
    `StaggeredGrid.momentumRhs`.
  - Section 5.2.3 & Appendix G.1 (`\label{sec:decaying}`):
    `StaggeredGrid.kineticEnergy`, `StaggeredGrid.hasDerivAt_kineticEnergy_of_unforced`,
    `StaggeredGrid.deriv_kineticEnergy_nonpos_of_unforced`, `exists_velInner_convOp_self_ne_zero`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2403_18088
open scoped BigOperators

/-! ### Periodic staggered Cartesian grid and finite-volume geometry -/

/-- Periodic $d$-dimensional staggered Cartesian finite-volume grid with $N_\alpha > 0$ cells along
each axis $\alpha \in \{1, \dots, d\}$ and strictly positive axis-aligned cell widths
$|\Delta^\alpha_i| > 0$ indexed periodically in $\mathbb{Z} / N_\alpha \mathbb{Z}$. -/
@[ext]
structure StaggeredGrid (d : ℕ) where
  /-- Number of finite volumes along each coordinate axis. -/
  size : Fin d → ℕ
  /-- Positive resolution along every axis. -/
  size_pos : ∀ α : Fin d, 0 < size α
  /-- Positive cell width $|\Delta^\alpha_i|$ along axis $\alpha$ at periodic cell index $i$. -/
  cellWidth : (α : Fin d) → ZMod (size α) → ℝ
  /-- Strictly positive cell widths. -/
  cellWidth_pos : ∀ (α : Fin d) (i : ZMod (size α)), 0 < cellWidth α i

namespace StaggeredGrid

section GridGeometry

variable {d : ℕ} (G : StaggeredGrid d)

/-- Every axis resolution $N_\alpha$ of a staggered Cartesian grid is nonzero, enabling modular
arithmetic in $\mathbb{Z} / N_\alpha \mathbb{Z}$. -/
instance instNeZeroSize (α : Fin d) : NeZero (G.size α) := ⟨(G.size_pos α).ne'⟩
/-- Multi-index type $\mathcal{I} = \prod_{\alpha=1}^d (\mathbb{Z} / N_\alpha \mathbb{Z})$ of
periodic finite-volume cells on a staggered grid. -/
abbrev CellIdx : Type := (α : Fin d) → ZMod (G.size α)
/-- Total number of finite volumes $N = \prod_{\alpha=1}^d N_\alpha$ in the grid. -/
def totalCells : ℕ := Fintype.card G.CellIdx
lemma totalCells_def : G.totalCells = Fintype.card G.CellIdx := rfl
lemma totalCells_eq_prod : G.totalCells = ∏ α : Fin d, G.size α := by simp [totalCells, ZMod.card]
/-- The total number of cells in any staggered Cartesian grid is strictly positive. -/
theorem totalCells_pos : 0 < G.totalCells := Fintype.card_pos
/-- Cell-centered scalar pressure field $p = (p_I)_{I \in \mathcal{I}}$. -/
abbrev PressureField : Type := G.CellIdx → ℝ
/-- Face-staggered discrete velocity field $u = (u^\alpha_I)_{\alpha, I}$, where `u α I` denotes
the $\alpha$-velocity component on the positive $\alpha$-face $I + h_\alpha$ of cell $I$. -/
abbrev VelocityField : Type := Fin d → G.CellIdx → ℝ

/-- Periodic multi-index shift along coordinate axis $\alpha$ by $k \in \mathbb{Z}$ cells. -/
def shift (α : Fin d) (k : ℤ) (I : G.CellIdx) : G.CellIdx :=
  Function.update I α (I α + (k : ZMod (G.size α)))
lemma shift_def (α : Fin d) (k : ℤ) (I : G.CellIdx) :
    G.shift α k I = Function.update I α (I α + (k : ZMod (G.size α))) := rfl
/-- Forward single-cell periodic shift $I \mapsto I + 2 h_\alpha$ along axis $\alpha$. -/
def shiftPos (α : Fin d) (I : G.CellIdx) : G.CellIdx := G.shift α 1 I
lemma shiftPos_def (α : Fin d) (I : G.CellIdx) : G.shiftPos α I = G.shift α 1 I := rfl
/-- Backward single-cell periodic shift $I \mapsto I - 2 h_\alpha$ along axis $\alpha$. -/
def shiftNeg (α : Fin d) (I : G.CellIdx) : G.CellIdx := G.shift α (-1) I
lemma shiftNeg_def (α : Fin d) (I : G.CellIdx) : G.shiftNeg α I = G.shift α (-1) I := rfl
@[simp, grind =] lemma shift_apply_self (α : Fin d) (k : ℤ) (I : G.CellIdx) :
    G.shift α k I α = I α + (k : ZMod (G.size α)) := by simp [shift]
@[simp, grind =] lemma shift_apply_of_ne {α β : Fin d} (h : β ≠ α) (k : ℤ) (I : G.CellIdx) :
    G.shift α k I β = I β := by simp [shift, h]
@[simp, grind =] lemma shiftPos_apply_self (α : Fin d) (I : G.CellIdx) :
    G.shiftPos α I α = I α + 1 := by simp [shiftPos]
@[simp, grind =] lemma shiftPos_apply_of_ne {α β : Fin d} (h : β ≠ α) (I : G.CellIdx) :
    G.shiftPos α I β = I β := by simp [shiftPos, h]
@[simp, grind =] lemma shiftNeg_apply_self (α : Fin d) (I : G.CellIdx) :
    G.shiftNeg α I α = I α - 1 := by simp [shiftNeg, sub_eq_add_neg]
@[simp, grind =] lemma shiftNeg_apply_of_ne {α β : Fin d} (h : β ≠ α) (I : G.CellIdx) :
    G.shiftNeg α I β = I β := by simp [shiftNeg, h]
@[simp, grind =] lemma shift_zero (α : Fin d) (I : G.CellIdx) : G.shift α 0 I = I := by
  ext β; by_cases h : β = α; · subst h; simp
  · simp [h]
@[simp, grind =] lemma shift_add (α : Fin d) (k₁ k₂ : ℤ) (I : G.CellIdx) :
    G.shift α k₁ (G.shift α k₂ I) = G.shift α (k₁ + k₂) I := by
  ext β; by_cases h : β = α; · subst h; simp [add_assoc, add_comm (k₂ : ZMod (G.size β))]
  · simp [h]
@[simp, grind =] lemma shiftPos_shiftNeg (α : Fin d) (I : G.CellIdx) :
    G.shiftPos α (G.shiftNeg α I) = I := by simp [shiftPos, shiftNeg]
@[simp, grind =] lemma shiftNeg_shiftPos (α : Fin d) (I : G.CellIdx) :
    G.shiftNeg α (G.shiftPos α I) = I := by simp [shiftPos, shiftNeg]
lemma shift_comm (α β : Fin d) (k₁ k₂ : ℤ) (I : G.CellIdx) :
    G.shift α k₁ (G.shift β k₂ I) = G.shift β k₂ (G.shift α k₁ I) := by
  ext γ; by_cases hα : γ = α
  · subst hα; by_cases hβ : γ = β; · subst hβ; simp [add_assoc, add_comm (k₂ : ZMod (G.size γ))]
    · simp [hβ]
  · by_cases hβ : γ = β; · subst hβ; simp [hα]
    · simp [hα, hβ]
lemma shiftPos_shiftNeg_comm (α β : Fin d) (I : G.CellIdx) :
    G.shiftPos α (G.shiftNeg β I) = G.shiftNeg β (G.shiftPos α I) :=
  G.shift_comm α β 1 (-1) I

/-- Periodic shift along axis $\alpha$ by $k \in \mathbb{Z}$ as a bijection on cell indices. -/
def shiftEquiv (α : Fin d) (k : ℤ) : G.CellIdx ≃ G.CellIdx where
  toFun := G.shift α k
  invFun := G.shift α (-k)
  left_inv I := by simp
  right_inv I := by simp
@[simp, grind =] lemma shiftEquiv_apply (α : Fin d) (k : ℤ) (I : G.CellIdx) :
    G.shiftEquiv α k I = G.shift α k I := rfl
@[simp, grind =] lemma shiftEquiv_symm_apply (α : Fin d) (k : ℤ) (I : G.CellIdx) :
    (G.shiftEquiv α k).symm I = G.shift α (-k) I := rfl
lemma sum_shift (α : Fin d) (k : ℤ) (g : G.CellIdx → ℝ) :
    (∑ I : G.CellIdx, g (G.shift α k I)) = ∑ I : G.CellIdx, g I := (G.shiftEquiv α k).sum_comp g
lemma sum_shiftPos (α : Fin d) (g : G.CellIdx → ℝ) :
    (∑ I : G.CellIdx, g (G.shiftPos α I)) = ∑ I : G.CellIdx, g I := G.sum_shift α 1 g
lemma sum_shiftNeg (α : Fin d) (g : G.CellIdx → ℝ) :
    (∑ I : G.CellIdx, g (G.shiftNeg α I)) = ∑ I : G.CellIdx, g I := G.sum_shift α (-1) g

/-- Volume $|\Omega_I| = \prod_{\alpha=1}^d |\Delta^\alpha_{I_\alpha}|$ of pressure control volume
$I$. -/
def cellVol (I : G.CellIdx) : ℝ := ∏ α : Fin d, G.cellWidth α (I α)
lemma cellVol_def (I : G.CellIdx) : G.cellVol I = ∏ α : Fin d, G.cellWidth α (I α) := rfl
/-- Every pressure control volume $|\Omega_I|$ is strictly positive. -/
theorem cellVol_pos (I : G.CellIdx) : 0 < G.cellVol I :=
  Finset.prod_pos fun α _ ↦ G.cellWidth_pos α (I α)
lemma cellVol_ne_zero (I : G.CellIdx) : G.cellVol I ≠ 0 := (G.cellVol_pos I).ne'

/-- Surface area $|\Gamma^\alpha_I| = \prod_{\beta \neq \alpha} |\Delta^\beta_{I_\beta}|$ of the
$\alpha$-normal face of cell $I$. -/
def faceArea (α : Fin d) (I : G.CellIdx) : ℝ := ∏ β ∈ Finset.univ.erase α, G.cellWidth β (I β)
lemma faceArea_def (α : Fin d) (I : G.CellIdx) :
    G.faceArea α I = ∏ β ∈ Finset.univ.erase α, G.cellWidth β (I β) := rfl
/-- Every cell face area $|\Gamma^\alpha_I|$ is strictly positive. -/
theorem faceArea_pos (α : Fin d) (I : G.CellIdx) : 0 < G.faceArea α I :=
  Finset.prod_pos fun β _ ↦ G.cellWidth_pos β (I β)
lemma faceArea_ne_zero (α : Fin d) (I : G.CellIdx) : G.faceArea α I ≠ 0 :=
  (G.faceArea_pos α I).ne'
/-- Factorization $|\Omega_I| = |\Gamma^\alpha_I| \, |\Delta^\alpha_{I_\alpha}|$ of cell volume into
face area times normal cell width. -/
theorem faceArea_mul_cellWidth (α : Fin d) (I : G.CellIdx) :
    G.faceArea α I * G.cellWidth α (I α) = G.cellVol I := by
  simpa [faceArea, cellVol, mul_comm] using
    Finset.mul_prod_erase Finset.univ (fun β ↦ G.cellWidth β (I β)) (Finset.mem_univ α)
/-- Shifting a cell index along axis $\alpha$ leaves its $\alpha$-normal face area invariant. -/
@[simp, grind =] theorem faceArea_shift_same (α : Fin d) (k : ℤ) (I : G.CellIdx) :
    G.faceArea α (G.shift α k I) = G.faceArea α I := by
  refine Finset.prod_congr rfl fun β hβ ↦ ?_
  rw [G.shift_apply_of_ne (Finset.ne_of_mem_erase hβ)]
@[simp, grind =] lemma faceArea_shiftPos_same (α : Fin d) (I : G.CellIdx) :
    G.faceArea α (G.shiftPos α I) = G.faceArea α I := G.faceArea_shift_same α 1 I
@[simp, grind =] lemma faceArea_shiftNeg_same (α : Fin d) (I : G.CellIdx) :
    G.faceArea α (G.shiftNeg α I) = G.faceArea α I := G.faceArea_shift_same α (-1) I

/-- Staggered dual cell width $|\Delta^\alpha_{i + 1/2}| = \frac{1}{2}(|\Delta^\alpha_i| +
|\Delta^\alpha_{i+1}|)$ separating adjacent pressure centers $i$ and $i + 1$ along axis $\alpha$. -/
def dualWidth (α : Fin d) (i : ZMod (G.size α)) : ℝ :=
  (G.cellWidth α i + G.cellWidth α (i + 1)) / 2
lemma dualWidth_def (α : Fin d) (i : ZMod (G.size α)) :
    G.dualWidth α i = (G.cellWidth α i + G.cellWidth α (i + 1)) / 2 := rfl
/-- Every staggered dual width $|\Delta^\alpha_{i + 1/2}|$ is strictly positive. -/
theorem dualWidth_pos (α : Fin d) (i : ZMod (G.size α)) : 0 < G.dualWidth α i := by
  have h1 := G.cellWidth_pos α i; have h2 := G.cellWidth_pos α (i + 1); rw [dualWidth]; linarith
lemma dualWidth_ne_zero (α : Fin d) (i : ZMod (G.size α)) : G.dualWidth α i ≠ 0 :=
  (G.dualWidth_pos α i).ne'

/-- Staggered $\alpha$-velocity control volume $|\Omega_{I + h_\alpha}| = |\Gamma^\alpha_I| \,
|\Delta^\alpha_{I_\alpha + 1/2}|$. -/
def velVol (α : Fin d) (I : G.CellIdx) : ℝ := G.faceArea α I * G.dualWidth α (I α)
lemma velVol_def (α : Fin d) (I : G.CellIdx) :
    G.velVol α I = G.faceArea α I * G.dualWidth α (I α) := rfl
/-- Every staggered velocity control volume $|\Omega_{I + h_\alpha}|$ is strictly positive. -/
theorem velVol_pos (α : Fin d) (I : G.CellIdx) : 0 < G.velVol α I :=
  mul_pos (G.faceArea_pos α I) (G.dualWidth_pos α (I α))
lemma velVol_ne_zero (α : Fin d) (I : G.CellIdx) : G.velVol α I ≠ 0 := (G.velVol_pos α I).ne'

end GridGeometry

/-- Uniform staggered Cartesian grid with $n_\alpha > 0$ cells and constant cell width
$\Delta_\alpha > 0$ along each coordinate axis $\alpha$. -/
def uniform (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) : StaggeredGrid d where
  size := n
  size_pos := hn
  cellWidth α _ := Δ α
  cellWidth_pos α _ := hΔ α

@[simp, grind =] lemma uniform_size (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (α : Fin d) :
    (uniform d n hn Δ hΔ).size α = n α := rfl
@[simp, grind =] lemma uniform_cellWidth (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (α : Fin d)
    (i : ZMod ((uniform d n hn Δ hΔ).size α)) :
    (uniform d n hn Δ hΔ).cellWidth α i = Δ α := rfl
@[simp, grind =] lemma uniform_dualWidth (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (α : Fin d)
    (i : ZMod ((uniform d n hn Δ hΔ).size α)) :
    (uniform d n hn Δ hΔ).dualWidth α i = Δ α := by
  change (Δ α + Δ α) / 2 = Δ α; ring
@[simp, grind =] lemma uniform_cellVol (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (I : (uniform d n hn Δ hΔ).CellIdx) :
    (uniform d n hn Δ hΔ).cellVol I = ∏ α : Fin d, Δ α := by simp [cellVol]
@[simp, grind =] lemma uniform_faceArea (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (α : Fin d) (I : (uniform d n hn Δ hΔ).CellIdx) :
    (uniform d n hn Δ hΔ).faceArea α I = ∏ β ∈ Finset.univ.erase α, Δ β := by simp [faceArea]
@[simp, grind =] lemma uniform_velVol (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α) (α : Fin d) (I : (uniform d n hn Δ hΔ).CellIdx) :
    (uniform d n hn Δ hΔ).velVol α I = ∏ β : Fin d, Δ β := by
  calc
    (uniform d n hn Δ hΔ).velVol α I
      = (uniform d n hn Δ hΔ).faceArea α I * (uniform d n hn Δ hΔ).cellWidth α (I α) := by
        rw [velVol, uniform_dualWidth, uniform_cellWidth]
    _ = (uniform d n hn Δ hΔ).cellVol I := (uniform d n hn Δ hΔ).faceArea_mul_cellWidth α I
    _ = ∏ β : Fin d, Δ β := uniform_cellVol d n hn Δ hΔ I

end StaggeredGrid

/-- Uniform $n \times n$ staggered grid on the unit square $[0, 1]^2$ with cell width $1 / n$. -/
def unitUniformGrid2D (n : ℕ) (hn : 0 < n) : StaggeredGrid 2 :=
  StaggeredGrid.uniform 2 (fun _ ↦ n) (fun _ ↦ hn) (fun _ ↦ 1 / (n : ℝ)) (fun _ ↦ by positivity)

/-- Uniform $n \times n \times n$ staggered grid on the unit cube $[0, 1]^3$ with cell width
$1 / n$. -/
def unitUniformGrid3D (n : ℕ) (hn : 0 < n) : StaggeredGrid 3 :=
  StaggeredGrid.uniform 3 (fun _ ↦ n) (fun _ ↦ hn) (fun _ ↦ 1 / (n : ℝ)) (fun _ ↦ by positivity)

@[simp] lemma unitUniformGrid2D_totalCells (n : ℕ) (hn : 0 < n) :
    (unitUniformGrid2D n hn).totalCells = n * n := by
  rw [StaggeredGrid.totalCells_eq_prod, Fin.prod_univ_two]; rfl
@[simp] lemma unitUniformGrid3D_totalCells (n : ℕ) (hn : 0 < n) :
    (unitUniformGrid3D n hn).totalCells = n * n * n := by
  rw [StaggeredGrid.totalCells_eq_prod, Fin.prod_univ_three]; rfl

/-- Concrete non-uniform $2 \times 2$ staggered grid on $[0, 1]^2$ with alternating cell widths
$1 / 3$ and $2 / 3$ along each coordinate axis. -/
def nonuniformGrid2D : StaggeredGrid 2 where
  size _ := 2
  size_pos _ := by decide
  cellWidth _ i := if i = 0 then 1 / 3 else 2 / 3
  cellWidth_pos _ i := by by_cases hi : i = 0 <;> [simp [hi]; simp [hi]]

/-- The grid `nonuniformGrid2D` has strictly distinct cell widths along its first axis, witnessing
genuine non-uniformity. -/
theorem nonuniformGrid2D_cellWidth_ne :
    nonuniformGrid2D.cellWidth 0 0 ≠ nonuniformGrid2D.cellWidth 0 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (if (0 : ZMod 2) = 0 then (1 : ℝ) / 3 else 2 / 3) ≠
    (if (1 : ZMod 2) = 0 then (1 : ℝ) / 3 else 2 / 3)
  simp [h10]; norm_num

/-! ### Scaling operators, inner products, discrete divergence, and discrete gradient -/

namespace StaggeredGrid

section DiscreteCalculus

variable {d : ℕ} (G : StaggeredGrid d)

/-- Pressure control-volume diagonal scaling operator $\Omega_p : p \mapsto (|\Omega_I| p_I)_I$. -/
def omegaP : G.PressureField →ₗ[ℝ] G.PressureField where
  toFun p I := G.cellVol I * p I
  map_add' p q := by ext I; simp [mul_add]
  map_smul' c p := by ext I; simp [mul_left_comm]
@[simp, grind =] lemma omegaP_apply (p : G.PressureField) (I : G.CellIdx) :
    G.omegaP p I = G.cellVol I * p I := rfl

/-- Inverse pressure control-volume scaling operator
$\Omega_p^{-1} : p \mapsto (|\Omega_I|^{-1} p_I)_I$. -/
def omegaPInv : G.PressureField →ₗ[ℝ] G.PressureField where
  toFun p I := p I / G.cellVol I
  map_add' p q := by ext I; simp [add_div]
  map_smul' c p := by ext I; simp [mul_div_assoc]
@[simp, grind =] lemma omegaPInv_apply (p : G.PressureField) (I : G.CellIdx) :
    G.omegaPInv p I = p I / G.cellVol I := rfl
@[simp] lemma omegaP_comp_omegaPInv : G.omegaP.comp G.omegaPInv = LinearMap.id := by
  apply LinearMap.ext; intro p; ext I; simp [mul_div_cancel₀ _ (G.cellVol_ne_zero I)]
@[simp] lemma omegaPInv_comp_omegaP : G.omegaPInv.comp G.omegaP = LinearMap.id := by
  apply LinearMap.ext; intro p; ext I; simp [mul_div_cancel_left₀ _ (G.cellVol_ne_zero I)]
@[simp, grind =] lemma omegaP_omegaPInv (p : G.PressureField) :
    G.omegaP (G.omegaPInv p) = p := DFunLike.congr_fun G.omegaP_comp_omegaPInv p
@[simp, grind =] lemma omegaPInv_omegaP (p : G.PressureField) :
    G.omegaPInv (G.omegaP p) = p := DFunLike.congr_fun G.omegaPInv_comp_omegaP p

/-- Pressure control-volume scaling as a linear equivalence on pressure fields. -/
def omegaPEquiv : G.PressureField ≃ₗ[ℝ] G.PressureField :=
  LinearEquiv.ofLinearMap G.omegaP G.omegaPInv G.omegaP_comp_omegaPInv G.omegaPInv_comp_omegaP
@[simp, grind =] lemma omegaPEquiv_apply (p : G.PressureField) : G.omegaPEquiv p = G.omegaP p := rfl
@[simp, grind =] lemma omegaPEquiv_symm_apply (p : G.PressureField) :
    G.omegaPEquiv.symm p = G.omegaPInv p := rfl

/-- Velocity control-volume diagonal scaling operator
$\Omega_u : u \mapsto (|\Omega_{I + h_\alpha}| u^\alpha_I)_{\alpha, I}$. -/
def omegaU : G.VelocityField →ₗ[ℝ] G.VelocityField where
  toFun u α I := G.velVol α I * u α I
  map_add' u v := by ext α I; simp [mul_add]
  map_smul' c u := by ext α I; simp [mul_left_comm]
@[simp, grind =] lemma omegaU_apply (u : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    G.omegaU u α I = G.velVol α I * u α I := rfl

/-- Inverse velocity control-volume scaling operator
$\Omega_u^{-1} : u \mapsto (|\Omega_{I + h_\alpha}|^{-1} u^\alpha_I)_{\alpha, I}$. -/
def omegaUInv : G.VelocityField →ₗ[ℝ] G.VelocityField where
  toFun u α I := u α I / G.velVol α I
  map_add' u v := by ext α I; simp [add_div]
  map_smul' c u := by ext α I; simp [mul_div_assoc]
@[simp, grind =] lemma omegaUInv_apply (u : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    G.omegaUInv u α I = u α I / G.velVol α I := rfl
@[simp] lemma omegaU_comp_omegaUInv : G.omegaU.comp G.omegaUInv = LinearMap.id := by
  apply LinearMap.ext; intro u; ext α I; simp [mul_div_cancel₀ _ (G.velVol_ne_zero α I)]
@[simp] lemma omegaUInv_comp_omegaU : G.omegaUInv.comp G.omegaU = LinearMap.id := by
  apply LinearMap.ext; intro u; ext α I; simp [mul_div_cancel_left₀ _ (G.velVol_ne_zero α I)]
@[simp, grind =] lemma omegaU_omegaUInv (u : G.VelocityField) :
    G.omegaU (G.omegaUInv u) = u := DFunLike.congr_fun G.omegaU_comp_omegaUInv u
@[simp, grind =] lemma omegaUInv_omegaU (u : G.VelocityField) :
    G.omegaUInv (G.omegaU u) = u := DFunLike.congr_fun G.omegaUInv_comp_omegaU u

/-- Velocity control-volume scaling as a linear equivalence on staggered velocity fields. -/
def omegaUEquiv : G.VelocityField ≃ₗ[ℝ] G.VelocityField :=
  LinearEquiv.ofLinearMap G.omegaU G.omegaUInv G.omegaU_comp_omegaUInv G.omegaUInv_comp_omegaU
@[simp, grind =] lemma omegaUEquiv_apply (u : G.VelocityField) : G.omegaUEquiv u = G.omegaU u := rfl
@[simp, grind =] lemma omegaUEquiv_symm_apply (u : G.VelocityField) :
    G.omegaUEquiv.symm u = G.omegaUInv u := rfl

/-- Unweighted Euclidean dot product $\sum_I p_I q_I$ on pressure fields. -/
def pressureDot (p q : G.PressureField) : ℝ := ∑ I : G.CellIdx, p I * q I
lemma pressureDot_def (p q : G.PressureField) :
    G.pressureDot p q = ∑ I : G.CellIdx, p I * q I := rfl
lemma pressureDot_comm (p q : G.PressureField) : G.pressureDot p q = G.pressureDot q p := by
  simp only [pressureDot, mul_comm]

/-- Unweighted Euclidean dot product $\sum_{\alpha, I} u^\alpha_I v^\alpha_I$ on staggered velocity
fields. -/
def velDot (u v : G.VelocityField) : ℝ := ∑ α : Fin d, ∑ I : G.CellIdx, u α I * v α I
lemma velDot_def (u v : G.VelocityField) :
    G.velDot u v = ∑ α : Fin d, ∑ I : G.CellIdx, u α I * v α I := rfl
lemma velDot_comm (u v : G.VelocityField) : G.velDot u v = G.velDot v u := by
  simp only [velDot, mul_comm]

/-- Squared unweighted discrete $\ell^2$ norm $\|p\|^2 = \sum_I |p_I|^2$ of a pressure field. -/
def pressureL2NormSq (p : G.PressureField) : ℝ := ∑ I : G.CellIdx, p I ^ 2
lemma pressureL2NormSq_def (p : G.PressureField) :
    G.pressureL2NormSq p = ∑ I : G.CellIdx, p I ^ 2 := rfl
lemma pressureL2NormSq_eq_pressureDot (p : G.PressureField) :
    G.pressureL2NormSq p = G.pressureDot p p := by simp only [pressureL2NormSq, pressureDot, sq]
lemma pressureL2NormSq_nonneg (p : G.PressureField) : 0 ≤ G.pressureL2NormSq p :=
  Finset.sum_nonneg fun I _ ↦ sq_nonneg (p I)

/-- Squared unweighted discrete $\ell^2$ norm $\|u\|^2 = \sum_{\alpha, I} |u^\alpha_I|^2$ of a
velocity field. -/
def velL2NormSq (u : G.VelocityField) : ℝ := ∑ α : Fin d, ∑ I : G.CellIdx, u α I ^ 2
lemma velL2NormSq_def (u : G.VelocityField) :
    G.velL2NormSq u = ∑ α : Fin d, ∑ I : G.CellIdx, u α I ^ 2 := rfl
lemma velL2NormSq_eq_velDot (u : G.VelocityField) : G.velL2NormSq u = G.velDot u u := by
  simp only [velL2NormSq, velDot, sq]
lemma velL2NormSq_nonneg (u : G.VelocityField) : 0 ≤ G.velL2NormSq u :=
  Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun I _ ↦ sq_nonneg (u α I)
@[simp, grind =] lemma velL2NormSq_eq_zero_iff (u : G.VelocityField) :
    G.velL2NormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [velL2NormSq]⟩
  have hα := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    Finset.sum_nonneg fun I _ ↦ sq_nonneg (u α I)).mp h
  ext α I
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ sq_nonneg (u α J)).mp
    (hα α (Finset.mem_univ α)) I (Finset.mem_univ I))

/-- Unweighted discrete $\ell^2$ norm $\|u\| = \sqrt{\sum_{\alpha, I} |u^\alpha_I|^2}$ of a
velocity field. -/
def velL2Norm (u : G.VelocityField) : ℝ := Real.sqrt (G.velL2NormSq u)
lemma velL2Norm_def (u : G.VelocityField) : G.velL2Norm u = Real.sqrt (G.velL2NormSq u) := rfl
lemma velL2Norm_nonneg (u : G.VelocityField) : 0 ≤ G.velL2Norm u := Real.sqrt_nonneg _
@[simp, grind =] lemma velL2Norm_eq_zero_iff (u : G.VelocityField) :
    G.velL2Norm u = 0 ↔ u = 0 := by
  rw [velL2Norm, Real.sqrt_eq_zero (G.velL2NormSq_nonneg u), G.velL2NormSq_eq_zero_iff]

/-- Volume-weighted inner product $\langle p, q \rangle_{\Omega_p} = \sum_I |\Omega_I| p_I q_I$ on
pressure fields. -/
def pressureInner (p q : G.PressureField) : ℝ := ∑ I : G.CellIdx, G.cellVol I * p I * q I
lemma pressureInner_def (p q : G.PressureField) :
    G.pressureInner p q = ∑ I : G.CellIdx, G.cellVol I * p I * q I := rfl
lemma pressureInner_eq_pressureDot_omegaP (p q : G.PressureField) :
    G.pressureInner p q = G.pressureDot (G.omegaP p) q := rfl
lemma pressureInner_comm (p q : G.PressureField) :
    G.pressureInner p q = G.pressureInner q p := Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma pressureInner_zero_left (q : G.PressureField) :
    G.pressureInner 0 q = 0 := by simp [pressureInner]
@[simp, grind =] lemma pressureInner_zero_right (p : G.PressureField) :
    G.pressureInner p 0 = 0 := by simp [pressureInner]

/-- Volume-weighted inner product
$\langle u, v \rangle_\Omega = \sum_{\alpha, I} |\Omega_{I + h_\alpha}| u^\alpha_I v^\alpha_I$ on
staggered velocity fields. -/
def velInner (u v : G.VelocityField) : ℝ :=
  ∑ α : Fin d, ∑ I : G.CellIdx, G.velVol α I * u α I * v α I
lemma velInner_def (u v : G.VelocityField) :
    G.velInner u v = ∑ α : Fin d, ∑ I : G.CellIdx, G.velVol α I * u α I * v α I := rfl
lemma velInner_eq_velDot_omegaU (u v : G.VelocityField) :
    G.velInner u v = G.velDot (G.omegaU u) v := rfl
lemma velInner_comm (u v : G.VelocityField) : G.velInner u v = G.velInner v u :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma velInner_zero_left (v : G.VelocityField) :
    G.velInner 0 v = 0 := by simp [velInner]
@[simp, grind =] lemma velInner_zero_right (u : G.VelocityField) :
    G.velInner u 0 = 0 := by simp [velInner]
lemma velInner_add_left (u₁ u₂ v : G.VelocityField) :
    G.velInner (u₁ + u₂) v = G.velInner u₁ v + G.velInner u₂ v := by
  simp only [velInner, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
lemma velInner_add_right (u v₁ v₂ : G.VelocityField) :
    G.velInner u (v₁ + v₂) = G.velInner u v₁ + G.velInner u v₂ := by
  rw [G.velInner_comm, G.velInner_add_left, G.velInner_comm v₁ u, G.velInner_comm v₂ u]
lemma velInner_sub_right (u v₁ v₂ : G.VelocityField) :
    G.velInner u (v₁ - v₂) = G.velInner u v₁ - G.velInner u v₂ := by
  simp only [velInner, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared volume-weighted norm $\|u\|_\Omega^2 = \langle u, u \rangle_\Omega$ of a velocity
field. -/
def velOmegaNormSq (u : G.VelocityField) : ℝ := G.velInner u u
lemma velOmegaNormSq_def (u : G.VelocityField) : G.velOmegaNormSq u = G.velInner u u := rfl
lemma velOmegaNormSq_nonneg (u : G.VelocityField) : 0 ≤ G.velOmegaNormSq u := by
  rw [velOmegaNormSq, velInner]
  refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun I _ ↦ ?_
  have hv := (G.velVol_pos α I).le; nlinarith [sq_nonneg (u α I)]
@[simp, grind =] lemma velOmegaNormSq_eq_zero_iff (u : G.VelocityField) :
    G.velOmegaNormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [velOmegaNormSq]⟩
  rw [velOmegaNormSq, velInner] at h
  have hnonneg : ∀ (α : Fin d) (I : G.CellIdx), 0 ≤ G.velVol α I * u α I * u α I := by
    intro α I; have hv := (G.velVol_pos α I).le; nlinarith [sq_nonneg (u α I)]
  have hα := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    Finset.sum_nonneg fun I _ ↦ hnonneg α I).mp h
  ext α I
  have hI := (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ hnonneg α J).mp
    (hα α (Finset.mem_univ α)) I (Finset.mem_univ I)
  exact (mul_eq_zero.mp hI).elim
    (fun h1 ↦ (mul_eq_zero.mp h1).elim (fun h0 ↦ absurd h0 (G.velVol_ne_zero α I)) id) id

/-- Total discrete kinetic energy $E(u) = \frac{1}{2} \|u\|_\Omega^2 = \frac{1}{2} \langle u, u
\rangle_\Omega$. -/
def kineticEnergy (u : G.VelocityField) : ℝ := (1 / 2) * G.velInner u u
lemma kineticEnergy_def (u : G.VelocityField) :
    G.kineticEnergy u = (1 / 2) * G.velInner u u := rfl
lemma kineticEnergy_nonneg (u : G.VelocityField) : 0 ≤ G.kineticEnergy u :=
  mul_nonneg (by norm_num) (G.velOmegaNormSq_nonneg u)
@[simp, grind =] lemma kineticEnergy_eq_zero_iff (u : G.VelocityField) :
    G.kineticEnergy u = 0 ↔ u = 0 := by
  rw [kineticEnergy, ← velOmegaNormSq_def, mul_eq_zero]; simp

/-- Staggered finite-volume discrete divergence operator $D : \mathbb{R}^{d N} \to \mathbb{R}^N$,
mapping $u$ to $(D u)_I = \sum_{\alpha=1}^d (u^\alpha_I - u^\alpha_{I - 2 h_\alpha}) /
|\Delta^\alpha_{I_\alpha}|$. -/
def divOp : G.VelocityField →ₗ[ℝ] G.PressureField where
  toFun u I := ∑ α : Fin d, (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α)
  map_add' u v := by
    ext I; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c u := by
    ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma divOp_apply (u : G.VelocityField) (I : G.CellIdx) :
    G.divOp u I = ∑ α : Fin d, (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α) := rfl

/-- Volume-integrated discrete divergence $|\Omega_I| (D u)_I = \sum_{\alpha=1}^d |\Gamma^\alpha_I|
(u^\alpha_I - u^\alpha_{I - 2 h_\alpha})$ equals the net outward discrete mass flux across cell
$I$. -/
lemma cellVol_mul_divOp (u : G.VelocityField) (I : G.CellIdx) :
    G.cellVol I * G.divOp u I =
      ∑ α : Fin d, G.faceArea α I * (u α I - u α (G.shiftNeg α I)) := by
  rw [divOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← G.faceArea_mul_cellWidth α I]
  have hw : G.cellWidth α (I α) ≠ 0 := (G.cellWidth_pos α (I α)).ne'
  field_simp

/-- Staggered finite-volume discrete gradient operator $G : \mathbb{R}^N \to \mathbb{R}^{d N}$,
mapping $p$ to $(G p)^\alpha_I = (p_{I + 2 h_\alpha} - p_I) / |\Delta^\alpha_{I_\alpha + 1/2}|$. -/
def gradOp : G.PressureField →ₗ[ℝ] G.VelocityField where
  toFun p α I := (p (G.shiftPos α I) - p I) / G.dualWidth α (I α)
  map_add' p q := by ext α I; simp only [Pi.add_apply]; ring
  map_smul' c p := by ext α I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] lemma gradOp_apply (p : G.PressureField) (α : Fin d) (I : G.CellIdx) :
    G.gradOp p α I = (p (G.shiftPos α I) - p I) / G.dualWidth α (I α) := rfl
@[simp] lemma gradOp_const (c : ℝ) : G.gradOp (fun _ ↦ c) = 0 := by ext α I; simp

/-- Unweighted matrix transpose $D^\mathsf{T} : \mathbb{R}^N \to \mathbb{R}^{d N}$ of the discrete
divergence operator $D$ with respect to the unweighted Euclidean dot products. -/
def divTranspose : G.PressureField →ₗ[ℝ] G.VelocityField where
  toFun q α I := q I / G.cellWidth α (I α) - q (G.shiftPos α I) / G.cellWidth α (I α + 1)
  map_add' p q := by ext α I; simp only [Pi.add_apply]; ring
  map_smul' c q := by ext α I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] lemma divTranspose_apply (q : G.PressureField) (α : Fin d) (I : G.CellIdx) :
    G.divTranspose q α I =
      q I / G.cellWidth α (I α) - q (G.shiftPos α I) / G.cellWidth α (I α + 1) := rfl

/-- Exact unweighted transpose duality $\langle u, D^\mathsf{T} q \rangle = \langle D u, q \rangle$
between `divOp` and `divTranspose`. -/
theorem velDot_divTranspose (u : G.VelocityField) (q : G.PressureField) :
    G.velDot u (G.divTranspose q) = G.pressureDot (G.divOp u) q := by
  classical
  simp only [velDot, pressureDot, divTranspose_apply, divOp_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsplit₁ : (∑ I : G.CellIdx,
      u α I * (q I / G.cellWidth α (I α) - q (G.shiftPos α I) / G.cellWidth α (I α + 1))) =
      (∑ I : G.CellIdx, u α I * (q I / G.cellWidth α (I α))) -
        ∑ I : G.CellIdx, u α I * (q (G.shiftPos α I) / G.cellWidth α (I α + 1)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit₂ : (∑ I : G.CellIdx, (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α) * q I) =
      (∑ I : G.CellIdx, u α I * (q I / G.cellWidth α (I α))) -
        ∑ I : G.CellIdx, u α (G.shiftNeg α I) * (q I / G.cellWidth α (I α)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit₁, hsplit₂]; congr 1
  rw [← G.sum_shiftPos α (fun I ↦ u α (G.shiftNeg α I) * (q I / G.cellWidth α (I α)))]
  exact Finset.sum_congr rfl fun I _ ↦ by simp

/-- Exact operator factorization $G = -\Omega_u^{-1} D^\mathsf{T} \Omega_p$ expressing the
staggered pressure gradient as the negative volume-weighted adjoint of the discrete divergence. -/
theorem gradOp_eq_neg_omegaUInv_divTranspose_omegaP :
    G.gradOp = -G.omegaUInv.comp (G.divTranspose.comp G.omegaP) := by
  apply LinearMap.ext; intro p; ext α I
  simp only [gradOp_apply, LinearMap.neg_apply, LinearMap.comp_apply, Pi.neg_apply,
    omegaUInv_apply, divTranspose_apply, omegaP_apply]
  have hvol₁ : G.cellVol I = G.faceArea α I * G.cellWidth α (I α) :=
    (G.faceArea_mul_cellWidth α I).symm
  have hvol₂ : G.cellVol (G.shiftPos α I) = G.faceArea α I * G.cellWidth α (I α + 1) := by
    simpa using (G.faceArea_mul_cellWidth α (G.shiftPos α I)).symm
  rw [hvol₁, hvol₂, velVol]
  have hw₁ : G.cellWidth α (I α) ≠ 0 := (G.cellWidth_pos α (I α)).ne'
  have hw₂ : G.cellWidth α (I α + 1) ≠ 0 := (G.cellWidth_pos α (I α + 1)).ne'
  have hf := G.faceArea_ne_zero α I; have hd := G.dualWidth_ne_zero α (I α)
  field_simp; ring

/-- Discrete integration by parts (skew-adjointness of gradient and divergence) on any periodic
staggered Cartesian grid: $\langle u, G p \rangle_\Omega = -\langle D u, p \rangle_{\Omega_p}$. -/
theorem velInner_gradOp_eq_neg_pressureInner_divOp (u : G.VelocityField) (p : G.PressureField) :
    G.velInner u (G.gradOp p) = -G.pressureInner (G.divOp u) p := by
  rw [G.gradOp_eq_neg_omegaUInv_divTranspose_omegaP]
  calc
    G.velInner u ((-G.omegaUInv.comp (G.divTranspose.comp G.omegaP)) p)
      = -G.velDot u (G.divTranspose (G.omegaP p)) := by
        simp only [velInner, LinearMap.neg_apply, LinearMap.comp_apply, Pi.neg_apply,
          omegaUInv_apply, velDot, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
        have hv := G.velVol_ne_zero α I; field_simp
    _ = -G.pressureDot (G.divOp u) (G.omegaP p) := by rw [G.velDot_divTranspose]
    _ = -G.pressureInner (G.divOp u) p := by
        congr 1; simp only [pressureDot, omegaP_apply, pressureInner]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Total volume-weighted discrete divergence vanishes identically on a periodic staggered grid:
$\sum_I (\Omega_p D u)_I = 0$. -/
theorem sum_omegaP_divOp (u : G.VelocityField) :
    (∑ I : G.CellIdx, G.omegaP (G.divOp u) I) = 0 := by
  have h : (∑ I : G.CellIdx, G.omegaP (G.divOp u) I) =
      G.pressureInner (G.divOp u) (fun _ ↦ 1) := by simp [pressureInner]
  rw [h, ← neg_eq_zero, ← G.velInner_gradOp_eq_neg_pressureInner_divOp, G.gradOp_const,
    G.velInner_zero_right]

/-- On any periodic staggered Cartesian grid, the kernel of the discrete gradient operator `gradOp`
consists precisely of the spatially constant pressure fields. -/
theorem gradOp_eq_zero_iff (p : G.PressureField) :
    G.gradOp p = 0 ↔ ∃ c : ℝ, p = fun _ ↦ c := by
  classical
  refine ⟨fun hgrad ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ G.gradOp_const c⟩
  have hstep : ∀ (α : Fin d) (I : G.CellIdx), p (G.shiftPos α I) = p I := fun α I ↦ by
    have h0 : G.gradOp p α I = 0 := by rw [hgrad]; rfl
    rw [gradOp_apply, div_eq_zero_iff] at h0
    exact h0.elim sub_eq_zero.mp fun hd ↦ absurd hd (G.dualWidth_ne_zero α (I α))
  have hnat : ∀ (α : Fin d) (n : ℕ) (I : G.CellIdx),
      p (Function.update I α (I α + (n : ZMod (G.size α)))) = p I := by
    intro α n; induction n with
    | zero => intro I; simp
    | succ n ih =>
      intro I
      have hupd : Function.update I α (I α + ((n + 1 : ℕ) : ZMod (G.size α))) =
          G.shiftPos α (Function.update I α (I α + (n : ZMod (G.size α)))) := by
        ext β; by_cases hβ : β = α
        · subst hβ; simp [shiftPos, shift, Nat.cast_add, add_assoc]
        · simp [shiftPos, shift, hβ]
      rw [hupd, hstep, ih]
  have hcoord : ∀ (α : Fin d) (I : G.CellIdx) (z : ZMod (G.size α)),
      p (Function.update I α z) = p I := fun α I z ↦ by
    let w : ZMod (G.size α) := z - I α
    have hw : I α + ((w.val : ℕ) : ZMod (G.size α)) = z := by
      rw [ZMod.natCast_zmod_val]; exact add_sub_cancel (I α) z
    rw [← hw]; exact hnat α w.val I
  have hfinset : ∀ (s : Finset (Fin d)) (I J : G.CellIdx),
      (∀ β ∉ s, I β = J β) → p I = p J := by
    intro s; induction s using Finset.induction_on with
    | empty => intro I J hIJ; congr 1; ext β; exact hIJ β (Finset.notMem_empty β)
    | insert α s _ ih =>
      intro I J hIJ; rw [← hcoord α I (J α)]
      refine ih (Function.update I α (J α)) J fun β hβs ↦ ?_
      by_cases hβα : β = α
      · subst hβα; simp
      · rw [Function.update_of_ne hβα]; exact hIJ β (by simp [hβα, hβs])
  exact ⟨p 0, funext fun I ↦ hfinset Finset.univ I 0 fun β hβ ↦ absurd (Finset.mem_univ β) hβ⟩

end DiscreteCalculus

/-! ### Discrete diffusion, symmetry-preserving convection, and kinetic energy evolution -/

section DiffusionConvectionEnergy

variable {d : ℕ} (G : StaggeredGrid d)

/-- Directional discrete second-difference operator $(\delta_\beta \delta_\beta u^\alpha)_I$ at the
staggered $\alpha$-face center $I + h_\alpha$. -/
def diffAxis (β α : Fin d) (u : G.VelocityField) (I : G.CellIdx) : ℝ :=
  if β = α then
    ((u α (G.shiftPos α I) - u α I) / G.cellWidth α (I α + 1) -
      (u α I - u α (G.shiftNeg α I)) / G.cellWidth α (I α)) / G.dualWidth α (I α)
  else
    ((u α (G.shiftPos β I) - u α I) / G.dualWidth β (I β) -
      (u α I - u α (G.shiftNeg β I)) / G.dualWidth β (I β - 1)) / G.cellWidth β (I β)

/-- Staggered finite-volume discrete diffusion operator
$D_2(\nu) u = \nu \sum_{\beta=1}^d \delta_\beta \delta_\beta u$. -/
def diffOp (ν : ℝ) : G.VelocityField →ₗ[ℝ] G.VelocityField where
  toFun u α I := ν * ∑ β : Fin d, G.diffAxis β α u I
  map_add' u v := by
    ext α I
    change ν * ∑ β : Fin d, G.diffAxis β α (u + v) I =
      ν * ∑ β : Fin d, G.diffAxis β α u I + ν * ∑ β : Fin d, G.diffAxis β α v I
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (ν * ·) (Finset.sum_congr rfl fun β _ ↦ ?_)
    simp only [diffAxis, Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext α I
    change ν * ∑ β : Fin d, G.diffAxis β α (c • u) I = c * (ν * ∑ β : Fin d, G.diffAxis β α u I)
    rw [mul_left_comm c ν]
    refine congrArg (ν * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [diffAxis, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] lemma diffOp_apply (ν : ℝ) (u : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    G.diffOp ν u α I = ν * ∑ β : Fin d, G.diffAxis β α u I := rfl

private def diffConductance (β α : Fin d) (I : G.CellIdx) : ℝ :=
  if β = α then G.faceArea α I / G.cellWidth α (I α + 1)
  else (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) *
    G.dualWidth α (I α) / G.dualWidth β (I β)

private lemma diffConductance_nonneg (β α : Fin d) (I : G.CellIdx) :
    0 ≤ G.diffConductance β α I := by
  rw [diffConductance]; split_ifs
  · exact div_nonneg (G.faceArea_pos α I).le (G.cellWidth_pos α (I α + 1)).le
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun γ _ ↦ (G.cellWidth_pos γ (I γ)).le)
      (G.dualWidth_pos α (I α)).le) (G.dualWidth_pos β (I β)).le

private lemma sum_velVol_mul_diffAxis (β α : Fin d) (u v : G.VelocityField) :
    (∑ I : G.CellIdx, G.velVol α I * u α I * G.diffAxis β α v I) =
      -∑ I : G.CellIdx, G.diffConductance β α I *
        (u α (G.shiftPos β I) - u α I) * (v α (G.shiftPos β I) - v α I) := by
  classical
  by_cases hβα : β = α
  · subst hβα
    have hterm : ∀ I : G.CellIdx, G.velVol β I * u β I * G.diffAxis β β v I =
        G.faceArea β I * u β I * ((v β (G.shiftPos β I) - v β I) / G.cellWidth β (I β + 1)) -
          G.faceArea β I * u β I * ((v β I - v β (G.shiftNeg β I)) / G.cellWidth β (I β)) := by
      intro I; simp only [velVol, diffAxis, ite_true]
      have hd := G.dualWidth_ne_zero β (I β); field_simp
    have hcond : ∀ I : G.CellIdx, G.diffConductance β β I = G.faceArea β I / G.cellWidth β (I β + 1)
      := fun I ↦ by simp [diffConductance]
    simp_rw [hterm, Finset.sum_sub_distrib, hcond]
    rw [← G.sum_shiftPos β (fun I ↦
      G.faceArea β I * u β I * ((v β I - v β (G.shiftNeg β I)) / G.cellWidth β (I β)))]
    simp only [faceArea_shiftPos_same, shiftNeg_shiftPos, shiftPos_apply_self]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · let W : G.CellIdx → ℝ := fun I ↦
      (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) * G.dualWidth α (I α)
    have hW_shift : ∀ I : G.CellIdx, W (G.shiftPos β I) = W I := fun I ↦
      congrArg₂ (· * ·) (Finset.prod_congr rfl fun γ hγ ↦ by
        rw [G.shiftPos_apply_of_ne (Finset.ne_of_mem_erase hγ)])
        (by rw [G.shiftPos_apply_of_ne (Ne.symm hβα)])
    have hvel : ∀ I : G.CellIdx, G.velVol α I = W I * G.cellWidth β (I β) := fun I ↦ by
      have hmem : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩
      have hfa : G.faceArea α I =
          (∏ γ ∈ (Finset.univ.erase α).erase β, G.cellWidth γ (I γ)) * G.cellWidth β (I β) := by
        simpa [faceArea, mul_comm] using
          (Finset.mul_prod_erase (Finset.univ.erase α) (fun γ ↦ G.cellWidth γ (I γ)) hmem).symm
      rw [velVol, hfa]; ring
    have hterm : ∀ I : G.CellIdx, G.velVol α I * u α I * G.diffAxis β α v I =
        W I * u α I * ((v α (G.shiftPos β I) - v α I) / G.dualWidth β (I β)) -
          W I * u α I * ((v α I - v α (G.shiftNeg β I)) / G.dualWidth β (I β - 1)) := by
      intro I; rw [hvel I]; simp only [diffAxis, hβα, ite_false]
      have hw := (G.cellWidth_pos β (I β)).ne'; field_simp
    have hcond : ∀ I : G.CellIdx, G.diffConductance β α I = W I / G.dualWidth β (I β) :=
      fun I ↦ by simp [diffConductance, hβα, W]
    simp_rw [hterm, Finset.sum_sub_distrib, hcond]
    rw [← G.sum_shiftPos β (fun I ↦
      W I * u α I * ((v α I - v α (G.shiftNeg β I)) / G.dualWidth β (I β - 1)))]
    simp only [hW_shift, shiftNeg_shiftPos, shiftPos_apply_self, add_sub_cancel_right]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma velInner_diffOp_eq_dirichlet (ν : ℝ) (u v : G.VelocityField) :
    G.velInner u (G.diffOp ν v) = ∑ α : Fin d, ν * ∑ β : Fin d,
      -∑ I : G.CellIdx, G.diffConductance β α I *
        (u α (G.shiftPos β I) - u α I) * (v α (G.shiftPos β I) - v α I) := by
  simp only [velInner, diffOp_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : (∑ I : G.CellIdx, G.velVol α I * u α I * (ν * ∑ β : Fin d, G.diffAxis β α v I)) =
      ν * ∑ β : Fin d, ∑ I : G.CellIdx, G.velVol α I * u α I * G.diffAxis β α v I := by
    calc
      (∑ I : G.CellIdx, G.velVol α I * u α I * (ν * ∑ β : Fin d, G.diffAxis β α v I))
        = ∑ I : G.CellIdx, ∑ β : Fin d, ν * (G.velVol α I * u α I * G.diffAxis β α v I) :=
          Finset.sum_congr rfl fun I _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ β : Fin d, ∑ I : G.CellIdx, ν * (G.velVol α I * u α I * G.diffAxis β α v I) :=
          Finset.sum_comm
      _ = ν * ∑ β : Fin d, ∑ I : G.CellIdx, G.velVol α I * u α I * G.diffAxis β α v I := by
          simp_rw [← Finset.mul_sum]
  rw [h1]; exact congrArg (ν * ·) (Finset.sum_congr rfl fun β _ ↦ G.sum_velVol_mul_diffAxis β α u v)

/-- The discrete diffusion operator $D_2(\nu)$ is self-adjoint with respect to the volume-weighted
velocity inner product $\langle \cdot, \cdot \rangle_\Omega$ on any periodic staggered grid. -/
theorem velInner_diffOp_symm (ν : ℝ) (u v : G.VelocityField) :
    G.velInner u (G.diffOp ν v) = G.velInner (G.diffOp ν u) v := by
  rw [G.velInner_diffOp_eq_dirichlet ν u v, G.velInner_comm (G.diffOp ν u) v,
    G.velInner_diffOp_eq_dirichlet ν v u]
  refine Finset.sum_congr rfl fun α _ ↦ congrArg (ν * ·) (Finset.sum_congr rfl fun β _ ↦ ?_)
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For non-negative viscosity $\nu \ge 0$, the discrete diffusion operator is dissipative
(negative semi-definite) in the volume-weighted inner product: $\langle u, D_2(\nu) u
\rangle_\Omega \le 0$. -/
theorem velInner_diffOp_nonpos {ν : ℝ} (hν : 0 ≤ ν) (u : G.VelocityField) :
    G.velInner u (G.diffOp ν u) ≤ 0 := by
  rw [G.velInner_diffOp_eq_dirichlet]
  refine Finset.sum_nonpos fun α _ ↦ mul_nonpos_of_nonneg_of_nonpos hν
    (Finset.sum_nonpos fun β _ ↦ ?_)
  rw [neg_nonpos]
  refine Finset.sum_nonneg fun I _ ↦ ?_
  have hc := G.diffConductance_nonneg β α I
  nlinarith [sq_nonneg (u α (G.shiftPos β I) - u α I)]

/-- Interpolated convective mass flux
$M(u, \alpha, \beta, I) = \frac{1}{2}(|\Gamma^\beta_I| u^\beta_I +
|\Gamma^\beta_{I + 2 h_\alpha}| u^\beta_{I + 2 h_\alpha})$ across the positive $\beta$-face of the
staggered $\alpha$-velocity control volume $I + h_\alpha$. -/
def convMassFlux (u : G.VelocityField) (α β : Fin d) (I : G.CellIdx) : ℝ :=
  (G.faceArea β I * u β I + G.faceArea β (G.shiftPos α I) * u β (G.shiftPos α I)) / 2

lemma convMassFlux_def (u : G.VelocityField) (α β : Fin d) (I : G.CellIdx) :
    G.convMassFlux u α β I =
      (G.faceArea β I * u β I + G.faceArea β (G.shiftPos α I) * u β (G.shiftPos α I)) / 2 := rfl

/-- Symmetry-preserving staggered discrete convective operator $C(u, w)$ discretizing
$-\nabla \cdot (w u^\mathsf{T})$ with face-flux interpolation and central velocity averaging. -/
def convOp (u w : G.VelocityField) : G.VelocityField :=
  fun α I ↦
    -(∑ β : Fin d,
      (G.convMassFlux u α β I * ((w α I + w α (G.shiftPos β I)) / 2) -
        G.convMassFlux u α β (G.shiftNeg β I) * ((w α (G.shiftNeg β I) + w α I) / 2))) /
      G.velVol α I

@[simp, grind =] lemma convOp_apply (u w : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    G.convOp u w α I =
      -(∑ β : Fin d,
        (G.convMassFlux u α β I * ((w α I + w α (G.shiftPos β I)) / 2) -
          G.convMassFlux u α β (G.shiftNeg β I) * ((w α (G.shiftNeg β I) + w α I) / 2))) /
        G.velVol α I := rfl

/-- The net convective mass flux out of the staggered $\alpha$-velocity control volume
$I + h_\alpha$ equals the arithmetic average of the volume-integrated discrete divergences in the
two adjacent pressure cells $I$ and $I + 2 h_\alpha$. -/
lemma sum_convMassFlux_sub (u : G.VelocityField) (α : Fin d) (I : G.CellIdx) :
    (∑ β : Fin d, (G.convMassFlux u α β I - G.convMassFlux u α β (G.shiftNeg β I))) =
      (G.cellVol I * G.divOp u I +
        G.cellVol (G.shiftPos α I) * G.divOp u (G.shiftPos α I)) / 2 := by
  have hterm : ∀ β : Fin d,
      G.convMassFlux u α β I - G.convMassFlux u α β (G.shiftNeg β I) =
        (G.faceArea β I * (u β I - u β (G.shiftNeg β I)) +
          G.faceArea β (G.shiftPos α I) *
            (u β (G.shiftPos α I) - u β (G.shiftNeg β (G.shiftPos α I)))) / 2 := fun β ↦ by
    simp only [convMassFlux, G.shiftPos_shiftNeg_comm α β I, faceArea_shiftNeg_same]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← G.cellVol_mul_divOp]

private lemma convPairStep (M Mm v vp vm w wp wm : ℝ) :
    -(v * (M * ((w + wp) / 2) - Mm * ((wm + w) / 2))) +
      -(w * (M * ((v + vp) / 2) - Mm * ((vm + v) / 2))) =
      -((M - Mm) * (v * w) + (M * (v * wp + w * vp) / 2 - Mm * (v * wm + w * vm) / 2)) := by
  ring

/-- Exact discrete convective energy-balance identity on an arbitrary periodic staggered grid:
$\langle v, C(u, w) \rangle_\Omega + \langle w, C(u, v) \rangle_\Omega$ equals minus the cellwise
average of the discrete divergence of $u$ weighted by $v^\alpha_I w^\alpha_I$. -/
theorem velInner_convOp_add_eq (u v w : G.VelocityField) :
    G.velInner v (G.convOp u w) + G.velInner w (G.convOp u v) =
      -∑ α : Fin d, ∑ I : G.CellIdx,
        v α I * w α I *
          ((G.cellVol I * G.divOp u I +
            G.cellVol (G.shiftPos α I) * G.divOp u (G.shiftPos α I)) / 2) := by
  classical
  have cancel_vol : ∀ (x y : G.VelocityField) (α : Fin d) (I : G.CellIdx),
      G.velVol α I * x α I * G.convOp u y α I =
        ∑ β : Fin d, -(x α I *
          (G.convMassFlux u α β I * ((y α I + y α (G.shiftPos β I)) / 2) -
            G.convMassFlux u α β (G.shiftNeg β I) * ((y α (G.shiftNeg β I) + y α I) / 2))) := by
    intro x y α I
    have hv := G.velVol_ne_zero α I
    have hdiv_eq : G.velVol α I * x α I * G.convOp u y α I =
        -(x α I * ∑ β : Fin d,
          (G.convMassFlux u α β I * ((y α I + y α (G.shiftPos β I)) / 2) -
            G.convMassFlux u α β (G.shiftNeg β I) * ((y α (G.shiftNeg β I) + y α I) / 2))) := by
      rw [convOp_apply]; field_simp
    rw [hdiv_eq, Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [velInner, cancel_vol, ← Finset.sum_add_distrib, convPairStep]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hoff : ∀ β : Fin d,
      (∑ I : G.CellIdx,
        (G.convMassFlux u α β I *
            (v α I * w α (G.shiftPos β I) + w α I * v α (G.shiftPos β I)) / 2 -
          G.convMassFlux u α β (G.shiftNeg β I) *
            (v α I * w α (G.shiftNeg β I) + w α I * v α (G.shiftNeg β I)) / 2)) = 0 := by
    intro β; rw [Finset.sum_sub_distrib, sub_eq_zero]
    rw [← G.sum_shiftPos β (fun I ↦
      G.convMassFlux u α β (G.shiftNeg β I) *
        (v α I * w α (G.shiftNeg β I) + w α I * v α (G.shiftNeg β I)) / 2)]
    exact Finset.sum_congr rfl fun I _ ↦ by simp only [shiftNeg_shiftPos]; ring
  have hβsum : ∀ β : Fin d,
      (∑ I : G.CellIdx,
        ((G.convMassFlux u α β I - G.convMassFlux u α β (G.shiftNeg β I)) * (v α I * w α I) +
          (G.convMassFlux u α β I *
              (v α I * w α (G.shiftPos β I) + w α I * v α (G.shiftPos β I)) / 2 -
            G.convMassFlux u α β (G.shiftNeg β I) *
              (v α I * w α (G.shiftNeg β I) + w α I * v α (G.shiftNeg β I)) / 2))) =
      ∑ I : G.CellIdx,
        (G.convMassFlux u α β I - G.convMassFlux u α β (G.shiftNeg β I)) * (v α I * w α I) :=
    fun β ↦ by rw [Finset.sum_add_distrib, hoff β, add_zero]
  simp_rw [hβsum]
  rw [Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_mul, G.sum_convMassFlux_sub]; ring

/-- Skew-symmetry of the discrete convective operator: whenever the advecting velocity field $u$ is
discretely divergence-free ($D u = 0$), $w \mapsto C(u, w)$ is skew-adjoint with respect to
$\langle \cdot, \cdot \rangle_\Omega$. -/
theorem velInner_convOp_skew {u : G.VelocityField} (hdiv : G.divOp u = 0)
    (v w : G.VelocityField) :
    G.velInner v (G.convOp u w) + G.velInner w (G.convOp u v) = 0 := by
  rw [G.velInner_convOp_add_eq, hdiv]; simp

/-- Exact discrete convective kinetic-energy conservation: for any discretely divergence-free
velocity field $u$ ($D u = 0$), $\langle u, C(u, u) \rangle_\Omega = 0$. -/
theorem velInner_convOp_self {u : G.VelocityField} (hdiv : G.divOp u = 0) :
    G.velInner u (G.convOp u u) = 0 := by
  have h := G.velInner_convOp_skew hdiv u u; linarith

/-- Full discrete momentum right-hand side $F(u) = C(u, u) + D_2(\nu) u + f$ combining convective,
diffusive, and constant-in-time body-force contributions. -/
def momentumRhs (ν : ℝ) (f u : G.VelocityField) : G.VelocityField :=
  G.convOp u u + G.diffOp ν u + f

lemma momentumRhs_def (ν : ℝ) (f u : G.VelocityField) :
    G.momentumRhs ν f u = G.convOp u u + G.diffOp ν u + f := rfl
@[simp, grind =] lemma momentumRhs_apply (ν : ℝ) (f u : G.VelocityField)
    (α : Fin d) (I : G.CellIdx) :
    G.momentumRhs ν f u α I = G.convOp u u α I + G.diffOp ν u α I + f α I := rfl

/-- Exact kinetic energy evolution law for unforced ($f = 0$) incompressible semi-discrete
Navier–Stokes flow: if $\frac{\mathrm{d}u}{\mathrm{d}t}(t) = F(u(t)) - G p$ and $D u(t) = 0$, then
$\frac{\mathrm{d}E}{\mathrm{d}t}(t) = \langle u(t), D_2(\nu) u(t) \rangle_\Omega$, with both the
convective and pressure-gradient power contributions cancelling identically. -/
theorem hasDerivAt_kineticEnergy_of_unforced
    {ν : ℝ} {u : ℝ → G.VelocityField} {p : G.PressureField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) ((G.momentumRhs ν 0 (u t) - G.gradOp p) α I) t)
    (hdiv : G.divOp (u t) = 0) :
    HasDerivAt (fun s ↦ G.kineticEnergy (u s)) (G.velInner (u t) (G.diffOp ν (u t))) t := by
  let rhs := G.momentumRhs ν 0 (u t) - G.gradOp p
  have hterm : ∀ (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ G.velVol α I * u s α I * u s α I)
        (2 * (G.velVol α I * u t α I * rhs α I)) t := fun α I ↦ by
    convert ((hderiv α I).fun_mul (hderiv α I)).const_mul (G.velVol α I) using 1
    · ext s; ring
    · ring
  have hke := (by simpa only [velInner] using
    HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun I _ ↦ hterm α I :
    HasDerivAt (fun s ↦ G.velInner (u s) (u s)) _ t).const_mul (1 / 2)
  have hrhs_val :
      ((1 / 2) * ∑ α : Fin d, ∑ I : G.CellIdx, 2 * (G.velVol α I * u t α I * rhs α I)) =
        G.velInner (u t) (G.diffOp ν (u t)) := by
    have hhalf : ((1 / 2) * ∑ α : Fin d, ∑ I : G.CellIdx, 2 * (G.velVol α I * u t α I * rhs α I)) =
        G.velInner (u t) rhs := by simp only [velInner, ← Finset.mul_sum]; ring
    rw [hhalf]
    change G.velInner (u t) (G.convOp (u t) (u t) + G.diffOp ν (u t) + 0 - G.gradOp p) = _
    rw [add_zero, G.velInner_sub_right, G.velInner_add_right, G.velInner_convOp_self hdiv,
      G.velInner_gradOp_eq_neg_pressureInner_divOp, hdiv, G.pressureInner_zero_left]
    ring
  rwa [hrhs_val] at hke

/-- For non-negative viscosity $\nu \ge 0$, the total discrete kinetic energy of an unforced
divergence-free semi-discrete flow is non-increasing
($\frac{\mathrm{d}E}{\mathrm{d}t}(t) \le 0$). -/
theorem deriv_kineticEnergy_nonpos_of_unforced
    {ν : ℝ} (hν : 0 ≤ ν) {u : ℝ → G.VelocityField} {p : G.PressureField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) ((G.momentumRhs ν 0 (u t) - G.gradOp p) α I) t)
    (hdiv : G.divOp (u t) = 0) :
    deriv (fun s ↦ G.kineticEnergy (u s)) t ≤ 0 := by
  rw [(G.hasDerivAt_kineticEnergy_of_unforced hderiv hdiv).deriv]
  exact G.velInner_diffOp_nonpos hν (u t)

end DiffusionConvectionEnergy

/-- On a uniform staggered Cartesian grid with cell widths $\Delta_\beta > 0$, the convective
operator `convOp` simplifies to the standard unweighted central-difference divergence form. -/
theorem uniform_convOp_apply (d : ℕ) (n : Fin d → ℕ) (hn : ∀ α, 0 < n α)
    (Δ : Fin d → ℝ) (hΔ : ∀ α, 0 < Δ α)
    (u w : (uniform d n hn Δ hΔ).VelocityField)
    (α : Fin d) (I : (uniform d n hn Δ hΔ).CellIdx) :
    let G := uniform d n hn Δ hΔ
    (G.convOp u w) α I =
      -∑ β : Fin d,
        (((w α I + w α (G.shiftPos β I)) / 2) * ((u β I + u β (G.shiftPos α I)) / 2) -
          ((w α (G.shiftNeg β I) + w α I) / 2) *
            ((u β (G.shiftNeg β I) + u β (G.shiftPos α (G.shiftNeg β I))) / 2)) / Δ β := by
  intro G
  have hfa : ∀ (β : Fin d) (J : G.CellIdx), G.faceArea β J = (∏ γ : Fin d, Δ γ) / Δ β :=
    fun β J ↦ eq_div_of_mul_eq (hΔ β).ne' (by simpa [G] using G.faceArea_mul_cellWidth β J)
  have hflux : ∀ (β : Fin d) (J : G.CellIdx), G.convMassFlux u α β J =
      ((∏ γ : Fin d, Δ γ) / Δ β) * ((u β J + u β (G.shiftPos α J)) / 2) := fun β J ↦ by
    rw [convMassFlux, hfa β J, hfa β (G.shiftPos α J)]; ring
  rw [convOp_apply, show G.velVol α I = ∏ γ : Fin d, Δ γ from uniform_velVol d n hn Δ hΔ α I,
    neg_div, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hflux β I, hflux β (G.shiftNeg β I)]
  have hΔβ : Δ β ≠ 0 := (hΔ β).ne'
  have hvol_ne : (∏ γ : Fin d, Δ γ) ≠ 0 := (Finset.prod_pos fun γ _ ↦ hΔ γ).ne'
  field_simp

end StaggeredGrid

/-- Hypothesis-sharpness witness on a $3 \times 3$ uniform staggered grid: when the divergence-free
hypothesis $D u = 0$ is omitted, convective energy conservation
$\langle u, C(u, u) \rangle_\Omega = 0$ can fail. -/
theorem exists_velInner_convOp_self_ne_zero :
    ∃ (G : StaggeredGrid 2) (u : G.VelocityField), G.velInner u (G.convOp u u) ≠ 0 := by
  let G : StaggeredGrid 2 :=
    { size := fun _ ↦ 3, size_pos := fun _ ↦ by decide
      cellWidth := fun _ _ ↦ 1, cellWidth_pos := fun _ _ ↦ zero_lt_one }
  let val1 : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
  let u : G.VelocityField := fun α I ↦ if α = 0 then val1 (I 0) else 0
  refine ⟨G, u, ?_⟩
  have hcell : ∀ I : G.CellIdx, G.cellVol I = 1 := fun I ↦ by simp [G, StaggeredGrid.cellVol]
  have hdiv : ∀ I : G.CellIdx, G.divOp u I = val1 (I 0) - val1 (I 0 - 1) := fun I ↦ by
    rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two]
    have hw : ∀ (α : Fin 2) (i : ZMod 3), G.cellWidth α i = 1 := fun _ _ ↦ rfl
    have hu1a : u 1 I = 0 := by simp [u]
    have hu1b : u 1 (G.shiftNeg 1 I) = 0 := by simp [u]
    have hu0a : u 0 I = val1 (I 0) := by simp [u]
    have hu0b : u 0 (G.shiftNeg 0 I) = val1 (I 0 - 1) :=
      congrArg val1 (G.shiftNeg_apply_self 0 I)
    simp only [hw, div_one, hu1a, hu1b, hu0a, hu0b]; ring
  have hdouble : G.velInner u (G.convOp u u) + G.velInner u (G.convOp u u) ≠ 0 := by
    rw [G.velInner_convOp_add_eq]
    have hterm : ∀ (α : Fin 2) (I : G.CellIdx),
        G.cellVol I * G.divOp u I + G.cellVol (G.shiftPos α I) * G.divOp u (G.shiftPos α I) =
          (val1 (I 0) - val1 (I 0 - 1)) +
            (val1 (G.shiftPos α I 0) - val1 (G.shiftPos α I 0 - 1)) := fun α I ↦ by
      rw [hcell, hcell, hdiv, hdiv, one_mul, one_mul]
    simp_rw [hterm]
    rw [Fin.sum_univ_two, neg_ne_zero]
    have hα1 : (∑ I : G.CellIdx, u 1 I * u 1 I *
        (((val1 (I 0) - val1 (I 0 - 1)) +
          (val1 (G.shiftPos 1 I 0) - val1 (G.shiftPos 1 I 0 - 1))) / 2)) = 0 :=
      Finset.sum_eq_zero fun I _ ↦ by
        have h0 : u 1 I = 0 := by simp [u]
        rw [h0]; ring
    rw [hα1, add_zero]
    simp_rw [G.shiftPos_apply_self, add_sub_cancel_right]
    let e : (ZMod 3 × ZMod 3) ≃ G.CellIdx :=
      { toFun := fun p α ↦ if α = 0 then p.1 else p.2, invFun := fun I ↦ (I 0, I 1)
        left_inv := fun ⟨i, j⟩ ↦ by ext <;> simp
        right_inv := fun I ↦ by
          ext α; fin_cases α
          · change (if (0 : Fin 2) = 0 then I 0 else I 1) = I 0; simp
          · change (if (1 : Fin 2) = 0 then I 0 else I 1) = I 1; simp }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have he0 : ∀ p : ZMod 3 × ZMod 3, e p 0 = p.1 := fun _ ↦ rfl
    have hu0 : ∀ p : ZMod 3 × ZMod 3, u 0 (e p) = val1 p.1 := fun _ ↦ rfl
    simp_rw [hu0, he0]
    have hsum3 : ∀ f : ZMod 3 → ℝ, (∑ i : ZMod 3, f i) = f 0 + f 1 + f 2 := fun f ↦ by
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring
    simp_rw [hsum3]
    have hv0 : val1 0 = 1 := rfl
    have hv1 : val1 1 = 2 := by
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      simp [val1, h10]
    have hv2 : val1 2 = 0 := by
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp [val1, h20, h21]
    have hm : (0 - 1 : ZMod 3) = 2 ∧ (0 + 1 : ZMod 3) = 1 ∧ (1 - 1 : ZMod 3) = 0 ∧
        (1 + 1 : ZMod 3) = 2 ∧ (2 - 1 : ZMod 3) = 1 ∧ (2 + 1 : ZMod 3) = 0 := by decide
    rcases hm with ⟨hm0, hp0, hm1, hp1, hm2, hp2⟩
    simp only [hm0, hp0, hm1, hp1, hm2, hp2, hv0, hv1, hv2]; norm_num
  intro h0; apply hdouble; linarith


end Papers.arxiv_2403_18088
