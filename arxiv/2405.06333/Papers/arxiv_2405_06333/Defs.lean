module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Quasi-2D and Dielectrically Confined Coulomb Systems

This module formalizes the geometric, electrostatic, and lattice-summation definitions for
quasi-two-dimensional (quasi-2D) Coulomb systems with and without planar dielectric interfaces
(`arXiv:2405.06333v1`).

## Main declarations

- `Papers.arxiv_2405_06333.vec3`, `coordX`, `coordY`, `coordZ`, `reflectZ`: three-dimensional
  Euclidean coordinates and $z$-reflected wavevectors $\widehat{\bm{k}} = (k_x, k_y, -k_z)$.
- `Papers.arxiv_2405_06333.latticeShift2D`, `recipVec2D`, `recipVec3D`: real-space 2D periodic
  shifts $\bm{\ell}$ and 2D/3D reciprocal lattice vectors $\bm{h}, \bm{k}$.
- `Papers.arxiv_2405_06333.IsChargeNeutral`, `InClosedSlab`, `InOpenSlab`,
  `PairwiseDistinctMod2D`: charge neutrality and slab-confinement predicates.
- `Papers.arxiv_2405_06333.ewald_kernel_split`: Ewald kernel splitting
  $1 / r = \mathrm{erf}(\alpha r) / r + \mathrm{erfc}(\alpha r) / r$.
- `Papers.arxiv_2405_06333.coulombEnergyQ2D`, `ewald2DReal`, `ewald2DKernelG`,
  `ewald2DZeroMode`, `ewald2DFourier`: exact quasi-2D Coulomb and Ewald2D energy components.
- `Papers.arxiv_2405_06333.structureFactor`, `ewald3DFourier`, `ibcEnergy`, `elcEnergy`:
  3D structure factor $\rho(\bm{k})$, Ewald3D Fourier sum, infinite boundary correction
  $U_{\mathrm{IBC}}$, and electrostatic layer correction $U_{\mathrm{ELC}}$.
- `Papers.arxiv_2405_06333.dielectricContrast`, `imageFactorPlus`, `imageFactorMinus`,
  `imageFactorPlusLiteral`, `imageFactorMinusLiteral`, `imageZPlus`, `imageZMinus`,
  `imagePosPlus`, `imagePosMinus`: three-layer dielectric sandwich contrasts and image charges.
- `Papers.arxiv_2405_06333.shiftedLennardJones`, `strongScalingEfficiency`: shifted-truncated
  Lennard-Jones pair potential and parallel strong-scaling efficiency.

## Source correspondence

- `new.tex` `\label{eq:2dperiodicU}`--`\label{eq:ewald2d-j0}` (Section 2.1):
  `coulombEnergyQ2D`, `IsChargeNeutral`, `ewald_kernel_split`, `ewald2DReal`, `ewald2DKernelG`,
  `ewald2DZeroMode`, `ewald2DFourier`.
- `new.tex` `\label{eq:ewald2d-ELC}` (Section 2.2):
  `structureFactor`, `ewald3DFourier`, `ibcEnergy`, `elcEnergy`.
- `new.tex` `\label{eq::Uc}`, `\label{eq::31}` (Section 3.1):
  `dielectricContrast`, `imageFactorPlus`, `imageFactorMinus`, `imageZPlus`, `imageZMinus`,
  `imagePosPlus`, `imagePosMinus`.
- `new.tex` Section 4.1 & `\label{eq::etau}` (Section 4.3):
  `shiftedLennardJones`, `strongScalingEfficiency`.

## Formalization Notes

In `new.tex:523`, the displayed inline definitions of $\gamma_+^{(l)}$ and $\gamma_-^{(l)}$ swap
$\lfloor l / 2 \rfloor$ and $\lceil l / 2 \rceil$ relative to the physical interface reflections
and the closed-form summation in `new.tex:570`; both the physically consistent factors
(`imageFactorPlus`, `imageFactorMinus`) and the literal printed factors
(`imageFactorPlusLiteral`, `imageFactorMinusLiteral`) are defined here so that the discrepancy is
proved and repaired in `DielectricTruncation.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Three-dimensional Euclidean coordinates and reciprocal lattices -/

/-- Construct a vector `(x, y, z)` in canonical 3D Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- The $x$-coordinate of a vector in `EuclideanSpace ℝ (Fin 3)`. -/
def coordX (r : EuclideanSpace ℝ (Fin 3)) : ℝ := r.ofLp 0

/-- The $y$-coordinate of a vector in `EuclideanSpace ℝ (Fin 3)`. -/
def coordY (r : EuclideanSpace ℝ (Fin 3)) : ℝ := r.ofLp 1

/-- The $z$-coordinate of a vector in `EuclideanSpace ℝ (Fin 3)`. -/
def coordZ (r : EuclideanSpace ℝ (Fin 3)) : ℝ := r.ofLp 2

theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := (rfl)
theorem coordX_def (r : EuclideanSpace ℝ (Fin 3)) : coordX r = r.ofLp 0 := (rfl)
theorem coordY_def (r : EuclideanSpace ℝ (Fin 3)) : coordY r = r.ofLp 1 := (rfl)
theorem coordZ_def (r : EuclideanSpace ℝ (Fin 3)) : coordZ r = r.ofLp 2 := (rfl)

@[simp] theorem coordX_vec3 (x y z : ℝ) : coordX (vec3 x y z) = x := (rfl)
@[simp] theorem coordY_vec3 (x y z : ℝ) : coordY (vec3 x y z) = y := (rfl)
@[simp] theorem coordZ_vec3 (x y z : ℝ) : coordZ (vec3 x y z) = z := (rfl)

@[simp] theorem coordX_zero : coordX 0 = 0 := (rfl)
@[simp] theorem coordY_zero : coordY 0 = 0 := (rfl)
@[simp] theorem coordZ_zero : coordZ 0 = 0 := (rfl)

@[simp] theorem coordX_add (u v : EuclideanSpace ℝ (Fin 3)) :
    coordX (u + v) = coordX u + coordX v := (rfl)
@[simp] theorem coordY_add (u v : EuclideanSpace ℝ (Fin 3)) :
    coordY (u + v) = coordY u + coordY v := (rfl)
@[simp] theorem coordZ_add (u v : EuclideanSpace ℝ (Fin 3)) :
    coordZ (u + v) = coordZ u + coordZ v := (rfl)

@[simp] theorem coordX_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    coordX (u - v) = coordX u - coordX v := (rfl)
@[simp] theorem coordY_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    coordY (u - v) = coordY u - coordY v := (rfl)
@[simp] theorem coordZ_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    coordZ (u - v) = coordZ u - coordZ v := (rfl)

@[simp] theorem coordX_neg (u : EuclideanSpace ℝ (Fin 3)) : coordX (-u) = -coordX u := (rfl)
@[simp] theorem coordY_neg (u : EuclideanSpace ℝ (Fin 3)) : coordY (-u) = -coordY u := (rfl)
@[simp] theorem coordZ_neg (u : EuclideanSpace ℝ (Fin 3)) : coordZ (-u) = -coordZ u := (rfl)

@[simp] theorem coordX_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    coordX (c • u) = c * coordX u := (rfl)
@[simp] theorem coordY_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    coordY (c • u) = c * coordY u := (rfl)
@[simp] theorem coordZ_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    coordZ (c • u) = c * coordZ u := (rfl)

/-- Any vector in `EuclideanSpace ℝ (Fin 3)` is reconstructed from its three coordinates. -/
@[simp]
theorem vec3_coord (r : EuclideanSpace ℝ (Fin 3)) :
    vec3 (coordX r) (coordY r) (coordZ r) = r := by
  ext i
  fin_cases i <;> rfl

/-- Two vectors in `EuclideanSpace ℝ (Fin 3)` are equal iff their three coordinates agree. -/
theorem ext_coord {u v : EuclideanSpace ℝ (Fin 3)}
    (hx : coordX u = coordX v) (hy : coordY u = coordY v) (hz : coordZ u = coordZ v) :
    u = v := by
  rw [← vec3_coord u, ← vec3_coord v, hx, hy, hz]

@[fun_prop]
theorem continuous_vec3 {α : Type*} [TopologicalSpace α] {fx fy fz : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun a ↦ vec3 (fx a) (fy a) (fz a)) := by
  have heq : (fun a ↦ vec3 (fx a) (fy a) (fz a)) =
      WithLp.toLp 2 ∘ fun a (i : Fin 3) ↦ ![fx a, fy a, fz a] i := by
    ext a i
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> assumption

@[fun_prop]
theorem continuous_coordX : Continuous coordX :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

@[fun_prop]
theorem continuous_coordY : Continuous coordY :=
  (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

@[fun_prop]
theorem continuous_coordZ : Continuous coordZ :=
  (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)

@[simp]
theorem vec3_zero : vec3 0 0 0 = 0 := by
  apply ext_coord <;> simp

@[simp]
theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  apply ext_coord <;> simp

@[simp]
theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  apply ext_coord <;> simp

@[simp]
theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  apply ext_coord <;> simp

@[simp]
theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  apply ext_coord <;> simp

/-- Euclidean inner product in terms of `(coordX, coordY, coordZ)`. -/
theorem inner_eq_coord (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = coordX u * coordX v + coordY u * coordY v + coordZ u * coordZ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordX_def, coordY_def, coordZ_def]
  ring

@[simp]
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_coord]
  simp

/-- Squared Euclidean norm in terms of `(coordX, coordY, coordZ)`. -/
theorem norm_sq_eq_coord (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = coordX u ^ 2 + coordY u ^ 2 + coordZ u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

@[simp]
theorem norm_sq_vec3 (x y z : ℝ) :
    ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_eq_coord]
  simp

/-- Wavevector reflected in the $z$-component, $\widehat{\bm{k}} = (k_x, k_y, -k_z)$. -/
def reflectZ (k : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (coordX k) (coordY k) (-coordZ k)

theorem reflectZ_def (k : EuclideanSpace ℝ (Fin 3)) :
    reflectZ k = vec3 (coordX k) (coordY k) (-coordZ k) := (rfl)

@[simp] theorem coordX_reflectZ (k : EuclideanSpace ℝ (Fin 3)) :
    coordX (reflectZ k) = coordX k := (rfl)
@[simp] theorem coordY_reflectZ (k : EuclideanSpace ℝ (Fin 3)) :
    coordY (reflectZ k) = coordY k := (rfl)
@[simp] theorem coordZ_reflectZ (k : EuclideanSpace ℝ (Fin 3)) :
    coordZ (reflectZ k) = -coordZ k := (rfl)

@[simp]
theorem reflectZ_reflectZ (k : EuclideanSpace ℝ (Fin 3)) :
    reflectZ (reflectZ k) = k := by
  apply ext_coord <;> simp

@[simp]
theorem norm_reflectZ (k : EuclideanSpace ℝ (Fin 3)) : ‖reflectZ k‖ = ‖k‖ := by
  have hsq : ‖reflectZ k‖ ^ 2 = ‖k‖ ^ 2 := by
    rw [norm_sq_eq_coord, norm_sq_eq_coord]
    simp
  nlinarith [norm_nonneg (reflectZ k), norm_nonneg k]

/-- Doubly-periodic real-space lattice shift $\bm{\ell} = (n_x L_x, n_y L_y, 0)$. -/
def latticeShift2D (Lx Ly : ℝ) (n : ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 ((n.1 : ℝ) * Lx) ((n.2 : ℝ) * Ly) 0

theorem latticeShift2D_def (Lx Ly : ℝ) (n : ℤ × ℤ) :
    latticeShift2D Lx Ly n = vec3 ((n.1 : ℝ) * Lx) ((n.2 : ℝ) * Ly) 0 := (rfl)

@[simp] theorem coordX_latticeShift2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordX (latticeShift2D Lx Ly n) = (n.1 : ℝ) * Lx := (rfl)
@[simp] theorem coordY_latticeShift2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordY (latticeShift2D Lx Ly n) = (n.2 : ℝ) * Ly := (rfl)
@[simp] theorem coordZ_latticeShift2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordZ (latticeShift2D Lx Ly n) = 0 := (rfl)

@[simp]
theorem latticeShift2D_zero (Lx Ly : ℝ) : latticeShift2D Lx Ly 0 = 0 := by
  apply ext_coord <;> simp

@[simp]
theorem latticeShift2D_neg (Lx Ly : ℝ) (n : ℤ × ℤ) :
    latticeShift2D Lx Ly (-n) = -latticeShift2D Lx Ly n := by
  apply ext_coord <;> simp

/-- Reciprocal 2D wavevector $\bm{h} = 2\pi (n_x / L_x, n_y / L_y, 0)$. -/
def recipVec2D (Lx Ly : ℝ) (n : ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) 0

theorem recipVec2D_def (Lx Ly : ℝ) (n : ℤ × ℤ) :
    recipVec2D Lx Ly n = vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) 0 := (rfl)

@[simp] theorem coordX_recipVec2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordX (recipVec2D Lx Ly n) = 2 * π * (n.1 : ℝ) / Lx := (rfl)
@[simp] theorem coordY_recipVec2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordY (recipVec2D Lx Ly n) = 2 * π * (n.2 : ℝ) / Ly := (rfl)
@[simp] theorem coordZ_recipVec2D (Lx Ly : ℝ) (n : ℤ × ℤ) :
    coordZ (recipVec2D Lx Ly n) = 0 := (rfl)

@[simp]
theorem recipVec2D_zero (Lx Ly : ℝ) : recipVec2D Lx Ly 0 = 0 := by
  apply ext_coord <;> simp

@[simp]
theorem recipVec2D_neg (Lx Ly : ℝ) (n : ℤ × ℤ) :
    recipVec2D Lx Ly (-n) = -recipVec2D Lx Ly n := by
  apply ext_coord <;> simp <;> ring

/-- Reciprocal 3D wavevector $\bm{k} = 2\pi (n_x / L_x, n_y / L_y, n_z / L_z)$. -/
def recipVec3D (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2.1 : ℝ) / Ly) (2 * π * (n.2.2 : ℝ) / Lz)

theorem recipVec3D_def (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) :
    recipVec3D Lx Ly Lz n =
      vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2.1 : ℝ) / Ly) (2 * π * (n.2.2 : ℝ) / Lz) := (rfl)

@[simp] theorem coordX_recipVec3D (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) :
    coordX (recipVec3D Lx Ly Lz n) = 2 * π * (n.1 : ℝ) / Lx := (rfl)
@[simp] theorem coordY_recipVec3D (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) :
    coordY (recipVec3D Lx Ly Lz n) = 2 * π * (n.2.1 : ℝ) / Ly := (rfl)
@[simp] theorem coordZ_recipVec3D (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) :
    coordZ (recipVec3D Lx Ly Lz n) = 2 * π * (n.2.2 : ℝ) / Lz := (rfl)

@[simp]
theorem recipVec3D_zero (Lx Ly Lz : ℝ) : recipVec3D Lx Ly Lz 0 = 0 := by
  apply ext_coord <;> simp

@[simp]
theorem recipVec3D_neg (Lx Ly Lz : ℝ) (n : ℤ × ℤ × ℤ) :
    recipVec3D Lx Ly Lz (-n) = -recipVec3D Lx Ly Lz n := by
  apply ext_coord <;> simp <;> ring

/-- Every nonzero 2D integer index produces a strictly positive reciprocal wavevector norm. -/
theorem recipVec2D_norm_pos {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n : ℤ × ℤ} (hn : n ≠ 0) :
    0 < ‖recipVec2D Lx Ly n‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hn
  have hx : 2 * π * (n.1 : ℝ) / Lx = 0 := by simpa using congrArg coordX h0
  have hy : 2 * π * (n.2 : ℝ) / Ly = 0 := by simpa using congrArg coordY h0
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hn1 : (n.1 : ℝ) = 0 := by
    rw [div_eq_zero_iff] at hx
    rcases hx with hx | hLx0
    · exact (mul_eq_zero.mp hx).resolve_left hpi
    · linarith
  have hn2 : (n.2 : ℝ) = 0 := by
    rw [div_eq_zero_iff] at hy
    rcases hy with hy | hLy0
    · exact (mul_eq_zero.mp hy).resolve_left hpi
    · linarith
  ext
  · exact Int.cast_eq_zero.mp hn1
  · exact Int.cast_eq_zero.mp hn2

/-- Spectral gap of the 2D reciprocal lattice: for $\bm{n} \neq \bm{0}$,
$\|\bm{h}(\bm{n})\| \ge 2\pi / \max(L_x, L_y)$. -/
theorem two_pi_div_max_le_recipVec2D_norm {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n : ℤ × ℤ} (hn : n ≠ 0) :
    2 * π / max Lx Ly ≤ ‖recipVec2D Lx Ly n‖ := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  have h1 : 1 ≤ (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by
    have hint : (1 : ℤ) ≤ n.1 ^ 2 + n.2 ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hsq1 : 0 ≤ n.1 ^ 2 := sq_nonneg n.1
      have hsq2 : 0 ≤ n.2 ^ 2 := sq_nonneg n.2
      have hz1 : n.1 = 0 := sq_eq_zero_iff.mp (by omega)
      have hz2 : n.2 = 0 := sq_eq_zero_iff.mp (by omega)
      exact hn (Prod.ext hz1 hz2)
    exact_mod_cast hint
  have hsq : (2 * π / max Lx Ly) ^ 2 ≤ ‖recipVec2D Lx Ly n‖ ^ 2 := by
    rw [recipVec2D_def, norm_sq_vec3, zero_pow two_ne_zero, add_zero]
    have hx : (2 * π * (n.1 : ℝ) / max Lx Ly) ^ 2 ≤ (2 * π * (n.1 : ℝ) / Lx) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLx 2)
        (pow_le_pow_left₀ hLx.le (le_max_left Lx Ly) 2)
    have hy : (2 * π * (n.2 : ℝ) / max Lx Ly) ^ 2 ≤ (2 * π * (n.2 : ℝ) / Ly) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLy 2)
        (pow_le_pow_left₀ hLy.le (le_max_right Lx Ly) 2)
    calc
      (2 * π / max Lx Ly) ^ 2
          ≤ (2 * π / max Lx Ly) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) h1
      _ = (2 * π * (n.1 : ℝ) / max Lx Ly) ^ 2 + (2 * π * (n.2 : ℝ) / max Lx Ly) ^ 2 := by ring
      _ ≤ (2 * π * (n.1 : ℝ) / Lx) ^ 2 + (2 * π * (n.2 : ℝ) / Ly) ^ 2 := add_le_add hx hy
  nlinarith [norm_nonneg (recipVec2D Lx Ly n), div_pos (by positivity : (0 : ℝ) < 2 * π) hmax]

/-- Every nonzero 3D integer index produces a strictly positive reciprocal wavevector norm. -/
theorem recipVec3D_norm_pos {Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    {n : ℤ × ℤ × ℤ} (hn : n ≠ 0) :
    0 < ‖recipVec3D Lx Ly Lz n‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hn
  have hx : 2 * π * (n.1 : ℝ) / Lx = 0 := by simpa using congrArg coordX h0
  have hy : 2 * π * (n.2.1 : ℝ) / Ly = 0 := by simpa using congrArg coordY h0
  have hz : 2 * π * (n.2.2 : ℝ) / Lz = 0 := by simpa using congrArg coordZ h0
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hn1 : n.1 = 0 := by
    rw [div_eq_zero_iff] at hx
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hx.resolve_right hLx.ne')).resolve_left hpi)
  have hn2 : n.2.1 = 0 := by
    rw [div_eq_zero_iff] at hy
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hy.resolve_right hLy.ne')).resolve_left hpi)
  have hn3 : n.2.2 = 0 := by
    rw [div_eq_zero_iff] at hz
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hz.resolve_right hLz.ne')).resolve_left hpi)
  exact Prod.ext hn1 (Prod.ext hn2 hn3)

/-! ### 2. Charge neutrality, slab confinement, and Ewald kernel splitting -/

/-- Total charge neutrality $\sum_{i=1}^N q_i = 0$. -/
def IsChargeNeutral {N : ℕ} (q : Fin N → ℝ) : Prop :=
  ∑ i, q i = 0

theorem isChargeNeutral_def {N : ℕ} (q : Fin N → ℝ) :
    IsChargeNeutral q = (∑ i, q i = 0) := (rfl)

@[simp]
theorem isChargeNeutral_iff {N : ℕ} (q : Fin N → ℝ) :
    IsChargeNeutral q ↔ ∑ i, q i = 0 := (Iff.rfl)

/-- Particle positions confined to the closed slab $z_i \in [0, H]$. -/
def InClosedSlab {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i, 0 ≤ coordZ (r i) ∧ coordZ (r i) ≤ H

theorem inClosedSlab_def {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    InClosedSlab H r = (∀ i, 0 ≤ coordZ (r i) ∧ coordZ (r i) ≤ H) := (rfl)

@[simp]
theorem inClosedSlab_iff {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    InClosedSlab H r ↔ ∀ i, 0 ≤ coordZ (r i) ∧ coordZ (r i) ≤ H := (Iff.rfl)

/-- Particle positions strictly inside the open slab $z_i \in (0, H)$. -/
def InOpenSlab {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i, 0 < coordZ (r i) ∧ coordZ (r i) < H

theorem inOpenSlab_def {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    InOpenSlab H r = (∀ i, 0 < coordZ (r i) ∧ coordZ (r i) < H) := (rfl)

@[simp]
theorem inOpenSlab_iff {N : ℕ} (H : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    InOpenSlab H r ↔ ∀ i, 0 < coordZ (r i) ∧ coordZ (r i) < H := (Iff.rfl)

/-- Open-slab confinement implies closed-slab confinement. -/
theorem InOpenSlab.inClosedSlab {N : ℕ} {H : ℝ} {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : InOpenSlab H r) : InClosedSlab H r :=
  fun i ↦ ⟨(hr i).1.le, (hr i).2.le⟩

/-- Pairwise separation of particle positions modulo 2D periodic lattice translations. -/
def PairwiseDistinctMod2D {N : ℕ} (Lx Ly : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i j (n : ℤ × ℤ), ¬(i = j ∧ n = 0) → r i - r j + latticeShift2D Lx Ly n ≠ 0

theorem pairwiseDistinctMod2D_def {N : ℕ} (Lx Ly : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    PairwiseDistinctMod2D Lx Ly r =
      (∀ i j (n : ℤ × ℤ), ¬(i = j ∧ n = 0) → r i - r j + latticeShift2D Lx Ly n ≠ 0) := (rfl)

@[simp]
theorem pairwiseDistinctMod2D_iff {N : ℕ} (Lx Ly : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    PairwiseDistinctMod2D Lx Ly r ↔
      ∀ i j (n : ℤ × ℤ), ¬(i = j ∧ n = 0) → r i - r j + latticeShift2D Lx Ly n ≠ 0 := (Iff.rfl)

/-- Under closed-slab confinement $z_i \in [0, H]$, every pairwise vertical separation satisfies
$|z_i - z_j| \le H$. -/
theorem abs_coordZ_sub_le {N : ℕ} {H : ℝ} {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : InClosedSlab H r) (i j : Fin N) :
    |coordZ (r i) - coordZ (r j)| ≤ H := by
  have hi := hr i
  have hj := hr j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Ewald splitting of the Coulomb kernel:
$1 / r = \mathrm{erf}(\alpha r) / r + \mathrm{erfc}(\alpha r) / r$ for $r \neq 0$. -/
theorem ewald_kernel_split (α : ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 / r = TauCeti.Real.erf (α * r) / r + TauCeti.Real.erfc (α * r) / r := by
  rw [TauCeti.Real.erfc_def]
  field_simp
  ring

/-! ### 3. Quasi-2D Coulomb energy and exact Ewald2D summation -/

/-- Per-shift Coulomb pair energy contribution for 2D periodic replica $\bm{n} \in \mathbb{Z}^2$,
omitting the singular self-term $(i = j, \bm{n} = \bm{0})$. -/
def coulombCellTermQ2D (Lx Ly : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (n : ℤ × ℤ) : ℝ :=
  ∑ i, ∑ j, if i = j ∧ n = 0 then 0 else q i * q j / ‖r i - r j + latticeShift2D Lx Ly n‖

theorem coulombCellTermQ2D_def (Lx Ly : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (n : ℤ × ℤ) :
    coulombCellTermQ2D Lx Ly q r n =
      ∑ i, ∑ j, if i = j ∧ n = 0 then 0
        else q i * q j / ‖r i - r j + latticeShift2D Lx Ly n‖ := (rfl)

/-- Total electrostatic energy $U$ of a quasi-2D doubly-periodic Coulomb system. -/
def coulombEnergyQ2D (Lx Ly : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, coulombCellTermQ2D Lx Ly q r n

theorem coulombEnergyQ2D_def (Lx Ly : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    coulombEnergyQ2D Lx Ly q r =
      (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, coulombCellTermQ2D Lx Ly q r n := (rfl)

/-- Per-shift short-range Ewald2D real-space energy contribution for $\bm{n} \in \mathbb{Z}^2$. -/
def ewald2DRealCellTerm (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (n : ℤ × ℤ) : ℝ :=
  ∑ i, ∑ j, if i = j ∧ n = 0 then 0 else
    q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
      ‖r i - r j + latticeShift2D Lx Ly n‖

theorem ewald2DRealCellTerm_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (n : ℤ × ℤ) :
    ewald2DRealCellTerm Lx Ly α q r n =
      ∑ i, ∑ j, if i = j ∧ n = 0 then 0 else
        q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
          ‖r i - r j + latticeShift2D Lx Ly n‖ := (rfl)

/-- Real-space Ewald2D energy $U_{\mathrm{real}}$. -/
def ewald2DReal (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, ewald2DRealCellTerm Lx Ly α q r n

theorem ewald2DReal_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald2DReal Lx Ly α q r =
      (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, ewald2DRealCellTerm Lx Ly α q r n := (rfl)

/-- Reciprocal-space Ewald2D kernel
$\mathcal{G}_\alpha(h, z) = e^{h z} \mathrm{erfc}(h / (2\alpha) + \alpha z)
  + e^{-h z} \mathrm{erfc}(h / (2\alpha) - \alpha z)$. -/
def ewald2DKernelG (α h z : ℝ) : ℝ :=
  Real.exp (h * z) * TauCeti.Real.erfc (h / (2 * α) + α * z) +
    Real.exp (-h * z) * TauCeti.Real.erfc (h / (2 * α) - α * z)

theorem ewald2DKernelG_def (α h z : ℝ) :
    ewald2DKernelG α h z =
      Real.exp (h * z) * TauCeti.Real.erfc (h / (2 * α) + α * z) +
        Real.exp (-h * z) * TauCeti.Real.erfc (h / (2 * α) - α * z) := (rfl)

/-- $\mathcal{G}_\alpha(h, z)$ is an even function of $z$. -/
@[simp]
theorem ewald2DKernelG_neg_z (α h z : ℝ) :
    ewald2DKernelG α h (-z) = ewald2DKernelG α h z := by
  rw [ewald2DKernelG_def, ewald2DKernelG_def]
  ring_nf

/-- Zero-mode planar sheet correction $\mathcal{J}_0$ of Ewald2D summation. -/
def ewald2DZeroMode (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    ((coordZ (r i) - coordZ (r j)) * TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
      1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))

theorem ewald2DZeroMode_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald2DZeroMode Lx Ly α q r =
      (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r j)) * TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2)) := (rfl)

/-- Exact Fourier-space Ewald2D energy $U_{\mathrm{Fourier}}$ (real-valued; its equivalence with
the complex exponential sum is proved in `EwaldReformulation.lean` by $\bm{h} \mapsto -\bm{h}$
symmetry). -/
def ewald2DFourier (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    (∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, r i - r j⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) -
    (α / √π) * (∑ i, q i ^ 2) + ewald2DZeroMode Lx Ly α q r

theorem ewald2DFourier_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald2DFourier Lx Ly α q r =
      (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) -
        (α / √π) * (∑ i, q i ^ 2) + ewald2DZeroMode Lx Ly α q r := (rfl)

/-! ### 4. Ewald3D Fourier sum, IBC, and ELC corrections -/

/-- Charge structure factor
$\rho(\bm{k}) = \sum_{i=1}^N q_i e^{\mathsf{i} \bm{k} \cdot \bm{r}_i}$. -/
def structureFactor (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i, (q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ))

theorem structureFactor_def (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    structureFactor k q r = ∑ i, (q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)) := (rfl)

@[simp]
theorem structureFactor_zero {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    structureFactor 0 q r = (∑ i, q i : ℝ) := by
  simp [structureFactor_def]

@[simp]
theorem structureFactor_neg (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    structureFactor (-k) q r = starRingEnd ℂ (structureFactor k q r) := by
  simp only [structureFactor_def, inner_neg_left, Complex.ofReal_neg, mul_neg, map_sum, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simp

/-- Fourier-space Ewald3D energy $U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}})$ on the extended box
$L_x \times L_y \times L_z$. -/
def ewald3DFourier (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly * Lz)) *
    (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) -
    (α / √π) * ∑ i, q i ^ 2

theorem ewald3DFourier_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald3DFourier Lx Ly Lz α q r =
      (2 * π / (Lx * Ly * Lz)) *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) -
        (α / √π) * ∑ i, q i ^ 2 := (rfl)

/-- Infinite boundary correction
$U_{\mathrm{IBC}} = \frac{2\pi}{L_x L_y L_z} (\sum_i q_i z_i)^2$. -/
def ibcEnergy (Lx Ly Lz : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) ^ 2

theorem ibcEnergy_def (Lx Ly Lz : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ibcEnergy Lx Ly Lz q r = (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) ^ 2 := (rfl)

/-- Electrostatic layer correction $U_{\mathrm{ELC}}$ for homogeneous quasi-2D systems. -/
def elcEnergy (Lx Ly Lz : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
        (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))

theorem elcEnergy_def (Lx Ly Lz : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    elcEnergy Lx Ly Lz q r =
      (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz))) := (rfl)

/-! ### 5. Three-layer dielectric sandwich model and image charge series -/

/-- Dimensionless dielectric contrast $\gamma = (\varepsilon_{\mathrm{c}} - \varepsilon) /
(\varepsilon_{\mathrm{c}} + \varepsilon)$ across a planar dielectric interface. -/
def dielectricContrast (εc εext : ℝ) : ℝ :=
  (εc - εext) / (εc + εext)

theorem dielectricContrast_def (εc εext : ℝ) :
    dielectricContrast εc εext = (εc - εext) / (εc + εext) := (rfl)

/-- For central permittivity $\varepsilon_{\mathrm{c}} > 0$ and outer permittivity
$\varepsilon_{\mathrm{ext}} \ge 0$, the dielectric contrast satisfies $|\gamma| \le 1$. -/
theorem abs_dielectricContrast_le_one {εc εext : ℝ} (hεc : 0 < εc) (hεext : 0 ≤ εext) :
    |dielectricContrast εc εext| ≤ 1 := by
  rw [dielectricContrast_def, abs_div, abs_of_pos (by linarith : 0 < εc + εext)]
  rw [div_le_one (by linarith : 0 < εc + εext), abs_le]
  constructor <;> linarith

/-- Physically consistent reflection factor
$\gamma_+^{(l)} = \gamma_{\mathrm{top}}^{\lceil l/2 \rceil}
\gamma_{\mathrm{bot}}^{\lfloor l/2 \rfloor}$ for the $l$-th image in $\Omega_{\mathrm{top}}$
(matching `new.tex:570`). -/
def imageFactorPlus (γtop γbot : ℝ) (l : ℕ) : ℝ :=
  γtop ^ ((l + 1) / 2) * γbot ^ (l / 2)

/-- Physically consistent reflection factor
$\gamma_-^{(l)} = \gamma_{\mathrm{top}}^{\lfloor l/2 \rfloor}
\gamma_{\mathrm{bot}}^{\lceil l/2 \rceil}$ for the $l$-th image in $\Omega_{\mathrm{bot}}$
(matching `new.tex:570`). -/
def imageFactorMinus (γtop γbot : ℝ) (l : ℕ) : ℝ :=
  γtop ^ (l / 2) * γbot ^ ((l + 1) / 2)

theorem imageFactorPlus_def (γtop γbot : ℝ) (l : ℕ) :
    imageFactorPlus γtop γbot l = γtop ^ ((l + 1) / 2) * γbot ^ (l / 2) := (rfl)

theorem imageFactorMinus_def (γtop γbot : ℝ) (l : ℕ) :
    imageFactorMinus γtop γbot l = γtop ^ (l / 2) * γbot ^ ((l + 1) / 2) := (rfl)

/-- Literal inline formula $\gamma_{\mathrm{top}}^{\lfloor l/2 \rfloor}
\gamma_{\mathrm{bot}}^{\lceil l/2 \rceil}$ printed in `new.tex:523` (swapping odd-layer top and
bottom interface contrasts). -/
def imageFactorPlusLiteral (γtop γbot : ℝ) (l : ℕ) : ℝ :=
  γtop ^ (l / 2) * γbot ^ ((l + 1) / 2)

/-- Literal inline formula $\gamma_{\mathrm{top}}^{\lceil l/2 \rceil}
\gamma_{\mathrm{bot}}^{\lfloor l/2 \rfloor}$ printed in `new.tex:523`. -/
def imageFactorMinusLiteral (γtop γbot : ℝ) (l : ℕ) : ℝ :=
  γtop ^ ((l + 1) / 2) * γbot ^ (l / 2)

theorem imageFactorPlusLiteral_def (γtop γbot : ℝ) (l : ℕ) :
    imageFactorPlusLiteral γtop γbot l = γtop ^ (l / 2) * γbot ^ ((l + 1) / 2) := (rfl)

theorem imageFactorMinusLiteral_def (γtop γbot : ℝ) (l : ℕ) :
    imageFactorMinusLiteral γtop γbot l = γtop ^ ((l + 1) / 2) * γbot ^ (l / 2) := (rfl)

/-- Vertical coordinate $z_{j+}^{(l)} = (-1)^l z_j + 2 \lceil l / 2 \rceil H$ of the $l$-th image
in $\Omega_{\mathrm{top}}$. -/
def imageZPlus (H z : ℝ) (l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * z + 2 * (((l + 1) / 2 : ℕ) : ℝ) * H

/-- Vertical coordinate $z_{j-}^{(l)} = (-1)^l z_j - 2 \lfloor l / 2 \rfloor H$ of the $l$-th image
in $\Omega_{\mathrm{bot}}$. -/
def imageZMinus (H z : ℝ) (l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * z - 2 * ((l / 2 : ℕ) : ℝ) * H

theorem imageZPlus_def (H z : ℝ) (l : ℕ) :
    imageZPlus H z l = (-1 : ℝ) ^ l * z + 2 * (((l + 1) / 2 : ℕ) : ℝ) * H := (rfl)

theorem imageZMinus_def (H z : ℝ) (l : ℕ) :
    imageZMinus H z l = (-1 : ℝ) ^ l * z - 2 * ((l / 2 : ℕ) : ℝ) * H := (rfl)

/-- Three-dimensional position $\bm{r}_{j+}^{(l)} = (x_j, y_j, z_{j+}^{(l)})$ of the $l$-th image
charge in $\Omega_{\mathrm{top}}$. -/
def imagePosPlus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (coordX r) (coordY r) (imageZPlus H (coordZ r) l)

/-- Three-dimensional position $\bm{r}_{j-}^{(l)} = (x_j, y_j, z_{j-}^{(l)})$ of the $l$-th image
charge in $\Omega_{\mathrm{bot}}$. -/
def imagePosMinus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (coordX r) (coordY r) (imageZMinus H (coordZ r) l)

theorem imagePosPlus_def (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    imagePosPlus H r l = vec3 (coordX r) (coordY r) (imageZPlus H (coordZ r) l) := (rfl)

theorem imagePosMinus_def (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    imagePosMinus H r l = vec3 (coordX r) (coordY r) (imageZMinus H (coordZ r) l) := (rfl)

@[simp] theorem coordX_imagePosPlus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordX (imagePosPlus H r l) = coordX r := (rfl)
@[simp] theorem coordY_imagePosPlus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordY (imagePosPlus H r l) = coordY r := (rfl)
@[simp] theorem coordZ_imagePosPlus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordZ (imagePosPlus H r l) = imageZPlus H (coordZ r) l := (rfl)

@[simp] theorem coordX_imagePosMinus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordX (imagePosMinus H r l) = coordX r := (rfl)
@[simp] theorem coordY_imagePosMinus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordY (imagePosMinus H r l) = coordY r := (rfl)
@[simp] theorem coordZ_imagePosMinus (H : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    coordZ (imagePosMinus H r l) = imageZMinus H (coordZ r) l := (rfl)

/-! ### 6. Benchmark auxiliary quantities (Section 4) -/

/-- Purely repulsive shifted-truncated Weeks--Chandler--Andersen / Lennard-Jones potential
$U_{\mathrm{LJ}}(r) = 4 \varepsilon_{\mathrm{LJ}} ((\sigma / r)^{12} - (\sigma / r)^6 + 1/4)$ for
$0 < r \le 2^{1/6} \sigma$, and $0$ for $r > 2^{1/6} \sigma$. -/
def shiftedLennardJones (εLJ σ r : ℝ) : ℝ :=
  if r ≤ (2 : ℝ) ^ (1 / 6 : ℝ) * σ then
    4 * εLJ * ((σ / r) ^ 12 - (σ / r) ^ 6 + 1 / 4)
  else 0

theorem shiftedLennardJones_def (εLJ σ r : ℝ) :
    shiftedLennardJones εLJ σ r =
      if r ≤ (2 : ℝ) ^ (1 / 6 : ℝ) * σ then
        4 * εLJ * ((σ / r) ^ 12 - (σ / r) ^ 6 + 1 / 4)
      else 0 := (rfl)

/-- Strong parallel scaling efficiency
$\eta(N_{\mathrm{cpu}}) = \frac{N_{\mathrm{min}}}{N_{\mathrm{cpu}}}
\frac{T_{\mathrm{min}}}{T(N_{\mathrm{cpu}})}$. -/
def strongScalingEfficiency (Nmin Ncpu : ℕ) (Tmin Tcpu : ℝ) : ℝ :=
  ((Nmin : ℝ) / (Ncpu : ℝ)) * (Tmin / Tcpu)

theorem strongScalingEfficiency_def (Nmin Ncpu : ℕ) (Tmin Tcpu : ℝ) :
    strongScalingEfficiency Nmin Ncpu Tmin Tcpu =
      ((Nmin : ℝ) / (Ncpu : ℝ)) * (Tmin / Tcpu) := (rfl)

end Papers.arxiv_2405_06333
