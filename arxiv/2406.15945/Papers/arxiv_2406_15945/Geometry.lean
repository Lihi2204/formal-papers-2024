module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

/-!
# Multi-Sector Intelligent Surface Self-Sensing: Array and Sector Geometry

This module formalizes the Section II.B system geometry for full-space wireless sensing enabled by
multi-sector intelligent surfaces (IS): target direction/position vectors, centered uniform linear
array (ULA) local coordinates and moments, sector rotation matrices, sector centers, global
element positions, and the Section II.B coordinate-conversion errata.

## Main declarations

* `Papers.arxiv_2406_15945.unitDir`, `targetPos`, `localElemY`, `localElemPos`,
  `sum_localElemY`, `sum_localElemY_sq`: Target direction/position and centered ULA moments.
* `Papers.arxiv_2406_15945.sectorAngle`, `rotToLocal`, `rotToGlobal`,
  `rotToGlobal_eq_coe_rotation`, `rotToLocal_eq_coe_rotation_inv`,
  `rotToLocal_mul_rotToGlobal`, `rotToGlobal_mul_rotToLocal`, `rotToGlobal_mulVec_unitDir`:
  Sector angles and orthogonal coordinate rotations (with `TauCeti` `SL(2, ℝ)` bridges).
* `Papers.arxiv_2406_15945.sectorInradiusFactor`, `sectorCenterGlobal`, `globalOriginInLocal`,
  `globalElemPos`, `globalElemPos_transpose_mulVec_unitDir`, `norm_sectorCenterGlobal_eq`,
  `dist_sectorCenterGlobal_ne_printed_reciprocal`,
  `rotToLocal_transpose_neg_sectorCenterGlobal_max`,
  `rotToLocal_transpose_neg_sectorCenterGlobal_ne_printed_asymmetric`:
  Sector inradius factor, sector centers, global element coordinates, and projection identities.

## Source correspondence

* Section II: system model overview.
* Section II.B,
  `\label{eq_global_sensor2}`: global/local CCS, target and IS/sensor positions.

## Formalization Notes

* In Section II.B `\label{eq_global_sensor1}` (arXiv:2406.15945v2, line 180), the local origin
  position writes $M_{\mathrm{I/S}}$ instead of $M = \max(M_{\mathrm{I}}, M_{\mathrm{S}})$
  despite taking $\mathbf{p}_{\mathrm{c}, l}$ with radius factor $M / (2\tan(\pi / L))$;
  `rotToLocal_transpose_neg_sectorCenterGlobal_max` proves the general formula and
  `rotToLocal_transpose_neg_sectorCenterGlobal_ne_printed_asymmetric` separates the two when
  $M_{\mathrm{I}} \neq M_{\mathrm{S}}$.
* In Section II.B (arXiv:2406.15945v2, line 188), the text prints $2\tan(\pi / L) / M$ instead
  of the reciprocal $M / (2\tan(\pi / L))$ as the Euclidean distance from the global origin to
  $\mathbf{p}_{\mathrm{c}, l}$ in `\label{eq_global_sensor2}`; `norm_sectorCenterGlobal_eq` and
  `dist_sectorCenterGlobal_ne_printed_reciprocal` verify the discrepancy at $L = 3$, $M = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix

/-! ### Section II.B: Geometry Constellation -/

/-- Unit direction vector $\mathbf{u}(\theta) = [\cos \theta, \sin \theta]^T \in \mathbb{R}^2$
associated with azimuth angle $\theta$. -/
noncomputable def unitDir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

/-- Definitional expansion of `unitDir`. -/
theorem unitDir_def (θ : ℝ) : unitDir θ = ![Real.cos θ, Real.sin θ] := rfl

/-- The first coordinate ($x$-component) of `unitDir θ` is $\cos \theta$. -/
@[simp] theorem unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := rfl

/-- The second coordinate ($y$-component) of `unitDir θ` is $\sin \theta$. -/
@[simp] theorem unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := rfl

/-- The Euclidean norm squared of `unitDir θ` equals $1$. -/
theorem unitDir_sq_sum (θ : ℝ) : (unitDir θ 0) ^ 2 + (unitDir θ 1) ^ 2 = 1 := by
  simp [Real.cos_sq_add_sin_sq]

/-- Target position vector $\mathbf{p}_{\mathrm{T}} = \rho \mathbf{u}(\theta) \in \mathbb{R}^2$
in the global Cartesian coordinate system at range $\rho$ and azimuth angle $\theta$. -/
noncomputable def targetPos (ρ θ : ℝ) : Fin 2 → ℝ := ρ • unitDir θ

/-- Definitional expansion of `targetPos`. -/
theorem targetPos_def (ρ θ : ℝ) : targetPos ρ θ = ρ • unitDir θ := rfl

/-- Coordinate evaluation of `targetPos`. -/
@[simp] theorem targetPos_apply (ρ θ : ℝ) (i : Fin 2) : targetPos ρ θ i = ρ * unitDir θ i := rfl

/-- The $x$-coordinate of `targetPos ρ θ` is $\rho \cos \theta$. -/
theorem targetPos_zero (ρ θ : ℝ) : targetPos ρ θ 0 = ρ * Real.cos θ := rfl

/-- The $y$-coordinate of `targetPos ρ θ` is $\rho \sin \theta$. -/
theorem targetPos_one (ρ θ : ℝ) : targetPos ρ θ 1 = ρ * Real.sin θ := rfl

/-- The squared Euclidean distance of `targetPos ρ θ` from the global origin is $\rho^2$. -/
theorem targetPos_sq_sum (ρ θ : ℝ) : (targetPos ρ θ 0) ^ 2 + (targetPos ρ θ 1) ^ 2 = ρ ^ 2 := by
  calc (targetPos ρ θ 0) ^ 2 + (targetPos ρ θ 1) ^ 2
      = ρ ^ 2 * ((unitDir θ 0) ^ 2 + (unitDir θ 1) ^ 2) := by simp only [targetPos_apply]; ring
    _ = ρ ^ 2 := by rw [unitDir_sq_sum, mul_one]

/-- The Euclidean norm $\|\mathbf{p}_{\mathrm{T}}\|$ of `targetPos ρ θ` equals $\rho$
for $\rho \ge 0$. -/
theorem sqrt_targetPos_sq_sum (ρ θ : ℝ) (hρ : 0 ≤ ρ) :
    Real.sqrt ((targetPos ρ θ 0) ^ 2 + (targetPos ρ θ 1) ^ 2) = ρ := by
  rw [targetPos_sq_sum, Real.sqrt_sq hρ]

/-- Local $y$-coordinate $[\mathbf{p}^{\mathrm{L}}_{\mathrm{I/S}, y}]_m = m - \frac{M - 1}{2}$
of element $m \in \{0, \dots, M - 1\}$ in a centered half-wavelength uniform linear array. -/
noncomputable def localElemY (M : ℕ) (m : Fin M) : ℝ := (m : ℝ) - ((M : ℝ) - 1) / 2

/-- Definitional expansion of `localElemY`. -/
theorem localElemY_def (M : ℕ) (m : Fin M) :
    localElemY M m = (m : ℝ) - ((M : ℝ) - 1) / 2 := rfl

/-- Local element position matrix $\mathbf{P}^{\mathrm{L}}_{\mathrm{I/S}} =
[\mathbf{0}_M, \mathbf{p}^{\mathrm{L}}_{\mathrm{I/S}, y}]^T \in \mathbb{R}^{2 \times M}$
in the sector's local Cartesian coordinate system. -/
noncomputable def localElemPos (M : ℕ) : Matrix (Fin 2) (Fin M) ℝ :=
  Matrix.of (fun i m ↦ if i = 0 then 0 else localElemY M m)

/-- Definitional expansion of `localElemPos`. -/
theorem localElemPos_def (M : ℕ) :
    localElemPos M = Matrix.of (fun i m ↦ if i = 0 then 0 else localElemY M m) := rfl

/-- The local $x$-coordinate of every ULA element in `localElemPos` is $0$. -/
@[simp] theorem localElemPos_zero (M : ℕ) (m : Fin M) : localElemPos M 0 m = 0 := rfl

/-- The local $y$-coordinate of element $m$ in `localElemPos` is `localElemY M m`. -/
@[simp] theorem localElemPos_one (M : ℕ) (m : Fin M) : localElemPos M 1 m = localElemY M m := rfl

private theorem sum_range_cast (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_range_cast_sq (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- The centered ULA local $y$-coordinates sum to zero:
$\sum_{m=0}^{M-1} [\mathbf{p}^{\mathrm{L}}_{\mathrm{I/S}, y}]_m = 0$. -/
theorem sum_localElemY (M : ℕ) : ∑ m : Fin M, localElemY M m = 0 := by
  unfold localElemY
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) - ((M : ℝ) - 1) / 2) M,
    Finset.sum_sub_distrib, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The sum of squared local $y$-coordinates of a centered $M$-element ULA equals
$\sum_{m=0}^{M-1} [\mathbf{p}^{\mathrm{L}}_{\mathrm{I/S}, y}]_m^2 = \frac{M^3 - M}{12}$. -/
theorem sum_localElemY_sq (M : ℕ) :
    ∑ m : Fin M, (localElemY M m) ^ 2 = ((M : ℝ) ^ 3 - (M : ℝ)) / 12 := by
  have h_expand : ∀ m : Fin M,
      (localElemY M m) ^ 2 =
        (m : ℝ) ^ 2 - ((M : ℝ) - 1) * (m : ℝ) + (((M : ℝ) - 1) / 2) ^ 2 := by
    intro m; unfold localElemY; ring
  simp_rw [h_expand]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (k : ℝ) ^ 2 - ((M : ℝ) - 1) * (k : ℝ) + (((M : ℝ) - 1) / 2) ^ 2) M,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_cast_sq, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Rotation angle $\phi_l = \frac{\pi}{2} + \frac{(2l - 1)\pi}{L}$ from the global Cartesian
coordinate system to the local coordinate system of sector $l$. -/
noncomputable def sectorAngle (L l : ℕ) : ℝ :=
  Real.pi / 2 + (2 * (l : ℝ) - 1) * Real.pi / (L : ℝ)

/-- Definitional expansion of `sectorAngle`. -/
theorem sectorAngle_def (L l : ℕ) :
    sectorAngle L l = Real.pi / 2 + (2 * (l : ℝ) - 1) * Real.pi / (L : ℝ) := rfl

/-- Rotation matrix $\mathbf{Q}_l = \begin{bmatrix} \cos \phi & -\sin \phi \\
\sin \phi & \cos \phi \end{bmatrix}$ from the global to local coordinate system at angle $\phi$. -/
noncomputable def rotToLocal (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]

/-- Definitional expansion of `rotToLocal`. -/
theorem rotToLocal_def (φ : ℝ) :
    rotToLocal φ = ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] := rfl

/-- Rotation matrix $\mathbf{Q}^{\mathrm{L}}_l = \begin{bmatrix} \cos \phi & \sin \phi \\
-\sin \phi & \cos \phi \end{bmatrix}$ from the local to global coordinate system at angle $\phi$. -/
noncomputable def rotToGlobal (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]]

/-- Definitional expansion of `rotToGlobal`. -/
theorem rotToGlobal_def (φ : ℝ) :
    rotToGlobal φ = ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] := rfl

/-- The local-to-global rotation matrix is the transpose of the global-to-local rotation
matrix: $\mathbf{Q}^{\mathrm{L}}_l = \mathbf{Q}_l^T$. -/
theorem rotToGlobal_eq_transpose_rotToLocal (φ : ℝ) : rotToGlobal φ = (rotToLocal φ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The global-to-local rotation matrix is the transpose of the local-to-global rotation
matrix: $\mathbf{Q}_l = (\mathbf{Q}^{\mathrm{L}}_l)^T$. -/
theorem rotToLocal_eq_transpose_rotToGlobal (φ : ℝ) : rotToLocal φ = (rotToGlobal φ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Bridge to canonical `TauCeti` special linear group rotation: `rotToGlobal φ` equals the
underlying $2 \times 2$ real matrix of `Matrix.SpecialLinearGroup.rotation φ`. -/
theorem rotToGlobal_eq_coe_rotation (φ : ℝ) :
    rotToGlobal φ = (Matrix.SpecialLinearGroup.rotation φ : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Bridge to canonical `TauCeti` special linear group inverse rotation: `rotToLocal φ` equals
the underlying $2 \times 2$ real matrix of `(Matrix.SpecialLinearGroup.rotation φ)⁻¹`. -/
theorem rotToLocal_eq_coe_rotation_inv (φ : ℝ) :
    rotToLocal φ =
      (((Matrix.SpecialLinearGroup.rotation φ)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.rotation_inv, Matrix.SpecialLinearGroup.coe_rotation,
    Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotToLocal]

/-- Orthogonality of the coordinate rotation matrices:
$\mathbf{Q}_l \mathbf{Q}^{\mathrm{L}}_l = \mathbf{I}_2$. -/
theorem rotToLocal_mul_rotToGlobal (φ : ℝ) : rotToLocal φ * rotToGlobal φ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [rotToLocal, rotToGlobal, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne]
  · nlinarith [Real.cos_sq_add_sin_sq φ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq φ]

/-- Orthogonality of the coordinate rotation matrices:
$\mathbf{Q}^{\mathrm{L}}_l \mathbf{Q}_l = \mathbf{I}_2$. -/
theorem rotToGlobal_mul_rotToLocal (φ : ℝ) : rotToGlobal φ * rotToLocal φ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [rotToLocal, rotToGlobal, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne]
  · nlinarith [Real.cos_sq_add_sin_sq φ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq φ]

/-- Action of $\mathbf{Q}^{\mathrm{L}}_l$ on the unit direction vector $\mathbf{u}(\theta)$ shifts
the angle by $\phi$:
$\mathbf{Q}^{\mathrm{L}}(\phi)\mathbf{u}(\theta) = [\cos(\theta - \phi), \sin(\theta - \phi)]^T$. -/
theorem rotToGlobal_mulVec_unitDir (φ θ : ℝ) :
    (rotToGlobal φ).mulVec (unitDir θ) = ![Real.cos (θ - φ), Real.sin (θ - φ)] := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp only [rotToGlobal, unitDir, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring

/-- Geometric inradius factor $\frac{\cos(\pi / L)}{2 \sin(\pi / L)} = \frac{\cot(\pi / L)}{2}$
relating the $M$-element sector width to the distance from the global origin to each sector
center. For $L \ge 2$, the denominator $2 \sin(\pi / L)$ is strictly positive; at $L = 2$ this
factor vanishes without division by zero, and for $L \ge 3$ it equals
$\frac{1}{2 \tan(\pi / L)}$ with $\tan(\pi / L) > 0$. -/
noncomputable def sectorInradiusFactor (L : ℕ) : ℝ :=
  Real.cos (Real.pi / (L : ℝ)) / (2 * Real.sin (Real.pi / (L : ℝ)))

/-- Definitional expansion of `sectorInradiusFactor`. -/
theorem sectorInradiusFactor_def (L : ℕ) :
    sectorInradiusFactor L =
      Real.cos (Real.pi / (L : ℝ)) / (2 * Real.sin (Real.pi / (L : ℝ))) := rfl

/-- For $L \ge 2$, $\sin(\pi / L) > 0$, ensuring that `sectorInradiusFactor L` has a strictly
positive denominator. -/
theorem sin_pi_div_pos {L : ℕ} (hL : 2 ≤ L) : 0 < Real.sin (Real.pi / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h_le : Real.pi / (L : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hL)
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hL_pos) (by linarith [Real.pi_pos])

/-- For $L = 2$ (two back-to-back sectors at the global origin), `sectorInradiusFactor 2 = 0`. -/
@[simp] theorem sectorInradiusFactor_two : sectorInradiusFactor 2 = 0 := by
  unfold sectorInradiusFactor
  push_cast
  rw [Real.cos_pi_div_two, zero_div]

/-- For $L \ge 3$, $\tan(\pi / L) > 0$. -/
theorem tan_pi_div_pos {L : ℕ} (hL : 3 ≤ L) : 0 < Real.tan (Real.pi / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h_pos : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hL_pos
  have h_le : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hL)
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h_pos (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩)

/-- For $L \ge 3$, `sectorInradiusFactor L` is non-negative (strictly positive). -/
theorem sectorInradiusFactor_pos {L : ℕ} (hL : 3 ≤ L) : 0 < sectorInradiusFactor L := by
  unfold sectorInradiusFactor
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h_pos : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hL_pos
  have h_le : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hL)
  have hcos : 0 < Real.cos (Real.pi / (L : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / (L : ℝ)) := sin_pi_div_pos (by omega)
  positivity

/-- For $L \ge 3$, `sectorInradiusFactor L` equals $\frac{1}{2 \tan(\pi / L)}$ with a strictly
positive denominator. -/
theorem sectorInradiusFactor_eq_one_div_two_tan {L : ℕ} (hL : 3 ≤ L) :
    sectorInradiusFactor L = 1 / (2 * Real.tan (Real.pi / (L : ℝ))) := by
  unfold sectorInradiusFactor
  rw [Real.tan_eq_sin_div_cos]
  have hsin : Real.sin (Real.pi / (L : ℝ)) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h_pos : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hL_pos
  have h_le : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hL)
  have hcos : Real.cos (Real.pi / (L : ℝ)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩).ne'
  field_simp [hsin, hcos]

/-- Position $\mathbf{p}_{\mathrm{c}, l} = \frac{M \cot(\pi / L)}{2} [\cos \phi_l, \sin \phi_l]^T$
of the center of sector $l$ in the global Cartesian coordinate system (equal to
$\frac{M}{2 \tan(\pi / L)} [\cos \phi_l, \sin \phi_l]^T$ for $L \ge 3$ and $\mathbf{0}$ at
$L = 2$). -/
noncomputable def sectorCenterGlobal (L M l : ℕ) : Fin 2 → ℝ :=
  ((M : ℝ) * sectorInradiusFactor L) • unitDir (sectorAngle L l)

/-- Definitional expansion of `sectorCenterGlobal`. -/
theorem sectorCenterGlobal_def (L M l : ℕ) :
    sectorCenterGlobal L M l =
      ((M : ℝ) * sectorInradiusFactor L) • unitDir (sectorAngle L l) := rfl

/-- For $L \ge 3$, `sectorCenterGlobal` matches $\frac{M}{2 \tan(\pi / L)} \mathbf{u}(\phi_l)$. -/
theorem sectorCenterGlobal_eq_div_tan {L : ℕ} (hL : 3 ≤ L) (M l : ℕ) :
    sectorCenterGlobal L M l =
      ((M : ℝ) / (2 * Real.tan (Real.pi / (L : ℝ)))) • unitDir (sectorAngle L l) := by
  rw [sectorCenterGlobal_def, sectorInradiusFactor_eq_one_div_two_tan hL, mul_one_div]

/-- Position $\mathbf{p}^{\mathrm{L}}_{0, l} = [-\frac{M \cot(\pi / L)}{2}, 0]^T$ of the global
origin expressed in the local Cartesian coordinate system of sector $l$ (equal to
$[-\frac{M}{2 \tan(\pi / L)}, 0]^T$ for $L \ge 3$). -/
noncomputable def globalOriginInLocal (L M : ℕ) : Fin 2 → ℝ :=
  ![-(M : ℝ) * sectorInradiusFactor L, 0]

/-- Definitional expansion of `globalOriginInLocal`. -/
theorem globalOriginInLocal_def (L M : ℕ) :
    globalOriginInLocal L M = ![-(M : ℝ) * sectorInradiusFactor L, 0] := rfl

/-- The $x$-component of `globalOriginInLocal L M` is
$-M \cdot \mathrm{sectorInradiusFactor}(L)$. -/
@[simp] theorem globalOriginInLocal_zero (L M : ℕ) :
    globalOriginInLocal L M 0 = -(M : ℝ) * sectorInradiusFactor L := rfl

/-- The $y$-component of `globalOriginInLocal L M` is $0$. -/
@[simp] theorem globalOriginInLocal_one (L M : ℕ) : globalOriginInLocal L M 1 = 0 := rfl

/-- For $L \ge 3$, `globalOriginInLocal` equals $[-\frac{M}{2 \tan(\pi / L)}, 0]^T$. -/
theorem globalOriginInLocal_eq_div_tan {L : ℕ} (hL : 3 ≤ L) (M : ℕ) :
    globalOriginInLocal L M = ![-(M : ℝ) / (2 * Real.tan (Real.pi / (L : ℝ))), 0] := by
  rw [globalOriginInLocal_def, sectorInradiusFactor_eq_one_div_two_tan hL, mul_one_div]

/-- Coordinate conversion identity $\mathbf{Q}_l^T (-\mathbf{p}_{\mathrm{c}, l}) =
\mathbf{p}^{\mathrm{L}}_{0, l}$ transforming the negated sector center into the local coordinates
of the global origin. -/
theorem rotToLocal_transpose_neg_sectorCenterGlobal (L M l : ℕ) :
    (rotToLocal (sectorAngle L l))ᵀ.mulVec (-sectorCenterGlobal L M l) =
      globalOriginInLocal L M := by
  rw [← rotToGlobal_eq_transpose_rotToLocal]
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp only [rotToGlobal, sectorCenterGlobal, unitDir, globalOriginInLocal,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · calc Real.cos (sectorAngle L l) *
          -(((M : ℝ) * sectorInradiusFactor L) * Real.cos (sectorAngle L l)) +
        Real.sin (sectorAngle L l) *
          -(((M : ℝ) * sectorInradiusFactor L) * Real.sin (sectorAngle L l))
        = -((M : ℝ) * sectorInradiusFactor L) *
            (Real.cos (sectorAngle L l) ^ 2 + Real.sin (sectorAngle L l) ^ 2) := by ring
      _ = -(M : ℝ) * sectorInradiusFactor L := by
        rw [Real.cos_sq_add_sin_sq, mul_one, neg_mul]
  · ring

/-- For $L \ge 3$, the Euclidean distance $\|\mathbf{p}_{\mathrm{c}, l}\|_2$ from the global origin
to the sector center `sectorCenterGlobal L M l` equals $\frac{M}{2 \tan(\pi / L)}$. -/
theorem norm_sectorCenterGlobal_eq {L : ℕ} (hL : 3 ≤ L) (M l : ℕ) :
    Real.sqrt ((sectorCenterGlobal L M l 0) ^ 2 + (sectorCenterGlobal L M l 1) ^ 2) =
      (M : ℝ) / (2 * Real.tan (Real.pi / (L : ℝ))) := by
  rw [sectorCenterGlobal_eq_div_tan hL]
  set r : ℝ := (M : ℝ) / (2 * Real.tan (Real.pi / (L : ℝ)))
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg M) (mul_pos two_pos (tan_pi_div_pos hL)).le
  have hsq :
      (r * unitDir (sectorAngle L l) 0) ^ 2 + (r * unitDir (sectorAngle L l) 1) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * unitDir_sq_sum (sectorAngle L l)
  change Real.sqrt ((r * unitDir (sectorAngle L l) 0) ^ 2 +
    (r * unitDir (sectorAngle L l) 1) ^ 2) = r
  rw [hsq, Real.sqrt_sq hr_nn]

/-- Counterexample at $L = 3$, $M = 2$ proving that the distance $\|\mathbf{p}_{\mathrm{c}, l}\|_2$
from the global origin to the sector center ($\frac{1}{\sqrt{3}}$) strictly differs from the
reciprocal expression $\frac{2 \tan(\pi / L)}{M}$ ($\sqrt{3}$) printed in Section II.B (line 188).
-/
theorem dist_sectorCenterGlobal_ne_printed_reciprocal :
    Real.sqrt ((sectorCenterGlobal 3 2 1 0) ^ 2 + (sectorCenterGlobal 3 2 1 1) ^ 2) ≠
      2 * Real.tan (Real.pi / (3 : ℝ)) / (2 : ℝ) := by
  rw [norm_sectorCenterGlobal_eq (by decide) 2 1]
  push_cast
  rw [Real.tan_pi_div_three]
  intro h
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h_eq : 1 = (Real.sqrt 3) ^ 2 := by
    calc (1 : ℝ) = (2 : ℝ) / (2 * Real.sqrt 3) * Real.sqrt 3 := by field_simp [h3_pos.ne']
      _ = (2 * Real.sqrt 3 / 2) * Real.sqrt 3 := by rw [h]
      _ = (Real.sqrt 3) ^ 2 := by ring
  rw [Real.sq_sqrt (by norm_num)] at h_eq
  norm_num at h_eq

/-- For general asymmetric counts $M = \max(M_{\mathrm{I}}, M_{\mathrm{S}})$, converting
$-\mathbf{p}_{\mathrm{c}, l}$ via $\mathbf{Q}_l^T$ produces
`globalOriginInLocal L (max M_I M_S)` (agreeing with `globalOriginInLocal L M_S` only when
$M_{\mathrm{S}} = \max(M_{\mathrm{I}}, M_{\mathrm{S}})$). -/
theorem rotToLocal_transpose_neg_sectorCenterGlobal_max (L M_I M_S l : ℕ) :
    (rotToLocal (sectorAngle L l))ᵀ.mulVec (-sectorCenterGlobal L (max M_I M_S) l) =
      globalOriginInLocal L (max M_I M_S) :=
  rotToLocal_transpose_neg_sectorCenterGlobal L (max M_I M_S) l

/-- Counterexample at $L = 4$, $M_{\mathrm{I}} = 6$, $M_{\mathrm{S}} = 4$ showing that for
asymmetric array sizes $\mathbf{Q}_l^T (-\mathbf{p}_{\mathrm{c}, l})$ with $M = \max(M_{\mathrm{I}},
M_{\mathrm{S}}) = 6$ differs from $[-\frac{M_{\mathrm{S}}}{2 \tan(\pi / L)}, 0]^T$ written in
`\label{eq_global_sensor1}` (line 180). -/
theorem rotToLocal_transpose_neg_sectorCenterGlobal_ne_printed_asymmetric (l : ℕ) :
    (rotToLocal (sectorAngle 4 l))ᵀ.mulVec (-sectorCenterGlobal 4 (max 6 4) l) ≠
      globalOriginInLocal 4 4 := by
  rw [rotToLocal_transpose_neg_sectorCenterGlobal_max]
  intro h
  have h0 := congrFun h 0
  simp only [globalOriginInLocal_zero] at h0
  rw [sectorInradiusFactor_eq_one_div_two_tan (by decide)] at h0
  push_cast at h0
  rw [Real.tan_pi_div_four] at h0
  norm_num at h0

/-- Global position matrix $\mathbf{P}_{\mathrm{I/S}, l} = (\mathbf{Q}^{\mathrm{L}}_l)^T
(\mathbf{P}^{\mathrm{L}}_{\mathrm{I/S}} - \mathbf{p}^{\mathrm{L}}_{0, l} \mathbf{1}_M^T)
\in \mathbb{R}^{2 \times M}$ of the $M$ array elements at sector $l$. -/
noncomputable def globalElemPos (L M l : ℕ) : Matrix (Fin 2) (Fin M) ℝ :=
  (rotToGlobal (sectorAngle L l))ᵀ *
    (localElemPos M - Matrix.of (fun i _ ↦ globalOriginInLocal L M i))

/-- Definitional expansion of `globalElemPos`. -/
theorem globalElemPos_def (L M l : ℕ) :
    globalElemPos L M l =
      (rotToGlobal (sectorAngle L l))ᵀ *
        (localElemPos M - Matrix.of (fun i _ ↦ globalOriginInLocal L M i)) := rfl

/-- Projection of the global element position
$[\mathbf{P}_{\mathrm{I/S}, l}^T \mathbf{u}(\theta)]_m$ onto the target unit direction vector
$\mathbf{u}(\theta)$, expressing the phase exponent in terms of the local array coordinate and
sector angle offset $\theta - \phi_l$. -/
theorem globalElemPos_transpose_mulVec_unitDir (L M l : ℕ) (θ : ℝ) (m : Fin M) :
    ((globalElemPos L M l)ᵀ.mulVec (unitDir θ)) m =
      localElemY M m * Real.sin (θ - sectorAngle L l) +
        (M : ℝ) * sectorInradiusFactor L * Real.cos (θ - sectorAngle L l) := by
  unfold globalElemPos
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
    rotToGlobal_mulVec_unitDir]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, localElemPos, globalOriginInLocal]; ring

end Papers.arxiv_2406_15945
