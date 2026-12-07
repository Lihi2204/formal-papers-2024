module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v2), https://arxiv.org/abs/2408.14412v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Thrust Spacecraft Equations of Motion, Orbital Elements, and Transfer Error Vectors

This module formalizes under standard Lean axioms the Cartesian spacecraft equations of motion,
the specific angular momentum and eccentricity vectors, the classical orbital elements (including
the ascending-node quadrant check and short-way-round angular error), the five benchmark transfer
error vectors $\bm{w}_{\mathrm{A}}, \dots, \bm{w}_{\mathrm{E}}$, and the exact time derivatives of
$\bm{h}$ and $\bm{e}$ along powered and unperturbed trajectories from Nicholas P. Nurre, Saeid
Tafazzol, and Ehsan Taheri, *Expanding the Class of Quadratic Control-Lyapunov Functions for
Low-Thrust Trajectory Optimization* (`arXiv:2408.14412v2`).

## Main declarations

* `Papers.arxiv_2408_14412.unitX`, `unitY`, `unitZ`, `inner_vec3_eq`, `norm_sq_vec3_eq`,
  `euclidCross`, `hasDerivAt_euclidean_iff`, and `hasDerivAt_euclidCross`: orthonormal inertial
  frame $\{\hat{\bm{x}}, \hat{\bm{y}}, \hat{\bm{z}}\}$ on `EuclideanSpace ℝ (Fin 3)` and the
  Euclidean cross product with bilinearity, orthogonality, vector triple product, Lagrange
  identity, and Leibniz derivative rule.
* `Papers.arxiv_2408_14412.standardGravityG0`, `SpacecraftParams`, `SpacecraftParams.IsPhysical`,
  `SpacecraftState`, `velocityAccel`, `massRate`, `IsUnitSteering`, and `SatisfiesEOM`: physical
  spacecraft parameters, Cartesian state $\bm{x} = [\bm{r}, \bm{v}, m]^\top$, unit steering sphere
  constraint $\hat{\bm{\alpha}}^\top \hat{\bm{\alpha}} = 1$, and continuous-thrust equations of
  motion.
* `Papers.arxiv_2408_14412.specificAngularMomentumVec`, `eccentricityVec`,
  `eccentricityVec_eq_cross_sub_unit`, and `inner_specificAngularMomentumVec_eccentricityVec`:
  specific angular momentum $\bm{h} = \bm{r} \times \bm{v}$, eccentricity vector $\bm{e}$,
  equivalence with the Laplace--Runge--Lenz cross-product formula, and exact orthogonality
  $\langle \bm{h}, \bm{e} \rangle = 0$.
* `Papers.arxiv_2408_14412.specificAngularMomentumMag`, `eccentricityMag`, `inclination`,
  `lineOfNodesVec`, `raan`, and `shortWayAngularError`: classical orbital elements $h, e, i, \Omega$
  with the $n_y < 0$ quadrant check mapping $\Omega$ into $[0, 2\pi)$ and trigonometric recovery of
  $\cos\Omega, \sin\Omega$, together with $\arccos(\cos\Delta\Omega)$.
* `Papers.arxiv_2408_14412.errorVecA`, `errorVecB`, `errorVecC`, `errorVecD`, `errorVecE`:
  transfer error vectors $\bm{w}_{\mathrm{A}}, \dots, \bm{w}_{\mathrm{E}}$ and exact target
  boundary-condition vanishing equivalences.
* `Papers.arxiv_2408_14412.hasDerivAt_norm_euclidean`,
  `hasDerivAt_specificAngularMomentumVec_along_eom`, `hasDerivAt_eccentricityVec_along_eom`, and
  `hasDerivAt_errorVecE_along_eom`: exact time derivatives of $\bm{h}$, $\bm{e}$, and
  $\bm{w}_{\mathrm{E}}$ along powered trajectories with complete cancellation of two-body Keplerian
  drift terms, yielding exact conservation when $T_{\max} = 0$.

## Source correspondence

* Section "Derivation of the control law and definition of error terms" (`main.tex` lines 142--176):
  - Eq. (5) (`\label{eq: eom}`, lines 144--148): `SpacecraftParams`, `SpacecraftState`,
    `velocityAccel`, `massRate`, `IsUnitSteering`, `SatisfiesEOM`.
  - Eq. (6) (lines 152--155): `specificAngularMomentumVec`, `eccentricityVec`,
    `eccentricityVec_eq_cross_sub_unit`, `inner_specificAngularMomentumVec_eccentricityVec`.
  - Eq. (7) (lines 156--160): `errorVecE`, `errorVecE_eq_zero_iff`.
  - Eq. (8) & line of nodes (lines 162--166): `specificAngularMomentumMag`, `eccentricityMag`,
    `inclination`, `lineOfNodesVec`, `raan`, `raan_mem_Ico`, `cos_raan`, `sin_raan`.
  - Eq. (9) & short-way angular error remark (lines 168--173): `errorVecA`, `errorVecB`,
    `errorVecC`, `errorVecD`, `shortWayAngularError`.
* Section "Results" & Table 1 (`main.tex` line 207, `orbit_transfers_table.tex`): concrete Earth
  and Vesta benchmark parameters in coherent $(\mathrm{km}, \mathrm{kg}, \mathrm{s})$ units
  (`earthMu`, `vestaMu`, `kmConsistentParams`, `caseAParams`) and 3D inclined Keplerian orbit
  non-vacuity and quadrant-check witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped Matrix

/-! ### Inertial Basis and Euclidean Cross Product on $\mathbb{R}^3$ -/

/-- Canonical Euclidean 3-space $\mathbb{R}^3$ equipped with the $L^2$ inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Inertial frame unit basis vector $\hat{\bm{x}} = [1, 0, 0]^\top$ in Euclidean 3-space. -/
noncomputable def unitX : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
/-- Inertial frame unit basis vector $\hat{\bm{y}} = [0, 1, 0]^\top$ in Euclidean 3-space. -/
noncomputable def unitY : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
/-- Inertial frame unit basis vector $\hat{\bm{z}} = [0, 0, 1]^\top$ in Euclidean 3-space. -/
noncomputable def unitZ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem unitX_def : unitX = EuclideanSpace.single 0 1 := by rfl
theorem unitY_def : unitY = EuclideanSpace.single 1 1 := by rfl
theorem unitZ_def : unitZ = EuclideanSpace.single 2 1 := by rfl

@[simp, grind =] theorem unitX_apply_zero : unitX 0 = 1 := by simp [unitX]
@[simp, grind =] theorem unitX_apply_one : unitX 1 = 0 := by simp [unitX]
@[simp, grind =] theorem unitX_apply_two : unitX 2 = 0 := by simp [unitX]
@[simp, grind =] theorem unitY_apply_zero : unitY 0 = 0 := by simp [unitY]
@[simp, grind =] theorem unitY_apply_one : unitY 1 = 1 := by simp [unitY]
@[simp, grind =] theorem unitY_apply_two : unitY 2 = 0 := by simp [unitY]
@[simp, grind =] theorem unitZ_apply_zero : unitZ 0 = 0 := by simp [unitZ]
@[simp, grind =] theorem unitZ_apply_one : unitZ 1 = 0 := by simp [unitZ]
@[simp, grind =] theorem unitZ_apply_two : unitZ 2 = 1 := by simp [unitZ]

/-- The inertial basis vectors $\hat{\bm{x}}, \hat{\bm{y}}, \hat{\bm{z}}$ have unit Euclidean
norm. -/
@[simp, grind =] theorem norm_unitX : ‖unitX‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
@[simp, grind =] theorem norm_unitY : ‖unitY‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 1
@[simp, grind =] theorem norm_unitZ : ‖unitZ‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 2

theorem unitX_ne_zero : unitX ≠ 0 := norm_ne_zero_iff.mp (by simp)
theorem unitY_ne_zero : unitY ≠ 0 := norm_ne_zero_iff.mp (by simp)
theorem unitZ_ne_zero : unitZ ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-- Taking the Euclidean inner product with $\hat{\bm{x}}, \hat{\bm{y}}, \hat{\bm{z}}$ extracts
the corresponding Cartesian coordinate. -/
@[simp, grind =] theorem inner_unitX_left (u : Vec3) : inner ℝ unitX u = u 0 := by
  simp [unitX, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_unitY_left (u : Vec3) : inner ℝ unitY u = u 1 := by
  simp [unitY, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_unitZ_left (u : Vec3) : inner ℝ unitZ u = u 2 := by
  simp [unitZ, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_unitX_right (u : Vec3) : inner ℝ u unitX = u 0 := by
  rw [real_inner_comm, inner_unitX_left]
@[simp, grind =] theorem inner_unitY_right (u : Vec3) : inner ℝ u unitY = u 1 := by
  rw [real_inner_comm, inner_unitY_left]
@[simp, grind =] theorem inner_unitZ_right (u : Vec3) : inner ℝ u unitZ = u 2 := by
  rw [real_inner_comm, inner_unitZ_left]

/-- Coordinate expansion of a vector in `EuclideanSpace ℝ (Fin 3)` along
$\{\hat{\bm{x}}, \hat{\bm{y}}, \hat{\bm{z}}\}$. -/
theorem eq_smul_unitX_add_unitY_add_unitZ (u : EuclideanSpace ℝ (Fin 3)) :
    u = u 0 • unitX + u 1 • unitY + u 2 • unitZ := by ext i; fin_cases i <;> simp

/-- Explicit three-coordinate formula for the Euclidean inner product on $\mathbb{R}^3$. -/
theorem inner_vec3_eq (u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Explicit three-coordinate formula for the squared Euclidean norm on $\mathbb{R}^3$. -/
theorem norm_sq_vec3_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3_eq]; ring

private lemma abs_apply_le_norm_vec3 (u : Vec3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have hsq : u i ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_vec3_eq]; fin_cases i
    · change u 0 ^ 2 ≤ _; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    · change u 1 ^ 2 ≤ _; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
    · change u 2 ^ 2 ≤ _; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  rw [← Real.sqrt_sq_eq_abs (u i), ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

/-- Euclidean cross product $\bm{u} \times \bm{w}$ on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross (u w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w)

theorem euclidCross_def (u w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u w = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) := by rfl

/-- Cartesian coordinates of the Euclidean cross product $\bm{u} \times \bm{w}$. -/
@[simp, grind =] theorem euclidCross_apply_zero (u w : EuclideanSpace ℝ (Fin 3)) :
    (euclidCross u w) 0 = u 1 * w 2 - u 2 * w 1 := by rfl
@[simp, grind =] theorem euclidCross_apply_one (u w : EuclideanSpace ℝ (Fin 3)) :
    (euclidCross u w) 1 = u 2 * w 0 - u 0 * w 2 := by rfl
@[simp, grind =] theorem euclidCross_apply_two (u w : EuclideanSpace ℝ (Fin 3)) :
    (euclidCross u w) 2 = u 0 * w 1 - u 1 * w 0 := by rfl

@[simp, grind =] theorem euclidCross_zero_left (w : Vec3) : euclidCross 0 w = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclidCross_zero_right (u : Vec3) : euclidCross u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Bilinearity of the Euclidean cross product. -/
theorem euclidCross_add_left (u₁ u₂ w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) w = euclidCross u₁ w + euclidCross u₂ w := by
  ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_add_right (u w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (w₁ + w₂) = euclidCross u w₁ + euclidCross u w₂ := by
  ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_smul_left (c : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) w = c • euclidCross u w := by ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_smul_right (c : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • w) = c • euclidCross u w := by ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_neg_left (u w : Vec3) : euclidCross (-u) w = -euclidCross u w := by
  simpa using euclidCross_smul_left (-1) u w
theorem euclidCross_neg_right (u w : Vec3) : euclidCross u (-w) = -euclidCross u w := by
  simpa using euclidCross_smul_right (-1) u w
theorem euclidCross_sub_left (u₁ u₂ w : Vec3) :
    euclidCross (u₁ - u₂) w = euclidCross u₁ w - euclidCross u₂ w := by
  rw [sub_eq_add_neg, euclidCross_add_left, euclidCross_neg_left, ← sub_eq_add_neg]
theorem euclidCross_sub_right (u w₁ w₂ : Vec3) :
    euclidCross u (w₁ - w₂) = euclidCross u w₁ - euclidCross u w₂ := by
  rw [sub_eq_add_neg, euclidCross_add_right, euclidCross_neg_right, ← sub_eq_add_neg]

/-- Antisymmetry of the Euclidean cross product. -/
@[simp, grind =] theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u u = 0 := by ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_comm (u w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u w = -euclidCross w u := by ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality of $\bm{u} \times \bm{w}$ to both factors $\bm{u}$ and $\bm{w}$. -/
@[simp, grind =] theorem inner_euclidCross_left (u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (euclidCross u w) = 0 := by
  rw [inner_vec3_eq]; simp only [euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two]; ring
@[simp, grind =] theorem inner_euclidCross_right (u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ w (euclidCross u w) = 0 := by
  rw [euclidCross_comm, inner_neg_right, inner_euclidCross_left, neg_zero]

/-- Lagrange's identity $\|\bm{u} \times \bm{w}\|^2 = \|\bm{u}\|^2 \|\bm{w}\|^2 -
\langle \bm{u}, \bm{w} \rangle^2$ in Euclidean 3-space. -/
theorem norm_euclidCross_sq (u w : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u w‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ u w ^ 2 := by
  rw [norm_sq_vec3_eq, norm_sq_vec3_eq, norm_sq_vec3_eq, inner_vec3_eq]
  simp only [euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]; ring

/-- Vector triple product identity (BAC-CAB rule)
$\bm{a} \times (\bm{b} \times \bm{c}) = \langle \bm{a}, \bm{c} \rangle \bm{b} -
\langle \bm{a}, \bm{b} \rangle \bm{c}$. -/
theorem euclidCross_euclidCross (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (euclidCross b c) = inner ℝ a c • b - inner ℝ a b • c := by
  ext i; rw [inner_vec3_eq, inner_vec3_eq]; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem euclidCross_unitX_unitY : euclidCross unitX unitY = unitZ := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclidCross_unitY_unitZ : euclidCross unitY unitZ = unitX := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclidCross_unitZ_unitX : euclidCross unitZ unitX = unitY := by
  ext i; fin_cases i <;> simp

/-- Coordinatewise characterization of `HasDerivAt` for curves in `EuclideanSpace ℝ (Fin n)`. -/
theorem hasDerivAt_euclidean_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  simp_rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj _ _ i ∘L ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by ext; simp
  rw [hclm]

/-- Leibniz product rule for differentiating the Euclidean cross product of two time-varying
vectors in $\mathbb{R}^3$. -/
theorem hasDerivAt_euclidCross {u w : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' w' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ euclidCross (u s) (w s))
      (euclidCross u' (w t) + euclidCross (u t) w') t := by
  rw [hasDerivAt_euclidean_iff] at hu hw ⊢
  intro i; fin_cases i
  · change HasDerivAt (fun s ↦ (euclidCross (u s) (w s)) 0)
      ((euclidCross u' (w t) + euclidCross (u t) w') 0) t
    simp only [euclidCross_apply_zero, PiLp.add_apply]
    convert ((hu 1).mul (hw 2)).sub ((hu 2).mul (hw 1)) using 1; ring
  · change HasDerivAt (fun s ↦ (euclidCross (u s) (w s)) 1)
      ((euclidCross u' (w t) + euclidCross (u t) w') 1) t
    simp only [euclidCross_apply_one, PiLp.add_apply]
    convert ((hu 2).mul (hw 0)).sub ((hu 0).mul (hw 2)) using 1; ring
  · change HasDerivAt (fun s ↦ (euclidCross (u s) (w s)) 2)
      ((euclidCross u' (w t) + euclidCross (u t) w') 2) t
    simp only [euclidCross_apply_two, PiLp.add_apply]
    convert ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0)) using 1; ring

/-! ### Spacecraft Parameters, State, and Continuous-Thrust Equations of Motion -/

/-- Standard sea-level gravitational acceleration $g_0 = 9.80665\;\mathrm{m/s^2}$. -/
noncomputable def standardGravityG0 : ℝ := 9.80665
theorem standardGravityG0_def : standardGravityG0 = 9.80665 := by rfl
theorem standardGravityG0_pos : 0 < standardGravityG0 := by rw [standardGravityG0_def]; norm_num

/-- Physical parameters governing a continuous low-thrust spacecraft around a central body:
gravitational parameter $\mu$, maximum thrust $T_{\max}$, specific impulse $I_{\mathrm{sp}}$, and
reference sea-level gravitational acceleration $g_0$. -/
@[ext]
structure SpacecraftParams where
  /-- Gravitational parameter $\mu$ of the central body. -/
  mu : ℝ
  /-- Maximum thrust magnitude $T_{\max}$ of the propulsion system. -/
  tMax : ℝ
  /-- Specific impulse $I_{\mathrm{sp}}$ of the propulsion system. -/
  isp : ℝ
  /-- Standard gravitational acceleration $g_0$ at Earth sea level. -/
  g0 : ℝ

/-- Physical positivity regime $\mu > 0$, $T_{\max} > 0$, $I_{\mathrm{sp}} > 0$, and $g_0 > 0$. -/
def SpacecraftParams.IsPhysical (p : SpacecraftParams) : Prop :=
  0 < p.mu ∧ 0 < p.tMax ∧ 0 < p.isp ∧ 0 < p.g0

@[simp, grind =] theorem SpacecraftParams.isPhysical_iff (p : SpacecraftParams) :
    p.IsPhysical ↔ 0 < p.mu ∧ 0 < p.tMax ∧ 0 < p.isp ∧ 0 < p.g0 := by rfl
theorem SpacecraftParams.IsPhysical.mu_pos {p : SpacecraftParams} (hp : p.IsPhysical) :
    0 < p.mu := hp.1
theorem SpacecraftParams.IsPhysical.mu_ne_zero {p : SpacecraftParams} (hp : p.IsPhysical) :
    p.mu ≠ 0 := hp.1.ne'
theorem SpacecraftParams.IsPhysical.tMax_pos {p : SpacecraftParams} (hp : p.IsPhysical) :
    0 < p.tMax := hp.2.1
theorem SpacecraftParams.IsPhysical.isp_pos {p : SpacecraftParams} (hp : p.IsPhysical) :
    0 < p.isp := hp.2.2.1
theorem SpacecraftParams.IsPhysical.g0_pos {p : SpacecraftParams} (hp : p.IsPhysical) :
    0 < p.g0 := hp.2.2.2

/-- Instantaneous spacecraft state $\bm{x} = [\bm{r}, \bm{v}, m]^\top$. -/
@[ext]
structure SpacecraftState where
  /-- Inertial Cartesian position vector $\bm{r} \in \mathbb{R}^3$. -/
  r : EuclideanSpace ℝ (Fin 3)
  /-- Inertial Cartesian velocity vector $\bm{v} \in \mathbb{R}^3$. -/
  v : EuclideanSpace ℝ (Fin 3)
  /-- Instantaneous spacecraft mass $m \in \mathbb{R}$. -/
  m : ℝ

/-- Inertial translational acceleration
$\dot{\bm{v}} = -\frac{\mu}{\|\bm{r}\|^3}\bm{r} + \frac{T_{\max}}{m}\hat{\bm{\alpha}}$. -/
noncomputable def velocityAccel (p : SpacecraftParams) (r : EuclideanSpace ℝ (Fin 3))
    (m : ℝ) (α : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(p.mu / ‖r‖ ^ 3) • r + (p.tMax / m) • α
theorem velocityAccel_def (p : SpacecraftParams) (r : Vec3) (m : ℝ) (α : Vec3) :
    velocityAccel p r m α = -(p.mu / ‖r‖ ^ 3) • r + (p.tMax / m) • α := by rfl
@[simp, grind =] theorem velocityAccel_of_tMax_eq_zero {p : SpacecraftParams} (ht : p.tMax = 0)
    (r : Vec3) (m : ℝ) (α : Vec3) : velocityAccel p r m α = -(p.mu / ‖r‖ ^ 3) • r := by
  simp [velocityAccel, ht]

/-- Constant propellant mass flow rate $\dot{m} = -\frac{T_{\max}}{I_{\mathrm{sp}} g_0}$. -/
noncomputable def massRate (p : SpacecraftParams) : ℝ := -(p.tMax / (p.isp * p.g0))
theorem massRate_def (p : SpacecraftParams) : massRate p = -(p.tMax / (p.isp * p.g0)) := by rfl
theorem massRate_neg_of_isPhysical {p : SpacecraftParams} (hp : p.IsPhysical) :
    massRate p < 0 := by
  rw [massRate_def, neg_lt_zero]; exact div_pos hp.tMax_pos (mul_pos hp.isp_pos hp.g0_pos)
@[simp, grind =] theorem massRate_of_tMax_eq_zero {p : SpacecraftParams} (ht : p.tMax = 0) :
    massRate p = 0 := by simp [massRate, ht]

/-- Unit-norm thrust steering constraint $\|\hat{\bm{\alpha}}\| = 1$ in Euclidean 3-space. -/
def IsUnitSteering (α : EuclideanSpace ℝ (Fin 3)) : Prop := ‖α‖ = 1
@[simp, grind =] theorem isUnitSteering_iff (α : Vec3) : IsUnitSteering α ↔ ‖α‖ = 1 := by rfl

/-- Equivalence between `IsUnitSteering α` and $\hat{\bm{\alpha}}^\top \hat{\bm{\alpha}} = 1$. -/
theorem isUnitSteering_iff_inner_self_eq_one {α : EuclideanSpace ℝ (Fin 3)} :
    IsUnitSteering α ↔ inner ℝ α α = 1 := by
  rw [isUnitSteering_iff, real_inner_self_eq_norm_sq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  have habs : |‖α‖| = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 ^ 2 := by simpa using h
    simpa using congrArg Real.sqrt hsq
  rwa [abs_of_nonneg (norm_nonneg α)] at habs

/-- Equivalence between `IsUnitSteering α` and membership on $S^2 \subset \mathbb{R}^3$. -/
theorem isUnitSteering_iff_mem_sphere {α : EuclideanSpace ℝ (Fin 3)} :
    IsUnitSteering α ↔ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp [IsUnitSteering]

theorem IsUnitSteering.ne_zero {α : Vec3} (hα : IsUnitSteering α) : α ≠ 0 := by
  intro h0; have : ‖α‖ = 1 := hα; simp [h0] at this
theorem isUnitSteering_unitX : IsUnitSteering unitX := norm_unitX
theorem isUnitSteering_unitY : IsUnitSteering unitY := norm_unitY
theorem isUnitSteering_unitZ : IsUnitSteering unitZ := norm_unitZ
theorem isUnitSteering_inv_norm_smul {v : Vec3} (hv : v ≠ 0) : IsUnitSteering (‖v‖⁻¹ • v) := by
  rw [isUnitSteering_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Pointwise differential predicate stating that $(\bm{r}(s), \bm{v}(s), m(s))$ with steering
$\hat{\bm{\alpha}}(s)$ satisfies the continuous-thrust spacecraft equations of motion at $t$. -/
def SatisfiesEOM (p : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (m : ℝ → ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt r (v t) t ∧
    HasDerivAt v (velocityAccel p (r t) (m t) (α t)) t ∧
    HasDerivAt m (massRate p) t

@[simp, grind =] theorem satisfiesEOM_iff (p : SpacecraftParams)
    (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SatisfiesEOM p r v m α t ↔
      HasDerivAt r (v t) t ∧
        HasDerivAt v (velocityAccel p (r t) (m t) (α t)) t ∧
        HasDerivAt m (massRate p) t := by rfl

/-! ### Specific Angular Momentum $\bm{h}$, Eccentricity Vector $\bm{e}$, and Orbital Elements -/

/-- Specific angular momentum vector $\bm{h} = \bm{r} \times \bm{v}$. -/
noncomputable def specificAngularMomentumVec (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclidCross r v

theorem specificAngularMomentumVec_def (r v : Vec3) :
    specificAngularMomentumVec r v = euclidCross r v := by rfl

@[simp, grind =] theorem inner_left_specificAngularMomentumVec (r v : Vec3) :
    inner ℝ r (specificAngularMomentumVec r v) = 0 := inner_euclidCross_left r v
@[simp, grind =] theorem inner_right_specificAngularMomentumVec (r v : Vec3) :
    inner ℝ v (specificAngularMomentumVec r v) = 0 := inner_euclidCross_right r v

/-- Eccentricity vector
$\bm{e} = \frac{1}{\mu}\left[\left(\|\bm{v}\|^2 - \frac{\mu}{\|\bm{r}\|}\right)\bm{r} -
\langle \bm{r}, \bm{v} \rangle \bm{v}\right]$. -/
noncomputable def eccentricityVec (mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / mu) • ((‖v‖ ^ 2 - mu / ‖r‖) • r - inner ℝ r v • v)

theorem eccentricityVec_def (mu : ℝ) (r v : Vec3) :
    eccentricityVec mu r v = (1 / mu) • ((‖v‖ ^ 2 - mu / ‖r‖) • r - inner ℝ r v • v) := by rfl

/-- Equivalence between the expanded inner-product formula for $\bm{e}$ and the classical
cross-product Laplace--Runge--Lenz formula
$\bm{e} = \frac{1}{\mu}(\bm{v} \times \bm{h}) - \frac{\bm{r}}{\|\bm{r}\|}$ for $\mu \neq 0$ and
$\bm{r} \neq \bm{0}$. -/
theorem eccentricityVec_eq_cross_sub_unit {mu : ℝ} (hmu : mu ≠ 0)
    {r v : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    eccentricityVec mu r v =
      (1 / mu) • euclidCross v (specificAngularMomentumVec r v) - (1 / ‖r‖) • r := by
  have hr_norm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [eccentricityVec_def, specificAngularMomentumVec_def, euclidCross_euclidCross,
    real_inner_self_eq_norm_sq, real_inner_comm v r]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hmu, hr_norm]; ring

/-- Exact orthogonality $\langle \bm{h}, \bm{e} \rangle = 0$ between the specific angular momentum
vector and the eccentricity vector, reflecting the dimensional constraint that $(\bm{h}, \bm{e})$
spans five independent orbital degrees of freedom rather than six. -/
@[simp, grind =]
theorem inner_specificAngularMomentumVec_eccentricityVec (mu : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (specificAngularMomentumVec r v) (eccentricityVec mu r v) = 0 := by
  rw [eccentricityVec_def, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
  rw [real_inner_comm r (specificAngularMomentumVec r v),
    real_inner_comm v (specificAngularMomentumVec r v),
    inner_left_specificAngularMomentumVec, inner_right_specificAngularMomentumVec]
  ring

/-- Specific angular momentum magnitude $h = \|\bm{h}\|$ and eccentricity magnitude
$e = \|\bm{e}\|$. -/
noncomputable def specificAngularMomentumMag (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖specificAngularMomentumVec r v‖
theorem specificAngularMomentumMag_def (r v : Vec3) :
    specificAngularMomentumMag r v = ‖specificAngularMomentumVec r v‖ := by rfl
theorem specificAngularMomentumMag_nonneg (r v : Vec3) :
    0 ≤ specificAngularMomentumMag r v := norm_nonneg _

/-- Orbital eccentricity magnitude $e = \|\bm{e}\| \ge 0$. -/
noncomputable def eccentricityMag (mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖eccentricityVec mu r v‖
theorem eccentricityMag_def (mu : ℝ) (r v : Vec3) :
    eccentricityMag mu r v = ‖eccentricityVec mu r v‖ := by rfl
theorem eccentricityMag_nonneg (mu : ℝ) (r v : Vec3) :
    0 ≤ eccentricityMag mu r v := norm_nonneg _

/-- Orbital inclination $i = \arccos(h_z / h) \in [0, \pi]$. -/
noncomputable def inclination (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos ((specificAngularMomentumVec r v) 2 / specificAngularMomentumMag r v)
theorem inclination_def (r v : Vec3) :
    inclination r v =
      Real.arccos ((specificAngularMomentumVec r v) 2 / specificAngularMomentumMag r v) := by rfl
theorem inclination_mem_Icc (r v : EuclideanSpace ℝ (Fin 3)) :
    inclination r v ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- For any non-degenerate angular momentum vector $\bm{h} \neq \bm{0}$, $\cos i = h_z / h$. -/
theorem cos_inclination {r v : EuclideanSpace ℝ (Fin 3)}
    (hh : specificAngularMomentumVec r v ≠ 0) :
    Real.cos (inclination r v) =
      (specificAngularMomentumVec r v) 2 / specificAngularMomentumMag r v := by
  rw [inclination_def, specificAngularMomentumMag_def]
  have hpos : 0 < ‖specificAngularMomentumVec r v‖ := norm_pos_iff.mpr hh
  rcases abs_le.mp (abs_apply_le_norm_vec3 (specificAngularMomentumVec r v) 2) with ⟨hlo, hhi⟩
  exact Real.cos_arccos ((le_div_iff₀ hpos).mpr (by linarith))
    ((div_le_iff₀ hpos).mpr (by linarith))

/-- Ascending line-of-nodes vector $\bm{n} = \hat{\bm{z}} \times \bm{h} = [-h_y, h_x, 0]^\top$. -/
noncomputable def lineOfNodesVec (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := euclidCross unitZ (specificAngularMomentumVec r v)
theorem lineOfNodesVec_def (r v : Vec3) :
    lineOfNodesVec r v = euclidCross unitZ (specificAngularMomentumVec r v) := by rfl
@[simp, grind =] theorem lineOfNodesVec_apply_zero (r v : EuclideanSpace ℝ (Fin 3)) :
    (lineOfNodesVec r v) 0 = -(specificAngularMomentumVec r v) 1 := by simp [lineOfNodesVec]
@[simp, grind =] theorem lineOfNodesVec_apply_one (r v : EuclideanSpace ℝ (Fin 3)) :
    (lineOfNodesVec r v) 1 = (specificAngularMomentumVec r v) 0 := by simp [lineOfNodesVec]
@[simp, grind =] theorem lineOfNodesVec_apply_two (r v : EuclideanSpace ℝ (Fin 3)) :
    (lineOfNodesVec r v) 2 = 0 := by simp [lineOfNodesVec]

/-- Pythagorean decomposition $\|\bm{n}\|^2 + h_z^2 = h^2$. -/
theorem norm_lineOfNodesVec_sq_add_sq (r v : EuclideanSpace ℝ (Fin 3)) :
    ‖lineOfNodesVec r v‖ ^ 2 + (specificAngularMomentumVec r v) 2 ^ 2 =
      specificAngularMomentumMag r v ^ 2 := by
  rw [specificAngularMomentumMag_def, norm_sq_vec3_eq (lineOfNodesVec r v),
    norm_sq_vec3_eq (specificAngularMomentumVec r v)]
  simp only [lineOfNodesVec_apply_zero, lineOfNodesVec_apply_one, lineOfNodesVec_apply_two]; ring

/-- For $\bm{h} \neq \bm{0}$, $\sin i = \|\bm{n}\| / h$. -/
theorem sin_inclination {r v : EuclideanSpace ℝ (Fin 3)}
    (hh : specificAngularMomentumVec r v ≠ 0) :
    Real.sin (inclination r v) = ‖lineOfNodesVec r v‖ / specificAngularMomentumMag r v := by
  have hpos : 0 < specificAngularMomentumMag r v := norm_pos_iff.mpr hh
  rw [inclination_def, Real.sin_arccos]
  have hpyth := norm_lineOfNodesVec_sq_add_sq r v
  have h1 : 1 - ((specificAngularMomentumVec r v) 2 / specificAngularMomentumMag r v) ^ 2 =
      (‖lineOfNodesVec r v‖ / specificAngularMomentumMag r v) ^ 2 := by
    field_simp [hpos.ne']; linarith
  rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg _) hpos.le)]

/-- Right ascension of the ascending node (RAAN) with $n_y < 0$ quadrant check. -/
noncomputable def raan (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let n := lineOfNodesVec r v
  let ω0 := Real.arccos (inner ℝ unitX n / (‖unitX‖ * ‖n‖))
  if n 1 < 0 then 2 * Real.pi - ω0 else ω0
theorem raan_def (r v : Vec3) :
    raan r v =
      let n := lineOfNodesVec r v
      let ω0 := Real.arccos (inner ℝ unitX n / (‖unitX‖ * ‖n‖))
      if n 1 < 0 then 2 * Real.pi - ω0 else ω0 := by rfl

/-- When $\bm{n} \neq \bm{0}$, the quadrant-checked RAAN lies strictly in $[0, 2\pi)$. -/
theorem raan_mem_Ico {r v : EuclideanSpace ℝ (Fin 3)} (hn : lineOfNodesVec r v ≠ 0) :
    raan r v ∈ Set.Ico 0 (2 * Real.pi) := by
  have hn_pos : 0 < ‖lineOfNodesVec r v‖ := norm_pos_iff.mpr hn
  have hn_sq : ‖lineOfNodesVec r v‖ ^ 2 =
      (lineOfNodesVec r v) 0 ^ 2 + (lineOfNodesVec r v) 1 ^ 2 := by rw [norm_sq_vec3_eq]; simp
  rw [raan_def]; dsimp only; rw [inner_unitX_left, norm_unitX, one_mul]
  split_ifs with hny
  · refine ⟨by linarith [Real.arccos_le_pi ((lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖),
        Real.pi_pos], ?_⟩
    have hlt : (lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖ < 1 := by
      rw [div_lt_one hn_pos]; by_contra hge; push Not at hge
      have hsq_ge : ‖lineOfNodesVec r v‖ ^ 2 ≤ (lineOfNodesVec r v) 0 ^ 2 := by nlinarith [hn_pos]
      linarith [sq_pos_of_neg hny]
    linarith [Real.arccos_pos.mpr hlt]
  · exact ⟨Real.arccos_nonneg _,
      by linarith [Real.arccos_le_pi ((lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖), Real.pi_pos]⟩

/-- For $\bm{n} \neq \bm{0}$, $\cos\Omega = n_x / \|\bm{n}\|$. -/
theorem cos_raan {r v : EuclideanSpace ℝ (Fin 3)} (hn : lineOfNodesVec r v ≠ 0) :
    Real.cos (raan r v) = (lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖ := by
  have hn_pos : 0 < ‖lineOfNodesVec r v‖ := norm_pos_iff.mpr hn
  rcases abs_le.mp (abs_apply_le_norm_vec3 (lineOfNodesVec r v) 0) with ⟨hlo, hhi⟩
  have hlo' : -1 ≤ (lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖ :=
    (le_div_iff₀ hn_pos).mpr (by linarith)
  have hhi' : (lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖ ≤ 1 :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  rw [raan_def]; dsimp only; rw [inner_unitX_left, norm_unitX, one_mul]
  split_ifs with hny
  · rw [Real.cos_two_pi_sub, Real.cos_arccos hlo' hhi']
  · exact Real.cos_arccos hlo' hhi'

/-- For $\bm{n} \neq \bm{0}$, $\sin\Omega = n_y / \|\bm{n}\|$. -/
theorem sin_raan {r v : EuclideanSpace ℝ (Fin 3)} (hn : lineOfNodesVec r v ≠ 0) :
    Real.sin (raan r v) = (lineOfNodesVec r v) 1 / ‖lineOfNodesVec r v‖ := by
  have hn_pos : 0 < ‖lineOfNodesVec r v‖ := norm_pos_iff.mpr hn
  have hn_sq : ‖lineOfNodesVec r v‖ ^ 2 =
      (lineOfNodesVec r v) 0 ^ 2 + (lineOfNodesVec r v) 1 ^ 2 := by rw [norm_sq_vec3_eq]; simp
  have hrad : 1 - ((lineOfNodesVec r v) 0 / ‖lineOfNodesVec r v‖) ^ 2 =
      ((lineOfNodesVec r v) 1 / ‖lineOfNodesVec r v‖) ^ 2 := by field_simp [hn_pos.ne']; linarith
  rw [raan_def]; dsimp only; rw [inner_unitX_left, norm_unitX, one_mul]
  split_ifs with hny
  · rw [Real.sin_two_pi_sub, Real.sin_arccos, hrad, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hn_pos, abs_of_neg hny, neg_div, neg_neg]
  · push Not at hny
    rw [Real.sin_arccos, hrad, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn_pos,
      abs_of_nonneg hny]

/-- Short-way-round angular error $\arccos(\cos\Delta\Omega) \in [0, \pi]$. -/
noncomputable def shortWayAngularError (ΔΩ : ℝ) : ℝ := Real.arccos (Real.cos ΔΩ)
theorem shortWayAngularError_def (ΔΩ : ℝ) :
    shortWayAngularError ΔΩ = Real.arccos (Real.cos ΔΩ) := by rfl
theorem shortWayAngularError_mem_Icc (ΔΩ : ℝ) :
    shortWayAngularError ΔΩ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
@[simp, grind =] theorem shortWayAngularError_neg (ΔΩ : ℝ) :
    shortWayAngularError (-ΔΩ) = shortWayAngularError ΔΩ := by
  simp [shortWayAngularError, Real.cos_neg]
@[simp, grind =] theorem shortWayAngularError_add_two_pi (ΔΩ : ℝ) :
    shortWayAngularError (ΔΩ + 2 * Real.pi) = shortWayAngularError ΔΩ := by
  simp [shortWayAngularError, Real.cos_add_two_pi]

/-- On $[-\pi, \pi]$, `shortWayAngularError ΔΩ = |ΔΩ|`. -/
theorem shortWayAngularError_eq_abs_of_mem_Icc {ΔΩ : ℝ}
    (hΔΩ : ΔΩ ∈ Set.Icc (-Real.pi) Real.pi) :
    shortWayAngularError ΔΩ = |ΔΩ| := by
  rcases hΔΩ with ⟨hlo, hhi⟩; rw [shortWayAngularError_def]
  rcases le_or_gt 0 ΔΩ with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg]; exact Real.arccos_cos hnonneg hhi
  · rw [abs_of_neg hneg, ← Real.cos_neg]; exact Real.arccos_cos (by linarith) (by linarith)

@[simp, grind =] theorem shortWayAngularError_eq_zero_iff {ΔΩ : ℝ} :
    shortWayAngularError ΔΩ = 0 ↔ Real.cos ΔΩ = 1 := by
  rw [shortWayAngularError_def, Real.arccos_eq_zero]
  exact ⟨fun h ↦ le_antisymm (Real.cos_le_one ΔΩ) h, fun h ↦ h.ge⟩

/-! ### Benchmark Orbit-Transfer Error Vectors $\bm{w}_{\mathrm{A}}, \dots, \bm{w}_{\mathrm{E}}$ -/

/-- Transfer error vector $\bm{w}_{\mathrm{A}} = [h - h_{\mathrm{T}}, e - e_{\mathrm{T}}]^\top$
for Case A. -/
noncomputable def errorVecA (hT eT mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT]

/-- Transfer error vector $\bm{w}_{\mathrm{B}} =
[h - h_{\mathrm{T}}, e - e_{\mathrm{T}}, i - i_{\mathrm{T}}]^\top$ for Case B. -/
noncomputable def errorVecB (hT eT iT mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT, inclination r v - iT]

/-- Transfer error vector $\bm{w}_{\mathrm{C}} = [h - h_{\mathrm{T}}, e - e_{\mathrm{T}}]^\top$
for Case C. -/
noncomputable def errorVecC (hT eT mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT]

/-- Transfer error vector $\bm{w}_{\mathrm{D}} =
[h - h_{\mathrm{T}}, e - e_{\mathrm{T}}, i - i_{\mathrm{T}}, \Omega - \Omega_{\mathrm{T}}]^\top$
for Case D. -/
noncomputable def errorVecD (hT eT iT ΩT mu : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT,
    inclination r v - iT, raan r v - ΩT]

/-- Transfer error vector $\bm{w}_{\mathrm{E}} =
[\bm{h} - \bm{h}_{\mathrm{T}}, \bm{e} - \bm{e}_{\mathrm{T}}]^\top \in \mathbb{R}^6$ for Case E. -/
noncomputable def errorVecE (hT eT : EuclideanSpace ℝ (Fin 3)) (mu : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ :=
  Fin.append (fun k ↦ (specificAngularMomentumVec r v - hT) k)
    (fun k ↦ (eccentricityVec mu r v - eT) k)

theorem errorVecA_def (hT eT mu : ℝ) (r v : Vec3) :
    errorVecA hT eT mu r v =
      ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT] := by rfl
theorem errorVecB_def (hT eT iT mu : ℝ) (r v : Vec3) :
    errorVecB hT eT iT mu r v =
      ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT,
        inclination r v - iT] := by rfl
theorem errorVecC_def (hT eT mu : ℝ) (r v : Vec3) :
    errorVecC hT eT mu r v =
      ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT] := by rfl
theorem errorVecC_eq_errorVecA (hT eT mu : ℝ) (r v : Vec3) :
    errorVecC hT eT mu r v = errorVecA hT eT mu r v := by rfl
theorem errorVecD_def (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    errorVecD hT eT iT ΩT mu r v =
      ![specificAngularMomentumMag r v - hT, eccentricityMag mu r v - eT,
        inclination r v - iT, raan r v - ΩT] := by rfl
theorem errorVecE_def (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    errorVecE hT eT mu r v =
      Fin.append (fun k ↦ (specificAngularMomentumVec r v - hT) k)
        (fun k ↦ (eccentricityVec mu r v - eT) k) := by rfl

@[simp, grind =] theorem errorVecA_apply_zero (hT eT mu : ℝ) (r v : Vec3) :
    errorVecA hT eT mu r v 0 = specificAngularMomentumMag r v - hT := by rfl
@[simp, grind =] theorem errorVecA_apply_one (hT eT mu : ℝ) (r v : Vec3) :
    errorVecA hT eT mu r v 1 = eccentricityMag mu r v - eT := by rfl
@[simp, grind =] theorem errorVecB_apply_zero (hT eT iT mu : ℝ) (r v : Vec3) :
    errorVecB hT eT iT mu r v 0 = specificAngularMomentumMag r v - hT := by rfl
@[simp, grind =] theorem errorVecB_apply_one (hT eT iT mu : ℝ) (r v : Vec3) :
    errorVecB hT eT iT mu r v 1 = eccentricityMag mu r v - eT := by rfl
@[simp, grind =] theorem errorVecB_apply_two (hT eT iT mu : ℝ) (r v : Vec3) :
    errorVecB hT eT iT mu r v 2 = inclination r v - iT := by rfl
@[simp, grind =] theorem errorVecC_apply_zero (hT eT mu : ℝ) (r v : Vec3) :
    errorVecC hT eT mu r v 0 = specificAngularMomentumMag r v - hT := by rfl
@[simp, grind =] theorem errorVecC_apply_one (hT eT mu : ℝ) (r v : Vec3) :
    errorVecC hT eT mu r v 1 = eccentricityMag mu r v - eT := by rfl
@[simp, grind =] theorem errorVecD_apply_zero (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    errorVecD hT eT iT ΩT mu r v 0 = specificAngularMomentumMag r v - hT := by rfl
@[simp, grind =] theorem errorVecD_apply_one (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    errorVecD hT eT iT ΩT mu r v 1 = eccentricityMag mu r v - eT := by rfl
@[simp, grind =] theorem errorVecD_apply_two (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    errorVecD hT eT iT ΩT mu r v 2 = inclination r v - iT := by rfl
@[simp, grind =] theorem errorVecD_apply_three (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    errorVecD hT eT iT ΩT mu r v 3 = raan r v - ΩT := by rfl

theorem errorVecE_castAdd (hT eT : Vec3) (mu : ℝ) (r v : Vec3) (k : Fin 3) :
    errorVecE hT eT mu r v (Fin.castAdd 3 k) = (specificAngularMomentumVec r v - hT) k := by
  rw [errorVecE_def, Fin.append_left]
theorem errorVecE_natAdd (hT eT : Vec3) (mu : ℝ) (r v : Vec3) (k : Fin 3) :
    errorVecE hT eT mu r v (Fin.natAdd 3 k) = (eccentricityVec mu r v - eT) k := by
  rw [errorVecE_def, Fin.append_right]

/-- Case A error vector vanishes if and only if instantaneous $(h, e)$ matches $(h_{\mathrm{T}},
e_{\mathrm{T}})$. -/
@[simp, grind =] theorem errorVecA_eq_zero_iff {hT eT mu : ℝ} {r v : EuclideanSpace ℝ (Fin 3)} :
    errorVecA hT eT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [errorVecA_apply_zero, errorVecA_apply_one, Pi.zero_apply, sub_eq_zero] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨hh, he⟩; ext i; fin_cases i <;> simp [hh, he]

/-- Case B error vector vanishes if and only if instantaneous $(h, e, i)$ matches
$(h_{\mathrm{T}}, e_{\mathrm{T}}, i_{\mathrm{T}})$. -/
@[simp, grind =] theorem errorVecB_eq_zero_iff {hT eT iT mu : ℝ} {r v : EuclideanSpace ℝ (Fin 3)} :
    errorVecB hT eT iT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧
        eccentricityMag mu r v = eT ∧ inclination r v = iT := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [errorVecB_apply_zero, errorVecB_apply_one, errorVecB_apply_two,
      Pi.zero_apply, sub_eq_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨hh, he, hi⟩; ext k; fin_cases k <;> simp [hh, he, hi]

/-- Case C error vector vanishes if and only if instantaneous $(h, e)$ matches $(h_{\mathrm{T}},
e_{\mathrm{T}})$. -/
@[simp, grind =] theorem errorVecC_eq_zero_iff {hT eT mu : ℝ} {r v : EuclideanSpace ℝ (Fin 3)} :
    errorVecC hT eT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT :=
  errorVecA_eq_zero_iff

/-- Case D error vector vanishes if and only if instantaneous $(h, e, i, \Omega)$ matches
$(h_{\mathrm{T}}, e_{\mathrm{T}}, i_{\mathrm{T}}, \Omega_{\mathrm{T}})$. -/
@[simp, grind =] theorem errorVecD_eq_zero_iff {hT eT iT ΩT mu : ℝ}
    {r v : EuclideanSpace ℝ (Fin 3)} :
    errorVecD hT eT iT ΩT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT ∧
        inclination r v = iT ∧ raan r v = ΩT := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3
    simp only [errorVecD_apply_zero, errorVecD_apply_one, errorVecD_apply_two,
      errorVecD_apply_three, Pi.zero_apply, sub_eq_zero] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨hh, he, hi, hΩ⟩; ext k; fin_cases k <;> simp [hh, he, hi, hΩ]

/-- Case E error vector vanishes if and only if the instantaneous vectors $(\bm{h}, \bm{e})$ equal
$(\bm{h}_{\mathrm{T}}, \bm{e}_{\mathrm{T}})$. -/
@[simp, grind =] theorem errorVecE_eq_zero_iff {hT eT : EuclideanSpace ℝ (Fin 3)} {mu : ℝ}
    {r v : EuclideanSpace ℝ (Fin 3)} :
    errorVecE hT eT mu r v = 0 ↔
      specificAngularMomentumVec r v = hT ∧ eccentricityVec mu r v = eT := by
  constructor
  · intro h; refine ⟨?_, ?_⟩
    · ext k; have hk := congrFun h (Fin.castAdd 3 k)
      rwa [errorVecE_castAdd, Pi.zero_apply, PiLp.sub_apply, sub_eq_zero] at hk
    · ext k; have hk := congrFun h (Fin.natAdd 3 k)
      rwa [errorVecE_natAdd, Pi.zero_apply, PiLp.sub_apply, sub_eq_zero] at hk
  · rintro ⟨hh, he⟩; ext j
    refine Fin.addCases (m := 3) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) j
    · rw [errorVecE_castAdd, hh, sub_self, PiLp.zero_apply, Pi.zero_apply]
    · rw [errorVecE_natAdd, he, sub_self, PiLp.zero_apply, Pi.zero_apply]

/-! ### Exact Time Derivatives of $\bm{h}$ and $\bm{e}$ Along the Equations of Motion -/

/-- Time derivative of the Euclidean norm $\|\bm{r}(s)\|$ at a non-collision point
$\bm{r}(t) \neq \bm{0}$: $\frac{d}{dt}\|\bm{r}(t)\| = \frac{\langle \bm{r}(t), \dot{\bm{r}}(t)
\rangle}{\|\bm{r}(t)\|}$. -/
theorem hasDerivAt_norm_euclidean {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hr : HasDerivAt r r' t) (h0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ ‖r s‖) (inner ℝ (r t) r' / ‖r t‖) t := by
  have hpos : 0 < ‖r t‖ := norm_pos_iff.mpr h0
  have hsqrt := hr.norm_sq.sqrt (pow_ne_zero 2 hpos.ne')
  have heq : (fun s ↦ √(‖r s‖ ^ 2)) = fun s ↦ ‖r s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg (r s))
  rw [heq, Real.sqrt_sq hpos.le, mul_div_mul_left _ _ two_ne_zero] at hsqrt
  exact hsqrt

/-- Exact time derivative of the specific angular momentum vector $\bm{h} = \bm{r} \times \bm{v}$
along any trajectory satisfying the continuous-thrust equations of motion:
$\dot{\bm{h}} = \frac{T_{\max}}{m(t)}(\bm{r}(t) \times \hat{\bm{\alpha}}(t))$, with identical
cancellation of the central Keplerian gravity term. -/
theorem hasDerivAt_specificAngularMomentumVec_along_eom {p : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (heom : SatisfiesEOM p r v m α t) :
    HasDerivAt (fun s ↦ specificAngularMomentumVec (r s) (v s))
      ((p.tMax / m t) • euclidCross (r t) (α t)) t := by
  rcases heom with ⟨hr_d, hv_d, _⟩
  have hraw := hasDerivAt_euclidCross hr_d hv_d
  have hsimp : euclidCross (v t) (v t) +
      euclidCross (r t) (velocityAccel p (r t) (m t) (α t)) =
      (p.tMax / m t) • euclidCross (r t) (α t) := by
    rw [euclidCross_self, zero_add, velocityAccel_def, euclidCross_add_right,
      euclidCross_smul_right, euclidCross_self, smul_zero, zero_add, euclidCross_smul_right]
  simpa only [specificAngularMomentumVec_def, hsimp] using hraw

/-- Exact time derivative of the eccentricity vector $\bm{e}$ along any non-collision trajectory
($\bm{r}(t) \neq \bm{0}$, $\mu \neq 0$) satisfying the continuous-thrust equations of motion: all
two-body Keplerian drift terms cancel identically, leaving
$\dot{\bm{e}} = \frac{T_{\max}}{\mu\,m(t)}\bigl(2\langle \bm{v}, \hat{\bm{\alpha}} \rangle \bm{r} -
\langle \bm{r}, \hat{\bm{\alpha}} \rangle \bm{v} - \langle \bm{r}, \bm{v} \rangle
\hat{\bm{\alpha}}\bigr)$. -/
theorem hasDerivAt_eccentricityVec_along_eom {p : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0) :
    HasDerivAt (fun s ↦ eccentricityVec p.mu (r s) (v s))
      ((p.tMax / (p.mu * m t)) •
        ((2 * inner ℝ (v t) (α t)) • r t -
          inner ℝ (r t) (α t) • v t -
          inner ℝ (r t) (v t) • α t)) t := by
  rcases heom with ⟨hr_d, hv_d, _⟩
  have hr_norm : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hv_sq := hv_d.norm_sq
  have hr_div := (hasDerivAt_const t p.mu).div (hasDerivAt_norm_euclidean hr_d hr) hr_norm
  have hterm1 := (hv_sq.sub hr_div).smul hr_d
  have hterm2 := (hr_d.inner ℝ hv_d).smul hv_d
  have hcomb : HasDerivAt (fun s ↦ eccentricityVec p.mu (r s) (v s)) _ t :=
    (hterm1.sub hterm2).const_smul (1 / p.mu)
  convert hcomb using 1
  have hrr : inner ℝ (r t) (r t) = ‖r t‖ ^ 2 := real_inner_self_eq_norm_sq (r t)
  have hvv : inner ℝ (v t) (v t) = ‖v t‖ ^ 2 := real_inner_self_eq_norm_sq (v t)
  have hvr : inner ℝ (v t) (r t) = inner ℝ (r t) (v t) := real_inner_comm (r t) (v t)
  rw [velocityAccel_def]
  simp only [inner_add_right, inner_smul_right, hrr, hvv, hvr, Pi.sub_apply, Pi.div_apply]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hmu, hr_norm]; ring

/-- Conservation of the specific angular momentum vector $\dot{\bm{h}} = \bm{0}$ along unperturbed
two-body Keplerian trajectories ($T_{\max} = 0$). -/
theorem hasDerivAt_specificAngularMomentumVec_keplerian {p : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (heom : SatisfiesEOM p r v m α t) (htMax : p.tMax = 0) :
    HasDerivAt (fun s ↦ specificAngularMomentumVec (r s) (v s)) 0 t := by
  simpa [htMax] using hasDerivAt_specificAngularMomentumVec_along_eom heom

/-- Conservation of the eccentricity (Laplace--Runge--Lenz) vector $\dot{\bm{e}} = \bm{0}$ along
unperturbed non-collision two-body Keplerian trajectories ($T_{\max} = 0$, $\bm{r}(t) \neq \bm{0}$,
$\mu \neq 0$). -/
theorem hasDerivAt_eccentricityVec_keplerian {p : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0)
    (htMax : p.tMax = 0) :
    HasDerivAt (fun s ↦ eccentricityVec p.mu (r s) (v s)) 0 t := by
  simpa [htMax] using hasDerivAt_eccentricityVec_along_eom heom hr hmu

/-- Componentwise time derivative of the 6D Case E transfer error vector $\bm{w}_{\mathrm{E}}$
along a trajectory satisfying `SatisfiesEOM`. -/
theorem hasDerivAt_errorVecE_along_eom {p : SpacecraftParams}
    {hT eT : EuclideanSpace ℝ (Fin 3)}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0) :
    HasDerivAt (fun s ↦ errorVecE hT eT p.mu (r s) (v s))
      (Fin.append
        (fun k ↦ ((p.tMax / m t) • euclidCross (r t) (α t)) k)
        (fun k ↦ ((p.tMax / (p.mu * m t)) •
          ((2 * inner ℝ (v t) (α t)) • r t -
            inner ℝ (r t) (α t) • v t -
            inner ℝ (r t) (v t) • α t)) k)) t := by
  have hh := hasDerivAt_euclidean_iff.mp (hasDerivAt_specificAngularMomentumVec_along_eom heom)
  have he := hasDerivAt_euclidean_iff.mp (hasDerivAt_eccentricityVec_along_eom heom hr hmu)
  rw [hasDerivAt_pi]; intro j
  refine Fin.addCases (m := 3) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp_rw [errorVecE_castAdd]; rw [Fin.append_left]
    simpa only [PiLp.sub_apply] using (hh k).sub_const (hT k)
  · simp_rw [errorVecE_natAdd]; rw [Fin.append_right]
    simpa only [PiLp.sub_apply] using (he k).sub_const (eT k)

/-! ### Benchmark Physical Parameters and Concrete 3D Orbital Witnesses -/

/-- Earth gravitational parameter $\mu_{\oplus} = 398600.49\;\mathrm{km^3/s^2}$. -/
noncomputable def earthMu : ℝ := 398600.49

/-- Definitional unfolding of `earthMu`. -/
theorem earthMu_def : earthMu = 398600.49 := by rfl

/-- Strict positivity of `earthMu`. -/
theorem earthMu_pos : 0 < earthMu := by rw [earthMu_def]; norm_num

/-- Vesta gravitational parameter $\mu_{\mathrm{Vesta}} = 17.8\;\mathrm{km^3/s^2}$. -/
noncomputable def vestaMu : ℝ := 17.8

/-- Definitional unfolding of `vestaMu`. -/
theorem vestaMu_def : vestaMu = 17.8 := by rfl

/-- Strict positivity of `vestaMu`. -/
theorem vestaMu_pos : 0 < vestaMu := by rw [vestaMu_def]; norm_num

/-- Dimensionally coherent spacecraft parameter constructor in $(\mathrm{km}, \mathrm{kg},
\mathrm{s})$ units: gravitational parameter $\mu$ in $\mathrm{km^3/s^2}$, thrust converted from
$\mathrm{N} = \mathrm{kg\cdot m/s^2}$ to $\mathrm{kN} = \mathrm{kg\cdot km/s^2}$ via $/ 1000$,
specific impulse $I_{\mathrm{sp}}$ in $\mathrm{s}$, and sea-level gravitational acceleration
converted from $\mathrm{m/s^2}$ to $\mathrm{km/s^2}$ via $g_0 / 1000$. -/
noncomputable def kmConsistentParams (muKm3PerS2 thrustNewtons ispSec : ℝ) : SpacecraftParams :=
  { mu := muKm3PerS2
    tMax := thrustNewtons / 1000
    isp := ispSec
    g0 := standardGravityG0 / 1000 }

/-- Definitional unfolding of `kmConsistentParams`. -/
theorem kmConsistentParams_def (muKm3PerS2 thrustNewtons ispSec : ℝ) :
    kmConsistentParams muKm3PerS2 thrustNewtons ispSec =
      { mu := muKm3PerS2
        tMax := thrustNewtons / 1000
        isp := ispSec
        g0 := standardGravityG0 / 1000 } := by rfl

/-- Whenever $\mu > 0$, thrust $> 0$, and $I_{\mathrm{sp}} > 0$, `kmConsistentParams` satisfies
`SpacecraftParams.IsPhysical`. -/
theorem kmConsistentParams_isPhysical {mu thrust isp : ℝ} (hmu : 0 < mu) (hthrust : 0 < thrust)
    (hisp : 0 < isp) : (kmConsistentParams mu thrust isp).IsPhysical := by
  rw [SpacecraftParams.isPhysical_iff, kmConsistentParams_def]
  exact ⟨hmu, div_pos hthrust (by norm_num), hisp, div_pos standardGravityG0_pos (by norm_num)⟩

/-- Exact cancellation of the $1/1000$ unit conversion factor in the propellant mass flow rate
$\dot{m} = -\mathrm{thrust} / (I_{\mathrm{sp}} g_0)$ (in $\mathrm{kg/s}$) for
`kmConsistentParams`. -/
theorem massRate_kmConsistentParams (mu thrust isp : ℝ) :
    massRate (kmConsistentParams mu thrust isp) = -(thrust / (isp * standardGravityG0)) := by
  rw [massRate_def, kmConsistentParams_def]
  dsimp only
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (1000 : ℝ) ≠ 0)]

/-- Benchmark Case A spacecraft parameters ($T_{\max} = 1\;\mathrm{N}$,
$I_{\mathrm{sp}} = 3100\;\mathrm{s}$, Earth central body) in coherent
$(\mathrm{km}, \mathrm{kg}, \mathrm{s})$ units. -/
noncomputable def caseAParams : SpacecraftParams :=
  kmConsistentParams earthMu 1 3100

/-- Definitional unfolding of `caseAParams`. -/
theorem caseAParams_def : caseAParams = kmConsistentParams earthMu 1 3100 := by rfl

/-- The Case A benchmark spacecraft parameter set satisfies `SpacecraftParams.IsPhysical`. -/
theorem caseAParams_isPhysical : caseAParams.IsPhysical :=
  kmConsistentParams_isPhysical earthMu_pos (by norm_num) (by norm_num)

/-- Non-vacuity and quadrant-check verification: an inclined 3D circular orbit whose ascending node
points along $-\hat{\bm{y}}$ ($n_x = 0, n_y < 0$) has non-degenerate line of nodes and satisfies
$\Omega = 3\pi / 2 \in [0, 2\pi)$ via the $n_y < 0$ branch of `raan`. -/
theorem raan_inclined_negative_node_witness :
    let r : Vec3 := -unitY
    let v : Vec3 := (1 / √2) • unitX + (1 / √2) • unitZ
    lineOfNodesVec r v ≠ 0 ∧ raan r v = 3 * Real.pi / 2 := by
  dsimp only
  set r : Vec3 := -unitY
  set v : Vec3 := (1 / √2) • unitX + (1 / √2) • unitZ
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hn0 : (lineOfNodesVec r v) 0 = 0 := by simp [r, v, specificAngularMomentumVec]
  have hn1 : (lineOfNodesVec r v) 1 = -(1 / √2) := by simp [r, v, specificAngularMomentumVec]
  have hn_ne : lineOfNodesVec r v ≠ 0 := by
    intro h0; have := congrArg (fun u : Vec3 ↦ u 1) h0
    rw [hn1, PiLp.zero_apply] at this; linarith [one_div_pos.mpr hs2_pos]
  refine ⟨hn_ne, ?_⟩
  rw [raan_def]; dsimp only; rw [inner_unitX_left, hn0, zero_div, Real.arccos_zero, hn1]
  have hneg : -(1 / √2) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hs2_pos)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]; ring

/-- Non-vacuity witness for `SatisfiesEOM`: any inclined circular Keplerian orbit of radius $R > 0$,
inclination $i_0$, and mean motion $\omega$ satisfying $\omega^2 R^3 = \mu$ satisfies the spacecraft
equations of motion for all $t \in \mathbb{R}$ when $T_{\max} = 0$, with $\bm{r}(t) \neq \bm{0}$ and
identically zero eccentricity vector. -/
theorem circular_inclined_orbit_satisfiesEOM {p : SpacecraftParams} (htMax : p.tMax = 0)
    {R ω i0 m0 : ℝ} (hR : 0 < R) (hkepler : ω ^ 2 * R ^ 3 = p.mu) (t : ℝ) :
    let r : ℝ → Vec3 := fun s ↦
      (R * Real.cos (ω * s)) • unitX + (R * Real.sin (ω * s) * Real.cos i0) • unitY +
        (R * Real.sin (ω * s) * Real.sin i0) • unitZ
    let v : ℝ → Vec3 := fun s ↦
      (-(R * ω * Real.sin (ω * s))) • unitX + (R * ω * Real.cos (ω * s) * Real.cos i0) • unitY +
        (R * ω * Real.cos (ω * s) * Real.sin i0) • unitZ
    SatisfiesEOM p r v (fun _ ↦ m0) (fun _ ↦ unitX) t ∧
      r t ≠ 0 ∧ eccentricityVec p.mu (r t) (v t) = 0 := by
  intro r v
  have hci : Real.cos i0 ^ 2 + Real.sin i0 ^ 2 = 1 := Real.cos_sq_add_sin_sq i0
  have hnorm_r : ∀ s, ‖r s‖ = R := fun s ↦ by
    have hsq : ‖r s‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_vec3_eq]
      simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one,
        unitX_apply_two, unitY_apply_zero, unitY_apply_one, unitY_apply_two, unitZ_apply_zero,
        unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero, add_zero, zero_add]
      linear_combination R ^ 2 * Real.sin (ω * s) ^ 2 * hci +
        R ^ 2 * Real.cos_sq_add_sin_sq (ω * s)
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at habs
  have hr_ne : r t ≠ 0 := by rw [← norm_ne_zero_iff, hnorm_r t]; exact hR.ne'
  have hcos_d : ∀ s, HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * s) * (ω * 1)) s :=
    fun s ↦ ((hasDerivAt_id s).const_mul ω).cos
  have hsin_d : ∀ s, HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * s) * (ω * 1)) s :=
    fun s ↦ ((hasDerivAt_id s).const_mul ω).sin
  have hr_d : HasDerivAt r (v t) t := by
    have hx := ((hcos_d t).const_mul R).smul_const unitX
    have hy := (((hsin_d t).const_mul R).mul_const (Real.cos i0)).smul_const unitY
    have hz := (((hsin_d t).const_mul R).mul_const (Real.sin i0)).smul_const unitZ
    convert (hx.add hy).add hz using 1; dsimp only [v]
    congr 1; · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  have hv_d : HasDerivAt v (velocityAccel p (r t) m0 unitX) t := by
    rw [velocityAccel_of_tMax_eq_zero htMax, hnorm_r t, ← hkepler,
      mul_div_cancel_right₀ (ω ^ 2) (pow_ne_zero 3 hR.ne')]
    have hx := (((hsin_d t).const_mul (R * ω)).neg).smul_const unitX
    have hy := (((hcos_d t).const_mul (R * ω)).mul_const (Real.cos i0)).smul_const unitY
    have hz := (((hcos_d t).const_mul (R * ω)).mul_const (Real.sin i0)).smul_const unitZ
    convert (hx.add hy).add hz using 1; ext k; fin_cases k <;> simp [r] <;> ring
  have hm_d : HasDerivAt (fun _ : ℝ ↦ m0) (massRate p) t := by
    rw [massRate_of_tMax_eq_zero htMax]; exact hasDerivAt_const t m0
  refine ⟨⟨hr_d, hv_d, hm_d⟩, hr_ne, ?_⟩
  have hnorm_v_sq : ‖v t‖ ^ 2 = R ^ 2 * ω ^ 2 := by
    rw [norm_sq_vec3_eq]
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitX_apply_zero, unitX_apply_one,
      unitX_apply_two, unitY_apply_zero, unitY_apply_one, unitY_apply_two, unitZ_apply_zero,
      unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero, add_zero, zero_add]
    linear_combination R ^ 2 * ω ^ 2 * Real.cos (ω * t) ^ 2 * hci +
      R ^ 2 * ω ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hinner_rv : inner ℝ (r t) (v t) = 0 := by
    rw [inner_vec3_eq]
    simp only [r, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitX_apply_zero,
      unitX_apply_one, unitX_apply_two, unitY_apply_zero, unitY_apply_one, unitY_apply_two,
      unitZ_apply_zero, unitZ_apply_one, unitZ_apply_two, mul_one, mul_zero, add_zero, zero_add]
    linear_combination R ^ 2 * ω * Real.cos (ω * t) * Real.sin (ω * t) * hci
  rw [eccentricityVec_def, hnorm_v_sq, hnorm_r t, ← hkepler, hinner_rv, zero_smul, sub_zero]
  have hbal : R ^ 2 * ω ^ 2 - ω ^ 2 * R ^ 3 / R = 0 := by field_simp [hR.ne']; ring
  rw [hbal, zero_smul, smul_zero]

end Papers.arxiv_2408_14412
