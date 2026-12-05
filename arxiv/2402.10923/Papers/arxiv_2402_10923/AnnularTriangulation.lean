module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10923.AnnularDomain
public import Papers.arxiv_2402_10923.GlobalAssembly

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Geometric-Progression Bilayer Annular Triangulation and Discrete $C_{N_y}$ Symmetry

Constructs the polar geometric-progression triangulation of the planar annulus
$\{X \in \mathbb{R}^2 : R_{\mathrm{in}} \le \|X\| \le R_{\mathrm{out}}\}$ into $2 N_x N_y$
counterclockwise triangles with free inner boundary and clamped outer Dirichlet boundary, defines
the bilayer neo-Hookean gut cross-section energy, proves uniform bilayer nodal gradient/force and
sparse Hessian assembly across the $m = 2$ interface, discrete cyclic $C_{N_y}$ rotational
invariance, isoenergetic critical orbits, and Hessian commutation at axisymmetric $s^0$ states,
and verifies the concrete $(1/2, 1, 12, 92)$ benchmark mesh under standard Lean axioms.

## Main declarations
- `rotMat2D`, `isSO2_rotMat2D`, `rotMat2D_add`, `rotMat2D_two_pi`, `cyclicRotMat`,
  `toEuclideanLin_cyclicRotMat_circleParam`
- `AnnularNode`, `AnnularTri`, `annularLayerRadius`, `annularLayerRatio`, `annularTriangulation`,
  `card_annularFreeNode`, `card_annularTri`, `mem_sphere_clamped_annularTriangulation`,
  `elemRefCoord_annular_succ_layer`, `triSignedArea_annular_succ_layer`,
  `annularLayerRatio_gutBenchmark_bounds`, `allCounterclockwise_annularTriangulation`
- `isGrowingAnnularTri`, `annularElemGrowth`, `annularElemModulus`, `gutDiscreteEnergy`,
  `gutDiscreteEnergy_one_initialFreeVec`, `gutDiscreteEnergy_bilayer_assembly`
- `cyclicRotFreeOp`, `gutDiscreteEnergy_cyclicRotFreeOp`, `gradient_equivariant_of_invariant`,
  `hessianOperator_equivariant_of_invariant`, `isoenergetic_critical_orbit_gutDiscreteEnergy`,
  `hessianOperator_gutDiscreteEnergy_comm_cyclicRotFreeOp`,
  `eigenspace_hessianOperator_gutDiscreteEnergy_invariant`, `radialAnnularFreeVec`,
  `gutMesh12x92`, `gutMesh12x92_benchmark`

## Source correspondence
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`),
Section 2.3 (`\label{neo}`, lines 305–311) and Section 4 (lines 420–572).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10923

open InnerProductSpace Metric
open scoped Gradient Matrix RealInnerProductSpace

/-! ### 1. Planar 2D Rotation Matrices and Cyclic $C_{N_y}$ Polar Equivariance -/

/-- Counterclockwise planar rotation matrix by angle $\theta \in \mathbb{R}$. -/
def rotMat2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
/-- Definitional formula for `rotMat2D`. -/
lemma rotMat2D_def (θ : ℝ) :
    rotMat2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl
/-- At zero angle, `rotMat2D 0` is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem rotMat2D_zero : rotMat2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2D]
/-- Full-turn periodicity `rotMat2D (2 * π) = 1`. -/
@[simp, grind =] theorem rotMat2D_two_pi : rotMat2D (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2D]
/-- Angle-addition homomorphism `rotMat2D (θ₁ + θ₂) = rotMat2D θ₁ * rotMat2D θ₂`. -/
theorem rotMat2D_add (θ₁ θ₂ : ℝ) : rotMat2D (θ₁ + θ₂) = rotMat2D θ₁ * rotMat2D θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat2D, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
/-- Transposing `rotMat2D θ` negates the rotation angle. -/
@[simp, grind =] theorem transpose_rotMat2D (θ : ℝ) : (rotMat2D θ)ᵀ = rotMat2D (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2D, Real.cos_neg, Real.sin_neg]
/-- Every planar rotation matrix `rotMat2D θ` has unit determinant. -/
@[simp, grind =] theorem det_rotMat2D (θ : ℝ) : (rotMat2D θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat2D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination Real.cos_sq_add_sin_sq θ
/-- Every planar rotation matrix `rotMat2D θ` belongs to $\mathrm{SO}(2)$. -/
theorem isSO2_rotMat2D (θ : ℝ) : (rotMat2D θ).IsSO2 := by
  refine ⟨?_, det_rotMat2D θ⟩
  rw [transpose_rotMat2D, ← rotMat2D_add, neg_add_cancel, rotMat2D_zero]

private lemma rotMat2D_add_nat_mul_two_pi (θ : ℝ) (k : ℕ) :
    rotMat2D (θ + (k : ℝ) * (2 * Real.pi)) = rotMat2D θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
      (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
      rotMat2D_add, rotMat2D_two_pi, Matrix.mul_one, ih]
private lemma circleParam_eq (R θ : ℝ) :
    circleParam R θ = WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] :=
  circleParam_def R θ

/-- Radial homogeneity `circleParam (c * R) θ = c • circleParam R θ`. -/
theorem circleParam_mul (c R θ : ℝ) : circleParam (c * R) θ = c • circleParam R θ := by
  ext i; fin_cases i <;> simp [circleParam_eq, mul_assoc]
/-- Rotating `circleParam R φ` by `rotMat2D θ` shifts the polar angle to `θ + φ`. -/
theorem toEuclideanLin_rotMat2D_circleParam (θ R φ : ℝ) :
    Matrix.toEuclideanLin (rotMat2D θ) (circleParam R φ) = circleParam R (θ + φ) := by
  ext i; fin_cases i <;>
    simp [circleParam_eq, rotMat2D, Matrix.toLpLin_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Discrete planar rotation matrix by angle $2\pi q / N_y$ for $q \in \mathrm{ZMod}\, N_y$. -/
def cyclicRotMat (Ny : ℕ) (q : ZMod Ny) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2D (2 * Real.pi * (q.val : ℝ) / (Ny : ℝ))
/-- Definitional formula for `cyclicRotMat`. -/
lemma cyclicRotMat_def (Ny : ℕ) (q : ZMod Ny) :
    cyclicRotMat Ny q = rotMat2D (2 * Real.pi * (q.val : ℝ) / (Ny : ℝ)) := by rfl
/-- Every discrete rotation matrix `cyclicRotMat Ny q` belongs to $\mathrm{SO}(2)$. -/
theorem isSO2_cyclicRotMat (Ny : ℕ) (q : ZMod Ny) : (cyclicRotMat Ny q).IsSO2 := by
  exact isSO2_rotMat2D _
/-- At `q = 0`, `cyclicRotMat Ny 0` is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem cyclicRotMat_zero (Ny : ℕ) : cyclicRotMat Ny 0 = 1 := by
  simp [cyclicRotMat]
/-- Group homomorphism law `cyclicRotMat Ny (q₁ + q₂) = cyclicRotMat Ny q₁ * cyclicRotMat Ny q₂`
across modular wraparound in `ZMod Ny`. -/
theorem cyclicRotMat_add (Ny : ℕ) [NeZero Ny] (q₁ q₂ : ZMod Ny) :
    cyclicRotMat Ny (q₁ + q₂) = cyclicRotMat Ny q₁ * cyclicRotMat Ny q₂ := by
  have hNy : (Ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ny)
  simp only [cyclicRotMat, ← rotMat2D_add, ZMod.val_add]
  set a : ℕ := q₁.val + q₂.val
  have hmod : (q₁.val : ℝ) + (q₂.val : ℝ) =
      ((a % Ny : ℕ) : ℝ) + (Ny : ℝ) * ((a / Ny : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div a Ny).symm
  have hang : 2 * Real.pi * (q₁.val : ℝ) / (Ny : ℝ) + 2 * Real.pi * (q₂.val : ℝ) / (Ny : ℝ) =
      2 * Real.pi * ((a % Ny : ℕ) : ℝ) / (Ny : ℝ) + ((a / Ny : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [show 2 * Real.pi * (q₁.val : ℝ) / (Ny : ℝ) + 2 * Real.pi * (q₂.val : ℝ) / (Ny : ℝ) =
      2 * Real.pi * ((q₁.val : ℝ) + (q₂.val : ℝ)) / (Ny : ℝ) by ring, hmod]
    field_simp [hNy]
  rw [hang, rotMat2D_add_nat_mul_two_pi]
/-- Exact modular angle-addition equivariance of `circleParam` under `cyclicRotMat Ny q`,
including at the circumferential wraparound `q + ℓ = 0` in `ZMod Ny`. -/
theorem toEuclideanLin_cyclicRotMat_circleParam (Ny : ℕ) [NeZero Ny] (q ℓ : ZMod Ny) (R : ℝ) :
    Matrix.toEuclideanLin (cyclicRotMat Ny q)
        (circleParam R (2 * Real.pi * (ℓ.val : ℝ) / (Ny : ℝ))) =
      circleParam R (2 * Real.pi * ((q + ℓ).val : ℝ) / (Ny : ℝ)) := by
  have h0 (p : ZMod Ny) : circleParam R (2 * Real.pi * (p.val : ℝ) / (Ny : ℝ)) =
      Matrix.toEuclideanLin (cyclicRotMat Ny p) (circleParam R 0) := by
    rw [cyclicRotMat, toEuclideanLin_rotMat2D_circleParam, add_zero]
  rw [h0 ℓ, h0 (q + ℓ), cyclicRotMat_add]
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-! ### 2. Geometric-Progression Bilayer Annular Triangulation -/

/-- Node index `(m, ℓ)` of the polar annular mesh (`m : Fin (Nx + 1)`, `ℓ : ZMod Ny`). -/
abbrev AnnularNode (Nx Ny : ℕ) : Type := Fin (Nx + 1) × ZMod Ny
/-- Triangle index `(m, ℓ, b)` splitting each polar cell `(m, ℓ)` into lower (`false`) and upper
(`true`) counterclockwise triangles. -/
abbrev AnnularTri (Nx Ny : ℕ) : Type := Fin Nx × ZMod Ny × Bool
/-- Total number of triangular elements `2 * Nx * Ny` in `AnnularTri Nx Ny`. -/
theorem card_annularTri (Nx Ny : ℕ) [NeZero Ny] :
    Fintype.card (AnnularTri Nx Ny) = 2 * Nx * Ny := by
  simp only [AnnularTri, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool]; ring
/-- Counterclockwise vertex incidence map of each triangle `(m, ℓ, b) : AnnularTri Nx Ny`. -/
def annularTriVertices {Nx Ny : ℕ} (α : AnnularTri Nx Ny) : Fin 3 → AnnularNode Nx Ny :=
  match α with
  | (m, ℓ, false) => ![(m.castSucc, ℓ), (m.succ, ℓ), (m.succ, ℓ + 1)]
  | (m, ℓ, true) => ![(m.castSucc, ℓ), (m.succ, ℓ + 1), (m.castSucc, ℓ + 1)]
/-- Vertex triple of lower triangle `(m, ℓ, false)`. -/
lemma annularTriVertices_false {Nx Ny : ℕ} (m : Fin Nx) (ℓ : ZMod Ny) :
    annularTriVertices (m, ℓ, false) = ![(m.castSucc, ℓ), (m.succ, ℓ), (m.succ, ℓ + 1)] := by
  rfl
/-- Vertex triple of upper triangle `(m, ℓ, true)`. -/
lemma annularTriVertices_true {Nx Ny : ℕ} (m : Fin Nx) (ℓ : ZMod Ny) :
    annularTriVertices (m, ℓ, true) =
      ![(m.castSucc, ℓ), (m.succ, ℓ + 1), (m.castSucc, ℓ + 1)] := by
  rfl
private lemma annularTriVertices_shift {Nx Ny : ℕ} (m : Fin Nx) (ℓ q : ZMod Ny) (b : Bool)
    (j : Fin 3) : annularTriVertices (m, q + ℓ, b) j =
      ((annularTriVertices (m, ℓ, b) j).1, q + (annularTriVertices (m, ℓ, b) j).2) := by
  cases b <;> fin_cases j <;> simp [annularTriVertices, add_assoc]

/-- Geometric-progression radius $r_m = R_{\mathrm{in}} (R_{\mathrm{out}} / R_{\mathrm{in}})^{m /
N_x}$ of radial node layer `m`. -/
def annularLayerRadius (Rin Rout : ℝ) (Nx m : ℕ) : ℝ :=
  Rin * (Rout / Rin) ^ ((m : ℝ) / (Nx : ℝ))
/-- Definitional formula for `annularLayerRadius`. -/
lemma annularLayerRadius_def (Rin Rout : ℝ) (Nx m : ℕ) :
    annularLayerRadius Rin Rout Nx m = Rin * (Rout / Rin) ^ ((m : ℝ) / (Nx : ℝ)) := by rfl
/-- Inter-layer geometric similarity ratio $(R_{\mathrm{out}} / R_{\mathrm{in}})^{1 / N_x}$. -/
def annularLayerRatio (Rin Rout : ℝ) (Nx : ℕ) : ℝ := (Rout / Rin) ^ ((1 : ℝ) / (Nx : ℝ))
/-- Definitional formula for `annularLayerRatio`. -/
lemma annularLayerRatio_def (Rin Rout : ℝ) (Nx : ℕ) :
    annularLayerRatio Rin Rout Nx = (Rout / Rin) ^ ((1 : ℝ) / (Nx : ℝ)) := by rfl
/-- At the inner boundary `m = 0`, `annularLayerRadius` equals `Rin`. -/
@[simp, grind =] theorem annularLayerRadius_zero (Rin Rout : ℝ) (Nx : ℕ) :
    annularLayerRadius Rin Rout Nx 0 = Rin := by simp [annularLayerRadius]
/-- At the outer boundary `m = Nx` (`1 ≤ Nx`, `0 < Rin`), `annularLayerRadius` equals `Rout`. -/
theorem annularLayerRadius_self {Rin Rout : ℝ} {Nx : ℕ} (hRin : 0 < Rin) (hNx : 1 ≤ Nx) :
    annularLayerRadius Rin Rout Nx Nx = Rout := by
  have hNx0 : (Nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [annularLayerRadius, div_self hNx0, Real.rpow_one, mul_div_cancel₀ _ hRin.ne']
/-- Geometric recurrence `r_{m+1} = q * r_m` across radial layers for positive radii. -/
theorem annularLayerRadius_succ {Rin Rout : ℝ} (hRin : 0 < Rin) (hRout : 0 < Rout) (Nx m : ℕ) :
    annularLayerRadius Rin Rout Nx (m + 1) =
      annularLayerRatio Rin Rout Nx * annularLayerRadius Rin Rout Nx m := by
  have hexp : ((m + 1 : ℕ) : ℝ) / (Nx : ℝ) = (1 : ℝ) / (Nx : ℝ) + (m : ℝ) / (Nx : ℝ) := by
    push_cast; rw [add_comm, add_div]
  rw [annularLayerRadius, annularLayerRatio, annularLayerRadius, hexp,
    Real.rpow_add (div_pos hRout hRin)]; ring
private lemma annularLayerRadius_pos {Rin Rout : ℝ} (hRin : 0 < Rin) (hRout : 0 < Rout)
    (Nx m : ℕ) : 0 < annularLayerRadius Rin Rout Nx m :=
  mul_pos hRin (Real.rpow_pos_of_pos (div_pos hRout hRin) _)
private lemma annularLayerRadius_lt_succ {Rin Rout : ℝ} {Nx : ℕ} (hRin : 0 < Rin)
    (hR : Rin < Rout) (hNx : 1 ≤ Nx) (m : ℕ) :
    annularLayerRadius Rin Rout Nx m < annularLayerRadius Rin Rout Nx (m + 1) := by
  have hpos := annularLayerRadius_pos hRin (hRin.trans hR) Nx m
  have hNx_pos : (0 : ℝ) < (Nx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 < annularLayerRatio Rin Rout Nx :=
    Real.one_lt_rpow ((one_lt_div hRin).mpr hR) (div_pos one_pos hNx_pos)
  rw [annularLayerRadius_succ hRin (hRin.trans hR)]; nlinarith
/-- Exact power form `2 ^ (1 / 12)` of `annularLayerRatio` on `(1 / 2, 1, 12)`. -/
theorem annularLayerRatio_gutBenchmark_eq :
    annularLayerRatio (1 / 2) 1 12 = (2 : ℝ) ^ ((1 : ℝ) / 12) := by
  rw [annularLayerRatio]; norm_num
/-- Sharp numerical enclosure `1.059 < annularLayerRatio (1 / 2) 1 12 < 1.060`. -/
theorem annularLayerRatio_gutBenchmark_bounds :
    1.059 < annularLayerRatio (1 / 2) 1 12 ∧ annularLayerRatio (1 / 2) 1 12 < 1.060 := by
  rw [annularLayerRatio_gutBenchmark_eq]
  set q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 12)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq12 : q ^ (12 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · have hpow := pow_le_pow_left₀ hq_nn hle 12; rw [hq12] at hpow; norm_num at hpow
  · have hpow := pow_le_pow_left₀ (by norm_num) hge 12; rw [hq12] at hpow; norm_num at hpow

/-- Lagrangian reference coordinate `(r_m cos(2π ℓ / N_y), r_m sin(2π ℓ / N_y))` of `(m, ℓ)`. -/
def annularRefCoord (Rin Rout : ℝ) (Nx Ny : ℕ) (k : AnnularNode Nx Ny) :
    EuclideanSpace ℝ (Fin 2) :=
  circleParam (annularLayerRadius Rin Rout Nx k.1.1) (2 * Real.pi * (k.2.val : ℝ) / (Ny : ℝ))
/-- Definitional formula for `annularRefCoord`. -/
lemma annularRefCoord_def (Rin Rout : ℝ) (Nx Ny : ℕ) (k : AnnularNode Nx Ny) :
    annularRefCoord Rin Rout Nx Ny k =
      circleParam (annularLayerRadius Rin Rout Nx k.1.1)
        (2 * Real.pi * (k.2.val : ℝ) / (Ny : ℝ)) := by rfl
/-- Boolean indicator selecting free inner-boundary and bulk nodes (`m < Nx`) while clamping the
outer Dirichlet boundary (`m = Nx`). -/
@[expose] def annularIsFreeNode {Nx Ny : ℕ} (k : AnnularNode Nx Ny) : Bool := decide (k.1.1 < Nx)
/-- Definitional formula for `annularIsFreeNode`. -/
lemma annularIsFreeNode_def {Nx Ny : ℕ} (k : AnnularNode Nx Ny) :
    annularIsFreeNode k = decide (k.1.1 < Nx) := by rfl
/-- Concrete polar geometric-progression planar triangulation on `AnnularNode Nx Ny` and
`AnnularTri Nx Ny` with clamped outer boundary `m = Fin.last Nx`. -/
@[expose] def annularTriangulation (Rin Rout : ℝ) (Nx Ny : ℕ) :
    PlanarTriangulation (AnnularNode Nx Ny) (AnnularTri Nx Ny) where
  triVertices := annularTriVertices
  refCoord := annularRefCoord Rin Rout Nx Ny
  isFreeNode := annularIsFreeNode
/-- Vertex incidence field of `annularTriangulation`. -/
lemma annularTriangulation_triVertices (Rin Rout : ℝ) (Nx Ny : ℕ) :
    (annularTriangulation Rin Rout Nx Ny).triVertices = annularTriVertices := by rfl
/-- Reference coordinate field of `annularTriangulation`. -/
lemma annularTriangulation_refCoord (Rin Rout : ℝ) (Nx Ny : ℕ) :
    (annularTriangulation Rin Rout Nx Ny).refCoord = annularRefCoord Rin Rout Nx Ny := by rfl
/-- Free-node indicator field of `annularTriangulation`. -/
lemma annularTriangulation_isFreeNode (Rin Rout : ℝ) (Nx Ny : ℕ) :
    (annularTriangulation Rin Rout Nx Ny).isFreeNode = annularIsFreeNode := by rfl
/-- Canonical bijection `(annularTriangulation Rin Rout Nx Ny).FreeNode ≃ Fin Nx × ZMod Ny`. -/
def annularFreeNodeEquiv (Rin Rout : ℝ) (Nx Ny : ℕ) :
    (annularTriangulation Rin Rout Nx Ny).FreeNode ≃ Fin Nx × ZMod Ny where
  toFun k := (⟨k.1.1.1, of_decide_eq_true k.2⟩, k.1.2)
  invFun p := ⟨(p.1.castSucc, p.2), decide_eq_true p.1.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
/-- Exact free-node count `Nx * Ny` of `annularTriangulation Rin Rout Nx Ny`. -/
theorem card_annularFreeNode (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] :
    Fintype.card (annularTriangulation Rin Rout Nx Ny).FreeNode = Nx * Ny := by
  rw [Fintype.card_congr (annularFreeNodeEquiv Rin Rout Nx Ny)]; simp [ZMod.card]
/-- A node `k = (m, ℓ)` of `annularTriangulation` is clamped iff `m = Fin.last Nx`. -/
theorem annularIsFreeNode_eq_false_iff {Rin Rout : ℝ} {Nx Ny : ℕ} (k : AnnularNode Nx Ny) :
    (annularTriangulation Rin Rout Nx Ny).isFreeNode k = false ↔ k.1 = Fin.last Nx := by
  simp only [annularTriangulation, annularIsFreeNode, decide_eq_false_iff_not, Fin.ext_iff,
    Fin.val_last]
  omega
/-- Every clamped Dirichlet node of `annularTriangulation` lies on `Metric.sphere 0 Rout`, and
remains fixed on `Metric.sphere 0 Rout` under any free-node deformation `u`. -/
theorem mem_sphere_clamped_annularTriangulation {Rin Rout : ℝ} {Nx Ny : ℕ} (hRin : 0 < Rin)
    (hRout : 0 ≤ Rout) (hNx : 1 ≤ Nx)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2))
    {k : AnnularNode Nx Ny}
    (hk : (annularTriangulation Rin Rout Nx Ny).isFreeNode k = false) :
    (annularTriangulation Rin Rout Nx Ny).refCoord k ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) Rout ∧
      (annularTriangulation Rin Rout Nx Ny).fullNodalMap u k ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) Rout := by
  have hlast : k.1.1 = Nx := congrArg Fin.val ((annularIsFreeNode_eq_false_iff k).mp hk)
  have href : (annularTriangulation Rin Rout Nx Ny).refCoord k ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) Rout := by
    change circleParam _ _ ∈ _
    rw [hlast, annularLayerRadius_self hRin hNx]; exact mem_sphere_circleParam hRout _
  exact ⟨href, by rwa [(annularTriangulation Rin Rout Nx Ny).fullNodalMap_clamped u hk]⟩

/-- Inter-layer geometric similarity: when `m₂.1 = m₁.1 + 1`, every reference vertex of
`(m₂, ℓ, b)` equals `annularLayerRatio Rin Rout Nx` times that of `(m₁, ℓ, b)`. -/
theorem elemRefCoord_annular_succ_layer {Rin Rout : ℝ} {Nx Ny : ℕ} (hRin : 0 < Rin)
    (hRout : 0 < Rout) {m₁ m₂ : Fin Nx} (hm : m₂.1 = m₁.1 + 1) (ℓ : ZMod Ny) (b : Bool)
    (j : Fin 3) :
    (annularTriangulation Rin Rout Nx Ny).elemRefCoord (m₂, ℓ, b) j =
      annularLayerRatio Rin Rout Nx •
        (annularTriangulation Rin Rout Nx Ny).elemRefCoord (m₁, ℓ, b) j := by
  rw [PlanarTriangulation.elemRefCoord_apply, PlanarTriangulation.elemRefCoord_apply]
  cases b <;> fin_cases j <;>
    dsimp [annularTriangulation, annularTriVertices, annularRefCoord] <;>
    rw [hm, annularLayerRadius_succ hRin hRout, circleParam_mul]
/-- Quadratic inter-layer signed-area scaling between consecutive radial layers. -/
theorem triSignedArea_annular_succ_layer {Rin Rout : ℝ} {Nx Ny : ℕ} (hRin : 0 < Rin)
    (hRout : 0 < Rout) {m₁ m₂ : Fin Nx} (hm : m₂.1 = m₁.1 + 1) (ℓ : ZMod Ny) (b : Bool) :
    triSignedArea ((annularTriangulation Rin Rout Nx Ny).elemRefCoord (m₂, ℓ, b)) =
      (annularLayerRatio Rin Rout Nx) ^ 2 *
        triSignedArea ((annularTriangulation Rin Rout Nx Ny).elemRefCoord (m₁, ℓ, b)) := by
  have hfun := funext (elemRefCoord_annular_succ_layer hRin hRout hm ℓ b)
  set c := annularLayerRatio Rin Rout Nx
  set v := (annularTriangulation Rin Rout Nx Ny).elemRefCoord (m₁, ℓ, b)
  have hmat : triEdgeMat (fun j ↦ c • v j) 0 = c • triEdgeMat v 0 := by
    ext i k; fin_cases k <;> simp [PiLp.smul_apply, smul_eq_mul, mul_sub]
  rw [hfun, triSignedArea_def, triSignedArea_def, hmat, Matrix.det_smul, Fintype.card_fin]; ring

private lemma elemRefCoord_annular_rot {Rin Rout : ℝ} {Nx Ny : ℕ} [NeZero Ny]
    (m : Fin Nx) (q ℓ : ZMod Ny) (b : Bool) (j : Fin 3) :
    (annularTriangulation Rin Rout Nx Ny).elemRefCoord (m, q + ℓ, b) j =
      Matrix.toEuclideanLin (cyclicRotMat Ny q)
        ((annularTriangulation Rin Rout Nx Ny).elemRefCoord (m, ℓ, b) j) := by
  simp only [PlanarTriangulation.elemRefCoord_apply, annularTriangulation,
    annularTriVertices_shift, annularRefCoord, toEuclideanLin_cyclicRotMat_circleParam]

/-- Universal strict counterclockwise orientation: for every `0 < Rin < Rout`, `1 ≤ Nx`, and
`3 ≤ Ny`, all `2 * Nx * Ny` elements of `annularTriangulation Rin Rout Nx Ny` are strictly
counterclockwise. -/
theorem allCounterclockwise_annularTriangulation {Rin Rout : ℝ} {Nx Ny : ℕ} (hRin : 0 < Rin)
    (hR : Rin < Rout) (hNx : 1 ≤ Nx) (hNy : 3 ≤ Ny) :
    (annularTriangulation Rin Rout Nx Ny).AllCounterclockwise := by
  have : NeZero Ny := ⟨by omega⟩
  rw [PlanarTriangulation.allCounterclockwise_iff]
  rintro ⟨m, ℓ, b⟩; rw [isCounterclockwiseTri_iff]
  have hrot : (annularTriangulation Rin Rout Nx Ny).elemRefCoord (m, ℓ, b) =
      fun j ↦ Matrix.toEuclideanLin (cyclicRotMat Ny ℓ)
        ((annularTriangulation Rin Rout Nx Ny).elemRefCoord (m, 0, b) j) :=
    funext fun j ↦ by simpa using elemRefCoord_annular_rot m ℓ 0 b j
  have hval1 : (0 + 1 : ZMod Ny).val = 1 := by
    rw [zero_add, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hrot, triEdgeMat_comp_toEuclideanLin, Matrix.det_mul,
    (isSO2_cyclicRotMat Ny ℓ).det_eq_one, one_mul, Matrix.det_fin_two]
  have hRout : 0 < Rout := hRin.trans hR
  have hr₀ := annularLayerRadius_pos hRin hRout Nx m.1
  have hr₁ := annularLayerRadius_pos hRin hRout Nx (m.1 + 1)
  have hdiff := sub_pos.mpr (annularLayerRadius_lt_succ hRin hR hNx m.1)
  have hNy_real : (3 : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast hNy
  have hNy_pos : (0 : ℝ) < (Ny : ℝ) := by linarith
  have hsin : 0 < Real.sin (2 * Real.pi / (Ny : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.two_pi_pos hNy_pos)
      ((div_lt_iff₀ hNy_pos).mpr (by nlinarith [Real.pi_pos]))
  let E (b : Bool) := triEdgeMat ((annularTriangulation Rin Rout Nx Ny).elemRefCoord (m, 0, b)) 0
  cases b
  · have hdet : E false 0 0 * E false 1 1 - E false 0 1 * E false 1 0 =
        (annularLayerRadius Rin Rout Nx (m.1 + 1) - annularLayerRadius Rin Rout Nx m.1) *
          annularLayerRadius Rin Rout Nx (m.1 + 1) * Real.sin (2 * Real.pi / (Ny : ℝ)) := by
      simp only [E, triEdgeMat_apply_zero, triEdgeMat_apply_one, triVertexMinus_zero,
        triVertexPlus_zero, PlanarTriangulation.elemRefCoord_apply]
      dsimp [annularTriangulation, annularTriVertices, annularRefCoord]; rw [hval1]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Nat.cast_one, mul_one,
        circleParam_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.cos_zero, Real.sin_zero]; ring
    change 0 < E false 0 0 * E false 1 1 - E false 0 1 * E false 1 0; rw [hdet]; positivity
  · have hdet : E true 0 0 * E true 1 1 - E true 0 1 * E true 1 0 =
        annularLayerRadius Rin Rout Nx m.1 *
          (annularLayerRadius Rin Rout Nx (m.1 + 1) - annularLayerRadius Rin Rout Nx m.1) *
          Real.sin (2 * Real.pi / (Ny : ℝ)) := by
      simp only [E, triEdgeMat_apply_zero, triEdgeMat_apply_one, triVertexMinus_zero,
        triVertexPlus_zero, PlanarTriangulation.elemRefCoord_apply]
      dsimp [annularTriangulation, annularTriVertices, annularRefCoord]; rw [hval1]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Nat.cast_one, mul_one,
        circleParam_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.cos_zero, Real.sin_zero]; ring
    change 0 < E true 0 0 * E true 1 1 - E true 0 1 * E true 1 0; rw [hdet]; positivity

/-! ### 3. Bilayer Growth/Material Assignment and Interface Assembly -/

/-- Predicate selecting the first two interior radial layers (`m < 2`) in $\Omega_0^g$. -/
def isGrowingAnnularTri {Nx Ny : ℕ} (α : AnnularTri Nx Ny) : Bool := decide (α.1.1 < 2)
/-- Definitional formula for `isGrowingAnnularTri`. -/
lemma isGrowingAnnularTri_def {Nx Ny : ℕ} (α : AnnularTri Nx Ny) :
    isGrowingAnnularTri α = decide (α.1.1 < 2) := by rfl
/-- Characterization of `isGrowingAnnularTri`. -/
@[simp, grind =] theorem isGrowingAnnularTri_eq_true_iff {Nx Ny : ℕ} {α : AnnularTri Nx Ny} :
    isGrowingAnnularTri α = true ↔ α.1.1 < 2 := by simp [isGrowingAnnularTri]
/-- Piecewise isotropic element growth tensor ($g I_2$ on `m < 2`, $I_2$ on `2 ≤ m`). -/
def annularElemGrowth {Nx Ny : ℕ} (g : ℝ) (α : AnnularTri Nx Ny) : Matrix (Fin 2) (Fin 2) ℝ :=
  if isGrowingAnnularTri α then g • 1 else 1
/-- Definitional formula for `annularElemGrowth`. -/
lemma annularElemGrowth_def {Nx Ny : ℕ} (g : ℝ) (α : AnnularTri Nx Ny) :
    annularElemGrowth g α = if isGrowingAnnularTri α then g • 1 else 1 := by rfl
/-- At unit stretch `g = 1`, `annularElemGrowth 1 α` equals the identity matrix everywhere. -/
@[simp, grind =] theorem annularElemGrowth_one {Nx Ny : ℕ} (α : AnnularTri Nx Ny) :
    annularElemGrowth 1 α = 1 := by simp [annularElemGrowth]
/-- Piecewise constant element modulus (`valG` on `m < 2`, `valNg` on `2 ≤ m`). -/
def annularElemModulus {Nx Ny : ℕ} (valG valNg : ℝ) (α : AnnularTri Nx Ny) : ℝ :=
  if isGrowingAnnularTri α then valG else valNg
/-- Definitional formula for `annularElemModulus`. -/
lemma annularElemModulus_def {Nx Ny : ℕ} (valG valNg : ℝ) (α : AnnularTri Nx Ny) :
    annularElemModulus valG valNg α = if isGrowingAnnularTri α then valG else valNg := by rfl
/-- When both layers share the same modulus `val`, `annularElemModulus val val` is constant. -/
@[simp, grind =] theorem annularElemModulus_same {Nx Ny : ℕ} (val : ℝ) (α : AnnularTri Nx Ny) :
    annularElemModulus val val α = val := by simp [annularElemModulus]
/-- Global discretized bilayer neo-Hookean morphoelastic energy of the gut annulus. -/
def gutDiscreteEnergy (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (μg Kg μng Kng g : ℝ) :
    EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2) → ℝ :=
  globalNeoHookeanEnergy (annularTriangulation Rin Rout Nx Ny) (annularElemModulus μg μng)
    (annularElemModulus Kg Kng) (annularElemGrowth g)
/-- Definitional formula for `gutDiscreteEnergy`. -/
lemma gutDiscreteEnergy_def (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (μg Kg μng Kng g : ℝ)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g u =
      globalNeoHookeanEnergy (annularTriangulation Rin Rout Nx Ny) (annularElemModulus μg μng)
        (annularElemModulus Kg Kng) (annularElemGrowth g) u := by rfl
/-- At unit growth stretch `g = 1`, the undeformed reference state `initialFreeVec` has zero
discrete bilayer energy. -/
theorem gutDiscreteEnergy_one_initialFreeVec {Rin Rout : ℝ} {Nx Ny : ℕ} [NeZero Ny]
    (hRin : 0 < Rin) (hR : Rin < Rout) (hNx : 1 ≤ Nx) (hNy : 3 ≤ Ny) (μg Kg μng Kng : ℝ) :
    gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng 1
        (annularTriangulation Rin Rout Nx Ny).initialFreeVec = 0 := by
  have hccw := PlanarTriangulation.allCounterclockwise_iff.mp
    (allCounterclockwise_annularTriangulation hRin hR hNx hNy)
  rw [gutDiscreteEnergy_def, globalNeoHookeanEnergy_def, globalEnergy_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hdet := (isCounterclockwiseTri_iff.mp (hccw α)).ne'
  rw [elemEnergy_def, (annularTriangulation Rin Rout Nx Ny).elemDeformedCoord_initialFreeVec,
    annularElemGrowth_one, elemElasticDeformation_def, inv_one, Matrix.mul_one,
    ← elemDeformationGrad_def, elemDeformationGrad_self hdet, neoHookeanEnergy_one]; ring

/-- Uniform bilayer Rayleigh–Ritz gradient, nodal force balance, and sparse Hessian assembly for
`gutDiscreteEnergy` across all free nodes, including the $m = 2$ growing/non-growing interface
where every node `(2, ℓ)` is incident to both `m = 1` growing elements and `m = 2` non-growing
elements. -/
theorem gutDiscreteEnergy_bilayer_assembly {Rin Rout : ℝ} {Nx Ny : ℕ} [NeZero Ny]
    (hRin : 0 < Rin) (hR : Rin < Rout) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (μg Kg μng Kng g : ℝ) (hg : g ≠ 0)
    {u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)}
    (hu : (annularTriangulation Rin Rout Nx Ny).IsNonsingularDeformation u) :
    let M := annularTriangulation Rin Rout Nx Ny
    let W := fun α : AnnularTri Nx Ny ↦
      neoHookeanEnergy (annularElemModulus μg μng α) (annularElemModulus Kg Kng α)
    let G := annularElemGrowth g
    (∀ ℓ : ZMod Ny,
      let k : M.FreeNode := ⟨(⟨2, by omega⟩, ℓ), decide_eq_true (by dsimp; omega)⟩
      (∃ αg ∈ M.incidentTriangles k.1, isGrowingAnnularTri αg = true ∧
        annularElemGrowth g αg = g • 1 ∧ annularElemModulus μg μng αg = μg ∧
        annularElemModulus Kg Kng αg = Kg) ∧
      (∃ αng ∈ M.incidentTriangles k.1, isGrowingAnnularTri αng = false ∧
        annularElemGrowth g αng = 1 ∧ annularElemModulus μg μng αng = μng ∧
        annularElemModulus Kg Kng αng = Kng)) ∧
    (∀ (k : M.FreeNode) (i : Fin 2),
      gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u (k, i) =
        assembledNodalGrad M W G u k i) ∧
    (∀ k : M.FreeNode, assembledNodalGrad M W G u k =
      ∑ α ∈ M.incidentTriangles k.1,
        elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α)
          (M.localVertexIdx α k.1)) ∧
    (gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u = 0 ↔
      ∀ k : M.FreeNode, assembledNodalForce M W G u k = 0) ∧
    (∀ (k₁ k₂ : M.FreeNode) (i j : Fin 2),
      Optimization.hessianMat (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u
          (k₁, i) (k₂, j) =
        assembledHessianBlock M (annularElemModulus μg μng) (annularElemModulus Kg Kng)
          (annularElemGrowth g) u k₁ k₂ i j) := by
  let M := annularTriangulation Rin Rout Nx Ny
  let W : AnnularTri Nx Ny → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun α ↦
    neoHookeanEnergy (annularElemModulus μg μng α) (annularElemModulus Kg Kng α)
  let G : AnnularTri Nx Ny → Matrix (Fin 2) (Fin 2) ℝ := annularElemGrowth g
  have hM : M.AllCounterclockwise :=
    allCounterclockwise_annularTriangulation hRin hR (by omega) hNy
  have hG : ∀ α, (G α).det ≠ 0 := fun α ↦ by
    dsimp [G, annularElemGrowth]
    split_ifs
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero 2 hg
    · simp
  have hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)) := fun α ↦ by
    have hX :=
      (isCounterclockwiseTri_iff.mp (PlanarTriangulation.allCounterclockwise_iff.mp hM α)).ne'
    have hφ := PlanarTriangulation.isNonsingularDeformation_iff.mp hu α
    have hJg : growthJacobian (G α) ≠ 0 := by rw [growthJacobian_def]; exact hG α
    exact differentiableAt_neoHookeanEnergy _ _
      ((det_elemElasticDeformation hX (hG α) _).symm ▸ div_ne_zero hφ (mul_ne_zero hJg hX))
  have hEeq : gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g = globalEnergy M W G := by
    ext v; rw [gutDiscreteEnergy_def, globalNeoHookeanEnergy_def]
  have hEne : gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g =
      globalNeoHookeanEnergy M (annularElemModulus μg μng) (annularElemModulus Kg Kng) G := by
    ext v; rw [gutDiscreteEnergy_def]
  refine ⟨fun ℓ ↦ ?_, fun k i ↦ ?_, fun k ↦ ?_, ?_, fun k₁ k₂ i j ↦ ?_⟩
  · refine ⟨⟨(⟨1, by omega⟩, ℓ, false), M.mem_incidentTriangles.mpr ⟨1, rfl⟩, rfl, ?_⟩,
        ⟨(⟨2, by omega⟩, ℓ, false), M.mem_incidentTriangles.mpr ⟨0, rfl⟩, rfl, ?_⟩⟩ <;>
      simp [annularElemGrowth_def, annularElemModulus_def, isGrowingAnnularTri_def]
  · rw [hEeq]; exact gradient_globalEnergy_apply hM hG hu hW k i
  · exact assembledNodalGrad_eq_sum_incident hM W G u k
  · rw [hEeq]; exact criticalPoint_iff_nodalForce_balance hM hG hu hW
  · rw [hEne]
    exact hessianMat_globalNeoHookeanEnergy_apply hM
      (annularElemModulus μg μng) (annularElemModulus Kg Kng) hG hu k₁ k₂ i j

/-! ### 4. Discrete Cyclic $C_{N_y}$ Symmetry, Orbits, $H(s^0)$ Commutation & Benchmark -/

/-- Inverse circumferential shift `(m, ℓ) ↦ (m, ℓ - q)` on annular free nodes. -/
def freeNodeShift {Rin Rout : ℝ} {Nx Ny : ℕ} (q : ZMod Ny)
    (k : (annularTriangulation Rin Rout Nx Ny).FreeNode) :
    (annularTriangulation Rin Rout Nx Ny).FreeNode := ⟨(k.1.1, k.1.2 - q), k.2⟩
/-- Definitional formula for `freeNodeShift`. -/
lemma freeNodeShift_def {Rin Rout : ℝ} {Nx Ny : ℕ} (q : ZMod Ny)
    (k : (annularTriangulation Rin Rout Nx Ny).FreeNode) :
    freeNodeShift q k = ⟨(k.1.1, k.1.2 - q), k.2⟩ := by rfl
private def freeNodeShiftEquiv (Rin Rout : ℝ) (Nx Ny : ℕ) (q : ZMod Ny) :
    (annularTriangulation Rin Rout Nx Ny).FreeNode ≃
      (annularTriangulation Rin Rout Nx Ny).FreeNode where
  toFun := freeNodeShift q
  invFun := freeNodeShift (-q)
  left_inv k := Subtype.ext (Prod.ext rfl (by simp [freeNodeShift]))
  right_inv k := Subtype.ext (Prod.ext rfl (by simp [freeNodeShift]))
private def cyclicRotRaw (Rin Rout : ℝ) (Nx Ny : ℕ) (q : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2) :=
  WithLp.toLp 2 fun p ↦ (Matrix.toEuclideanLin (cyclicRotMat Ny q)
    (WithLp.toLp 2 fun j ↦ u (freeNodeShift q p.1, j))) p.2
private lemma cyclicRotRaw_zero (Rin Rout : ℝ) (Nx Ny : ℕ)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    cyclicRotRaw Rin Rout Nx Ny 0 u = u := by ext ⟨k, i⟩; simp [cyclicRotRaw, freeNodeShift]
private lemma cyclicRotRaw_comp (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (q₁ q₂ : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    cyclicRotRaw Rin Rout Nx Ny q₁ (cyclicRotRaw Rin Rout Nx Ny q₂ u) =
      cyclicRotRaw Rin Rout Nx Ny (q₁ + q₂) u := by
  have hsh (k : (annularTriangulation Rin Rout Nx Ny).FreeNode) :
      freeNodeShift q₂ (freeNodeShift q₁ k) = freeNodeShift (q₁ + q₂) k :=
    Subtype.ext (Prod.ext rfl (sub_sub k.1.2 q₁ q₂))
  ext ⟨k, i⟩
  simp [cyclicRotRaw, hsh, cyclicRotMat_add, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Orthogonal linear isometry on free-node vectors induced by discrete rotation through angle
$2\pi q / N_y$, shifting circumferential node indices `(m, ℓ) ↦ (m, ℓ - q)` and rotating each
nodal $\mathbb{R}^2$ vector by `cyclicRotMat Ny q`. -/
def cyclicRotFreeOp (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (q : ZMod Ny) :
    EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2) where
  toFun := cyclicRotRaw Rin Rout Nx Ny q
  invFun := cyclicRotRaw Rin Rout Nx Ny (-q)
  left_inv u := by rw [cyclicRotRaw_comp, neg_add_cancel, cyclicRotRaw_zero]
  right_inv u := by rw [cyclicRotRaw_comp, add_neg_cancel, cyclicRotRaw_zero]
  map_add' u v := by
    ext ⟨k, i⟩; exact congrArg (fun w ↦ w i) (Matrix.mulVec_add (cyclicRotMat Ny q)
      (fun j ↦ u (freeNodeShift q k, j)) (fun j ↦ v (freeNodeShift q k, j)))
  map_smul' c u := by
    ext ⟨k, i⟩; exact congrArg (fun w ↦ w i)
      (Matrix.mulVec_smul (cyclicRotMat Ny q) c (fun j ↦ u (freeNodeShift q k, j)))
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    set θ := 2 * Real.pi * (q.val : ℝ) / (Ny : ℝ)
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (Equiv.sum_comp (freeNodeShiftEquiv Rin Rout Nx Ny q) (fun k ↦ ∑ i : Fin 2, ‖u (k, i)‖ ^ 2))
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp [freeNodeShiftEquiv]
    simp only [cyclicRotRaw, cyclicRotMat, rotMat2D, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
    linear_combination (u (freeNodeShift q k, 0) ^ 2 + u (freeNodeShift q k, 1) ^ 2) *
      Real.cos_sq_add_sin_sq θ
/-- Coordinate evaluation of `cyclicRotFreeOp`. -/
@[simp, grind =] theorem cyclicRotFreeOp_apply (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny]
    (q : ZMod Ny) (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2))
    (k : (annularTriangulation Rin Rout Nx Ny).FreeNode) (i : Fin 2) :
    cyclicRotFreeOp Rin Rout Nx Ny q u (k, i) =
      (Matrix.toEuclideanLin (cyclicRotMat Ny q)
        (WithLp.toLp 2 fun j ↦ u (freeNodeShift q k, j))) i := by rfl
/-- Identity action `cyclicRotFreeOp Rin Rout Nx Ny 0 = refl`. -/
@[simp] theorem cyclicRotFreeOp_zero (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] :
    cyclicRotFreeOp Rin Rout Nx Ny 0 = LinearIsometryEquiv.refl ℝ _ := by
  ext u ⟨k, i⟩; exact congrArg (fun v ↦ v (k, i)) (cyclicRotRaw_zero Rin Rout Nx Ny u)
/-- Group action law `cyclicRotFreeOp ... (q₁ + q₂) u = cyclicRotFreeOp ... q₁ (cyclicRotFreeOp
... q₂ u)`. -/
theorem cyclicRotFreeOp_add (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (q₁ q₂ : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    cyclicRotFreeOp Rin Rout Nx Ny (q₁ + q₂) u =
      cyclicRotFreeOp Rin Rout Nx Ny q₁ (cyclicRotFreeOp Rin Rout Nx Ny q₂ u) := by
  exact (cyclicRotRaw_comp Rin Rout Nx Ny q₁ q₂ u).symm
/-- Equivariance of `fullNodalMap` across both free and clamped nodes under `cyclicRotFreeOp`. -/
theorem fullNodalMap_cyclicRotFreeOp (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (q : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2))
    (k : AnnularNode Nx Ny) :
    (annularTriangulation Rin Rout Nx Ny).fullNodalMap (cyclicRotFreeOp Rin Rout Nx Ny q u) k =
      Matrix.toEuclideanLin (cyclicRotMat Ny q)
        ((annularTriangulation Rin Rout Nx Ny).fullNodalMap u (k.1, k.2 - q)) := by
  let M := annularTriangulation Rin Rout Nx Ny
  by_cases hk : M.isFreeNode k = true
  · have hk' : M.isFreeNode (k.1, k.2 - q) = true := hk
    ext i
    have hvec : (WithLp.toLp 2 fun j ↦ u (⟨(k.1, k.2 - q), hk'⟩, j)) =
        M.fullNodalMap u (k.1, k.2 - q) := by
      ext j; exact (M.fullNodalMap_free u ⟨(k.1, k.2 - q), hk'⟩ j).symm
    rw [M.fullNodalMap_free _ ⟨k, hk⟩ i, cyclicRotFreeOp_apply]
    exact congrArg (fun w ↦ (Matrix.toEuclideanLin (cyclicRotMat Ny q) w) i) hvec
  · have hkf : M.isFreeNode k = false := Bool.eq_false_iff.mpr hk
    have hk'f : M.isFreeNode (k.1, k.2 - q) = false := hkf
    rw [M.fullNodalMap_clamped _ hkf, M.fullNodalMap_clamped _ hk'f]
    simp only [M, annularTriangulation, annularRefCoord,
      toEuclideanLin_cyclicRotMat_circleParam, add_sub_cancel]

private lemma elemElasticDeformation_eq_elastic (X φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    elemElasticDeformation X φ G = elasticDeformation (elemDeformationGrad X φ) G := by
  rw [elemElasticDeformation_def, elasticDeformation_def, elemDeformationGrad_def]

/-- Exact discrete $C_{N_y}$ rotational invariance of `gutDiscreteEnergy`. -/
theorem gutDiscreteEnergy_cyclicRotFreeOp (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny]
    (μg Kg μng Kng g : ℝ) (q : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g (cyclicRotFreeOp Rin Rout Nx Ny q u) =
      gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g u := by
  let M := annularTriangulation Rin Rout Nx Ny
  set R := cyclicRotMat Ny q
  have hR : R.IsSO2 := isSO2_cyclicRotMat Ny q
  rw [gutDiscreteEnergy, globalNeoHookeanEnergy_def, globalNeoHookeanEnergy_def,
    globalEnergy_def, globalEnergy_def]
  let e : AnnularTri Nx Ny ≃ AnnularTri Nx Ny :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.subRight q) (Equiv.refl _))
  rw [← Equiv.sum_comp e (fun α ↦ elemEnergy (neoHookeanEnergy (annularElemModulus μg μng α)
      (annularElemModulus Kg Kng α)) (M.elemRefCoord α) (annularElemGrowth g α)
      (M.elemDeformedCoord u α))]
  refine Finset.sum_congr rfl fun ⟨m, ℓ, b⟩ _ ↦ ?_
  have href : M.elemRefCoord (m, ℓ, b) =
      fun j ↦ Matrix.toEuclideanLin R (M.elemRefCoord (m, ℓ - q, b) j) :=
    funext fun j ↦ by simpa [M, R, add_sub_cancel] using elemRefCoord_annular_rot m q (ℓ - q) b j
  have hdef : M.elemDeformedCoord (cyclicRotFreeOp Rin Rout Nx Ny q u) (m, ℓ, b) =
      fun j ↦ Matrix.toEuclideanLin R (M.elemDeformedCoord u (m, ℓ - q, b) j) := by
    funext j
    have hshift : ((annularTriVertices (m, ℓ, b) j).1, (annularTriVertices (m, ℓ, b) j).2 - q) =
        annularTriVertices (m, ℓ - q, b) j := by
      cases b <;> fin_cases j <;> simp [annularTriVertices, sub_eq_add_neg, add_right_comm]
    rw [M.elemDeformedCoord_apply, M.elemDeformedCoord_apply, fullNodalMap_cyclicRotFreeOp]
    simp only [M, annularTriangulation, hshift, R]
  have harea : triSignedArea (M.elemRefCoord (m, ℓ, b)) =
      triSignedArea (M.elemRefCoord (m, ℓ - q, b)) := by
    rw [href, triSignedArea_def, triSignedArea_def, triEdgeMat_comp_toEuclideanLin,
      Matrix.det_mul, hR.det_eq_one, one_mul]
  have hF : elemDeformationGrad (M.elemRefCoord (m, ℓ, b))
        (M.elemDeformedCoord (cyclicRotFreeOp Rin Rout Nx Ny q u) (m, ℓ, b)) =
      R * elemDeformationGrad (M.elemRefCoord (m, ℓ - q, b))
        (M.elemDeformedCoord u (m, ℓ - q, b)) * Rᵀ := by
    rw [elemDeformationGrad_def, elemDeformationGrad_def, href, hdef,
      triEdgeMat_comp_toEuclideanLin, triEdgeMat_comp_toEuclideanLin, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv hR.mul_transpose_self]; simp only [Matrix.mul_assoc]
  have hconj (c μ K : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
      neoHookeanEnergy μ K (elasticDeformation (R * F * Rᵀ) (c • 1)) =
        neoHookeanEnergy μ K (elasticDeformation F (c • 1)) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [elasticDeformation_def]
    · have hinv : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • 1 := Matrix.inv_eq_right_inv
        (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one])
      rw [show elasticDeformation (R * F * Rᵀ) (c • 1) = R * elasticDeformation F (c • 1) * Rᵀ by
        rw [elasticDeformation_def, elasticDeformation_def, hinv]; simp [Matrix.mul_assoc],
        neoHookeanEnergy_mul_isSO2 μ K _ hR hR.transpose]
  have he : e (m, ℓ, b) = (m, ℓ - q, b) := rfl
  change elemEnergy _ (M.elemRefCoord (m, ℓ, b)) _ (M.elemDeformedCoord _ (m, ℓ, b)) =
    elemEnergy _ (M.elemRefCoord (e (m, ℓ, b))) _ (M.elemDeformedCoord u (e (m, ℓ, b)))
  rw [he, elemEnergy_def, elemEnergy_def, elemElasticDeformation_eq_elastic,
    elemElasticDeformation_eq_elastic, hF, harea]
  dsimp only [annularElemGrowth, annularElemModulus]
  rw [show isGrowingAnnularTri (m, ℓ, b) = isGrowingAnnularTri (m, ℓ - q, b) from rfl]
  split_ifs
  · rw [hconj]
  · have h1 := hconj 1 μng Kng
      (elemDeformationGrad (M.elemRefCoord (m, ℓ - q, b)) (M.elemDeformedCoord u (m, ℓ - q, b)))
    rw [one_smul] at h1; rw [h1]

/-- Orthogonal gradient equivariance: for any linear isometric equivalence `T` leaving `E`
invariant (`∀ u, E (T u) = E u`), `gradient E (T u) = T (gradient E u)` everywhere. -/
theorem gradient_equivariant_of_invariant {ι : Type*} [Fintype ι] {E : EuclideanSpace ℝ ι → ℝ}
    {T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι} (hE : ∀ u, E (T u) = E u)
    (u : EuclideanSpace ℝ ι) : gradient E (T u) = T (gradient E u) := by
  by_cases hd : DifferentiableAt ℝ E u
  · have hgrad : HasFDerivAt E (toDual ℝ (EuclideanSpace ℝ ι) (gradient E u)) (T.symm (T u)) := by
      rw [T.symm_apply_apply]; exact hd.hasGradientAt.hasFDerivAt
    have hchain := (hgrad.comp (T u)
      T.symm.toContinuousLinearEquiv.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simpa [T.apply_symm_apply] using hE (T.symm y))
    have hdual : (toDual ℝ (EuclideanSpace ℝ ι) (gradient E u)).comp
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        toDual ℝ (EuclideanSpace ℝ ι) (T (gradient E u)) := by
      ext y; change ⟪gradient E u, T.symm y⟫_ℝ = ⟪T (gradient E u), y⟫_ℝ
      rw [← T.inner_map_map (gradient E u) (T.symm y), T.apply_symm_apply]
    rw [hdual] at hchain; exact (hasGradientAt_iff_hasFDerivAt.mpr hchain).gradient
  · have hdT : ¬ DifferentiableAt ℝ E (T u) := fun hTu ↦ hd <| by
      rw [show E = fun w ↦ E (T w) from funext fun w ↦ (hE w).symm]
      exact hTu.comp u T.toContinuousLinearEquiv.differentiableAt
    rw [gradient_eq_zero_of_not_differentiableAt hd,
      gradient_eq_zero_of_not_differentiableAt hdT, map_zero]
/-- Orthogonal Hessian equivariance: for any linear isometric equivalence `T` leaving `E`
invariant (`∀ u, E (T u) = E u`),
`TauCeti.hessianOperator E (T u) (T v) = T (TauCeti.hessianOperator E u v)`. -/
theorem hessianOperator_equivariant_of_invariant {ι : Type*} [Fintype ι]
    {E : EuclideanSpace ℝ ι → ℝ} {T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι}
    (hE : ∀ u, E (T u) = E u) (u v : EuclideanSpace ℝ ι) :
    TauCeti.hessianOperator E (T u) (T v) = T (TauCeti.hessianOperator E u v) := by
  let G := gradient E
  by_cases hd : DifferentiableAt ℝ G u
  · have h3 : HasFDerivAt G (fderiv ℝ G u) (T.symm (T u)) := by
      rw [T.symm_apply_apply]; exact hd.hasFDerivAt
    have hchain := (T.toContinuousLinearEquiv.hasFDerivAt.comp (T u)
      (h3.comp (T u) T.symm.toContinuousLinearEquiv.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simpa [G, T.apply_symm_apply] using gradient_equivariant_of_invariant hE (T.symm y))
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    change fderiv ℝ G (T u) (T v) = T (fderiv ℝ G u v)
    rw [hchain.fderiv]; simp [T.symm_apply_apply]
  · have hdT : ¬ DifferentiableAt ℝ G (T u) := fun hTu ↦ hd <| by
      rw [show G = fun w ↦ T.symm (G (T w)) from funext fun w ↦ by
        rw [T.eq_symm_apply]; exact (gradient_equivariant_of_invariant hE w).symm]
      exact T.symm.toContinuousLinearEquiv.differentiableAt.comp u
        (hTu.comp u T.toContinuousLinearEquiv.differentiableAt)
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    change fderiv ℝ G (T u) (T v) = T (fderiv ℝ G u v)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hdT]; simp

/-- Discrete $C_{N_y}$ equivariance of `gradient (gutDiscreteEnergy ...)` and isoenergetic
critical-point orbit preservation under phase shifts `q : ZMod Ny`. -/
theorem isoenergetic_critical_orbit_gutDiscreteEnergy (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny]
    (μg Kg μng Kng g : ℝ) (q : ZMod Ny)
    (u : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g)
        (cyclicRotFreeOp Rin Rout Nx Ny q u) =
      cyclicRotFreeOp Rin Rout Nx Ny q
        (gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u) ∧
    (gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g)
        (cyclicRotFreeOp Rin Rout Nx Ny q u) = 0 ↔
      gradient (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u = 0) ∧
    gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g (cyclicRotFreeOp Rin Rout Nx Ny q u) =
      gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g u := by
  have hinv := gutDiscreteEnergy_cyclicRotFreeOp Rin Rout Nx Ny μg Kg μng Kng g q
  have hgrad := gradient_equivariant_of_invariant hinv u
  exact ⟨hgrad, by rw [hgrad, map_eq_zero_iff _ (cyclicRotFreeOp Rin Rout Nx Ny q).injective],
    hinv u⟩
/-- Commutation of `TauCeti.hessianOperator (gutDiscreteEnergy ...)` with `cyclicRotFreeOp` at any
$C_{N_y}$-symmetric configuration `u₀` (`∀ q, cyclicRotFreeOp ... q u₀ = u₀`). -/
theorem hessianOperator_gutDiscreteEnergy_comm_cyclicRotFreeOp (Rin Rout : ℝ) (Nx Ny : ℕ)
    [NeZero Ny] (μg Kg μng Kng g : ℝ)
    {u₀ : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)}
    (hu₀ : ∀ q : ZMod Ny, cyclicRotFreeOp Rin Rout Nx Ny q u₀ = u₀) (q : ZMod Ny)
    (v : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)) :
    TauCeti.hessianOperator (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀
        (cyclicRotFreeOp Rin Rout Nx Ny q v) =
      cyclicRotFreeOp Rin Rout Nx Ny q
        (TauCeti.hessianOperator (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀ v) := by
  simpa only [hu₀ q] using hessianOperator_equivariant_of_invariant
    (gutDiscreteEnergy_cyclicRotFreeOp Rin Rout Nx Ny μg Kg μng Kng g q) u₀ v
/-- Every eigenspace of `TauCeti.hessianOperator (gutDiscreteEnergy ...) u₀` at a
$C_{N_y}$-symmetric state `u₀` is invariant under `cyclicRotFreeOp`. -/
theorem eigenspace_hessianOperator_gutDiscreteEnergy_invariant (Rin Rout : ℝ) (Nx Ny : ℕ)
    [NeZero Ny] (μg Kg μng Kng g : ℝ)
    {u₀ : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)}
    (hu₀ : ∀ q : ZMod Ny, cyclicRotFreeOp Rin Rout Nx Ny q u₀ = u₀) (μ₀ : ℝ) (q : ZMod Ny)
    {v : EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2)}
    (hv : v ∈ Module.End.eigenspace
      (TauCeti.hessianOperator
        (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀).toLinearMap μ₀) :
    cyclicRotFreeOp Rin Rout Nx Ny q v ∈ Module.End.eigenspace
      (TauCeti.hessianOperator
        (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀).toLinearMap μ₀ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change TauCeti.hessianOperator (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀
      (cyclicRotFreeOp Rin Rout Nx Ny q v) = μ₀ • cyclicRotFreeOp Rin Rout Nx Ny q v
  rw [hessianOperator_gutDiscreteEnergy_comm_cyclicRotFreeOp Rin Rout Nx Ny μg Kg μng Kng g
    hu₀ q v]
  change cyclicRotFreeOp Rin Rout Nx Ny q
      ((TauCeti.hessianOperator
        (gutDiscreteEnergy Rin Rout Nx Ny μg Kg μng Kng g) u₀).toLinearMap v) = _
  rw [hv, map_smul]

/-- Radially symmetric annular free-node configuration assigning radius `r m` along the discrete
unit radial direction at every free node `(m, ℓ)`. -/
def radialAnnularFreeVec (Rin Rout : ℝ) (Nx Ny : ℕ) (r : Fin (Nx + 1) → ℝ) :
    EuclideanSpace ℝ ((annularTriangulation Rin Rout Nx Ny).FreeNode × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    circleParam (r p.1.1.1) (2 * Real.pi * (p.1.1.2.val : ℝ) / (Ny : ℝ)) p.2
/-- Definitional formula for `radialAnnularFreeVec`. -/
lemma radialAnnularFreeVec_def (Rin Rout : ℝ) (Nx Ny : ℕ) (r : Fin (Nx + 1) → ℝ) :
    radialAnnularFreeVec Rin Rout Nx Ny r = WithLp.toLp 2 fun p ↦
      circleParam (r p.1.1.1) (2 * Real.pi * (p.1.1.2.val : ℝ) / (Ny : ℝ)) p.2 := by rfl
/-- Every radially symmetric state `radialAnnularFreeVec Rin Rout Nx Ny r` (representing any
axisymmetric thickened baseline configuration $s^0$) is fixed by all `q : ZMod Ny`. -/
theorem cyclicRotFreeOp_radialAnnularFreeVec (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny]
    (r : Fin (Nx + 1) → ℝ) (q : ZMod Ny) :
    cyclicRotFreeOp Rin Rout Nx Ny q (radialAnnularFreeVec Rin Rout Nx Ny r) =
      radialAnnularFreeVec Rin Rout Nx Ny r := by
  ext ⟨k, i⟩
  have hvec : (WithLp.toLp 2 fun j ↦ radialAnnularFreeVec Rin Rout Nx Ny r
        (freeNodeShift q k, j)) =
      circleParam (r k.1.1) (2 * Real.pi * ((k.1.2 - q).val : ℝ) / (Ny : ℝ)) := by ext j; rfl
  rw [cyclicRotFreeOp_apply, hvec, toEuclideanLin_cyclicRotMat_circleParam, add_sub_cancel]; rfl
/-- The undeformed reference free-node vector `initialFreeVec` is fixed by every discrete
rotation `cyclicRotFreeOp ... q`. -/
theorem cyclicRotFreeOp_initialFreeVec (Rin Rout : ℝ) (Nx Ny : ℕ) [NeZero Ny] (q : ZMod Ny) :
    cyclicRotFreeOp Rin Rout Nx Ny q (annularTriangulation Rin Rout Nx Ny).initialFreeVec =
      (annularTriangulation Rin Rout Nx Ny).initialFreeVec := by
  have heq : (annularTriangulation Rin Rout Nx Ny).initialFreeVec =
      radialAnnularFreeVec Rin Rout Nx Ny (fun m ↦ annularLayerRadius Rin Rout Nx m.1) := by
    ext ⟨k, i⟩; rw [PlanarTriangulation.initialFreeVec_apply]; rfl
  rw [heq, cyclicRotFreeOp_radialAnnularFreeVec]

/-- Concrete $(R_{\mathrm{in}} = 1/2,\, R_{\mathrm{out}} = 1,\, N_x = 12,\, N_y = 92)$ bilayer
gut cross-section triangulation with $1{,}104$ free nodes and $2{,}208$ triangles. -/
abbrev gutMesh12x92 : PlanarTriangulation (AnnularNode 12 92) (AnnularTri 12 92) :=
  annularTriangulation (1 / 2) 1 12 92
/-- Joint intended-domain benchmark verification for `gutMesh12x92`, bundling universal strict
counterclockwise orientation, exact counts ($1{,}104$ free nodes and $2{,}208$ elements), the
inter-layer similarity ratio bound $1.059 < 2^{1/12} < 1.060$, reference nonsingularity, zero
undeformed energy at $g = 1$, $C_{92}$ rotational invariance, vanishing gradient, positive
semidefinite Hessian, and $m = 2$ bilayer interface force equilibrium. -/
theorem gutMesh12x92_benchmark (μg Kg μng Kng : ℝ) (hμg : 0 ≤ μg) (hKg : 0 ≤ Kg)
    (hμng : 0 ≤ μng) (hKng : 0 ≤ Kng) :
    gutMesh12x92.AllCounterclockwise ∧
      Fintype.card gutMesh12x92.FreeNode = 1104 ∧
      Fintype.card (AnnularTri 12 92) = 2208 ∧
      (1.059 < annularLayerRatio (1 / 2) 1 12 ∧ annularLayerRatio (1 / 2) 1 12 < 1.060) ∧
      gutMesh12x92.IsNonsingularDeformation gutMesh12x92.initialFreeVec ∧
      gutDiscreteEnergy (1 / 2) 1 12 92 μg Kg μng Kng 1 gutMesh12x92.initialFreeVec = 0 ∧
      (∀ q : ZMod 92, cyclicRotFreeOp (1 / 2) 1 12 92 q gutMesh12x92.initialFreeVec =
        gutMesh12x92.initialFreeVec) ∧
      gradient (gutDiscreteEnergy (1 / 2) 1 12 92 μg Kg μng Kng 1)
        gutMesh12x92.initialFreeVec = 0 ∧
      (Optimization.hessianMat (gutDiscreteEnergy (1 / 2) 1 12 92 μg Kg μng Kng 1)
        gutMesh12x92.initialFreeVec).PosSemidef ∧
      (∀ ℓ : ZMod 92,
        let k : gutMesh12x92.FreeNode := ⟨(⟨2, by decide⟩, ℓ), decide_eq_true (by dsimp; decide)⟩
        (∃ α ∈ gutMesh12x92.incidentTriangles k.1, isGrowingAnnularTri α = true) ∧
        (∃ α ∈ gutMesh12x92.incidentTriangles k.1, isGrowingAnnularTri α = false) ∧
        assembledNodalForce gutMesh12x92
          (fun α ↦ neoHookeanEnergy (annularElemModulus μg μng α) (annularElemModulus Kg Kng α))
          (annularElemGrowth 1) gutMesh12x92.initialFreeVec k = 0) := by
  have hccw : gutMesh12x92.AllCounterclockwise :=
    allCounterclockwise_annularTriangulation (by norm_num) (by norm_num) (by decide) (by decide)
  have hns := hccw.isNonsingularDeformation_initialFreeVec
  have hG : ∀ α : AnnularTri 12 92, 0 < growthJacobian (annularElemGrowth 1 α) := fun α ↦ by
    rw [annularElemGrowth_one, growthJacobian_one]; exact one_pos
  have hFe : ∀ α : AnnularTri 12 92,
      (elemElasticDeformation (gutMesh12x92.elemRefCoord α)
        (gutMesh12x92.elemDeformedCoord gutMesh12x92.initialFreeVec α)
        (annularElemGrowth 1 α)).IsSO2 := fun α ↦ by
    have hdet := (isCounterclockwiseTri_iff.mp
      (PlanarTriangulation.allCounterclockwise_iff.mp hccw α)).ne'
    rw [gutMesh12x92.elemDeformedCoord_initialFreeVec, annularElemGrowth_one,
      elemElasticDeformation_def, inv_one, Matrix.mul_one, ← elemDeformationGrad_def,
      elemDeformationGrad_self hdet]
    exact rotMat2D_zero ▸ isSO2_rotMat2D 0
  have hμ : ∀ α : AnnularTri 12 92, 0 ≤ annularElemModulus μg μng α := fun α ↦ by
    rw [annularElemModulus_def]; split_ifs <;> assumption
  have hK : ∀ α : AnnularTri 12 92, 0 ≤ annularElemModulus Kg Kng α := fun α ↦ by
    rw [annularElemModulus_def]; split_ifs <;> assumption
  have hgrad0 : gradient (gutDiscreteEnergy (1 / 2) 1 12 92 μg Kg μng Kng 1)
      gutMesh12x92.initialFreeVec = 0 := by
    rw [funext (gutDiscreteEnergy_def (1 / 2) 1 12 92 μg Kg μng Kng 1)]
    exact gradient_globalNeoHookeanEnergy_eq_zero_of_isSO2 hccw _ _ hG hFe
  have hpsd : (Optimization.hessianMat (gutDiscreteEnergy (1 / 2) 1 12 92 μg Kg μng Kng 1)
      gutMesh12x92.initialFreeVec).PosSemidef := by
    rw [funext (gutDiscreteEnergy_def (1 / 2) 1 12 92 μg Kg μng Kng 1)]
    exact posSemidef_hessianMat_globalNeoHookeanEnergy_of_isSO2 hccw hμ hK hG hFe
  obtain ⟨hiface, _, _, hbal, _⟩ := gutDiscreteEnergy_bilayer_assembly
    (by norm_num) (by norm_num) (by decide) (by decide) μg Kg μng Kng 1 one_ne_zero hns
  have hforce : ∀ ℓ : ZMod 92,
      let k : gutMesh12x92.FreeNode := ⟨(⟨2, by decide⟩, ℓ), decide_eq_true (by dsimp; decide)⟩
      (∃ α ∈ gutMesh12x92.incidentTriangles k.1, isGrowingAnnularTri α = true) ∧
      (∃ α ∈ gutMesh12x92.incidentTriangles k.1, isGrowingAnnularTri α = false) ∧
      assembledNodalForce gutMesh12x92
        (fun α ↦ neoHookeanEnergy (annularElemModulus μg μng α) (annularElemModulus Kg Kng α))
        (annularElemGrowth 1) gutMesh12x92.initialFreeVec k = 0 := fun ℓ ↦ by
    obtain ⟨⟨αg, hαg_mem, hαg_grow, -⟩, ⟨αng, hαng_mem, hαng_ngrow, -⟩⟩ := hiface ℓ
    exact ⟨⟨αg, hαg_mem, hαg_grow⟩, ⟨αng, hαng_mem, hαng_ngrow⟩, (hbal.mp hgrad0) _⟩
  exact ⟨hccw, by rw [gutMesh12x92, card_annularFreeNode], by rw [card_annularTri],
    annularLayerRatio_gutBenchmark_bounds, hns,
    gutDiscreteEnergy_one_initialFreeVec (by norm_num) (by norm_num) (by decide) (by decide)
      μg Kg μng Kng,
    cyclicRotFreeOp_initialFreeVec (1 / 2) 1 12 92, hgrad0, hpsd, hforce⟩

end Papers.arxiv_2402_10923
