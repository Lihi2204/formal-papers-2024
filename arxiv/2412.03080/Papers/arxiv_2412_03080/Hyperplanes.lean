module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.ModelSpaces

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Standard Parametrizations, Tangent Spaces, Hyperplanes, Slant Angle, and Orthonormal Frames

Standard polar, hyperbolic, and Euclidean parametrizations $\Phi^n$, tangent spaces
$T_{\mathbf{c}}\mathbb{X}^n$ and positive definiteness of $\langle \cdot, \cdot \rangle$ on
$T_{\mathbf{c}}\mathbb{X}^n$, totally geodesic hyperplanes $\mathbb{X}^{n-1}_{\mathbf{p},
\mathbf{c}} = \mathbf{p}^{\perp} \cap \mathbb{X}^n$ with slant-angle formula
$\cos \theta = |\langle \mathbf{t}, \mathbf{p} \rangle|$, and $J_{n+1}$-orthonormal
adapted frames $F = (\mathbf{p}, \mathbf{n}_1, \dots, \mathbf{n}_{n-1}, \mathbf{c})$ yielding
the hyperplane parametrization $\mathbf{r} = F [0; \Phi^{n-1}]^T$.

## Main declarations

* `Papers.arxiv_2412_03080.stdParam`,
  `Papers.arxiv_2412_03080.stdParam_mem_modelSet`,
  `Papers.arxiv_2412_03080.stdParamModel`,
  `Papers.arxiv_2412_03080.continuous_stdParamModel`:
  unified standard parametrization $\Phi^n : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{X}^n$
  in Euclidean, spherical, and hyperbolic spaces.
* `Papers.arxiv_2412_03080.tangentPlaneAt`,
  `Papers.arxiv_2412_03080.tangentSpaceAt`,
  `Papers.arxiv_2412_03080.ambientBilin_tangent_pos_of_ne_zero`,
  `Papers.arxiv_2412_03080.finrank_tangentSpaceAt`:
  tangent planes and tangent spaces $T_{\mathbf{c}}\mathbb{X}^n$, positive definiteness of
  `ambientBilin` on $T_{\mathbf{c}}\mathbb{X}^n$, and `finrank = n`.
* `Papers.arxiv_2412_03080.PolarVector`,
  `Papers.arxiv_2412_03080.hyperplaneAt`,
  `Papers.arxiv_2412_03080.slantCos`,
  `Papers.arxiv_2412_03080.slantCos_eq_abs_ambientBilin`,
  `Papers.arxiv_2412_03080.slantAngle`,
  `Papers.arxiv_2412_03080.cos_slantAngle_eq_abs_ambientBilin`:
  polar vectors, hyperplanes $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}}$, unit tangent vectors,
  and slant-angle formula.
* `Papers.arxiv_2412_03080.exists_jOrthonormal_last_col`,
  `Papers.arxiv_2412_03080.exists_hyperplaneFrame`,
  `Papers.arxiv_2412_03080.hyperplaneParam`,
  `Papers.arxiv_2412_03080.hyperplaneParamModel_mem_hyperplaneAt`,
  `Papers.arxiv_2412_03080.hyperplaneParamModel`:
  existence of $J_{n+1}$-orthonormal hyperplane frames
  $F = (\mathbf{p}, \mathbf{n}_1, \dots, \mathbf{n}_{n-1}, \mathbf{c})$ and hyperplane
  parametrization via $\Phi^{n-1}$ (`\label{eqn:X^{n-1}(p,c)}`).

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Section 2,
  equations (208–244), Subsection 2.3 (`\label{f10}`, `\label{eqn:X^{n-1}(p,c)}`, lines 258–361).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Standard Parametrization $\Phi^n$ of $\mathbb{E}^n$, $\mathbb{S}^n$, $\mathbb{H}^n$ -/

/-- Recursive unit-sphere parametrization in $\mathbb{R}^{m+1}$ (`Fin (m + 1) → ℝ`) matching the
paper's reverse-ordered $(\sin \varphi_1 \cdots \sin \varphi_m, \dots, \cos \varphi_1)$ convention
(`m` angle variables). -/
def unitSphereParam : ∀ (m : ℕ), (Fin m → ℝ) → Fin (m + 1) → ℝ
  | 0, _ => fun _ ↦ 1
  | m + 1, φ =>
      Fin.snoc (fun i : Fin (m + 1) ↦
        Real.sin (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i) (Real.cos (φ 0))

@[simp, grind =] theorem unitSphereParam_zero (φ : Fin 0 → ℝ) (i : Fin 1) :
    unitSphereParam 0 φ i = 1 := by rfl

@[simp, grind =] theorem unitSphereParam_succ_castSucc {m : ℕ} (φ : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    unitSphereParam (m + 1) φ i.castSucc =
      Real.sin (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i := by
  simp [unitSphereParam]

@[simp, grind =] theorem unitSphereParam_succ_last {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    unitSphereParam (m + 1) φ (Fin.last (m + 1)) = Real.cos (φ 0) := by
  simp [unitSphereParam]

/-- Squared Euclidean norm of `unitSphereParam m φ` equals `1` for every `m : ℕ`. -/
theorem sum_sq_unitSphereParam (m : ℕ) (φ : Fin m → ℝ) :
    ∑ i : Fin (m + 1), unitSphereParam m φ i ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [unitSphereParam_succ_castSucc, unitSphereParam_succ_last]
      have hmul : ∑ i : Fin (k + 1),
          (Real.sin (φ 0) * unitSphereParam k (fun j ↦ φ j.succ) i) ^ 2 =
          Real.sin (φ 0) ^ 2 *
            ∑ i : Fin (k + 1), unitSphereParam k (fun j ↦ φ j.succ) i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, ih (fun j ↦ φ j.succ), mul_one, Real.sin_sq_add_cos_sq]

/-- Continuity of `unitSphereParam m`. -/
theorem continuous_unitSphereParam : ∀ (m : ℕ),
    Continuous (unitSphereParam m : (Fin m → ℝ) → Fin (m + 1) → ℝ)
  | 0 => continuous_const
  | m + 1 => by
      refine continuous_pi fun i ↦ Fin.lastCases ?_ ?_ i
      · simp only [unitSphereParam_succ_last]
        exact Real.continuous_cos.comp (continuous_apply 0)
      · intro k
        simp only [unitSphereParam_succ_castSucc]
        refine (Real.continuous_sin.comp (continuous_apply 0)).mul ?_
        exact (continuous_apply k).comp
          ((continuous_unitSphereParam m).comp (continuous_pi fun j ↦ continuous_apply j.succ))

/-- Standard parametrization $\Phi^n : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}^{n+1}$
from Section 2 (lines 208–235): Cartesian `(x_1, ..., x_n, 1)` for $\mathbb{E}^n$, spherical
coordinates for $\mathbb{S}^n$, and hyperbolic polar coordinates for $\mathbb{H}^n$. -/
def stdParam (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) : Ambient n :=
  match G, n with
  | .euclidean, _ => WithLp.toLp 2 (Fin.snoc φ 1)
  | .spherical, 0 => WithLp.toLp 2 (fun _ ↦ 1)
  | .spherical, m + 1 =>
      WithLp.toLp 2 (Fin.snoc
        (fun i : Fin (m + 1) ↦ Real.sin (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i)
        (Real.cos (φ 0)))
  | .hyperbolic, 0 => WithLp.toLp 2 (fun _ ↦ 1)
  | .hyperbolic, m + 1 =>
      WithLp.toLp 2 (Fin.snoc
        (fun i : Fin (m + 1) ↦ Real.sinh (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i)
        (Real.cosh (φ 0)))

theorem stdParam_def (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) :
    stdParam G n φ =
      match G, n with
      | .euclidean, _ => WithLp.toLp 2 (Fin.snoc φ 1)
      | .spherical, 0 => WithLp.toLp 2 (fun _ ↦ 1)
      | .spherical, m + 1 =>
          WithLp.toLp 2 (Fin.snoc
            (fun i : Fin (m + 1) ↦ Real.sin (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i)
            (Real.cos (φ 0)))
      | .hyperbolic, 0 => WithLp.toLp 2 (fun _ ↦ 1)
      | .hyperbolic, m + 1 =>
          WithLp.toLp 2 (Fin.snoc
            (fun i : Fin (m + 1) ↦ Real.sinh (φ 0) * unitSphereParam m (fun j ↦ φ j.succ) i)
            (Real.cosh (φ 0))) := by rfl

/-- For every geometry `G` and dimension `n`, `stdParam G n φ` lies on `modelSet G n`. -/
theorem stdParam_mem_modelSet (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) :
    stdParam G n φ ∈ modelSet G n := by
  cases G
  · simp [stdParam_def, modelSet_def]
  · cases n with
    | zero =>
        rw [mem_modelSet_spherical, ambientBilin_apply]
        simp [stdParam_def]
    | succ k =>
        rw [mem_modelSet_spherical, ambientBilin_apply, deltaSign_spherical, one_mul]
        simp only [stdParam_def, Fin.snoc_castSucc, Fin.snoc_last]
        have hmul : ∑ i : Fin (k + 1),
            (Real.sin (φ 0) * unitSphereParam k (fun j ↦ φ j.succ) i) *
              (Real.sin (φ 0) * unitSphereParam k (fun j ↦ φ j.succ) i) =
            Real.sin (φ 0) ^ 2 *
              ∑ i : Fin (k + 1), unitSphereParam k (fun j ↦ φ j.succ) i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmul, sum_sq_unitSphereParam k (fun j ↦ φ j.succ), mul_one, ← pow_two,
          Real.sin_sq_add_cos_sq]
  · cases n with
    | zero =>
        rw [mem_modelSet_hyperbolic, ambientBilin_apply]
        simp [stdParam_def]
    | succ k =>
        rw [mem_modelSet_hyperbolic, ambientBilin_apply, deltaSign_hyperbolic]
        simp only [stdParam_def, Fin.snoc_castSucc, Fin.snoc_last]
        refine ⟨?_, Real.cosh_pos (φ 0)⟩
        have hmul : ∑ i : Fin (k + 1),
            (Real.sinh (φ 0) * unitSphereParam k (fun j ↦ φ j.succ) i) *
              (Real.sinh (φ 0) * unitSphereParam k (fun j ↦ φ j.succ) i) =
            Real.sinh (φ 0) ^ 2 *
              ∑ i : Fin (k + 1), unitSphereParam k (fun j ↦ φ j.succ) i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmul, sum_sq_unitSphereParam k (fun j ↦ φ j.succ), mul_one]
        have h := Real.cosh_sq_sub_sinh_sq (φ 0)
        linarith

/-- Standard parametrization landing in `ModelSpace G n`. -/
def stdParamModel (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) : ModelSpace G n :=
  ⟨stdParam G n φ, stdParam_mem_modelSet G n φ⟩

theorem stdParamModel_def (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) :
    stdParamModel G n φ = ⟨stdParam G n φ, stdParam_mem_modelSet G n φ⟩ := by rfl

@[simp, grind =] theorem val_stdParamModel (G : GeometryKind) (n : ℕ) (φ : Fin n → ℝ) :
    (stdParamModel G n φ).val = stdParam G n φ := by rfl

/-- Continuity of `stdParam G n`. -/
theorem continuous_stdParam (G : GeometryKind) (n : ℕ) :
    Continuous (stdParam G n : (Fin n → ℝ) → Ambient n) := by
  cases G
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ Fin.lastCases ?_ ?_ i)
    · have heq : (fun φ : Fin n → ℝ ↦ (stdParam .euclidean n φ) (Fin.last n)) = fun _ ↦ 1 := by
        ext φ; simp [stdParam_def]
      simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (1 : ℝ)))
    · intro k
      simpa [stdParam_def] using (continuous_apply k : Continuous fun φ : Fin n → ℝ ↦ φ k)
  · cases n with
    | zero =>
        change Continuous (fun _ : Fin 0 → ℝ ↦ (WithLp.toLp 2 (fun _ ↦ 1) : Ambient 0))
        exact continuous_const
    | succ k =>
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ Fin.lastCases ?_ ?_ i)
        · simp only [Fin.snoc_last]
          exact Real.continuous_cos.comp (continuous_apply 0)
        · intro j
          simp only [Fin.snoc_castSucc]
          refine (Real.continuous_sin.comp (continuous_apply 0)).mul ?_
          exact (continuous_apply j).comp
            ((continuous_unitSphereParam k).comp (continuous_pi fun m ↦ continuous_apply m.succ))
  · cases n with
    | zero =>
        change Continuous (fun _ : Fin 0 → ℝ ↦ (WithLp.toLp 2 (fun _ ↦ 1) : Ambient 0))
        exact continuous_const
    | succ k =>
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ Fin.lastCases ?_ ?_ i)
        · simp only [Fin.snoc_last]
          exact Real.continuous_cosh.comp (continuous_apply 0)
        · intro j
          simp only [Fin.snoc_castSucc]
          refine (Real.continuous_sinh.comp (continuous_apply 0)).mul ?_
          exact (continuous_apply j).comp
            ((continuous_unitSphereParam k).comp (continuous_pi fun m ↦ continuous_apply m.succ))

/-- Continuity of `stdParamModel G n`. -/
theorem continuous_stdParamModel (G : GeometryKind) (n : ℕ) :
    Continuous (stdParamModel G n : (Fin n → ℝ) → ModelSpace G n) := by
  rw [ModelSpace.isInducing_val.continuous_iff]
  exact continuous_stdParam G n

/-! ### 2. Tangent Spaces $T_{\mathbf{c}}\mathbb{X}^n$ and Positive Definiteness -/

/-- The affine tangent plane at `c : ModelSpace G n` inside $\mathbb{R}^{n+1}$ (lines 275–281):
`{x | x (Fin.last n) = 1}` for $\mathbb{E}^n$ and `{x | ⟨x, c⟩ = δ_X}` for $\mathbb{S}^n$ or
$\mathbb{H}^n$. -/
def tangentPlaneAt {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) : Set (Ambient n) :=
  match G with
  | .euclidean => {x | x (Fin.last n) = 1}
  | .spherical => {x | ambientBilin .spherical n x c.val = 1}
  | .hyperbolic => {x | ambientBilin .hyperbolic n x c.val = -1}

theorem tangentPlaneAt_def {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) :
    tangentPlaneAt c =
      match G with
      | .euclidean => {x | x (Fin.last n) = 1}
      | .spherical => {x | ambientBilin .spherical n x c.val = 1}
      | .hyperbolic => {x | ambientBilin .hyperbolic n x c.val = -1} := by rfl

/-- The linear tangent space $T_{\mathbf{c}}\mathbb{X}^n \subset \mathbb{R}^{n+1}$ (lines
284–288): `{v | v (Fin.last n) = 0}` for $\mathbb{E}^n$ and `{v | ⟨v, c⟩ = 0}` for
$\mathbb{S}^n, \mathbb{H}^n$. -/
def tangentSpaceAt {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) : Submodule ℝ (Ambient n) :=
  match G with
  | .euclidean => ((LinearMap.proj (Fin.last n) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap).ker
  | .spherical => (ambientBilin .spherical n c.val).ker
  | .hyperbolic => (ambientBilin .hyperbolic n c.val).ker

@[simp, grind =] theorem mem_tangentSpaceAt_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    (v : Ambient n) : v ∈ tangentSpaceAt c ↔ v (Fin.last n) = 0 := Iff.rfl

@[simp, grind =] theorem mem_tangentSpaceAt_spherical {n : ℕ} (c : ModelSpace .spherical n)
    (v : Ambient n) : v ∈ tangentSpaceAt c ↔ ambientBilin .spherical n v c.val = 0 := by
  simp [tangentSpaceAt, ambientBilin_comm .spherical]

@[simp, grind =] theorem mem_tangentSpaceAt_hyperbolic {n : ℕ} (c : ModelSpace .hyperbolic n)
    (v : Ambient n) : v ∈ tangentSpaceAt c ↔ ambientBilin .hyperbolic n v c.val = 0 := by
  simp [tangentSpaceAt, ambientBilin_comm .hyperbolic]

/-- Unified characterization of `tangentSpaceAt c`: `v ∈ tangentSpaceAt c` if and only if
`c.val + v ∈ tangentPlaneAt c`. -/
theorem mem_tangentSpaceAt_iff_add_mem_tangentPlaneAt {G : GeometryKind} {n : ℕ}
    (c : ModelSpace G n) (v : Ambient n) :
    v ∈ tangentSpaceAt c ↔ c.val + v ∈ tangentPlaneAt c := by
  cases G
  · simp [tangentPlaneAt_def, c.last_val_euclidean]
  · rw [mem_tangentSpaceAt_spherical, tangentPlaneAt_def]
    change ambientBilin .spherical n v c.val = 0 ↔ ambientBilin .spherical n (c.val + v) c.val = 1
    rw [map_add, LinearMap.add_apply, c.ambientBilin_val_self_spherical]
    constructor <;> intro h <;> linarith
  · rw [mem_tangentSpaceAt_hyperbolic, tangentPlaneAt_def]
    change ambientBilin .hyperbolic n v c.val = 0 ↔
      ambientBilin .hyperbolic n (c.val + v) c.val = -1
    rw [map_add, LinearMap.add_apply, c.ambientBilin_val_self_hyperbolic]
    constructor <;> intro h <;> linarith

/-- On $\mathbb{H}^n$, `ambientBilin .hyperbolic n` satisfies the quantitative spatial lower bound
$\|\mathbf{v}_{\text{sp}}\|^2 / c_{n+1}^2 \le \langle \mathbf{v}, \mathbf{v} \rangle$ for
every $\mathbf{v} \in T_{\mathbf{c}}\mathbb{H}^n$. -/
theorem spatial_norm_sq_div_le_ambientBilin_tangent_hyperbolic {n : ℕ}
    (c : ModelSpace .hyperbolic n) {v : Ambient n} (hv : v ∈ tangentSpaceAt c) :
    ‖spatialCoords v‖ ^ 2 / c.val (Fin.last n) ^ 2 ≤ ambientBilin .hyperbolic n v v := by
  have hmem := (mem_tangentSpaceAt_hyperbolic c v).mp hv
  rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply] at hmem
  have hinner : ⟪spatialCoords v, spatialCoords c.val⟫ =
      v (Fin.last n) * c.val (Fin.last n) := by
    have h0 : ⟪spatialCoords v, spatialCoords c.val⟫ - v (Fin.last n) * c.val (Fin.last n) = 0 :=
      hmem
    linarith
  have hcs := real_inner_mul_inner_self_le (spatialCoords v) (spatialCoords c.val)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hinner] at hcs
  have hc_sq : c.val (Fin.last n) ^ 2 - ‖spatialCoords c.val‖ ^ 2 = 1 := by
    have hself := c.ambientBilin_val_self_hyperbolic
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
      TauCeti.minkowskiNormSq_def] at hself
    linarith
  rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
    TauCeti.minkowskiNormSq_def]
  have hcpos : 0 < c.val (Fin.last n) := c.last_val_pos_hyperbolic
  rw [div_le_iff₀ (sq_pos_of_pos hcpos)]
  nlinarith

/-- **Positive definiteness on tangent spaces** (line 292): in every geometry `G`, for every
nonzero tangent vector $\mathbf{v} \in T_{\mathbf{c}}\mathbb{X}^n \setminus \{\mathbf{0}\}$,
$\langle \mathbf{v}, \mathbf{v} \rangle > 0$. -/
theorem ambientBilin_tangent_pos_of_ne_zero {G : GeometryKind} {n : ℕ} (c : ModelSpace G n)
    {v : Ambient n} (hv : v ∈ tangentSpaceAt c) (hne : v ≠ 0) :
    0 < ambientBilin G n v v := by
  cases G
  · rw [ambientBilin_euclidean, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · rw [ambientBilin_spherical, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · have hsp_ne : spatialCoords v ≠ 0 := by
      intro h0
      apply hne
      have hmem := (mem_tangentSpaceAt_hyperbolic c v).mp hv
      rw [ambientBilin_apply, deltaSign_hyperbolic] at hmem
      have hsum : ∑ i : Fin n, v i.castSucc * c.val i.castSucc = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : spatialCoords v i = 0 := by rw [h0]; rfl
        rw [spatialCoords_apply] at hi
        rw [hi, zero_mul]
      rw [hsum, zero_add] at hmem
      have hlast : v (Fin.last n) = 0 := by
        have hcpos : 0 < c.val (Fin.last n) := c.last_val_pos_hyperbolic
        nlinarith
      ext i
      refine Fin.lastCases hlast (fun k ↦ ?_) i
      have hk : spatialCoords v k = 0 := by rw [h0]; rfl
      simpa using hk
    have hle := spatial_norm_sq_div_le_ambientBilin_tangent_hyperbolic c hv
    have hpos : 0 < ‖spatialCoords v‖ ^ 2 / c.val (Fin.last n) ^ 2 :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hsp_ne))
        (sq_pos_of_pos c.last_val_pos_hyperbolic)
    exact lt_of_lt_of_le hpos hle

/-- Nonnegativity of `ambientBilin` on `tangentSpaceAt c`. -/
theorem ambientBilin_tangent_nonneg {G : GeometryKind} {n : ℕ} (c : ModelSpace G n)
    {v : Ambient n} (hv : v ∈ tangentSpaceAt c) : 0 ≤ ambientBilin G n v v := by
  by_cases hne : v = 0
  · subst hne; simp
  · exact (ambientBilin_tangent_pos_of_ne_zero c hv hne).le

/-- Cauchy–Schwarz inequality for `ambientBilin` restricted to `tangentSpaceAt c`. -/
theorem ambientBilin_tangent_cauchy_schwarz {G : GeometryKind} {n : ℕ} (c : ModelSpace G n)
    {u v : Ambient n} (hu : u ∈ tangentSpaceAt c) (hv : v ∈ tangentSpaceAt c) :
    ambientBilin G n u v ^ 2 ≤ ambientBilin G n u u * ambientBilin G n v v := by
  have hquad : ∀ t : ℝ, 0 ≤ ambientBilin G n (u + t • v) (u + t • v) := fun t ↦ by
    refine ambientBilin_tangent_nonneg c (Submodule.add_mem _ hu (Submodule.smul_mem _ t hv))
  have hpoly : ∀ t : ℝ, 0 ≤ ambientBilin G n v v * t ^ 2 +
      (2 * ambientBilin G n u v) * t + ambientBilin G n u u := fun t ↦ by
    have h := hquad t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ambientBilin_comm G v u] at h
    linarith
  by_cases hvv : ambientBilin G n v v = 0
  · have huv0 : ambientBilin G n u v = 0 := by
      by_contra huv
      have hbad := hpoly (-(ambientBilin G n u u + 1) / (2 * ambientBilin G n u v))
      rw [hvv, zero_mul, zero_add] at hbad
      have hmul : 2 * ambientBilin G n u v *
          (-(ambientBilin G n u u + 1) / (2 * ambientBilin G n u v)) =
          -(ambientBilin G n u u + 1) := by
        field_simp [huv]
      rw [hmul] at hbad
      linarith
    rw [huv0, hvv, mul_zero, zero_pow two_ne_zero]
  · have hvv_pos : 0 < ambientBilin G n v v :=
      lt_of_le_of_ne (ambientBilin_tangent_nonneg c hv) (Ne.symm hvv)
    have hval := hpoly (-(ambientBilin G n u v) / ambientBilin G n v v)
    have hmul : ambientBilin G n v v *
        (-(ambientBilin G n u v) / ambientBilin G n v v) ^ 2 +
        2 * ambientBilin G n u v * (-(ambientBilin G n u v) / ambientBilin G n v v) +
        ambientBilin G n u u =
        (ambientBilin G n u u * ambientBilin G n v v - ambientBilin G n u v ^ 2) /
          ambientBilin G n v v := by
      field_simp [hvv_pos.ne']
      ring
    rw [hmul, div_nonneg_iff] at hval
    rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Dimension of `tangentSpaceAt c` equals `n`. -/
theorem finrank_tangentSpaceAt {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) :
    Module.finrank ℝ (tangentSpaceAt c) = n := by
  have hamb : Module.finrank ℝ (Ambient n) = n + 1 := finrank_euclideanSpace_fin
  cases G
  · set φ : Ambient n →ₗ[ℝ] ℝ :=
      (LinearMap.proj (Fin.last n) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ).comp
        (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨WithLp.toLp 2 (Pi.single (Fin.last n) r), by simp [φ]⟩
    have hrank : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hdim := φ.finrank_range_add_finrank_ker
    rw [hrank, hamb] at hdim
    change Module.finrank ℝ (LinearMap.ker φ) = n
    omega
  · set φ : Ambient n →ₗ[ℝ] ℝ := ambientBilin .spherical n c.val
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨r • c.val, by simp [φ, c.ambientBilin_val_self_spherical]⟩
    have hrank : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hdim := φ.finrank_range_add_finrank_ker
    rw [hrank, hamb] at hdim
    change Module.finrank ℝ (LinearMap.ker φ) = n
    omega
  · set φ : Ambient n →ₗ[ℝ] ℝ := ambientBilin .hyperbolic n c.val
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨(-r) • c.val, by
        change ambientBilin .hyperbolic n c.val ((-r) • c.val) = r
        rw [map_smul, smul_eq_mul, c.ambientBilin_val_self_hyperbolic]; ring⟩
    have hrank : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hdim := φ.finrank_range_add_finrank_ker
    rw [hrank, hamb] at hdim
    change Module.finrank ℝ (LinearMap.ker φ) = n
    omega

/-! ### 3. Totally Geodesic Hyperplanes $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}}$ and
Slant Angle -/

/-- A unit polar vector for a totally geodesic hyperplane in $\mathbb{X}^n$ passing through
$\mathbf{c}$: `vec ∈ Ambient n` satisfying $\mathbf{vec} \in T_{\mathbf{c}}\mathbb{X}^n$ and
$\langle \mathbf{vec}, \mathbf{vec} \rangle = 1$ (lines 267–270, 289). -/
@[ext]
structure PolarVector {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) where
  /-- Ambient polar vector $\mathbf{p} \in \mathbb{R}^{n+1}$. -/
  vec : Ambient n
  /-- Orthogonality $\mathbf{p} \in T_{\mathbf{c}}\mathbb{X}^n$. -/
  mem_tangent : vec ∈ tangentSpaceAt c
  /-- Unit normalization $\langle \mathbf{p}, \mathbf{p} \rangle = 1$. -/
  unit_bilin : ambientBilin G n vec vec = 1

/-- The hyperplane $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}} = \mathbf{p}^{\perp} \cap
\mathbb{X}^n$ passing through $\mathbf{c}$ with polar vector $\mathbf{p}$ for
$G \neq \mathrm{.euclidean}$ (lines 265, 272, 326). -/
def hyperplaneAt {G : GeometryKind} (_hG : G ≠ .euclidean) {n : ℕ} {c : ModelSpace G n}
    (p : PolarVector c) : Set (ModelSpace G n) :=
  {x | ambientBilin G n x.val p.vec = 0}

theorem hyperplaneAt_def {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ} {c : ModelSpace G n}
    (p : PolarVector c) :
    hyperplaneAt hG p = {x : ModelSpace G n | ambientBilin G n x.val p.vec = 0} := by rfl

@[simp, grind =] theorem mem_hyperplaneAt {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    {c : ModelSpace G n} (p : PolarVector c) (x : ModelSpace G n) :
    x ∈ hyperplaneAt hG p ↔ ambientBilin G n x.val p.vec = 0 := Iff.rfl

/-- The basepoint $\mathbf{c}$ lies in $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}}$ whenever
$G \neq \mathrm{.euclidean}$. -/
theorem base_mem_hyperplaneAt {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    {c : ModelSpace G n} (p : PolarVector c) : c ∈ hyperplaneAt hG p := by
  cases G
  · exact False.elim (hG rfl)
  · rw [mem_hyperplaneAt hG, ambientBilin_comm]
    exact (mem_tangentSpaceAt_spherical c p.vec).mp p.mem_tangent
  · rw [mem_hyperplaneAt hG, ambientBilin_comm]
    exact (mem_tangentSpaceAt_hyperbolic c p.vec).mp p.mem_tangent

/-- Cosine of the slant angle between a unit tangent vector $\mathbf{t} \in
T_{\mathbf{c}}\mathbb{X}^n$ and the hyperplane $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}}$
(`\label{f10}`, lines 300–305): $\cos \theta = |\langle \mathbf{t}, \mathbf{p} \rangle| /
\sqrt{\langle \mathbf{t}, \mathbf{t} \rangle \langle \mathbf{p}, \mathbf{p} \rangle}$. -/
def slantCos {G : GeometryKind} {n : ℕ} {c : ModelSpace G n} (p : PolarVector c)
    (t : Ambient n) : ℝ :=
  |ambientBilin G n t p.vec| /
    Real.sqrt (ambientBilin G n t t * ambientBilin G n p.vec p.vec)

theorem slantCos_def {G : GeometryKind} {n : ℕ} {c : ModelSpace G n} (p : PolarVector c)
    (t : Ambient n) :
    slantCos p t = |ambientBilin G n t p.vec| /
      Real.sqrt (ambientBilin G n t t * ambientBilin G n p.vec p.vec) := by rfl

/-- Simplified formula: for any unit tangent vector $\mathbf{t} \in
T_{\mathbf{c}}\mathbb{X}^n$ with $\langle \mathbf{t}, \mathbf{t} \rangle = 1$,
`slantCos p t = |ambientBilin G n t p.vec|`. -/
theorem slantCos_eq_abs_ambientBilin {G : GeometryKind} {n : ℕ} {c : ModelSpace G n}
    (p : PolarVector c) {t : Ambient n} (ht : ambientBilin G n t t = 1) :
    slantCos p t = |ambientBilin G n t p.vec| := by
  simp [slantCos_def, ht, p.unit_bilin]

/-- Range bound $0 \le \mathrm{slantCos}(\mathbf{p}, \mathbf{t}) \le 1$ for every nonzero
tangent vector $\mathbf{t} \in T_{\mathbf{c}}\mathbb{X}^n$. -/
theorem slantCos_mem_Icc {G : GeometryKind} {n : ℕ} {c : ModelSpace G n} (p : PolarVector c)
    {t : Ambient n} (ht_tan : t ∈ tangentSpaceAt c) (ht_ne : t ≠ 0) :
    slantCos p t ∈ Icc 0 1 := by
  have htt_pos : 0 < ambientBilin G n t t := ambientBilin_tangent_pos_of_ne_zero c ht_tan ht_ne
  have hpp : ambientBilin G n p.vec p.vec = 1 := p.unit_bilin
  have hcs := ambientBilin_tangent_cauchy_schwarz c ht_tan p.mem_tangent
  rw [hpp, mul_one] at hcs
  have habs : |ambientBilin G n t p.vec| ≤ Real.sqrt (ambientBilin G n t t) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  rw [slantCos_def, hpp, mul_one]
  refine ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  exact (div_le_one (Real.sqrt_pos.mpr htt_pos)).mpr habs

/-- Slant angle $\theta \in [0, \pi/2]$ defined by $\theta = \arccos(\mathrm{slantCos}(\mathbf{p},
\mathbf{t}))$. -/
def slantAngle {G : GeometryKind} {n : ℕ} {c : ModelSpace G n} (p : PolarVector c)
    (t : Ambient n) : ℝ :=
  Real.arccos (slantCos p t)

theorem slantAngle_def {G : GeometryKind} {n : ℕ} {c : ModelSpace G n} (p : PolarVector c)
    (t : Ambient n) : slantAngle p t = Real.arccos (slantCos p t) := by rfl

/-- Slant angle satisfies $\cos(\mathrm{slantAngle}(\mathbf{p}, \mathbf{t})) =
|\langle \mathbf{t}, \mathbf{p} \rangle|$ when $\langle \mathbf{t}, \mathbf{t} \rangle = 1$,
and lies in $[0, \pi/2]$. -/
theorem cos_slantAngle_eq_abs_ambientBilin {G : GeometryKind} {n : ℕ} {c : ModelSpace G n}
    (p : PolarVector c) {t : Ambient n} (ht_tan : t ∈ tangentSpaceAt c)
    (ht_unit : ambientBilin G n t t = 1) :
    Real.cos (slantAngle p t) = |ambientBilin G n t p.vec| ∧
      slantAngle p t ∈ Icc 0 (Real.pi / 2) := by
  have ht_ne : t ≠ 0 := by
    intro h0; subst h0; simp at ht_unit
  have hIcc := slantCos_mem_Icc p ht_tan ht_ne
  rw [slantCos_eq_abs_ambientBilin p ht_unit] at hIcc
  refine ⟨?_, ?_⟩
  · rw [slantAngle_def, slantCos_eq_abs_ambientBilin p ht_unit]
    exact Real.cos_arccos (by linarith [hIcc.1]) hIcc.2
  · rw [slantAngle_def, slantCos_eq_abs_ambientBilin p ht_unit]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hIcc.1⟩

/-! ### 4. $J_{n+1}$-Orthonormal Hyperplane Frames and Parametrization -/

/-- Build a matrix whose `j`-th column is `cols j`. -/
def matrixOfCols {n : ℕ} (cols : Fin (n + 1) → Ambient n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ cols j i

theorem matrixOfCols_def {n : ℕ} (cols : Fin (n + 1) → Ambient n) :
    matrixOfCols cols = Matrix.of fun i j ↦ cols j i := by rfl

@[simp, grind =] theorem colVec_matrixOfCols {n : ℕ} (cols : Fin (n + 1) → Ambient n)
    (j : Fin (n + 1)) : colVec (matrixOfCols cols) j = cols j := by
  ext i; simp [colVec_apply, matrixOfCols_def]

/-- Construct a $J_{n+1}$-orthonormal matrix whose last column is `c.val` for `G = .spherical`. -/
private lemma exists_jOrthonormal_last_col_spherical {n : ℕ} (c : ModelSpace .spherical n) :
    ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsJOrthonormal .spherical F ∧ colVec F (Fin.last n) = c.val := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
    (v := fun _ : Unit ↦ (ModelSpace.basePoint .spherical n).val)
    (w := fun _ : Unit ↦ c.val)
    (fun _ _ ↦ by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        (ModelSpace.basePoint .spherical n).norm_val_spherical, c.norm_val_spherical])
  let cols : Fin (n + 1) → Ambient n := fun j ↦ e (EuclideanSpace.single j 1)
  refine ⟨matrixOfCols cols, ?_, ?_⟩
  · rw [isJOrthonormal_iff_cols]
    intro i j
    rw [colVec_matrixOfCols, colVec_matrixOfCols, ambientBilin_spherical,
      e.inner_map_map]
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp
    · intro k
      rw [PiLp.inner_apply, Finset.sum_eq_zero]
      · simp [(Fin.castSucc_ne_last k).symm]
      · intro x _
        by_cases hx : x = Fin.last n
        · subst hx; simp [(Fin.castSucc_ne_last k).symm]
        · simp [hx]
    · intro k
      rw [PiLp.inner_apply, Finset.sum_eq_zero]
      · simp [Fin.castSucc_ne_last k]
      · intro x _
        by_cases hx : x = k.castSucc
        · subst hx; simp [Fin.castSucc_ne_last k]
        · simp [hx]
    · intro k l
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne : k.castSucc ≠ l.castSucc := fun hc ↦ hkl (Fin.castSucc_inj.mp hc)
        rw [PiLp.inner_apply, Finset.sum_eq_zero]
        · exact (gramMatrix_apply_of_ne .spherical hne.symm).symm
        · intro x _
          by_cases hx : x = l.castSucc
          · subst hx; simp [hne.symm]
          · simp [hx]
  · rw [colVec_matrixOfCols]
    simpa [cols, ModelSpace.val_basePoint] using he ()

/-- Construct a $J_{n+1}$-orthonormal matrix whose last column is `c.val` for `G = .hyperbolic`. -/
private lemma exists_jOrthonormal_last_col_hyperbolic {n : ℕ} (c : ModelSpace .hyperbolic n) :
    ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsJOrthonormal .hyperbolic F ∧ colVec F (Fin.last n) = c.val := by
  obtain ⟨L, hq, _, horigin⟩ :=
    SpaceForm.HyperbolicSpace.exists_isometry_to_origin (hyperbolicSpaceEquiv n c)
  have hbilin : ∀ u v : ℝ × EuclideanSpace ℝ (Fin n),
      TauCeti.lorentzForm (L.symm u) (L.symm v) = TauCeti.lorentzForm u v := fun u v ↦ by
    have hL_bilin : ∀ a b : ℝ × EuclideanSpace ℝ (Fin n),
        TauCeti.lorentzForm (L a) (L b) = TauCeti.lorentzForm a b := fun a b ↦ by
      have hab := hq (a + b)
      have ha := hq a
      have hb := hq b
      have hsub : TauCeti.lorentzForm (L (a + b)) (L (a + b)) =
          TauCeti.lorentzForm (a + b) (a + b) := by
        rw [TauCeti.lorentzForm_self, TauCeti.lorentzForm_self, hab]
      have hsa : TauCeti.lorentzForm (L a) (L a) = TauCeti.lorentzForm a a := by
        rw [TauCeti.lorentzForm_self, TauCeti.lorentzForm_self, ha]
      have hsb : TauCeti.lorentzForm (L b) (L b) = TauCeti.lorentzForm b b := by
        rw [TauCeti.lorentzForm_self, TauCeti.lorentzForm_self, hb]
      rw [map_add, TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply, Prod.fst_add, Prod.snd_add,
        Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right, inner_add_right,
        inner_add_left, inner_add_right, inner_add_right] at hsub
      rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply] at hsa hsb
      rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]
      have hcomm1 : ⟪(L b).2, (L a).2⟫ = ⟪(L a).2, (L b).2⟫ := real_inner_comm _ _
      have hcomm2 : ⟪b.2, a.2⟫ = ⟪a.2, b.2⟫ := real_inner_comm _ _
      linarith
    have h1 := hL_bilin (L.symm u) (L.symm v)
    rw [L.apply_symm_apply, L.apply_symm_apply] at h1
    exact h1.symm
  have hsymm_origin : L.symm (1, (0 : EuclideanSpace ℝ (Fin n))) =
      (c.val (Fin.last n), spatialCoords c.val) := by
    have h0 := congrArg
      (fun q : SpaceForm.HyperbolicSpace n (-1) ↦
        (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))) horigin
    rw [SpaceForm.HyperbolicSpace.coe_toHyperboloid_ofLorentz,
      coe_toHyperboloid_hyperbolicSpaceEquiv_apply,
      SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin] at h0
    have h1 := congrArg L.symm h0.symm
    rwa [L.symm_apply_apply] at h1
  let toAmb : (ℝ × EuclideanSpace ℝ (Fin n)) → Ambient n := fun v ↦
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ v.2 i) v.1)
  have htoAmb_bilin : ∀ u v : ℝ × EuclideanSpace ℝ (Fin n),
      ambientBilin .hyperbolic n (toAmb u) (toAmb v) = TauCeti.lorentzForm u v := fun u v ↦ by
    rw [ambientBilin_hyperbolic_eq_lorentzForm]
    have hlast : ∀ w : ℝ × EuclideanSpace ℝ (Fin n), (toAmb w) (Fin.last n) = w.1 := fun w ↦ by
      simp [toAmb]
    have hsp : ∀ w : ℝ × EuclideanSpace ℝ (Fin n), spatialCoords (toAmb w) = w.2 := fun w ↦ by
      ext i; simp [toAmb]
    rw [hlast u, hlast v, hsp u, hsp v]
  let stdPair : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) := fun j ↦
    Fin.lastCases (1, 0) (fun k ↦ (0, EuclideanSpace.single k 1)) j
  let cols : Fin (n + 1) → Ambient n := fun j ↦ toAmb (L.symm (stdPair j))
  refine ⟨matrixOfCols cols, ?_, ?_⟩
  · rw [isJOrthonormal_iff_cols]
    intro i j
    rw [colVec_matrixOfCols, colVec_matrixOfCols, htoAmb_bilin, hbilin]
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [stdPair]
    · intro k
      simp [stdPair, gramMatrix_apply_of_ne .hyperbolic (Fin.castSucc_ne_last k).symm]
    · intro k
      simp [stdPair]
    · intro k l
      simp only [stdPair, Fin.lastCases_castSucc, TauCeti.lorentzForm_apply, mul_zero, sub_zero]
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne : k.castSucc ≠ l.castSucc := fun hc ↦ hkl (Fin.castSucc_inj.mp hc)
        rw [gramMatrix_apply_of_ne .hyperbolic hne.symm, PiLp.inner_apply, Finset.sum_eq_zero]
        intro x _
        by_cases hx : x = l
        · subst hx; simp [hkl]
        · simp [hx]
  · rw [colVec_matrixOfCols]
    change toAmb (L.symm (stdPair (Fin.last n))) = c.val
    simp only [stdPair, Fin.lastCases_last, hsymm_origin]
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [toAmb]
    · intro k; simp [toAmb]

/-- Existence of a $J_{n+1}$-orthonormal frame `F` whose last column is `c.val` for
$G \neq \mathrm{.euclidean}$. -/
theorem exists_jOrthonormal_last_col {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (c : ModelSpace G n) :
    ∃ F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsJOrthonormal G F ∧ colVec F (Fin.last n) = c.val := by
  cases G
  · exact False.elim (hG rfl)
  · exact exists_jOrthonormal_last_col_spherical c
  · exact exists_jOrthonormal_last_col_hyperbolic c

/-- Build an $(n + 1) \times (n + 1)$ matrix extending an $n \times n$ matrix `Q` by a `1` in
the `(Fin.last n, Fin.last n)` entry. -/
private def blockDiagOne {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) j)
      (fun a ↦ Fin.lastCases (0 : ℝ) (fun b ↦ Q a b) j) i

/-- **Existence of $J_{n+1}$-orthonormal hyperplane frame** (lines 309–353): for any
$G \neq \mathrm{.euclidean}$, point $\mathbf{c} \in \mathbb{X}^{m+1}$, and polar vector
$\mathbf{p}$ at $\mathbf{c}$, there exists a $J_{m+2}$-orthonormal matrix
$F = (\mathbf{p}, \mathbf{n}_1, \dots, \mathbf{n}_m, \mathbf{c})$ with `colVec F 0 = p.vec` and
`colVec F (Fin.last (m + 1)) = c.val`. -/
theorem exists_hyperplaneFrame {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {c : ModelSpace G (m + 1)} (p : PolarVector c) :
    ∃ F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ,
      IsJOrthonormal G F ∧
      colVec F 0 = p.vec ∧
      colVec F (Fin.last (m + 1)) = c.val := by
  obtain ⟨F₀, hF₀, hF₀_last⟩ := exists_jOrthonormal_last_col hG c
  let uAmb : Ambient (m + 1) :=
    WithLp.toLp 2 ((gramMatrix G (m + 1) * F₀ᵀ * gramMatrix G (m + 1)) *ᵥ WithLp.ofLp p.vec)
  have hF₀_inv_left : (gramMatrix G (m + 1) * F₀ᵀ * gramMatrix G (m + 1)) * F₀ = 1 := by
    have h1 : gramMatrix G (m + 1) * (F₀ᵀ * gramMatrix G (m + 1) * F₀) =
        gramMatrix G (m + 1) * gramMatrix G (m + 1) := by
      rw [(isJOrthonormal_def G F₀).mp hF₀]
    rw [gramMatrix_mul_self] at h1
    simpa [Matrix.mul_assoc] using h1
  have hF₀_inv_right : F₀ * (gramMatrix G (m + 1) * F₀ᵀ * gramMatrix G (m + 1)) = 1 :=
    mul_eq_one_comm.mpr hF₀_inv_left
  have hp_reconstruct : WithLp.toLp 2 (F₀ *ᵥ WithLp.ofLp uAmb) = p.vec := by
    ext i
    simp only [uAmb]
    rw [Matrix.mulVec_mulVec, hF₀_inv_right, Matrix.one_mulVec]
  have huAmb_bilin : ambientBilin G (m + 1) uAmb uAmb = 1 := by
    have heq := ambientBilin_mulVec_of_isJOrthonormal hF₀ uAmb uAmb
    rw [hp_reconstruct] at heq
    rw [← heq, p.unit_bilin]
  have huAmb_last : uAmb (Fin.last (m + 1)) = 0 := by
    have hmul : ambientBilin G (m + 1) (WithLp.toLp 2 (F₀ *ᵥ WithLp.ofLp uAmb))
        (WithLp.toLp 2 (F₀ *ᵥ WithLp.ofLp (WithLp.toLp 2
          (Pi.single (Fin.last (m + 1)) (1 : ℝ))))) =
        ambientBilin G (m + 1) uAmb
          (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ))) :=
      ambientBilin_mulVec_of_isJOrthonormal hF₀ uAmb _
    have hlast_col : WithLp.toLp 2
        (F₀ *ᵥ WithLp.ofLp (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ)))) =
        colVec F₀ (Fin.last (m + 1)) := by
      ext i
      rw [WithLp.ofLp_toLp, colVec_apply]
      have hmv : (F₀ *ᵥ Pi.single (Fin.last (m + 1)) (1 : ℝ)) i = F₀ i (Fin.last (m + 1)) := by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      exact hmv
    rw [hp_reconstruct, hlast_col, hF₀_last] at hmul
    have htan : ambientBilin G (m + 1) p.vec c.val = 0 := by
      cases G
      · exact False.elim (hG rfl)
      · exact (mem_tangentSpaceAt_spherical c p.vec).mp p.mem_tangent
      · exact (mem_tangentSpaceAt_hyperbolic c p.vec).mp p.mem_tangent
    rw [htan] at hmul
    rw [ambientBilin_apply] at hmul
    have hsum0 : ∑ i : Fin (m + 1),
        uAmb i.castSucc * (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ)) :
          Ambient (m + 1)) i.castSucc = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Fin.castSucc_ne_last i]
    have hsingle1 : (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ)) :
        Ambient (m + 1)) (Fin.last (m + 1)) = 1 := by simp
    rw [hsum0, zero_add, hsingle1, mul_one] at hmul
    have hres := mul_eq_zero.mp hmul.symm
    exact hres.resolve_left (deltaSign_ne_zero G)
  let uSp : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun i : Fin (m + 1) ↦ uAmb i.castSucc)
  have huSp_norm : ‖uSp‖ = 1 := by
    have hsq : ‖uSp‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hbilin := huAmb_bilin
      rw [ambientBilin_apply, huAmb_last, zero_mul, mul_zero, add_zero] at hbilin
      simpa [uSp, Real.norm_eq_abs, sq_abs, pow_two] using hbilin
    nlinarith [norm_nonneg uSp]
  obtain ⟨eSp, heSp⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
    (v := fun _ : Unit ↦ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))
    (w := fun _ : Unit ↦ uSp)
    (fun _ _ ↦ by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, huSp_norm, one_pow]
      simp)
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ eSp (EuclideanSpace.single j 1) i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext i j
    have hinner : ⟪eSp (EuclideanSpace.single i (1 : ℝ)),
        eSp (EuclideanSpace.single j (1 : ℝ))⟫ =
        ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))),
          EuclideanSpace.single j (1 : ℝ)⟫ :=
      eSp.inner_map_map _ _
    rw [PiLp.inner_apply] at hinner
    simp only [RCLike.inner_apply, conj_trivial] at hinner
    calc (Qᵀ * Q) i j
        = ∑ k : Fin (m + 1), eSp (EuclideanSpace.single j 1) k *
            eSp (EuclideanSpace.single i 1) k := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ∑ k : Fin (m + 1), (EuclideanSpace.single j (1 : ℝ)) k *
            (EuclideanSpace.single i (1 : ℝ)) k := hinner
      _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
            rw [Finset.sum_eq_single j
              (fun k _ hkj ↦ by simp [hkj])
              (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := blockDiagOne Q
  have hB_orth : IsJOrthonormal G B := by
    rw [isJOrthonormal_iff_cols]
    intro i j
    rw [ambientBilin_apply]
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp only [colVec_apply, B, blockDiagOne, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero, zero_add, mul_one,
        gramMatrix_apply_last_last]
    · intro b
      simp only [colVec_apply, B, blockDiagOne, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
        gramMatrix_apply_of_ne G (Fin.castSucc_ne_last b).symm]
    · intro a
      simp only [colVec_apply, B, blockDiagOne, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero, zero_mul, add_zero,
        gramMatrix_apply_of_ne G (Fin.castSucc_ne_last a)]
    · intro a b
      simp only [colVec_apply, B, blockDiagOne, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, mul_zero, add_zero]
      have hqt := congrFun (congrFun hQ_orth b) a
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hqt
      have hsum : ∑ x : Fin (m + 1), Q x b * Q x a =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) b a := by
        simpa [Q] using hqt
      rw [hsum]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : b.castSucc ≠ a.castSucc := fun hc ↦ hab (Fin.castSucc_inj.mp hc).symm
        simp [Ne.symm hab, hne]
  refine ⟨F₀ * B, ?_, ?_, ?_⟩
  · rw [isJOrthonormal_def, Matrix.transpose_mul]
    calc Bᵀ * F₀ᵀ * gramMatrix G (m + 1) * (F₀ * B)
        = Bᵀ * (F₀ᵀ * gramMatrix G (m + 1) * F₀) * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * gramMatrix G (m + 1) * B := by rw [(isJOrthonormal_def G F₀).mp hF₀]
      _ = gramMatrix G (m + 1) := (isJOrthonormal_def G B).mp hB_orth
  · have hcol0 : colVec B 0 = uAmb := by
      ext i
      rw [colVec_apply]
      have h0_cast : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      refine Fin.lastCases ?_ ?_ i
      · rw [h0_cast]
        dsimp only [B, blockDiagOne]
        rw [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, huAmb_last]
      · intro k
        have hk : eSp (EuclideanSpace.single 0 1) k = uSp k := by rw [heSp ()]
        dsimp only [B, blockDiagOne]
        rw [Matrix.of_apply, Fin.lastCases_castSucc, h0_cast, Fin.lastCases_castSucc]
        simpa [Q, uSp] using hk
    ext i
    rw [colVec_apply, Matrix.mul_apply]
    have hmul : ∑ k : Fin (m + 2), F₀ i k * B k 0 = (F₀ *ᵥ WithLp.ofLp uAmb) i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbk : colVec B 0 k = uAmb k := by rw [hcol0]
      simp only [colVec_apply] at hbk
      rw [hbk]
    rw [hmul]
    have hpi : (WithLp.toLp 2 (F₀ *ᵥ WithLp.ofLp uAmb) : Ambient (m + 1)) i = p.vec i := by
      rw [hp_reconstruct]
    simpa using hpi
  · ext i
    rw [colVec_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h0 : ∑ x : Fin (m + 1), F₀ i x.castSucc * B x.castSucc (Fin.last (m + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [B, blockDiagOne]
    have hlast1 : B (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by simp [B, blockDiagOne]
    rw [h0, zero_add, hlast1, mul_one]
    have hli : colVec F₀ (Fin.last (m + 1)) i = c.val i := by rw [hF₀_last]
    simpa [colVec_apply] using hli

/-- Parametrization of a hyperplane $\mathbb{X}^{n-1}_{\mathbf{p}, \mathbf{c}} \subset
\mathbb{X}^n$ (`\label{eqn:X^{n-1}(p,c)}`, lines 338–360) using an adapted frame
$F = (\mathbf{p}, \mathbf{n}_1, \dots, \mathbf{n}_{n-1}, \mathbf{c})$ and the $(n-1)$-dim
standard parametrization $\Phi^{n-1}$:
$\mathbf{r}(\varphi_1, \dots, \varphi_{n-1}) = F [0; \Phi^{n-1}(\varphi)]^T$. -/
def hyperplaneParam (G : GeometryKind) {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (φ : Fin m → ℝ) : Ambient (m + 1) :=
  WithLp.toLp 2 (F *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m φ)))

theorem hyperplaneParam_def (G : GeometryKind) {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (φ : Fin m → ℝ) :
    hyperplaneParam G F φ = WithLp.toLp 2 (F *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m φ))) := by
  rfl

/-- Every point on `hyperplaneParam G F φ` lies in `modelSet G (m + 1)` and is orthogonal to
`colVec F 0` when `F` is $J_{m+2}$-orthonormal with last column in `modelSet G (m + 1)` and
$G \neq \mathrm{.euclidean}$. -/
theorem hyperplaneParam_mem_modelSet {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)) (φ : Fin m → ℝ) :
    hyperplaneParam G F φ ∈ modelSet G (m + 1) ∧
      ambientBilin G (m + 1) (hyperplaneParam G F φ) (colVec F 0) = 0 := by
  let v : Ambient (m + 1) := WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp (stdParam G m φ)))
  have hv_bilin : ambientBilin G (m + 1) v v = deltaSign G := by
    rw [ambientBilin_apply, Fin.sum_univ_succ]
    have h0 : v (Fin.castSucc 0) = 0 := by
      change (WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp (stdParam G m φ))) : Ambient (m + 1)) 0 = 0
      simp
    have hrest : ∑ i : Fin m, v i.succ.castSucc * v i.succ.castSucc +
        deltaSign G * (v (Fin.last (m + 1)) * v (Fin.last (m + 1))) =
        ambientBilin G m (stdParam G m φ) (stdParam G m φ) := by
      rw [ambientBilin_apply]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (congrArg (deltaSign G * ·) ?_)
      · have hv_i : v i.succ.castSucc = stdParam G m φ i.castSucc := by
          have hi : i.succ.castSucc = i.castSucc.succ := rfl
          change (Fin.cons (0 : ℝ) (WithLp.ofLp (stdParam G m φ)) :
            Fin (m + 2) → ℝ) i.succ.castSucc = stdParam G m φ i.castSucc
          rw [hi, Fin.cons_succ]
        rw [hv_i]
      · have hv_last : v (Fin.last (m + 1)) = stdParam G m φ (Fin.last m) := by
          have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := rfl
          change (Fin.cons (0 : ℝ) (WithLp.ofLp (stdParam G m φ)) :
            Fin (m + 2) → ℝ) (Fin.last (m + 1)) = stdParam G m φ (Fin.last m)
          rw [hlast_eq, Fin.cons_succ]
        rw [hv_last]
    have hstd : ambientBilin G m (stdParam G m φ) (stdParam G m φ) = deltaSign G := by
      have hm := stdParam_mem_modelSet G m φ
      cases G
      · exact False.elim (hG rfl)
      · exact (mem_modelSet_spherical.mp hm).trans deltaSign_spherical.symm
      · exact (mem_modelSet_hyperbolic.mp hm).1.trans deltaSign_hyperbolic.symm
    rw [h0, zero_mul, zero_add]
    exact hrest.trans hstd
  have hbilin : ambientBilin G (m + 1) (hyperplaneParam G F φ) (hyperplaneParam G F φ) =
      deltaSign G := by
    change ambientBilin G (m + 1) (WithLp.toLp 2 (F *ᵥ WithLp.ofLp v))
      (WithLp.toLp 2 (F *ᵥ WithLp.ofLp v)) = deltaSign G
    rw [ambientBilin_mulVec_of_isJOrthonormal hF v v, hv_bilin]
  have horth : ambientBilin G (m + 1) (hyperplaneParam G F φ) (colVec F 0) = 0 := by
    have hcol0 : colVec F 0 =
        WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))) := by
      ext i
      rw [colVec_apply, WithLp.ofLp_toLp]
      have hmv : F i 0 = (F *ᵥ Pi.single 0 (1 : ℝ)) i := by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      exact hmv
    change ambientBilin G (m + 1) (WithLp.toLp 2 (F *ᵥ WithLp.ofLp v)) (colVec F 0) = 0
    rw [hcol0, ambientBilin_mulVec_of_isJOrthonormal hF]
    rw [ambientBilin_apply]
    have hsum0 : ∑ i : Fin (m + 1), v i.castSucc *
        (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) : Ambient (m + 1)) i.castSucc = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp [v]
      · have hne : i.castSucc ≠ (0 : Fin (m + 2)) := fun hc ↦
          hi (Fin.ext (by simpa using congrArg Fin.val hc))
        simp [Pi.single_eq_of_ne hne]
    have hlast0 : (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) : Ambient (m + 1)) (Fin.last (m + 1)) = 0 :=
      by simp
    rw [hsum0, hlast0, mul_zero, mul_zero, add_zero]
  refine ⟨?_, horth⟩
  cases G
  · exact False.elim (hG rfl)
  · rw [mem_modelSet_spherical]; simpa [deltaSign_spherical] using hbilin
  · rw [mem_modelSet_hyperbolic]
    refine ⟨by simpa [deltaSign_hyperbolic] using hbilin, ?_⟩
    set r := hyperplaneParam .hyperbolic F φ
    set cvec := colVec F (Fin.last (m + 1))
    have hc_pos : 0 < cvec (Fin.last (m + 1)) := (mem_modelSet_hyperbolic.mp hlast).2
    have hrc : ambientBilin .hyperbolic (m + 1) r cvec < 0 := by
      have hcol_last : cvec =
          WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2
            (Pi.single (Fin.last (m + 1)) (1 : ℝ)))) := by
        ext i
        rw [colVec_apply, WithLp.ofLp_toLp]
        have hmv : F i (Fin.last (m + 1)) =
            (F *ᵥ Pi.single (Fin.last (m + 1)) (1 : ℝ)) i := by
          rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
        exact hmv
      change ambientBilin .hyperbolic (m + 1) (WithLp.toLp 2 (F *ᵥ WithLp.ofLp v)) cvec < 0
      rw [hcol_last, ambientBilin_mulVec_of_isJOrthonormal hF, ambientBilin_apply]
      have hsum0 : ∑ i : Fin (m + 1), v i.castSucc *
          (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ)) :
            Ambient (m + 1)) i.castSucc = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Fin.castSucc_ne_last i]
      have hsingle1 : (WithLp.toLp 2 (Pi.single (Fin.last (m + 1)) (1 : ℝ)) :
          Ambient (m + 1)) (Fin.last (m + 1)) = 1 := by simp
      have hv_last_pos : 0 < v (Fin.last (m + 1)) := by
        simpa [v, Fin.cons_succ] using
          (mem_modelSet_hyperbolic.mp (stdParam_mem_modelSet .hyperbolic m φ)).2
      rw [hsum0, zero_add, hsingle1, mul_one, deltaSign_hyperbolic]
      linarith
    have hcs : ambientBilin .hyperbolic (m + 1) r cvec =
        ⟪spatialCoords r, spatialCoords cvec⟫ - r (Fin.last (m + 1)) * cvec (Fin.last (m + 1)) := by
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply]
    have hnorm_c : ‖spatialCoords cvec‖ < cvec (Fin.last (m + 1)) := by
      have hc1 := (mem_modelSet_hyperbolic.mp hlast).1
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
        TauCeti.minkowskiNormSq_def] at hc1
      have hsq : ‖spatialCoords cvec‖ ^ 2 < cvec (Fin.last (m + 1)) ^ 2 := by linarith
      exact (sq_lt_sq₀ (norm_nonneg _) hc_pos.le).mp hsq
    have hnorm_r : ‖spatialCoords r‖ < |r (Fin.last (m + 1))| := by
      have hr1 := hbilin
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
        TauCeti.minkowskiNormSq_def, deltaSign_hyperbolic] at hr1
      have hsq : ‖spatialCoords r‖ ^ 2 < r (Fin.last (m + 1)) ^ 2 := by linarith
      exact (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by simpa [sq_abs] using hsq)
    by_contra hr_nonpos
    push Not at hr_nonpos
    have hinner_le : ⟪spatialCoords r, spatialCoords cvec⟫ ≤
        ‖spatialCoords r‖ * ‖spatialCoords cvec‖ := real_inner_le_norm _ _
    have hbound : ‖spatialCoords r‖ * ‖spatialCoords cvec‖ ≤
        (-r (Fin.last (m + 1))) * cvec (Fin.last (m + 1)) := by
      have habs : |r (Fin.last (m + 1))| = -r (Fin.last (m + 1)) := abs_of_nonpos hr_nonpos
      rw [habs] at hnorm_r
      exact (mul_lt_mul'' hnorm_r hnorm_c (norm_nonneg _) (norm_nonneg _)).le
    have hinner_neg : ⟪spatialCoords r, spatialCoords cvec⟫ ≥
        -(‖spatialCoords r‖ * ‖spatialCoords cvec‖) := by
      have h1 := abs_real_inner_le_norm (spatialCoords r) (spatialCoords cvec)
      linarith [(abs_le.mp h1).1]
    have hrc_nonneg : 0 ≤ ambientBilin .hyperbolic (m + 1) r cvec := by
      rw [hcs]
      linarith
    exact absurd hrc (not_lt.mpr hrc_nonneg)

/-- Hyperplane parametrization landing in `ModelSpace G (m + 1)`. -/
def hyperplaneParamModel {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)) (φ : Fin m → ℝ) :
    ModelSpace G (m + 1) :=
  ⟨hyperplaneParam G F φ, (hyperplaneParam_mem_modelSet hG hF hlast φ).1⟩

theorem hyperplaneParamModel_def {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)) (φ : Fin m → ℝ) :
    hyperplaneParamModel hG hF hlast φ =
      ⟨hyperplaneParam G F φ, (hyperplaneParam_mem_modelSet hG hF hlast φ).1⟩ := by rfl

@[simp, grind =] theorem val_hyperplaneParamModel {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)) (φ : Fin m → ℝ) :
    (hyperplaneParamModel hG hF hlast φ).val = hyperplaneParam G F φ := by rfl

/-- Every point parametrized by `hyperplaneParamModel` lies on the hyperplane `hyperplaneAt hG p`
whenever `colVec F 0 = p.vec`. -/
theorem hyperplaneParamModel_mem_hyperplaneAt {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {c : ModelSpace G (m + 1)} (p : PolarVector c)
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (h0 : colVec F 0 = p.vec) (hlast : colVec F (Fin.last (m + 1)) = c.val)
    (φ : Fin m → ℝ) :
    hyperplaneParamModel hG hF (hlast ▸ c.property) φ ∈ hyperplaneAt hG p := by
  rw [mem_hyperplaneAt hG, val_hyperplaneParamModel, ← h0]
  exact (hyperplaneParam_mem_modelSet hG hF (hlast ▸ c.property) φ).2

end Papers.arxiv_2412_03080
