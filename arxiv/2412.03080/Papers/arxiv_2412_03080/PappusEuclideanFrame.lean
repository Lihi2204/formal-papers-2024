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

public import Papers.arxiv_2412_03080.ManifoldMassCenter
public import Papers.arxiv_2412_03080.PappusNonEuclidean

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Euclidean Moving Basis, Frame ODE (Lemma 7), and Jacobian Factorization

Moving orthonormal bases $F_t = [\mathbf{n}(t), \mathbf{n}_1(t), \dots, \mathbf{n}_{m}(t),
\mathbb{E}_{m+2}]$ in $\mathbb{E}^{m+1} \subset \mathbb{R}^{m+2}$, adapted Euclidean leaf and
Pappus solid parametrizations, the skew-symmetric frame ODE $F_t' = F_t \Lambda_t$ (Lemma 7),
and Jacobian determinant factorization $\det(A^T A) = a_1^2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.eucLastBasis`, `Papers.arxiv_2412_03080.eucFrameSubConn`,
  `Papers.arxiv_2412_03080.eucNormalSpeed`, `Papers.arxiv_2412_03080.eucLeafCoordVec`,
  `Papers.arxiv_2412_03080.eucLeafAmbientParam`, `Papers.arxiv_2412_03080.eucLeafParam`,
  `Papers.arxiv_2412_03080.eucPappusAmbientParam`,
  `Papers.arxiv_2412_03080.eucPappusSolidParam`: canonical basis vector $\mathbb{E}_{m+2}$,
  Euclidean $m \times m$ sub-connection matrix, normal speed factor
  $\cos\theta_t + \sum_i \alpha_i x_i$, and leaf/solid parametrizations.
* `Papers.arxiv_2412_03080.eucFrameDeriv_eq_mul_frameConnMatrix`,
  `Papers.arxiv_2412_03080.eucFrameConnMatrix_block_eq`,
  `Papers.arxiv_2412_03080.jacobianMatrix_eucPappusAmbientParam_cons`,
  `Papers.arxiv_2412_03080.det_paramGramMatrix_eucBlock`,
  `Papers.arxiv_2412_03080.paramVolumeElem_eucPappusAmbientParam_cons`: Euclidean frame ODE
  block structure (Lemma 7) and Jacobian volume-element factorization.
* `Papers.arxiv_2412_03080.eucLeafAffineCLM`,
  `Papers.arxiv_2412_03080.eucLeafAffineCLM_injective`,
  `Papers.arxiv_2412_03080.eucLeafAmbientParam_eq_add_CLM`,
  `Papers.arxiv_2412_03080.paramVolumeElem_eucLeafAmbientParam`: affine leaf embedding,
  unit leaf volume element, and null-excised area-formula bridges.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  5.3 (`\label{eqn:E^{n-1}(t,r)}`, Lemma 7, lines 1966–2262).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Euclidean Moving Basis, Normal Speed, and Adapted Parametrizations -/

/-- Canonical last basis vector $\mathbb{E}_{m+2} = (0, \dots, 0, 1) \in \mathbb{R}^{m+2}$. -/
def eucLastBasis (m : ℕ) : Ambient (m + 1) := EuclideanSpace.single (Fin.last (m + 1)) 1
theorem eucLastBasis_def (m : ℕ) :
    eucLastBasis m = EuclideanSpace.single (Fin.last (m + 1)) 1 := by rfl
@[simp, grind =] theorem eucLastBasis_apply_castSucc (m : ℕ) (i : Fin (m + 1)) :
    eucLastBasis m i.castSucc = 0 := by simp [eucLastBasis_def, Fin.castSucc_ne_last i]
@[simp, grind =] theorem eucLastBasis_apply_last (m : ℕ) :
    eucLastBasis m (Fin.last (m + 1)) = 1 := by simp [eucLastBasis_def]
/-- Lower-middle $m \times m$ skew-symmetric submatrix $\lambda_t$ (indices `1 .. m`) of the
Euclidean frame connection matrix $\Lambda_t = F_t^T F_t'$. -/
def eucFrameSubConn {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ frameConnMatrix .euclidean F F' a.castSucc.succ b.castSucc.succ
theorem eucFrameSubConn_def {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    eucFrameSubConn F F' = Matrix.of fun a b ↦
      frameConnMatrix .euclidean F F' a.castSucc.succ b.castSucc.succ := by rfl
@[simp, grind =] theorem eucFrameSubConn_apply {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (a b : Fin m) : eucFrameSubConn F F' a b =
      frameConnMatrix .euclidean F F' a.castSucc.succ b.castSucc.succ := by rfl
/-- Euclidean normal speed factor $\cos\theta_t + \sum_{i < m} \alpha_i x_i =
\langle \mathbf{c}', \mathbf{n} \rangle + \sum_{i < m} \alpha_i x_i$ at `x : Fin m → ℝ`. -/
def eucNormalSpeed {m : ℕ} (c' : Ambient (m + 1))
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) : ℝ :=
  ⟪c', colVec F 0⟫ + ∑ i : Fin m, frameAlpha .euclidean F F' i * x i
theorem eucNormalSpeed_def {m : ℕ} (c' : Ambient (m + 1))
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) : eucNormalSpeed c' F F' x =
      ⟪c', colVec F 0⟫ + ∑ i : Fin m, frameAlpha .euclidean F F' i * x i := by rfl
/-- Coordinate column vector $[0, x_1, \dots, x_m, 0]^T \in \mathbb{R}^{m+2}$ for `x : Fin m
→ ℝ`. -/
def eucLeafCoordVec {m : ℕ} (x : Fin m → ℝ) : Fin (m + 2) → ℝ := Fin.cons 0 (Fin.snoc x 0)
theorem eucLeafCoordVec_def {m : ℕ} (x : Fin m → ℝ) :
    eucLeafCoordVec x = Fin.cons 0 (Fin.snoc x 0) := by rfl
@[simp, grind =] theorem eucLeafCoordVec_zero {m : ℕ} (x : Fin m → ℝ) :
    eucLeafCoordVec x 0 = 0 := by rfl
@[simp, grind =] theorem eucLeafCoordVec_castSucc_succ {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    eucLeafCoordVec x i.castSucc.succ = x i := by simp [eucLeafCoordVec_def]
@[simp, grind =] theorem eucLeafCoordVec_last {m : ℕ} (x : Fin m → ℝ) :
    eucLeafCoordVec x (Fin.last (m + 1)) = 0 := by
  rw [← Fin.succ_last, eucLeafCoordVec_def, Fin.cons_succ, Fin.snoc_last]
/-- Ambient Euclidean hyperplane parametrization
$\mathbf{r}(x) = \mathbf{c} + F [0, x_1, \dots, x_m, 0]^T \in \mathbb{R}^{m+2}$
(`\label{eqn:E^{n-1}(t,r)}`). -/
def eucLeafAmbientParam {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) : Ambient (m + 1) :=
  c.val + WithLp.toLp 2 (F *ᵥ eucLeafCoordVec x)
theorem eucLeafAmbientParam_def {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) :
    eucLeafAmbientParam c F x = c.val + WithLp.toLp 2 (F *ᵥ eucLeafCoordVec x) := by rfl
/-- If `F` is Euclidean-orthonormal with last column `eucLastBasis m`, then its last row is
`(0, ..., 0, 1)`. -/
theorem row_last_eq_of_isJOrthonormal_euclidean {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal .euclidean F)
    (hlast : colVec F (Fin.last (m + 1)) = eucLastBasis m) (j : Fin (m + 2)) :
    F (Fin.last (m + 1)) j = if j = Fin.last (m + 1) then 1 else 0 := by
  have hc := (isJOrthonormal_iff_cols .euclidean F).mp hF (Fin.last (m + 1)) j
  rw [hlast, ambientBilin_apply, deltaSign_euclidean, one_mul] at hc
  have h0 : ∑ i : Fin (m + 1), eucLastBasis m i.castSucc * colVec F j i.castSucc = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [eucLastBasis_apply_castSucc, zero_mul]
  rw [h0, zero_add, eucLastBasis_apply_last, one_mul, colVec_apply] at hc
  rw [hc]
  refine Fin.lastCases (by simp) (fun k ↦ ?_) j
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last k h)]
  exact gramMatrix_apply_of_ne .euclidean (Fin.castSucc_ne_last k).symm
/-- Every point on `eucLeafAmbientParam c F x` lies in `modelSet .euclidean (m + 1)` and
satisfies `⟪r - c.val, colVec F 0⟫ = 0` when `F` is orthonormal with last column
`eucLastBasis m`. -/
theorem eucLeafAmbientParam_mem_modelSet {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal .euclidean F)
    (hlast : colVec F (Fin.last (m + 1)) = eucLastBasis m) (x : Fin m → ℝ) :
    eucLeafAmbientParam c F x ∈ modelSet .euclidean (m + 1) ∧
      ⟪eucLeafAmbientParam c F x - c.val, colVec F 0⟫ = 0 := by
  have hrow := row_last_eq_of_isJOrthonormal_euclidean hF hlast
  have hlast_coord : (F *ᵥ eucLeafCoordVec x) (Fin.last (m + 1)) = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have h0 : ∑ i : Fin (m + 1), F (Fin.last (m + 1)) i.castSucc * eucLeafCoordVec x i.castSucc =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hrow i.castSucc, ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last i h),
        zero_mul]
    rw [h0, zero_add, eucLeafCoordVec_last, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [mem_modelSet_euclidean, eucLeafAmbientParam_def, PiLp.add_apply, c.last_val_euclidean,
      WithLp.ofLp_toLp, hlast_coord, add_zero]
  · rw [eucLeafAmbientParam_def, add_sub_cancel_left, ← ambientBilin_euclidean]
    have hcol0 : colVec F 0 =
        WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))) := by
      ext i
      rw [colVec_apply, WithLp.ofLp_toLp, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      rfl
    change ambientBilin .euclidean (m + 1) (WithLp.toLp 2 (F *ᵥ WithLp.ofLp (WithLp.toLp 2
      (eucLeafCoordVec x)))) (colVec F 0) = 0
    rw [hcol0, ambientBilin_mulVec_of_isJOrthonormal hF, ambientBilin_apply, Fin.sum_univ_succ]
    simp [eucLeafCoordVec_zero, Fin.succ_ne_zero]
/-- Totalized Euclidean leaf parametrization landing in `ModelSpace .euclidean (m + 1)`. -/
def eucLeafParam {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) : ModelSpace .euclidean (m + 1) :=
  by classical exact
    if h : IsJOrthonormal .euclidean F ∧ colVec F (Fin.last (m + 1)) = eucLastBasis m then
      ⟨eucLeafAmbientParam c F x, (eucLeafAmbientParam_mem_modelSet c h.1 h.2 x).1⟩
    else ModelSpace.basePoint .euclidean (m + 1)
theorem eucLeafParam_def {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) : eucLeafParam c F x = by
      classical exact
        if h : IsJOrthonormal .euclidean F ∧ colVec F (Fin.last (m + 1)) = eucLastBasis m then
          ⟨eucLeafAmbientParam c F x, (eucLeafAmbientParam_mem_modelSet c h.1 h.2 x).1⟩
        else ModelSpace.basePoint .euclidean (m + 1) := by rfl
@[simp, grind =] theorem val_eucLeafParam_of_isJOrthonormal {m : ℕ}
    (c : ModelSpace .euclidean (m + 1)) {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hF : IsJOrthonormal .euclidean F) (hlast : colVec F (Fin.last (m + 1)) = eucLastBasis m)
    (x : Fin m → ℝ) : (eucLeafParam c F x).val = eucLeafAmbientParam c F x := by
  classical simp [eucLeafParam_def, hF, hlast]
/-- Ambient Euclidean solid parametrization
$\mathbf{r}(t, x_1, \dots, x_m) = \mathbf{c}(t) + F_t [0, x_1, \dots, x_m, 0]^T$. -/
def eucPappusAmbientParam {m : ℕ} (c : ℝ → ModelSpace .euclidean (m + 1))
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) : Ambient (m + 1) :=
  eucLeafAmbientParam (c (u 0)) (F (u 0)) (fun i ↦ u i.succ)
theorem eucPappusAmbientParam_def {m : ℕ} (c : ℝ → ModelSpace .euclidean (m + 1))
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) :
    eucPappusAmbientParam c F u = eucLeafAmbientParam (c (u 0)) (F (u 0)) (fun i ↦ u i.succ) := by
  rfl
@[simp, grind =] theorem eucPappusAmbientParam_cons {m : ℕ}
    (c : ℝ → ModelSpace .euclidean (m + 1)) (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (t : ℝ) (x : Fin m → ℝ) :
    eucPappusAmbientParam c F (Fin.cons t x) = eucLeafAmbientParam (c t) (F t) x := by
  simp [eucPappusAmbientParam_def]
/-- Model-space Euclidean Pappus solid parametrization `(t, x) ↦ eucLeafParam (c t) (F t) x`. -/
def eucPappusSolidParam {m : ℕ} (c : ℝ → ModelSpace .euclidean (m + 1))
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) :
    ModelSpace .euclidean (m + 1) := eucLeafParam (c (u 0)) (F (u 0)) (fun i ↦ u i.succ)
theorem eucPappusSolidParam_def {m : ℕ} (c : ℝ → ModelSpace .euclidean (m + 1))
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) :
    eucPappusSolidParam c F u = eucLeafParam (c (u 0)) (F (u 0)) (fun i ↦ u i.succ) := by rfl
@[simp, grind =] theorem eucPappusSolidParam_cons {m : ℕ}
    (c : ℝ → ModelSpace .euclidean (m + 1)) (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (t : ℝ) (x : Fin m → ℝ) :
    eucPappusSolidParam c F (Fin.cons t x) = eucLeafParam (c t) (F t) x := by
  simp [eucPappusSolidParam_def]

/-! ### 2. Euclidean Frame ODE (Lemma 7) and Jacobian Volume-Element Factorization -/

/-- **Euclidean Lemma 7 (Differential equation)**: $F_t' = F_t \Lambda_t$ for any Euclidean
orthonormal matrix $F_t$. -/
theorem eucFrameDeriv_eq_mul_frameConnMatrix {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal .euclidean F) :
    F' = F * frameConnMatrix .euclidean F F' := by
  have h := frameDeriv_eq_mul_gramMatrix_mul_frameConnMatrix (F' := F') hF
  simpa [gramMatrix_eq_one_of_ne_hyperbolic (by decide : GeometryKind.euclidean ≠ .hyperbolic)]
    using h
/-- **Euclidean Lemma 7 (Vanishing last column and row of $\Lambda_t$)**: when the last column of
$F_t$ is constant $\mathbb{E}_{m+2}$ so $F'_{i, m+1} = 0$, the last column and last row of the
skew-symmetric connection matrix $\Lambda_t = F_t^T F_t'$ vanish identically. -/
theorem eucFrameConnMatrix_last_col_and_row_eq_zero {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix .euclidean F F')ᵀ = -frameConnMatrix .euclidean F F')
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) :
    (∀ i : Fin (m + 2), frameConnMatrix .euclidean F F' i (Fin.last (m + 1)) = 0) ∧
      (∀ j : Fin (m + 2), frameConnMatrix .euclidean F F' (Fin.last (m + 1)) j = 0) := by
  have hcol (i : Fin (m + 2)) : frameConnMatrix .euclidean F F' i (Fin.last (m + 1)) = 0 := by
    rw [frameConnMatrix_apply_eq_ambientBilin, hF'_last, map_zero, LinearMap.zero_apply]
  refine ⟨hcol, fun j ↦ ?_⟩
  have hj := congrFun (congrFun hskew j) (Fin.last (m + 1))
  rwa [Matrix.transpose_apply, Matrix.neg_apply, hcol j, neg_zero] at hj
/-- Skew-symmetry $(\lambda_t)^T = -\lambda_t$ of `eucFrameSubConn F F'`. -/
theorem transpose_eucFrameSubConn {m : ℕ} {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix .euclidean F F')ᵀ = -frameConnMatrix .euclidean F F') :
    (eucFrameSubConn F F')ᵀ = -eucFrameSubConn F F' := by
  ext a b; simpa [Matrix.transpose_apply, Matrix.neg_apply, eucFrameSubConn_apply] using
    congrFun (congrFun hskew a.castSucc.succ) b.castSucc.succ
/-- **Euclidean Lemma 7 (Block form of $\Lambda_t$)**: explicit block decomposition of
$\Lambda_t = F_t^T F_t'$ into $(0, \alpha_1, \dots, \alpha_m, 0)$ top row, $(-\alpha_i)$ first
column, skew-symmetric $m \times m$ block $\lambda_t$, and zero last row and last column. -/
theorem eucFrameConnMatrix_block_eq {m : ℕ} {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix .euclidean F F')ᵀ = -frameConnMatrix .euclidean F F')
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) :
    frameConnMatrix .euclidean F F' = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 0 (Fin.lastCases 0 (fun k ↦ frameAlpha .euclidean F F' k)) j)
        (fun a ↦ Fin.lastCases (Fin.cases 0 (fun _ ↦ (0 : ℝ)) j)
          (fun p ↦ Fin.cases (-frameAlpha .euclidean F F' p)
            (Fin.lastCases 0 (fun q ↦ eucFrameSubConn F F' p q)) j) a) i := by
  have ⟨hlast_col, hlast_row⟩ := eucFrameConnMatrix_last_col_and_row_eq_zero hskew hF'_last
  ext i j; refine Fin.cases ?_ (fun a ↦ ?_) i
  · refine Fin.cases (by simp [frameConnMatrix_diag_eq_zero hskew 0]) (fun b ↦ ?_) j
    simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Fin.lastCases (by rw [Fin.lastCases_last, Fin.succ_last]; exact hlast_col 0)
      (fun k ↦ by rw [Fin.lastCases_castSucc, frameAlpha_def]) b
  · refine Fin.lastCases ?_ (fun p ↦ ?_) a
    · simp only [Matrix.of_apply, Fin.cases_succ, Fin.lastCases_last]
      rw [Fin.succ_last, hlast_row j]; exact Fin.cases rfl (fun _ ↦ rfl) j
    · refine Fin.cases (by simp [frameConnMatrix_succ_zero hskew p]) (fun b ↦ ?_) j
      simp only [Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc]
      exact Fin.lastCases
        (by rw [Fin.lastCases_last, Fin.succ_last]; exact hlast_col p.castSucc.succ)
        (fun q ↦ by rw [Fin.lastCases_castSucc, eucFrameSubConn_apply]) b
/-- Differentiability of `eucPappusAmbientParam c F` at `Fin.cons t x`. -/
theorem differentiableAt_eucPappusAmbientParam {m : ℕ}
    {c : ℝ → ModelSpace .euclidean (m + 1)} {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ (fun s ↦ (c s).val) t)
    (hF : ∀ i k, DifferentiableAt ℝ (fun s ↦ F s i k) t) (x : Fin m → ℝ) :
    DifferentiableAt ℝ (eucPappusAmbientParam c F) (Fin.cons t x) := by
  let u₀ : Fin (m + 1) → ℝ := Fin.cons t x
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 2) ↦ ℝ)).symm
  have hproj0 : DifferentiableAt ℝ (fun u : Fin (m + 1) → ℝ ↦ u 0) u₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) 0).differentiableAt
  have hvec (k : Fin (m + 2)) : DifferentiableAt ℝ
      (fun u : Fin (m + 1) → ℝ ↦ eucLeafCoordVec (fun j ↦ u j.succ) k) u₀ :=
    Fin.cases (differentiableAt_const (0 : ℝ)) (Fin.lastCases (by
      rw [show (fun u : Fin (m + 1) → ℝ ↦ eucLeafCoordVec (fun j ↦ u j.succ)
        (Fin.last m).succ) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ eucLeafCoordVec_last _]
      exact differentiableAt_const (0 : ℝ)) fun a ↦ by
      rw [show (fun u : Fin (m + 1) → ℝ ↦ eucLeafCoordVec (fun j ↦ u j.succ) a.castSucc.succ) =
        fun u ↦ u a.succ by ext u; simp]
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m + 1) ↦ ℝ) a.succ).differentiableAt (x := u₀)) k
  rw [show eucPappusAmbientParam c F = fun u ↦ (c (u 0)).val +
      e (F (u 0) *ᵥ eucLeafCoordVec (fun j ↦ u j.succ)) by
    ext u i; simp [eucPappusAmbientParam_def, eucLeafAmbientParam_def, e]]
  refine (hc.comp u₀ hproj0 : DifferentiableAt ℝ ((fun s ↦ (c s).val) ∘ _) u₀).add
    (e.differentiableAt.comp u₀ (differentiableAt_pi.mpr fun i ↦ ?_))
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦
    (((hF i k).comp u₀ hproj0 : DifferentiableAt ℝ ((fun s ↦ F s i k) ∘ _) u₀)).fun_mul (hvec k)
/-- Matrix factorization $D\mathbf{r}(t, x) = F_t A$ in Subsection 5.3.3 (line 2226):
first column has top entry $\langle \mathbf{c}', \mathbf{n} \rangle + \sum_i \alpha_i x_i$,
middle entries $\beta_a + (\lambda_t x)_a$, and last entry $0$; columns $1 \dots m$ equal the
standard slice $[0, \delta_{a, j}, 0]^T$. -/
theorem jacobianMatrix_eucPappusAmbientParam_cons {m : ℕ}
    {c : ℝ → ModelSpace .euclidean (m + 1)} {c' : Ambient (m + 1)}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {t : ℝ} (hF_orth : IsJOrthonormal .euclidean (F t))
    (hlast : colVec (F t) (Fin.last (m + 1)) = eucLastBasis m)
    (hskew : (frameConnMatrix .euclidean (F t) F')ᵀ = -frameConnMatrix .euclidean (F t) F')
    (hc_deriv : HasDerivAt (fun s ↦ (c s).val) c' t)
    (hc'_tan : c' ∈ tangentSpaceAt (c t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) (x : Fin m → ℝ) :
    jacobianMatrix (eucPappusAmbientParam c F) (Fin.cons t x) =
      F t * Matrix.of fun r k ↦ Fin.cases
        (Fin.cases (eucNormalSpeed c' (F t) F' x)
          (Fin.lastCases (0 : ℝ) fun a ↦
            ⟪c', colVec (F t) a.castSucc.succ⟫ + (eucFrameSubConn (F t) F' *ᵥ x) a) r)
        (fun j ↦ Fin.cases 0
          (Fin.lastCases (0 : ℝ) fun a ↦ if a = j then (1 : ℝ) else 0) r) k := by
  have hd := differentiableAt_eucPappusAmbientParam hc_deriv.differentiableAt
    (fun i k ↦ (hF_deriv i k).differentiableAt) x
  have hF_inv : (F t)ᵀ * F t = 1 := by
    have h := (isJOrthonormal_def .euclidean (F t)).mp hF_orth
    simpa [gramMatrix_eq_one_of_ne_hyperbolic (by decide : GeometryKind.euclidean ≠ .hyperbolic)]
      using h
  have hc'_expand : c' = WithLp.toLp 2 (F t *ᵥ ((F t)ᵀ *ᵥ WithLp.ofLp c')) := by
    ext i; have hlhs : ((F t * (F t)ᵀ) *ᵥ WithLp.ofLp c') i = c' i := by
      rw [mul_eq_one_comm.mpr hF_inv, Matrix.one_mulVec]
    simpa [Matrix.mulVec_mulVec] using hlhs.symm
  have ⟨_, hlast_row⟩ := eucFrameConnMatrix_last_col_and_row_eq_zero hskew hF'_last
  ext i k; refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hcurve : (fun s : ℝ ↦
        eucPappusAmbientParam c F ((Fin.cons t x : Fin (m + 1) → ℝ) + s • Pi.single 0 1) i) =
        fun s ↦ (c (t + s)).val i + (F (t + s) *ᵥ eucLeafCoordVec x) i := by
      ext s; rw [show (Fin.cons t x : Fin (m + 1) → ℝ) + s • Pi.single (0 : Fin (m + 1)) (1 : ℝ) =
        Fin.cons (t + s) x by ext r; exact Fin.cases (by simp) (fun _ ↦ by simp) r,
        eucPappusAmbientParam_cons, eucLeafAmbientParam_def]; rfl
    have hc_coord : HasDerivAt (fun s : ℝ ↦ (c (t + s)).val i) (c' i) 0 := by
      have hc0 : HasDerivAt (fun s : ℝ ↦ (c s).val) c' (t + 0) := by simpa using hc_deriv
      have h1 : HasDerivAt (fun s : ℝ ↦ (c (t + s)).val) ((1 : ℝ) • c') 0 :=
        hc0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      rw [one_smul] at h1
      exact (EuclideanSpace.proj (𝕜 := ℝ) i : Ambient (m + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        0 h1
    have hFx_coord : HasDerivAt (fun s : ℝ ↦ (F (t + s) *ᵥ eucLeafCoordVec x) i)
        ((F' *ᵥ eucLeafCoordVec x) i) 0 := by
      simp only [Matrix.mulVec, dotProduct]
      have hterm (r : Fin (m + 2)) : HasDerivAt
          (fun s ↦ F (t + s) i r * eucLeafCoordVec x r) (F' i r * eucLeafCoordVec x r) 0 := by
        have hf0 : HasDerivAt ((fun s ↦ F s i r) ∘ fun s ↦ t + s) (F' i r * 1) 0 :=
          HasDerivAt.comp (0 : ℝ) (by simpa using hF_deriv i r)
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_add t)
        rw [mul_one] at hf0; exact hf0.mul_const _
      convert HasDerivAt.sum (u := Finset.univ) (fun r _ ↦ hterm r) using 1
      ext s; simp only [Finset.sum_apply]
    have hsum_d : HasDerivAt
        (fun s : ℝ ↦ (c (t + s)).val i + (F (t + s) *ᵥ eucLeafCoordVec x) i)
        (c' i + (F' *ᵥ eucLeafCoordVec x) i) 0 := hc_coord.add hFx_coord
    rw [(hasDerivAt_coord_jacobianMatrix hd i 0).unique (hcurve ▸ hsum_d)]
    have hc'i : c' i = ∑ r : Fin (m + 2), F t i r * ⟪c', colVec (F t) r⟫ := by
      conv_lhs => rw [hc'_expand]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (F t i r * ·) ?_
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun q _ ↦ by
        simp [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, colVec_apply]
    conv_lhs =>
      rw [hc'i, eucFrameDeriv_eq_mul_frameConnMatrix (F' := F') hF_orth,
        ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.cases_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← mul_add]; congr 1
    refine Fin.cases ?_ (fun a ↦ ?_) r
    · simp only [Fin.cases_zero, eucNormalSpeed_def, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ, eucLeafCoordVec_zero, mul_zero, zero_add, Fin.sum_univ_castSucc,
        Fin.succ_last, eucLeafCoordVec_last, mul_zero, add_zero]
      exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ by
        rw [eucLeafCoordVec_castSucc_succ, frameAlpha_def])
    · refine Fin.lastCases ?_ (fun p ↦ ?_) a
      · simp only [Fin.cases_succ, Fin.lastCases_last]; rw [Fin.succ_last]
        have hc'_last : ⟪c', colVec (F t) (Fin.last (m + 1))⟫ = 0 := by
          rw [hlast, PiLp.inner_apply, Finset.sum_eq_single (Fin.last (m + 1))
            (fun q _ hql ↦ by simp [eucLastBasis_def, hql])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp [eucLastBasis_apply_last, (mem_tangentSpaceAt_euclidean (c t) c').mp hc'_tan]
        have hrow_sum : (frameConnMatrix .euclidean (F t) F' *ᵥ eucLeafCoordVec x)
            (Fin.last (m + 1)) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun s _ ↦ by rw [hlast_row s, zero_mul]
        rw [hc'_last, hrow_sum, add_zero]
      · simp only [Fin.cases_succ, Fin.lastCases_castSucc]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, eucLeafCoordVec_zero, mul_zero,
          zero_add, Fin.sum_univ_castSucc, Fin.succ_last, eucLeafCoordVec_last, mul_zero,
          add_zero, Matrix.mulVec, dotProduct]
        exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by
          rw [eucLeafCoordVec_castSucc_succ, eucFrameSubConn_apply])
  · have harg (s : ℝ) : (Fin.cons t x : Fin (m + 1) → ℝ) +
        s • Pi.single (M := fun _ ↦ ℝ) j.succ 1 =
        Fin.cons t (x + s • Pi.single (M := fun _ ↦ ℝ) j 1) := by
      ext r; exact Fin.cases (by simp) (fun _ ↦ by simp [Pi.single_apply, Fin.succ_inj]) r
    have hcurve : (fun s : ℝ ↦ eucPappusAmbientParam c F
          ((Fin.cons t x : Fin (m + 1) → ℝ) + s • Pi.single (M := fun _ ↦ ℝ) j.succ 1) i) =
        fun s ↦ (c t).val i +
          ∑ q : Fin m, F t i q.castSucc.succ * (x q + s * Pi.single (M := fun _ ↦ ℝ) j 1 q) := by
      ext s; rw [harg s, eucPappusAmbientParam_cons, eucLeafAmbientParam_def]
      change (c t).val i + (F t *ᵥ eucLeafCoordVec (x + s • Pi.single j (1 : ℝ))) i = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, eucLeafCoordVec_zero, mul_zero, zero_add,
        Fin.sum_univ_castSucc, Fin.succ_last, eucLeafCoordVec_last, mul_zero, add_zero]
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [eucLeafCoordVec_castSucc_succ]; rfl
    have hderiv_j : HasDerivAt (fun s : ℝ ↦ (c t).val i +
        ∑ q : Fin m, F t i q.castSucc.succ * (x q + s * Pi.single (M := fun _ ↦ ℝ) j 1 q))
        (F t i j.castSucc.succ) 0 := by
      have hterm (q : Fin m) : HasDerivAt
          (fun s ↦ F t i q.castSucc.succ * (x q + s * Pi.single (M := fun _ ↦ ℝ) j 1 q))
          (F t i q.castSucc.succ * Pi.single (M := fun _ ↦ ℝ) j 1 q) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x q + s * Pi.single (M := fun _ ↦ ℝ) j 1 q)
            (Pi.single (M := fun _ ↦ ℝ) j 1 q) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
            (Pi.single (M := fun _ ↦ ℝ) j 1 q)).const_add (x q)
        exact hlin.const_mul _
      have hsum := HasDerivAt.sum (u := Finset.univ) (fun q _ ↦ hterm q)
      rw [show (∑ q : Fin m, F t i q.castSucc.succ * Pi.single (M := fun _ ↦ ℝ) j 1 q) =
          F t i j.castSucc.succ by
        rw [Finset.sum_eq_single j (fun q _ hqj ↦ by simp [Pi.single_eq_of_ne hqj])
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp] at hsum
      convert hsum.const_add ((c t).val i) using 1; ext s; simp only [Finset.sum_apply]
    rw [(hasDerivAt_coord_jacobianMatrix hd i j.succ).unique (hcurve ▸ hderiv_j)]
    rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc.succ (fun r _ hrj ↦ by
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp
        · rcases Fin.eq_castSucc_or_eq_last r' with ⟨a, rfl⟩ | rfl
          · simp [show a ≠ j from fun h ↦ hrj (by rw [h])]
          · refine mul_eq_zero.mpr (Or.inr ?_)
            simp only [Matrix.of_apply, Fin.cases_succ, Fin.lastCases_last])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc, ↓reduceIte, mul_one]
private lemma det_lower_elem_col_op_euc {m : ℕ} (a : Fin m → ℝ) :
    (Matrix.of (fun k l : Fin (m + 1) ↦ Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
      (fun j ↦ Fin.cases (a j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1 := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
      (fun j ↦ Fin.cases (a j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k
  change E.det = 1; rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : E.submatrix Fin.succ Fin.succ = 1 := by ext i j; simp [E, Matrix.one_apply]
  simp [show E 0 0 = 1 from rfl, show ∀ j : Fin m, E 0 j.succ = 0 from fun _ ↦ rfl, hsub]
/-- Explicit determinant identity $\det(A^T A) = a_1^2$ from Subsection 5.3.3 (line 2234) for
an $(m + 2) \times (m + 1)$ matrix $A$ with first column $(a_1, b_1, \dots, b_m, 0)^T$ and
remaining columns $[0, \delta_{a, j}, 0]^T$. -/
theorem det_paramGramMatrix_eucBlock {m : ℕ} (a1 : ℝ) (b : Fin m → ℝ) :
    (paramGramMatrix .euclidean (Matrix.of (fun r k ↦ Fin.cases
      (Fin.cases a1 (Fin.lastCases (0 : ℝ) b) r)
      (fun j ↦ Fin.cases 0 (Fin.lastCases (0 : ℝ) fun a ↦ if a = j then (1 : ℝ) else 0) r) k) :
      Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ)).det = a1 ^ 2 := by
  let A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := Matrix.of fun r k ↦ Fin.cases
    (Fin.cases a1 (Fin.lastCases (0 : ℝ) b) r)
    (fun j ↦ Fin.cases 0 (Fin.lastCases (0 : ℝ) fun a ↦ if a = j then (1 : ℝ) else 0) r) k
  let A0 : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := Matrix.of fun r k ↦ Fin.cases
    (Fin.cases a1 (0 : Fin (m + 1) → ℝ) r)
    (fun j ↦ Fin.cases 0 (Fin.lastCases (0 : ℝ) fun a ↦ if a = j then (1 : ℝ) else 0) r) k
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
      (fun j ↦ Fin.cases (b j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k
  have hlc (x : ℝ) (f : Fin (m + 1) → ℝ) : Fin.cases x f (Fin.last (m + 1)) = f (Fin.last m) := by
    rw [← Fin.succ_last, Fin.cases_succ]
  have hAE : A = A0 * E := by
    ext r k; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> refine Fin.cases ?_ (Fin.lastCases ?_ fun a ↦ ?_) r
    · simp [A, A0, E]
    · simp [A, A0, E, hlc]
    · simp only [A, A0, E, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Fin.lastCases_castSucc, Pi.zero_apply, mul_one, zero_add]
      rw [Finset.sum_eq_single a (fun q _ hqa ↦ by simp [hqa.symm]) (by simp)]; simp
    · simp [A, A0, E]
    · simp [A, A0, E, hlc]
    · simp only [A, A0, E, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single j (fun q _ hqj ↦ by simp [hqj]) (by simp)]; simp
  have hgram_AE : paramGramMatrix .euclidean A = Eᵀ * paramGramMatrix .euclidean A0 * E := by
    rw [hAE, paramGramMatrix_def, paramGramMatrix_def, Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  have hA0_col0 (r : Fin (m + 2)) : A0 r 0 = if r = 0 then a1 else 0 :=
    Fin.cases (by simp [A0]) (Fin.lastCases (by simp [A0, hlc]) fun a ↦ by simp [A0]) r
  have hA0_colj (j : Fin m) (r : Fin (m + 2)) :
      A0 r j.succ = if r = j.castSucc.succ then 1 else 0 :=
    Fin.cases (by simp [A0, (Fin.succ_ne_zero j.castSucc).symm])
      (Fin.lastCases (by simp [A0, hlc, show Fin.last (m + 1) ≠ j.castSucc.succ from fun h ↦
        Fin.castSucc_ne_last j (Fin.succ_inj.mp (Fin.succ_last m ▸ h)).symm])
        fun a ↦ by simp [A0, Fin.succ_inj, Fin.castSucc_inj, eq_comm]) r
  have hgram_A0 : paramGramMatrix .euclidean A0 =
      Matrix.diagonal (Fin.cons (a1 ^ 2) (fun _ : Fin m ↦ (1 : ℝ))) := by
    ext k l; rw [paramGramMatrix_apply, ambientBilin_apply, deltaSign_euclidean, one_mul]
    simp only [jacobianCol_apply]
    rw [← Fin.sum_univ_castSucc (fun r ↦ A0 r k * A0 r l)]
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l
    · simp [hA0_col0, sq]
    · simp only [hA0_col0, hA0_colj j, Matrix.diagonal_apply, (Fin.succ_ne_zero j).symm,
        ↓reduceIte]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [(Fin.succ_ne_zero j.castSucc).symm]
        · simp [hr0]
    · simp only [hA0_col0, hA0_colj i, Matrix.diagonal_apply, Fin.succ_ne_zero, ↓reduceIte]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [(Fin.succ_ne_zero i.castSucc).symm]
        · simp [hr0]
    · simp only [hA0_colj, Matrix.diagonal_apply, Fin.succ_inj, Fin.cons_succ]
      rw [Finset.sum_eq_single i.castSucc.succ (fun r _ hri ↦ by simp [hri])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hne : i.castSucc.succ ≠ j.castSucc.succ :=
          fun h ↦ hij (Fin.castSucc_inj.mp (Fin.succ_inj.mp h))
        simp [hij, hne]
  rw [show (paramGramMatrix .euclidean A).det = (Eᵀ * paramGramMatrix .euclidean A0 * E).det from
    congrArg Matrix.det hgram_AE, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_lower_elem_col_op_euc b, one_mul, mul_one, hgram_A0, Matrix.det_diagonal,
    Fin.prod_univ_succ]; simp
/-- Gram determinant identity $\det((D\mathbf{r})^T D\mathbf{r}) =
(\cos\theta_t + \sum_i \alpha_i x_i)^2$ for `eucPappusAmbientParam`. -/
theorem det_paramGramMatrix_eucPappusAmbientParam_cons {m : ℕ}
    {c : ℝ → ModelSpace .euclidean (m + 1)} {c' : Ambient (m + 1)}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {t : ℝ} (hF_orth : IsJOrthonormal .euclidean (F t))
    (hlast : colVec (F t) (Fin.last (m + 1)) = eucLastBasis m)
    (hskew : (frameConnMatrix .euclidean (F t) F')ᵀ = -frameConnMatrix .euclidean (F t) F')
    (hc_deriv : HasDerivAt (fun s ↦ (c s).val) c' t)
    (hc'_tan : c' ∈ tangentSpaceAt (c t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) (x : Fin m → ℝ) :
    (paramGramMatrix .euclidean
      (jacobianMatrix (eucPappusAmbientParam c F) (Fin.cons t x))).det =
      eucNormalSpeed c' (F t) F' x ^ 2 := by
  rw [jacobianMatrix_eucPappusAmbientParam_cons hF_orth hlast hskew hc_deriv hc'_tan hF_deriv
    hF'_last x, paramGramMatrix_mul_of_isJOrthonormal hF_orth]
  exact det_paramGramMatrix_eucBlock _ _
/-- **Euclidean volume-element factorization**:
$\mathrm{d}V_{m+1}(\mathbf{r}(t, x)) = |\cos\theta_t + \sum_{i < m} \alpha_i x_i|$. -/
theorem paramVolumeElem_eucPappusAmbientParam_cons {m : ℕ}
    {c : ℝ → ModelSpace .euclidean (m + 1)} {c' : Ambient (m + 1)}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {t : ℝ} (hF_orth : IsJOrthonormal .euclidean (F t))
    (hlast : colVec (F t) (Fin.last (m + 1)) = eucLastBasis m)
    (hskew : (frameConnMatrix .euclidean (F t) F')ᵀ = -frameConnMatrix .euclidean (F t) F')
    (hc_deriv : HasDerivAt (fun s ↦ (c s).val) c' t)
    (hc'_tan : c' ∈ tangentSpaceAt (c t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) (x : Fin m → ℝ) :
    paramVolumeElem .euclidean (jacobianMatrix (eucPappusAmbientParam c F) (Fin.cons t x)) =
      |eucNormalSpeed c' (F t) F' x| := by
  rw [paramVolumeElem_def, det_paramGramMatrix_eucPappusAmbientParam_cons hF_orth hlast hskew
    hc_deriv hc'_tan hF_deriv hF'_last x, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
/-- Linear independence of the columns of `jacobianMatrix r u` is equivalent to injectivity of
`fderiv ℝ r u`. -/
theorem linearIndependent_jacobianCol_iff_injective_fderiv_euc {n k : ℕ}
    {r : (Fin k → ℝ) → Ambient n} {u : Fin k → ℝ} :
    LinearIndependent ℝ (jacobianCol (jacobianMatrix r u)) ↔ Injective (fderiv ℝ r u) := by
  rw [Fintype.linearIndependent_iff]
  have hsum_eq (x : Fin k → ℝ) :
      fderiv ℝ r u x = ∑ j : Fin k, x j • jacobianCol (jacobianMatrix r u) j := by
    conv_lhs => rw [show x = ∑ j : Fin k, x j • Pi.single j (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, jacobianCol_jacobianMatrix_eq_fderiv_single]
  refine ⟨fun hli x y hxy ↦ ?_, fun hinj c hc j ↦ ?_⟩
  · ext j
    exact sub_eq_zero.mp (hli (x - y) (by rw [← hsum_eq, map_sub, sub_eq_zero]; exact hxy) j)
  · exact congrFun (hinj (show fderiv ℝ r u c = fderiv ℝ r u 0 by rw [hsum_eq c, hc, map_zero])) j
/-- Two ambient maps that agree on a neighborhood of `u` have equal Jacobian matrices at `u`. -/
theorem jacobianMatrix_eq_of_eventuallyEq_euc {n k : ℕ} {f g : (Fin k → ℝ) → Ambient n}
    {u : Fin k → ℝ} (h : f =ᶠ[𝓝 u] g) : jacobianMatrix f u = jacobianMatrix g u := by
  ext i j; rw [← jacobianCol_apply (jacobianMatrix _ _) j i,
    ← jacobianCol_apply (jacobianMatrix _ _) j i, jacobianCol_jacobianMatrix_eq_fderiv_single,
    jacobianCol_jacobianMatrix_eq_fderiv_single, h.fderiv_eq]
/-- Regularity characterization for `eucPappusAmbientParam` at `Fin.cons t x`. -/
theorem injective_fderiv_eucPappusAmbientParam_cons_iff {m : ℕ}
    {c : ℝ → ModelSpace .euclidean (m + 1)} {c' : Ambient (m + 1)}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {I : Set ℝ} {t : ℝ} (hI : I ∈ 𝓝 t) (hF_orth : ∀ s ∈ I, IsJOrthonormal .euclidean (F s))
    (hlast : ∀ s ∈ I, colVec (F s) (Fin.last (m + 1)) = eucLastBasis m)
    (hc_deriv : HasDerivAt (fun s ↦ (c s).val) c' t)
    (hc'_tan : c' ∈ tangentSpaceAt (c t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hF'_last : colVec F' (Fin.last (m + 1)) = 0) (x : Fin m → ℝ) :
    Injective (fderiv ℝ (eucPappusAmbientParam c F) (Fin.cons t x)) ↔
      eucNormalSpeed c' (F t) F' x ≠ 0 := by
  have ht : t ∈ I := mem_of_mem_nhds hI
  have hskew : (frameConnMatrix .euclidean (F t) F')ᵀ = -frameConnMatrix .euclidean (F t) F' := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI
    exact transpose_frameConnMatrix (mem_ball_self hε)
      (isOpen_ball.uniqueDiffWithinAt (mem_ball_self hε))
      (fun s hs ↦ hF_orth s (hball hs)) (fun i k ↦ (hF_deriv i k).hasDerivWithinAt)
  have hev : (fun v : Fin (m + 1) → ℝ ↦ (eucPappusSolidParam c F v).val) =ᶠ[𝓝 (Fin.cons t x)]
      eucPappusAmbientParam c F := by
    filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (by simpa using hI)]
      with v hv
    rw [eucPappusSolidParam_def, val_eucLeafParam_of_isJOrthonormal (c (v 0)) (hF_orth _ hv)
      (hlast _ hv), eucPappusAmbientParam_def]
  have hd_mod := hev.differentiableAt_iff.mpr
    (differentiableAt_eucPappusAmbientParam hc_deriv.differentiableAt
      (fun i k ↦ (hF_deriv i k).differentiableAt) x)
  have htan (j : Fin (m + 1)) : jacobianCol (jacobianMatrix (eucPappusAmbientParam c F)
      (Fin.cons t x)) j ∈ tangentSpaceAt (eucPappusSolidParam c F (Fin.cons t x)) := by
    rw [← jacobianMatrix_eq_of_eventuallyEq_euc hev]
    exact jacobianCol_mem_tangentSpaceAt hd_mod j
  have hnonneg := det_paramGramMatrix_nonneg htan
  rw [← linearIndependent_jacobianCol_iff_injective_fderiv_euc,
    show jacobianCol (jacobianMatrix (eucPappusAmbientParam c F) (Fin.cons t x)) =
      fun j ↦ WithLp.toLp 2 (fun i ↦
        jacobianMatrix (eucPappusAmbientParam c F) (Fin.cons t x) i j) from
      funext (jacobianCol_def _),
    ← det_paramGramMatrix_pos_iff_linearIndependent htan, lt_iff_le_and_ne, ne_comm,
    and_iff_right hnonneg,
    show (paramGramMatrix .euclidean (jacobianMatrix (eucPappusAmbientParam c F)
        (Fin.cons t x))).det ≠ 0 ↔
      paramVolumeElem .euclidean (jacobianMatrix (eucPappusAmbientParam c F)
        (Fin.cons t x)) ≠ 0 by
      rw [paramVolumeElem_eq_sqrt_det htan, Real.sqrt_ne_zero hnonneg],
    paramVolumeElem_eucPappusAmbientParam_cons (hF_orth t ht) (hlast t ht) hskew hc_deriv
      hc'_tan hF_deriv hF'_last x, abs_ne_zero]
/-- Constant sign of `eucNormalSpeed c' F F'` on any preconnected set `S` where it is nonzero. -/
theorem eucNormalSpeed_sign_of_isPreconnected {m : ℕ} (c' : Ambient (m + 1))
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) {S : Set (Fin m → ℝ)}
    (hS : IsPreconnected S) (hne : ∀ x ∈ S, eucNormalSpeed c' F F' x ≠ 0) :
    (∀ x ∈ S, 0 ≤ eucNormalSpeed c' F F' x) ∨ (∀ x ∈ S, eucNormalSpeed c' F F' x ≤ 0) := by
  by_contra h; push Not at h; obtain ⟨⟨x₁, hx₁, hneg⟩, ⟨x₂, hx₂, hpos⟩⟩ := h
  have hcont : Continuous (fun x ↦ eucNormalSpeed c' F F' x) := by
    simp only [eucNormalSpeed_def]
    have hsum_cont (s : Finset (Fin m)) :
        Continuous (fun x : Fin m → ℝ ↦ ∑ i ∈ s, frameAlpha .euclidean F F' i * x i) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (continuous_const.mul (continuous_apply i)).add ih
    exact continuous_const.add (hsum_cont Finset.univ)
  obtain ⟨x₀, hx₀, h0⟩ := hS.intermediate_value hx₁ hx₂ hcont.continuousOn ⟨hneg.le, hpos.le⟩
  exact hne x₀ hx₀ h0
/-- Almost-everywhere set equality `D =ᵐ[μ] D \ Z` when `μ (D ∩ Z) = 0`. -/
theorem ae_eq_sdiff_of_inter_null_euc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D Z : Set α} (h : μ (D ∩ Z) = 0) : D =ᵐ[μ] D \ Z := by
  conv_lhs => rw [(Set.sdiff_union_inter D Z).symm]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr h)
/-- Euclidean Hausdorff-measure change-of-variables integrability equivalence modulo a null
singular set `Z`. -/
theorem integrableOn_image_modelSpace_iff_of_null_euc {n k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D Z : Set (Fin k → ℝ)}
    (hD : MeasurableSet D) (hZ : MeasurableSet Z) {r : (Fin k → ℝ) → ModelSpace .euclidean n}
    (hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u)) (hinj : InjOn r (D \ Z))
    (hZ_vol : volume (D ∩ Z) = 0) (hZ_img : μHE[k] (r '' (D ∩ Z)) = 0)
    (g : ModelSpace .euclidean n → E) :
    IntegrableOn g (r '' D) μHE[k] ↔ IntegrableOn
      (fun u ↦ paramVolumeElem .euclidean
        (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u)) D := by
  have himg_ae : (r '' D : Set (ModelSpace .euclidean n)) =ᵐ[μHE[k]] r '' (D \ Z) := by
    conv_lhs => rw [(Set.sdiff_union_inter D Z).symm, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_img)
  rw [integrableOn_congr_set_ae himg_ae,
    integrableOn_congr_set_ae (ae_eq_sdiff_of_inter_null_euc hZ_vol)]
  exact integrableOn_image_modelSpace_iff .euclidean (hD.diff hZ) hd hinj_d hinj g
/-- Linear part $x \mapsto F [0, x_1, \dots, x_m, 0]^T$ of the Euclidean leaf parametrization as a
continuous linear map. -/
def eucLeafAffineCLM {m : ℕ} (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (Fin m → ℝ) →L[ℝ] Ambient (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (F *ᵥ eucLeafCoordVec x)
      map_add' := fun x y ↦ by
        ext i; change (F *ᵥ eucLeafCoordVec (x + y)) i = _
        have hlin : eucLeafCoordVec (x + y) = eucLeafCoordVec x + eucLeafCoordVec y := by
          ext k; refine Fin.cases (by simp) (Fin.lastCases ?_ fun a ↦ by simp) k
          rw [Fin.succ_last, eucLeafCoordVec_last]; simp
        rw [hlin, Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        ext i; change (F *ᵥ eucLeafCoordVec (r • x)) i = _
        have hlin : eucLeafCoordVec (r • x) = r • eucLeafCoordVec x := by
          ext k; refine Fin.cases (by simp) (Fin.lastCases ?_ fun a ↦ by simp) k
          rw [Fin.succ_last, eucLeafCoordVec_last]; simp
        rw [hlin, Matrix.mulVec_smul]; rfl }
@[simp, grind =] theorem eucLeafAffineCLM_apply {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) :
    eucLeafAffineCLM F x = WithLp.toLp 2 (F *ᵥ eucLeafCoordVec x) := by rfl
/-- Injectivity of `eucLeafAffineCLM F` whenever `F` is Euclidean orthonormal. -/
theorem eucLeafAffineCLM_injective {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal .euclidean F) :
    Injective (eucLeafAffineCLM F) := by
  have hinv : Fᵀ * F = 1 := by
    have h := (isJOrthonormal_def .euclidean F).mp hF
    simpa [gramMatrix_eq_one_of_ne_hyperbolic (by decide : GeometryKind.euclidean ≠ .hyperbolic)]
      using h
  intro x y hxy
  have hmul := congrArg (Fᵀ *ᵥ ·) (congrArg WithLp.ofLp hxy)
  simp only [eucLeafAffineCLM_apply, WithLp.ofLp_toLp] at hmul
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
    Matrix.one_mulVec] at hmul
  ext a; simpa [eucLeafCoordVec_castSucc_succ] using congrFun hmul a.castSucc.succ
/-- Affine decomposition `eucLeafAmbientParam c F x = c.val + eucLeafAffineCLM F x`. -/
theorem eucLeafAmbientParam_eq_add_CLM {m : ℕ} (c : ModelSpace .euclidean (m + 1))
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x : Fin m → ℝ) :
    eucLeafAmbientParam c F x = c.val + eucLeafAffineCLM F x := by rfl
/-- Unit Euclidean leaf volume element $\mathrm{d}V_m = 1$ for `eucLeafAmbientParam`. -/
theorem paramVolumeElem_eucLeafAmbientParam {m : ℕ}
    (c : ModelSpace .euclidean (m + 1)) {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hF : IsJOrthonormal .euclidean F) (x : Fin m → ℝ) :
    paramVolumeElem .euclidean (jacobianMatrix (eucLeafAmbientParam c F) x) = 1 := by
  have hd : DifferentiableAt ℝ (eucLeafAmbientParam c F) x := by
    rw [show eucLeafAmbientParam c F = fun v ↦ c.val + eucLeafAffineCLM F v from
      funext (eucLeafAmbientParam_eq_add_CLM c F)]
    exact (differentiableAt_const _).add (eucLeafAffineCLM F).differentiableAt
  have hentry (i : Fin (m + 2)) (j : Fin m) :
      jacobianMatrix (eucLeafAmbientParam c F) x i j = F i j.castSucc.succ := by
    refine (hasDerivAt_coord_jacobianMatrix hd i j).unique ?_
    have hcurve : (fun s : ℝ ↦ eucLeafAmbientParam c F (x + s • Pi.single j 1) i) =
        fun s ↦ (c.val i + (F *ᵥ eucLeafCoordVec x) i) + s * F i j.castSucc.succ := by
      ext s; rw [eucLeafAmbientParam_def]
      have hcoord : eucLeafCoordVec (x + s • Pi.single (M := fun _ ↦ ℝ) j 1) =
          eucLeafCoordVec x + s • Pi.single j.castSucc.succ 1 := by
        ext r; refine Fin.cases (by simp) (Fin.lastCases ?_ fun a ↦ ?_) r
        · rw [Fin.succ_last, eucLeafCoordVec_last]; simp [eucLeafCoordVec_last]
        · simp [Pi.single_apply, Fin.succ_inj, Fin.castSucc_inj]
      change c.val i + (F *ᵥ eucLeafCoordVec (x + s • Pi.single j (1 : ℝ))) i = _
      rw [hcoord, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Matrix.mulVec_single, MulOpposite.op_one, one_smul, smul_eq_mul]
      change c.val i + ((F *ᵥ eucLeafCoordVec x) i + s * F i j.castSucc.succ) = _; ring
    rw [hcurve]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F i j.castSucc.succ)).const_add
      (c.val i + (F *ᵥ eucLeafCoordVec x) i)
  have hgram : paramGramMatrix .euclidean (jacobianMatrix (eucLeafAmbientParam c F) x) = 1 := by
    ext a b; rw [paramGramMatrix_apply, ambientBilin_apply, deltaSign_euclidean, one_mul]
    simp only [jacobianCol_apply, hentry]
    have hcol := (isJOrthonormal_iff_cols .euclidean F).mp hF a.castSucc.succ b.castSucc.succ
    rw [ambientBilin_apply, deltaSign_euclidean, one_mul] at hcol
    simp only [colVec_apply] at hcol
    change (∑ i : Fin (m + 1), F i.castSucc a.castSucc.succ * F i.castSucc b.castSucc.succ) +
        F (Fin.last (m + 1)) a.castSucc.succ * F (Fin.last (m + 1)) b.castSucc.succ =
        (1 : Matrix (Fin m) (Fin m) ℝ) a b
    rw [hcol]; by_cases hab : a = b
    · subst hab
      rw [show a.castSucc.succ = a.succ.castSucc from rfl, gramMatrix_apply_castSucc_castSucc,
        Matrix.one_apply_eq]
    · simp [hab]
  rw [paramVolumeElem_def, hgram, Matrix.det_one, abs_one, Real.sqrt_one]

end Papers.arxiv_2412_03080
