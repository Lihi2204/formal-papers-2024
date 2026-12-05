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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_03080.SubmanifoldVolume

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Non-Euclidean Moving Basis, Jacobian Factorization, and Pappus' Centroid Theorem

Moving $J_{n+1}$-orthonormal frames $F_t = [\mathbf{p}(t), \mathbf{n}_1(t), \dots, \mathbf{c}(t)]$
in $\mathbb{S}^n$ and $\mathbb{H}^n$, the skew-symmetric frame ODE $F_t' = F_t J_{n+1} \Lambda_t$,
leaf coordinate-integral identities, Jacobian volume-element factorization, and the non-Euclidean
Pappus' centroid theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.frameConnMatrix`, `Papers.arxiv_2412_03080.frameAlpha`,
  `Papers.arxiv_2412_03080.frameSubConn`, `Papers.arxiv_2412_03080.frameNormalSpeed`,
  `Papers.arxiv_2412_03080.pappusLeafParam`, `Papers.arxiv_2412_03080.pappusAmbientParam`,
  `Papers.arxiv_2412_03080.pappusSolidParam`: frame connection matrix, normal speed, and leaf /
  solid parametrizations.
* `Papers.arxiv_2412_03080.transpose_frameConnMatrix`,
  `Papers.arxiv_2412_03080.frameDeriv_eq_mul_gramMatrix_mul_frameConnMatrix`,
  `Papers.arxiv_2412_03080.paramVolumeElem_pappusAmbientParam_cons`: frame ODE and volume-element
  factorization.
* `Papers.arxiv_2412_03080.NonEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.NonEuclideanPappusSolid.leaf_integral_stdParam_castSucc_eq_zero`,
  `Papers.arxiv_2412_03080.NonEuclideanPappusSolid.leaf_integral_stdParam_last_eq_centeredMass`,
  `Papers.arxiv_2412_03080.NonEuclideanPappusSolid.totalMass_solid_eq_intervalIntegral`,
  `Papers.arxiv_2412_03080.NonEuclideanPappusSolid.totalMass_solid_eq_curveTotalMass`:
  non-Euclidean Pappus solid, leaf coordinate integrals, and Pappus' centroid theorem.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsections
  5.1–5.2.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Moving Frame Connection Matrix, Normal Speed, and Adapted Parametrizations -/

/-- The $(m + 2) \times (m + 2)$ frame connection matrix $\Lambda_t = F_t^T J_{m+2} F_t'$. -/
def frameConnMatrix (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Fᵀ * gramMatrix G (m + 1) * F'
theorem frameConnMatrix_def (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    frameConnMatrix G F F' = Fᵀ * gramMatrix G (m + 1) * F' := by rfl
/-- Entry `(i, j)` of `frameConnMatrix G F F'` as $\langle \mathrm{col}_j(F'), \mathrm{col}_i(F)
\rangle$. -/
theorem frameConnMatrix_apply_eq_ambientBilin (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (i j : Fin (m + 2)) :
    frameConnMatrix G F F' i j = ambientBilin G (m + 1) (colVec F' j) (colVec F i) := by
  rw [frameConnMatrix_def, ambientBilin_eq_dotProduct_mulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, colVec_def,
    WithLp.ofLp_toLp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Tangential row-0 connection coefficient $\alpha_i = (\Lambda_t)_{0, i+1}$ for `i : Fin m`. -/
def frameAlpha (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (i : Fin m) : ℝ := frameConnMatrix G F F' 0 i.castSucc.succ
theorem frameAlpha_def (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (i : Fin m) : frameAlpha G F F' i = frameConnMatrix G F F' 0 i.castSucc.succ := by rfl
@[simp, grind =] theorem frameAlpha_eq_ambientBilin (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (i : Fin m) :
    frameAlpha G F F' i = ambientBilin G (m + 1) (colVec F' i.castSucc.succ) (colVec F 0) :=
  frameConnMatrix_apply_eq_ambientBilin G F F' 0 i.castSucc.succ
/-- Lower-right $(m + 1) \times (m + 1)$ submatrix $\lambda_t$ of $\Lambda_t$. -/
def frameSubConn (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b ↦ frameConnMatrix G F F' a.succ b.succ
theorem frameSubConn_def (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    frameSubConn G F F' = Matrix.of fun a b ↦ frameConnMatrix G F F' a.succ b.succ := by rfl
@[simp, grind =] theorem frameSubConn_apply (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (a b : Fin (m + 1)) :
    frameSubConn G F F' a b = frameConnMatrix G F F' a.succ b.succ := by rfl
/-- Normal speed factor $\sum_{i < m} \alpha_i f_i(\varphi) + \langle \mathbf{t}, \mathbf{p} \rangle
f_{m+1}(\varphi)$ at `φ : Fin m → ℝ`. -/
def frameNormalSpeed (G : GeometryKind) {m : ℕ} (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (φ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, frameAlpha G F F' i * stdParam G m φ i.castSucc) +
    ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0) * stdParam G m φ (Fin.last m)
theorem frameNormalSpeed_def (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (φ : Fin m → ℝ) :
    frameNormalSpeed G F F' φ = (∑ i : Fin m, frameAlpha G F F' i * stdParam G m φ i.castSucc) +
      ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0) *
        stdParam G m φ (Fin.last m) := by rfl
/-- Totalized leaf parametrization in `ModelSpace G (m + 1)`, equal to `hyperplaneParamModel` when
`F` is $J_{m+2}$-orthonormal with last column in `modelSet`. -/
def pappusLeafParam {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (φ : Fin m → ℝ) : ModelSpace G (m + 1) := by
  classical exact if h : IsJOrthonormal G F ∧ colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1) then
    hyperplaneParamModel hG h.1 h.2 φ else ModelSpace.basePoint G (m + 1)
theorem pappusLeafParam_def {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (φ : Fin m → ℝ) :
    pappusLeafParam hG F φ = by
      classical exact if h : IsJOrthonormal G F ∧ colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)
        then hyperplaneParamModel hG h.1 h.2 φ else ModelSpace.basePoint G (m + 1) := by rfl
theorem pappusLeafParam_eq_hyperplaneParamModel {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F)
    (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1)) (φ : Fin m → ℝ) :
    pappusLeafParam hG F φ = hyperplaneParamModel hG hF hlast φ := by
  classical simp [pappusLeafParam_def, hF, hlast]
@[simp, grind =] theorem val_pappusLeafParam_of_isJOrthonormal {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hF : IsJOrthonormal G F) (hlast : colVec F (Fin.last (m + 1)) ∈ modelSet G (m + 1))
    (φ : Fin m → ℝ) : (pappusLeafParam hG F φ).val = hyperplaneParam G F φ := by
  rw [pappusLeafParam_eq_hyperplaneParamModel hG hF hlast, val_hyperplaneParamModel]
/-- Ambient parametrization $\mathbf{r}(t, \varphi) = F_t [0; \Phi^m(\varphi)]^T$. -/
def pappusAmbientParam (G : GeometryKind) {m : ℕ} (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (u : Fin (m + 1) → ℝ) : Ambient (m + 1) := hyperplaneParam G (F (u 0)) (fun i ↦ u i.succ)
theorem pappusAmbientParam_def (G : GeometryKind) {m : ℕ}
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) :
    pappusAmbientParam G F u = hyperplaneParam G (F (u 0)) (fun i ↦ u i.succ) := by rfl
@[simp, grind =] theorem pappusAmbientParam_cons (G : GeometryKind) {m : ℕ}
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (t : ℝ) (φ : Fin m → ℝ) :
    pappusAmbientParam G F (Fin.cons t φ) = hyperplaneParam G (F t) φ := by
  simp [pappusAmbientParam_def]
/-- Model-space parametrization `(t, φ) ↦ pappusLeafParam hG (F t) φ` of a Pappus solid. -/
def pappusSolidParam {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) : ModelSpace G (m + 1) :=
  pappusLeafParam hG (F (u 0)) (fun i ↦ u i.succ)
theorem pappusSolidParam_def {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (u : Fin (m + 1) → ℝ) :
    pappusSolidParam hG F u = pappusLeafParam hG (F (u 0)) (fun i ↦ u i.succ) := by rfl
@[simp, grind =] theorem pappusSolidParam_cons {G : GeometryKind} (hG : G ≠ .euclidean) {m : ℕ}
    (F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (t : ℝ) (φ : Fin m → ℝ) :
    pappusSolidParam hG F (Fin.cons t φ) = pappusLeafParam hG (F t) φ := by
  simp [pappusSolidParam_def]

/-! ### 2. Derivative of the Moving Basis Matrix -/

/-- Skew-symmetry $(\Lambda_t)^T = -\Lambda_t$ of $\Lambda_t = F_t^T J_{m+2} F_t'$ along `I`. -/
theorem transpose_frameConnMatrix {G : GeometryKind} {m : ℕ}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (huniq : UniqueDiffWithinAt ℝ I t)
    (hF_orth : ∀ s ∈ I, IsJOrthonormal G (F s))
    (hF_deriv : ∀ i j, HasDerivWithinAt (fun s ↦ F s i j) (F' i j) I t) :
    (frameConnMatrix G (F t) F')ᵀ = -frameConnMatrix G (F t) F' := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, frameConnMatrix_apply_eq_ambientBilin,
    frameConnMatrix_apply_eq_ambientBilin]
  have hp (a) : HasDerivWithinAt (fun s ↦ F s a i * F s a j)
      (F' a i * F t a j + F t a i * F' a j) I t := (hF_deriv a i).mul (hF_deriv a j)
  have hbilin : HasDerivWithinAt (fun s ↦ ambientBilin G (m + 1) (colVec (F s) i) (colVec (F s) j))
      (ambientBilin G (m + 1) (colVec F' i) (colVec (F t) j) +
        ambientBilin G (m + 1) (colVec (F t) i) (colVec F' j)) I t := by
    simp only [ambientBilin_apply, colVec_apply]
    have hsum : HasDerivWithinAt (fun s ↦ ∑ k : Fin (m + 1), F s k.castSucc i * F s k.castSucc j)
        (∑ k : Fin (m + 1), (F' k.castSucc i * F t k.castSucc j +
          F t k.castSucc i * F' k.castSucc j)) I t := by
      convert HasDerivWithinAt.sum (u := Finset.univ) (fun (k : Fin (m + 1)) _ ↦ hp k.castSucc)
        using 1; ext s; simp only [Finset.sum_apply]
    convert hsum.add ((hp (Fin.last (m + 1))).const_mul (deltaSign G)) using 1
    rw [Finset.sum_add_distrib]; ring
  have hconst : HasDerivWithinAt (fun s ↦ ambientBilin G (m + 1) (colVec (F s) i) (colVec (F s) j))
      0 I t := (hasDerivWithinAt_const t I (gramMatrix G (m + 1) i j)).congr
    (fun s hs ↦ (isJOrthonormal_iff_cols G (F s)).mp (hF_orth s hs) i j)
    ((isJOrthonormal_iff_cols G (F t)).mp (hF_orth t ht) i j)
  have hzero := (hbilin.derivWithin huniq).symm.trans (hconst.derivWithin huniq)
  rw [ambientBilin_comm G (colVec (F t) i) (colVec F' j)] at hzero; linarith
/-- Differential equation $F_t' = F_t J_{m+2} \Lambda_t$ for any $J_{m+2}$-orthonormal `F`. -/
theorem frameDeriv_eq_mul_gramMatrix_mul_frameConnMatrix {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F) :
    F' = F * gramMatrix G (m + 1) * frameConnMatrix G F F' := by
  rw [frameConnMatrix_def]
  calc F' = ((F * gramMatrix G (m + 1)) * (Fᵀ * gramMatrix G (m + 1))) * F' := by
          rw [mul_gramMatrix_mul_transpose_mul_gramMatrix hF, Matrix.one_mul]
    _ = F * gramMatrix G (m + 1) * (Fᵀ * gramMatrix G (m + 1) * F') := by simp [Matrix.mul_assoc]
/-- Diagonal entries of a skew-symmetric connection matrix vanish: $(\Lambda_t)_{ii} = 0$. -/
theorem frameConnMatrix_diag_eq_zero {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix G F F')ᵀ = -frameConnMatrix G F F') (i : Fin (m + 2)) :
    frameConnMatrix G F F' i i = 0 := by
  have hi := congrFun (congrFun hskew i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi; linarith
/-- Top-right corner entry $(\Lambda_t)_{0, m+1} = \langle \mathbf{t}(t), \mathbf{p}(t) \rangle$. -/
@[simp, grind =] theorem frameConnMatrix_zero_last (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : frameConnMatrix G F F' 0 (Fin.last (m + 1)) =
      ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0) :=
  frameConnMatrix_apply_eq_ambientBilin G F F' 0 (Fin.last (m + 1))
/-- Slant-cosine formula $(\Lambda_t)_{0, m+1} = \cos(\mathrm{slantAngle}(\mathbf{p}, \mathbf{t}))$
when $\langle \mathbf{t}, \mathbf{p} \rangle \ge 0$. -/
theorem frameConnMatrix_zero_last_eq_cos_slantAngle {G : GeometryKind} {m : ℕ}
    {c : ModelSpace G (m + 1)} (p : PolarVector c) {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hp : colVec F 0 = p.vec) (ht_tan : colVec F' (Fin.last (m + 1)) ∈ tangentSpaceAt c)
    (ht_unit : ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1)))
      (colVec F' (Fin.last (m + 1))) = 1)
    (hnonneg : 0 ≤ ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) p.vec) :
    frameConnMatrix G F F' 0 (Fin.last (m + 1)) =
      Real.cos (slantAngle p (colVec F' (Fin.last (m + 1)))) := by
  rw [frameConnMatrix_zero_last, hp, (cos_slantAngle_eq_abs_ambientBilin p ht_tan ht_unit).1,
    abs_of_nonneg hnonneg]
/-- Bottom-left corner entry $(\Lambda_t)_{m+1, 0} = -\langle \mathbf{t}, \mathbf{p} \rangle$. -/
theorem frameConnMatrix_last_zero {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix G F F')ᵀ = -frameConnMatrix G F F') :
    frameConnMatrix G F F' (Fin.last (m + 1)) 0 =
      -ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0) := by
  simpa [Matrix.transpose_apply, Matrix.neg_apply, frameConnMatrix_zero_last] using
    congrFun (congrFun hskew 0) (Fin.last (m + 1))
/-- Column-`0` tangential entries $(\Lambda_t)_{i+1, 0} = -\alpha_i(t)$. -/
theorem frameConnMatrix_succ_zero {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix G F F')ᵀ = -frameConnMatrix G F F') (i : Fin m) :
    frameConnMatrix G F F' i.castSucc.succ 0 = -frameAlpha G F F' i := by
  simpa only [Matrix.transpose_apply, Matrix.neg_apply, frameAlpha_def] using
    congrFun (congrFun hskew 0) i.castSucc.succ
/-- Skew-symmetry $(\lambda_t)^T = -\lambda_t$ of `frameSubConn G F F'`. -/
theorem transpose_frameSubConn {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix G F F')ᵀ = -frameConnMatrix G F F') :
    (frameSubConn G F F')ᵀ = -frameSubConn G F F' := by
  ext a b; simpa [Matrix.transpose_apply, Matrix.neg_apply, frameSubConn_apply] using
    congrFun (congrFun hskew a.succ) b.succ
/-- Explicit block decomposition of the skew-symmetric connection matrix $\Lambda_t$. -/
theorem frameConnMatrix_block_eq {G : GeometryKind} {m : ℕ}
    {F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hskew : (frameConnMatrix G F F')ᵀ = -frameConnMatrix G F F') :
    frameConnMatrix G F F' = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 0 (Fin.lastCases
          (ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0))
          (fun k ↦ frameAlpha G F F' k)) j)
        (fun a ↦ Fin.cases (Fin.lastCases
          (-ambientBilin G (m + 1) (colVec F' (Fin.last (m + 1))) (colVec F 0))
          (fun k ↦ -frameAlpha G F F' k) a) (fun b ↦ frameSubConn G F F' a b) j) i := by
  ext i j; refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp [frameConnMatrix_diag_eq_zero hskew 0]
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact Fin.lastCases (by rw [Fin.lastCases_last, Fin.succ_last, frameConnMatrix_zero_last])
      (fun k ↦ by rw [Fin.lastCases_castSucc, frameAlpha_def]) b
  · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    exact Fin.lastCases (by rw [Fin.lastCases_last, Fin.succ_last, frameConnMatrix_last_zero hskew])
      (fun k ↦ by rw [Fin.lastCases_castSucc, frameConnMatrix_succ_zero hskew]) a
  · simp
/-- Continuity of $\Lambda_t$ on `I` when `F` and `F'` are continuous on `I`. -/
theorem continuousOn_frameConnMatrix (G : GeometryKind) {m : ℕ}
    {F F' : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {I : Set ℝ}
    (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) :
    ContinuousOn (fun t ↦ frameConnMatrix G (F t) (F' t)) I :=
  (((continuous_id.matrix_transpose.comp_continuousOn hF).mul continuousOn_const).mul hF')
/-- Continuity of each tangential connection coefficient $\alpha_i(t)$ on `I`. -/
theorem continuousOn_frameAlpha (G : GeometryKind) {m : ℕ}
    {F F' : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {I : Set ℝ}
    (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) (i : Fin m) :
    ContinuousOn (fun t ↦ frameAlpha G (F t) (F' t) i) I :=
  ((continuous_apply i.castSucc.succ).comp (continuous_apply 0 :
    Continuous fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦ M 0)).comp_continuousOn
      (continuousOn_frameConnMatrix G hF hF')

/-! ### 3. Tangent Span Lemma and Jacobian Volume-Element Factorization -/

/-- Skew-symmetric $\lambda$ makes $J_{m+1} \lambda \Phi^m(\varphi)$ $J_{m+1}$-orthogonal to
$\Phi^m(\varphi)$. -/
theorem ambientBilin_gramMatrix_mulVec_skew_stdParam (G : GeometryKind) {m : ℕ}
    {lam : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hskew : lamᵀ = -lam) (φ : Fin m → ℝ) :
    ambientBilin G m (WithLp.toLp 2 (gramMatrix G m *ᵥ (lam *ᵥ WithLp.ofLp (stdParam G m φ))))
      (stdParam G m φ) = 0 := by
  set v := WithLp.ofLp (stdParam G m φ)
  rw [ambientBilin_eq_dotProduct_mulVec, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    gramMatrix_mul_self, Matrix.one_mulVec]
  have hdot : dotProduct v (lam *ᵥ v) = -dotProduct v (lam *ᵥ v) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hskew, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  linarith
/-- For $G \neq \mathrm{.euclidean}$ and skew-symmetric $\lambda$, $J_{m+1} \lambda \Phi^m(\varphi)
\in T_{\Phi^m(\varphi)} \mathbb{X}^m$. -/
theorem gramMatrix_mulVec_skew_stdParam_mem_tangentSpaceAt {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} {lam : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hskew : lamᵀ = -lam) (φ : Fin m → ℝ) :
    WithLp.toLp 2 (gramMatrix G m *ᵥ (lam *ᵥ WithLp.ofLp (stdParam G m φ))) ∈
      tangentSpaceAt (stdParamModel G m φ) := by
  have horth := ambientBilin_gramMatrix_mulVec_skew_stdParam G hskew φ
  cases G <;> [exact False.elim (hG rfl);
    (rw [mem_tangentSpaceAt_spherical, val_stdParamModel]; exact horth);
    (rw [mem_tangentSpaceAt_hyperbolic, val_stdParamModel]; exact horth)]
private lemma linearIndependent_jacobianCol_iff_injective_fderiv {n k : ℕ}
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
  · ext j; exact sub_eq_zero.mp (hli (x - y) (by rw [← hsum_eq, map_sub, sub_eq_zero]; exact hxy) j)
  · exact congrFun (hinj (show fderiv ℝ r u c = fderiv ℝ r u 0 by rw [hsum_eq c, hc, map_zero])) j
/-- Regularity of `stdParam G m` at `φ` implies the columns of $D\Phi^m(\varphi)$ span
$T_{\Phi^m(\varphi)} \mathbb{X}^m$. -/
theorem span_jacobianCol_stdParam_eq_tangentSpaceAt (G : GeometryKind) {m : ℕ} {φ : Fin m → ℝ}
    (hreg : Injective (fderiv ℝ (stdParam G m) φ)) :
    Submodule.span ℝ (Set.range (jacobianCol (jacobianMatrix (stdParam G m) φ))) =
      tangentSpaceAt (stdParamModel G m φ) := by
  have hd : DifferentiableAt ℝ (fun v ↦ (stdParamModel G m v).val) φ :=
    (funext (val_stdParamModel G m) : _ = stdParam G m) ▸
      (contDiff_stdParam G m).differentiable (by simp) φ
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    ((finrank_span_eq_card (linearIndependent_jacobianCol_iff_injective_fderiv.mpr hreg)).trans
      (by simp [finrank_tangentSpaceAt]))
  rintro _ ⟨j, rfl⟩; simpa [val_stdParamModel] using jacobianCol_mem_tangentSpaceAt hd j
/-- At any regular `φ` of `stdParam G m`, $J_{m+1} \lambda \Phi^m(\varphi)$ lies in the span of
$D\Phi^m(\varphi)$. -/
theorem gramMatrix_mulVec_skew_stdParam_mem_span_jacobianCol {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} {lam : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hskew : lamᵀ = -lam) {φ : Fin m → ℝ} (hreg : Injective (fderiv ℝ (stdParam G m) φ)) :
    WithLp.toLp 2 (gramMatrix G m *ᵥ (lam *ᵥ WithLp.ofLp (stdParam G m φ))) ∈
      Submodule.span ℝ (Set.range (jacobianCol (jacobianMatrix (stdParam G m) φ))) := by
  rw [span_jacobianCol_stdParam_eq_tangentSpaceAt G hreg]
  exact gramMatrix_mulVec_skew_stdParam_mem_tangentSpaceAt hG hskew φ
/-- Coordinate expansion $J_{m+1} \lambda \Phi^m(\varphi) = \sum_{j < m} a_j \Phi_{\varphi_j}$ at
regular `φ`. -/
theorem exists_linearCombination_gramMatrix_mulVec_skew_stdParam {G : GeometryKind}
    (hG : G ≠ .euclidean) {m : ℕ} {lam : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hskew : lamᵀ = -lam) {φ : Fin m → ℝ} (hreg : Injective (fderiv ℝ (stdParam G m) φ)) :
    ∃ a : Fin m → ℝ, WithLp.toLp 2 (gramMatrix G m *ᵥ (lam *ᵥ WithLp.ofLp (stdParam G m φ))) =
      ∑ j : Fin m, a j • jacobianCol (jacobianMatrix (stdParam G m) φ) j :=
  let ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp
    (gramMatrix_mulVec_skew_stdParam_mem_span_jacobianCol hG hskew hreg)
  ⟨c, hc.symm⟩
private lemma gramMatrix_succ_succ (G : GeometryKind) (m : ℕ) (a b : Fin (m + 1)) :
    gramMatrix G (m + 1) a.succ b.succ = gramMatrix G m a b := by
  rcases eq_or_ne a b with rfl | hab
  · refine Fin.lastCases (by rw [Fin.succ_last, gramMatrix_apply_last_last,
      gramMatrix_apply_last_last]) (fun k ↦ ?_) a
    change gramMatrix G (m + 1) k.succ.castSucc k.succ.castSucc = _
    rw [gramMatrix_apply_castSucc_castSucc, gramMatrix_apply_castSucc_castSucc]
  · rw [gramMatrix_apply_of_ne G (Fin.succ_injective _ |>.ne hab), gramMatrix_apply_of_ne G hab]
/-- Differentiability of `pappusAmbientParam G F` at `Fin.cons t φ`. -/
theorem differentiableAt_pappusAmbientParam (G : GeometryKind) {m : ℕ}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {t : ℝ}
    (hF : ∀ i k, DifferentiableAt ℝ (fun s ↦ F s i k) t) (φ : Fin m → ℝ) :
    DifferentiableAt ℝ (pappusAmbientParam G F) (Fin.cons t φ) := by
  let u₀ : Fin (m + 1) → ℝ := Fin.cons t φ
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 2) ↦ ℝ)).symm
  have hproj0 : DifferentiableAt ℝ (fun u : Fin (m + 1) → ℝ ↦ u 0) u₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) 0).differentiableAt
  have htail : DifferentiableAt ℝ (fun u : Fin (m + 1) → ℝ ↦ fun j : Fin m ↦ u j.succ) u₀ :=
    differentiableAt_pi.mpr fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j.succ).differentiableAt
  have hF_comp (i k) : DifferentiableAt ℝ (fun u : Fin (m + 1) → ℝ ↦ F (u 0) i k) u₀ :=
    ((hF i k).comp u₀ hproj0 : DifferentiableAt ℝ ((fun s ↦ F s i k) ∘ _) u₀)
  have hd_std := (contDiff_stdParam G m).differentiable (by simp) φ
  have hstd (k : Fin (m + 2)) : DifferentiableAt ℝ (fun u : Fin (m + 1) → ℝ ↦
      (Fin.cons (0 : ℝ) (WithLp.ofLp (stdParam G m (fun j ↦ u j.succ))) :
        Fin (m + 2) → ℝ) k) u₀ := Fin.cases (differentiableAt_const 0) (fun a ↦ by
    simp only [Fin.cons_succ]; exact (((EuclideanSpace.proj (𝕜 := ℝ) a :
      Ambient m →L[ℝ] ℝ).differentiableAt.comp φ hd_std).comp u₀ htail)) k
  rw [show pappusAmbientParam G F = fun u ↦
      e (F (u 0) *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m (fun j ↦ u j.succ)))) by
    ext u i; simp [pappusAmbientParam_def, hyperplaneParam_def, e]]
  exact e.differentiableAt.comp u₀ <| differentiableAt_pi.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ (hF_comp i k).fun_mul (hstd k)
/-- Block formula for the Jacobian matrix $D\mathbf{r}(t, \varphi)$ of `pappusAmbientParam G F`. -/
theorem jacobianMatrix_pappusAmbientParam_cons {G : GeometryKind} {m : ℕ}
    {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {t : ℝ} (hF_orth : IsJOrthonormal G (F t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t) (φ : Fin m → ℝ) :
    jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ) =
      F t * Matrix.of fun r c ↦ Fin.cases
        (Fin.cases (frameNormalSpeed G (F t) F' φ)
          (gramMatrix G m *ᵥ (frameSubConn G (F t) F' *ᵥ WithLp.ofLp (stdParam G m φ))) r)
        (fun j ↦ Fin.cases 0 (fun a ↦ jacobianMatrix (stdParam G m) φ a j) r) c := by
  have hd := differentiableAt_pappusAmbientParam G (fun i k ↦ (hF_deriv i k).differentiableAt) φ
  have hd_std := (contDiff_stdParam G m).differentiable (by simp) φ
  ext i c; refine Fin.cases ?_ (fun j ↦ ?_) c
  · have hcurve : (fun s : ℝ ↦
        pappusAmbientParam G F ((Fin.cons t φ : Fin (m + 1) → ℝ) + s • Pi.single 0 1) i) =
        fun s ↦ (F (t + s) *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m φ))) i := by
      ext s; rw [show (Fin.cons t φ : Fin (m + 1) → ℝ) + s • Pi.single (0 : Fin (m + 1)) (1 : ℝ) =
        Fin.cons (t + s) φ by ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k,
        pappusAmbientParam_cons, hyperplaneParam_def, WithLp.ofLp_toLp]
    have hderiv0 : HasDerivAt
        (fun s : ℝ ↦ (F (t + s) *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m φ))) i)
        ((F' *ᵥ Fin.cons 0 (WithLp.ofLp (stdParam G m φ))) i) 0 := by
      simp only [Matrix.mulVec, dotProduct]
      have hterm (k : Fin (m + 2)) : HasDerivAt
          (fun s ↦ F (t + s) i k *
            (Fin.cons (0 : ℝ) (WithLp.ofLp (stdParam G m φ)) : Fin (m + 2) → ℝ) k)
          (F' i k * (Fin.cons (0 : ℝ) (WithLp.ofLp (stdParam G m φ)) : Fin (m + 2) → ℝ) k) 0 := by
        have hf0 : HasDerivAt ((fun s ↦ F s i k) ∘ fun s ↦ t + s) (F' i k * 1) 0 :=
          HasDerivAt.comp (0 : ℝ) (by simpa using hF_deriv i k)
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_add t)
        rw [mul_one] at hf0; exact hf0.mul_const _
      convert HasDerivAt.sum (u := Finset.univ) (fun k _ ↦ hterm k) using 1
      ext s; simp only [Finset.sum_apply]
    rw [(hasDerivAt_coord_jacobianMatrix hd i 0).unique (hcurve ▸ hderiv0)]
    conv_lhs => rw [frameDeriv_eq_mul_gramMatrix_mul_frameConnMatrix (F' := F') hF_orth,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Fin.cases_zero]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (F t i r * ·) (Fin.cases ?_ (fun a ↦ ?_) r)
    · simp only [Fin.cases_zero]
      have hg00 : gramMatrix G (m + 1) 0 0 = 1 := gramMatrix_apply_castSucc_castSucc G 0
      have hrest0 : ∑ k : Fin (m + 1), gramMatrix G (m + 1) 0 k.succ *
          ∑ x : Fin (m + 2), frameConnMatrix G (F t) F' k.succ x *
            (Fin.cons 0 (WithLp.ofLp (stdParam G m φ)) : Fin (m + 2) → ℝ) x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [gramMatrix_apply_of_ne G (Fin.succ_ne_zero k).symm, zero_mul]
      rw [Fin.sum_univ_succ, hg00, one_mul, hrest0, add_zero, Fin.sum_univ_succ, Fin.cons_zero,
        mul_zero, zero_add]; simp only [Fin.cons_succ]
      rw [Fin.sum_univ_castSucc, Fin.succ_last, frameConnMatrix_zero_last]; rfl
    · simp only [Fin.cases_succ, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ, gramMatrix_apply_of_ne G (Fin.succ_ne_zero a), zero_mul, zero_add]
      simp_rw [gramMatrix_succ_succ G m a]
      refine Finset.sum_congr rfl fun b _ ↦ congrArg (gramMatrix G m a b * ·) ?_
      rw [Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]; rfl
  · have hcurve : (fun s : ℝ ↦
        pappusAmbientParam G F ((Fin.cons t φ : Fin (m + 1) → ℝ) + s • Pi.single j.succ 1) i) =
        fun s ↦ ∑ k : Fin (m + 1), F t i k.succ * stdParam G m (φ + s • Pi.single j 1) k := by
      ext s; rw [show (Fin.cons t φ : Fin (m + 1) → ℝ) + s • Pi.single j.succ (1 : ℝ) =
        Fin.cons t ((φ + s • Pi.single j 1 : Fin m → ℝ)) by
          ext k; exact Fin.cases (by simp) (fun _ ↦ by simp [Pi.single_apply, Fin.succ_inj]) k,
        pappusAmbientParam_cons, hyperplaneParam_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]; simp
    have hderiv_j : HasDerivAt
        (fun s : ℝ ↦ ∑ k : Fin (m + 1), F t i k.succ * stdParam G m (φ + s • Pi.single j 1) k)
        (∑ k : Fin (m + 1), F t i k.succ * jacobianMatrix (stdParam G m) φ k j) 0 := by
      convert HasDerivAt.sum (u := Finset.univ)
        (fun k _ ↦ (hasDerivAt_coord_jacobianMatrix hd_std k j).const_mul (F t i k.succ)) using 1
      ext s; simp only [Finset.sum_apply]
    rw [(hasDerivAt_coord_jacobianMatrix hd i j.succ).unique (hcurve ▸ hderiv_j)]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
private lemma det_lower_elem_col_op {m : ℕ} (a : Fin m → ℝ) :
    (Matrix.of (fun k l : Fin (m + 1) ↦ Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
      (fun j ↦ Fin.cases (a j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1 := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
      (fun j ↦ Fin.cases (a j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k
  change E.det = 1; rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : E.submatrix Fin.succ Fin.succ = 1 := by ext i j; simp [E, Matrix.one_apply]
  simp [show E 0 0 = 1 from rfl, show ∀ j : Fin m, E 0 j.succ = 0 from fun _ ↦ rfl, hsub]
private lemma det_paramGramMatrix_blockDiag (G : GeometryKind) {m : ℕ} (σ : ℝ)
    (DΦ : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    (paramGramMatrix G (Matrix.of (fun r c ↦ Fin.cases (Fin.cases σ (0 : Fin (m + 1) → ℝ) r)
      (fun j ↦ Fin.cases (0 : ℝ) (fun a ↦ DΦ a j) r) c) :
      Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ)).det = σ ^ 2 * (paramGramMatrix G DΦ).det := by
  let B₀ : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦
    Fin.cases (Fin.cases σ (0 : Fin (m + 1) → ℝ) r)
      (fun j ↦ Fin.cases (0 : ℝ) (fun a ↦ DΦ a j) r) c
  have hlc (x : ℝ) (f : Fin (m + 1) → ℝ) : Fin.cases x f (Fin.last (m + 1)) = f (Fin.last m) := by
    rw [← Fin.succ_last, Fin.cases_succ]
  have hgram : paramGramMatrix G B₀ = Matrix.of fun k l : Fin (m + 1) ↦
      Fin.cases (Fin.cases (σ ^ 2) (fun _ ↦ (0 : ℝ)) l)
        (fun i ↦ Fin.cases (0 : ℝ) (fun j ↦ paramGramMatrix G DΦ i j) l) k := by
    ext k l; rw [paramGramMatrix_apply, ambientBilin_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) k <;> refine Fin.cases ?_ (fun j ↦ ?_) l
    · rw [Fin.sum_univ_succ]; simp [B₀, hlc, jacobianCol_apply, sq]
    · rw [Fin.sum_univ_succ]; simp [B₀, hlc, jacobianCol_apply]
    · rw [Fin.sum_univ_succ]; simp [B₀, hlc, jacobianCol_apply]
    · rw [Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.cases_succ, paramGramMatrix_apply, ambientBilin_apply,
        jacobianCol_apply]
      have hs : ∑ x : Fin m, B₀ x.succ.castSucc i.succ * B₀ x.succ.castSucc j.succ =
          ∑ x : Fin m, DΦ x.castSucc i * DΦ x.castSucc j := Finset.sum_congr rfl fun x _ ↦ by
        change B₀ x.castSucc.succ i.succ * B₀ x.castSucc.succ j.succ = _; simp [B₀]
      rw [show B₀ (Fin.castSucc 0) i.succ * B₀ (Fin.castSucc 0) j.succ = 0 by simp [B₀], zero_add,
        hs, show B₀ (Fin.last (m + 1)) i.succ * B₀ (Fin.last (m + 1)) j.succ =
          DΦ (Fin.last m) i * DΦ (Fin.last m) j by simp [B₀, hlc]]
  change (paramGramMatrix G B₀).det = σ ^ 2 * (paramGramMatrix G DΦ).det
  rw [hgram, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1
/-- Gram determinant factorization $\det((D\mathbf{r})^T J_{m+2} D\mathbf{r}) =
\sigma(t, \varphi)^2 \det((D\Phi^m)^T J_{m+1} D\Phi^m)$. -/
theorem det_paramGramMatrix_pappusAmbientParam_cons {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {t : ℝ} (hF_orth : IsJOrthonormal G (F t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hskew : (frameConnMatrix G (F t) F')ᵀ = -frameConnMatrix G (F t) F') (φ : Fin m → ℝ) :
    (paramGramMatrix G (jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ))).det =
      frameNormalSpeed G (F t) F' φ ^ 2 *
        (paramGramMatrix G (jacobianMatrix (stdParam G m) φ)).det := by
  set σ := frameNormalSpeed G (F t) F' φ; set DΦ := jacobianMatrix (stdParam G m) φ
  set w := gramMatrix G m *ᵥ (frameSubConn G (F t) F' *ᵥ WithLp.ofLp (stdParam G m φ))
  let B : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦
    Fin.cases (Fin.cases σ w r) (fun j ↦ Fin.cases 0 (fun a ↦ DΦ a j) r) c
  rw [jacobianMatrix_pappusAmbientParam_cons hF_orth hF_deriv φ,
    paramGramMatrix_mul_of_isJOrthonormal hF_orth]
  change (paramGramMatrix G B).det = σ ^ 2 * (paramGramMatrix G DΦ).det
  by_cases hreg : Injective (fderiv ℝ (stdParam G m) φ)
  · obtain ⟨a, ha⟩ := exists_linearCombination_gramMatrix_mulVec_skew_stdParam hG
      (transpose_frameSubConn hskew) hreg
    let B₀ : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦
      Fin.cases (Fin.cases σ (0 : Fin (m + 1) → ℝ) r)
        (fun j ↦ Fin.cases (0 : ℝ) (fun p ↦ DΦ p j) r) c
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (0 : ℝ)) l)
        (fun j ↦ Fin.cases (a j) (fun j' ↦ if j = j' then (1 : ℝ) else 0) l) k
    have hBE : B = B₀ * E := by
      ext r c; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases (Fin.cases (by simp [B, B₀, E]) fun p ↦ ?_)
        (fun j ↦ Fin.cases (by simp [B, B₀, E]) fun p ↦ ?_) c r
      · simp only [B, B₀, E, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
          mul_one, zero_add, show w p = ∑ j : Fin m, a j * DΦ p j by
            simpa [w, DΦ] using congrArg (fun v : Ambient m ↦ v p) ha]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · simp only [B, B₀, E, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp
    have hgram_BE : paramGramMatrix G B = Eᵀ * paramGramMatrix G B₀ * E := by
      rw [hBE, paramGramMatrix_def, paramGramMatrix_def, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hgram_BE, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_lower_elem_col_op a,
      one_mul, mul_one]; exact det_paramGramMatrix_blockDiag G σ DΦ
  · have hli_not : ¬ LinearIndependent ℝ (jacobianCol DΦ) :=
      fun hli ↦ hreg (linearIndependent_jacobianCol_iff_injective_fderiv.mp hli)
    rw [Fintype.linearIndependent_iff] at hli_not; push Not at hli_not
    obtain ⟨d, hd_sum, j₀, hdj₀⟩ := hli_not
    have hDΦ_d : DΦ *ᵥ d = 0 := by
      ext p; simpa [Matrix.mulVec, dotProduct, mul_comm] using
        congrArg (fun v : Ambient m ↦ v p) hd_sum
    have hdet_std_zero : (paramGramMatrix G DΦ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨d, fun h0 ↦ hdj₀ (congrFun h0 j₀), by
        rw [paramGramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDΦ_d,
          Matrix.mulVec_zero, Matrix.mulVec_zero]⟩
    have hBd : B *ᵥ Fin.cons 0 d = 0 := by
      ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
      exact Fin.cases (by simp [B]) (fun p ↦ by
        simpa [B, Matrix.mulVec, dotProduct] using congrFun hDΦ_d p) r
    rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨Fin.cons 0 d,
        fun h0 ↦ hdj₀ (by simpa using congrFun h0 j₀.succ), by
          rw [paramGramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBd,
            Matrix.mulVec_zero, Matrix.mulVec_zero]⟩, hdet_std_zero, mul_zero]
/-- **Volume-element factorization** for `pappusAmbientParam`:
$\mathrm{d}V_{m+1}(\mathbf{r}(t, \varphi)) = |\sigma(t, \varphi)|\,\mathrm{d}V_m(\varphi)$. -/
theorem paramVolumeElem_pappusAmbientParam_cons {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {t : ℝ} (hF_orth : IsJOrthonormal G (F t))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t)
    (hskew : (frameConnMatrix G (F t) F')ᵀ = -frameConnMatrix G (F t) F') (φ : Fin m → ℝ) :
    paramVolumeElem G (jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ)) =
      |frameNormalSpeed G (F t) F' φ| * paramVolumeElem G (jacobianMatrix (stdParam G m) φ) := by
  rw [paramVolumeElem_def, paramVolumeElem_def,
    det_paramGramMatrix_pappusAmbientParam_cons hG hF_orth hF_deriv hskew φ,
    abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
/-- Regularity characterization for `stdParam G m`. -/
theorem injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero (G : GeometryKind) {m : ℕ}
    (φ : Fin m → ℝ) : Injective (fderiv ℝ (stdParam G m) φ) ↔
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) ≠ 0 := by
  have hd : DifferentiableAt ℝ (fun v ↦ (stdParamModel G m v).val) φ :=
    (funext (val_stdParamModel G m) : _ = stdParam G m) ▸
      (contDiff_stdParam G m).differentiable (by simp) φ
  have htan (j : Fin m) :
      jacobianCol (jacobianMatrix (stdParam G m) φ) j ∈ tangentSpaceAt (stdParamModel G m φ) := by
    simpa [val_stdParamModel] using jacobianCol_mem_tangentSpaceAt hd j
  rw [← linearIndependent_jacobianCol_iff_injective_fderiv, show jacobianCol (jacobianMatrix
      (stdParam G m) φ) = fun j ↦ WithLp.toLp 2 (fun i ↦ jacobianMatrix (stdParam G m) φ i j) from
    funext (jacobianCol_def _), ← det_paramGramMatrix_pos_iff_linearIndependent htan,
    paramVolumeElem_eq_sqrt_det htan, Real.sqrt_ne_zero (det_paramGramMatrix_nonneg htan),
    lt_iff_le_and_ne, ne_comm, and_iff_right (det_paramGramMatrix_nonneg htan)]
private lemma ae_eq_sdiff_of_inter_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D Z : Set α} (h : μ (D ∩ Z) = 0) : D =ᵐ[μ] D \ Z := by
  conv_lhs => rw [(Set.sdiff_union_inter D Z).symm]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr h)
private lemma jacobianMatrix_eq_of_eventuallyEq {n k : ℕ} {f g : (Fin k → ℝ) → Ambient n}
    {u : Fin k → ℝ} (h : f =ᶠ[𝓝 u] g) : jacobianMatrix f u = jacobianMatrix g u := by
  ext i j; rw [← jacobianCol_apply (jacobianMatrix _ _) j i,
    ← jacobianCol_apply (jacobianMatrix _ _) j i, jacobianCol_jacobianMatrix_eq_fderiv_single,
    jacobianCol_jacobianMatrix_eq_fderiv_single, h.fderiv_eq]
/-- Regularity characterization for `pappusAmbientParam` at `Fin.cons t φ`. -/
theorem injective_fderiv_pappusAmbientParam_cons_iff {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} {F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I ∈ 𝓝 t) (hF_orth : ∀ s ∈ I, IsJOrthonormal G (F s))
    (hlast : ∀ s ∈ I, colVec (F s) (Fin.last (m + 1)) ∈ modelSet G (m + 1))
    (hF_deriv : ∀ i k, HasDerivAt (fun s ↦ F s i k) (F' i k) t) (φ : Fin m → ℝ) :
    Injective (fderiv ℝ (pappusAmbientParam G F) (Fin.cons t φ)) ↔
      frameNormalSpeed G (F t) F' φ ≠ 0 ∧ Injective (fderiv ℝ (stdParam G m) φ) := by
  have ht : t ∈ I := mem_of_mem_nhds hI
  have hskew : (frameConnMatrix G (F t) F')ᵀ = -frameConnMatrix G (F t) F' := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI
    exact transpose_frameConnMatrix (mem_ball_self hε)
      (isOpen_ball.uniqueDiffWithinAt (mem_ball_self hε))
      (fun s hs ↦ hF_orth s (hball hs)) (fun i k ↦ (hF_deriv i k).hasDerivWithinAt)
  have hev : (fun v : Fin (m + 1) → ℝ ↦ (pappusSolidParam hG F v).val) =ᶠ[𝓝 (Fin.cons t φ)]
      pappusAmbientParam G F := by
    filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (by simpa using hI)]
      with v hv
    rw [pappusSolidParam_def, val_pappusLeafParam_of_isJOrthonormal hG (hF_orth _ hv)
      (hlast _ hv), pappusAmbientParam_def]
  have hd_mod := hev.differentiableAt_iff.mpr
    (differentiableAt_pappusAmbientParam G (fun i k ↦ (hF_deriv i k).differentiableAt) φ)
  have htan (j : Fin (m + 1)) : jacobianCol (jacobianMatrix (pappusAmbientParam G F)
      (Fin.cons t φ)) j ∈ tangentSpaceAt (pappusSolidParam hG F (Fin.cons t φ)) := by
    rw [← jacobianMatrix_eq_of_eventuallyEq hev]; exact jacobianCol_mem_tangentSpaceAt hd_mod j
  have hnonneg := det_paramGramMatrix_nonneg htan
  rw [← linearIndependent_jacobianCol_iff_injective_fderiv, show jacobianCol (jacobianMatrix
      (pappusAmbientParam G F) (Fin.cons t φ)) = fun j ↦ WithLp.toLp 2 (fun i ↦
    jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ) i j) from funext (jacobianCol_def _),
    ← det_paramGramMatrix_pos_iff_linearIndependent htan, lt_iff_le_and_ne, ne_comm,
    and_iff_right hnonneg,
    show (paramGramMatrix G (jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ))).det ≠ 0 ↔
      paramVolumeElem G (jacobianMatrix (pappusAmbientParam G F) (Fin.cons t φ)) ≠ 0 by
      rw [paramVolumeElem_eq_sqrt_det htan, Real.sqrt_ne_zero hnonneg],
    paramVolumeElem_pappusAmbientParam_cons hG (hF_orth t ht) hF_deriv hskew φ,
    mul_ne_zero_iff, abs_ne_zero, ← injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
/-- Constant sign of `frameNormalSpeed G F F'` on any preconnected set `S` where it is nonzero. -/
theorem normalSpeed_sign_of_isPreconnected (G : GeometryKind) {m : ℕ}
    (F F' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) {S : Set (Fin m → ℝ)}
    (hS : IsPreconnected S) (hne : ∀ φ ∈ S, frameNormalSpeed G F F' φ ≠ 0) :
    (∀ φ ∈ S, 0 ≤ frameNormalSpeed G F F' φ) ∨ (∀ φ ∈ S, frameNormalSpeed G F F' φ ≤ 0) := by
  by_contra h; push Not at h; obtain ⟨⟨φ₁, hφ₁, hneg⟩, ⟨φ₂, hφ₂, hpos⟩⟩ := h
  have hcont : Continuous (fun φ ↦ frameNormalSpeed G F F' φ) := by
    simp only [frameNormalSpeed_def]
    have hsum_cont (s : Finset (Fin m)) :
        Continuous (fun φ ↦ ∑ i ∈ s, frameAlpha G F F' i * stdParam G m φ i.castSucc) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (continuous_const.mul
          ((PiLp.continuous_apply 2 _ i.castSucc).comp (continuous_stdParam G m))).add ih
    exact (hsum_cont Finset.univ).add (continuous_const.mul
      ((PiLp.continuous_apply 2 _ (Fin.last m)).comp (continuous_stdParam G m)))
  obtain ⟨φ₀, hφ₀, h0⟩ := hS.intermediate_value hφ₁ hφ₂ hcont.continuousOn ⟨hneg.le, hpos.le⟩
  exact hne φ₀ hφ₀ h0

/-! ### 4. `NonEuclideanPappusSolid` and Leaf Coordinate-Integral Identities -/

private def embedLeafCLM {m : ℕ} (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Ambient m →L[ℝ] Ambient (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (F *ᵥ Fin.cons (0 : ℝ) (WithLp.ofLp v))
      map_add' := fun x y ↦ by
        ext i; change (F *ᵥ Fin.cons (0 : ℝ) (WithLp.ofLp x + WithLp.ofLp y)) i = _
        rw [show Fin.cons (0 : ℝ) (WithLp.ofLp x + WithLp.ofLp y) =
          (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin (m + 2) → ℝ) + Fin.cons (0 : ℝ) (WithLp.ofLp y)
          by ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        ext i; change (F *ᵥ Fin.cons (0 : ℝ) (r • WithLp.ofLp x)) i = _
        rw [show Fin.cons (0 : ℝ) (r • WithLp.ofLp x) =
          r • (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin (m + 2) → ℝ) by
            ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_smul]; rfl }
private lemma embedLeafCLM_injective {G : GeometryKind} {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F) :
    Injective (embedLeafCLM F) := by
  have hinv : (gramMatrix G (m + 1) * Fᵀ * gramMatrix G (m + 1)) * F = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ, (isJOrthonormal_def G F).mp hF,
      gramMatrix_mul_self]
  intro x y hxy
  have hmul := congrArg ((gramMatrix G (m + 1) * Fᵀ * gramMatrix G (m + 1)) *ᵥ ·)
    (congrArg WithLp.ofLp hxy)
  dsimp [embedLeafCLM] at hmul
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
    Matrix.one_mulVec] at hmul
  ext a; simpa using congrFun hmul a.succ
private lemma hyperplaneParam_eq_embedLeafCLM (G : GeometryKind) {m : ℕ}
    (F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    hyperplaneParam G F = embedLeafCLM F ∘ stdParam G m := by
  ext φ i; simp [hyperplaneParam_def, embedLeafCLM]
private lemma paramVolumeElem_hyperplaneParam {G : GeometryKind} {m : ℕ}
    {F : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hF : IsJOrthonormal G F) (φ : Fin m → ℝ) :
    paramVolumeElem G (jacobianMatrix (hyperplaneParam G F) φ) =
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) := by
  have hd_std := (contDiff_stdParam G m).differentiable (by simp) φ
  have hd_hyp : DifferentiableAt ℝ (hyperplaneParam G F) φ :=
    hyperplaneParam_eq_embedLeafCLM G F ▸ (embedLeafCLM F).differentiableAt.comp φ hd_std
  have hjac : jacobianMatrix (hyperplaneParam G F) φ = F * Matrix.of fun r j ↦
      Fin.cases (0 : ℝ) (fun a ↦ jacobianMatrix (stdParam G m) φ a j) r := by
    ext i j
    have hderiv : HasDerivAt
        (fun s : ℝ ↦ ∑ k : Fin (m + 1), F i k.succ * stdParam G m (φ + s • Pi.single j 1) k)
        (∑ k : Fin (m + 1), F i k.succ * jacobianMatrix (stdParam G m) φ k j) 0 := by
      convert HasDerivAt.sum (u := Finset.univ)
        (fun k _ ↦ (hasDerivAt_coord_jacobianMatrix hd_std k j).const_mul (F i k.succ)) using 1
      ext s; simp only [Finset.sum_apply]
    have hcurve : (fun s : ℝ ↦ hyperplaneParam G F (φ + s • Pi.single j 1) i) =
        fun s ↦ ∑ k : Fin (m + 1), F i k.succ * stdParam G m (φ + s • Pi.single j 1) k := by
      ext s; simp [hyperplaneParam_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [(hasDerivAt_coord_jacobianMatrix hd_hyp i j).unique (hcurve ▸ hderiv)]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
  rw [hjac, paramVolumeElem_mul_of_isJOrthonormal hF, paramVolumeElem_def, paramVolumeElem_def]
  congr 3; ext k l; rw [paramGramMatrix_apply, paramGramMatrix_apply, ambientBilin_apply,
    ambientBilin_apply, Fin.sum_univ_succ]
  have hlc (x : ℝ) (f : Fin (m + 1) → ℝ) : Fin.cases x f (Fin.last (m + 1)) = f (Fin.last m) := by
    rw [← Fin.succ_last, Fin.cases_succ]
  simp [jacobianCol_apply, hlc]
private lemma integrableOn_image_modelSpace_iff_of_null (G : GeometryKind) {n k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D Z : Set (Fin k → ℝ)}
    (hD : MeasurableSet D) (hZ : MeasurableSet Z) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u)) (hinj : InjOn r (D \ Z))
    (hZ_vol : volume (D ∩ Z) = 0) (hZ_img : μHE[k] (r '' (D ∩ Z)) = 0) (g : ModelSpace G n → E) :
    IntegrableOn g (r '' D) μHE[k] ↔ IntegrableOn
      (fun u ↦ paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u)) D := by
  have himg_ae : (r '' D : Set (ModelSpace G n)) =ᵐ[μHE[k]] r '' (D \ Z) := by
    conv_lhs => rw [(Set.sdiff_union_inter D Z).symm, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_img)
  rw [integrableOn_congr_set_ae himg_ae,
    integrableOn_congr_set_ae (ae_eq_sdiff_of_inter_null hZ_vol)]
  exact integrableOn_image_modelSpace_iff G (hD.diff hZ) hd hinj_d hinj g

/-- A **non-Euclidean Pappus solid** $\mathcal{P}[\mathbf{c}(t), L_t, \theta_t] \subseteq
\mathbb{X}^{m+1}$ ($G \neq \mathrm{.euclidean}$) laminated along an arclength-parametrized $C^1$
centroid curve $\mathbf{c} : [a, b] \to \mathbb{X}^{m+1}$ by hyperplanar sections $L_t$ with
nonnegative mass density $\rho$ and Lebesgue-null singular sets `Z_leaf t` and `Z_solid`. -/
structure NonEuclideanPappusSolid (G : GeometryKind) (m : ℕ) where
  /-- Non-Euclidean geometry assumption ($G \in \{\mathbb{S}, \mathbb{H}\}$). -/
  hG : G ≠ .euclidean
  /-- Left endpoint of the arclength parameter interval $[a, b]$. -/
  a : ℝ
  /-- Right endpoint of the arclength parameter interval $[a, b]$. -/
  b : ℝ
  /-- Interval ordering $a \le b$. -/
  hab : a ≤ b
  /-- Arclength-parametrized centroid curve $\mathbf{c} : \mathbb{R} \to \mathbb{X}^{m+1}$. -/
  c : ℝ → ModelSpace G (m + 1)
  /-- Injectivity of the centroid curve on the open interval $(a, b)$. -/
  hc_inj : InjOn c (Ioo a b)
  /-- Moving $J_{m+2}$-orthonormal basis matrix $[\mathbf{p}, \mathbf{n}_1, \dots, \mathbf{c}]$. -/
  F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ
  /-- Entrywise derivative matrix $F_t'$ of the moving basis along $[a, b]$. -/
  FDeriv : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ
  /-- Differentiability of every entry of $F_t$ within $[a, b]$. -/
  hF_deriv : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s ↦ F s i j) (FDeriv t i j) (Icc a b) t
  /-- Continuity of $F_t'$ on $[a, b]$. -/
  hFDeriv_cont : ContinuousOn FDeriv (Icc a b)
  /-- $J_{m+2}$-orthonormality $(F_t)^T J_{m+2} F_t = J_{m+2}$ for all $t \in [a, b]$. -/
  hF_orth : ∀ t ∈ Icc a b, IsJOrthonormal G (F t)
  /-- Last column of $F_t$ equals $\mathbf{c}(t)$ for all $t \in [a, b]$. -/
  hF_last : ∀ t ∈ Icc a b, colVec (F t) (Fin.last (m + 1)) = (c t).val
  /-- Velocity $\mathbf{t}(t) = \mathbf{c}'(t)$ lies in $T_{\mathbf{c}(t)}\mathbb{X}^{m+1}$. -/
  ht_tan : ∀ t ∈ Icc a b, colVec (FDeriv t) (Fin.last (m + 1)) ∈ tangentSpaceAt (c t)
  /-- Unit-speed arclength normalization $\langle \mathbf{t}(t), \mathbf{t}(t) \rangle = 1$. -/
  ht_unit : ∀ t ∈ Icc a b, ambientBilin G (m + 1) (colVec (FDeriv t) (Fin.last (m + 1)))
    (colVec (FDeriv t) (Fin.last (m + 1))) = 1
  /-- Orientation convention $\langle \mathbf{t}(t), \mathbf{p}(t) \rangle \ge 0$ on $[a, b]$. -/
  hpolar_nonneg : ∀ t ∈ Icc a b,
    0 ≤ ambientBilin G (m + 1) (colVec (FDeriv t) (Fin.last (m + 1))) (colVec (F t) 0)
  /-- Leaf parameter domain $D_t \subseteq \mathbb{R}^m$ for each $t \in \mathbb{R}$. -/
  D : ℝ → Set (Fin m → ℝ)
  /-- Measurability of $\Omega = \{u \mid u_0 \in [a, b] \wedge (u_1, \dots, u_m) \in D_{u_0}\}$. -/
  hΩ_meas : MeasurableSet {u : Fin (m + 1) → ℝ | u 0 ∈ Icc a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)}
  /-- Leaf singular null set $Z_{\mathrm{leaf}}(t) \subseteq \mathbb{R}^m$ for each $t$. -/
  Z_leaf : ℝ → Set (Fin m → ℝ)
  /-- Measurability of $Z_{\mathrm{leaf}}(t)$ for each $t \in (a, b)$. -/
  hZ_leaf_meas : ∀ t ∈ Ioo a b, MeasurableSet (Z_leaf t)
  /-- Leaf singular set has $m$-dimensional Lebesgue measure zero on $D_t$. -/
  hZ_leaf_vol : ∀ t ∈ Ioo a b, volume (D t ∩ Z_leaf t) = 0
  /-- Regularity of $\Phi^m$ on $D_t \setminus Z_{\mathrm{leaf}}(t)$ for $t \in (a, b)$. -/
  hleaf_reg : ∀ t ∈ Ioo a b, ∀ φ ∈ D t \ Z_leaf t, Injective (fderiv ℝ (stdParam G m) φ)
  /-- Injectivity of $\Phi^m$ on $D_t \setminus Z_{\mathrm{leaf}}(t)$ for $t \in (a, b)$. -/
  hleaf_inj : ∀ t ∈ Ioo a b, InjOn (stdParamModel G m) (D t \ Z_leaf t)
  /-- Solid singular null set $Z_{\mathrm{solid}} \subseteq \mathbb{R}^{m+1}$. -/
  Z_solid : Set (Fin (m + 1) → ℝ)
  /-- Measurability of $Z_{\mathrm{solid}}$. -/
  hZ_solid_meas : MeasurableSet Z_solid
  /-- Solid singular set has $(m+1)$-dimensional Lebesgue measure zero on $\Omega$. -/
  hZ_solid_vol : volume
    ({u : Fin (m + 1) → ℝ | u 0 ∈ Icc a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} ∩ Z_solid) = 0
  /-- Regularity of the Pappus parametrization on the interior regular locus. -/
  hsolid_reg : ∀ u ∈ {u : Fin (m + 1) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} \
    Z_solid, Injective (fderiv ℝ (pappusAmbientParam G F) u)
  /-- Injectivity of the Pappus parametrization on the interior regular locus. -/
  hsolid_inj : InjOn (pappusSolidParam hG F)
    ({u : Fin (m + 1) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} \ Z_solid)
  /-- Non-sign-changing normal speed across each regular leaf for $t \in (a, b)$. -/
  hspeed_sign : ∀ t ∈ Ioo a b,
    (∀ φ ∈ D t \ Z_leaf t, 0 ≤ frameNormalSpeed G (F t) (FDeriv t) φ) ∨
      (∀ φ ∈ D t \ Z_leaf t, frameNormalSpeed G (F t) (FDeriv t) φ ≤ 0)
  /-- Nonnegative mass density $\rho : \mathbb{X}^{m+1} \to \mathbb{R}$. -/
  ρ : ModelSpace G (m + 1) → ℝ
  /-- Nonnegativity of $\rho$ on the solid $\mathcal{P}$. -/
  hρ_nonneg : ∀ x ∈ ⋃ t ∈ Icc a b, pappusLeafParam hG (F t) '' D t, 0 ≤ ρ x
  /-- Boundedness of the Pappus solid $\mathcal{P}$ in $\mathbb{X}^{m+1}$. -/
  hsolid_bdd : IsBounded (⋃ t ∈ Icc a b, pappusLeafParam hG (F t) '' D t)
  /-- Integrability of $\rho$ on the solid $\mathcal{P}$ under $\mu_{\mathrm{HE}}[m+1]$. -/
  hρ_solid_int : IntegrableOn ρ (⋃ t ∈ Icc a b, pappusLeafParam hG (F t) '' D t) μHE[m + 1]
  /-- Integrability of $\rho$ on each interior leaf $L_t$ ($t \in (a, b)$). -/
  hρ_leaf_int : ∀ t ∈ Ioo a b, IntegrableOn ρ (pappusLeafParam hG (F t) '' D t) μHE[m]
  /-- Leaf mass-center condition along $(a, b)$. -/
  hleaf_centroid : ∀ (t : ℝ) (ht : t ∈ Ioo a b),
    manifoldIntegralVec G m (pappusLeafParam hG (F t) '' D t) ρ =
      manifoldCenteredMass G m (pappusLeafParam hG (F t) '' D t) ρ
        (fun x hx ↦ hρ_nonneg x (mem_biUnion (Ioo_subset_Icc_self ht) hx)) • (c t).val

namespace NonEuclideanPappusSolid

variable {G : GeometryKind} {m : ℕ} (P : NonEuclideanPappusSolid G m)

/-- Unit velocity vector $\mathbf{t}(t) = \mathbf{c}'(t)$ from the last column of `P.FDeriv t`. -/
def tVec (t : ℝ) : Ambient (m + 1) := colVec (P.FDeriv t) (Fin.last (m + 1))
theorem tVec_def (t : ℝ) : P.tVec t = colVec (P.FDeriv t) (Fin.last (m + 1)) := by rfl
/-- Ambient polar vector $\mathbf{p}(t)$ from column `0` of `P.F t`. -/
def pVec (t : ℝ) : Ambient (m + 1) := colVec (P.F t) 0
theorem pVec_def (t : ℝ) : P.pVec t = colVec (P.F t) 0 := by rfl
/-- Bundled `PolarVector (P.c t)` at `t ∈ Icc P.a P.b`. -/
def polarVec {t : ℝ} (ht : t ∈ Icc P.a P.b) : PolarVector (P.c t) where
  vec := P.pVec t
  mem_tangent := by
    have horth0 : ambientBilin G (m + 1) (P.pVec t) (P.c t).val = 0 := by
      rw [P.pVec_def, ← P.hF_last t ht,
        (isJOrthonormal_iff_cols G (P.F t)).mp (P.hF_orth t ht) 0 (Fin.last (m + 1))]
      exact gramMatrix_apply_of_ne G (Fin.castSucc_ne_last (0 : Fin (m + 1)))
    cases G
    · exact False.elim (P.hG rfl)
    · exact (mem_tangentSpaceAt_spherical (P.c t) (P.pVec t)).mpr horth0
    · exact (mem_tangentSpaceAt_hyperbolic (P.c t) (P.pVec t)).mpr horth0
  unit_bilin := ((isJOrthonormal_iff_cols G (P.F t)).mp (P.hF_orth t ht) 0 0).trans
    (gramMatrix_apply_castSucc_castSucc G 0)
@[simp, grind =] theorem vec_polarVec {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    (P.polarVec ht).vec = P.pVec t := by rfl
/-- Slant cosine $\cos \theta_t = \langle \mathbf{t}(t), \mathbf{p}(t) \rangle$. -/
def cosSlant (t : ℝ) : ℝ := ambientBilin G (m + 1) (P.tVec t) (P.pVec t)
theorem cosSlant_def (t : ℝ) : P.cosSlant t = ambientBilin G (m + 1) (P.tVec t) (P.pVec t) := by rfl
/-- Slant angle $\theta_t = \arccos(\langle \mathbf{t}(t), \mathbf{p}(t) \rangle)$. -/
def slantAngleAt (t : ℝ) : ℝ := Real.arccos (P.cosSlant t)
theorem slantAngleAt_def (t : ℝ) : P.slantAngleAt t = Real.arccos (P.cosSlant t) := by rfl
theorem slantAngleAt_eq_slantAngle {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.slantAngleAt t = slantAngle (P.polarVec ht) (P.tVec t) := by
  rw [slantAngleAt_def, slantAngle_def, P.tVec_def,
    slantCos_eq_abs_ambientBilin (P.polarVec ht) (P.ht_unit t ht), vec_polarVec, P.pVec_def,
    abs_of_nonneg (P.hpolar_nonneg t ht), cosSlant_def, P.tVec_def, P.pVec_def]
@[simp, grind =] theorem cos_slantAngleAt {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    Real.cos (P.slantAngleAt t) = P.cosSlant t := by
  rw [P.slantAngleAt_eq_slantAngle ht, P.tVec_def,
    (cos_slantAngle_eq_abs_ambientBilin (P.polarVec ht) (P.ht_tan t ht) (P.ht_unit t ht)).1,
    vec_polarVec, P.pVec_def, abs_of_nonneg (P.hpolar_nonneg t ht), cosSlant_def, P.tVec_def,
    P.pVec_def]
theorem cosSlant_nonneg {t : ℝ} (ht : t ∈ Icc P.a P.b) : 0 ≤ P.cosSlant t := P.hpolar_nonneg t ht
/-- Connection matrix $\Lambda_t = (F_t)^T J_{m+2} F_t'$ of `P`. -/
def frameConn (t : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  frameConnMatrix G (P.F t) (P.FDeriv t)
theorem frameConn_def (t : ℝ) : P.frameConn t = frameConnMatrix G (P.F t) (P.FDeriv t) := by rfl
/-- Normal speed factor $\sigma(t, \varphi)$ of `P`. -/
def normalSpeed (t : ℝ) (φ : Fin m → ℝ) : ℝ := frameNormalSpeed G (P.F t) (P.FDeriv t) φ
theorem normalSpeed_eq_frameNormalSpeed (t : ℝ) (φ : Fin m → ℝ) :
    P.normalSpeed t φ = frameNormalSpeed G (P.F t) (P.FDeriv t) φ := by rfl
theorem normalSpeed_def (t : ℝ) (φ : Fin m → ℝ) : P.normalSpeed t φ =
    (∑ i : Fin m, frameAlpha G (P.F t) (P.FDeriv t) i * stdParam G m φ i.castSucc) +
      P.cosSlant t * stdParam G m φ (Fin.last m) := by rfl
/-- Adapted leaf parametrization $\varphi \mapsto \mathbf{r}(t, \varphi) \in \mathbb{X}^{m+1}$. -/
def leafParam (t : ℝ) (φ : Fin m → ℝ) : ModelSpace G (m + 1) := pappusLeafParam P.hG (P.F t) φ
theorem leafParam_def (t : ℝ) (φ : Fin m → ℝ) :
    P.leafParam t φ = pappusLeafParam P.hG (P.F t) φ := by rfl
/-- Hyperplanar section $L_t \subseteq \mathbb{X}^{m+1}$ (`∅` outside `[a, b]`). -/
def leaf (t : ℝ) : Set (ModelSpace G (m + 1)) := by
  classical exact if t ∈ Icc P.a P.b then P.leafParam t '' P.D t else ∅
theorem leaf_of_mem_Icc {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.leaf t = P.leafParam t '' P.D t := by classical simp [leaf, ht]
theorem leaf_of_notMem_Icc {t : ℝ} (ht : t ∉ Icc P.a P.b) : P.leaf t = ∅ := by
  classical simp [leaf, ht]
/-- Every leaf $L_t$ ($t \in [a, b]$) lies in $\mathbb{X}^m_{\mathbf{p}(t), \mathbf{c}(t)}$. -/
theorem leaf_subset_hyperplaneAt {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.leaf t ⊆ hyperplaneAt P.hG (P.polarVec ht) := by
  rw [P.leaf_of_mem_Icc ht]; rintro _ ⟨φ, _, rfl⟩
  rw [leafParam_def, pappusLeafParam_eq_hyperplaneParamModel P.hG (P.hF_orth t ht)
    ((P.hF_last t ht) ▸ (P.c t).property)]
  exact hyperplaneParamModel_mem_hyperplaneAt P.hG (P.polarVec ht) (P.hF_orth t ht) rfl
    (P.hF_last t ht) φ
/-- Parameter domain $\Omega \subseteq \mathbb{R}^{m+1}$ of the Pappus solid. -/
def solidDomain : Set (Fin (m + 1) → ℝ) :=
  {u | u 0 ∈ Icc P.a P.b ∧ (fun i ↦ u i.succ) ∈ P.D (u 0)}
theorem solidDomain_def :
    P.solidDomain = {u | u 0 ∈ Icc P.a P.b ∧ (fun i ↦ u i.succ) ∈ P.D (u 0)} := by rfl
/-- Model-space parametrization `u ↦ pappusSolidParam P.hG P.F u` of `P`. -/
def pappusParam (u : Fin (m + 1) → ℝ) : ModelSpace G (m + 1) := pappusSolidParam P.hG P.F u
theorem pappusParam_def (u : Fin (m + 1) → ℝ) :
    P.pappusParam u = pappusSolidParam P.hG P.F u := by rfl
/-- The Pappus solid $\mathcal{P} = \bigcup_{t \in [a, b]} L_t \subseteq \mathbb{X}^{m+1}$. -/
def solid : Set (ModelSpace G (m + 1)) := ⋃ t ∈ Icc P.a P.b, P.leafParam t '' P.D t
theorem solid_def : P.solid = ⋃ t ∈ Icc P.a P.b, P.leafParam t '' P.D t := by rfl
theorem solid_eq_biUnion_leaf : P.solid = ⋃ t ∈ Icc P.a P.b, P.leaf t := by
  rw [solid_def]; exact iUnion₂_congr fun t ht ↦ (P.leaf_of_mem_Icc ht).symm
theorem solid_eq_image_solidDomain : P.solid = P.pappusParam '' P.solidDomain := by
  ext x; rw [solid_def, P.solidDomain_def]
  simp only [mem_iUnion, mem_image, pappusParam_def, pappusSolidParam_def, leafParam_def]
  exact ⟨by rintro ⟨t, ht, φ, hφ, rfl⟩; exact ⟨Fin.cons t φ, ⟨by simpa using ht, by simpa using hφ⟩,
    by simp⟩, by rintro ⟨u, ⟨hu0, hus⟩, rfl⟩; exact ⟨u 0, hu0, fun i ↦ u i.succ, hus, rfl⟩⟩
theorem leaf_subset_solid (t : ℝ) : P.leaf t ⊆ P.solid := by
  by_cases ht : t ∈ Icc P.a P.b
  · rw [P.leaf_of_mem_Icc ht, solid_def]
    exact subset_biUnion_of_mem (u := fun s ↦ P.leafParam s '' P.D s) ht
  · rw [P.leaf_of_notMem_Icc ht]; exact empty_subset _
theorem rho_nonneg_leaf (t : ℝ) : ∀ x ∈ P.leaf t, 0 ≤ P.ρ x :=
  fun x hx ↦ P.hρ_nonneg x (P.leaf_subset_solid t hx)
/-- Measurability of $D_t$ for every $t \in [a, b]$, deduced as a slice of `P.hΩ_meas`. -/
theorem measurableSet_D {t : ℝ} (ht : t ∈ Icc P.a P.b) : MeasurableSet (P.D t) := by
  rw [show P.D t = (fun φ : Fin m → ℝ ↦ (Fin.cons t φ : Fin (m + 1) → ℝ)) ⁻¹' P.solidDomain by
    ext φ; simp [solidDomain_def, mem_Icc.mp ht]]
  exact P.hΩ_meas.preimage
    (measurable_pi_iff.mpr fun k ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) k)
/-- Equivalence between the vector leaf-centroid identity and `[F(L_t)] = c(t)` (`F(L_t) ≠ 0`). -/
theorem leaf_centroid_iff_toModelSpace (t : ℝ) :
    (manifoldMassVec G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)).vec =
        manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) • (P.c t).val ↔
      ∀ hne : manifoldMassVec G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) ≠ 0,
        (manifoldMassVec G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)).toModelSpace hne = P.c t := by
  rw [manifoldCenteredMass_def]; refine ⟨fun hvec hne ↦ ModelSpace.ext ?_, fun hpt ↦ ?_⟩
  · rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hne, hvec, smul_smul,
      inv_mul_cancel₀ ((manifoldMassVec G m (P.leaf t) P.ρ
        (P.rho_nonneg_leaf t)).mass_pos_iff.mpr hne).ne', one_smul]
  · by_cases hne : manifoldMassVec G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) = 0
    · rw [hne, MaterialVec.vec_zero, MaterialVec.mass_zero, zero_smul]
    · rw [(manifoldMassVec G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)).vec_eq_mass_smul_pointVec,
        ← MaterialVec.val_toModelSpace hne, hpt hne]
/-- Induced 1D density $\tilde{\rho}$ along the centroid curve $\mathbf{c}([a, b])$. -/
def curveDensity (x : ModelSpace G (m + 1)) : ℝ := by
  classical
  exact if h : ∃ t ∈ Ioo P.a P.b, P.c t = x then
    manifoldCenteredMass G m (P.leaf (Classical.choose h)) P.ρ
      (P.rho_nonneg_leaf (Classical.choose h)) * P.cosSlant (Classical.choose h)
  else if h' : ∃ t ∈ Icc P.a P.b, P.c t = x then
    manifoldCenteredMass G m (P.leaf (Classical.choose h')) P.ρ
      (P.rho_nonneg_leaf (Classical.choose h')) * P.cosSlant (Classical.choose h')
  else 0
theorem curveDensity_c_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    P.curveDensity (P.c t) =
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  classical
  have hex : ∃ s ∈ Ioo P.a P.b, P.c s = P.c t := ⟨t, ht, rfl⟩
  simp only [curveDensity, hex, ↓reduceDIte]
  exact congrArg (fun s ↦ manifoldCenteredMass G m (P.leaf s) P.ρ (P.rho_nonneg_leaf s) *
    P.cosSlant s) (P.hc_inj (Classical.choose_spec hex).1 ht (Classical.choose_spec hex).2)

private lemma leaf_coord_integrable_and_integral {t : ℝ} (ht : t ∈ Ioo P.a P.b)
    (k : Fin (m + 1)) :
    IntegrableOn (fun φ ↦ P.ρ (P.leafParam t φ) * stdParam G m φ k *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ)) (P.D t) volume ∧
    ∫ φ in P.D t, P.ρ (P.leafParam t φ) * stdParam G m φ k *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) =
      if k = Fin.last m then manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)
      else 0 := by
  have ht_cc : t ∈ Icc P.a P.b := Ioo_subset_Icc_self ht
  have hF := P.hF_orth t ht_cc
  have hval_pt (φ) : (P.leafParam t φ).val = hyperplaneParam G (P.F t) φ := by
    rw [P.leafParam_def]; exact val_pappusLeafParam_of_isJOrthonormal P.hG hF
      ((P.hF_last t ht_cc) ▸ (P.c t).property) φ
  have hval_eq : (fun φ ↦ (P.leafParam t φ).val) = hyperplaneParam G (P.F t) := funext hval_pt
  have hcontDiff : ContDiff ℝ 1 (fun φ ↦ (P.leafParam t φ).val) := by
    rw [hval_eq, hyperplaneParam_eq_embedLeafCLM]
    exact ((embedLeafCLM (P.F t)).contDiff.comp (contDiff_stdParam G m)).of_le le_top
  have hZ_img := euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_contDiff hcontDiff
    (P.hZ_leaf_vol t ht)
  have hd_leaf : ∀ φ ∈ P.D t \ P.Z_leaf t, DifferentiableAt ℝ (fun v ↦ (P.leafParam t v).val) φ :=
    fun φ _ ↦ hcontDiff.differentiable one_ne_zero φ
  have hinj_d_leaf : ∀ φ ∈ P.D t \ P.Z_leaf t,
      Injective (fderiv ℝ (fun v ↦ (P.leafParam t v).val) φ) := fun φ hφ ↦ by
    rw [hval_eq, hyperplaneParam_eq_embedLeafCLM,
      fderiv_comp φ (embedLeafCLM (P.F t)).differentiableAt
        ((contDiff_stdParam G m).differentiable (by simp) φ), ContinuousLinearMap.fderiv]
    exact (embedLeafCLM_injective hF).comp (P.hleaf_reg t ht φ hφ)
  have hinj_leaf : InjOn (P.leafParam t) (P.D t \ P.Z_leaf t) := fun φ₁ h₁ φ₂ h₂ heq ↦ by
    have hval := congrArg ModelSpace.val heq
    rw [hval_pt φ₁, hval_pt φ₂, congrFun (hyperplaneParam_eq_embedLeafCLM G (P.F t)) φ₁,
      congrFun (hyperplaneParam_eq_embedLeafCLM G (P.F t)) φ₂] at hval
    exact P.hleaf_inj t ht h₁ h₂ (ModelSpace.ext (by simpa using embedLeafCLM_injective hF hval))
  have hL_eq : P.leaf t = P.leafParam t '' P.D t := P.leaf_of_mem_Icc ht_cc
  have hLP_eq : P.leafParam t = pappusLeafParam P.hG (P.F t) := funext (P.leafParam_def t)
  have hvec_int_L : IntegrableOn (fun x ↦ P.ρ x • x.val) (P.leafParam t '' P.D t) μHE[m] := by
    rw [← hL_eq]; exact integrableOn_smul_val_of_isBounded
      (P.hsolid_bdd.subset (P.leaf_subset_solid t))
      (by rw [hL_eq, hLP_eq]; exact P.hρ_leaf_int t ht)
  have hvec_int_D := (integrableOn_image_modelSpace_iff_of_null G (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img
    (fun x ↦ P.ρ x • x.val)).mp hvec_int_L
  have hvec_eq := setIntegral_image_modelSpace_eq_of_null G (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img
    (fun x ↦ P.ρ x • x.val)
  rw [show ∫ x in P.leafParam t '' P.D t, P.ρ x • x.val ∂μHE[m] =
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) • (P.c t).val by
    rw [← manifoldIntegralVec_def, hLP_eq, P.hleaf_centroid t ht, manifoldCenteredMass_def,
      manifoldCenteredMass_def]; congr 2; exact MaterialVec.ext (by simp [hL_eq, hLP_eq])]
    at hvec_eq
  let ck (r : Fin (m + 1)) : ℝ := if r = Fin.last m then deltaSign G else 1
  let ek (s : Fin (m + 2)) : Fin (m + 2) → ℝ := Pi.single (M := fun _ ↦ ℝ) s 1
  let Lk : Ambient (m + 1) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (ck k • (ambientBilin G (m + 1)).flip (colVec (P.F t) k.succ))
  have hLk_leaf (φ : Fin m → ℝ) : Lk (P.leafParam t φ).val = stdParam G m φ k := by
    change ck k * ambientBilin G (m + 1) (P.leafParam t φ).val (colVec (P.F t) k.succ) = _
    rw [hval_pt φ, hyperplaneParam_def, show colVec (P.F t) k.succ =
      WithLp.toLp 2 (P.F t *ᵥ ek k.succ) by ext r; simp [colVec_apply, ek, Matrix.mulVec_single]]
    change ck k * ambientBilin G (m + 1)
      (WithLp.toLp 2 (P.F t *ᵥ WithLp.ofLp (WithLp.toLp 2
        (Fin.cons 0 (WithLp.ofLp (stdParam G m φ))))))
      (WithLp.toLp 2 (P.F t *ᵥ WithLp.ofLp (WithLp.toLp 2 (ek k.succ)))) = _
    rw [ambientBilin_mulVec_of_isJOrthonormal hF, ambientBilin_eq_dotProduct_mulVec]
    simp only [ek, single_dotProduct, one_mul]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k.succ (fun s _ hsk ↦ by
      rw [gramMatrix_apply_of_ne G hsk.symm, zero_mul]) (by simp), Fin.cons_succ,
      gramMatrix_succ_succ]
    exact Fin.lastCases (by simp [ck, ← mul_assoc, deltaSign_mul_self])
      (fun i ↦ by simp [ck, Fin.castSucc_ne_last i]) k
  have hLk_c : Lk (P.c t).val = if k = Fin.last m then 1 else 0 := by
    change ck k * ambientBilin G (m + 1) (P.c t).val (colVec (P.F t) k.succ) = _
    rw [← P.hF_last t ht_cc, (isJOrthonormal_iff_cols G (P.F t)).mp hF (Fin.last (m + 1)) k.succ,
      ← Fin.succ_last, gramMatrix_succ_succ]
    exact Fin.lastCases (by simp [ck, deltaSign_mul_self])
      (fun i ↦ by simp [ck, Fin.castSucc_ne_last i,
        gramMatrix_apply_of_ne G (Fin.castSucc_ne_last i).symm]) k
  have hcomp_eq : (fun φ ↦ P.ρ (P.leafParam t φ) * stdParam G m φ k *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ)) =
      fun φ ↦ Lk (paramVolumeElem G (jacobianMatrix (fun v ↦ (P.leafParam t v).val) φ) •
        (P.ρ (P.leafParam t φ) • (P.leafParam t φ).val)) := by
    ext φ; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hLk_leaf, hval_eq,
      paramVolumeElem_hyperplaneParam hF φ]; ring
  refine ⟨hcomp_eq ▸ Lk.integrable_comp hvec_int_D, ?_⟩
  rw [hcomp_eq, Lk.integral_comp_comm hvec_int_D, ← hvec_eq, map_smul, hLk_c, smul_eq_mul]
  split_ifs <;> ring

/-- **First leaf coordinate-integral identity** ($\int_{D_t} \rho f_i \mathrm{d}V_m = 0$). -/
theorem leaf_integral_stdParam_castSucc_eq_zero {t : ℝ} (ht : t ∈ Ioo P.a P.b) (i : Fin m) :
    ∫ φ in P.D t, P.ρ (P.leafParam t φ) * stdParam G m φ i.castSucc *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) = 0 := by
  simpa [Fin.castSucc_ne_last i] using (P.leaf_coord_integrable_and_integral ht i.castSucc).2
/-- **Last leaf coordinate-integral identity** ($\int_{D_t} \rho f_{m+1} \mathrm{d}V_m =
m_{\mathrm{cen}}(L_t, \rho)$). -/
theorem leaf_integral_stdParam_last_eq_centeredMass {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    ∫ φ in P.D t, P.ρ (P.leafParam t φ) * stdParam G m φ (Fin.last m) *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) =
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) := by
  simpa using (P.leaf_coord_integrable_and_integral ht (Fin.last m)).2
/-- Unified piecewise leaf coordinate-integral formula for any `k : Fin (m + 1)`. -/
theorem leaf_integral_stdParam_eq {t : ℝ} (ht : t ∈ Ioo P.a P.b) (k : Fin (m + 1)) :
    ∫ φ in P.D t, P.ρ (P.leafParam t φ) * stdParam G m φ k *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) =
      if k = Fin.last m then manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)
      else 0 := (P.leaf_coord_integrable_and_integral ht k).2
/-- Weighted normal-speed integral across an interior leaf $L_t$ ($t \in (a, b)$). -/
theorem leaf_integral_abs_normalSpeed_eq {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    ∫ φ in P.D t, P.ρ (P.leafParam t φ) * |P.normalSpeed t φ| *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) =
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  have ht_cc : t ∈ Icc P.a P.b := Ioo_subset_Icc_self ht
  let f_signed (φ : Fin m → ℝ) : ℝ :=
    P.ρ (P.leafParam t φ) * P.normalSpeed t φ * paramVolumeElem G (jacobianMatrix (stdParam G m) φ)
  have hf_expand : f_signed = fun φ ↦
      (∑ i : Fin m, frameAlpha G (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t φ) * stdParam G m φ i.castSucc *
          paramVolumeElem G (jacobianMatrix (stdParam G m) φ))) +
      P.cosSlant t * (P.ρ (P.leafParam t φ) * stdParam G m φ (Fin.last m) *
        paramVolumeElem G (jacobianMatrix (stdParam G m) φ)) := by
    ext φ; dsimp only [f_signed]; rw [P.normalSpeed_def, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have hsum (s : Finset (Fin m)) :
      IntegrableOn (fun φ ↦ ∑ i ∈ s, frameAlpha G (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t φ) * stdParam G m φ i.castSucc *
          paramVolumeElem G (jacobianMatrix (stdParam G m) φ))) (P.D t) volume ∧
      ∫ φ in P.D t, (∑ i ∈ s, frameAlpha G (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t φ) * stdParam G m φ i.castSucc *
          paramVolumeElem G (jacobianMatrix (stdParam G m) φ))) = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hi_int := (P.leaf_coord_integrable_and_integral ht i.castSucc).1.const_mul
          (frameAlpha G (P.F t) (P.FDeriv t) i)
        exact ⟨hi_int.add ih.1, by rw [integral_add hi_int ih.1, ih.2, add_zero, integral_const_mul,
          P.leaf_integral_stdParam_castSucc_eq_zero ht i, mul_zero]⟩
  have hsigned_val : ∫ φ in P.D t, f_signed φ =
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
    rw [hf_expand, integral_add (hsum Finset.univ).1
      ((P.leaf_coord_integrable_and_integral ht (Fin.last m)).1.const_mul (P.cosSlant t)),
      (hsum Finset.univ).2, zero_add, integral_const_mul,
      P.leaf_integral_stdParam_last_eq_centeredMass ht, mul_comm]
  have hdom_ae := ae_eq_sdiff_of_inter_null (P.hZ_leaf_vol t ht)
  have hDm := (P.measurableSet_D ht_cc).diff (P.hZ_leaf_meas t ht)
  have hnonneg_lhs : 0 ≤ ∫ φ in P.D t \ P.Z_leaf t, P.ρ (P.leafParam t φ) * |P.normalSpeed t φ| *
      paramVolumeElem G (jacobianMatrix (stdParam G m) φ) :=
    setIntegral_nonneg hDm fun φ hφ ↦ mul_nonneg (mul_nonneg (P.rho_nonneg_leaf t _
      (P.leaf_of_mem_Icc ht_cc ▸ mem_image_of_mem _ hφ.1)) (abs_nonneg _))
      (paramVolumeElem_nonneg _ _)
  rcases P.hspeed_sign t ht with hpos | hneg
  · exact (setIntegral_congr_set hdom_ae).trans <| (setIntegral_congr_fun hDm fun φ hφ ↦ by
      dsimp only [f_signed]; rw [P.normalSpeed_eq_frameNormalSpeed, abs_of_nonneg (hpos φ hφ)]
    ).trans <| (setIntegral_congr_set hdom_ae).symm.trans hsigned_val
  · have heq_neg : ∫ φ in P.D t \ P.Z_leaf t, P.ρ (P.leafParam t φ) * |P.normalSpeed t φ| *
        paramVolumeElem G (jacobianMatrix (stdParam G m) φ) =
        -(manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t) := by
      rw [setIntegral_congr_fun hDm fun φ hφ ↦ show _ = -f_signed φ by
          dsimp only [f_signed]; rw [P.normalSpeed_eq_frameNormalSpeed,
            abs_of_nonpos (hneg φ hφ)]; ring,
        integral_neg f_signed, ← setIntegral_congr_set hdom_ae, hsigned_val]
    have hrhs_nonneg := mul_nonneg (manifoldCenteredMass_nonneg (k := m) (P.rho_nonneg_leaf t))
      (P.cosSlant_nonneg ht_cc)
    rw [setIntegral_congr_set hdom_ae, heq_neg,
      show manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t = 0 by
        linarith, neg_zero]

/-! ### 5. Non-Euclidean Pappus' Centroid Theorem -/

/-- Interior differentiability `HasDerivAt` of every entry of `P.F` on `(a, b)`. -/
theorem hasDerivAt_F {t : ℝ} (ht : t ∈ Ioo P.a P.b) (i j : Fin (m + 2)) :
    HasDerivAt (fun s ↦ P.F s i j) (P.FDeriv t i j) t :=
  (P.hF_deriv t (Ioo_subset_Icc_self ht) i j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
/-- Skew-symmetry $(\Lambda_t)^T = -\Lambda_t$ of `P.frameConn t` on `(a, b)`. -/
theorem transpose_frameConn {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    (P.frameConn t)ᵀ = -P.frameConn t :=
  transpose_frameConnMatrix ht (isOpen_Ioo.uniqueDiffWithinAt ht)
    (fun s hs ↦ P.hF_orth s (Ioo_subset_Icc_self hs))
    (fun i j ↦ (P.hF_deriv t (Ioo_subset_Icc_self ht) i j).mono Ioo_subset_Icc_self)
/-- Moving-frame differential equation $F_t' = F_t J_{m+2} \Lambda_t$ on `[a, b]`. -/
theorem frameDeriv_eq {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.FDeriv t = P.F t * gramMatrix G (m + 1) * P.frameConn t :=
  frameDeriv_eq_mul_gramMatrix_mul_frameConnMatrix (P.hF_orth t ht)

private lemma volume_coord_zero_eq_zero {k : ℕ} (c₀ : ℝ) :
    volume {u : Fin (k + 1) → ℝ | u 0 = c₀} = 0 := by
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hmp := MeasurePreserving.symm e0 (volume_preserving_piFinSuccAbove _ 0)
  rw [← hmp.measure_preimage_equiv, show e0.symm ⁻¹' {u | u 0 = c₀} = {c₀} ×ˢ univ by
    ext ⟨t, φ⟩; simp [e0], Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
    zero_mul]
private lemma exists_lipschitz_and_bound_F :
    ∃ K B : ℝ≥0, (∀ i k, LipschitzOnWith K (fun s ↦ P.F s i k) (Icc P.a P.b)) ∧
      (∀ t ∈ Icc P.a P.b, ∀ i k, ‖P.F t i k‖ ≤ B) := by
  have hcF' : ContinuousOn (fun t (p : Fin (m + 2) × Fin (m + 2)) ↦ P.FDeriv t p.1 p.2)
      (Icc P.a P.b) := continuousOn_pi.mpr fun p ↦ ((continuous_apply p.2).comp (continuous_apply
    p.1 : Continuous fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦ M p.1)).comp_continuousOn
      P.hFDeriv_cont
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcF'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t
      (p : Fin (m + 2) × Fin (m + 2)) ↦ P.F t p.1 p.2) <|
    continuousOn_pi.mpr fun p t ht ↦ (P.hF_deriv t ht p.1 p.2).continuousWithinAt
  refine ⟨Real.toNNReal M', Real.toNNReal M, fun i k ↦
    (convex_Icc P.a P.b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ P.hF_deriv t ht i k) fun t ht ↦ ?_, fun t ht i k ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact ((norm_le_pi_norm (fun p : Fin (m + 2) × Fin (m + 2) ↦ P.FDeriv t p.1 p.2)
      (i, k)).trans (hM' t ht)).trans (le_max_left _ _)
  · rw [Real.coe_toNNReal']
    exact ((norm_le_pi_norm (fun p : Fin (m + 2) × Fin (m + 2) ↦ P.F t p.1 p.2)
      (i, k)).trans (hM t ht)).trans (le_max_left _ _)
private lemma hausdorffMeasure_pappusParam_eq_zero_of_null {Z : Set (Fin (m + 1) → ℝ)}
    (hZ : volume (P.solidDomain ∩ Z) = 0) :
    μHE[m + 1] (P.pappusParam '' (P.solidDomain ∩ Z)) = 0 := by
  obtain ⟨K_F, B_F, hKF, hBF⟩ := P.exists_lipschitz_and_bound_F
  let e : (Fin (m + 2) → ℝ) →L[ℝ] Ambient (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 2) ↦ ℝ)).symm.toContinuousLinearMap
  let τ (u : Fin (m + 1) → ℝ) : Fin m → ℝ := fun j ↦ u j.succ
  rw [show P.pappusParam '' (P.solidDomain ∩ Z) =
      ⋃ N : ℕ, P.pappusParam '' ((P.solidDomain ∩ Z) ∩ Metric.closedBall 0 N) by
    ext x; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨by rintro ⟨u, hu, rfl⟩; obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖; exact ⟨N, u, ⟨hu, hN⟩, rfl⟩,
      by rintro ⟨_, u, ⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩⟩]
  refine measure_iUnion_null fun N ↦ ?_
  let B_N : Set (Fin m → ℝ) := Metric.closedBall 0 N
  let S_N : Set (Fin (m + 1) → ℝ) := {u | u 0 ∈ Icc P.a P.b ∧ τ u ∈ B_N}
  have hc_std := contDiff_stdParam G m
  obtain ⟨M_d, hM_d⟩ := (isCompact_closedBall (0 : Fin m → ℝ) N).exists_bound_of_continuousOn
    (hc_std.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M_s, hM_s⟩ := (isCompact_closedBall (0 : Fin m → ℝ) N).exists_bound_of_continuousOn
    (continuous_stdParam G m).continuousOn
  let K_s : ℝ≥0 := Real.toNNReal M_d; let B_s : ℝ≥0 := Real.toNNReal M_s
  have hlip_s : LipschitzOnWith K_s (stdParam G m) B_N :=
    (convex_closedBall (0 : Fin m → ℝ) N).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun φ _ ↦ hc_std.differentiable (by simp) φ) fun φ hφ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hM_d φ hφ).trans (le_max_left _ _)
  let g (u : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ := Fin.cons 0 (WithLp.ofLp (stdParam G m (τ u)))
  have hg_bd : ∀ u ∈ S_N, ∀ k, ‖g u k‖ ≤ B_s := fun u hu k ↦ Fin.cases (by simp [g]) (fun a ↦ by
    simp only [g, Fin.cons_succ]; rw [Real.coe_toNNReal']
    exact ((PiLp.norm_apply_le (stdParam G m (τ u)) a).trans (hM_s _ hu.2)).trans
      (le_max_left _ _)) k
  have hg_lip : ∀ u ∈ S_N, ∀ v ∈ S_N, ∀ k, ‖g u k - g v k‖ ≤ K_s * dist u v :=
    fun u hu v hv k ↦ Fin.cases (by simp only [g, Fin.cons_zero, sub_self, norm_zero]; positivity)
      (fun a ↦ by
        simp only [g, Fin.cons_succ]
        have htail : dist (τ u) (τ v) ≤ dist u v :=
          dist_pi_le_iff dist_nonneg |>.mpr fun j ↦ dist_le_pi_dist u v j.succ
        have hd_std : ‖stdParam G m (τ u) - stdParam G m (τ v)‖ ≤ K_s * dist (τ u) (τ v) := by
          rw [← dist_eq_norm]; exact hlip_s.dist_le_mul _ hu.2 _ hv.2
        exact (PiLp.norm_apply_le (stdParam G m (τ u) - stdParam G m (τ v)) a).trans
          (hd_std.trans (mul_le_mul_of_nonneg_left htail K_s.2))) k
  let C_raw : ℝ≥0 := (m + 2 : ℝ≥0) * (B_F * K_s + K_F * B_s)
  have hraw_lip : LipschitzOnWith C_raw (fun u ↦ P.F (u 0) *ᵥ g u) S_N :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ dist_pi_le_iff (by positivity) |>.mpr fun i ↦ by
      have hF_uv (k) : ‖P.F (u 0) i k - P.F (v 0) i k‖ ≤ K_F * dist u v := by
        rw [← dist_eq_norm]; exact ((hKF i k).dist_le_mul _ hu.1 _ hv.1).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K_F.2)
      calc dist ((P.F (u 0) *ᵥ g u) i) ((P.F (v 0) *ᵥ g v) i)
          = ‖∑ k : Fin (m + 2), (P.F (u 0) i k * g u k - P.F (v 0) i k * g v k)‖ := by
            rw [dist_eq_norm]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        _ ≤ ∑ _k : Fin (m + 2), ((B_F : ℝ) * (K_s * dist u v) + (K_F * dist u v) * B_s) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
              rw [show P.F (u 0) i k * g u k - P.F (v 0) i k * g v k = P.F (u 0) i k *
                (g u k - g v k) + (P.F (u 0) i k - P.F (v 0) i k) * g v k by ring]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul]; exact mul_le_mul (hBF _ hu.1 i k) (hg_lip u hu v hv k)
                  (norm_nonneg _) B_F.2
              · rw [norm_mul]; exact mul_le_mul (hF_uv k) (hg_bd v hv k) (norm_nonneg _)
                  (by positivity)
        _ = (C_raw : ℝ) * dist u v := by
            simp [C_raw, Finset.sum_const, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast]; ring
  have heq_val (u) (hu : u ∈ S_N) : (P.pappusParam u).val = e (P.F (u 0) *ᵥ g u) := by
    rw [P.pappusParam_def, pappusSolidParam_def, val_pappusLeafParam_of_isJOrthonormal P.hG
      (P.hF_orth (u 0) hu.1) ((P.hF_last (u 0) hu.1) ▸ (P.c (u 0)).property), hyperplaneParam_def]
    ext i; simp [e, g]; rfl
  have hval_lip : LipschitzOnWith (‖e‖₊ * C_raw) (fun u ↦ (P.pappusParam u).val) S_N :=
    fun u hu v hv ↦ by dsimp only; rw [heq_val u hu, heq_val v hv]; exact
      ((ContinuousLinearMap.lipschitzWith e).comp_lipschitzOnWith hraw_lip) hu hv
  have hsub : (P.solidDomain ∩ Z) ∩ Metric.closedBall 0 N ⊆ S_N := fun u ⟨⟨huD, _⟩, huB⟩ ↦
    ⟨huD.1, mem_closedBall_zero_iff.mpr <| pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N) |>.mpr
      fun j ↦ (norm_le_pi_norm u j.succ).trans (mem_closedBall_zero_iff.mp huB)⟩
  exact euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith hval_lip hsub
    (measure_mono_null inter_subset_left hZ)
private lemma solid_fubini_core :
    IntervalIntegrable
      (fun t ↦ manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t)
      volume P.a P.b ∧
    manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  let τ (u : Fin (m + 1) → ℝ) : Fin m → ℝ := fun i ↦ u i.succ
  let Ω_int : Set (Fin (m + 1) → ℝ) := {u | u 0 ∈ Ioo P.a P.b ∧ τ u ∈ P.D (u 0)}
  let Z_tot : Set (Fin (m + 1) → ℝ) := P.Z_solid ∪ ({u | u 0 = P.a} ∪ {u | u 0 = P.b})
  have hZ_tot_meas : MeasurableSet Z_tot := P.hZ_solid_meas.union
    (((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq (continuous_apply 0) continuous_const)).measurableSet)
  have hZ_tot_vol : volume (P.solidDomain ∩ Z_tot) = 0 := by
    rw [inter_union_distrib_left]; exact measure_union_null P.hZ_solid_vol (measure_mono_null
      inter_subset_right (measure_union_null (volume_coord_zero_eq_zero P.a)
        (volume_coord_zero_eq_zero P.b)))
  have hZ_tot_img := P.hausdorffMeasure_pappusParam_eq_zero_of_null hZ_tot_vol
  have hsdiff_eq : P.solidDomain \ Z_tot = Ω_int \ P.Z_solid := by
    ext u; simp only [solidDomain_def, Ω_int, Z_tot, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, hD⟩, hn⟩ ↦ ⟨⟨⟨lt_of_le_of_ne h1 (Ne.symm fun h ↦ hn (Or.inr (Or.inl h))),
      lt_of_le_of_ne h2 fun h ↦ hn (Or.inr (Or.inr h))⟩, hD⟩, fun hZ ↦ hn (Or.inl hZ)⟩,
      fun ⟨⟨⟨h1, h2⟩, hD⟩, hnZ⟩ ↦ ⟨⟨⟨h1.le, h2.le⟩, hD⟩, by
        rintro (hZ | ha | hb); exacts [hnZ hZ, h1.ne' ha, h2.ne hb]⟩⟩
  have hev_at (u) (hu : u ∈ Ω_int) :
      (fun v ↦ (P.pappusParam v).val) =ᶠ[𝓝 u] pappusAmbientParam G P.F := by
    filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hu.1.1 hu.1.2)] with v hv
    rw [P.pappusParam_def, pappusSolidParam_def, val_pappusLeafParam_of_isJOrthonormal P.hG
      (P.hF_orth (v 0) hv) ((P.hF_last (v 0) hv) ▸ (P.c (v 0)).property), pappusAmbientParam_def]
  have hd_solid : ∀ u ∈ P.solidDomain \ Z_tot,
      DifferentiableAt ℝ (fun v ↦ (P.pappusParam v).val) u := fun u hu ↦ by
    rw [hsdiff_eq] at hu; exact (hev_at u hu.1).differentiableAt_iff.mpr (Fin.cons_self_tail u ▸
      differentiableAt_pappusAmbientParam G
        (fun i k ↦ (P.hasDerivAt_F hu.1.1 i k).differentiableAt) _)
  have hinj_d_solid : ∀ u ∈ P.solidDomain \ Z_tot,
      Injective (fderiv ℝ (fun v ↦ (P.pappusParam v).val) u) := fun u hu ↦ by
    rw [hsdiff_eq] at hu; rw [(hev_at u hu.1).fderiv_eq]; exact P.hsolid_reg u hu
  have hinj_solid : InjOn P.pappusParam (P.solidDomain \ Z_tot) := by
    rw [hsdiff_eq, show P.pappusParam = pappusSolidParam P.hG P.F from funext P.pappusParam_def]
    exact P.hsolid_inj
  have hΩ_meas' : MeasurableSet P.solidDomain := P.hΩ_meas
  have hρ_img_int : IntegrableOn P.ρ (P.pappusParam '' P.solidDomain) μHE[m + 1] :=
    P.solid_eq_image_solidDomain ▸ P.hρ_solid_int
  have hpull_int := (integrableOn_image_modelSpace_iff_of_null G hΩ_meas' hZ_tot_meas hd_solid
    hinj_d_solid hinj_solid hZ_tot_vol hZ_tot_img P.ρ).mp hρ_img_int
  have hpull_eq := setIntegral_image_modelSpace_eq_of_null G hΩ_meas' hZ_tot_meas hd_solid
    hinj_d_solid hinj_solid hZ_tot_vol hZ_tot_img P.ρ
  let H_clean (u : Fin (m + 1) → ℝ) : ℝ := P.ρ (P.leafParam (u 0) (τ u)) *
    |P.normalSpeed (u 0) (τ u)| * paramVolumeElem G (jacobianMatrix (stdParam G m) (τ u))
  have hdom_ae := ae_eq_sdiff_of_inter_null hZ_tot_vol
  have hint_ae : (Ω_int : Set (Fin (m + 1) → ℝ)) =ᵐ[volume] Ω_int \ P.Z_solid :=
    ae_eq_sdiff_of_inter_null (measure_mono_null (fun u (hu : u ∈ Ω_int ∩ P.Z_solid) ↦
      (⟨⟨Ioo_subset_Icc_self hu.1.1, hu.1.2⟩, hu.2⟩ : u ∈ P.solidDomain ∩ P.Z_solid))
      P.hZ_solid_vol)
  have hfun_eq : ∀ u ∈ P.solidDomain \ Z_tot,
      paramVolumeElem G (jacobianMatrix (fun v ↦ (P.pappusParam v).val) u) •
        P.ρ (P.pappusParam u) = H_clean u := fun u hu ↦ by
    rw [hsdiff_eq] at hu
    have hjac : jacobianMatrix (fun v ↦ (P.pappusParam v).val) u =
        jacobianMatrix (pappusAmbientParam G P.F) (Fin.cons (u 0) (τ u)) := by
      rw [show τ u = Fin.tail u from rfl, Fin.cons_self_tail u]
      exact jacobianMatrix_eq_of_eventuallyEq (hev_at u hu.1)
    rw [smul_eq_mul, hjac, paramVolumeElem_pappusAmbientParam_cons P.hG
      (P.hF_orth (u 0) (Ioo_subset_Icc_self hu.1.1)) (fun i k ↦ P.hasDerivAt_F hu.1.1 i k)
      (P.transpose_frameConn hu.1.1) (τ u), P.pappusParam_def, pappusSolidParam_def,
      ← P.leafParam_def, ← P.normalSpeed_eq_frameNormalSpeed]; ring
  have hΩ_int_meas : MeasurableSet Ω_int := by
    rw [show Ω_int = P.solidDomain ∩ {u | u 0 ∈ Ioo P.a P.b} by
      ext u; simp only [Ω_int, solidDomain_def, mem_inter_iff, mem_Ioo, mem_Icc]
      exact ⟨fun ⟨⟨ha, hb⟩, hD⟩ ↦ ⟨⟨⟨ha.le, hb.le⟩, hD⟩, ha, hb⟩,
        fun ⟨⟨_, hD⟩, ha, hb⟩ ↦ ⟨⟨ha, hb⟩, hD⟩⟩]
    exact hΩ_meas'.inter ((measurable_pi_apply 0) measurableSet_Ioo)
  have hH_int_Ω : IntegrableOn H_clean Ω_int volume :=
    (integrableOn_congr_set_ae (hsdiff_eq ▸ hint_ae.symm)).mp <|
      ((integrableOn_congr_set_ae hdom_ae).mp hpull_int).congr_fun hfun_eq
        (hΩ_meas'.diff hZ_tot_meas)
  have htot_eq_Ω : manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ u in Ω_int, H_clean u := by
    rw [manifoldTotalMass_def, P.solid_eq_image_solidDomain, hpull_eq,
      setIntegral_congr_set hdom_ae, setIntegral_congr_fun (hΩ_meas'.diff hZ_tot_meas) hfun_eq,
      hsdiff_eq, ← setIntegral_congr_set hint_ae]
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp := MeasurePreserving.symm e0 (volume_preserving_piFinSuccAbove _ 0)
  let F_ind : ℝ × (Fin m → ℝ) → ℝ := (Ω_int.indicator H_clean) ∘ e0.symm
  have hF_ind_int : Integrable F_ind (volume.prod volume) :=
    (hmp.integrable_comp_emb e0.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff hΩ_int_meas).mpr hH_int_Ω)
  let w (t : ℝ) : ℝ := manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  have hslice : (fun t ↦ ∫ φ, F_ind (t, φ)) = (Ioo P.a P.b).indicator w := by
    ext t
    have hpt : (fun φ ↦ F_ind (t, φ)) = if t ∈ Ioo P.a P.b then
        (P.D t).indicator (fun φ ↦ P.ρ (P.leafParam t φ) * |P.normalSpeed t φ| *
          paramVolumeElem G (jacobianMatrix (stdParam G m) φ)) else 0 := by
      ext φ; simp only [F_ind, Function.comp_apply, e0,
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      have hτ : τ (Fin.cons t φ) = φ := by ext i; simp [τ]
      have hmem : Fin.cons t φ ∈ Ω_int ↔ t ∈ Ioo P.a P.b ∧ φ ∈ P.D t := by simp [Ω_int, hτ]
      by_cases ht : t ∈ Ioo P.a P.b
      · by_cases hφ : φ ∈ P.D t
        · rw [indicator_of_mem (hmem.mpr ⟨ht, hφ⟩)]; simp [ht, hφ, H_clean, hτ]
        · rw [indicator_of_notMem (fun h ↦ hφ (hmem.mp h).2)]; simp [ht, hφ]
      · rw [indicator_of_notMem (fun h ↦ ht (hmem.mp h).1)]; simp [ht]
    rw [hpt]; by_cases ht : t ∈ Ioo P.a P.b
    · simp only [ht, ↓reduceIte, indicator_of_mem, w]
      rw [integral_indicator (P.measurableSet_D (Ioo_subset_Icc_self ht))]
      exact P.leaf_integral_abs_normalSpeed_eq ht
    · simp [ht]
  have hw_int_Ioo : IntegrableOn w (Ioo P.a P.b) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mp (hslice ▸ hF_ind_int.integral_prod_left)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le P.hab).mpr hw_int_Ioo, ?_⟩
  rw [htot_eq_Ω, ← integral_indicator hΩ_int_meas, ← hmp.integral_comp' (Ω_int.indicator H_clean)]
  change ∫ z : ℝ × (Fin m → ℝ), F_ind z ∂(volume.prod volume) = _
  rw [integral_prod F_ind hF_ind_int, hslice, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le P.hab]
/-- Interval integrability of $t \mapsto m_{\mathrm{cen}}(L_t, \rho) \cos \theta_t$ on $[a, b]$. -/
theorem intervalIntegrable_centeredMass_mul_cosSlant :
    IntervalIntegrable
      (fun t ↦ manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t)
      volume P.a P.b := P.solid_fubini_core.1
/-- **Non-Euclidean Pappus' Centroid Theorem (interval-integral form)**. -/
theorem totalMass_solid_eq_intervalIntegral :
    manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t :=
  P.solid_fubini_core.2
/-- Interval-integral form of Pappus' centroid theorem using `Real.cos (P.slantAngleAt t)`. -/
theorem totalMass_solid_eq_intervalIntegral_cos_slantAngleAt :
    manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
        Real.cos (P.slantAngleAt t) :=
  P.totalMass_solid_eq_intervalIntegral.trans <| intervalIntegral.integral_congr fun t ht ↦ by
    rw [P.cos_slantAngleAt (Set.uIcc_of_le P.hab ▸ ht)]
private lemma curve_area_core :
    IntegrableOn P.curveDensity (P.c '' Icc P.a P.b) μHE[1] ∧
    manifoldTotalMass G 1 (P.c '' Icc P.a P.b) P.curveDensity = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  let r₁ (u : Fin 1 → ℝ) : ModelSpace G (m + 1) := P.c (u 0)
  let D₁ : Set (Fin 1 → ℝ) := {u | u 0 ∈ Icc P.a P.b}
  let Z₁ : Set (Fin 1 → ℝ) := {u | u 0 = P.a} ∪ {u | u 0 = P.b}
  have himg_D₁ : r₁ '' D₁ = P.c '' Icc P.a P.b := by
    ext x; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u 0, hu, rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨fun _ ↦ t, ht, rfl⟩⟩
  have hD₁_meas : MeasurableSet D₁ := (measurable_pi_apply 0) measurableSet_Icc
  have hZ₁_meas : MeasurableSet Z₁ := ((isClosed_eq (continuous_apply 0)
    continuous_const).union (isClosed_eq (continuous_apply 0) continuous_const)).measurableSet
  have hZ₁_vol : volume (D₁ ∩ Z₁) = 0 := measure_mono_null inter_subset_right
    (measure_union_null (volume_coord_zero_eq_zero P.a) (volume_coord_zero_eq_zero P.b))
  obtain ⟨K_F, _, hKF, _⟩ := P.exists_lipschitz_and_bound_F
  let eA : (Fin (m + 2) → ℝ) →L[ℝ] Ambient (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 2) ↦ ℝ)).symm.toContinuousLinearMap
  have hr₁_lip : LipschitzOnWith (‖eA‖₊ * K_F) (fun v ↦ (r₁ v).val) D₁ := by
    have hcol_lip : LipschitzOnWith K_F
        (fun v : Fin 1 → ℝ ↦ fun i : Fin (m + 2) ↦ P.F (v 0) i (Fin.last (m + 1))) D₁ :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ dist_pi_le_iff (by positivity) |>.mpr fun i ↦
        ((hKF i (Fin.last (m + 1))).dist_le_mul _ hu _ hv).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K_F.2)
    have heq₁ (u) (hu : u ∈ D₁) : (r₁ u).val = eA (fun i ↦ P.F (u 0) i (Fin.last (m + 1))) := by
      rw [show (r₁ u).val = colVec (P.F (u 0)) (Fin.last (m + 1)) from (P.hF_last (u 0) hu).symm]
      ext i; simp [colVec_def, eA]
    exact fun u hu v hv ↦ by dsimp only; rw [heq₁ u hu, heq₁ v hv]; exact
      ((ContinuousLinearMap.lipschitzWith eA).comp_lipschitzOnWith hcol_lip) hu hv
  have hZ₁_img := euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith hr₁_lip
    inter_subset_left hZ₁_vol
  have hsdiff₁ : D₁ \ Z₁ = {u : Fin 1 → ℝ | u 0 ∈ Ioo P.a P.b} := by
    ext u; simp only [D₁, Z₁, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm fun h ↦ hn (Or.inl h)),
      lt_of_le_of_ne h2 fun h ↦ hn (Or.inr h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, by rintro (ha | hb); exacts [h1.ne' ha, h2.ne hb]⟩⟩
  have hev₁ (u) (hu : u ∈ D₁ \ Z₁) : (fun v ↦ (r₁ v).val) =ᶠ[𝓝 u]
      fun v ↦ colVec (P.F (v 0)) (Fin.last (m + 1)) := by
    rw [hsdiff₁] at hu; filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hu.1 hu.2)] with v hv using (P.hF_last (v 0) hv).symm
  have hd₁_col (u) (hu : u ∈ D₁ \ Z₁) : DifferentiableAt ℝ
      (fun v : Fin 1 → ℝ ↦ colVec (P.F (v 0)) (Fin.last (m + 1))) u := by
    rw [hsdiff₁] at hu; rw [show (fun v : Fin 1 → ℝ ↦ colVec (P.F (v 0)) (Fin.last (m + 1))) =
      fun v ↦ eA (fun i ↦ P.F (v 0) i (Fin.last (m + 1))) by ext v i; simp [colVec_def, eA]]
    exact eA.differentiableAt.comp u <| differentiableAt_pi.mpr fun i ↦
      ((P.hasDerivAt_F hu i (Fin.last (m + 1))).differentiableAt.comp u
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt :
        DifferentiableAt ℝ ((fun s ↦ P.F s i (Fin.last (m + 1))) ∘ _) u)
  have hd₁ : ∀ u ∈ D₁ \ Z₁, DifferentiableAt ℝ (fun v ↦ (r₁ v).val) u :=
    fun u hu ↦ (hev₁ u hu).differentiableAt_iff.mpr (hd₁_col u hu)
  have hcol_jac (u) (hu : u ∈ D₁ \ Z₁) :
      jacobianCol (jacobianMatrix (fun v ↦ (r₁ v).val) u) 0 = P.tVec (u 0) := by
    have hu_oo : u 0 ∈ Ioo P.a P.b := by rwa [hsdiff₁] at hu
    ext i; rw [jacobianCol_apply, P.tVec_def, colVec_apply,
      congrFun (congrFun (jacobianMatrix_eq_of_eventuallyEq (hev₁ u hu)) i) 0]
    have hf0 : HasDerivAt ((fun s ↦ P.F s i (Fin.last (m + 1))) ∘ fun s ↦ u 0 + s)
        (P.FDeriv (u 0) i (Fin.last (m + 1)) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using P.hasDerivAt_F hu_oo i (Fin.last (m + 1)))
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 0))
    rw [mul_one] at hf0
    have hjac_d : HasDerivAt (fun s : ℝ ↦ P.F (u 0 + s) i (Fin.last (m + 1)))
        (jacobianMatrix (fun v ↦ colVec (P.F (v 0)) (Fin.last (m + 1))) u i 0) 0 := by
      simpa [colVec_apply] using hasDerivAt_coord_jacobianMatrix (hd₁_col u hu) i 0
    exact hjac_d.unique hf0
  have hvol₁ (u) (hu : u ∈ D₁ \ Z₁) :
      paramVolumeElem G (jacobianMatrix (fun v ↦ (r₁ v).val) u) = 1 := by
    rw [paramVolumeElem_def, Matrix.det_fin_one, paramGramMatrix_apply, hcol_jac u hu, P.tVec_def,
      P.ht_unit (u 0) (Ioo_subset_Icc_self (by rwa [hsdiff₁] at hu)), abs_one, Real.sqrt_one]
  have hinj_d₁ : ∀ u ∈ D₁ \ Z₁, Injective (fderiv ℝ (fun v ↦ (r₁ v).val) u) := fun u hu ↦
    linearIndependent_jacobianCol_iff_injective_fderiv.mp <|
      Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
        rw [Fin.sum_univ_one, hcol_jac u hu] at hc
        have h0 := congrArg (fun v ↦ ambientBilin G (m + 1) v (P.tVec (u 0))) hc
        rw [map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, smul_eq_mul, P.tVec_def,
          P.ht_unit (u 0) (Ioo_subset_Icc_self (by rwa [hsdiff₁] at hu)), mul_one] at h0
        exact Subsingleton.elim j 0 ▸ h0
  have hinj₁ : InjOn r₁ (D₁ \ Z₁) := fun u₁ h₁ u₂ h₂ heq ↦ by
    rw [hsdiff₁] at h₁ h₂; ext j; rw [Subsingleton.elim j 0]; exact P.hc_inj h₁ h₂ heq
  let w (t : ℝ) : ℝ := manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  have hmp₁ := volume_preserving_funUnique (Fin 1) ℝ
  have hw_Ioo : IntegrableOn w (Ioo P.a P.b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.hab).mp
      P.intervalIntegrable_centeredMass_mul_cosSlant
  have hcomp_ind : ((Ioo P.a P.b).indicator w) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ =
      (D₁ \ Z₁).indicator (fun u ↦ w (u 0)) := by
    ext u; rw [hsdiff₁]; simp only [Function.comp_apply, MeasurableEquiv.funUnique_apply,
      Set.indicator_apply, Set.mem_ofPred_eq]; rfl
  have hw_D₁_sdiff : IntegrableOn (fun u : Fin 1 → ℝ ↦ w (u 0)) (D₁ \ Z₁) volume := by
    refine (integrable_indicator_iff (hD₁_meas.diff hZ₁_meas)).mp ?_; rw [← hcomp_ind]
    exact (hmp₁.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_Ioo).mpr hw_Ioo)
  have hdom₁_ae := ae_eq_sdiff_of_inter_null hZ₁_vol
  have hfun₁_eq (u) (hu : u ∈ D₁ \ Z₁) :
      paramVolumeElem G (jacobianMatrix (fun v ↦ (r₁ v).val) u) • P.curveDensity (r₁ u) =
        w (u 0) := by
    rw [smul_eq_mul, hvol₁ u hu, one_mul, show r₁ u = P.c (u 0) from rfl,
      P.curveDensity_c_of_mem_Ioo (by rwa [hsdiff₁] at hu)]
  have hpull₁_int : IntegrableOn (fun u ↦
      paramVolumeElem G (jacobianMatrix (fun v ↦ (r₁ v).val) u) • P.curveDensity (r₁ u))
      D₁ volume := (integrableOn_congr_set_ae hdom₁_ae).mpr
    (hw_D₁_sdiff.congr_fun (fun u hu ↦ (hfun₁_eq u hu).symm) (hD₁_meas.diff hZ₁_meas))
  refine ⟨himg_D₁ ▸ (integrableOn_image_modelSpace_iff_of_null G hD₁_meas hZ₁_meas hd₁ hinj_d₁
      hinj₁ hZ₁_vol hZ₁_img P.curveDensity).mpr hpull₁_int, ?_⟩
  rw [manifoldTotalMass_def, ← himg_D₁, setIntegral_image_modelSpace_eq_of_null G hD₁_meas
    hZ₁_meas hd₁ hinj_d₁ hinj₁ hZ₁_vol hZ₁_img P.curveDensity, setIntegral_congr_set hdom₁_ae,
    setIntegral_congr_fun (hD₁_meas.diff hZ₁_meas) hfun₁_eq,
    ← integral_indicator (hD₁_meas.diff hZ₁_meas), ← hcomp_ind]
  refine (hmp₁.integral_comp' ((Ioo P.a P.b).indicator w)).trans ?_
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le P.hab]
/-- Integrability of `P.curveDensity` along the centroid curve $\mathbf{c}([a, b])$. -/
theorem integrableOn_curveDensity :
    IntegrableOn P.curveDensity (P.c '' Icc P.a P.b) μHE[1] := P.curve_area_core.1
/-- Line-integral formula for the total mass of `P.curveDensity` along $\mathbf{c}([a, b])$. -/
theorem curveTotalMass_eq_intervalIntegral :
    manifoldTotalMass G 1 (P.c '' Icc P.a P.b) P.curveDensity = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t :=
  P.curve_area_core.2
/-- **Non-Euclidean Pappus' Centroid Theorem (line-integral form)**:
$m_{\mathrm{tot}}(\mathcal{P}, \rho) = m_{\mathrm{tot}}(\mathbf{c}([a, b]), \tilde{\rho})$. -/
theorem totalMass_solid_eq_curveTotalMass :
    manifoldTotalMass G (m + 1) P.solid P.ρ =
      manifoldTotalMass G 1 (P.c '' Icc P.a P.b) P.curveDensity :=
  P.totalMass_solid_eq_intervalIntegral.trans P.curveTotalMass_eq_intervalIntegral.symm

end NonEuclideanPappusSolid

end Papers.arxiv_2412_03080
