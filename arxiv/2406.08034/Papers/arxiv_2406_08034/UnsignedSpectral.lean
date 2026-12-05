module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08034.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral Properties, Stationary Uniqueness, and RWR Limits for Unsigned Walks

Spectral analysis of $T_u = K^{-1} A_u$ and asymptotics of unsigned random walks with restart
(RWR) from Section II of Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`, `main-new.tex:105–135`).

## Main declarations

* `symmNormalizedAdj`, `sqrtDegMat_mul_unsignedTrans_mul_invSqrtDegMat`,
  `unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj`: $S = K^{-1/2} A_u K^{-1/2}$ and
  similarity $K^{1/2} T_u K^{-1/2} = S$.
* `charpoly_unsignedTrans_eq_symmNormalizedAdj`, `eigenvalue_mem_Icc_of_isStochasticMatrix`,
  `unsignedTrans_complex_eigenvalue_real_mem_Icc`: characteristic polynomials, real spectrum, and
  eigenvalues in $[-1, 1]$.
* `unsignedTrans_leftEigenvector_of_rightEigenvector`,
  `unsignedTrans_mulVec_invSqrtDegVec_iff`, `sqrtDegVec_vecMul_unsignedTrans_iff`: eigenvector
  correspondences ($\mathbf{u} = K \mathbf{v}$ and $S$-eigenvectors).
* `one_sub_symmNormalizedAdj_eq_normLapMatrix`,
  `finrank_eigenspace_unsignedTrans_simpleSigned_one`,
  `rootMultiplicity_one_charpoly_unsignedTrans_simpleSigned`: $I - S = \mathcal{L}(G)$ and
  connected-component multiplicity of $\lambda = 1$.
* `existsUnique_stationaryVec_unsignedTrans`, `stationaryVec_eq_unsignedStationaryDist`,
  `simpleSigned_stationaryVec_eq`: uniqueness of $\pi_i = k_i/(2M)$ on connected networks.
* `unsignedRwrStationary_tendsto_stationaryDist`, `unsignedRwrKernel_tendsto_outerProduct`,
  `unsignedRwrKernel_tendsto_zero`, `unsignedRwrKernel_hasDerivAt_zero`: $p \to 1^-$ and
  $p \to 0$ limits of $\mathbf{n}_i(p)$ and $\kappa(p)$.
-/

public section

namespace Papers.arxiv_2406_08034

open Filter Matrix Polynomial ProbabilityTheory Topology
open scoped BigOperators

section SymmetricNormalization

variable {V : Type*} [Fintype V]

/-- Symmetric degree normalization $S = K^{-1/2} A_u K^{-1/2}$. -/
noncomputable def symmNormalizedAdj [DecidableEq V] (Apos Aneg : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) * unsignedAdj Apos Aneg *
    Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹)

/-- Definitional formula for `symmNormalizedAdj`. -/
lemma symmNormalizedAdj_def [DecidableEq V] (Apos Aneg : Matrix V V ℝ) :
    symmNormalizedAdj Apos Aneg = Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *
      unsignedAdj Apos Aneg * Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) :=
  by rfl

/-- Entrywise evaluation of `symmNormalizedAdj`. -/
@[simp, grind =]
lemma symmNormalizedAdj_apply [DecidableEq V] (Apos Aneg : Matrix V V ℝ) (i j : V) :
    symmNormalizedAdj Apos Aneg i j = (Real.sqrt (nodeDeg Apos Aneg i))⁻¹ *
      unsignedAdj Apos Aneg i j * (Real.sqrt (nodeDeg Apos Aneg j))⁻¹ := by
  rw [symmNormalizedAdj_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- When $A_u$ is symmetric, $S = K^{-1/2} A_u K^{-1/2}$ is symmetric. -/
theorem symmNormalizedAdj_isSymm [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) : (symmNormalizedAdj Apos Aneg).IsSymm := by
  rw [Matrix.IsSymm, symmNormalizedAdj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, hsymm.eq, Matrix.mul_assoc]

/-- When $A_u$ is symmetric, $S = K^{-1/2} A_u K^{-1/2}$ is Hermitian. -/
theorem symmNormalizedAdj_isHermitian [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) : (symmNormalizedAdj Apos Aneg).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmNormalizedAdj_isSymm hsymm

private lemma sqrtDeg_diag_mul_invSqrtDeg_diag [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [*, Real.sqrt_ne_zero'.mpr (hk i)]

private lemma invSqrtDeg_diag_mul_sqrtDeg_diag [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *
        Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [*, Real.sqrt_ne_zero'.mpr (hk i)]

/-- Similarity relation $K^{1/2} T_u K^{-1/2} = S$ when all node degrees are positive. -/
theorem sqrtDegMat_mul_unsignedTrans_mul_invSqrtDegMat [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) * unsignedTrans Apos Aneg *
        Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) =
      symmNormalizedAdj Apos Aneg := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, unsignedTrans_apply, symmNormalizedAdj_apply]
  field_simp [Real.sqrt_ne_zero'.mpr (hk i), (hk i).ne']
  rw [Real.sq_sqrt (hk i).le, mul_comm]

/-- Inverse similarity relation $T_u = K^{-1/2} S K^{1/2}$ when all node degrees are positive. -/
theorem unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    unsignedTrans Apos Aneg = Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *
      symmNormalizedAdj Apos Aneg * Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) := by
  rw [← sqrtDegMat_mul_unsignedTrans_mul_invSqrtDegMat hk]
  simp only [← Matrix.mul_assoc, invSqrtDeg_diag_mul_sqrtDeg_diag hk, Matrix.one_mul]
  simp only [Matrix.mul_assoc, invSqrtDeg_diag_mul_sqrtDeg_diag hk, Matrix.mul_one]

end SymmetricNormalization

section SpectrumAndEigenvectors

variable {V : Type*} [Fintype V]

private lemma charpoly_eq_of_conj [DecidableEq V] {A B P Q : Matrix V V ℝ}
    (hQP : Q * P = 1) (hA : A = P * B * Q) : A.charpoly = B.charpoly := by
  rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

private noncomputable def eigenspaceEquivOfConj [DecidableEq V] {A B P Q : Matrix V V ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * B * Q) (μ : ℝ) :
    Module.End.eigenspace (Matrix.toLin' B) μ ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toLin' A) μ where
  toFun x := ⟨P *ᵥ x.1, by
    have hx := x.2; rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
    rw [hA, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * B) Q P, hQP, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]⟩
  invFun y := ⟨Q *ᵥ y.1, by
    have hy := y.2; rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy ⊢
    have hQB : Q * A = B * Q := by
      rw [hA, ← Matrix.mul_assoc Q (P * B) Q, ← Matrix.mul_assoc Q P B, hQP, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, ← hQB, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]⟩
  map_add' _ _ := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mulVec_smul _ _ _)
  left_inv x := Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec])
  right_inv y := Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])

private noncomputable def eigenspaceDiagonalEquiv [DecidableEq V] (d : V → ℝ) (μ : ℝ) :
    Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal d)) μ ≃ₗ[ℝ]
      ({i : V // d i = μ} → ℝ) where
  toFun x i := x.1 i.1
  invFun f := ⟨fun v ↦ if hv : d v = μ then f ⟨v, hv⟩ else 0, by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; ext v
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; split_ifs with hv <;> simp [hv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (funext fun v ↦ by
    have hv := congrFun (Module.End.mem_eigenspace_iff.mp x.2) v
    simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hv
    by_cases hdv : d v = μ
    · simp [hdv]
    · simp [hdv, (mul_eq_zero.mp (by linarith : (d v - μ) * x.1 v = 0)).resolve_left
        (sub_ne_zero.mpr hdv)])
  right_inv f := funext fun i ↦ by simp [i.2]

/-- The matrices $T_u$ and $S = K^{-1/2} A_u K^{-1/2}$ share the same characteristic polynomial
when all node degrees are positive. -/
theorem charpoly_unsignedTrans_eq_symmNormalizedAdj [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) :
    (unsignedTrans Apos Aneg).charpoly = (symmNormalizedAdj Apos Aneg).charpoly :=
  charpoly_eq_of_conj (sqrtDeg_diag_mul_invSqrtDeg_diag hk)
    (unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk)

/-- Every real eigenvalue $\lambda$ of a row-stochastic matrix lies in $[-1, 1]$. -/
theorem eigenvalue_mem_Icc_of_isStochasticMatrix {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {v : V → ℝ} (hv₀ : v ≠ 0) {lam : ℝ}
    (hv : M *ᵥ v = lam • v) : lam ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨x, _⟩ := Function.ne_iff.mp hv₀
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |v j|) ⟨x, Finset.mem_univ x⟩
  have hvi_pos : 0 < |v i| := lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ hv₀ (funext fun j ↦
    abs_eq_zero.mp (le_antisymm (h0 ▸ hi j (Finset.mem_univ j)) (abs_nonneg _)))
  have hbound : |lam| * |v i| ≤ |v i| := calc
    |lam| * |v i| = |(M *ᵥ v) i| := by rw [← abs_mul]; change |(lam • v) i| = _; rw [← hv]
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, M i j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hM.1 i j)]
    _ ≤ ∑ j, M i j * |v i| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hM.1 i j)
    _ = |v i| := by rw [← Finset.sum_mul, hM.2 i, one_mul]
  exact abs_le.mp (by nlinarith)

/-- Every real eigenvalue of $T_u$ lies in $[-1, 1]$ when $A_+, A_- \ge 0$ and all degrees are
positive. -/
theorem unsignedTrans_eigenvalue_mem_Icc {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {v : V → ℝ} (hv₀ : v ≠ 0) {lam : ℝ}
    (hv : unsignedTrans Apos Aneg *ᵥ v = lam • v) : lam ∈ Set.Icc (-1 : ℝ) 1 :=
  eigenvalue_mem_Icc_of_isStochasticMatrix (isStochasticMatrix_unsignedTrans hpos hneg hk) hv₀ hv

private lemma conj_mulVec_iff [DecidableEq V] {B P Q : Matrix V V ℝ} (hPQ : P * Q = 1)
    (w : V → ℝ) (lam : ℝ) : (Q * B * P) *ᵥ (Q *ᵥ w) = lam • (Q *ᵥ w) ↔ B *ᵥ w = lam • w := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * B) P Q, hPQ, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
    Matrix.one_mulVec] using congrArg (P *ᵥ ·) h

/-- Right-eigenvector correspondence: $K^{-1/2} \mathbf{w}$ is a right eigenvector of $T_u$ iff
$\mathbf{w}$ is an eigenvector of $S$. -/
theorem unsignedTrans_mulVec_invSqrtDegVec_iff [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (w : V → ℝ) (lam : ℝ) :
    unsignedTrans Apos Aneg *ᵥ
        (Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *ᵥ w) =
      lam • (Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *ᵥ w) ↔
      symmNormalizedAdj Apos Aneg *ᵥ w = lam • w := by
  rw [unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk]
  exact conj_mulVec_iff (sqrtDeg_diag_mul_invSqrtDeg_diag hk) w lam

/-- Left-eigenvector correspondence: $K^{1/2} \mathbf{w}$ is a left eigenvector of $T_u$ iff
$\mathbf{w}$ is an eigenvector of $S$. -/
theorem sqrtDegVec_vecMul_unsignedTrans_iff [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (w : V → ℝ) (lam : ℝ) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) *ᵥ w) ᵥ* unsignedTrans Apos Aneg =
      lam • (Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) *ᵥ w) ↔
      symmNormalizedAdj Apos Aneg *ᵥ w = lam • w := by
  rw [← Matrix.mulVec_transpose, unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, (symmNormalizedAdj_isSymm hsymm).eq, ← Matrix.mul_assoc]
  exact conj_mulVec_iff (invSqrtDeg_diag_mul_sqrtDeg_diag hk) w lam

/-- Degree scaling identity $K (K^{-1/2} \mathbf{w}) = K^{1/2} \mathbf{w}$. -/
theorem degMat_mulVec_invSqrtDegVec [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (w : V → ℝ) :
    degMat Apos Aneg *ᵥ (Matrix.diagonal (fun i ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹) *ᵥ w) =
      Matrix.diagonal (fun i ↦ Real.sqrt (nodeDeg Apos Aneg i)) *ᵥ w := by
  ext i; simp only [degMat_def, Matrix.mulVec_diagonal]
  field_simp [Real.sqrt_ne_zero'.mpr (hk i)]; rw [Real.sq_sqrt (hk i).le]

/-- Left-right eigenvector correspondence: if $T_u \mathbf{v} = \lambda \mathbf{v}$, then
$\mathbf{u} = K \mathbf{v}$ satisfies $\mathbf{u} T_u = \lambda \mathbf{u}$. -/
theorem unsignedTrans_leftEigenvector_of_rightEigenvector [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hsymm : (unsignedAdj Apos Aneg).IsSymm)
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) {v : V → ℝ} {lam : ℝ}
    (hv : unsignedTrans Apos Aneg *ᵥ v = lam • v) :
    (degMat Apos Aneg *ᵥ v) ᵥ* unsignedTrans Apos Aneg = lam • (degMat Apos Aneg *ᵥ v) := by
  rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have hT : (unsignedTrans Apos Aneg)ᵀ * degMat Apos Aneg = unsignedAdj Apos Aneg := by
    rw [degMat_def, ← Matrix.diagonal_transpose, ← degMat_def, ← Matrix.transpose_mul,
      degMat_mul_unsignedTrans hk, hsymm.eq]
  rw [hT, ← degMat_mul_unsignedTrans hk, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- Every Hermitian eigenvalue of $S = K^{-1/2} A_u K^{-1/2}$ lies in $[-1, 1]$. -/
theorem symmNormalizedAdj_eigenvalues_mem_Icc [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (i : V) :
    (symmNormalizedAdj_isHermitian hsymm).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := by
  let hS := symmNormalizedAdj_isHermitian hsymm
  let w : V → ℝ := ⇑(hS.eigenvectorBasis i)
  have hw0 : w ≠ 0 := fun h ↦
    hS.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 (by simpa [w] using h))
  have hv0 : Matrix.diagonal (fun j ↦ (Real.sqrt (nodeDeg Apos Aneg j))⁻¹) *ᵥ w ≠ 0 := fun h ↦
    hw0 <| by simpa only [Matrix.mulVec_mulVec, sqrtDeg_diag_mul_invSqrtDeg_diag hk,
      Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg (Matrix.diagonal (fun j ↦ Real.sqrt (nodeDeg Apos Aneg j)) *ᵥ ·) h
  exact unsignedTrans_eigenvalue_mem_Icc hpos hneg hk hv0
    ((unsignedTrans_mulVec_invSqrtDegVec_iff hk w (hS.eigenvalues i)).mpr
      (hS.mulVec_eigenvectorBasis i))

/-- Every complex eigenvalue $\mu \in \mathbb{C}$ of $T_u$ is real and lies in $[-1, 1]$. -/
theorem unsignedTrans_complex_eigenvalue_real_mem_Icc [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i) {μ : ℂ}
    (hμ : ((unsignedTrans Apos Aneg).map Complex.ofReal).charpoly.IsRoot μ) :
    μ.im = 0 ∧ μ.re ∈ Set.Icc (-1 : ℝ) 1 := by
  let hS := symmNormalizedAdj_isHermitian hsymm
  change ((unsignedTrans Apos Aneg).map Complex.ofRealHom).charpoly.IsRoot μ at hμ
  rw [Matrix.charpoly_map (unsignedTrans Apos Aneg) Complex.ofRealHom,
    charpoly_unsignedTrans_eq_symmNormalizedAdj hk, hS.charpoly_eq, Polynomial.IsRoot,
    Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  rw [hi]
  exact ⟨Complex.ofReal_im _,
    by simpa using symmNormalizedAdj_eigenvalues_mem_Icc hsymm hpos hneg hk i⟩

end SpectrumAndEigenvectors

section ConnectedComponentMultiplicity

variable {V : Type*}

/-- For any simple signed graph, $A_u = A_+ + A_-$ equals `G.adjMatrix ℝ`. -/
theorem unsignedAdj_simpleSigned (G : SimpleGraph V) (isPos : V → V → Prop) [DecidableRel G.Adj] :
    unsignedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) = G.adjMatrix ℝ := by
  rw [unsignedAdj_def, simpleSignedPosAdj_add_negAdj]

private lemma simpleSigned_isSymm (G : SimpleGraph V) (isPos : V → V → Prop) :
    (unsignedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).IsSymm := by
  classical
  rw [unsignedAdj_simpleSigned]; exact (G.isHermitian_adjMatrix ℝ).isSymm

variable [Fintype V]

/-- Node degree in the simple signed graph equals `(G.degree i : ℝ)`. -/
theorem nodeDeg_simpleSigned (G : SimpleGraph V) (isPos : V → V → Prop) [DecidableRel G.Adj]
    (i : V) :
    nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i = (G.degree i : ℝ) := by
  simp only [nodeDeg_def, ← unsignedAdj_apply, unsignedAdj_simpleSigned]
  simp [SimpleGraph.adjMatrix_apply, G.degree_eq_sum_if_adj]

private lemma simpleSigned_nodeDeg_pos (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) (i : V) :
    0 < nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i := by
  rw [nodeDeg_simpleSigned]; exact Nat.cast_pos.mpr (hdeg i)

/-- Normalized Laplacian identity $I - S = \mathcal{L}(G)$ when all vertices have positive degree.
-/
theorem one_sub_symmNormalizedAdj_eq_normLapMatrix [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) :
    1 - symmNormalizedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) =
      G.normLapMatrix := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.one_apply, symmNormalizedAdj_apply,
    unsignedAdj_simpleSigned, nodeDeg_simpleSigned]
  rcases eq_or_ne u v with rfl | huv
  · rw [G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
      simp [huv, hadj, SimpleGraph.adjMatrix_apply]; ring
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
      simp [huv, hadj, SimpleGraph.adjMatrix_apply]

/-- Fixed-point characterization $S \mathbf{y} = \mathbf{y}$ via edgewise constancy of
$y_v / \sqrt{k_v}$. -/
theorem symmNormalizedAdj_simpleSigned_mulVec_eq_self_iff [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) (y : V → ℝ) :
    symmNormalizedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) *ᵥ y = y ↔
      ∀ u v : V, G.Adj u v → y u / Real.sqrt (G.degree u) = y v / Real.sqrt (G.degree v) := by
  rw [← G.normLapMatrix_mulVec_eq_zero_iff y,
    ← one_sub_symmNormalizedAdj_eq_normLapMatrix G isPos hdeg,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

private noncomputable def eigenspaceSymmNormSimpleEquiv [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) :
    Module.End.eigenspace (Matrix.toLin'
        (symmNormalizedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos))) 1 ≃ₗ[ℝ]
      (G.ConnectedComponent → ℝ) where
  toFun y := SimpleGraph.ConnectedComponent.lift (fun v ↦ y.1 v / Real.sqrt (G.degree v)) (by
    intro u v p hp; have hy := y.2
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul,
      symmNormalizedAdj_simpleSigned_mulVec_eq_self_iff G isPos hdeg] at hy
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hy _ _ hadj).trans (ih hp.of_cons))
  invFun f := ⟨fun v ↦ Real.sqrt (G.degree v) * f (G.connectedComponentMk v), by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul,
      symmNormalizedAdj_simpleSigned_mulVec_eq_self_iff G isPos hdeg]
    intro u v hadj
    simp [Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hdeg _)),
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]⟩
  map_add' _ _ := by ext c; exact c.ind fun _ ↦ by simp [add_div]
  map_smul' _ _ := by ext c; exact c.ind fun _ ↦ by simp [mul_div_assoc]
  left_inv y := Subtype.ext (funext fun v ↦
    mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hdeg v))))
  right_inv f := funext fun c ↦ c.ind fun v ↦
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hdeg v)))

/-- Geometric multiplicity of $\lambda = 1$ of $S$ equals the number of connected components. -/
theorem finrank_eigenspace_symmNormalizedAdj_simpleSigned_one [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin'
        (symmNormalizedAdj (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos))) 1) =
      Fintype.card G.ConnectedComponent := by
  rw [(eigenspaceSymmNormSimpleEquiv G isPos hdeg).finrank_eq, Module.finrank_pi]

/-- Geometric multiplicity of $\lambda = 1$ of $T_u$ equals the number of connected components. -/
theorem finrank_eigenspace_unsignedTrans_simpleSigned_one [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin'
        (unsignedTrans (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos))) 1) =
      Fintype.card G.ConnectedComponent := by
  have hk := simpleSigned_nodeDeg_pos G isPos hdeg
  rw [← (eigenspaceEquivOfConj (invSqrtDeg_diag_mul_sqrtDeg_diag hk)
    (sqrtDeg_diag_mul_invSqrtDeg_diag hk)
    (unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk) 1).finrank_eq]
  exact finrank_eigenspace_symmNormalizedAdj_simpleSigned_one G isPos hdeg

/-- Geometric and algebraic multiplicities of every real eigenvalue $\mu$ of $T_u$ coincide. -/
theorem finrank_eigenspace_unsignedTrans_eq_rootMultiplicity [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hsymm : (unsignedAdj Apos Aneg).IsSymm)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (unsignedTrans Apos Aneg)) μ) =
      Polynomial.rootMultiplicity μ (unsignedTrans Apos Aneg).charpoly := by
  let S := symmNormalizedAdj Apos Aneg; let hS := symmNormalizedAdj_isHermitian hsymm
  have hspec : S = hS.eigenvectorUnitary * Matrix.diagonal hS.eigenvalues *
      star (hS.eigenvectorUnitary : Matrix V V ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  have heq1 := eigenspaceEquivOfConj (invSqrtDeg_diag_mul_sqrtDeg_diag hk)
    (sqrtDeg_diag_mul_invSqrtDeg_diag hk)
    (unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk) μ
  have heq2 := eigenspaceEquivOfConj (Unitary.coe_mul_star_self hS.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hS.eigenvectorUnitary) hspec μ
  rw [← heq1.finrank_eq, ← heq2.finrank_eq,
    (eigenspaceDiagonalEquiv hS.eigenvalues μ).finrank_eq, Module.finrank_pi,
    charpoly_unsignedTrans_eq_symmNormalizedAdj hk, ← Polynomial.count_roots S.charpoly,
    hS.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Multiset.count_map, Fintype.card_subtype]
  simpa [Finset.card_def, Finset.filter_val] using congrArg Multiset.card
    (Multiset.filter_congr (p := fun i ↦ hS.eigenvalues i = μ)
      (q := fun i ↦ μ = hS.eigenvalues i) fun _ _ ↦ eq_comm)

/-- Algebraic multiplicity of $\lambda = 1$ in $(T_u).\mathrm{charpoly}$ equals the number of
connected components of `G`. -/
theorem rootMultiplicity_one_charpoly_unsignedTrans_simpleSigned [DecidableEq V] (G : SimpleGraph V)
    (isPos : V → V → Prop) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.degree i) :
    Polynomial.rootMultiplicity (1 : ℝ)
        (unsignedTrans (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos)).charpoly =
      Fintype.card G.ConnectedComponent := by
  rw [← finrank_eigenspace_unsignedTrans_eq_rootMultiplicity (simpleSigned_isSymm G isPos)
    (simpleSigned_nodeDeg_pos G isPos hdeg) 1]
  exact finrank_eigenspace_unsignedTrans_simpleSigned_one G isPos hdeg

end ConnectedComponentMultiplicity

section StationaryUniqueness

variable {V : Type*}

/-- Connected simple graphs induce strongly connected unsigned adjacency matrices. -/
theorem simpleSigned_isStronglyConnected_of_connected (G : SimpleGraph V) (isPos : V → V → Prop)
    (hconn : G.Connected) :
    (unsignedAdj (simpleSignedPosAdj G isPos)
      (simpleSignedNegAdj G isPos)).IsStronglyConnected := by
  classical
  intro u v; obtain ⟨w⟩ := hconn.preconnected u v
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hadj _ ih =>
    refine Relation.ReflTransGen.head ?_ ih
    simp [Matrix.supportDigraph_adj, unsignedAdj_simpleSigned, SimpleGraph.adjMatrix_apply, hadj]

variable [Fintype V]

/-- When $A_+, A_- \ge 0$, every node has positive degree, and $A_u$ is strongly connected,
the unsigned transition matrix $T_u$ is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_unsignedTrans {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) :
    (unsignedTrans Apos Aneg).IsIrreducible := by
  have hStoch := isStochasticMatrix_unsignedTrans hpos hneg hk
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hStoch.1]
  have hsupp :
      (unsignedTrans Apos Aneg).supportDigraph = (unsignedAdj Apos Aneg).supportDigraph := by
    ext i j; simp [Matrix.supportDigraph_adj, unsignedTrans_apply, div_pos_iff_of_pos_right (hk i)]
  refine ⟨fun i j ↦ hsupp ▸ hconn i j, fun i ↦ ?_⟩
  by_contra hno; push Not at hno
  linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hno j, hStoch.2 i]

/-- Existence and uniqueness of the strictly positive stationary distribution of $T_u$. -/
theorem existsUnique_stationaryVec_unsignedTrans [Nonempty V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) :
    ∃! π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* unsignedTrans Apos Aneg = π := by
  classical
  exact Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (unsignedTrans_mem_rowStochastic hpos hneg hk) (isIrreducible_unsignedTrans hpos hneg hk hconn)

/-- On any symmetric connected network with positive degrees, `unsignedStationaryDist` ($\pi_i =
k_i / \sum_j k_j$) is the unique strictly positive stationary probability vector of $T_u$. -/
theorem stationaryVec_eq_unsignedStationaryDist {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected)
    {π' : V → ℝ} (hπ'_pos : ∀ i, 0 < π' i) (hπ'_sum : ∑ i, π' i = 1)
    (hπ'_stat : π' ᵥ* unsignedTrans Apos Aneg = π') : π' = unsignedStationaryDist Apos Aneg := by
  by_cases hV : Nonempty V
  · have htot := (Finset.sum_pos (fun j _ ↦ hk j) Finset.univ_nonempty).ne'
    exact (existsUnique_stationaryVec_unsignedTrans hpos hneg hk hconn).unique
      ⟨hπ'_pos, hπ'_sum, hπ'_stat⟩ ⟨unsignedStationaryDist_pos hk, sum_unsignedStationaryDist htot,
        unsignedStationaryDist_vecMul_unsignedTrans hsymm (fun i ↦ (hk i).ne')⟩
  · rw [not_nonempty_iff] at hV; exact funext fun i ↦ (IsEmpty.false i).elim

/-- Every vertex in a connected simple graph on at least two vertices has positive degree. -/
theorem simpleSigned_degree_pos_of_connected [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (i : V) : 0 < G.degree i := by
  obtain ⟨j, hij⟩ := exists_ne i; obtain ⟨w⟩ := hconn.preconnected i j
  cases w with
  | nil => exact (hij rfl).elim
  | @cons _ b _ hadj _ =>
    exact G.card_neighborFinset_eq_degree i ▸
      Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset i b).mpr hadj⟩

/-- Closed-form stationary distribution $\pi_i = k_i / (2M)$ on a simple signed graph. -/
theorem unsignedStationaryDist_simpleSigned (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] (i : V) :
    unsignedStationaryDist (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i =
      (G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [unsignedStationaryDist_apply, nodeDeg_simpleSigned]; congr 1
  simp_rw [nodeDeg_simpleSigned]; exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- On a connected simple signed graph with at least two vertices, $\pi_i = k_i / (2M)$ is the
unique strictly positive stationary probability distribution of $T_u$. -/
theorem simpleSigned_stationaryVec_eq [Nontrivial V] (G : SimpleGraph V) (isPos : V → V → Prop)
    [DecidableRel G.Adj] (hconn : G.Connected) {π' : V → ℝ} (hπ'_pos : ∀ i, 0 < π' i)
    (hπ'_sum : ∑ i, π' i = 1)
    (hπ'_stat :
      π' ᵥ* unsignedTrans (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) = π') :
    π' = fun i ↦ (G.degree i : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hk := simpleSigned_nodeDeg_pos G isPos (simpleSigned_degree_pos_of_connected G hconn)
  rw [stationaryVec_eq_unsignedStationaryDist (simpleSigned_isSymm G isPos)
    (simpleSignedPosAdj_nonneg G isPos) (simpleSignedNegAdj_nonneg G isPos) hk
    (simpleSigned_isStronglyConnected_of_connected G isPos hconn) hπ'_pos hπ'_sum hπ'_stat]
  exact funext (unsignedStationaryDist_simpleSigned G isPos)

end StationaryUniqueness

section UnsignedRWRLimits

variable {V : Type*} [Fintype V]

private lemma isIrreducible_symmNormalizedAdj [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) :
    (symmNormalizedAdj Apos Aneg).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ symmNormalizedAdj Apos Aneg i j := fun i j ↦ by
    rw [symmNormalizedAdj_apply, unsignedAdj_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (hpos i j) (hneg i j))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hnn]
  have hsupp : (symmNormalizedAdj Apos Aneg).supportDigraph =
      (unsignedAdj Apos Aneg).supportDigraph := by
    ext i j; simp only [Matrix.supportDigraph_adj, symmNormalizedAdj_apply,
      mul_pos_iff_of_pos_right (inv_pos.mpr (Real.sqrt_pos.mpr (hk j))),
      mul_pos_iff_of_pos_left (inv_pos.mpr (Real.sqrt_pos.mpr (hk i)))]
  refine ⟨fun i j ↦ hsupp ▸ hconn i j, fun i ↦ ?_⟩
  by_contra hno; push Not at hno
  have hle : ∑ j : V, unsignedAdj Apos Aneg i j ≤ 0 := Finset.sum_nonpos fun j _ ↦
    not_lt.mp fun hgt ↦ not_le_of_gt (mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hk i)))
      hgt) (inv_pos.mpr (Real.sqrt_pos.mpr (hk j))))
      (by simpa [symmNormalizedAdj_apply] using hno j)
  have hsum : 0 < ∑ j : V, unsignedAdj Apos Aneg i j := by
    simpa [nodeDeg_def, unsignedAdj_apply] using hk i
  linarith

private lemma inv_one_sub_smul_symmNormalizedAdj_eq [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - p • symmNormalizedAdj Apos Aneg) * (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ = 1 ∧
      ∀ i j : V, (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ i j =
        ∑ r : V, (1 - p * (symmNormalizedAdj_isHermitian hsymm).eigenvalues r)⁻¹ *
          (symmNormalizedAdj_isHermitian hsymm).eigenvectorBasis r i *
          (symmNormalizedAdj_isHermitian hsymm).eigenvectorBasis r j := by
  let S := symmNormalizedAdj Apos Aneg; let hS := symmNormalizedAdj_isHermitian hsymm
  have hspec : S = Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary
      (Matrix.diagonal hS.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id, Function.comp_id] using hS.spectral_theorem
  have hne : ∀ r : V, 1 - p * hS.eigenvalues r ≠ 0 := fun r ↦ by
    have h2 := abs_le.mpr (symmNormalizedAdj_eigenvalues_mem_Icc hsymm hpos hneg hk r)
    have habs : |p * hS.eigenvalues r| < 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_lt
        (by simpa using abs_lt.mpr hp)
    linarith [(abs_lt.mp habs).2]
  let Dinv := Matrix.diagonal fun r ↦ (1 - p * hS.eigenvalues r)⁻¹
  have hmul_diag : (1 - p • Matrix.diagonal hS.eigenvalues) * Dinv = 1 := by
    ext a b; rcases eq_or_ne a b with rfl | hab <;> simp [Dinv, *, hne a]
  have hconj : (1 - p • S) * Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary Dinv = 1 := by
    have h1p : 1 - p • S = Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary
        (1 - p • Matrix.diagonal hS.eigenvalues) := by
      simp [map_sub, map_one, map_smul, ← hspec]
    rw [h1p, ← map_mul, hmul_diag, map_one]
  have hinv_eq := Matrix.inv_eq_right_inv hconj
  refine ⟨by rw [hinv_eq]; exact hconj, fun i j ↦ ?_⟩
  rw [hinv_eq, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply, Dinv]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma inv_one_sub_smul_unsignedTrans_apply [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) (p : ℝ)
    (hinv : (1 - p • symmNormalizedAdj Apos Aneg) *
      (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ = 1) (i j : V) :
    (1 - p • unsignedTrans Apos Aneg)⁻¹ i j = (Real.sqrt (nodeDeg Apos Aneg i))⁻¹ *
      ((1 - p • symmNormalizedAdj Apos Aneg)⁻¹ i j) * Real.sqrt (nodeDeg Apos Aneg j) := by
  let D := Matrix.diagonal fun r ↦ Real.sqrt (nodeDeg Apos Aneg r)
  let Dinv := Matrix.diagonal fun r ↦ (Real.sqrt (nodeDeg Apos Aneg r))⁻¹
  have hconj : 1 - p • unsignedTrans Apos Aneg =
      Dinv * (1 - p • symmNormalizedAdj Apos Aneg) * D := by
    calc 1 - p • unsignedTrans Apos Aneg
        = Dinv * 1 * D - p • (Dinv * symmNormalizedAdj Apos Aneg * D) := by
          rw [unsignedTrans_eq_invSqrtDegMat_mul_symmNormalizedAdj hk, Matrix.mul_one,
            invSqrtDeg_diag_mul_sqrtDeg_diag hk]
      _ = Dinv * (1 - p • symmNormalizedAdj Apos Aneg) * D := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
  have hmul : (1 - p • unsignedTrans Apos Aneg) *
      (Dinv * (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ * D) = 1 := by
    calc (1 - p • unsignedTrans Apos Aneg) * (Dinv * (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ * D)
        = Dinv * ((1 - p • symmNormalizedAdj Apos Aneg) * (D * Dinv) *
            (1 - p • symmNormalizedAdj Apos Aneg)⁻¹) * D := by rw [hconj]; simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [sqrtDeg_diag_mul_invSqrtDeg_diag hk, Matrix.mul_one, hinv, Matrix.mul_one,
            invSqrtDeg_diag_mul_sqrtDeg_diag hk]
  rw [Matrix.inv_eq_right_inv hmul]; simp [D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma scaled_one_sub_inv_symmNormalizedAdj_tendsto [DecidableEq V] [Nonempty V]
    {Apos Aneg : Matrix V V ℝ} (hsymm : (unsignedAdj Apos Aneg).IsSymm)
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) (i j : V) :
    Tendsto (fun p : ℝ ↦ (1 - p) * (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ i j)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.sqrt (nodeDeg Apos Aneg i) * Real.sqrt (nodeDeg Apos Aneg j) /
        ∑ m, nodeDeg Apos Aneg m)) := by
  let S := symmNormalizedAdj Apos Aneg; let hS := symmNormalizedAdj_isHermitian hsymm
  have hSirr : S.IsIrreducible := isIrreducible_symmNormalizedAdj hpos hneg hk hconn
  let u₀ : V → ℝ := fun m ↦ Real.sqrt (nodeDeg Apos Aneg m)
  have hu₀_pos : ∀ m, 0 < u₀ m := fun m ↦ Real.sqrt_pos.mpr (hk m)
  have hSu₀ : S *ᵥ u₀ = (1 : ℝ) • u₀ := by
    ext m; simp only [Matrix.mulVec, dotProduct, symmNormalizedAdj_apply, S, u₀, one_smul]
    simp_rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hk _)), mul_one,
      ← Finset.mul_sum, unsignedAdj_apply, ← nodeDeg_def]
    field_simp [Real.sqrt_ne_zero'.mpr (hk m)]; exact (Real.sq_sqrt (hk m).le).symm
  have hperr : Matrix.perronRoot S = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hSirr zero_le_one hu₀_pos hSu₀
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let r₀ : V := e ⟨0, Fintype.card_pos⟩
  have hr₀_eig : hS.eigenvalues r₀ = 1 := by
    simpa [Matrix.IsHermitian.eigenvalues, r₀, e, S, hperr] using
      hS.eigenvalues₀_zero_eq_perronRoot (fun a b ↦ hSirr.nonneg a b)
  have hr_lt : ∀ r : V, r ≠ r₀ → hS.eigenvalues r < 1 := fun r hr ↦ by
    have hk0 : (e.symm r : ℕ) ≠ 0 := fun h0 ↦ hr (by
      simpa [r₀] using congrArg e (Fin.ext h0 : e.symm r = ⟨0, Fintype.card_pos⟩))
    simpa [Matrix.IsHermitian.eigenvalues, e, S, hperr] using
      hS.eigenvalues₀_lt_perronRoot_of_isIrreducible hSirr (Nat.pos_of_ne_zero hk0)
  let tot : ℝ := ∑ m : V, nodeDeg Apos Aneg m
  have htot_pos : 0 < tot := Finset.sum_pos (fun m _ ↦ hk m) Finset.univ_nonempty
  let y₀ : V → ℝ := (Real.sqrt tot)⁻¹ • u₀
  have hy₀_norm : y₀ ⬝ᵥ y₀ = 1 := by
    simp only [dotProduct, y₀, Pi.smul_apply, smul_eq_mul, u₀]
    simp_rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt htot_pos.le,
      Real.mul_self_sqrt (hk _).le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ htot_pos.ne'
  have hy₀_perron : y₀ = Matrix.perronVec S :=
    Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm (μ := Matrix.perronRoot S) hSirr
      (fun m ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hu₀_pos m).le) hy₀_norm
      (by rw [hperr, one_smul, show y₀ = (Real.sqrt tot)⁻¹ • u₀ from rfl, Matrix.mulVec_smul,
        hSu₀, one_smul])
  obtain ⟨c, hc⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hSirr
    (by rw [hperr, ← hr₀_eig]; exact hS.mulVec_eigenvectorBasis r₀)
  have hc2 : c ^ 2 = 1 := by
    have hbnorm : ⇑(hS.eigenvectorBasis r₀) ⬝ᵥ ⇑(hS.eigenvectorBasis r₀) = 1 := by
      have h1 := hS.eigenvectorBasis.orthonormal.1 r₀
      have h2 := real_inner_self_eq_norm_sq (hS.eigenvectorBasis r₀)
      rw [h1, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa using h2
    rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Matrix.perronVec_dotProduct_self hSirr] at hbnorm; nlinarith
  have hprod_r0 : hS.eigenvectorBasis r₀ i * hS.eigenvectorBasis r₀ j =
      Real.sqrt (nodeDeg Apos Aneg i) * Real.sqrt (nodeDeg Apos Aneg j) / tot := by
    rw [show hS.eigenvectorBasis r₀ i = c * y₀ i from hy₀_perron ▸ congrFun hc i,
      show hS.eigenvectorBasis r₀ j = c * y₀ j from hy₀_perron ▸ congrFun hc j]
    calc (c * y₀ i) * (c * y₀ j) = c ^ 2 * (y₀ i * y₀ j) := by ring
      _ = Real.sqrt (nodeDeg Apos Aneg i) * Real.sqrt (nodeDeg Apos Aneg j) /
            (Real.sqrt tot ^ 2) := by
          rw [hc2, one_mul]; simp only [y₀, u₀, Pi.smul_apply, smul_eq_mul]; ring
      _ = _ := by rw [Real.sq_sqrt htot_pos.le]
  have hterm : ∀ r : V, Tendsto (fun p : ℝ ↦ ((1 - p) / (1 - p * hS.eigenvalues r)) *
      hS.eigenvectorBasis r i * hS.eigenvectorBasis r j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if r = r₀ then hS.eigenvectorBasis r i * hS.eigenvectorBasis r j else 0)) := by
    intro r; rcases eq_or_ne r r₀ with rfl | hr
    · simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [hr₀_eig, mul_one, div_self (sub_ne_zero.mpr (ne_of_gt hp)), one_mul]
    · simp only [hr, ↓reduceIte]
      have hne1 : 1 - 1 * hS.eigenvalues r ≠ 0 := by linarith [hr_lt r hr]
      have hcont : ContinuousAt (fun p : ℝ ↦ ((1 - p) / (1 - p * hS.eigenvalues r)) *
          hS.eigenvectorBasis r i * hS.eigenvectorBasis r j) 1 :=
        (((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hne1).mul
          continuousAt_const).mul continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto (fun p : ℝ ↦ ∑ r : V, ((1 - p) / (1 - p * hS.eigenvalues r)) *
      hS.eigenvectorBasis r i * hS.eigenvectorBasis r j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.sqrt (nodeDeg Apos Aneg i) * Real.sqrt (nodeDeg Apos Aneg j) / tot)) := by
    simpa [hprod_r0] using tendsto_finsetSum Finset.univ fun r _ ↦ hterm r
  refine hsum_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with p hp
  rw [(inv_one_sub_smul_symmNormalizedAdj_eq hsymm hpos hneg hk hp).2 i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- As $p \to 1^-$, $\mathbf{n}_i(p) \to \pi$ for any symmetric strongly connected network
(without assuming aperiodicity). -/
theorem unsignedRwrStationary_tendsto_stationaryDist [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) (i : V) :
    Tendsto (fun p : ℝ ↦ unsignedRwrStationary Apos Aneg p i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (unsignedStationaryDist Apos Aneg)) := by
  have : Nonempty V := ⟨i⟩; rw [tendsto_pi_nhds]; intro j
  have hscale : Tendsto (fun p : ℝ ↦ (Real.sqrt (nodeDeg Apos Aneg i))⁻¹ *
      ((1 - p) * (1 - p • symmNormalizedAdj Apos Aneg)⁻¹ i j) * Real.sqrt (nodeDeg Apos Aneg j))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((Real.sqrt (nodeDeg Apos Aneg i))⁻¹ *
      (Real.sqrt (nodeDeg Apos Aneg i) * Real.sqrt (nodeDeg Apos Aneg j) /
      ∑ m, nodeDeg Apos Aneg m) * Real.sqrt (nodeDeg Apos Aneg j))) :=
    (tendsto_const_nhds.mul
      (scaled_one_sub_inv_symmNormalizedAdj_tendsto hsymm hpos hneg hk hconn i j)).mul
      tendsto_const_nhds
  have hlim_eq : (Real.sqrt (nodeDeg Apos Aneg i))⁻¹ * (Real.sqrt (nodeDeg Apos Aneg i) *
      Real.sqrt (nodeDeg Apos Aneg j) / ∑ m, nodeDeg Apos Aneg m) *
      Real.sqrt (nodeDeg Apos Aneg j) = unsignedStationaryDist Apos Aneg j := by
    rw [unsignedStationaryDist_apply]
    field_simp [Real.sqrt_ne_zero'.mpr (hk i)]; rw [Real.sq_sqrt (hk j).le]
  rw [hlim_eq] at hscale
  refine hscale.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  have hinv := (inv_one_sub_smul_symmNormalizedAdj_eq hsymm hpos hneg hk
    ⟨by linarith [hp.1], hp.2⟩).1
  rw [unsignedRwrStationary_apply, inv_one_sub_smul_unsignedTrans_apply hk p hinv i j]; ring

/-- As $p \to 1^-$, $\kappa_{ij}(p) \to k_i k_j / \sum_r k_r$ ($= k_i k_j / (2M)$). -/
theorem unsignedRwrKernel_tendsto_outerProduct [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hsymm : (unsignedAdj Apos Aneg).IsSymm) (hpos : ∀ i j, 0 ≤ Apos i j)
    (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hconn : (unsignedAdj Apos Aneg).IsStronglyConnected) (i j : V) :
    Tendsto (fun p : ℝ ↦ unsignedRwrKernel Apos Aneg p i j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (nodeDeg Apos Aneg i * nodeDeg Apos Aneg j / ∑ r, nodeDeg Apos Aneg r)) := by
  have hmul := (tendsto_const_nhds (x := nodeDeg Apos Aneg i)).mul ((tendsto_pi_nhds.mp
    (unsignedRwrStationary_tendsto_stationaryDist hsymm hpos hneg hk hconn i)) j)
  rw [unsignedStationaryDist_apply, ← mul_div_assoc] at hmul
  exact hmul.congr fun p ↦ by simp [unsignedRwrKernel_apply, unsignedRwrStationary_apply]; ring

/-- `SimpleGraph` specialization: $\kappa_{ij}(p) \to k_i k_j / (2M)$ as $p \to 1^-$. -/
theorem unsignedRwrKernel_simpleSigned_tendsto_outerProduct [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (isPos : V → V → Prop) [DecidableRel G.Adj] (hconn : G.Connected)
    (i j : V) :
    Tendsto (fun p : ℝ ↦
        unsignedRwrKernel (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) p i j)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)))) := by
  have hk := simpleSigned_nodeDeg_pos G isPos (simpleSigned_degree_pos_of_connected G hconn)
  have hlim := unsignedRwrKernel_tendsto_outerProduct (simpleSigned_isSymm G isPos)
    (simpleSignedPosAdj_nonneg G isPos) (simpleSignedNegAdj_nonneg G isPos) hk
    (simpleSigned_isStronglyConnected_of_connected G isPos hconn) i j
  have hsum : ∑ r, nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) r =
      2 * (G.edgeFinset.card : ℝ) := by
    simp_rw [nodeDeg_simpleSigned]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum] at hlim
  simpa only [nodeDeg_simpleSigned] using hlim

private lemma continuousAt_inv_one_sub_smul [DecidableEq V] (M : Matrix V V ℝ) :
    ContinuousAt (fun p : ℝ ↦ (1 - p • M)⁻¹) 0 := by
  have hlin : ContinuousAt (fun p : ℝ ↦ 1 - p • M) 0 :=
    continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  have hinv : ContinuousAt (Inv.inv : Matrix V V ℝ → Matrix V V ℝ) (1 - (0 : ℝ) • M) := by
    simpa using continuousAt_matrix_inv (1 : Matrix V V ℝ) (by simp)
  exact ContinuousAt.comp (f := fun p : ℝ ↦ 1 - p • M) hinv hlin

/-- As $p \to 0$, the unsigned RWR similarity kernel $\kappa(p)$ converges to $K$. -/
theorem unsignedRwrKernel_tendsto_zero [DecidableEq V] (Apos Aneg : Matrix V V ℝ) :
    Tendsto (fun p : ℝ ↦ unsignedRwrKernel Apos Aneg p) (nhds 0) (nhds (degMat Apos Aneg)) := by
  have hcont : ContinuousAt (fun p : ℝ ↦ unsignedRwrKernel Apos Aneg p) 0 :=
    ((continuousAt_const.sub continuousAt_id).smul
      (continuousAt_const.mul (continuousAt_inv_one_sub_smul _))).congr
      (Filter.Eventually.of_forall fun p ↦ (unsignedRwrKernel_def Apos Aneg p).symm)
  simpa [unsignedRwrKernel_zero] using hcont.tendsto

/-- As $p \to 0^+$, the unsigned RWR similarity kernel $\kappa(p)$ converges to $K$. -/
theorem unsignedRwrKernel_tendsto_zero_nhdsWithin [DecidableEq V] (Apos Aneg : Matrix V V ℝ) :
    Tendsto (fun p : ℝ ↦ unsignedRwrKernel Apos Aneg p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (degMat Apos Aneg)) :=
  (unsignedRwrKernel_tendsto_zero Apos Aneg).mono_left nhdsWithin_le_nhds

/-- Entrywise derivative at $p = 0$: $\kappa'(0) = A_u - K$ when all node degrees are nonzero. -/
theorem unsignedRwrKernel_hasDerivAt_zero [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (i j : V) :
    HasDerivAt (fun p : ℝ ↦ unsignedRwrKernel Apos Aneg p i j)
      ((unsignedAdj Apos Aneg - degMat Apos Aneg) i j) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]; let T := unsignedTrans Apos Aneg
  have hdet : Continuous (fun p : ℝ ↦ (1 - p • T).det) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have hunit : ∀ᶠ p : ℝ in nhds 0, IsUnit (1 - p • T) :=
    (hdet.continuousAt.eventually_ne (by simp : (1 - (0 : ℝ) • T).det ≠ 0)).mono
      fun _ hp ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hp)
  have hslope_lim : Tendsto
      (fun p : ℝ ↦ ((unsignedAdj Apos Aneg - degMat Apos Aneg) * (1 - p • T)⁻¹) i j)
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds ((unsignedAdj Apos Aneg - degMat Apos Aneg) i j)) := by
    have hmul : Tendsto (fun p : ℝ ↦ (unsignedAdj Apos Aneg - degMat Apos Aneg) * (1 - p • T)⁻¹)
        (nhdsWithin (0 : ℝ) ({0}ᶜ))
        (nhds ((unsignedAdj Apos Aneg - degMat Apos Aneg) * (1 - (0 : ℝ) • T)⁻¹)) :=
      (tendsto_const_nhds (x := unsignedAdj Apos Aneg - degMat Apos Aneg)).mul
        ((continuousAt_inv_one_sub_smul T).tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_smul, sub_zero, inv_one, Matrix.mul_one] at hmul
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hmul
  refine hslope_lim.congr' ?_
  filter_upwards [hunit.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hne
  have hmul_inv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp)
  have hsplit : (1 - p) • (1 - p • T)⁻¹ - 1 = p • ((T - 1) * (1 - p • T)⁻¹) := by
    calc (1 - p) • (1 - p • T)⁻¹ - 1
        = ((1 - p) • (1 : Matrix V V ℝ) - (1 - p • T)) * (1 - p • T)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hmul_inv]
      _ = p • ((T - 1) * (1 - p • T)⁻¹) := by
          rw [← Matrix.smul_mul]; congr 1; ext a b
          simp [Matrix.one_apply]; split_ifs <;> ring
  have hkdiff : unsignedRwrKernel Apos Aneg p - unsignedRwrKernel Apos Aneg 0 =
      p • ((unsignedAdj Apos Aneg - degMat Apos Aneg) * (1 - p • T)⁻¹) := by
    rw [unsignedRwrKernel_zero, unsignedRwrKernel_def]
    calc (1 - p) • (degMat Apos Aneg * (1 - p • T)⁻¹) - degMat Apos Aneg
        = degMat Apos Aneg * ((1 - p) • (1 - p • T)⁻¹ - 1) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = p • ((unsignedAdj Apos Aneg - degMat Apos Aneg) * (1 - p • T)⁻¹) := by
          rw [hsplit, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
            degMat_mul_unsignedTrans hk]
  have hentry := congrFun (congrFun hkdiff i) j
  rw [Matrix.sub_apply] at hentry
  have hp0 : p ≠ 0 := by simpa using hne
  rw [slope_def_field, sub_zero, hentry, Matrix.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hp0]

end UnsignedRWRLimits

end Papers.arxiv_2406_08034
