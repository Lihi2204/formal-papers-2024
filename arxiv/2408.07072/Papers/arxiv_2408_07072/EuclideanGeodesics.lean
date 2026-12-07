module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import PaperLib.Geometry.Riemannian.StiefelGeodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.MatrixExpIdentities
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Papers.arxiv_2408_07072.LowerBounds
import Papers.arxiv_2408_07072.UpperBounds
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-!
# Euclidean Diameter, Minimal Geodesics $\gamma_k$, and Appendix A

Formalizes Sections 6.4–6.5 (Theorems 6.6, 6.8, 6.10, and 6.11) and Appendix A of
`Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian metrics`
(`arXiv:2408.07072v1`), including:

* **Theorem 6.6 (`thm_Euclideandiameter_antipode`, `thm_Euclideandiameter`)**: the Euclidean
  diameter of $\mathrm{St}(n, p)$ for $2p \le n$ equals $\pi\sqrt{p}$, attained iff
  $\tilde{U} = -U$.
* **Theorem 6.8 (`thm_reachlinearbound`)**: full attainment of the linear upper bound on
  $h_k(U)$ and $\widehat{M}_{\mathrm{E}}(2\sqrt{k}) = M_{\mathrm{E}}(2\sqrt{k})$ for all
  $1 \le k \le p$.
* **Appendix A (`app_Euclideanexponential`)**: closed-form Riemannian exponential
  $\mathrm{Exp}_{\mathrm{E}, U}(U \breve{A} + u_\perp \breve{B}) = -U$ on $\mathrm{St}(n, 3)$.
* **Theorems 6.10 & 6.11 (`gammaHk`, `thm_Euclidean_minimality`,
  `thm_Euclidean_geodesics_dist`)**: explicit minimal Euclidean geodesics $\gamma_k$ from $U$
  to $h_k(U)$ and their exact chord-to-geodesic-distance formula.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v1`):
  Section 6.4 (`\label{thm:Euclideandiameter}`), Section 6.5 (`\label{thm:reachlinearbound}`,
  `\label{eq:Euclidean_to_hk}`, `\label{thm:Euclidean_minimality}`,
  `\label{thm:Euclidean_geodesics_dist}`), and Appendix A (`\label{app:Euclideanexponential}`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

/-! ### Internal matrix, ODE, and geodesic-speed helpers -/

private lemma exp_stiefelTop_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ht : @IsTopologicalRing (Matrix m m ℝ)
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) _} (M : Matrix m m ℝ) :
    @NormedSpace.exp (Matrix m m ℝ) _
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) ht M = NormedSpace.exp M := by
  convert rfl; rfl

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

private lemma frobenius_norm_sq_submatrix_equiv {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (M : Matrix β₁ β₂ ℝ) :
    ‖M.submatrix e₁ e₂‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.submatrix_apply]
  rw [← e₁.sum_comp fun i ↦ ∑ j : β₂, (M i j) ^ 2]
  exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ (M (e₁ i) j) ^ 2

private lemma frobenius_norm_sq_mul_left_of_stiefel {m k n : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n]
    {W : Matrix m k ℝ} (hW : Wᵀ * W = 1) (X : Matrix k n ℝ) : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, hW, Matrix.mul_one]

private lemma exp_transpose_mul_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    (NormedSpace.exp (s • K))ᵀ * NormedSpace.exp (s • K) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_neg_mul_exp (s • K)

private lemma exp_mul_transpose_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    NormedSpace.exp (s • K) * (NormedSpace.exp (s • K))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_mul_exp_neg (s • K)

private lemma exp_smul_mul_self_comm {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (s : ℝ) :
    NormedSpace.exp (s • X) * X = X * NormedSpace.exp (s • X) :=
  ((Commute.refl X).smul_left s).exp_left.eq

private lemma transpose_fromCols_mul_self_aux {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {p : ℕ} {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) :
    (Matrix.fromCols U Q)ᵀ * Matrix.fromCols U Q = 1 := by
  have hUQ : Uᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hQU
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hU, hUQ, hQU, hQ,
    Matrix.fromBlocks_one]

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    (mulLinearMap ℝ (l := l) (m := m) (n := n) (A := ℝ)).mkContinuous₂ 1 fun X Y ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul X Y
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma exp_smul_eq_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (Y : ℝ → Matrix m m ℝ) (hY0 : Y 0 = 1)
    (hY' : ∀ t : ℝ, HasDerivAt Y (X * Y t) t) (t : ℝ) :
    NormedSpace.exp (t • X) = Y t := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun r ↦ NormedSpace.exp (r • (-X)) * Y r) 0 s := fun s ↦
    (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s) (hY' s)).congr_deriv
      (by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have heq : NormedSpace.exp (t • (-X)) * Y t = 1 := by
    simpa [hY0] using is_const_of_deriv_eq_zero
      (fun s ↦ (hconst s).differentiableAt) (fun s ↦ (hconst s).deriv) t 0
  calc NormedSpace.exp (t • X)
      = (NormedSpace.exp (t • X) * NormedSpace.exp (-(t • X))) * Y t := by
          rw [← smul_neg, Matrix.mul_assoc, heq, Matrix.mul_one]
    _ = Y t := by
          rw [← Matrix.exp_add_of_commute (t • X) (-(t • X)) (Commute.refl (t • X)).neg_right,
            add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]

private lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℝ) :
    NormedSpace.exp (X.submatrix e e) = (NormedSpace.exp X).submatrix e e := by
  let L : Matrix β β ℝ →L[ℝ] Matrix α α ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.submatrix e e
        map_add' := fun _ _ ↦ by ext i j; rfl
        map_smul' := fun _ _ ↦ by ext i j; rfl } 1 fun M ↦ by
      change ‖M.submatrix e e‖ ≤ 1 * ‖M‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        frobenius_norm_sq_submatrix_equiv e e M]
  have hY' : ∀ s : ℝ, HasDerivAt (fun r ↦ (NormedSpace.exp (r • X)).submatrix e e)
      ((X.submatrix e e) * (NormedSpace.exp (s • X)).submatrix e e) s := fun s ↦ by
    refine (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s)).congr_deriv ?_
    change ((NormedSpace.exp (s • X) * X).submatrix e e) = _
    rw [exp_smul_mul_self_comm, Matrix.submatrix_mul_equiv]
  simpa using exp_smul_eq_of_hasDerivAt (X.submatrix e e)
    (fun r ↦ (NormedSpace.exp (r • X)).submatrix e e) (by simp) hY' 1

private lemma one_sub_cos_eq_two_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- Constant speed formula $\|\dot{\gamma}(t)\|_\beta = \sqrt{\beta \|A\|_{\mathrm{F}}^2 +
\|B\|_{\mathrm{F}}^2}$ along a $\beta$-geodesic on $\mathrm{St}(\iota, p)$. -/
theorem norm_curveVelocity_betaGeodesic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {p : ℕ} {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (Stiefel.modelCorners (EuclideanSpace ℝ ι) p)
        (Stiefel.betaGeodesic hβ B hU hQ hQU hA) t‖ = Real.sqrt (β * ‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  classical
  let γW := Stiefel.betaGeodesic hβ B hU hQ hQU hA
  let x := γW t
  let v := TauCeti.Manifold.curveVelocity (Stiefel.modelCorners (EuclideanSpace ℝ ι) p) γW t
  have hnorm_sq : ‖v‖ ^ 2 = β * ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [Stiefel.norm_sq_withBetaMetric x v]
    let W := Matrix.fromCols U Q * NormedSpace.exp (t • Stiefel.betaGeodesicGenerator A B β)
    let I₀ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows 1 0
    let C₁ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows A B
    let E := NormedSpace.exp (((1 - 2 * β) * t) • A)
    have hW : Wᵀ * W = 1 := by
      simp only [W, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.fromCols U Q)ᵀ,
        transpose_fromCols_mul_self_aux hU hQ hQU, Matrix.one_mul]
      exact exp_transpose_mul_self_of_skew (Stiefel.transpose_betaGeodesicGenerator hA B β) t
    have hEEt : E * Eᵀ = 1 := exp_mul_transpose_self_of_skew hA ((1 - 2 * β) * t)
    have hX_eq : Stiefel.toMatrix x.ofWithMetric = W * I₀ * E := by
      rw [Stiefel.toMatrix_ofWithMetric_betaGeodesic hβ B hU hQ hQU hA t,
        Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq, exp_stiefelTop_eq]
    have hΔ := Stiefel.withBetaTangentToMatrix_curveVelocity_betaGeodesic hβ B hU hQ hQU hA t
    rw [Stiefel.deriv_betaGeodesicMatrix, exp_stiefelTop_eq, exp_stiefelTop_eq] at hΔ
    have hI₀C₁ : I₀ᵀ * C₁ = A := by
      simp [I₀, C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    have hvert_mat : (Stiefel.toMatrix x.ofWithMetric)ᵀ * Stiefel.withBetaTangentToMatrix x v =
        Eᵀ * A * E := by
      rw [hX_eq, hΔ]
      calc (W * I₀ * E)ᵀ * (W * C₁ * E)
          = Eᵀ * (I₀ᵀ * (Wᵀ * W) * C₁) * E := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Eᵀ * A * E := by rw [hW, Matrix.mul_one, hI₀C₁]
    have hvert_sq : ‖(Stiefel.toMatrix x.ofWithMetric)ᵀ * Stiefel.withBetaTangentToMatrix x v‖ ^ 2 =
        ‖A‖ ^ 2 := by
      rw [hvert_mat, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
      calc ((Eᵀ * A * E)ᵀ * (Eᵀ * A * E)).trace
          = (Eᵀ * (Aᵀ * (E * Eᵀ) * A * E)).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((Aᵀ * A * E) * Eᵀ).trace := by rw [hEEt, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (Aᵀ * A).trace := by rw [Matrix.mul_assoc (Aᵀ * A) E Eᵀ, hEEt, Matrix.mul_one]
    have htot_sq : ‖Stiefel.withBetaTangentToMatrix x v‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
      rw [hΔ, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace A,
        frobenius_norm_sq_eq_trace B]
      have hC₁ : C₁ᵀ * C₁ = Aᵀ * A + Bᵀ * B := by
        simp [C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
      calc ((W * C₁ * E)ᵀ * (W * C₁ * E)).trace
          = (Eᵀ * (C₁ᵀ * (Wᵀ * W) * C₁ * E)).trace := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((C₁ᵀ * C₁ * E) * Eᵀ).trace := by rw [hW, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (Aᵀ * A).trace + (Bᵀ * B).trace := by
            rw [Matrix.mul_assoc (C₁ᵀ * C₁) E Eᵀ, hEEt, Matrix.mul_one, hC₁, Matrix.trace_add]
    have hpyth := Stiefel.norm_sq_eq_vertical_add_horizontal
      (Stiefel.transpose_toMatrix_mul_self x.ofWithMetric) (Stiefel.withBetaTangentToMatrix x v)
    have hhoriz_sq : ‖(1 - Stiefel.toMatrix x.ofWithMetric *
        (Stiefel.toMatrix x.ofWithMetric)ᵀ) * Stiefel.withBetaTangentToMatrix x v‖ ^ 2 =
        ‖B‖ ^ 2 := by linarith
    rw [hvert_sq, hhoriz_sq]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma euclideanDist_le_of_betaGeodesic_segment {n p : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {U : Matrix (Fin n) (Fin p) ℝ} {Q : Matrix (Fin n) κ ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A)
    {a b : ℝ} (hab : a ≤ b) :
    let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
      fun t ↦ (Stiefel.betaGeodesic zero_lt_one B hU hQ hQU hA t).ofWithMetric
    euclideanDist n p (γ a) (γ b) ≤ (b - a) * Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  intro γ
  let γW := Stiefel.betaGeodesic zero_lt_one B hU hQ hQU hA
  have hγW_cd : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
      γW (Icc a b) :=
    (Stiefel.contMDiff_betaGeodesic zero_lt_one B hU hQ hQU hA (r := 1)).contMDiffOn
  have hlen : Manifold.pathELength (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) γW a b =
      ENNReal.ofReal ((b - a) * Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2)) := by
    rw [TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq fun t _ ↦ by
      simpa only [one_mul] using norm_curveVelocity_betaGeodesic zero_lt_one B hU hQ hQU hA t]
    simp [ENNReal.ofReal_mul (sub_nonneg.mpr hab), mul_comm]
  have hle : euclideanEDist n p (γ a) (γ b) ≤
      ENNReal.ofReal ((b - a) * Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2)) := by
    rw [euclideanEDist_def, Stiefel.betaEDist_def,
      Stiefel.toWithBeta_ofWithMetric (γW a), Stiefel.toWithBeta_ofWithMetric (γW b), ← hlen]
    exact Manifold.riemannianEDist_le_pathELength hγW_cd rfl rfl hab
  rw [euclideanDist_def, Stiefel.betaDist_def, ← euclideanEDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)))

/-! ### 1. Euclidean diameter of the Stiefel manifold (Section 6.4, Theorem 6.6) -/

/-- **Theorem 6.6 (Antipodal distance):** when $2p \le n$, every $U \in \mathrm{St}(n, p)$ has
Euclidean geodesic distance $d_{\mathrm{E}}(U, -U) = \pi\sqrt{p}$ from its antipode $-U$. -/
theorem thm_Euclideandiameter_antipode {n p : ℕ} (h2p : 2 * p ≤ n)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U (negStiefel U) = Real.pi * Real.sqrt (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have hU : negStiefel U = U := Subtype.ext (funext finZeroElim)
    simp [euclideanDist_def, hU]
  · have hnorm_neg : ‖Stiefel.toMatrix (negStiefel U) - Stiefel.toMatrix U‖ =
        2 * Real.sqrt (p : ℝ) := by
      rw [toMatrix_negStiefel, show -Stiefel.toMatrix U - Stiefel.toMatrix U =
        (-2 : ℝ) • Stiefel.toMatrix U by ext i j; simp; ring, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by norm_num), neg_neg, norm_toMatrix_eq_sqrt]
    have hnorm_pos : ‖Stiefel.toMatrix U - Stiefel.toMatrix (negStiefel U)‖ =
        2 * Real.sqrt (p : ℝ) := by
      rw [norm_sub_rev, hnorm_neg]
    have hle : euclideanDist n p U (negStiefel U) ≤ Real.pi * Real.sqrt (p : ℝ) := by
      have h := thm_linearbound h2p U (negStiefel U)
      rw [hnorm_neg] at h
      linarith
    have hge : Real.pi * Real.sqrt (p : ℝ) ≤ euclideanDist n p U (negStiefel U) := by
      have h := thm_Euclideanlowerbound (by omega : p < n) U (negStiefel U)
      rw [hnorm_pos] at h
      have hp0 : (2 * Real.sqrt (p : ℝ)) ≠ 0 := by positivity
      rw [div_self hp0, Real.arcsin_one] at h
      linarith
    exact le_antisymm hle hge

/-- **Theorem 6.6 (`\label{thm:Euclideandiameter}`):** when $2p \le n$, the diameter of
$(\mathrm{St}(n, p), \langle\cdot,\cdot\rangle_{\mathrm{E}})$ is $\pi\sqrt{p}$, and
$d_{\mathrm{E}}(U, \tilde{U}) = \pi\sqrt{p}$ if and only if $\tilde{U} = -U$. -/
theorem thm_Euclideandiameter {n p : ℕ} (h2p : 2 * p ≤ n) :
    sSup {d : ℝ | ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        d = euclideanDist n p U Ũ} = Real.pi * Real.sqrt (p : ℝ) ∧
      (∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        euclideanDist n p U Ũ ≤ Real.pi * Real.sqrt (p : ℝ)) ∧
      (∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        euclideanDist n p U Ũ = Real.pi * Real.sqrt (p : ℝ) ↔ Ũ = negStiefel U) := by
  have hub : ∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      euclideanDist n p U Ũ ≤ Real.pi * Real.sqrt (p : ℝ) := fun U Ũ ↦ by
    have h1 := thm_linearbound h2p U Ũ
    have h2 := norm_sub_toMatrix_le U Ũ
    have h3 : (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
        (Real.pi / 2) * (2 * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hiff : ∀ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      euclideanDist n p U Ũ = Real.pi * Real.sqrt (p : ℝ) ↔ Ũ = negStiefel U := by
    intro U Ũ
    refine ⟨fun heq ↦ ?_, fun hneg ↦ hneg ▸ thm_Euclideandiameter_antipode h2p U⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · exact Subtype.ext (funext finZeroElim)
    · have h1 := thm_linearbound h2p U Ũ
      rw [heq] at h1
      have hnorm_ge : 2 * Real.sqrt (p : ℝ) ≤ ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
        nlinarith [Real.pi_pos]
      have hnorm_eq : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = 2 * Real.sqrt (p : ℝ) :=
        le_antisymm (norm_sub_toMatrix_le U Ũ) hnorm_ge
      have hpar := norm_add_sq_real (Stiefel.toMatrix Ũ) (Stiefel.toMatrix U)
      have hsub := norm_sub_sq_real (Stiefel.toMatrix Ũ) (Stiefel.toMatrix U)
      have hadd_zero : ‖Stiefel.toMatrix Ũ + Stiefel.toMatrix U‖ ^ 2 = 0 := by
        have hsq : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ^ 2 = 4 * (p : ℝ) := by
          rw [hnorm_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        have hU : ‖Stiefel.toMatrix U‖ ^ 2 = (p : ℝ) := norm_sq_toMatrix U
        have hŨ : ‖Stiefel.toMatrix Ũ‖ ^ 2 = (p : ℝ) := norm_sq_toMatrix Ũ
        linarith
      have hsum0 : Stiefel.toMatrix Ũ + Stiefel.toMatrix U = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hadd_zero)
      apply Stiefel.toMatrix_injective
      rw [toMatrix_negStiefel]
      exact eq_neg_of_add_eq_zero_left hsum0
  refine ⟨le_antisymm ?_ ?_, hub, hiff⟩
  · let U₀ := rectIdStiefel (by omega : p ≤ n)
    refine csSup_le ⟨euclideanDist n p U₀ U₀, ⟨U₀, U₀, rfl⟩⟩ ?_
    rintro d ⟨U, Ũ, rfl⟩
    exact hub U Ũ
  · let U₀ := rectIdStiefel (by omega : p ≤ n)
    refine le_csSup ⟨Real.pi * Real.sqrt (p : ℝ), ?_⟩ ?_
    · rintro d ⟨U, Ũ, rfl⟩; exact hub U Ũ
    · exact ⟨U₀, negStiefel U₀, (thm_Euclideandiameter_antipode h2p U₀).symm⟩

/-! ### 2. Full attainment of the linear upper bound (Section 6.5, Theorem 6.8) -/

/-- **Theorem 6.8 (`\label{thm:reachlinearbound}`):** when $2p \le n$ and $1 \le k \le p$,
the first-$k$ column flip $h_k(U)$ attains the linear upper bound
$d_{\mathrm{E}}(U, h_k(U)) = \frac{\pi}{2} \|h_k(U) - U\|_{\mathrm{F}} = \pi \sqrt{k}$, and
$\widehat{M}_{\mathrm{E}}(2\sqrt{k}) = M_{\mathrm{E}}(2\sqrt{k})$. -/
theorem thm_reachlinearbound {n p k : ℕ} (h2p : 2 * p ≤ n) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U (flipFirstColsStiefel k U) =
        (Real.pi / 2) * ‖Stiefel.toMatrix (flipFirstColsStiefel k U) - Stiefel.toMatrix U‖ ∧
      euclideanDist n p U (flipFirstColsStiefel k U) = Real.pi * Real.sqrt (k : ℝ) ∧
      MHatE (2 * Real.sqrt (k : ℝ)) = MBeta n p 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) := by
  rcases lt_or_eq_of_le hkp with hlt | hkp_eq
  · exact thm_reachlinearbound_of_lt h2p hk1 hlt U
  · subst hkp_eq
    have hflip_neg : flipFirstColsStiefel k U = negStiefel U := Stiefel.toMatrix_injective <| by
      ext i j
      rw [toMatrix_flipFirstColsStiefel, toMatrix_negStiefel, flipFirstCols_apply,
        Matrix.neg_apply, ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]
    rw [hflip_neg]
    have hdist := thm_Euclideandiameter_antipode h2p U
    have hnorm : ‖Stiefel.toMatrix (negStiefel U) - Stiefel.toMatrix U‖ =
        2 * Real.sqrt (k : ℝ) := by
      rw [toMatrix_negStiefel, show -Stiefel.toMatrix U - Stiefel.toMatrix U =
        (-2 : ℝ) • Stiefel.toMatrix U by ext i j; simp; ring, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by norm_num), neg_neg, norm_toMatrix_eq_sqrt]
    refine ⟨?_, hdist, ?_⟩
    · rw [hdist, hnorm]; ring
    · have hM_le : MBeta n k 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) ≤
          Real.pi * Real.sqrt (k : ℝ) := by
        rw [MBeta_def]
        refine csSup_le ⟨euclideanDist n k U (negStiefel U),
            ⟨U, negStiefel U, hnorm, euclideanDist_def _ _ _ _⟩⟩ ?_
        rintro d ⟨U', Ũ', _, rfl⟩
        rw [← euclideanDist_def]
        exact (thm_Euclideandiameter h2p).2.1 U' Ũ'
      have hM_eq : MBeta n k 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) =
          Real.pi * Real.sqrt (k : ℝ) :=
        le_antisymm hM_le <| by
          rw [← hdist, euclideanDist_def]
          exact le_MBeta_of_dist_eq (by omega) zero_lt_one hnorm
      rw [hM_eq, MHatE_def]
      have hk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
      split_ifs with hle2
      · have hsqrt1 : Real.sqrt (k : ℝ) = 1 := by linarith
        rw [hsqrt1, mul_one, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.arcsin_one]; ring
      · ring

/-! ### 3. Appendix A Riemannian exponential computation (`\label{app:Euclideanexponential}`) -/

/-- **Appendix A (`\label{app:Euclideanexponential}`):** for $U \in \mathrm{St}(n, 3)$,
$u_\perp \in \mathrm{St}(n, 1)$ with $u_\perp^\top U = 0$, and
$\Delta = U \breve{A} + u_\perp \breve{B}$, the Euclidean Riemannian exponential satisfies
$\mathrm{Exp}_{\mathrm{E}, U}(\Delta) = -U$. -/
theorem app_Euclideanexponential {n : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 3)
    (u_perp : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1)
    (horth : (Stiefel.toMatrix u_perp)ᵀ * Stiefel.toMatrix U = 0)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 3)
      (Stiefel.toWithBeta zero_lt_one U))
    (hΔ : Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta zero_lt_one U) Δ =
      Stiefel.toMatrix U * breveA + Stiefel.toMatrix u_perp * breveB) :
    (TauCeti.Manifold.riemannianExp (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 3)
      (Stiefel.WithBetaMetric (Fin n) 3 1 zero_lt_one)
      (Stiefel.toWithBeta zero_lt_one U) Δ).ofWithMetric = negStiefel U := by
  apply Stiefel.toMatrix_injective
  have hU_eq : Stiefel.toMatrix (Stiefel.toWithBeta zero_lt_one U).ofWithMetric =
      Stiefel.toMatrix U :=
        congrArg Stiefel.toMatrix (Stiefel.ofWithMetric_toWithBeta zero_lt_one U)
  have hU_orth := Stiefel.transpose_toMatrix_mul_self U
  have hUu : (Stiefel.toMatrix U)ᵀ * Stiefel.toMatrix u_perp = 0 := by
    simpa using congrArg Matrix.transpose horth
  have hA_def : breveA = (Stiefel.toMatrix (Stiefel.toWithBeta zero_lt_one U).ofWithMetric)ᵀ *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta zero_lt_one U) Δ := by
    rw [hU_eq, hΔ, Matrix.mul_add, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul,
      ← Matrix.mul_assoc, hUu, Matrix.zero_mul, add_zero]
  have hQB : Stiefel.toMatrix u_perp * breveB =
      (1 - Stiefel.toMatrix (Stiefel.toWithBeta zero_lt_one U).ofWithMetric *
        (Stiefel.toMatrix (Stiefel.toWithBeta zero_lt_one U).ofWithMetric)ᵀ) *
      Stiefel.withBetaTangentToMatrix (Stiefel.toWithBeta zero_lt_one U) Δ := by
    rw [hU_eq, hΔ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, hU_orth, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, hUu, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      add_sub_cancel_left]
  rw [Stiefel.toMatrix_riemannianExp_withBetaMetric zero_lt_one (Stiefel.toWithBeta zero_lt_one U) Δ
    (Stiefel.transpose_toMatrix_mul_self u_perp) (by simpa [hU_eq] using horth) hA_def hQB,
    Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def, hU_eq, exp_stiefelTop_eq,
    exp_stiefelTop_eq]
  have hgen : (1 : ℝ) • Matrix.fromBlocks ((2 * 1 : ℝ) • breveA) (-breveBᵀ) breveB 0 = breveM := by
    rw [one_smul, mul_one, breveM_def]
  have hang : ((1 - 2 * 1) * 1 : ℝ) • breveA = -breveA := by
    rw [show ((1 - 2 * 1) * 1 : ℝ) = -1 by ring, neg_one_smul]
  rw [hgen, hang, toMatrix_negStiefel]
  exact fromCols_mul_exp_breveM_mul_fromRows_mul_exp_neg_breveA
    (Stiefel.toMatrix U) (Stiefel.toMatrix u_perp)

/-! ### 4. Minimal Euclidean geodesics $\gamma_k$ to $h_k(U)$ (Theorems 6.10 and 6.11) -/

/-- Skew-symmetric $p \times p$ vertical generator $A^{(k)}$ for the minimal Euclidean geodesic
$\gamma_k$ from $U$ to $h_k(U)$ (Eq. 6.10). -/
noncomputable def gammaHkA (p k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  if 1 ≤ k ∧ k ≤ p then
    if Even k then
      Matrix.of fun i j ↦
        if h : (i : ℕ) < k ∧ (j : ℕ) < k then
          blockSkewA k Real.pi ⟨i, h.1⟩ ⟨j, h.2⟩
        else 0
    else if 3 ≤ k then
      Matrix.of fun i j ↦
        if h : (i : ℕ) < k - 3 ∧ (j : ℕ) < k - 3 then
          blockSkewA (k - 3) Real.pi ⟨i, h.1⟩ ⟨j, h.2⟩
        else if h2 : k - 3 ≤ (i : ℕ) ∧ (i : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
          breveA ⟨(i : ℕ) - (k - 3), by omega⟩ ⟨(j : ℕ) - (k - 3), by omega⟩
        else 0
    else 0
  else 0

/-- Horizontal $1 \times p$ generator $B^{(k)}$ for the minimal Euclidean geodesic $\gamma_k$
from $U$ to $h_k(U)$ (Eq. 6.10). -/
noncomputable def gammaHkB (p k : ℕ) : Matrix (Fin 1) (Fin p) ℝ :=
  if 1 ≤ k ∧ k ≤ p then
    if Even k then 0
    else if k = 1 then
      Matrix.of fun _ j ↦ if (j : ℕ) = 0 then Real.pi else 0
    else
      Matrix.of fun i j ↦
        if h : k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
          breveB i ⟨(j : ℕ) - (k - 3), by omega⟩
        else 0
  else 0

private lemma gammaHkA_apply_of_odd_ge3 {p k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hkp : k ≤ p)
    (i j : Fin p) :
    gammaHkA p k i j =
      if h : (i : ℕ) < k - 3 ∧ (j : ℕ) < k - 3 then
        blockSkewA (k - 3) Real.pi ⟨i, h.1⟩ ⟨j, h.2⟩
      else if h2 : k - 3 ≤ (i : ℕ) ∧ (i : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
        breveA ⟨(i : ℕ) - (k - 3), by omega⟩ ⟨(j : ℕ) - (k - 3), by omega⟩
      else 0 := by
  have hk1 : 1 ≤ k := by omega
  have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hkodd
  simp [gammaHkA, hk1, hkp, hne, hk3]

private lemma gammaHkB_apply_of_odd_ge3 {p k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hkp : k ≤ p)
    (i : Fin 1) (j : Fin p) :
    gammaHkB p k i j =
      if h : k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
        breveB i ⟨(j : ℕ) - (k - 3), by omega⟩
      else 0 := by
  have hk1 : 1 ≤ k := by omega
  have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hkodd
  have hne1 : k ≠ 1 := by omega
  simp [gammaHkB, hk1, hkp, hne, hne1]

/-- Skew-symmetry $(A^{(k)})^\top = -A^{(k)}$. -/
theorem transpose_gammaHkA (p k : ℕ) : (gammaHkA p k)ᵀ = -gammaHkA p k := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, gammaHkA]
  split_ifs with hk1 hk hk3
  · simp only [Matrix.of_apply]
    split_ifs with h1 h2 h3
    · simpa using congr_fun (congr_fun (transpose_blockSkewA k Real.pi)
        ⟨i, h1.2⟩) ⟨j, h1.1⟩
    · omega
    · omega
    · simp
  · simp only [Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · simpa using congr_fun (congr_fun (transpose_blockSkewA (k - 3) Real.pi)
        ⟨i, h1.2⟩) ⟨j, h1.1⟩
    · omega
    · omega
    · omega
    · simpa using congr_fun (congr_fun transpose_breveA
        ⟨(i : ℕ) - (k - 3), by omega⟩) ⟨(j : ℕ) - (k - 3), by omega⟩
    · omega
    · omega
    · omega
    · simp
  · simp
  · simp

private def evenKSplitP (p k : ℕ) (hkp : k ≤ p) : Fin k ⊕ Fin (p - k) ≃ Fin p where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr b => ⟨k + b.1, by omega⟩
  invFun j := if h : (j : ℕ) < k then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - k, by omega⟩
  left_inv x := by
    rcases x with a | b
    · simp [a.2]
    · simp [show ¬(k + (b : ℕ) < k) by omega]
  right_inv j := by
    dsimp only
    split_ifs with h
    · rfl
    · ext; dsimp; omega

private def k1SplitAug (p : ℕ) (hp : 1 ≤ p) :
    Fin 2 ⊕ Fin (p - 1) ≃ Fin p ⊕ Fin 1 where
  toFun
    | Sum.inl a => if (a : ℕ) = 0 then Sum.inl ⟨0, hp⟩ else Sum.inr 0
    | Sum.inr b => Sum.inl ⟨1 + b.1, by omega⟩
  invFun
    | Sum.inl j => if h : (j : ℕ) = 0 then Sum.inl 0 else Sum.inr ⟨j.1 - 1, by omega⟩
    | Sum.inr _ => Sum.inl 1
  left_inv x := by
    rcases x with a | b
    · fin_cases a <;> simp
    · simp
  right_inv x := by
    rcases x with j | r
    · dsimp only
      split_ifs with hj
      · exact congrArg Sum.inl (Fin.ext hj.symm)
      · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · fin_cases r; rfl

private def oddKSplitP (p k : ℕ) (hk3 : 3 ≤ k) (hkp : k ≤ p) :
    (Fin (k - 3) ⊕ Fin 3) ⊕ Fin (p - k) ≃ Fin p where
  toFun
    | Sum.inl (Sum.inl a) => ⟨a.1, by omega⟩
    | Sum.inl (Sum.inr b) => ⟨k - 3 + b.1, by omega⟩
    | Sum.inr c => ⟨k + c.1, by omega⟩
  invFun j :=
    if h1 : (j : ℕ) < k - 3 then Sum.inl (Sum.inl ⟨j.1, h1⟩)
    else if h2 : (j : ℕ) < k then Sum.inl (Sum.inr ⟨j.1 - (k - 3), by omega⟩)
    else Sum.inr ⟨j.1 - k, by omega⟩
  left_inv x := by
    rcases x with (a | b) | c
    · simp [a.2]
    · simp [show ¬(k - 3 + (b : ℕ) < k - 3) by omega, show k - 3 + (b : ℕ) < k by omega]
    · simp [show ¬(k + (c : ℕ) < k - 3) by omega, show ¬(k + (c : ℕ) < k) by omega]
  right_inv j := by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · ext; dsimp; omega
    · ext; dsimp; omega

private def oddKSplitAug (p k : ℕ) (hk3 : 3 ≤ k) (hkp : k ≤ p) :
    (Fin (k - 3) ⊕ (Fin 3 ⊕ Fin 1)) ⊕ Fin (p - k) ≃ Fin p ⊕ Fin 1 where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl ⟨a.1, by omega⟩
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inl ⟨k - 3 + b.1, by omega⟩
    | Sum.inl (Sum.inr (Sum.inr r)) => Sum.inr r
    | Sum.inr c => Sum.inl ⟨k + c.1, by omega⟩
  invFun
    | Sum.inl j =>
        if h1 : (j : ℕ) < k - 3 then Sum.inl (Sum.inl ⟨j.1, h1⟩)
        else if h2 : (j : ℕ) < k then Sum.inl (Sum.inr (Sum.inl ⟨j.1 - (k - 3), by omega⟩))
        else Sum.inr ⟨j.1 - k, by omega⟩
    | Sum.inr r => Sum.inl (Sum.inr (Sum.inr r))
  left_inv x := by
    rcases x with (a | (b | r)) | c
    · simp [a.2]
    · simp [show ¬(k - 3 + (b : ℕ) < k - 3) by omega, show k - 3 + (b : ℕ) < k by omega]
    · rfl
    · simp [show ¬(k + (c : ℕ) < k - 3) by omega, show ¬(k + (c : ℕ) < k) by omega]
  right_inv x := by
    rcases x with j | r
    · dsimp only
      split_ifs with h1 h2
      · rfl
      · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rfl

private lemma norm_sq_gammaHkA_add_norm_sq_gammaHkB {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ‖gammaHkA p k‖ ^ 2 + ‖gammaHkB p k‖ ^ 2 = (k : ℝ) * Real.pi ^ 2 := by
  by_cases hkeven : Even k
  · let e := evenKSplitP p k hkp
    have hsub : (gammaHkA p k).submatrix e e =
        Matrix.fromBlocks (blockSkewA k Real.pi) 0 0
          (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
      ext (a | a) (b | b) <;>
        simp [e, evenKSplitP, gammaHkA, hk1, hkp, hkeven, a.2, b.2]
    have hA : ‖gammaHkA p k‖ ^ 2 = ‖blockSkewA k Real.pi‖ ^ 2 := by
      rw [← frobenius_norm_sq_submatrix_equiv e e, hsub, frobenius_norm_sq_eq_sum_sq,
        frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
      simp
    have hB : gammaHkB p k = 0 := by simp [gammaHkB, hk1, hkp, hkeven]
    rw [hA, norm_sq_blockSkewA_of_even hkeven Real.pi, hB, norm_zero, zero_pow two_ne_zero,
      add_zero]
  · have hkodd : Odd k := Nat.not_even_iff_odd.mp hkeven
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hA : gammaHkA p 1 = 0 := by simp [gammaHkA, hkp, hkeven]
      have hB : ‖gammaHkB p 1‖ ^ 2 = Real.pi ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Finset.sum_eq_single ⟨0, hkp⟩]
        · simp [gammaHkB, hkp, hkeven]
        · intro j _ hj
          simp [gammaHkB, hkp, hkeven, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [hA, norm_zero, zero_pow two_ne_zero, zero_add, hB, Nat.cast_one, one_mul]
    · have hk3 : 3 ≤ k := by rcases hkodd with ⟨m, rfl⟩; omega
      have hmeven : Even (k - 3) := by rcases hkodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      let eP := oddKSplitP p k hk3 hkp
      have hsubA : (gammaHkA p k).submatrix eP eP =
          Matrix.fromBlocks (Matrix.fromBlocks (blockSkewA (k - 3) Real.pi) 0 0 breveA) 0 0
            (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
        ext ((a | a) | a) ((b | b) | b) <;>
          simp [eP, oddKSplitP, gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp, a.2, b.2] <;> omega
      have hA : ‖gammaHkA p k‖ ^ 2 = ‖blockSkewA (k - 3) Real.pi‖ ^ 2 + ‖breveA‖ ^ 2 := by
        rw [← frobenius_norm_sq_submatrix_equiv eP eP, hsubA, frobenius_norm_sq_eq_sum_sq,
          frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
        simp [Fintype.sum_sum_type]
      have hsubB : (gammaHkB p k).submatrix (Equiv.refl (Fin 1)) eP =
          Matrix.fromCols (Matrix.fromCols (0 : Matrix (Fin 1) (Fin (k - 3)) ℝ) breveB)
            (0 : Matrix (Fin 1) (Fin (p - k)) ℝ) := by
        ext i ((b | b) | b) <;>
          simp [eP, oddKSplitP, gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp] <;> omega
      have hB : ‖gammaHkB p k‖ ^ 2 = ‖breveB‖ ^ 2 := by
        rw [← frobenius_norm_sq_submatrix_equiv (Equiv.refl (Fin 1)) eP, hsubB,
          frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
        simp [Fintype.sum_sum_type]
      rw [hA, hB, norm_sq_blockSkewA_of_even hmeven Real.pi, norm_sq_breveA, norm_sq_breveB]
      have hkcast : ((k - 3 : ℕ) : ℝ) + 3 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk3
      linear_combination Real.pi ^ 2 * hkcast

/-- Explicit Euclidean geodesic curve $\gamma_k : \mathbb{R} \to \mathrm{St}(n, p)$ from $U$ to
$h_k(U)$ (Eq. 6.10, `\label{eq:Euclidean_to_hk}`). When $k$ is even, $\gamma_k$ is purely vertical
and independent of $u_\perp$; when $k$ is odd, $u_\perp \in \mathbb{R}^{n \times 1}$ is a unit
vector orthogonal to $U$. -/
def gammaHk {n p : ℕ} (k : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) (t : ℝ) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  if hk : Even k then
    (Stiefel.betaGeodesic zero_lt_one (Q := (0 : Matrix (Fin n) (Fin 0) ℝ))
      (0 : Matrix (Fin 0) (Fin p) ℝ)
      (Stiefel.transpose_toMatrix_mul_self U)
      (by ext i j; exact Fin.elim0 i) (by ext i j; exact Fin.elim0 i)
      (transpose_gammaHkA p k) t).ofWithMetric
  else
    have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    (Stiefel.betaGeodesic zero_lt_one (gammaHkB p k)
      (Stiefel.transpose_toMatrix_mul_self U)
      (hu_orth hodd) (hQU hodd)
      (transpose_gammaHkA p k) t).ofWithMetric

/-- Every curve $\gamma_k$ is a smooth all-time Euclidean geodesic on $\mathrm{St}(n, p)$. -/
theorem isGeodesicCurve_gammaHk {n p : ℕ} (k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) :
    TauCeti.Manifold.IsGeodesicCurve (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (fun t ↦ Stiefel.toWithBeta zero_lt_one (gammaHk k U u_perp hu_orth hQU t)) := by
  by_cases hk : Even k <;>
    simp only [gammaHk, hk, ↓reduceDIte, Stiefel.toWithBeta_ofWithMetric] <;>
    exact Stiefel.isGeodesicCurve_betaGeodesic zero_lt_one _ _ _ _ _

/-- Smoothness of $\gamma_k$. -/
theorem contMDiff_gammaHk {n p : ℕ} (k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) r
      (gammaHk k U u_perp hu_orth hQU) := by
  by_cases hk : Even k
  · have hfun : gammaHk k U u_perp hu_orth hQU = fun t ↦
        (Stiefel.betaGeodesic zero_lt_one (Q := (0 : Matrix (Fin n) (Fin 0) ℝ))
          (0 : Matrix (Fin 0) (Fin p) ℝ) (Stiefel.transpose_toMatrix_mul_self U)
          (by ext i j; exact Fin.elim0 i) (by ext i j; exact Fin.elim0 i)
          (transpose_gammaHkA p k) t).ofWithMetric :=
      funext fun t ↦ by simp only [gammaHk, hk, ↓reduceDIte]
    rw [hfun]
    exact TauCeti.WithMetric.contMDiff_ofWithMetric.comp
      (Stiefel.contMDiff_betaGeodesic zero_lt_one _ _ _ _ _)
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have hfun : gammaHk k U u_perp hu_orth hQU = fun t ↦
        (Stiefel.betaGeodesic zero_lt_one (gammaHkB p k)
          (Stiefel.transpose_toMatrix_mul_self U) (hu_orth hodd) (hQU hodd)
          (transpose_gammaHkA p k) t).ofWithMetric :=
      funext fun t ↦ by simp only [gammaHk, hk, ↓reduceDIte]
    rw [hfun]
    exact TauCeti.WithMetric.contMDiff_ofWithMetric.comp
      (Stiefel.contMDiff_betaGeodesic zero_lt_one _ _ _ _ _)

/-- Initial value $\gamma_k(0) = U$. -/
theorem gammaHk_zero {n p : ℕ} (k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) :
    gammaHk k U u_perp hu_orth hQU 0 = U := by
  apply Stiefel.toMatrix_injective
  by_cases hk : Even k <;>
    simp [gammaHk, hk, Stiefel.toMatrix_ofWithMetric_betaGeodesic, Stiefel.betaGeodesicMatrix_zero]

private lemma betaCurveLength_gammaHk {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) :
    Stiefel.betaCurveLength (Fin n) p 1
      (Stiefel.toMatrix ∘ gammaHk k U u_perp hu_orth hQU) = Real.pi * Real.sqrt (k : ℝ) := by
  have hspeed_sq := norm_sq_gammaHkA_add_norm_sq_gammaHkB hk1 hkp
  have hsqrt_eq : Real.sqrt (1 * ‖gammaHkA p k‖ ^ 2 + ‖gammaHkB p k‖ ^ 2) =
      Real.pi * Real.sqrt (k : ℝ) := by
    rw [one_mul, hspeed_sq, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
      (gammaHk k U u_perp hu_orth hQU) (Icc 0 1) :=
    (contMDiff_gammaHk k U u_perp hu_orth hQU (r := 1)).contMDiffOn
  rw [← Stiefel.toReal_betaPathELength_eq_betaCurveLength zero_lt_one hγ_cd,
    Stiefel.betaPathELength_def]
  by_cases hk : Even k
  · have hB0 : gammaHkB p k = 0 := by simp [gammaHkB, hk1, hkp, hk]
    have hsqrt_even : Real.sqrt (1 * ‖gammaHkA p k‖ ^ 2 +
        ‖(0 : Matrix (Fin 0) (Fin p) ℝ)‖ ^ 2) = Real.pi * Real.sqrt (k : ℝ) := by
      simpa [hB0] using hsqrt_eq
    rw [show (fun t ↦ Stiefel.toWithBeta zero_lt_one (gammaHk k U u_perp hu_orth hQU t)) =
        Stiefel.betaGeodesic zero_lt_one (Q := (0 : Matrix (Fin n) (Fin 0) ℝ))
          (0 : Matrix (Fin 0) (Fin p) ℝ)
          (Stiefel.transpose_toMatrix_mul_self U)
          (by ext i j; exact Fin.elim0 i) (by ext i j; exact Fin.elim0 i)
          (transpose_gammaHkA p k) from
          funext fun t ↦ by simp [gammaHk, hk, Stiefel.toWithBeta_ofWithMetric],
      TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq fun t _ ↦ by
        rw [norm_curveVelocity_betaGeodesic, hsqrt_even]]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * Real.sqrt (k : ℝ))]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    rw [show (fun t ↦ Stiefel.toWithBeta zero_lt_one (gammaHk k U u_perp hu_orth hQU t)) =
        Stiefel.betaGeodesic zero_lt_one (gammaHkB p k)
          (Stiefel.transpose_toMatrix_mul_self U)
          (hu_orth hodd) (hQU hodd) (transpose_gammaHkA p k) from
        funext fun t ↦ by simp [gammaHk, hk, Stiefel.toWithBeta_ofWithMetric],
      TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq fun t _ ↦ by
        rw [norm_curveVelocity_betaGeodesic, hsqrt_eq]]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * Real.sqrt (k : ℝ))]

/-- Upper bound $d_{\mathrm{E}}(\gamma_k(a), \gamma_k(b)) \le (b - a) \pi \sqrt{k}$ along any
segment $[a, b]$ of $\gamma_k$. -/
theorem euclideanDist_gammaHk_segment_le {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0)
    {a b : ℝ} (hab : a ≤ b) :
    euclideanDist n p (gammaHk k U u_perp hu_orth hQU a)
      (gammaHk k U u_perp hu_orth hQU b) ≤ (b - a) * (Real.pi * Real.sqrt (k : ℝ)) := by
  have hspeed_sq := norm_sq_gammaHkA_add_norm_sq_gammaHkB hk1 hkp
  have hsqrt_eq : Real.sqrt (‖gammaHkA p k‖ ^ 2 + ‖gammaHkB p k‖ ^ 2) =
      Real.pi * Real.sqrt (k : ℝ) := by
    rw [hspeed_sq, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  by_cases hk : Even k
  · have hB0 : gammaHkB p k = 0 := by simp [gammaHkB, hk1, hkp, hk]
    have hsqrt_even : Real.sqrt (‖gammaHkA p k‖ ^ 2 +
        ‖(0 : Matrix (Fin 0) (Fin p) ℝ)‖ ^ 2) = Real.pi * Real.sqrt (k : ℝ) := by
      simpa [hB0] using hsqrt_eq
    simpa only [gammaHk, hk, ↓reduceDIte, hsqrt_even] using
      euclideanDist_le_of_betaGeodesic_segment (Q := (0 : Matrix (Fin n) (Fin 0) ℝ))
        (0 : Matrix (Fin 0) (Fin p) ℝ)
        (Stiefel.transpose_toMatrix_mul_self U)
        (by ext i j; exact Fin.elim0 i) (by ext i j; exact Fin.elim0 i)
        (transpose_gammaHkA p k) hab
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    simpa only [gammaHk, hk, ↓reduceDIte, hsqrt_eq] using
      euclideanDist_le_of_betaGeodesic_segment (gammaHkB p k)
        (Stiefel.transpose_toMatrix_mul_self U)
        (hu_orth hodd) (hQU hodd) (transpose_gammaHkA p k) hab

private noncomputable def embedTopLeftRot (p k : ℕ) (θ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) < k ∧ (j : ℕ) < k then
      blockRotG k θ ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then 1 else 0

private lemma toMatrix_gammaHk_of_even {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hkeven : Even k)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) (t : ℝ) :
    Stiefel.toMatrix (gammaHk k U u_perp hu_orth hQU t) =
      Stiefel.toMatrix U * embedTopLeftRot p k (t * Real.pi) := by
  let e := evenKSplitP p k hkp
  have hA_sub : (t • gammaHkA p k).submatrix e e =
      Matrix.fromBlocks (t • blockSkewA k Real.pi) 0 0
        (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
    ext (a | a) (b | b) <;>
      simp [e, evenKSplitP, gammaHkA, hk1, hkp, hkeven, a.2, b.2]
  have hexpA : NormedSpace.exp (t • gammaHkA p k) = embedTopLeftRot p k (t * Real.pi) := by
    have h := congr_arg (fun X ↦ X.submatrix e.symm e.symm)
      (exp_submatrix_equiv e (t • gammaHkA p k))
    rw [hA_sub, Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero,
      smul_blockSkewA, exp_blockSkewA] at h
    have hexp_eq : NormedSpace.exp (t • gammaHkA p k) =
        (Matrix.fromBlocks (blockRotG k (t * Real.pi)) 0 0
          (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)).submatrix e.symm e.symm := by
      simpa [Matrix.submatrix_submatrix] using h.symm
    rw [hexp_eq]; ext i j
    simp only [Matrix.submatrix_apply, e, evenKSplitP, Equiv.coe_fn_symm_mk,
      embedTopLeftRot, Matrix.of_apply]
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · simp [hi, hj]
    · simp [hi, hj, show i ≠ j from fun h ↦ by subst h; exact hj hi]
    · simp [hi, hj, show i ≠ j from fun h ↦ by subst h; exact hi hj]
    · simp only [hi, hj, and_self, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        Fin.ext_iff]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
  simp only [gammaHk, hkeven, ↓reduceDIte, Stiefel.toMatrix_ofWithMetric_betaGeodesic,
    Stiefel.betaGeodesicMatrix_def, Stiefel.betaGeodesicGenerator_def, exp_stiefelTop_eq]
  have hsmul : t • Matrix.fromBlocks ((2 * 1 : ℝ) • gammaHkA p k)
      (-(0 : Matrix (Fin 0) (Fin p) ℝ)ᵀ) 0 0 =
      Matrix.fromBlocks ((2 * t) • gammaHkA p k) 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) := by
    simp [Matrix.fromBlocks_smul, smul_smul, mul_comm]
  rw [hsmul, Matrix.exp_fromBlocks_diagonal]
  have hblk : Matrix.fromCols (Stiefel.toMatrix U) (0 : Matrix (Fin n) (Fin 0) ℝ) *
      Matrix.fromBlocks (NormedSpace.exp ((2 * t) • gammaHkA p k)) 0 0
        (NormedSpace.exp (0 : Matrix (Fin 0) (Fin 0) ℝ)) *
      Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin 0) (Fin p) ℝ) =
      Stiefel.toMatrix U * NormedSpace.exp ((2 * t) • gammaHkA p k) := by
    simp [Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  rw [hblk, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl (gammaHkA p k)).smul_left _).smul_right _), ← add_smul,
    show 2 * t + (1 - 2 * 1) * t = t by ring, hexpA]

private lemma toMatrix_gammaHk_one {n p : ℕ} (hp : 1 ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd 1 → u_perpᵀ * u_perp = 1)
    (hQU : Odd 1 → u_perpᵀ * Stiefel.toMatrix U = 0) (t : ℝ) :
    Stiefel.toMatrix (gammaHk 1 U u_perp hu_orth hQU t) =
      Matrix.of fun (i : Fin n) (j : Fin p) ↦
        if (j : ℕ) = 0 then
          Real.cos (Real.pi * t) * Stiefel.toMatrix U i ⟨0, hp⟩ +
            Real.sin (Real.pi * t) * u_perp i 0
        else Stiefel.toMatrix U i j := by
  have hnot_even : ¬ Even (1 : ℕ) := by decide
  have hA0 : gammaHkA p 1 = 0 := by simp [gammaHkA, hp]
  let e := k1SplitAug p hp
  let M₁ := Stiefel.betaGeodesicGenerator (gammaHkA p 1) (gammaHkB p 1) 1
  have hM_sub : (t • M₁).submatrix e e =
      Matrix.fromBlocks (skewBlock2 (-(t * Real.pi))) 0 0
        (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ) := by
    ext (a | a) (b | b)
    · fin_cases a <;> fin_cases b <;>
        simp [e, k1SplitAug, M₁, Stiefel.betaGeodesicGenerator_def, hA0, gammaHkB, hp,
          hnot_even, skewBlock2_def, mul_comm]
    · fin_cases a <;>
        simp [e, k1SplitAug, M₁, Stiefel.betaGeodesicGenerator_def, hA0, gammaHkB, hp, hnot_even]
    · fin_cases b <;>
        simp [e, k1SplitAug, M₁, Stiefel.betaGeodesicGenerator_def, hA0, gammaHkB, hp, hnot_even]
    · simp [e, k1SplitAug, M₁, Stiefel.betaGeodesicGenerator_def, hA0]
  have hexpM : NormedSpace.exp (t • M₁) =
      (Matrix.fromBlocks (rotBlock2 (-(t * Real.pi))) 0 0
        (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ)).submatrix e.symm e.symm := by
    have h := congr_arg (fun X ↦ X.submatrix e.symm e.symm) (exp_submatrix_equiv e (t • M₁))
    rw [hM_sub, Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero, exp_skewBlock2] at h
    simpa [Matrix.submatrix_submatrix] using h.symm
  simp only [gammaHk, hnot_even, ↓reduceDIte, Stiefel.toMatrix_ofWithMetric_betaGeodesic,
    Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq]
  rw [hexpM, hA0, smul_zero, NormedSpace.exp_zero, Matrix.mul_one]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.one_apply, Matrix.zero_apply, mul_zero, add_zero, Matrix.of_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : j = ⟨0, hp⟩ := Fin.ext hj0
      subst hj_eq
      have he0 : e.symm (Sum.inl ⟨0, hp⟩) = Sum.inl 0 := by simp [e, k1SplitAug]
      have her : e.symm (Sum.inr 0) = Sum.inl 1 := by simp [e, k1SplitAug]
      rw [he0, her, Finset.sum_eq_single ⟨0, hp⟩]
      · rw [he0]
        simp [rotBlock2_def, Real.cos_neg, Real.sin_neg, mul_comm]
      · intro x _ hx
        have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx (Fin.ext h)
        have hex : e.symm (Sum.inl x) = Sum.inr ⟨x.1 - 1, by omega⟩ := by
          simp [e, k1SplitAug, hx0]
        rw [hex]; simp
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · have hej : e.symm (Sum.inl j) = Sum.inr ⟨j.1 - 1, by omega⟩ := by
        simp [e, k1SplitAug, hj0]
      have her : e.symm (Sum.inr 0) = Sum.inl 1 := by simp [e, k1SplitAug]
      rw [hej, her, Finset.sum_eq_single j]
      · rw [hej]; simp [hj0]
      · intro x _ hx
        by_cases hx0 : (x : ℕ) = 0
        · have hex : e.symm (Sum.inl x) = Sum.inl 0 := by simp [e, k1SplitAug, hx0]
          rw [hex]; simp
        · have hex : e.symm (Sum.inl x) = Sum.inr ⟨x.1 - 1, by omega⟩ := by
            simp [e, k1SplitAug, hx0]
          have hne : (⟨x.1 - 1, by omega⟩ : Fin (p - 1)) ≠ ⟨j.1 - 1, by omega⟩ :=
            fun h ↦ hx (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          rw [hex]; simp [hne]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro x _ hx; simp [hx]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

private noncomputable def oddKRightFactor (p k : ℕ) (t : ℝ) :
    Matrix (Fin p ⊕ Fin 1) (Fin p) ℝ :=
  let I43 := Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ)
  let Φ_mid := NormedSpace.exp (t • breveM) * I43 * NormedSpace.exp (-(t • breveA))
  Matrix.of fun a j ↦ match a with
    | Sum.inl i =>
        if h : (i : ℕ) < k - 3 ∧ (j : ℕ) < k - 3 then
          blockRotG (k - 3) (t * Real.pi) ⟨i, h.1⟩ ⟨j, h.2⟩
        else if h2 : k - 3 ≤ (i : ℕ) ∧ (i : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
          Φ_mid (Sum.inl ⟨(i : ℕ) - (k - 3), by omega⟩) ⟨(j : ℕ) - (k - 3), by omega⟩
        else if k ≤ (i : ℕ) ∧ i = j then 1
        else 0
    | Sum.inr r =>
        if h : k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k then
          Φ_mid (Sum.inr r) ⟨(j : ℕ) - (k - 3), by omega⟩
        else 0

private lemma generator_odd_submatrix {p k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) (hkp : k ≤ p)
    (t : ℝ) :
    (t • Stiefel.betaGeodesicGenerator (gammaHkA p k) (gammaHkB p k) 1).submatrix
        (oddKSplitAug p k hk3 hkp) (oddKSplitAug p k hk3 hkp) =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((2 * t) • blockSkewA (k - 3) Real.pi) 0 0 (t • breveM))
        0 0 (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
  ext ((a | (a | a)) | a) ((b | (b | b)) | b) <;>
    simp only [Matrix.submatrix_apply, oddKSplitAug, Equiv.coe_fn_mk,
      Stiefel.betaGeodesicGenerator_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul, breveM_def]
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | ring
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs
    · omega
    · simp only [Nat.add_sub_cancel_left]; ring
    · omega
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs
    · simp only [Nat.add_sub_cancel_left]
    · omega
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs
    · simp only [Nat.add_sub_cancel_left]
    · omega
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkB_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp
  · rw [gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp]; dsimp only
    split_ifs <;> first | omega | simp

private lemma exp_generator_odd_mul_fromRows_mul_exp_negA {p k : ℕ} (hkodd : Odd k)
    (hk3 : 3 ≤ k) (hkp : k ≤ p) (t : ℝ) :
    NormedSpace.exp (t • Stiefel.betaGeodesicGenerator (gammaHkA p k) (gammaHkB p k) 1) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin 1) (Fin p) ℝ) *
        NormedSpace.exp ((-(1 * t)) • gammaHkA p k) =
      oddKRightFactor p k t := by
  let eP := oddKSplitP p k hk3 hkp
  let eA := oddKSplitAug p k hk3 hkp
  let M := Stiefel.betaGeodesicGenerator (gammaHkA p k) (gammaHkB p k) 1
  have hA_sub : ((-(1 * t)) • gammaHkA p k).submatrix eP eP =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((-t) • blockSkewA (k - 3) Real.pi) 0 0 (-(t • breveA)))
        0 0 (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
    ext ((a | a) | a) ((b | b) | b) <;>
      simp [eP, oddKSplitP, gammaHkA_apply_of_odd_ge3 hkodd hk3 hkp, a.2, b.2, neg_smul] <;> omega
  have hI_sub : (Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ)
      (0 : Matrix (Fin 1) (Fin p) ℝ)).submatrix eA eP =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin (k - 3)) (Fin (k - 3)) ℝ) 0 0
          (Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ)))
        0 0 (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
    ext ((a | (a | a)) | a) ((b | b) | b) <;>
      simp [eA, eP, oddKSplitAug, oddKSplitP, Matrix.one_apply, Fin.ext_iff] <;> omega
  have hexpM : NormedSpace.exp (t • M) =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (NormedSpace.exp ((2 * t) • blockSkewA (k - 3) Real.pi)) 0 0
          (NormedSpace.exp (t • breveM)))
        0 0 (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)).submatrix eA.symm eA.symm := by
    have h := congr_arg (fun X ↦ X.submatrix eA.symm eA.symm)
      (exp_submatrix_equiv eA (t • M))
    rw [generator_odd_submatrix hkodd hk3 hkp t, Matrix.exp_fromBlocks_diagonal,
      Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero] at h
    simpa [Matrix.submatrix_submatrix] using h.symm
  have hexpA : NormedSpace.exp ((-(1 * t)) • gammaHkA p k) =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (NormedSpace.exp ((-t) • blockSkewA (k - 3) Real.pi)) 0 0
          (NormedSpace.exp (-(t • breveA))))
        0 0 (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)).submatrix eP.symm eP.symm := by
    have h := congr_arg (fun X ↦ X.submatrix eP.symm eP.symm)
      (exp_submatrix_equiv eP ((-(1 * t)) • gammaHkA p k))
    rw [hA_sub, Matrix.exp_fromBlocks_diagonal, Matrix.exp_fromBlocks_diagonal,
      NormedSpace.exp_zero] at h
    simpa [Matrix.submatrix_submatrix] using h.symm
  have hI : Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin 1) (Fin p) ℝ) =
      (Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin (k - 3)) (Fin (k - 3)) ℝ) 0 0
          (Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ)))
        0 0 (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)).submatrix eA.symm eP.symm := by
    rw [← hI_sub]; ext a j; simp
  have hrot : NormedSpace.exp ((2 * t) • blockSkewA (k - 3) Real.pi) *
      NormedSpace.exp ((-t) • blockSkewA (k - 3) Real.pi) =
      blockRotG (k - 3) (t * Real.pi) := by
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl (blockSkewA (k - 3) Real.pi)).smul_left _).smul_right _),
      ← add_smul, show 2 * t + -t = t by ring, smul_blockSkewA, exp_blockSkewA]
  have hprod : (NormedSpace.exp (t • M) *
      Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin 1) (Fin p) ℝ) *
      NormedSpace.exp ((-(1 * t)) • gammaHkA p k)).submatrix eA eP =
      Matrix.fromBlocks
        (Matrix.fromBlocks (blockRotG (k - 3) (t * Real.pi)) 0 0
          (NormedSpace.exp (t • breveM) *
            Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) *
            NormedSpace.exp (-(t • breveA))))
        0 0 (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
    rw [hexpM, hI, hexpA, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_submatrix]
    simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, hrot]
  ext a j
  have h := congr_fun (congr_fun hprod (eA.symm a)) (eP.symm j)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h
  rw [h]
  rcases a with i | i
  · simp only [oddKRightFactor, Matrix.of_apply, eA, eP, oddKSplitAug, oddKSplitP,
      Equiv.coe_fn_symm_mk]
    by_cases hi1 : (i : ℕ) < k - 3 <;> by_cases hj1 : (j : ℕ) < k - 3
    · simp [hi1, hj1]
    · by_cases hj2 : (j : ℕ) < k
      · simp [hi1, hj1, hj2, show ¬(k - 3 ≤ (i : ℕ)) by omega, show ¬(k ≤ (i : ℕ)) by omega]
      · simp [hi1, hj1, hj2, show ¬(k - 3 ≤ (i : ℕ)) by omega, show ¬(k ≤ (i : ℕ)) by omega]
    · by_cases hi2 : (i : ℕ) < k
      · simp [hi1, hi2, hj1, show ¬(k - 3 ≤ (j : ℕ)) by omega, show ¬(k ≤ (i : ℕ)) by omega]
      · simp [hi1, hi2, hj1, show ¬(k - 3 ≤ (j : ℕ)) by omega,
          show i ≠ j from fun h ↦ by subst h; exact hi2 (by omega)]
    · by_cases hi2 : (i : ℕ) < k <;> by_cases hj2 : (j : ℕ) < k
      · simp [hi1, hi2, hj1, hj2, show k - 3 ≤ (i : ℕ) by omega, show k - 3 ≤ (j : ℕ) by omega]
      · simp [hi1, hi2, hj1, hj2, show ¬(k ≤ (i : ℕ)) by omega]
      · simp [hi1, hi2, hj1, hj2, show ¬(i = j) from fun h ↦ by subst h; exact hi2 hj2]
      · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          show k ≤ (i : ℕ) by omega, and_false, true_and]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show (⟨(i : ℕ) - k, by omega⟩ : Fin (p - k)) ≠ ⟨(j : ℕ) - k, by omega⟩ from
            fun h ↦ hij (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))]
  · simp only [oddKRightFactor, Matrix.of_apply, eA, eP, oddKSplitAug, oddKSplitP,
      Equiv.coe_fn_symm_mk]
    by_cases hj1 : (j : ℕ) < k - 3
    · simp only [hj1, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      split_ifs <;> first | omega | rfl
    · by_cases hj2 : (j : ℕ) < k
      · simp [hj1, hj2, show k - 3 ≤ (j : ℕ) by omega]
      · simp [hj1, hj2]

/-- Endpoint evaluation $\gamma_k(1) = h_k(U)$ for all $1 \le k \le p$. -/
theorem gammaHk_one {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) :
    gammaHk k U u_perp hu_orth hQU 1 = flipFirstColsStiefel k U := by
  apply Stiefel.toMatrix_injective
  by_cases hkeven : Even k
  · rw [toMatrix_gammaHk_of_even hk1 hkp hkeven U u_perp hu_orth hQU 1, one_mul,
      toMatrix_flipFirstColsStiefel]
    ext i j
    rw [Matrix.mul_apply, flipFirstCols_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp only [embedTopLeftRot, Matrix.of_apply, hj, and_self, ↓reduceDIte,
          blockRotG_pi_of_even hkeven, Matrix.neg_apply, Matrix.one_apply_eq]
        ring
      · intro x _ hx
        by_cases hx_lt : (x : ℕ) < k
        · have hne : (⟨x, hx_lt⟩ : Fin k) ≠ ⟨j, hj⟩ :=
            fun h ↦ hx (Fin.ext (by simpa using congr_arg Fin.val h))
          simp only [embedTopLeftRot, Matrix.of_apply, hj, hx_lt, and_self, ↓reduceDIte,
            blockRotG_pi_of_even hkeven, Matrix.neg_apply, Matrix.one_apply, hne, ↓reduceIte,
            neg_zero, mul_zero]
        · simp [embedTopLeftRot, hx_lt, hx]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single j]
      · simp [embedTopLeftRot, hj]
      · intro x _ hx; simp [embedTopLeftRot, hj, hx]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
  · have hkodd : Odd k := Nat.not_even_iff_odd.mp hkeven
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [toMatrix_gammaHk_one hkp U u_perp hu_orth hQU 1, mul_one, Real.cos_pi, Real.sin_pi,
        toMatrix_flipFirstColsStiefel]
      ext i j
      simp only [Matrix.of_apply, flipFirstCols_apply, Nat.lt_one_iff]
      split_ifs with hj
      · have hj_eq : j = ⟨0, hkp⟩ := Fin.ext hj
        subst hj_eq; ring
      · rfl
    · have hk3 : 3 ≤ k := by rcases hkodd with ⟨m, rfl⟩; omega
      have hmeven : Even (k - 3) := by rcases hkodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      simp only [gammaHk, hkeven, ↓reduceDIte, Stiefel.toMatrix_ofWithMetric_betaGeodesic,
        Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq]
      rw [show ((1 - 2 * 1) * 1 : ℝ) = -(1 * 1) by ring,
        Matrix.mul_assoc (Matrix.fromCols (Stiefel.toMatrix U) u_perp),
        Matrix.mul_assoc (Matrix.fromCols (Stiefel.toMatrix U) u_perp),
        exp_generator_odd_mul_fromRows_mul_exp_negA hkodd hk3 hkp 1,
        toMatrix_flipFirstColsStiefel]
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, flipFirstCols_apply]
      split_ifs with hj
      · by_cases hj1 : (j : ℕ) < k - 3
        · have hinr : oddKRightFactor p k 1 (Sum.inr 0) j = 0 := by
            simp only [oddKRightFactor, Matrix.of_apply,
              show ¬(k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by omega, ↓reduceDIte]
          rw [hinr, mul_zero, add_zero, Finset.sum_eq_single j]
          · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply, one_mul, hj1,
              and_self, ↓reduceDIte, blockRotG_pi_of_even hmeven, Matrix.neg_apply,
              Matrix.one_apply_eq]
            ring
          · intro x _ hx
            by_cases hx1 : (x : ℕ) < k - 3
            · have hne : (⟨x, hx1⟩ : Fin (k - 3)) ≠ ⟨j, hj1⟩ :=
                fun h ↦ hx (Fin.ext (by simpa using congr_arg Fin.val h))
              simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply, one_mul,
                hx1, hj1, and_self, ↓reduceDIte, blockRotG_pi_of_even hmeven, Matrix.neg_apply,
                Matrix.one_apply, hne, ↓reduceIte, neg_zero, mul_zero]
            · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
                show ¬((x : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega,
                show ¬(k - 3 ≤ (x : ℕ) ∧ (x : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by omega,
                show ¬(k ≤ (x : ℕ) ∧ x = j) by omega, ↓reduceDIte, ↓reduceIte, mul_zero]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · have hj2 : k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k := ⟨by omega, hj⟩
          have hmid1 := exp_breveM_mul_fromRows_mul_exp_neg_breveA
          have hinr : oddKRightFactor p k 1 (Sum.inr 0) j = 0 := by
            simp only [oddKRightFactor, Matrix.of_apply, hj2.1, hj2.2, and_self, ↓reduceDIte,
              one_smul]
            have h := congr_fun (congr_fun hmid1 (Sum.inr 0)) ⟨(j : ℕ) - (k - 3), by omega⟩
            simpa using h
          rw [hinr, mul_zero, add_zero, Finset.sum_eq_single j]
          · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
              show ¬((j : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega, ↓reduceDIte,
              hj2.1, hj2.2, and_self, one_smul]
            have h := congr_fun (congr_fun hmid1 (Sum.inl ⟨(j : ℕ) - (k - 3), by omega⟩))
              ⟨(j : ℕ) - (k - 3), by omega⟩
            simp only [Matrix.neg_apply, Matrix.fromRows_apply_inl, Matrix.one_apply_eq] at h
            rw [h]; ring
          · intro x _ hx
            by_cases hx2 : k - 3 ≤ (x : ℕ) ∧ (x : ℕ) < k
            · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
                show ¬((x : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega, ↓reduceDIte,
                hx2.1, hx2.2, hj2.1, hj2.2, and_self, one_smul]
              have h := congr_fun (congr_fun hmid1 (Sum.inl ⟨(x : ℕ) - (k - 3), by omega⟩))
                ⟨(j : ℕ) - (k - 3), by omega⟩
              have hne : (⟨(x : ℕ) - (k - 3), by omega⟩ : Fin 3) ≠
                  ⟨(j : ℕ) - (k - 3), by omega⟩ := fun heq ↦
                hx (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
              simp only [Matrix.neg_apply, Matrix.fromRows_apply_inl, Matrix.one_apply, hne,
                ↓reduceIte, neg_zero] at h
              rw [h, mul_zero]
            · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
                show ¬((x : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega,
                show ¬(k - 3 ≤ (x : ℕ) ∧ (x : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by
                  intro h; exact hx2 ⟨h.1, h.2.1⟩,
                show ¬(k ≤ (x : ℕ) ∧ x = j) by omega, ↓reduceDIte, ↓reduceIte, mul_zero]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
      · have hinr : oddKRightFactor p k 1 (Sum.inr 0) j = 0 := by
          simp only [oddKRightFactor, Matrix.of_apply,
            show ¬(k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by omega, ↓reduceDIte]
        rw [hinr, mul_zero, add_zero, Finset.sum_eq_single j]
        · simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
            show ¬((j : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega,
            show ¬(k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by omega,
            show k ≤ (j : ℕ) by omega, and_self, ↓reduceDIte, ↓reduceIte, mul_one]
        · intro x _ hx
          simp only [Matrix.fromCols_apply_inl, oddKRightFactor, Matrix.of_apply,
            show ¬((x : ℕ) < k - 3 ∧ (j : ℕ) < k - 3) by omega,
            show ¬(k - 3 ≤ (x : ℕ) ∧ (x : ℕ) < k ∧ k - 3 ≤ (j : ℕ) ∧ (j : ℕ) < k) by omega,
            hx, and_false, ↓reduceDIte, ↓reduceIte, mul_zero]
        · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Exact Frobenius chord length $\|U - \gamma_k(t)\|_{\mathrm{F}} = 2\sqrt{k}\sin(t\pi / 2)$
for all $1 \le k \le p$ and $t \in [0, 1]$. -/
theorem norm_sub_gammaHk {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Stiefel.toMatrix U - Stiefel.toMatrix (gammaHk k U u_perp hu_orth hQU t)‖ =
      2 * Real.sqrt (k : ℝ) * Real.sin (t * Real.pi / 2) := by
  have hsin0 : 0 ≤ Real.sin (t * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases hkeven : Even k
  · let e := evenKSplitP p k hkp
    have hsub : ((1 : Matrix (Fin p) (Fin p) ℝ) - embedTopLeftRot p k (t * Real.pi)).submatrix e e =
        Matrix.fromBlocks ((1 : Matrix (Fin k) (Fin k) ℝ) - blockRotG k (t * Real.pi)) 0 0
          (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
      ext (a | a) (b | b) <;>
        simp [e, evenKSplitP, embedTopLeftRot, Matrix.one_apply, Fin.ext_iff, a.2, b.2]
    rw [toMatrix_gammaHk_of_even hk1 hkp hkeven U u_perp hu_orth hQU t,
      show Stiefel.toMatrix U - Stiefel.toMatrix U * embedTopLeftRot p k (t * Real.pi) =
        Stiefel.toMatrix U * (1 - embedTopLeftRot p k (t * Real.pi)) by
        rw [Matrix.mul_sub, Matrix.mul_one],
      frobenius_norm_sq_mul_left_of_stiefel (Stiefel.transpose_toMatrix_mul_self U),
      ← frobenius_norm_sq_submatrix_equiv e e, hsub, frobenius_norm_sq_eq_sum_sq]
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    rw [← frobenius_norm_sq_eq_sum_sq, norm_sub_rev,
      norm_sq_blockRotG_sub_one_of_even hkeven (t * Real.pi)]
    ring
  · have hkodd : Odd k := Nat.not_even_iff_odd.mp hkeven
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [toMatrix_gammaHk_one hkp U u_perp hu_orth hQU t]
      let W := Matrix.fromCols (Stiefel.toMatrix U) u_perp
      have hW : Wᵀ * W = 1 := transpose_fromCols_mul_self_aux
        (Stiefel.transpose_toMatrix_mul_self U) (hu_orth hkodd) (hQU hkodd)
      let D : Matrix (Fin p ⊕ Fin 1) (Fin p) ℝ :=
        Matrix.of fun a j ↦ match a with
          | Sum.inl i => if i = ⟨0, hkp⟩ ∧ j = ⟨0, hkp⟩ then 1 - Real.cos (Real.pi * t) else 0
          | Sum.inr _ => if j = ⟨0, hkp⟩ then -Real.sin (Real.pi * t) else 0
      have hdiff : Stiefel.toMatrix U -
          Matrix.of (fun (i : Fin n) (j : Fin p) ↦
            if (j : ℕ) = 0 then
              Real.cos (Real.pi * t) * Stiefel.toMatrix U i ⟨0, hkp⟩ +
                Real.sin (Real.pi * t) * u_perp i 0
            else Stiefel.toMatrix U i j) = W * D := by
        ext i j
        simp only [W, D, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_one, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
        by_cases hj0 : (j : ℕ) = 0
        · have hj_eq : j = ⟨0, hkp⟩ := Fin.ext hj0
          subst hj_eq
          rw [Finset.sum_eq_single ⟨0, hkp⟩]
          · simp; ring
          · intro x _ hx; simp [hx]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · have hj_ne : j ≠ ⟨0, hkp⟩ := fun h ↦ hj0 (congr_arg Fin.val h)
          simp [hj0, hj_ne]
      rw [hdiff, frobenius_norm_sq_mul_left_of_stiefel hW, frobenius_norm_sq_eq_sum_sq,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      have h1 : ∑ i : Fin p, ∑ j : Fin p, (D (Sum.inl i) j) ^ 2 =
          (1 - Real.cos (Real.pi * t)) ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hkp⟩, Finset.sum_eq_single ⟨0, hkp⟩]
        · simp [D]
        · intro j _ hj; simp [D, hj]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
        · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [D, hi]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      have h2 : ∑ j : Fin p, (D (Sum.inr 0) j) ^ 2 = (-Real.sin (Real.pi * t)) ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hkp⟩]
        · simp [D]
        · intro j _ hj; simp [D, hj]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [h1, h2, Nat.cast_one]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
      have hhalf := one_sub_cos_eq_two_sin_half_sq (Real.pi * t)
      rw [show Real.pi * t / 2 = t * Real.pi / 2 by ring] at hhalf
      nlinarith
    · have hk3 : 3 ≤ k := by rcases hkodd with ⟨m, rfl⟩; omega
      have hmeven : Even (k - 3) := by rcases hkodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      let W := Matrix.fromCols (Stiefel.toMatrix U) u_perp
      have hW : Wᵀ * W = 1 := transpose_fromCols_mul_self_aux
        (Stiefel.transpose_toMatrix_mul_self U) (hu_orth hkodd) (hQU hkodd)
      let I_p1 : Matrix (Fin p ⊕ Fin 1) (Fin p) ℝ := Matrix.fromRows 1 0
      have hU_eq : Stiefel.toMatrix U = W * I_p1 := by
        simp [W, I_p1, Matrix.fromCols_mul_fromRows]
      have hγ_eq : Stiefel.toMatrix (gammaHk k U u_perp hu_orth hQU t) =
          W * oddKRightFactor p k t := by
        simp only [gammaHk, hkeven, ↓reduceDIte, Stiefel.toMatrix_ofWithMetric_betaGeodesic,
          Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq]
        rw [show ((1 - 2 * 1) * t : ℝ) = -(1 * t) by ring,
          Matrix.mul_assoc W, Matrix.mul_assoc W,
          exp_generator_odd_mul_fromRows_mul_exp_negA hkodd hk3 hkp t]
      rw [hU_eq, hγ_eq, ← Matrix.mul_sub, frobenius_norm_sq_mul_left_of_stiefel hW]
      let eP := oddKSplitP p k hk3 hkp
      let eA := oddKSplitAug p k hk3 hkp
      let I43 := Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ)
      let Φ_mid := NormedSpace.exp (t • breveM) * I43 * NormedSpace.exp (-(t • breveA))
      have hsub_eq : (I_p1 - oddKRightFactor p k t).submatrix eA eP =
          Matrix.fromBlocks
            (Matrix.fromBlocks ((1 : Matrix (Fin (k - 3)) (Fin (k - 3)) ℝ) -
              blockRotG (k - 3) (t * Real.pi)) 0 0 (I43 - Φ_mid))
            0 0 (0 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
        ext ((a | (a | a)) | a) ((b | b) | b) <;>
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, I_p1, oddKRightFactor, eA, eP,
            oddKSplitAug, oddKSplitP, Equiv.coe_fn_mk, Matrix.fromRows_apply_inl,
            Matrix.fromRows_apply_inr, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, Matrix.one_apply, I43, Φ_mid, Fin.ext_iff] <;>
          split_ifs <;>
          first
            | omega
            | rfl
            | ring1
            | simp only [Nat.add_sub_cancel_left]
      rw [← frobenius_norm_sq_submatrix_equiv eA eP, hsub_eq, frobenius_norm_sq_eq_sum_sq]
      simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
        zero_add]
      have hsum1 : ∑ i : Fin (k - 3), ∑ j : Fin (k - 3),
          ((1 - blockRotG (k - 3) (t * Real.pi)) i j) ^ 2 =
          ‖(1 : Matrix (Fin (k - 3)) (Fin (k - 3)) ℝ) - blockRotG (k - 3) (t * Real.pi)‖ ^ 2 :=
        (frobenius_norm_sq_eq_sum_sq _).symm
      have hsum2 : (∑ a : Fin 3, ∑ b : Fin 3, ((I43 - Φ_mid) (Sum.inl a) b) ^ 2) +
          (∑ a : Fin 1, ∑ b : Fin 3, ((I43 - Φ_mid) (Sum.inr a) b) ^ 2) =
          ‖I43 - Φ_mid‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
      rw [hsum1, hsum2, norm_sub_rev,
        norm_sq_blockRotG_sub_one_of_even hmeven (t * Real.pi),
        norm_sq_fromRows_sub_exp_smul_breveM t]
      have hhalf := one_sub_cos_eq_two_sin_half_sq (Real.pi * t)
      rw [show Real.pi * t / 2 = t * Real.pi / 2 by ring] at hhalf
      have hkcast : ((k - 3 : ℕ) : ℝ) + 3 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk3
      linear_combination 4 * Real.sin (t * Real.pi / 2) ^ 2 * hkcast + 6 * hhalf

/-- **Theorem 6.10 (`\label{thm:Euclidean_minimality}`):** when $2p \le n$ and $1 \le k \le p$,
the geodesic $\gamma_k$ from $U$ to $h_k(U)$ has Euclidean length $\pi\sqrt{k} =
d_{\mathrm{E}}(U, h_k(U))$ and is therefore a minimal geodesic. -/
theorem thm_Euclidean_minimality {n p k : ℕ} (h2p : 2 * p ≤ n) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0) :
    TauCeti.Manifold.IsGeodesicCurve (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
        (fun t ↦ Stiefel.toWithBeta zero_lt_one (gammaHk k U u_perp hu_orth hQU t)) ∧
      gammaHk k U u_perp hu_orth hQU 0 = U ∧
      gammaHk k U u_perp hu_orth hQU 1 = flipFirstColsStiefel k U ∧
      Stiefel.betaCurveLength (Fin n) p 1
          (Stiefel.toMatrix ∘ gammaHk k U u_perp hu_orth hQU) = Real.pi * Real.sqrt (k : ℝ) ∧
      Real.pi * Real.sqrt (k : ℝ) = euclideanDist n p U (flipFirstColsStiefel k U) :=
  ⟨isGeodesicCurve_gammaHk k U u_perp hu_orth hQU,
    gammaHk_zero k U u_perp hu_orth hQU,
    gammaHk_one hk1 hkp U u_perp hu_orth hQU,
    betaCurveLength_gammaHk hk1 hkp U u_perp hu_orth hQU,
    (thm_reachlinearbound h2p hk1 hkp U).2.1.symm⟩

/-- Chord-to-geodesic-distance identity along $\gamma_k$ whenever the endpoint $h_k(U)$ attains
distance $\pi\sqrt{k}$. -/
theorem euclideanDist_gammaHk_eq_of_antipode_attained {n p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0)
    (hfull : euclideanDist n p U (flipFirstColsStiefel k U) = Real.pi * Real.sqrt (k : ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    euclideanDist n p U (gammaHk k U u_perp hu_orth hQU t) =
      2 * Real.sqrt (k : ℝ) *
        Real.arcsin (‖Stiefel.toMatrix U -
          Stiefel.toMatrix (gammaHk k U u_perp hu_orth hQU t)‖ / (2 * Real.sqrt (k : ℝ))) := by
  have h1 : euclideanDist n p U (gammaHk k U u_perp hu_orth hQU t) ≤
      t * (Real.pi * Real.sqrt (k : ℝ)) := by
    simpa [gammaHk_zero] using euclideanDist_gammaHk_segment_le hk1 hkp U u_perp hu_orth hQU ht.1
  have h2 : euclideanDist n p (gammaHk k U u_perp hu_orth hQU t) (flipFirstColsStiefel k U) ≤
      (1 - t) * (Real.pi * Real.sqrt (k : ℝ)) := by
    simpa [gammaHk_one hk1 hkp] using
      euclideanDist_gammaHk_segment_le hk1 hkp U u_perp hu_orth hQU ht.2
  have htri : euclideanDist n p U (flipFirstColsStiefel k U) ≤
      euclideanDist n p U (gammaHk k U u_perp hu_orth hQU t) +
        euclideanDist n p (gammaHk k U u_perp hu_orth hQU t) (flipFirstColsStiefel k U) := by
    let γ := gammaHk k U u_perp hu_orth hQU
    have hγ_cont := (contMDiff_gammaHk k U u_perp hu_orth hQU (r := 1)).continuous
    have hJ1 : Joined U (γ t) :=
      ⟨{ toFun := fun s ↦ γ (s.1 * t)
         continuous_toFun := hγ_cont.comp (continuous_subtype_val.mul continuous_const)
         source' := by simp [γ, gammaHk_zero]
         target' := by simp [γ] }⟩
    have hJ2 : Joined (γ t) (flipFirstColsStiefel k U) :=
      ⟨{ toFun := fun s ↦ γ (t + s.1 * (1 - t))
         continuous_toFun := hγ_cont.comp
           (continuous_const.add (continuous_subtype_val.mul continuous_const))
         source' := by simp [γ]
         target' := by simp [γ, gammaHk_one hk1 hkp] }⟩
    have hf1 : euclideanEDist n p U (γ t) ≠ ⊤ := by
      rw [euclideanEDist_def]; exact (Stiefel.betaEDist_lt_top_of_joined zero_lt_one hJ1).ne
    have hf2 : euclideanEDist n p (γ t) (flipFirstColsStiefel k U) ≠ ⊤ := by
      rw [euclideanEDist_def]; exact (Stiefel.betaEDist_lt_top_of_joined zero_lt_one hJ2).ne
    have hed : euclideanEDist n p U (flipFirstColsStiefel k U) ≤
        euclideanEDist n p U (γ t) + euclideanEDist n p (γ t) (flipFirstColsStiefel k U) := by
      simpa only [euclideanEDist_def] using
        Stiefel.betaEDist_triangle zero_lt_one U (γ t) (flipFirstColsStiefel k U)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hed
    rw [ENNReal.toReal_add hf1 hf2] at hreal
    simpa only [euclideanDist_def, Stiefel.betaDist_def, euclideanEDist_def] using hreal
  have hdist_t : euclideanDist n p U (gammaHk k U u_perp hu_orth hQU t) =
      t * (Real.pi * Real.sqrt (k : ℝ)) := by linarith
  have hnorm := norm_sub_gammaHk hk1 hkp U u_perp hu_orth hQU ht
  have hkpos : (2 * Real.sqrt (k : ℝ)) ≠ 0 := by positivity
  rw [hdist_t, hnorm, mul_div_cancel_left₀ _ hkpos,
    Real.arcsin_sin (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])]
  ring

/-- **Theorem 6.11 (`\label{thm:Euclidean_geodesics_dist}`):** when $2p \le n$, $1 \le k \le p$,
and $t \in [0, 1]$, the minimal geodesic $\gamma_k$ satisfies
$d_{\mathrm{E}}(U, \gamma_k(t)) = 2\sqrt{k} \arcsin(\|U - \gamma_k(t)\|_{\mathrm{F}} /
(2\sqrt{k}))$. -/
theorem thm_Euclidean_geodesics_dist {n p k : ℕ} (h2p : 2 * p ≤ n) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (u_perp : Matrix (Fin n) (Fin 1) ℝ)
    (hu_orth : Odd k → u_perpᵀ * u_perp = 1)
    (hQU : Odd k → u_perpᵀ * Stiefel.toMatrix U = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    euclideanDist n p U (gammaHk k U u_perp hu_orth hQU t) =
      2 * Real.sqrt (k : ℝ) *
        Real.arcsin (‖Stiefel.toMatrix U -
          Stiefel.toMatrix (gammaHk k U u_perp hu_orth hQU t)‖ / (2 * Real.sqrt (k : ℝ))) :=
  euclideanDist_gammaHk_eq_of_antipode_attained hk1 hkp U u_perp hu_orth hQU
    (thm_reachlinearbound h2p hk1 hkp U).2.1 ht

end

end Papers.arxiv_2408_07072
