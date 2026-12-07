module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2408_15015.StoppingBounds

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Newton Approximation Method (NAM): Jacobian Matrix and Fréchet Derivative

Matrix components, Fréchet derivative, continuity, and column-sum structural bounds for the
Jacobian of the Newton-based Alternating Minimization (NAM) root map (`\label{sec: NAM}`,
`\label{lemma: Newton-Jacobian}`, and `\label{proof: Newton-Jacobian}` in
`main.tex` lines 399–419 and 1022–1046).

## Main declarations
* `namMMatrix`, `namGammaMatrix`, `namCMatrix`, `namJacobianMatrix` with `_def` / `_apply` APIs.
* `namGammaMatrix_eq_diagonal_deriv`, `hasFDerivAt_namRootMap`,
  `continuousAt_namJacobianMatrixCLM`.
* `namMMatrix_nonneg`, `sum_namMMatrix_col`, `namMMatrix_diag_le_rdpfCoeffC`.
* Helper continuity/positivity lemmas `sum_mul_rdpfTiltA_pos_local`, `continuousAt_sum_finset`,
  `continuousAt_fDivDualTilt_coord`, and `continuousAt_rdpfTiltA_and_coeffC`.

## Source correspondence (`main.tex`)
* `\label{lemma: Newton-Jacobian}` and `\label{proof: Newton-Jacobian}` (`lines 402–419,
  1022–1034`): explicit Jacobian $J_T = I + (C - M)\Gamma$, Fréchet derivative
  `hasFDerivAt_namRootMap`, and column-sum identity `sum_namMMatrix_col` (fixing the line 1033
  index typo $C(i) \to C(j)$). -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. NAM Jacobian Matrices and Fréchet Derivative (`\label{lemma: Newton-Jacobian}`) -/

section MMatrixDefs
variable {X : Type*} [Fintype X]

/-- Off-diagonal coupling matrix
$M[h, u](i, j) = h(i) \sum_x p_X(x) \frac{A[u](x, i) A[u](x, j)}{(\sum_k h(k) A[u](x, k))^2}$
from `\label{matrix: Newton_M}`. -/
def namMMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j ↦ h i * ∑ x : X, (p_X x).toReal *
    (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
      (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2

/-- Definitional unfolding of `namMMatrix`. -/
theorem namMMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : namMMatrix d f p_X s_D s_P h u =
      Matrix.of fun i j ↦ h i * ∑ x : X, (p_X x).toReal *
        (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
          (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2 := by rfl

/-- Entrywise evaluation of `namMMatrix`. -/
@[simp, grind =]
theorem namMMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    namMMatrix d f p_X s_D s_P h u i j = h i * ∑ x : X, (p_X x).toReal *
      (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
        (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2 := by rfl

end MMatrixDefs

section GammaDefs
variable {X : Type*} [DecidableEq X]

/-- Diagonal curvature matrix
$\Gamma[h, u] = s_P\,\mathrm{diag}\!\left[h(i)\frac{p_X(i)^2}{u(i)^3} f''(p_X(i)/u(i))\right]$
from `\label{matrix: Newton_Gamma}`. -/
def namGammaMatrix (f : ℝ → ℝ) (p_X : PMF X) (s_P : ℝ) (h u : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal fun i ↦
    s_P * h i * ((p_X i).toReal ^ 2 / u i ^ 3) * deriv (deriv f) ((p_X i).toReal / u i)

/-- Definitional unfolding of `namGammaMatrix`. -/
theorem namGammaMatrix_def (f : ℝ → ℝ) (p_X : PMF X) (s_P : ℝ) (h u : X → ℝ) :
    namGammaMatrix f p_X s_P h u = Matrix.diagonal (fun i ↦
      s_P * h i * ((p_X i).toReal ^ 2 / u i ^ 3) * deriv (deriv f) ((p_X i).toReal / u i)) := by
  rfl

/-- Entrywise evaluation of `namGammaMatrix`. -/
@[simp, grind =]
theorem namGammaMatrix_apply (f : ℝ → ℝ) (p_X : PMF X) (s_P : ℝ) (h u : X → ℝ) (i j : X) :
    namGammaMatrix f p_X s_P h u i j =
      if i = j then
        s_P * h i * ((p_X i).toReal ^ 2 / u i ^ 3) * deriv (deriv f) ((p_X i).toReal / u i)
      else 0 := by
  rw [namGammaMatrix_def, Matrix.diagonal_apply]

/-- On $(0, \infty)^X$ for $f \in C^2(0, \infty)$, `namGammaMatrix` matches the second partial
derivatives of $D_f(p_X \Vert \cdot)$ via `deriv_fDivDualTilt_right`. -/
theorem namGammaMatrix_eq_diagonal_deriv {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {p_X : PMF X} (hp : ∀ i, p_X i ≠ 0) (s_P : ℝ) (h : X → ℝ) {u : X → ℝ}
    (hu : ∀ i, 0 < u i) :
    namGammaMatrix f p_X s_P h u =
      Matrix.diagonal (fun i ↦ s_P * h i *
        deriv (fun b : ℝ ↦ fDivDualTilt f (p_X i).toReal b) (u i)) := by
  rw [namGammaMatrix_def]; congr 1; ext i
  have hpi := ENNReal.toReal_pos (hp i) (p_X.apply_ne_top i)
  rw [(deriv_fDivDualTilt_right hf hpi (hu i)).deriv]; ring

end GammaDefs

section DiagMatrices
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Diagonal scaling matrix $C[h, u] = \mathrm{diag}[c[h, u](i)]$ from
`\label{matrix: Newton_C}`. -/
def namCMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (rdpfCoeffC d f p_X s_D s_P h u)

/-- Definitional unfolding of `namCMatrix`. -/
theorem namCMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) :
    namCMatrix d f p_X s_D s_P h u = Matrix.diagonal (rdpfCoeffC d f p_X s_D s_P h u) := by rfl

/-- Entrywise evaluation of `namCMatrix`. -/
@[simp, grind =]
theorem namCMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    namCMatrix d f p_X s_D s_P h u i j =
      if i = j then rdpfCoeffC d f p_X s_D s_P h u i else 0 := by
  rw [namCMatrix_def, Matrix.diagonal_apply]

/-- Explicit Jacobian matrix $J_T[h, u] = I + (C[h, u] - M[h, u]) \Gamma[h, u]$ from
`\label{eq: NewtonFunctionJacobian}`. -/
def namJacobianMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  1 + (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) *
    namGammaMatrix f p_X s_P h u

/-- Definitional unfolding of `namJacobianMatrix`. -/
theorem namJacobianMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) :
    namJacobianMatrix d f p_X s_D s_P h u =
      1 + (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) *
        namGammaMatrix f p_X s_P h u := by rfl

/-- Entrywise evaluation of `namJacobianMatrix`. -/
@[simp, grind =]
theorem namJacobianMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    namJacobianMatrix d f p_X s_D s_P h u i j =
      (if i = j then 1 else 0) +
        ((if i = j then rdpfCoeffC d f p_X s_D s_P h u i else 0) -
          namMMatrix d f p_X s_D s_P h u i j) *
          (s_P * h j * ((p_X j).toReal ^ 2 / u j ^ 3) *
            deriv (deriv f) ((p_X j).toReal / u j)) := by
  rw [namJacobianMatrix_def, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [namGammaMatrix_apply, hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Matrix.sub_apply, namCMatrix_apply, namGammaMatrix_apply, ite_eq_left rfl]

end DiagMatrices

section JacobianDeriv
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Positivity of the normalizing partition sum $\sum_i h(i) A[u](x, i)$ whenever $h \ge 0$
and $\exists i_0,\, h(i_0) > 0$. -/
theorem sum_mul_rdpfTiltA_pos_local {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : X → ℝ) (x : X) :
    0 < ∑ i : X, h i * rdpfTiltA d f p_X s_D s_P u x i := by
  obtain ⟨i₀, hi₀⟩ := hh_pos
  exact lt_of_lt_of_le (mul_pos hi₀ (rdpfTiltA_pos d f p_X s_D s_P u x i₀))
    (Finset.single_le_sum (f := fun i ↦ h i * rdpfTiltA d f p_X s_D s_P u x i)
      (fun i _ ↦ mul_nonneg (hh_nn i) (rdpfTiltA_pos d f p_X s_D s_P u x i).le)
      (Finset.mem_univ i₀))

/-- Explicit Fréchet derivative of `namRootMap ... h` on $(0, \infty)^X$
(`\label{lemma: Newton-Jacobian}`, `\label{proof: Newton-Jacobian}`). -/
theorem hasFDerivAt_namRootMap {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i)
    {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    HasFDerivAt (namRootMap d f p_X s_D s_P h)
      (Matrix.toLin' (namJacobianMatrix d f p_X s_D s_P h u)).toContinuousLinearMap u := by
  let proj : X → (X → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  let γ : X → ℝ := fun k ↦
    s_P * ((p_X k).toReal ^ 2 / u k ^ 3) * deriv (deriv f) ((p_X k).toReal / u k)
  let A (x y : X) (v : X → ℝ) : ℝ := rdpfTiltA d f p_X s_D s_P v x y
  let Z (x : X) (v : X → ℝ) : ℝ := ∑ k : X, h k * A x k v
  have hZ_pos (x : X) (v : X → ℝ) : 0 < Z x v :=
    sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P v x
  have hA_deriv (x y : X) : HasFDerivAt (A x y) ((-γ y * A x y u) • proj y) u := by
    have hpy := ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)
    have hc := (((hasDerivAt_const (u y) (-s_D * d x y)).sub
      ((deriv_fDivDualTilt_right hf hpy (hu y)).const_mul s_P)).exp).hasFDerivAt.comp u
        (proj y).hasFDerivAt
    have hfun : (fun b ↦ Real.exp (-s_D * d x y - s_P * fDivDualTilt f (p_X y).toReal b)) ∘
        ⇑(proj y) = A x y := by ext v; simp [A, rdpfTiltA_def, proj]
    exact (hfun ▸ hc).congr_fderiv
      (by ext w; simp [A, rdpfTiltA_def, γ, proj, smul_eq_mul]; ring)
  have hZ_deriv (x : X) : HasFDerivAt (Z x) (∑ k : X, (-h k * γ k * A x k u) • proj k) u :=
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hA_deriv x k).const_mul (h k)).congr_fderiv (by
        ext w; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, proj]
        exact Finset.sum_congr rfl fun k _ ↦ by ring)
  have hcoord (i : X) :
      HasFDerivAt (fun v : X → ℝ ↦ namRootMap d f p_X s_D s_P h v i)
        (∑ j : X, (namJacobianMatrix d f p_X s_D s_P h u i j) • proj j) u := by
    have hterm (x : X) : HasFDerivAt (fun v : X → ℝ ↦ (p_X x).toReal * A x i v / Z x v)
        ((p_X x).toReal • ((A x i u) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(Z x u ^ 2)⁻¹)).comp (∑ k : X, (-h k * γ k * A x k u) • proj k)) +
          (Z x u)⁻¹ • ((-γ i * A x i u) • proj i))) u :=
      (((hA_deriv x i).fun_mul
        ((hasFDerivAt_inv (hZ_pos x u).ne').comp u (hZ_deriv x))).const_mul
          (p_X x).toReal).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by simp [div_eq_mul_inv, mul_assoc])
    have hsub := (proj i).hasFDerivAt.fun_sub
      ((HasFDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x).const_mul (h i))
    have hfun : (fun v ↦ proj i v - h i * ∑ x : X, (p_X x).toReal * A x i v / Z x v) =
        fun v ↦ namRootMap d f p_X s_D s_P h v i := by
      ext v; simp [namRootMap_def, rdpfCoeffC_def, A, Z, proj]
    rw [hfun] at hsub
    refine hsub.congr_fderiv ?_; ext w
    simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, proj,
      ContinuousLinearMap.proj_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    have hterm_w (x : X) : (p_X x).toReal * (A x i u * (∑ j : X, (-h j * γ j * A x j u) * w j *
        -(Z x u ^ 2)⁻¹) + (Z x u)⁻¹ * (-γ i * A x i u * w i)) =
        -(p_X x).toReal * (A x i u / Z x u) * γ i * w i +
          ∑ j : X, ((p_X x).toReal * (A x i u * A x j u) / (Z x u) ^ 2) * (h j * γ j) * w j := by
      have hZ_ne := (hZ_pos x u).ne'
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]; congr 1
      · field_simp [hZ_ne]
      · exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hZ_ne]
    simp_rw [Finset.sum_mul, hterm_w, Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_comm]
    have hc_eq : h i * ∑ x : X, -(p_X x).toReal * (A x i u / Z x u) * γ i * w i =
        -(rdpfCoeffC d f p_X s_D s_P h u i * (h i * γ i) * w i) := by
      rw [rdpfCoeffC_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [A, Z]; ring
    have hM_eq : h i * ∑ j : X, ∑ x : X, (p_X x).toReal * (A x i u * A x j u) / Z x u ^ 2 *
        (h j * γ j) * w j = ∑ j : X, namMMatrix d f p_X s_D s_P h u i j * (h j * γ j) * w j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [namMMatrix_apply, ← Finset.sum_mul, ← Finset.sum_mul]; dsimp [A, Z]; ring
    have hrhs : (∑ j : X, namJacobianMatrix d f p_X s_D s_P h u i j * w j) =
        w i + (rdpfCoeffC d f p_X s_D s_P h u i * (h i * γ i) * w i -
          ∑ j : X, namMMatrix d f p_X s_D s_P h u i j * (h j * γ j) * w j) := by
      have hγ : ∀ j : X, s_P * h j * ((p_X j).toReal ^ 2 / u j ^ 3) *
          deriv (deriv f) ((p_X j).toReal / u j) = h j * γ j := fun j ↦ by dsimp [γ]; ring
      simp_rw [namJacobianMatrix_apply, hγ, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      simp only [↓reduceIte]
    rw [hc_eq, hM_eq, hrhs]; ring
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by
    ext w i; simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, proj, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct])

omit [Fintype X] [DecidableEq X] in
/-- Continuity at a point of a finite sum of continuous real-valued functions. -/
theorem continuousAt_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ} {a : α} (hg : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) a := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

omit [Fintype X] [DecidableEq X] in
/-- Continuity at `u` of `v ↦ fDivDualTilt f a (v k)` when `a > 0`, `u k > 0`, and `f`,
`deriv f` are continuous on `(0, ∞)`. -/
theorem continuousAt_fDivDualTilt_coord {f : ℝ → ℝ} (hf0 : ContinuousOn f (Set.Ioi 0))
    (hf1 : ContinuousOn (deriv f) (Set.Ioi 0)) {a : ℝ} (ha : 0 < a) {u : X → ℝ} (k : X)
    (hk : 0 < u k) : ContinuousAt (fun v : X → ℝ ↦ fDivDualTilt f a (v k)) u := by
  have hpi : ContinuousAt (fun v : X → ℝ ↦ a / v k) u :=
    continuousAt_const.div (continuous_apply k).continuousAt hk.ne'
  have hmem : a / u k ∈ Set.Ioi (0 : ℝ) := div_pos ha hk
  simp_rw [fDivDualTilt_def]
  exact ((hf0.continuousAt (Ioi_mem_nhds hmem)).comp (x := u) hpi).sub
    (hpi.mul ((hf1.continuousAt (Ioi_mem_nhds hmem)).comp (g := deriv f) (x := u) hpi))

omit [DecidableEq X] in
/-- Joint continuity at `u > 0` of `rdpfTiltA`, its partition sum $\sum_k h(k) A[\cdot](x, k)$,
and `rdpfCoeffC` when `f` and `deriv f` are continuous on `(0, ∞)`. -/
theorem continuousAt_rdpfTiltA_and_coeffC {f : ℝ → ℝ} (hf0 : ContinuousOn f (Set.Ioi 0))
    (hf_diff : ContinuousOn (deriv f) (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    (∀ x k, ContinuousAt (fun v : X → ℝ ↦ rdpfTiltA d f p_X s_D s_P v x k) u) ∧
      (∀ x, ContinuousAt (fun v : X → ℝ ↦
        ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P v x k) u) ∧
      (∀ i, ContinuousAt (fun v : X → ℝ ↦ rdpfCoeffC d f p_X s_D s_P h v i) u) := by
  have hA (x k : X) : ContinuousAt (fun v : X → ℝ ↦ rdpfTiltA d f p_X s_D s_P v x k) u := by
    simp_rw [rdpfTiltA_def]
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_fDivDualTilt_coord hf0 hf_diff
        (ENNReal.toReal_pos (hp k) (p_X.apply_ne_top k)) k (hu k))))
  have hZ (x : X) : ContinuousAt
      (fun v : X → ℝ ↦ ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P v x k) u :=
    continuousAt_sum_finset Finset.univ fun k _ ↦ continuousAt_const.mul (hA x k)
  refine ⟨hA, hZ, fun i ↦ ?_⟩
  simp_rw [rdpfCoeffC_def]
  exact continuousAt_sum_finset Finset.univ fun x _ ↦
    (continuousAt_const.mul (hA x i)).div (hZ x)
      (sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P u x).ne'

/-- Continuity of the Jacobian operator
`v ↦ (Matrix.toLin' (namJacobianMatrix ... h v)).toContinuousLinearMap`
on `(0, ∞)^X` for $f \in C^2(0, \infty)$. -/
theorem continuousAt_namJacobianMatrixCLM {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i)
    {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    ContinuousAt (fun v : X → ℝ ↦
      (Matrix.toLin' (namJacobianMatrix d f p_X s_D s_P h v)).toContinuousLinearMap) u := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf2 : ContinuousOn (deriv (deriv f)) (Set.Ioi 0) :=
    (hf1.deriv_of_isOpen (m := (0 : ℕ∞)) isOpen_Ioi (by norm_num)).continuousOn
  obtain ⟨hA_c, hZ_c, hc_c⟩ := continuousAt_rdpfTiltA_and_coeffC
    (hf.differentiableOn (by norm_num)).continuousOn hf1.continuousOn d hp s_D s_P hh_nn hh_pos hu
  have hcont_entry (i j : X) :
      ContinuousAt (fun v : X → ℝ ↦ namJacobianMatrix d f p_X s_D s_P h v i j) u := by
    have hM_c : ContinuousAt (fun v : X → ℝ ↦ namMMatrix d f p_X s_D s_P h v i j) u := by
      simp_rw [namMMatrix_apply]
      exact continuousAt_const.mul <| continuousAt_sum_finset Finset.univ fun x _ ↦
        (continuousAt_const.mul ((hA_c x i).mul (hA_c x j))).div ((hZ_c x).pow 2)
          (pow_ne_zero 2 (sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P u x).ne')
    have hG_c : ContinuousAt (fun v : X → ℝ ↦
        s_P * h j * ((p_X j).toReal ^ 2 / v j ^ 3) *
          deriv (deriv f) ((p_X j).toReal / v j)) u :=
      (continuousAt_const.mul (continuousAt_const.div ((continuous_apply j).continuousAt.pow 3)
        (pow_ne_zero 3 (hu j).ne'))).mul ((hf2.continuousAt (Ioi_mem_nhds (div_pos
          (ENNReal.toReal_pos (hp j) (p_X.apply_ne_top j)) (hu j)))).comp (g := deriv (deriv f))
          (x := u) (continuousAt_const.div (continuous_apply j).continuousAt (hu j).ne'))
    simp_rw [namJacobianMatrix_apply]
    refine continuousAt_const.add ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact ((hc_c i).sub hM_c).mul hG_c
    · simp only [hij, ↓reduceIte]; exact (continuousAt_const.sub hM_c).mul hG_c
  let toCLM : Matrix X X ℝ →ₗ[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ)) :=
    (LinearMap.toContinuousLinearMap :
      ((X → ℝ) →ₗ[ℝ] (X → ℝ)) ≃ₗ[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ))).toLinearMap.comp
      ((Matrix.toLin' : Matrix X X ℝ ≃ₗ[ℝ] ((X → ℝ) →ₗ[ℝ] (X → ℝ))).toLinearMap)
  exact ((LinearMap.continuous_of_finiteDimensional toCLM).continuousAt
    (x := namJacobianMatrix d f p_X s_D s_P h u)).comp (g := ⇑toCLM)
    (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hcont_entry i j)

end JacobianDeriv

section StructuralBounds
variable {X : Type*} [Fintype X]

/-- Entrywise nonnegativity of `namMMatrix` when `0 ≤ h`. -/
theorem namMMatrix_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (u : X → ℝ) (i j : X) :
    0 ≤ namMMatrix d f p_X s_D s_P h u i j := by
  rw [namMMatrix_apply]
  refine mul_nonneg (hh_nn i) (Finset.sum_nonneg fun x _ ↦ div_nonneg ?_ (sq_nonneg _))
  exact mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (rdpfTiltA_pos d f p_X s_D s_P u x i).le (rdpfTiltA_pos d f p_X s_D s_P u x j).le)

/-- **Column-sum identity (`line 1033` index correction: $C(j)$, not $C(i)$)**:
$\sum_{i \in X} M[h, u](i, j) = c[h, u](j)$ whenever $h \ge 0$ and $\exists i_0,\, h(i_0) > 0$. -/
theorem sum_namMMatrix_col (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) (u : X → ℝ) (j : X) :
    ∑ i : X, namMMatrix d f p_X s_D s_P h u i j = rdpfCoeffC d f p_X s_D s_P h u j := by
  simp_rw [namMMatrix_apply, Finset.mul_sum]; rw [Finset.sum_comm, rdpfCoeffC_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set Zx := ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k
  have hZx := sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P u x
  have hrw : (∑ i : X, h i * ((p_X x).toReal *
      (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) / Zx ^ 2)) =
      ((p_X x).toReal * rdpfTiltA d f p_X s_D s_P u x j / Zx ^ 2) * Zx := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrw]; field_simp [hZx.ne']

/-- Nonnegativity of diagonal entries `c(j) - M(j, j)` of `C - M`. -/
theorem namMMatrix_diag_le_rdpfCoeffC (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) (u : X → ℝ) (j : X) :
    namMMatrix d f p_X s_D s_P h u j j ≤ rdpfCoeffC d f p_X s_D s_P h u j := by
  rw [← sum_namMMatrix_col d f p_X s_D s_P hh_nn hh_pos u j]
  exact Finset.single_le_sum (fun i _ ↦ namMMatrix_nonneg d f p_X s_D s_P hh_nn u i j)
    (Finset.mem_univ j)

end StructuralBounds

end Papers.arxiv_2408_15015
end
