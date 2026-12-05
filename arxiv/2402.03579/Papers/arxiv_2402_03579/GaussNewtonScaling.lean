module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vysogorets, Anna Dawid, Julia Kempe,
   "Deconstructing the Goldilocks Zone of Neural Network Initialization", arXiv:2402.03579 (v2),
   https://arxiv.org/abs/2402.03579. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2402_03579.NotationAndCurvature

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gauss–Newton Decomposition and Homogeneity Scaling of the Loss Hessian

This module formalizes the analytical results of Section 3 of
Vysogorets, Dawid, and Kempe (`arXiv:2402.03579v2`):

1. **Jacobian and Gauss–Newton components**: `jacobianMatrix`, `gTermAt`, and `hTermAt`
   representing $J_{ki} = \partial z_k / \partial \theta_i$,
   $G_*(p) = J^\top (\mathrm{diag}(p) - p p^\top) J$, and
   $H_*(p) = \sum_{k=1}^K (p_k - \mathbf{1}_{k=y}) \nabla^2_\theta z_k(\theta)$.
2. **Logit derivatives of cross-entropy**: `fderiv_logitsCrossEntropy` and
   `hessianMatrix_logitsCrossEntropy` establishing $\nabla_z \ell = T^{-1}(p - e_y)$ and
   $\nabla^2_z \ell = T^{-2}(\mathrm{diag}(p) - p p^\top)$.
3. **Chain rule and Gauss–Newton decomposition** (Equations (3) and (4)):
   `fderiv_comp_logitsCrossEntropy` and `gaussNewton_hessian_decomp` for single samples and
   finite batch averages ($N \ge 1$).
4. **Homogeneity scaling** (Equation (5)): `contDiffAt_comp_smul_of_isHomogeneous`,
   `jacobianMatrix_smul_of_isHomogeneous` ($J' = \alpha^{L-1} J$),
   `hessianMatrix_coord_smul_of_isHomogeneous` ($\nabla^2 z'_k = \alpha^{L-2} \nabla^2 z_k$), and
   `scaled_gaussNewton_decomp` ($H' = \alpha^{2L-2} T^{-2} G_*(p') + \alpha^{L-2} T^{-1} H_*(p')$).
5. **Temperature-scaling invariance and collapse regimes**: invariance under $T = \alpha^L$
   ($p' = p$, $\nabla_{\theta'} \ell' = \alpha^{-1} \nabla_\theta \ell$, $H' = \alpha^{-2} H$,
   and equal positive curvature), one-hot collapse $G_*(e_c) = 0$, and small-$\alpha$ decay
   rates $\|G'_*\|_2 = \mathcal{O}(\alpha^{2L-2})$ and $\|H'_*\|_2 = \mathcal{O}(\alpha^{L-2})$
   at $T = 1$.
6. **Non-vacuity witness**: an explicit nontrivial $2$-homogeneous quadratic map on
   `EuclideanSpace ℝ (Fin 2)` verifying `scaled_gaussNewton_decomp` and
   `positiveCurvature_scaled_temp_eq` jointly.

## Main declarations

* `Papers.arxiv_2402_03579.jacobianMatrix`, `gTermAt`, `hTermAt`.
* `Papers.arxiv_2402_03579.fderiv_logitsCrossEntropy`, `hessianMatrix_logitsCrossEntropy`.
* `Papers.arxiv_2402_03579.fderiv_comp_logitsCrossEntropy`, `gaussNewton_hessian_decomp`,
  `gaussNewton_hessian_decomp_batch`.
* `Papers.arxiv_2402_03579.contDiffAt_comp_smul_of_isHomogeneous`,
  `jacobianMatrix_smul_of_isHomogeneous`, `hessianMatrix_coord_smul_of_isHomogeneous`,
  `scaled_gaussNewton_decomp`, `scaled_gaussNewton_decomp_of_two_le`,
  `scaled_gaussNewton_decomp_batch`.
* `Papers.arxiv_2402_03579.softmaxTemp_scaled_eq`, `fderiv_scaled_temp_eq`,
  `hessianMatrix_scaled_temp_eq`, `positiveCurvature_scaled_temp_eq`, `gTermAt_oneHot`,
  `gTermAt_scaled_isBigO`, `hTermAt_scaled_isBigO`.
* `Papers.arxiv_2402_03579.exists_homogeneous_quadratic_gaussNewton_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.03579v2`):
  Section 3 (Equations (3), (4), (5),
  temperature scaling $T = \alpha^L$, one-hot collapse, and small-$\alpha$ decay scaling).
-/

public section

noncomputable section

open Filter Set Matrix
open scoped Topology BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2402_03579

/-! ### 1. Jacobian Matrix and Gauss–Newton Terms -/

section Definitions

variable {P K : ℕ}

/-- Coordinate Jacobian matrix $J \in \mathbb{R}^{K \times P}$ of a logit map
`f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)` at `θ`, with entry `(k, i)` equal to
$\partial f_k(\theta) / \partial \theta_i$. -/
def jacobianMatrix (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) : Matrix (Fin K) (Fin P) ℝ :=
  Matrix.of fun k i ↦ fderiv ℝ (fun x ↦ f x k) θ (EuclideanSpace.single i (1 : ℝ))

theorem jacobianMatrix_def (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) :
    jacobianMatrix f θ =
      Matrix.of fun k i ↦ fderiv ℝ (fun x ↦ f x k) θ (EuclideanSpace.single i (1 : ℝ)) := by
  unfold jacobianMatrix
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) (k : Fin K) (i : Fin P) :
    jacobianMatrix f θ k i = fderiv ℝ (fun x ↦ f x k) θ (EuclideanSpace.single i (1 : ℝ)) := by
  unfold jacobianMatrix
  rfl

/-- Gauss–Newton G-term $G_*(p) = J^\top (\mathrm{diag}(p) - p p^\top) J \in
\mathbb{R}^{P \times P}$ associated with `p : Fin K → ℝ` and `J : Matrix (Fin K) (Fin P) ℝ`. -/
def gTermAt (p : Fin K → ℝ) (J : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Jᵀ * simplexCenteredCov p * J

theorem gTermAt_def (p : Fin K → ℝ) (J : Matrix (Fin K) (Fin P) ℝ) :
    gTermAt p J = Jᵀ * simplexCenteredCov p * J := by
  unfold gTermAt
  rfl

@[simp, grind =]
theorem gTermAt_apply (p : Fin K → ℝ) (J : Matrix (Fin K) (Fin P) ℝ) (i j : Fin P) :
    gTermAt p J i j = ∑ k : Fin K, ∑ c : Fin K, J k i * simplexCenteredCov p k c * J c j := by
  simp only [gTermAt_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem gTermAt_smul_right (p : Fin K → ℝ) (c : ℝ) (J : Matrix (Fin K) (Fin P) ℝ) :
    gTermAt p (c • J) = (c ^ 2) • gTermAt p J := by
  rw [gTermAt_def, gTermAt_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sq]

theorem gTermAt_isSymm (p : Fin K → ℝ) (J : Matrix (Fin K) (Fin P) ℝ) :
    (gTermAt p J).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gTermAt_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : simplexCenteredCov p k c = simplexCenteredCov p c k :=
    congr_fun (congr_fun (simplexCenteredCov_isSymm p) c) k
  calc
    J k j * simplexCenteredCov p k c * J c i
      = J c i * simplexCenteredCov p c k * J k j := by rw [hsym]; ring

/-- Gauss–Newton H-term $H_*(p) = \sum_{k=1}^K (p_k - \mathbf{1}_{k=y}) \nabla^2_\theta f_k(\theta)$
in $\mathbb{R}^{P \times P}$. -/
def hTermAt (p : Fin K → ℝ) (y : Fin K) (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) : Matrix (Fin P) (Fin P) ℝ :=
  ∑ k : Fin K, (p k - if k = y then (1 : ℝ) else 0) •
    Optimization.hessianMatrix (fun x ↦ f x k) θ

theorem hTermAt_def (p : Fin K → ℝ) (y : Fin K) (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) :
    hTermAt p y f θ = ∑ k : Fin K, (p k - if k = y then (1 : ℝ) else 0) •
      Optimization.hessianMatrix (fun x ↦ f x k) θ := by
  unfold hTermAt
  rfl

@[simp, grind =]
theorem hTermAt_apply (p : Fin K → ℝ) (y : Fin K) (f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ))
    (θ : EuclideanSpace ℝ (Fin P)) (i j : Fin P) :
    hTermAt p y f θ i j = ∑ k : Fin K, (p k - if k = y then (1 : ℝ) else 0) *
      Optimization.hessianMatrix (fun x ↦ f x k) θ i j := by
  simp [hTermAt_def, Matrix.sum_apply]

end Definitions

/-! ### 2. First and Second Derivatives of Temperature-Scaled Cross-Entropy -/

section LogitsCrossEntropyDerivs

variable {K : ℕ}

private noncomputable abbrev projPi (K : ℕ) (c : Fin K) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) c

private lemma hasFDerivAt_exp_div_temp (T : ℝ) (c : Fin K) (z : Fin K → ℝ) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ Real.exp (w c / T))
      ((Real.exp (z c / T) * T⁻¹) • projPi K c) z := by
  have h1 : HasFDerivAt (fun w : Fin K → ℝ ↦ w c / T) (T⁻¹ • projPi K c) z := by
    simpa [div_eq_inv_mul] using (projPi K c).hasFDerivAt.const_mul T⁻¹
  convert h1.exp using 1
  ext v
  simp [smul_eq_mul]
  ring

private lemma hasFDerivAt_sum_exp_div_temp (T : ℝ) (z : Fin K → ℝ) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ ∑ c : Fin K, Real.exp (w c / T))
      (∑ c : Fin K, (Real.exp (z c / T) * T⁻¹) • projPi K c) z :=
  HasFDerivAt.fun_sum fun c _ ↦ hasFDerivAt_exp_div_temp T c z

private lemma hasFDerivAt_logSumExp_div_temp (hK : 0 < K) (T : ℝ) (z : Fin K → ℝ) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ (Finset.univ : Finset (Fin K)).logSumExp (fun c ↦ w c / T))
      (∑ c : Fin K, (T⁻¹ * softmaxTemp T z c) • projPi K c) z := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hpos : 0 < ∑ c : Fin K, Real.exp (z c / T) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun c ↦ z c / T)
  have hlog : HasFDerivAt (fun w : Fin K → ℝ ↦ Real.log (∑ c : Fin K, Real.exp (w c / T)))
      ((∑ c : Fin K, Real.exp (z c / T))⁻¹ •
        ∑ c : Fin K, (Real.exp (z c / T) * T⁻¹) • projPi K c) z :=
    (hasFDerivAt_sum_exp_div_temp T z).log hpos.ne'
  simp_rw [Finset.logSumExp_def]
  convert hlog using 1
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, softmaxTemp_apply, projPi]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private lemma hasFDerivAt_logitsCrossEntropy_pi (hK : 0 < K) (T : ℝ) (y : Fin K) (z : Fin K → ℝ) :
    HasFDerivAt (logitsCrossEntropy T y)
      (∑ k : Fin K, (T⁻¹ * (softmaxTemp T z k - if k = y then (1 : ℝ) else 0)) •
        projPi K k) z := by
  have heq : logitsCrossEntropy T y =
      fun w : Fin K → ℝ ↦ (Finset.univ : Finset (Fin K)).logSumExp (fun c ↦ w c / T) - w y / T := by
    ext w
    exact logitsCrossEntropy_eq_logSumExp_sub hK T y w
  rw [heq]
  have hy : HasFDerivAt (fun w : Fin K → ℝ ↦ w y / T) (T⁻¹ • projPi K y) z := by
    simpa [div_eq_inv_mul] using (projPi K y).hasFDerivAt.const_mul T⁻¹
  convert (hasFDerivAt_logSumExp_div_temp hK T z).fun_sub hy using 1
  ext v
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, projPi]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Fréchet derivative of `z ↦ logitsCrossEntropy T y z.ofLp` on `EuclideanSpace ℝ (Fin K)`
is the dual of `T⁻¹ • (p - e_y)`. -/
theorem fderiv_logitsCrossEntropy (hK : 0 < K) (T : ℝ) (y : Fin K)
    (z : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y w.ofLp) z =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
        (T⁻¹ • WithLp.toLp 2 (softmaxTemp T z.ofLp - Pi.single y (1 : ℝ))) := by
  let e : EuclideanSpace ℝ (Fin K) →L[ℝ] (Fin K → ℝ) :=
    (EuclideanSpace.equiv (Fin K) ℝ).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y w.ofLp)
      ((∑ k : Fin K, (T⁻¹ * (softmaxTemp T z.ofLp k - if k = y then (1 : ℝ) else 0)) •
        projPi K k).comp e) z :=
    (hasFDerivAt_logitsCrossEntropy_pi hK T y z.ofLp).comp z e.hasFDerivAt
  rw [hcomp.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
    projPi, e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hky : k = y <;> simp [hky] <;> ring

private lemma hasFDerivAt_softmaxTemp_pi (hK : 0 < K) (T : ℝ) (k : Fin K) (z : Fin K → ℝ) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ softmaxTemp T w k)
      (∑ c : Fin K, (T⁻¹ * simplexCenteredCov (softmaxTemp T z) k c) • projPi K c) z := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hpos : 0 < ∑ c : Fin K, Real.exp (z c / T) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun c ↦ z c / T)
  have hinv_base : HasDerivAt (fun y : ℝ ↦ y⁻¹)
      (-((∑ c : Fin K, Real.exp (z c / T)) ^ 2)⁻¹) (∑ c : Fin K, Real.exp (z c / T)) :=
    hasDerivAt_inv hpos.ne'
  have hinv : HasFDerivAt (fun w : Fin K → ℝ ↦ (∑ c : Fin K, Real.exp (w c / T))⁻¹)
      ((-((∑ c : Fin K, Real.exp (z c / T)) ^ 2)⁻¹) •
        ∑ c : Fin K, (Real.exp (z c / T) * T⁻¹) • projPi K c) z :=
    hinv_base.comp_hasFDerivAt z (hasFDerivAt_sum_exp_div_temp T z)
  have heq : (fun w : Fin K → ℝ ↦ softmaxTemp T w k) =
      fun w ↦ Real.exp (w k / T) * (∑ c : Fin K, Real.exp (w c / T))⁻¹ := by
    ext w
    rw [softmaxTemp_apply, div_eq_mul_inv]
  rw [heq]
  convert (hasFDerivAt_exp_div_temp T k z).fun_mul hinv using 1
  ext v
  set S : ℝ := ∑ c : Fin K, Real.exp (z c / T)
  have hSne : S ≠ 0 := hpos.ne'
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, simplexCenteredCov_apply, softmaxTemp_apply,
    projPi, S]
  rw [Finset.mul_sum]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · simp [ite_mul]
    field_simp [hSne]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    field_simp [hSne]

/-- Hessian matrix of `w ↦ logitsCrossEntropy T y w.ofLp` at `z : EuclideanSpace ℝ (Fin K)`:
$\nabla^2_z \ell = T^{-2}(\mathrm{diag}(p) - p p^\top)$ where $p = \sigma_T(z)$. -/
theorem hessianMatrix_logitsCrossEntropy (hK : 0 < K) (T : ℝ) (y : Fin K)
    (z : EuclideanSpace ℝ (Fin K)) :
    Optimization.hessianMatrix
      (fun w : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y w.ofLp) z =
      (T⁻¹ ^ 2) • simplexCenteredCov (softmaxTemp T z.ofLp) := by
  let e : EuclideanSpace ℝ (Fin K) →L[ℝ] (Fin K → ℝ) :=
    (EuclideanSpace.equiv (Fin K) ℝ).toContinuousLinearMap
  have h1 : ∀ w : EuclideanSpace ℝ (Fin K),
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y u.ofLp) w =
        ∑ k : Fin K, (T⁻¹ * (softmaxTemp T w.ofLp k - if k = y then (1 : ℝ) else 0)) •
          ((projPi K k).comp e) := by
    intro w
    have hc := ((hasFDerivAt_logitsCrossEntropy_pi hK T y w.ofLp).comp w e.hasFDerivAt).fderiv
    change fderiv ℝ (logitsCrossEntropy T y ∘ WithLp.ofLp) w = _
    rw [hc]
    ext v
    simp [ContinuousLinearMap.comp_apply, smul_apply]
  have h2 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin K) ↦
        fderiv ℝ (fun u : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y u.ofLp) w)
      (∑ k : Fin K,
        (T⁻¹ • ((∑ c : Fin K, (T⁻¹ * simplexCenteredCov (softmaxTemp T z.ofLp) k c) •
          ((projPi K c).comp e)))).smulRight ((projPi K k).comp e)) z := by
    have heq : (fun w : EuclideanSpace ℝ (Fin K) ↦
        fderiv ℝ (fun u : EuclideanSpace ℝ (Fin K) ↦ logitsCrossEntropy T y u.ofLp) w) =
        fun w ↦ ∑ k : Fin K, (T⁻¹ * (softmaxTemp T w.ofLp k - if k = y then (1 : ℝ) else 0)) •
          ((projPi K k).comp e) := funext h1
    rw [heq]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hsk : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦
        T⁻¹ * (softmaxTemp T w.ofLp k - if k = y then (1 : ℝ) else 0))
        (T⁻¹ • ((∑ c : Fin K, (T⁻¹ * simplexCenteredCov (softmaxTemp T z.ofLp) k c) •
          ((projPi K c).comp e)))) z := by
      convert (((hasFDerivAt_softmaxTemp_pi hK T k z.ofLp).comp z e.hasFDerivAt).sub_const
        (if k = y then (1 : ℝ) else 0)).const_mul T⁻¹ using 2
      · congr 1
      · ext w
        simp [ContinuousLinearMap.comp_apply, smul_apply]
    exact hsk.smul_const ((projPi K k).comp e)
  ext j i
  rw [Optimization.hessianMatrix_apply, h2.fderiv]
  have he_single : ∀ (a b : Fin K), ((projPi K a).comp e) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then (1 : ℝ) else 0 := fun a b ↦ by
    change (Pi.single b (1 : ℝ) : Fin K → ℝ) a = _
    simp [Pi.single_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, he_single, smul_eq_mul, Matrix.smul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsym : simplexCenteredCov (softmaxTemp T z.ofLp) i j =
      simplexCenteredCov (softmaxTemp T z.ofLp) j i :=
    congr_fun (congr_fun (simplexCenteredCov_isSymm (softmaxTemp T z.ofLp)) j) i
  rw [hsym]
  ring

end LogitsCrossEntropyDerivs

/-! ### 3. Chain Rule and Gauss–Newton Decomposition (Equations (3) and (4)) -/

section GaussNewtonDecomp

variable {P K : ℕ}

private lemma differentiableAt_logitsCrossEntropy_pi (hK : 0 < K) (T : ℝ) (y : Fin K)
    (z : Fin K → ℝ) :
    DifferentiableAt ℝ (logitsCrossEntropy T y) z :=
  (hasFDerivAt_logitsCrossEntropy_pi hK T y z).differentiableAt

private lemma differentiableAt_pi_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → (Fin K → ℝ)} {x : E} (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun u ↦ f u k) x) :
    DifferentiableAt ℝ f x :=
  differentiableAt_pi.mpr hf

private lemma hasFDerivAt_fderiv_coord_of_contDiffAt {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)}
    {θ : EuclideanSpace ℝ (Fin P)} (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ)
    (k : Fin K) :
    HasFDerivAt (fderiv ℝ (fun x ↦ f x k)) (fderiv ℝ (fderiv ℝ (fun x ↦ f x k)) θ) θ :=
  (((hf k).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- First derivative of the composite cross-entropy loss `x ↦ logitsCrossEntropy T y (f x)`
(Equation (3)):
$\partial \ell / \partial \theta = T^{-1} \sum_{k=1}^K (p_k - \mathbf{1}_{k=y})
\partial z_k / \partial \theta$. -/
theorem fderiv_comp_logitsCrossEntropy (hK : 0 < K) (T : ℝ) (y : Fin K)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) :
    fderiv ℝ (fun x ↦ logitsCrossEntropy T y (f x)) θ =
      T⁻¹ • ∑ k : Fin K, (softmaxTemp T (f θ) k - if k = y then (1 : ℝ) else 0) •
        fderiv ℝ (fun x ↦ f x k) θ := by
  have hf_all : DifferentiableAt ℝ f θ := differentiableAt_pi_of_coords hf
  have hcomp : fderiv ℝ (logitsCrossEntropy T y ∘ f) θ =
      (fderiv ℝ (logitsCrossEntropy T y) (f θ)).comp (fderiv ℝ f θ) :=
    fderiv_comp θ (differentiableAt_logitsCrossEntropy_pi hK T y (f θ)) hf_all
  have hfd_l : fderiv ℝ (logitsCrossEntropy T y) (f θ) =
      ∑ k : Fin K, (T⁻¹ * (softmaxTemp T (f θ) k - if k = y then (1 : ℝ) else 0)) •
        projPi K k :=
    (hasFDerivAt_logitsCrossEntropy_pi hK T y (f θ)).fderiv
  change fderiv ℝ (logitsCrossEntropy T y ∘ f) θ = _
  rw [hcomp, hfd_l]
  ext v
  have hproj : ∀ k : Fin K, (fderiv ℝ f θ v) k = fderiv ℝ (fun x ↦ f x k) θ v := fun k ↦ by
    have hk : HasFDerivAt (fun x ↦ f x k)
        ((projPi K k).comp (fderiv ℝ f θ)) θ :=
      (projPi K k).hasFDerivAt.comp θ hf_all.hasFDerivAt
    rw [hk.fderiv]
    rfl
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hproj, projPi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Single-sample Gauss–Newton decomposition (Equation (4)): for $C^2$ logits `f` at `θ`,
`hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) θ =
T⁻¹ ^ 2 • gTermAt p J + T⁻¹ • hTermAt p y f θ`, where `p = softmaxTemp T (f θ)` and
`J = jacobianMatrix f θ`. -/
theorem gaussNewton_hessian_decomp (hK : 0 < K) (T : ℝ) (y : Fin K)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) θ =
      (T⁻¹ ^ 2) • gTermAt (softmaxTemp T (f θ)) (jacobianMatrix f θ) +
        T⁻¹ • hTermAt (softmaxTemp T (f θ)) y f θ := by
  have hev_diff : ∀ᶠ x in 𝓝 θ, ∀ k : Fin K, DifferentiableAt ℝ (fun u ↦ f u k) x := by
    rw [Filter.eventually_all]
    intro k
    exact ((hf k).eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have heq_fderiv : (fun x ↦ fderiv ℝ (fun u ↦ logitsCrossEntropy T y (f u)) x) =ᶠ[𝓝 θ]
      fun x ↦ T⁻¹ • ∑ k : Fin K, (softmaxTemp T (f x) k - if k = y then (1 : ℝ) else 0) •
        fderiv ℝ (fun u ↦ f u k) x :=
    hev_diff.mono fun x hx ↦ fderiv_comp_logitsCrossEntropy hK T y hx
  have hf_all : DifferentiableAt ℝ f θ :=
    differentiableAt_pi_of_coords fun k ↦ (hf k).differentiableAt (by norm_num)
  have hp_fderiv : ∀ k : Fin K,
      HasFDerivAt (fun x ↦ softmaxTemp T (f x) k - if k = y then (1 : ℝ) else 0)
        ((∑ c : Fin K, (T⁻¹ * simplexCenteredCov (softmaxTemp T (f θ)) k c) •
          projPi K c).comp (fderiv ℝ f θ)) θ := fun k ↦
    ((hasFDerivAt_softmaxTemp_pi hK T k (f θ)).comp θ hf_all.hasFDerivAt).sub_const _
  have hsum_fderiv : HasFDerivAt
      (fun x ↦ T⁻¹ • ∑ k : Fin K, (softmaxTemp T (f x) k - if k = y then (1 : ℝ) else 0) •
        fderiv ℝ (fun u ↦ f u k) x)
      (T⁻¹ • ∑ k : Fin K,
        ((softmaxTemp T (f θ) k - if k = y then (1 : ℝ) else 0) •
            fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) θ +
          ((∑ c : Fin K, (T⁻¹ * simplexCenteredCov (softmaxTemp T (f θ)) k c) •
            projPi K c).comp (fderiv ℝ f θ)).smulRight
              (fderiv ℝ (fun u ↦ f u k) θ))) θ := by
    refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).const_smul T⁻¹
    exact (hp_fderiv k).fun_smul (hasFDerivAt_fderiv_coord_of_contDiffAt hf k)
  have hproj : ∀ (c : Fin K) (v : EuclideanSpace ℝ (Fin P)),
      (fderiv ℝ f θ v) c = fderiv ℝ (fun u ↦ f u c) θ v := fun c v ↦ by
    have hc : HasFDerivAt (fun u ↦ f u c) ((projPi K c).comp (fderiv ℝ f θ)) θ :=
      (projPi K c).hasFDerivAt.comp θ hf_all.hasFDerivAt
    rw [hc.fderiv]
    rfl
  ext i j
  rw [Optimization.hessianMatrix_apply, heq_fderiv.fderiv_eq, hsum_fderiv.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hproj, projPi,
    Matrix.add_apply, Matrix.smul_apply, gTermAt_apply, hTermAt_apply, jacobianMatrix_apply,
    Optimization.hessianMatrix_apply]
  have hsym : ∀ k c : Fin K,
      simplexCenteredCov (softmaxTemp T (f θ)) k c =
        simplexCenteredCov (softmaxTemp T (f θ)) c k := fun k c ↦
    congr_fun (congr_fun (simplexCenteredCov_isSymm (softmaxTemp T (f θ))) c) k
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsym k c]
  ring

/-- Full-batch Gauss–Newton decomposition (`main.tex` line 187): for a finite batch of `N` samples
with logits `f μ` and targets `y μ`, the Hessian of the batch average loss equals
`T⁻¹ ^ 2` times the batch average of `gTermAt` plus `T⁻¹` times the batch average of `hTermAt`. -/
theorem gaussNewton_hessian_decomp_batch (hK : 0 < K) {N : ℕ} (T : ℝ)
    (y : Fin N → Fin K) {f : Fin N → EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)}
    {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ μ : Fin N, ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f μ x k) θ) :
    Optimization.hessianMatrix
      (fun x ↦ (N : ℝ)⁻¹ * ∑ μ : Fin N, logitsCrossEntropy T (y μ) (f μ x)) θ =
      (T⁻¹ ^ 2) • ((N : ℝ)⁻¹ •
        ∑ μ : Fin N, gTermAt (softmaxTemp T (f μ θ)) (jacobianMatrix (f μ) θ)) +
      T⁻¹ • ((N : ℝ)⁻¹ •
        ∑ μ : Fin N, hTermAt (softmaxTemp T (f μ θ)) (y μ) (f μ) θ) := by
  have hcd : ∀ μ : Fin N, ContDiffAt ℝ 2 (fun x ↦ logitsCrossEntropy T (y μ) (f μ x)) θ := by
    intro μ
    have h1 : ContDiffAt ℝ 2 (logitsCrossEntropy T (y μ)) (f μ θ) := by
      have heq : logitsCrossEntropy T (y μ) =
          fun w : Fin K → ℝ ↦
            Real.log (∑ c : Fin K, Real.exp (T⁻¹ * w c)) - T⁻¹ * w (y μ) := by
        ext w
        rw [logitsCrossEntropy_eq_logSumExp_sub hK T (y μ) w, Finset.logSumExp_def]
        simp [div_eq_inv_mul, mul_comm]
      rw [heq]
      have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
      have hpos : 0 < ∑ c : Fin K, Real.exp (T⁻¹ * f μ θ c) :=
        Finset.sum_exp_pos Finset.univ_nonempty (fun c ↦ T⁻¹ * f μ θ c)
      have hproj_cd : ∀ c : Fin K, ContDiff ℝ 2 (projPi K c) := fun c ↦ (projPi K c).contDiff
      have hsum_cd :
          ContDiffAt ℝ 2 (fun w : Fin K → ℝ ↦ ∑ c : Fin K, Real.exp (T⁻¹ * w c)) (f μ θ) :=
        ContDiffAt.sum fun c _ ↦ ((contDiff_const (c := T⁻¹)).mul (hproj_cd c)).contDiffAt.exp
      have hy_cd : ContDiffAt ℝ 2 (fun w : Fin K → ℝ ↦ T⁻¹ * w (y μ)) (f μ θ) :=
        ((contDiff_const (c := T⁻¹)).mul (hproj_cd (y μ))).contDiffAt
      exact (hsum_cd.log hpos.ne').sub hy_cd
    exact h1.comp θ (contDiffAt_pi.mpr (hf μ))
  have hev_diff : ∀ᶠ x in 𝓝 θ, ∀ μ : Fin N,
      DifferentiableAt ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u)) x := by
    rw [Filter.eventually_all]
    intro μ
    exact ((hcd μ).eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have heq_fd : (fun x ↦ fderiv ℝ (fun u ↦ (N : ℝ)⁻¹ * ∑ μ : Fin N,
      logitsCrossEntropy T (y μ) (f μ u)) x) =ᶠ[𝓝 θ]
      fun x ↦ (N : ℝ)⁻¹ • ∑ μ : Fin N,
        fderiv ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u)) x := by
    refine hev_diff.mono fun x hx ↦ ?_
    have hsum : HasFDerivAt
        (fun u ↦ ∑ μ : Fin N, logitsCrossEntropy T (y μ) (f μ u))
        (∑ μ : Fin N, fderiv ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u)) x) x :=
      HasFDerivAt.fun_sum fun μ _ ↦ (hx μ).hasFDerivAt
    exact (hsum.const_mul (N : ℝ)⁻¹).fderiv
  have hfd2 : HasFDerivAt
      (fun x ↦ (N : ℝ)⁻¹ • ∑ μ : Fin N,
        fderiv ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u)) x)
      ((N : ℝ)⁻¹ • ∑ μ : Fin N,
        fderiv ℝ (fderiv ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u))) θ) θ :=
    (HasFDerivAt.fun_sum fun μ _ ↦
      (((hcd μ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    ).const_smul (N : ℝ)⁻¹
  ext i j
  rw [Optimization.hessianMatrix_apply, heq_fd.fderiv_eq, hfd2.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
  have hterm : ∀ μ : Fin N,
      fderiv ℝ (fderiv ℝ (fun u ↦ logitsCrossEntropy T (y μ) (f μ u))) θ
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        T⁻¹ ^ 2 * gTermAt (softmaxTemp T (f μ θ)) (jacobianMatrix (f μ) θ) i j +
          T⁻¹ * hTermAt (softmaxTemp T (f μ θ)) (y μ) (f μ) θ i j := by
    intro μ
    have hg := congr_fun (congr_fun (gaussNewton_hessian_decomp hK T (y μ) (hf μ)) i) j
    simpa [Optimization.hessianMatrix_apply] using hg
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end GaussNewtonDecomp

/-! ### 4. Homogeneity Scaling of Derivatives and Gauss–Newton Decomposition (Equation (5)) -/

section HomogeneityScaling

variable {P K : ℕ}

private lemma hasFDerivAt_smul_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (x : E) :
    HasFDerivAt (fun u : E ↦ α • u) (α • ContinuousLinearMap.id ℝ E) x :=
  (hasFDerivAt_id x).const_smul α

private lemma coord_eq_pow_mul_inv_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) (k : Fin K) :
    (fun x ↦ f x k) = fun x ↦ (α ^ L) * f (α⁻¹ • x) k := by
  ext x
  have h1 := congr_fun ((isHomogeneous_iff L f).mp hf_hom hα (α⁻¹ • x)) k
  have h2 : α • (α⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  rw [h2] at h1
  simpa [smul_eq_mul] using h1

private lemma differentiableAt_coord_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) (k : Fin K) :
    DifferentiableAt ℝ (fun x ↦ f x k) (α • θ) := by
  rw [coord_eq_pow_mul_inv_smul_of_isHomogeneous hf_hom hα k]
  have hpt : α⁻¹ • (α • θ) = θ := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hsmul := (hasFDerivAt_smul_space α⁻¹ (α • θ)).differentiableAt
  exact ((hpt ▸ hf k).comp (α • θ) hsmul).const_mul _

/-- If `f` is positively `L`-homogeneous and $C^2$ at `θ`, then `f` is $C^2$ at `α • θ` for
any `α > 0`. -/
theorem contDiffAt_comp_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) (k : Fin K) :
    ContDiffAt ℝ 2 (fun x ↦ f x k) (α • θ) := by
  rw [coord_eq_pow_mul_inv_smul_of_isHomogeneous hf_hom hα k]
  have hsmul : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin P) ↦ α⁻¹ • x) (α • θ) :=
    (contDiff_const (c := α⁻¹) |>.smul contDiff_id).contDiffAt
  have hpt : α⁻¹ • (α • θ) = θ := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hcomp : ContDiffAt ℝ 2 (fun x ↦ f (α⁻¹ • x) k) (α • θ) :=
    (hpt ▸ hf k).comp (α • θ) hsmul
  exact contDiffAt_const.mul hcomp

private lemma fderiv_coord_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) (k : Fin K) :
    fderiv ℝ (fun x ↦ f x k) (α • θ) = (α ^ ((L : ℤ) - 1)) • fderiv ℝ (fun x ↦ f x k) θ := by
  have hdiff_scaled := differentiableAt_coord_smul_of_isHomogeneous hf_hom hα hf k
  have hid : (fun x ↦ f (α • x) k) = fun x ↦ (α ^ L) * f x k := by
    ext x
    exact congr_fun ((isHomogeneous_iff L f).mp hf_hom hα x) k
  have h1 : fderiv ℝ (fun x ↦ f (α • x) k) θ = α • fderiv ℝ (fun x ↦ f x k) (α • θ) := by
    have hc := hdiff_scaled.hasFDerivAt.comp θ (hasFDerivAt_smul_space α θ)
    change fderiv ℝ ((fun x ↦ f x k) ∘ fun x ↦ α • x) θ = _
    rw [hc.fderiv]
    ext v
    simp [smul_eq_mul]
  have h2 : fderiv ℝ (fun x ↦ (α ^ L) * f x k) θ = (α ^ L) • fderiv ℝ (fun x ↦ f x k) θ :=
    ((hf k).hasFDerivAt.const_mul (α ^ L)).fderiv
  rw [hid, h2] at h1
  have hpow : α ^ ((L : ℤ) - 1) = α⁻¹ * (α ^ L : ℝ) := by
    rw [zpow_sub₀ hα.ne', zpow_natCast, zpow_one, div_eq_inv_mul, mul_comm]
  calc
    fderiv ℝ (fun x ↦ f x k) (α • θ)
      = α⁻¹ • (α • fderiv ℝ (fun x ↦ f x k) (α • θ)) := by
          rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    _ = α⁻¹ • ((α ^ L) • fderiv ℝ (fun x ↦ f x k) θ) := by rw [h1]
    _ = (α ^ ((L : ℤ) - 1)) • fderiv ℝ (fun x ↦ f x k) θ := by rw [smul_smul, ← hpow]

/-- Scaling of the Jacobian matrix of a positively `L`-homogeneous map (`main.tex` line 176):
$J(\alpha\theta) = \alpha^{L-1} J(\theta)$. -/
theorem jacobianMatrix_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) :
    jacobianMatrix f (α • θ) = (α ^ ((L : ℤ) - 1)) • jacobianMatrix f θ := by
  ext k i
  simp only [jacobianMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    fderiv_coord_smul_of_isHomogeneous hf_hom hα hf k, smul_apply]

/-- Scaling of the coordinate Hessian matrices of a positively `L`-homogeneous map
(`main.tex` line 185): $\nabla^2 f_k(\alpha\theta) = \alpha^{L-2} \nabla^2 f_k(\theta)$. -/
theorem hessianMatrix_coord_smul_of_isHomogeneous {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) (k : Fin K) :
    Optimization.hessianMatrix (fun x ↦ f x k) (α • θ) =
      (α ^ ((L : ℤ) - 2)) • Optimization.hessianMatrix (fun x ↦ f x k) θ := by
  have hev : ∀ᶠ x in 𝓝 θ, ∀ c : Fin K, DifferentiableAt ℝ (fun u ↦ f u c) x := by
    rw [Filter.eventually_all]
    intro c
    exact ((hf c).eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have heq : (fun x ↦ fderiv ℝ (fun u ↦ f u k) (α • x)) =ᶠ[𝓝 θ]
      fun x ↦ (α ^ ((L : ℤ) - 1)) • fderiv ℝ (fun u ↦ f u k) x :=
    hev.mono fun x hx ↦ fderiv_coord_smul_of_isHomogeneous hf_hom hα hx k
  have hf2_scaled : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ f u k)) (α • θ) :=
    (((contDiffAt_comp_smul_of_isHomogeneous hf_hom hα hf k).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hf2_orig : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ f u k)) θ :=
    (((hf k).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h1 : fderiv ℝ (fun x ↦ fderiv ℝ (fun u ↦ f u k) (α • x)) θ =
      α • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) (α • θ) := by
    have hc := hf2_scaled.hasFDerivAt.comp θ (hasFDerivAt_smul_space α θ)
    change fderiv ℝ ((fderiv ℝ fun u ↦ f u k) ∘ fun x ↦ α • x) θ = _
    rw [hc.fderiv]
    ext v w
    simp [smul_eq_mul]
  have h2 : fderiv ℝ (fun x ↦ (α ^ ((L : ℤ) - 1)) • fderiv ℝ (fun u ↦ f u k) x) θ =
      (α ^ ((L : ℤ) - 1)) • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) θ :=
    (hf2_orig.hasFDerivAt.const_smul (α ^ ((L : ℤ) - 1))).fderiv
  rw [heq.fderiv_eq, h2] at h1
  have hpow : α ^ ((L : ℤ) - 2) = α⁻¹ * α ^ ((L : ℤ) - 1) := by
    have hsub : ((L : ℤ) - 2) = ((L : ℤ) - 1) - 1 := by ring
    rw [hsub, zpow_sub₀ hα.ne', zpow_one, div_eq_inv_mul, mul_comm]
  have hfd2 : fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) (α • θ) =
      (α ^ ((L : ℤ) - 2)) • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) θ := by
    calc
      fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) (α • θ)
        = α⁻¹ • (α • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) (α • θ)) := by
            rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
      _ = α⁻¹ • ((α ^ ((L : ℤ) - 1)) • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) θ) := by rw [h1]
      _ = (α ^ ((L : ℤ) - 2)) • fderiv ℝ (fderiv ℝ (fun u ↦ f u k)) θ := by
            rw [smul_smul, ← hpow]
  ext i j
  simp only [Optimization.hessianMatrix_apply, hfd2, smul_apply, smul_eq_mul,
    Matrix.smul_apply]

/-- Scaled Gauss–Newton decomposition (Equation (5)): for an `L`-homogeneous model `f` at
scaled parameters `α • θ` (`α > 0`) and softmax temperature `T`,
$H' = \frac{\alpha^{2L-2}}{T^2} G_*(p') + \frac{\alpha^{L-2}}{T} H_*(p')$ where
$p' = \sigma_T(f(\alpha\theta))$ and $J = J(\theta)$. -/
theorem scaled_gaussNewton_decomp (hK : 0 < K) {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin K) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) (α • θ) =
      ((α ^ ((L : ℤ) - 1)) ^ 2 / T ^ 2) •
          gTermAt (softmaxTemp T (f (α • θ))) (jacobianMatrix f θ) +
        (α ^ ((L : ℤ) - 2) / T) •
          hTermAt (softmaxTemp T (f (α • θ))) y f θ := by
  have hf_scaled : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) (α • θ) :=
    contDiffAt_comp_smul_of_isHomogeneous hf_hom hα hf
  have hf_diff : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ := fun k ↦
    (hf k).differentiableAt (by norm_num)
  rw [gaussNewton_hessian_decomp hK T y hf_scaled,
    jacobianMatrix_smul_of_isHomogeneous hf_hom hα hf_diff,
    gTermAt_smul_right]
  have hH_scale : hTermAt (softmaxTemp T (f (α • θ))) y f (α • θ) =
      (α ^ ((L : ℤ) - 2)) • hTermAt (softmaxTemp T (f (α • θ))) y f θ := by
    ext i j
    simp only [hTermAt_apply, hessianMatrix_coord_smul_of_isHomogeneous hf_hom hα hf,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hH_scale, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [div_eq_mul_inv, inv_pow]
    ring
  · congr 1
    rw [div_eq_mul_inv, mul_comm]

/-- Natural-number exponent form of `scaled_gaussNewton_decomp` when `2 ≤ L`, matching
$\frac{\alpha^{2L-2}}{T^2} G_*(p') + \frac{\alpha^{L-2}}{T} H_*(p')$ directly with `ℕ` powers. -/
theorem scaled_gaussNewton_decomp_of_two_le (hK : 0 < K) {L : ℕ} (hL : 2 ≤ L)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin K) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) (α • θ) =
      ((α ^ (2 * L - 2)) / T ^ 2) •
          gTermAt (softmaxTemp T (f (α • θ))) (jacobianMatrix f θ) +
        ((α ^ (L - 2)) / T) •
          hTermAt (softmaxTemp T (f (α • θ))) y f θ := by
  rw [scaled_gaussNewton_decomp hK hf_hom hα T y hf]
  have h1 : (α ^ ((L : ℤ) - 1)) ^ 2 = α ^ (2 * L - 2) := by
    have hc1 : ((L : ℤ) - 1) = ((L - 1 : ℕ) : ℤ) := by omega
    rw [hc1, zpow_natCast, ← pow_mul, show (L - 1) * 2 = 2 * L - 2 by omega]
  have h2 : α ^ ((L : ℤ) - 2) = α ^ (L - 2) := by
    have hc2 : ((L : ℤ) - 2) = ((L - 2 : ℕ) : ℤ) := by omega
    rw [hc2, zpow_natCast]
  rw [h1, h2]

/-- Batch-averaged scaled Gauss–Newton decomposition (`main.tex` lines 185–187). -/
theorem scaled_gaussNewton_decomp_batch (hK : 0 < K) {N L : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)}
    (hf_hom : ∀ μ : Fin N, IsHomogeneous L (f μ))
    {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin N → Fin K)
    {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ μ : Fin N, ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f μ x k) θ) :
    Optimization.hessianMatrix
      (fun x ↦ (N : ℝ)⁻¹ * ∑ μ : Fin N, logitsCrossEntropy T (y μ) (f μ x)) (α • θ) =
      ((α ^ ((L : ℤ) - 1)) ^ 2 / T ^ 2) • ((N : ℝ)⁻¹ •
        ∑ μ : Fin N, gTermAt (softmaxTemp T (f μ (α • θ))) (jacobianMatrix (f μ) θ)) +
      (α ^ ((L : ℤ) - 2) / T) • ((N : ℝ)⁻¹ •
        ∑ μ : Fin N, hTermAt (softmaxTemp T (f μ (α • θ))) (y μ) (f μ) θ) := by
  have hf_scaled : ∀ μ : Fin N, ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f μ x k) (α • θ) :=
    fun μ ↦ contDiffAt_comp_smul_of_isHomogeneous (hf_hom μ) hα (hf μ)
  have hf_diff : ∀ μ : Fin N, ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f μ x k) θ :=
    fun μ k ↦ (hf μ k).differentiableAt (by norm_num)
  rw [gaussNewton_hessian_decomp_batch hK T y hf_scaled]
  have hG : (∑ μ : Fin N, gTermAt (softmaxTemp T (f μ (α • θ))) (jacobianMatrix (f μ) (α • θ))) =
      ((α ^ ((L : ℤ) - 1)) ^ 2) •
        ∑ μ : Fin N, gTermAt (softmaxTemp T (f μ (α • θ))) (jacobianMatrix (f μ) θ) := by
    simp_rw [fun μ ↦ jacobianMatrix_smul_of_isHomogeneous (hf_hom μ) hα (hf_diff μ),
      gTermAt_smul_right, ← Finset.smul_sum]
  have hH : (∑ μ : Fin N, hTermAt (softmaxTemp T (f μ (α • θ))) (y μ) (f μ) (α • θ)) =
      (α ^ ((L : ℤ) - 2)) •
        ∑ μ : Fin N, hTermAt (softmaxTemp T (f μ (α • θ))) (y μ) (f μ) θ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ext i j
    simp only [hTermAt_apply, hessianMatrix_coord_smul_of_isHomogeneous (hf_hom μ) hα (hf μ),
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hG, hH]
  conv_lhs =>
    arg 1
    rw [smul_comm (N : ℝ)⁻¹ ((α ^ ((L : ℤ) - 1)) ^ 2), smul_smul]
  conv_lhs =>
    arg 2
    rw [smul_comm (N : ℝ)⁻¹ (α ^ ((L : ℤ) - 2)), smul_smul]
  congr 1
  · congr 1
    rw [div_eq_mul_inv, inv_pow]
    ring
  · congr 1
    rw [div_eq_mul_inv, mul_comm]

end HomogeneityScaling

/-! ### 5. Temperature-Scaling Invariance (`T = α^L`), One-Hot Collapse, and Decay Scaling -/

section TemperatureInvarianceAndCollapse

variable {P K : ℕ}

private lemma opNorm_toEuclideanCLM_le_frobenius (A : Matrix (Fin P) (Fin P) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp i = ∑ j : Fin P, A i j * v.ofLp j := rfl
  rw [hrow]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)

/-- Softmax probability invariance under joint parameter scaling `θ ↦ α • θ` and temperature
scaling `T ↦ α ^ L * T` (`main.tex` line 176: $\sigma_{\alpha^L}(z') = \sigma(z)$). -/
theorem softmaxTemp_scaled_eq {L : ℕ} {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)}
    (hf_hom : IsHomogeneous L f) {α : ℝ} (hα : 0 < α) (T : ℝ)
    (θ : EuclideanSpace ℝ (Fin P)) :
    softmaxTemp ((α ^ L) * T) (f (α • θ)) = softmaxTemp T (f θ) := by
  rw [(isHomogeneous_iff L f).mp hf_hom hα θ]
  exact softmaxTemp_smul_eq (pow_ne_zero L hα.ne') (f θ)

/-- Loss gradient scaling $\nabla_{\theta'} \ell' = \alpha^{-1} \nabla_\theta \ell$ when
`T' = α ^ L * T` (`main.tex` line 176). -/
theorem fderiv_scaled_temp_eq {L : ℕ} {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)}
    (hf_hom : IsHomogeneous L f) {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin K)
    {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) :
    fderiv ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ) =
      α⁻¹ • fderiv ℝ (fun x ↦ logitsCrossEntropy T y (f x)) θ := by
  have hinv : (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f (α • x))) =
      fun x ↦ logitsCrossEntropy T y (f x) := by
    ext x
    rw [(isHomogeneous_iff L f).mp hf_hom hα x,
      logitsCrossEntropy_smul_eq (pow_ne_zero L hα.ne') y (f x)]
  have hdiff_scaled := differentiableAt_coord_smul_of_isHomogeneous hf_hom hα hf
  have hcomp_diff :
      DifferentiableAt ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ) := by
    by_cases hK : K = 0
    · subst hK
      have heq0 : (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) = fun _ ↦ -Real.log 0 := by
        ext x
        rw [logitsCrossEntropy_apply, softmaxTemp_apply]
        simp
      rw [heq0]
      exact differentiableAt_const _
    · exact (differentiableAt_logitsCrossEntropy_pi (Nat.pos_of_ne_zero hK)
        ((α ^ L) * T) y (f (α • θ))).comp (α • θ) (differentiableAt_pi_of_coords hdiff_scaled)
  have h1 : fderiv ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f (α • x))) θ =
      α • fderiv ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ) := by
    have hc := hcomp_diff.hasFDerivAt.comp θ (hasFDerivAt_smul_space α θ)
    change fderiv ℝ ((fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) ∘ fun x ↦ α • x) θ = _
    rw [hc.fderiv]
    ext v
    simp [smul_eq_mul]
  rw [hinv] at h1
  calc
    fderiv ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ)
      = α⁻¹ • (α • fderiv ℝ (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ)) := by
          rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    _ = α⁻¹ • fderiv ℝ (fun x ↦ logitsCrossEntropy T y (f x)) θ := by rw [h1]

/-- Hessian scaling $H' = \alpha^{-2} H$ under joint parameter scaling `θ ↦ α • θ` and temperature
scaling `T' = α ^ L * T` (`main.tex` line 189). -/
theorem hessianMatrix_scaled_temp_eq (hK : 0 < K) {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin K) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ) =
      (α ^ (-2 : ℤ)) • Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) θ := by
  rw [scaled_gaussNewton_decomp hK hf_hom hα ((α ^ L) * T) y hf,
    softmaxTemp_scaled_eq hf_hom hα T θ,
    gaussNewton_hessian_decomp hK T y hf,
    smul_add, smul_smul, smul_smul]
  have hαL : (α ^ L : ℝ) ≠ 0 := pow_ne_zero L hα.ne'
  have hc1 : (α ^ ((L : ℤ) - 1)) ^ 2 / ((α ^ L) * T) ^ 2 = (α ^ (-2 : ℤ)) * T⁻¹ ^ 2 := by
    rw [zpow_sub₀ hα.ne', zpow_natCast, zpow_one, _root_.zpow_neg, zpow_ofNat]
    field_simp [hα.ne', hαL]
  have hc2 : α ^ ((L : ℤ) - 2) / ((α ^ L) * T) = (α ^ (-2 : ℤ)) * T⁻¹ := by
    rw [zpow_sub₀ hα.ne', zpow_natCast, _root_.zpow_neg, zpow_ofNat]
    field_simp [hα.ne', hαL]
  rw [hc1, hc2]

/-- Positive curvature invariance (`main.tex` line 189):
$\mathrm{Tr}(H')/\|H'\|_F = \mathrm{Tr}(H)/\|H\|_F$ for `T' = α ^ L * T` at `α • θ`. -/
theorem positiveCurvature_scaled_temp_eq (hK : 0 < K) {L : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) (T : ℝ) (y : Fin K) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    positiveCurvature
      (Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy ((α ^ L) * T) y (f x)) (α • θ)) =
      positiveCurvature
        (Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) θ) := by
  rw [hessianMatrix_scaled_temp_eq hK hf_hom hα T y hf]
  exact positiveCurvature_smul_pos (zpow_pos hα (-2)) _

/-- One-hot collapse (`main.tex` line 209): if `p` collapses to a one-hot vector `Pi.single c 1`,
then `gTermAt p J = 0` identically. -/
@[simp]
theorem gTermAt_oneHot (c : Fin K) (J : Matrix (Fin K) (Fin P) ℝ) :
    gTermAt (Pi.single c (1 : ℝ)) J = 0 := by
  rw [gTermAt_def, simplexCenteredCov_oneHot, Matrix.mul_zero, Matrix.zero_mul]

/-- Small-$\alpha$ Frobenius norm bound for the scaled G-term at $T = 1$ (`main.tex` line 219):
for `2 ≤ L`, `‖gTermAt (softmaxTemp 1 (f (α • θ))) (jacobianMatrix f (α • θ))‖ ≤
α ^ (2 * L - 2) * (‖jacobianMatrix f θ‖ ^ 2 * ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖)`. -/
theorem gTermAt_scaled_norm_le {L : ℕ} (hL : 2 ≤ L)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {α : ℝ} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) :
    ‖gTermAt (softmaxTemp 1 (f (α • θ))) (jacobianMatrix f (α • θ))‖ ≤
      α ^ (2 * L - 2) * (‖jacobianMatrix f θ‖ ^ 2 *
        ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖) := by
  rw [jacobianMatrix_smul_of_isHomogeneous hf_hom hα hf, gTermAt_smul_right,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hpow : (α ^ ((L : ℤ) - 1)) ^ 2 = α ^ (2 * L - 2) := by
    have hc1 : ((L : ℤ) - 1) = ((L - 1 : ℕ) : ℤ) := by omega
    rw [hc1, zpow_natCast, ← pow_mul, show (L - 1) * 2 = 2 * L - 2 by omega]
  rw [hpow, gTermAt_def]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα.le _)
  calc
    ‖(jacobianMatrix f θ)ᵀ * simplexCenteredCov (softmaxTemp 1 (f (α • θ))) *
        jacobianMatrix f θ‖
      ≤ ‖(jacobianMatrix f θ)ᵀ * simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖ *
          ‖jacobianMatrix f θ‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖(jacobianMatrix f θ)ᵀ‖ * ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖) *
          ‖jacobianMatrix f θ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = ‖jacobianMatrix f θ‖ ^ 2 * ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖ := by
        rw [Matrix.frobenius_norm_transpose]
        ring

/-- Asymptotic $\mathcal{O}(\alpha^{2L-2})$ bound for the spectral norm of the scaled G-term at
$T = 1$ as $\alpha \to 0^+$ (`main.tex` line 219). -/
theorem gTermAt_scaled_isBigO {L : ℕ} (hL : 2 ≤ L)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, DifferentiableAt ℝ (fun x ↦ f x k) θ) :
    (fun α : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (gTermAt (softmaxTemp 1 (f (α • θ))) (jacobianMatrix f (α • θ)))‖)
      =O[𝓝[>] (0 : ℝ)] fun α : ℝ ↦ α ^ (2 * L - 2) := by
  let C : ℝ := ‖jacobianMatrix f θ‖ ^ 2 * (K : ℝ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hcov : ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖ ≤ (K : ℝ) := by
    rw [Matrix.frobenius_norm_def]
    simp_rw [Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
    have hsum : ∑ i : Fin K, ∑ j : Fin K,
        ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ))) i j‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hentry : ∀ i j : Fin K,
          ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ))) i j‖ ^ 2 ≤ 1 := by
        intro i j
        rw [Real.norm_eq_abs, sq_abs, simplexCenteredCov_apply]
        have hp_nn : 0 ≤ softmaxTemp 1 (f (α • θ)) i := softmaxTemp_nonneg _ _ _
        have hp_le : softmaxTemp 1 (f (α • θ)) i ≤ 1 := softmaxTemp_le_one _ _ _
        have hq_nn : 0 ≤ softmaxTemp 1 (f (α • θ)) j := softmaxTemp_nonneg _ _ _
        have hq_le : softmaxTemp 1 (f (α • θ)) j ≤ 1 := softmaxTemp_le_one _ _ _
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hd_nn : 0 ≤ softmaxTemp 1 (f (α • θ)) i -
              softmaxTemp 1 (f (α • θ)) i * softmaxTemp 1 (f (α • θ)) i := by nlinarith
          have hd_le : softmaxTemp 1 (f (α • θ)) i -
              softmaxTemp 1 (f (α • θ)) i * softmaxTemp 1 (f (α • θ)) i ≤ 1 := by nlinarith
          nlinarith
        · simp only [hij, ↓reduceIte, zero_sub, neg_sq]
          have hpq_nn : 0 ≤ softmaxTemp 1 (f (α • θ)) i * softmaxTemp 1 (f (α • θ)) j :=
            mul_nonneg hp_nn hq_nn
          have hpq_le : softmaxTemp 1 (f (α • θ)) i * softmaxTemp 1 (f (α • θ)) j ≤ 1 :=
            (mul_le_of_le_one_left hq_nn hp_le).trans hq_le
          nlinarith
      calc
        ∑ i : Fin K, ∑ j : Fin K,
            ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ))) i j‖ ^ 2
          ≤ ∑ _i : Fin K, ∑ _j : Fin K, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = (K : ℝ) ^ 2 := by simp [sq]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (Nat.cast_nonneg K))
  have h1 : ‖‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (gTermAt (softmaxTemp 1 (f (α • θ))) (jacobianMatrix f (α • θ)))‖‖ ≤
      ‖gTermAt (softmaxTemp 1 (f (α • θ))) (jacobianMatrix f (α • θ))‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact opNorm_toEuclideanCLM_le_frobenius _
  have h2 := gTermAt_scaled_norm_le hL hf_hom hα hf
  have h3 : α ^ (2 * L - 2) * (‖jacobianMatrix f θ‖ ^ 2 *
      ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖) ≤
      C * ‖α ^ (2 * L - 2)‖ := by
    rw [Real.norm_of_nonneg (pow_nonneg hα.le _)]
    have hmul : ‖jacobianMatrix f θ‖ ^ 2 *
        ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖ ≤ C :=
      mul_le_mul_of_nonneg_left hcov (sq_nonneg _)
    calc
      α ^ (2 * L - 2) * (‖jacobianMatrix f θ‖ ^ 2 *
          ‖simplexCenteredCov (softmaxTemp 1 (f (α • θ)))‖)
        ≤ α ^ (2 * L - 2) * C := mul_le_mul_of_nonneg_left hmul (pow_nonneg hα.le _)
      _ = C * α ^ (2 * L - 2) := mul_comm _ _
  exact h1.trans (h2.trans h3)

/-- Asymptotic $\mathcal{O}(\alpha^{L-2})$ bound for the spectral norm of the scaled H-term at
$T = 1$ as $\alpha \to 0^+$ (`main.tex` line 219). -/
theorem hTermAt_scaled_isBigO {L : ℕ} (hL : 2 ≤ L)
    {f : EuclideanSpace ℝ (Fin P) → (Fin K → ℝ)} (hf_hom : IsHomogeneous L f)
    (y : Fin K) {θ : EuclideanSpace ℝ (Fin P)}
    (hf : ∀ k : Fin K, ContDiffAt ℝ 2 (fun x ↦ f x k) θ) :
    (fun α : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hTermAt (softmaxTemp 1 (f (α • θ))) y f (α • θ))‖)
      =O[𝓝[>] (0 : ℝ)] fun α : ℝ ↦ α ^ (L - 2) := by
  let C : ℝ := ∑ k : Fin K, ‖Optimization.hessianMatrix (fun x ↦ f x k) θ‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hH_scale : hTermAt (softmaxTemp 1 (f (α • θ))) y f (α • θ) =
      (α ^ (L - 2)) • hTermAt (softmaxTemp 1 (f (α • θ))) y f θ := by
    have hc2 : ((L : ℤ) - 2) = ((L - 2 : ℕ) : ℤ) := by omega
    ext i j
    simp only [hTermAt_apply, hessianMatrix_coord_smul_of_isHomogeneous hf_hom hα hf,
      hc2, zpow_natCast, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hα.le _), hH_scale, map_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hα.le _)]
  have hle_frob : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (hTermAt (softmaxTemp 1 (f (α • θ))) y f θ)‖ ≤ C := by
    refine (opNorm_toEuclideanCLM_le_frobenius _).trans ?_
    rw [hTermAt_def]
    calc
      ‖∑ k : Fin K, (softmaxTemp 1 (f (α • θ)) k - if k = y then (1 : ℝ) else 0) •
          Optimization.hessianMatrix (fun x ↦ f x k) θ‖
        ≤ ∑ k : Fin K, ‖(softmaxTemp 1 (f (α • θ)) k - if k = y then (1 : ℝ) else 0) •
            Optimization.hessianMatrix (fun x ↦ f x k) θ‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin K, ‖Optimization.hessianMatrix (fun x ↦ f x k) θ‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hp_nn : 0 ≤ softmaxTemp 1 (f (α • θ)) k := softmaxTemp_nonneg _ _ _
          have hp_le : softmaxTemp 1 (f (α • θ)) k ≤ 1 := softmaxTemp_le_one _ _ _
          have habs : |softmaxTemp 1 (f (α • θ)) k - if k = y then (1 : ℝ) else 0| ≤ 1 := by
            by_cases hky : k = y
            · subst hky
              simp only [↓reduceIte]
              rw [abs_le]
              constructor <;> linarith
            · simp only [hky, ↓reduceIte, sub_zero]
              rw [abs_of_nonneg hp_nn]
              exact hp_le
          exact mul_le_of_le_one_left (norm_nonneg _) habs
  calc
    α ^ (L - 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hTermAt (softmaxTemp 1 (f (α • θ))) y f θ)‖
      ≤ α ^ (L - 2) * C := mul_le_mul_of_nonneg_left hle_frob (pow_nonneg hα.le _)
    _ = C * α ^ (L - 2) := mul_comm _ _

end TemperatureInvarianceAndCollapse

/-! ### 6. Non-Vacuity Witness on a 2-Homogeneous Quadratic Map -/

section Witness

private def quadWitness (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : ℝ :=
  if k = 0 then (x 0) ^ 2 else (x 1) ^ 2

private lemma quadWitness_contDiff (k : Fin 2) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadWitness x k) := by
  fin_cases k
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma quadWitness_isHomogeneous : IsHomogeneous 2 quadWitness := by
  rw [isHomogeneous_iff]
  intro α _ x
  ext k
  fin_cases k <;> simp [quadWitness, smul_eq_mul, mul_pow]

private lemma fderiv_quadWitness_coord (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ quadWitness u k) x =
      (2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) k := by
  fin_cases k
  · have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0) ^ 2)
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      simpa [pow_one, mul_comm] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
    exact hp.fderiv
  · have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1) ^ 2)
        ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      simpa [pow_one, mul_comm] using
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2
    exact hp.fderiv

private lemma fderiv2_quadWitness_coord (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ quadWitness u k)) x =
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) k) := by
  have heq : (fderiv ℝ fun u : EuclideanSpace ℝ (Fin 2) ↦ quadWitness u k) =
      fun u ↦ (2 * u k) • EuclideanSpace.proj (𝕜 := ℝ) k :=
    funext (fderiv_quadWitness_coord k)
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul (2 : ℝ)).smul_const
    (EuclideanSpace.proj (𝕜 := ℝ) k)).fderiv

/-- Non-vacuity witness: the `2`-homogeneous quadratic map $f(x) = (x_0^2, x_1^2)$ on
`EuclideanSpace ℝ (Fin 2)` satisfies $C^2$ regularity, $2$-homogeneity, the scaled
Gauss–Newton decomposition `scaled_gaussNewton_decomp`, and positive-curvature invariance
`positiveCurvature_scaled_temp_eq` at $\theta = (1, 0)$ with nonzero curvature. -/
theorem exists_homogeneous_quadratic_gaussNewton_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ))
      (θ : EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 2, ContDiff ℝ 2 (fun x ↦ f x k)) ∧
      IsHomogeneous 2 f ∧
      (∀ (α T : ℝ), 0 < α → ∀ y : Fin 2,
        Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy T y (f x)) (α • θ) =
          ((α ^ ((2 : ℤ) - 1)) ^ 2 / T ^ 2) •
              gTermAt (softmaxTemp T (f (α • θ))) (jacobianMatrix f θ) +
            (α ^ ((2 : ℤ) - 2) / T) •
              hTermAt (softmaxTemp T (f (α • θ))) y f θ) ∧
      (∀ (α : ℝ), 0 < α →
        positiveCurvature
          (Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy (α ^ 2) 0 (f x)) (α • θ)) =
          positiveCurvature
            (Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy 1 0 (f x)) θ)) ∧
      Optimization.hessianMatrix (fun x ↦ logitsCrossEntropy 1 0 (f x)) θ ≠ 0 := by
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨quadWitness, θ, quadWitness_contDiff, quadWitness_isHomogeneous, ?_, ?_, ?_⟩
  · intro α T hα y
    exact scaled_gaussNewton_decomp (by decide) quadWitness_isHomogeneous hα T y
      fun k ↦ (quadWitness_contDiff k).contDiffAt
  · intro α hα
    simpa [one_mul] using positiveCurvature_scaled_temp_eq (by decide)
      quadWitness_isHomogeneous hα 1 0 fun k ↦ (quadWitness_contDiff k).contDiffAt
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [gaussNewton_hessian_decomp (by decide) 1 0
      fun k ↦ (quadWitness_contDiff k).contDiffAt] at h00
    set p₀ : ℝ := softmaxTemp 1 (quadWitness θ) 0
    have hp₀_lt : p₀ < 1 := by
      rw [show p₀ = softmaxTemp 1 (quadWitness θ) 0 by rfl, softmaxTemp_apply, Fin.sum_univ_two]
      have hpos0 : 0 < Real.exp (quadWitness θ 0 / 1) := Real.exp_pos _
      have hpos1 : 0 < Real.exp (quadWitness θ 1 / 1) := Real.exp_pos _
      rw [div_lt_one (by linarith)]
      linarith
    have hp₀_gt_half : (1 : ℝ) / 2 < p₀ := by
      rw [show p₀ = softmaxTemp 1 (quadWitness θ) 0 by rfl, softmaxTemp_apply, Fin.sum_univ_two]
      have hθ0 : quadWitness θ 0 = 1 := by simp [quadWitness, θ]
      have hθ1 : quadWitness θ 1 = 0 := by simp [quadWitness, θ]
      rw [hθ0, hθ1, div_one, zero_div, Real.exp_zero]
      have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hproj_single : ∀ (a b : Fin 2),
        EuclideanSpace.proj (𝕜 := ℝ) a (EuclideanSpace.single b (1 : ℝ)) =
          if a = b then (1 : ℝ) else 0 := fun a b ↦ by
      change (Pi.single b (1 : ℝ) : Fin 2 → ℝ) a = _
      simp [Pi.single_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      gTermAt_apply, hTermAt_apply, jacobianMatrix_apply, Optimization.hessianMatrix_apply,
      simplexCenteredCov_apply, Fin.sum_univ_two, fderiv_quadWitness_coord,
      fderiv2_quadWitness_coord, smul_apply, ContinuousLinearMap.smulRight_apply,
      hproj_single] at h00
    have hθ0' : θ 0 = 1 := rfl
    have hθ1' : θ 1 = 0 := rfl
    change (1⁻¹ ^ 2 *
      ((2 * θ 0 * 1) * (p₀ - p₀ * p₀) * (2 * θ 0 * 1) +
       (2 * θ 0 * 1) * (0 - p₀ * softmaxTemp 1 (quadWitness θ) 1) * (2 * θ 1 * 0) +
       ((2 * θ 1 * 0) * (0 - softmaxTemp 1 (quadWitness θ) 1 * p₀) * (2 * θ 0 * 1) +
        (2 * θ 1 * 0) * (softmaxTemp 1 (quadWitness θ) 1 -
          softmaxTemp 1 (quadWitness θ) 1 * softmaxTemp 1 (quadWitness θ) 1) *
          (2 * θ 1 * 0))) +
      1⁻¹ * ((p₀ - 1) * (2 * 1 * 1) +
        (softmaxTemp 1 (quadWitness θ) 1 - 0) * (2 * 0 * 0))) = 0 at h00
    rw [hθ0', hθ1'] at h00
    nlinarith

end Witness

end Papers.arxiv_2402_03579
