module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Periodic Orbits, Variational Propagators, and Hyperbolic Projections

Deterministic variational propagators, monodromy defect operators, hyperbolic projection families,
adjoint covectors, and kernel/image decompositions along `1`-periodic orbits of autonomous ODEs in
$\mathbb{R}^n$ (Ahsan, Dankowicz, and Kuehn, `arXiv:2404.13429v1`, Section 2.1 through the first
half of Section 2.1.1) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.13429».PeriodicOrbit`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit`: `1`-periodic orbits of $\dot{x} = T f(x)$
  and hyperbolic periodic orbits with projection family `proj`, fundamental matrix `fundMat`,
  inverse `fundMatInv`, and defect operator `gammaOp`.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.inner_w_f_zero`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.range_proj_eq_ortho`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ker_proj_eq_span`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.existsUnique_leftNullvector_gammaOp`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ker_gammaOp_eq_span`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ker_gammaOp_sq_eq_span`: normalization, image
  and kernel of $Q(t)$, unique normalized left nullvector $\lambda(t)$, tangential right nullspace,
  and algebraic simplicity of eigenvalue $1$.

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.1–2.1.1 (lines 200–293 of `AhsanDankowiczKuehn.tex`):
  `\label{eq:determ}`, `\label{eq:varprobper}`, `\label{eq:Gamma(t)def}`, `\label{eq:Q(t)perdef}`,
  `\label{lem:normalizationper}`, `\label{lem:imageandkernelper}`, `\label{lem:leftnullvectorper}`,
  `\label{eq:G0Q0=G0}`.

-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section Helpers

variable {n : ℕ}

private noncomputable def toEuclideanCLE (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def transposeCLE (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv

private theorem coe_symm_toEuclideanCLE
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (toEuclideanCLE n).symm L = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L := by rfl

private theorem coe_transposeCLE (A : Matrix (Fin n) (Fin n) ℝ) :
    transposeCLE n A = Aᵀ := by rfl

/-- Extensionality of square real matrices via action through `Matrix.toEuclideanCLM`. -/
theorem eq_of_toEuclideanCLM {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x = Matrix.toEuclideanCLM (𝕜 := ℝ) B x) :
    A = B :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective (ContinuousLinearMap.ext h)

/-- Adjoint identity for `Matrix.toEuclideanCLM` with respect to the real inner product. -/
theorem inner_toEuclideanCLM_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Action of `Matrix.vecMulVec u.ofLp v.ofLp` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanCLM_vecMulVec (u v x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec u.ofLp v.ofLp) x = ⟪v, x⟫ • u := by
  have hinner : ⟪v, x⟫ = v.ofLp ⬝ᵥ x.ofLp := by
    simpa using Matrix.inner_toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) v x
  ext i
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hinner, mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

/-- Derivative of the matrix transpose along a real curve. -/
theorem hasDerivAt_transpose_mat {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t :=
  (transposeCLE n).hasFDerivAt.comp_hasDerivAt t hM

/-- Product rule for `Matrix.toEuclideanCLM (M s) (v s)` along a real curve. -/
theorem hasDerivAt_toEuclideanCLM_apply {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M s) (v s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M' (v t) + Matrix.toEuclideanCLM (𝕜 := ℝ) (M t) v') t :=
  ((toEuclideanCLE n).hasFDerivAt.comp_hasDerivAt t hM).clm_apply hv

end Helpers

/-! ### Part 1: Periodic Orbits & Variational Fundamental Matrix -/

/-- A non-stationary `1`-periodic orbit `γ` of `x' = T • f(x)` on `EuclideanSpace ℝ (Fin n)` with
`0 < T` and `C²` vector field `f`. -/
@[ext] structure PeriodicOrbit (n : ℕ) where
  /-- Autonomous vector field on $\mathbb{R}^n$. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Positive period $T > 0$. -/
  T : ℝ
  /-- Time-rescaled `1`-periodic trajectory $\gamma : \mathbb{R} \to \mathbb{R}^n$. -/
  γ : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Positivity $0 < T$. -/
  hT : 0 < T
  /-- `C²` regularity of $f$. -/
  hf : ContDiff ℝ 2 f
  /-- Unit periodicity $\gamma(t + 1) = \gamma(t)$. -/
  hγ_per : Function.Periodic γ 1
  /-- Differential equation $\dot{\gamma}(t) = T f(\gamma(t))$. -/
  hγ_ode : ∀ t, HasDerivAt γ (T • f (γ t)) t
  /-- Non-stationarity $f(\gamma(0)) \neq 0$. -/
  hf_ne : f (γ 0) ≠ 0

namespace PeriodicOrbit

variable {n : ℕ} (o : PeriodicOrbit n)

/-- `C¹` regularity of `o.γ`. -/
theorem contDiff_γ : ContDiff ℝ 1 o.γ := by
  have hcont : Continuous o.γ := continuous_iff_continuousAt.2 fun t ↦ (o.hγ_ode t).continuousAt
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (o.hγ_ode t).differentiableAt, ?_⟩
  rw [show deriv o.γ = fun t ↦ o.T • o.f (o.γ t) from funext fun t ↦ (o.hγ_ode t).deriv]
  exact (o.hf.continuous.comp hcont).const_smul o.T

/-- Jacobian matrix $\mathrm{D}f(\gamma(t))$ in the standard basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def jacobianMat (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ o.f (o.γ t))

/-- Explicit definition of `PeriodicOrbit.jacobianMat`. -/
theorem jacobianMat_def (t : ℝ) :
    o.jacobianMat t = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ o.f (o.γ t)) := by rfl

/-- Applying `Matrix.toEuclideanCLM` to `o.jacobianMat t` recovers `fderiv ℝ o.f (o.γ t)`. -/
@[simp] theorem toEuclideanCLM_jacobianMat (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.jacobianMat t) = fderiv ℝ o.f (o.γ t) := by
  rw [jacobianMat_def, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]

/-- Scaled variational coefficient matrix $A(t) = T\,\mathrm{D}f(\gamma(t))$. -/
noncomputable def varCoeff (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := o.T • o.jacobianMat t

/-- Explicit definition of `PeriodicOrbit.varCoeff`. -/
theorem varCoeff_def (t : ℝ) : o.varCoeff t = o.T • o.jacobianMat t := by rfl

/-- Applying `Matrix.toEuclideanCLM` to `o.varCoeff t` gives `o.T • fderiv ℝ o.f (o.γ t)`. -/
@[simp] theorem toEuclideanCLM_varCoeff (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) = o.T • fderiv ℝ o.f (o.γ t) := by
  rw [varCoeff_def, map_smul, toEuclideanCLM_jacobianMat]

/-- Unit periodicity of `o.varCoeff`. -/
theorem varCoeff_periodic : Function.Periodic o.varCoeff 1 := fun t ↦ by
  simp only [varCoeff_def, jacobianMat_def, o.hγ_per t]

/-- `C¹` regularity of `o.varCoeff`. -/
theorem contDiff_varCoeff : ContDiff ℝ 1 o.varCoeff := by
  have hj : ContDiff ℝ 1 o.jacobianMat := by
    rw [show o.jacobianMat = fun t ↦ (toEuclideanCLE n).symm (fderiv ℝ o.f (o.γ t)) from
      funext fun t ↦ (o.jacobianMat_def t).trans (coe_symm_toEuclideanCLE _).symm]
    exact (toEuclideanCLE n).symm.contDiff.comp
      ((o.hf.fderiv_right (m := 1) (by norm_num)).comp o.contDiff_γ)
  rw [show o.varCoeff = fun t ↦ o.T • o.jacobianMat t from funext o.varCoeff_def]
  exact hj.const_smul o.T

/-- Continuity of `o.varCoeff`. -/
theorem continuous_varCoeff : Continuous o.varCoeff := o.contDiff_varCoeff.continuous

/-- Fundamental matrix $X(t)$ solving $\dot{X}(t) = T\,\mathrm{D}f(\gamma(t)) X(t)$,
$X(0) = I_n$. -/
noncomputable def fundMat (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft o.varCoeff t

/-- Explicit definition of `PeriodicOrbit.fundMat`. -/
theorem fundMat_def (t : ℝ) : o.fundMat t = TauCeti.dysonSeriesLeft o.varCoeff t := by rfl

/-- Inverse fundamental matrix $X^{-1}(t)$. -/
noncomputable def fundMatInv (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeries (-o.varCoeff) t

/-- Explicit definition of `PeriodicOrbit.fundMatInv`. -/
theorem fundMatInv_def (t : ℝ) : o.fundMatInv t = TauCeti.dysonSeries (-o.varCoeff) t := by rfl

/-- Periodic monodromy defect operator $\Gamma(t) = X(t)(X(1) - I_n)X^{-1}(t)$. -/
noncomputable def gammaOp (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.fundMat t * (o.fundMat 1 - 1) * o.fundMatInv t

/-- Explicit definition of `PeriodicOrbit.gammaOp`. -/
theorem gammaOp_def (t : ℝ) :
    o.gammaOp t = o.fundMat t * (o.fundMat 1 - 1) * o.fundMatInv t := by rfl

/-- Initial condition $X(0) = I_n$. -/
@[simp] theorem fundMat_zero : o.fundMat 0 = 1 := by rw [fundMat_def, TauCeti.dysonSeriesLeft_zero]

/-- Initial condition $X^{-1}(0) = I_n$. -/
@[simp] theorem fundMatInv_zero : o.fundMatInv 0 = 1 := by
  rw [fundMatInv_def, TauCeti.dysonSeries_zero]

/-- Right-inverse identity $X(t) X^{-1}(t) = I_n$. -/
@[simp] theorem fundMat_mul_inv (t : ℝ) : o.fundMat t * o.fundMatInv t = 1 := by
  rw [fundMat_def, fundMatInv_def]
  exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg o.continuous_varCoeff t

/-- Left-inverse identity $X^{-1}(t) X(t) = I_n$. -/
@[simp] theorem inv_mul_fundMat (t : ℝ) : o.fundMatInv t * o.fundMat t = 1 := by
  rw [fundMatInv_def, fundMat_def]
  exact TauCeti.dysonSeries_neg_mul_dysonSeriesLeft o.continuous_varCoeff t

/-- At $t = 0$, $\Gamma(0) = X(1) - I_n$. -/
@[simp] theorem gammaOp_zero : o.gammaOp 0 = o.fundMat 1 - 1 := by simp [gammaOp_def]

/-- Variational differential equation $\dot{X}(t) = T\,\mathrm{D}f(\gamma(t)) X(t)$. -/
theorem hasDerivAt_fundMat (t : ℝ) : HasDerivAt o.fundMat (o.varCoeff t * o.fundMat t) t := by
  rw [show o.fundMat = TauCeti.dysonSeriesLeft o.varCoeff from funext o.fundMat_def]
  exact TauCeti.hasDerivAt_dysonSeriesLeft o.continuous_varCoeff t

/-- Inverse variational differential equation $\frac{\mathrm{d}}{\mathrm{d}t} X^{-1}(t) =
-X^{-1}(t)\,T\,\mathrm{D}f(\gamma(t))$. -/
theorem hasDerivAt_fundMatInv (t : ℝ) :
    HasDerivAt o.fundMatInv (-(o.fundMatInv t * o.varCoeff t)) t := by
  rw [show o.fundMatInv = TauCeti.dysonSeries (-o.varCoeff) from funext o.fundMatInv_def]
  exact (TauCeti.hasDerivAt_dysonSeries o.continuous_varCoeff.neg t).congr_deriv
    (by simp [Pi.neg_apply, mul_neg])

/-- `C²` regularity of `o.fundMat`. -/
theorem contDiff_fundMat : ContDiff ℝ 2 o.fundMat := by
  rw [show o.fundMat = TauCeti.dysonSeriesLeft o.varCoeff from funext o.fundMat_def]
  exact TauCeti.contDiff_dysonSeriesLeft (n := 1) o.contDiff_varCoeff

/-- `C²` regularity of `o.fundMatInv`. -/
theorem contDiff_fundMatInv : ContDiff ℝ 2 o.fundMatInv := by
  have hrep : ∀ t, o.fundMatInv t = (TauCeti.dysonSeriesLeft (fun s ↦ -(o.varCoeff s)ᵀ) t)ᵀ := by
    intro t
    have hp : Continuous (fun s ↦ -(o.varCoeff s)ᵀ) :=
      ((transposeCLE n).continuous.comp o.continuous_varCoeff).neg
    have hf : ∀ s, HasDerivAt (fun u ↦ (o.fundMatInv u)ᵀ)
        ((-(o.varCoeff s)ᵀ) * (o.fundMatInv s)ᵀ) s := fun s ↦
      (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv s)).congr_deriv
        (by rw [Matrix.transpose_neg, Matrix.transpose_mul, neg_mul])
    have h := TauCeti.eq_dysonSeriesLeft_mul hp hf t
    rw [fundMatInv_zero, Matrix.transpose_one, mul_one] at h
    exact Matrix.transpose_inj.mp h
  rw [show o.fundMatInv = fun t ↦
      transposeCLE n (TauCeti.dysonSeriesLeft (fun s ↦ -(o.varCoeff s)ᵀ) t) from
    funext fun t ↦ (hrep t).trans (coe_transposeCLE _).symm]
  have hp : ContDiff ℝ 1 (fun s ↦ -(transposeCLE n (o.varCoeff s))) :=
    ((transposeCLE n).contDiff.comp o.contDiff_varCoeff).neg
  rw [show (fun s ↦ -(o.varCoeff s)ᵀ) = fun s ↦ -(transposeCLE n (o.varCoeff s)) from
    funext fun s ↦ congrArg Neg.neg (coe_transposeCLE _).symm]
  exact (transposeCLE n).contDiff.comp (TauCeti.contDiff_dysonSeriesLeft (n := 1) hp)

/-- Floquet shift identity $X(t + 1) = X(t) X(1)$. -/
theorem fundMat_add_one (t : ℝ) : o.fundMat (t + 1) = o.fundMat t * o.fundMat 1 := by
  rw [fundMat_def, fundMat_def, fundMat_def]
  exact TauCeti.dysonSeriesLeft_add_of_periodic o.continuous_varCoeff o.varCoeff_periodic t

/-- Inverse Floquet shift identity $X^{-1}(t + 1) = X^{-1}(1) X^{-1}(t)$. -/
theorem fundMatInv_add_one (t : ℝ) : o.fundMatInv (t + 1) = o.fundMatInv 1 * o.fundMatInv t := by
  have h1 : (o.fundMatInv 1 * o.fundMatInv t) * o.fundMat (t + 1) = 1 := by
    rw [o.fundMat_add_one, mul_assoc, ← mul_assoc (o.fundMatInv t), o.inv_mul_fundMat, one_mul,
      o.inv_mul_fundMat]
  rw [← one_mul (o.fundMatInv (t + 1)), ← h1, mul_assoc, o.fundMat_mul_inv, mul_one]

/-- Iterated-period power law $X(k) = X(1)^k$ for all $k \in \mathbb{N}$. -/
theorem fundMat_natCast (k : ℕ) : o.fundMat k = o.fundMat 1 ^ k := by
  rw [fundMat_def, fundMat_def]
  simpa [mul_one] using
    TauCeti.dysonSeriesLeft_natCast_mul_of_periodic o.continuous_varCoeff o.varCoeff_periodic k

/-- Multi-period Floquet shift identity $X(t + k) = X(t) X(k)$ for $k \in \mathbb{N}$. -/
theorem fundMat_add_natCast (t : ℝ) (k : ℕ) :
    o.fundMat (t + k) = o.fundMat t * o.fundMat k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [o.fundMat_natCast (m + 1), pow_succ, ← o.fundMat_natCast m, Nat.cast_succ, ← add_assoc,
      o.fundMat_add_one, ih, mul_assoc]

/-- Multi-period inverse Floquet shift identity $X^{-1}(t + k) = X^{-1}(k) X^{-1}(t)$ for
$k \in \mathbb{N}$. -/
theorem fundMatInv_add_natCast (t : ℝ) (k : ℕ) :
    o.fundMatInv (t + k) = o.fundMatInv k * o.fundMatInv t := by
  have h1 : (o.fundMatInv k * o.fundMatInv t) * o.fundMat (t + k) = 1 := by
    rw [o.fundMat_add_natCast, mul_assoc, ← mul_assoc (o.fundMatInv t), o.inv_mul_fundMat, one_mul,
      o.inv_mul_fundMat]
  rw [← one_mul (o.fundMatInv (t + k)), ← h1, mul_assoc, o.fundMat_mul_inv, mul_one]

/-- Unit periodicity of `o.gammaOp`. -/
theorem gammaOp_periodic : Function.Periodic o.gammaOp 1 := fun t ↦ by
  rw [gammaOp_def, o.fundMat_add_one, o.fundMatInv_add_one, gammaOp_def]
  have hc : o.fundMat 1 * (o.fundMat 1 - 1) * o.fundMatInv 1 = o.fundMat 1 - 1 := by
    calc o.fundMat 1 * (o.fundMat 1 - 1) * o.fundMatInv 1
        = (o.fundMat 1 - 1) * (o.fundMat 1 * o.fundMatInv 1) := by noncomm_ring
      _ = o.fundMat 1 - 1 := by rw [o.fundMat_mul_inv, mul_one]
  calc (o.fundMat t * o.fundMat 1) * (o.fundMat 1 - 1) * (o.fundMatInv 1 * o.fundMatInv t)
      = o.fundMat t * (o.fundMat 1 * (o.fundMat 1 - 1) * o.fundMatInv 1) * o.fundMatInv t := by
        simp only [mul_assoc]
    _ = o.fundMat t * (o.fundMat 1 - 1) * o.fundMatInv t := by rw [hc]

/-- Intertwining identity $\Gamma(t) X(t) = X(t) \Gamma(0)$. -/
theorem gammaOp_mul_fundMat (t : ℝ) : o.gammaOp t * o.fundMat t = o.fundMat t * o.gammaOp 0 := by
  rw [gammaOp_def, gammaOp_zero, mul_assoc, o.inv_mul_fundMat, mul_one]

/-- Conservation law `toEuclideanCLM (o.fundMatInv t) (o.f (o.γ t)) = o.f (o.γ 0)`. -/
theorem toEuclideanCLM_fundMatInv_f (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv t) (o.f (o.γ t)) = o.f (o.γ 0) := by
  have hdf : ∀ s, HasDerivAt (fun u ↦ o.f (o.γ u))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff s) (o.f (o.γ s))) s := fun s ↦
    ((o.hf.differentiable (by norm_num) (o.γ s)).hasFDerivAt.comp_hasDerivAt s
      (o.hγ_ode s)).congr_deriv (by rw [toEuclideanCLM_varCoeff, smul_apply, map_smul])
  have hd : ∀ s, HasDerivAt
      (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv u) (o.f (o.γ u))) 0 s := fun s ↦
    (hasDerivAt_toEuclideanCLM_apply (o.hasDerivAt_fundMatInv s) (hdf s)).congr_deriv
      (by simp [map_neg, map_mul])
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- Matrix-vector conservation law $X^{-1}(t) f(\gamma(t)) = f(\gamma(0))$. -/
theorem fundMatInv_mulVec_f (t : ℝ) :
    o.fundMatInv t *ᵥ (o.f (o.γ t)).ofLp = (o.f (o.γ 0)).ofLp := by
  simpa only [← Matrix.ofLp_toEuclideanCLM] using
    congrArg WithLp.ofLp (o.toEuclideanCLM_fundMatInv_f t)

/-- Tangent propagation `toEuclideanCLM (o.fundMat t) (o.f (o.γ 0)) = o.f (o.γ t)`. -/
theorem toEuclideanCLM_fundMat_f (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat t) (o.f (o.γ 0)) = o.f (o.γ t) := by
  rw [← o.toEuclideanCLM_fundMatInv_f t, ← mul_apply_eq_comp, ← map_mul, o.fundMat_mul_inv,
    map_one, one_apply_eq_self]

/-- Matrix-vector tangent propagation $X(t) f(\gamma(0)) = f(\gamma(t))$. -/
theorem fundMat_mulVec_f (t : ℝ) :
    o.fundMat t *ᵥ (o.f (o.γ 0)).ofLp = (o.f (o.γ t)).ofLp := by
  simpa only [← Matrix.ofLp_toEuclideanCLM] using
    congrArg WithLp.ofLp (o.toEuclideanCLM_fundMat_f t)

/-- Fixed-vector property `toEuclideanCLM (o.fundMat 1) (o.f (o.γ 0)) = o.f (o.γ 0)`. -/
theorem toEuclideanCLM_monodromy_f :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1) (o.f (o.γ 0)) = o.f (o.γ 0) := by
  have h := o.toEuclideanCLM_fundMat_f 1
  rwa [show o.γ 1 = o.γ 0 by simpa using o.hγ_per 0] at h

/-- Matrix-vector fixed-point identity $X(1) f(\gamma(0)) = f(\gamma(0))$. -/
theorem monodromy_mulVec_f : o.fundMat 1 *ᵥ (o.f (o.γ 0)).ofLp = (o.f (o.γ 0)).ofLp := by
  simpa only [← Matrix.ofLp_toEuclideanCLM] using congrArg WithLp.ofLp o.toEuclideanCLM_monodromy_f

/-- Right-nullvector identity `toEuclideanCLM (o.gammaOp t) (o.f (o.γ t)) = 0`. -/
theorem toEuclideanCLM_gammaOp_f (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) (o.f (o.γ t)) = 0 := by
  rw [gammaOp_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    o.toEuclideanCLM_fundMatInv_f, map_sub, map_one, sub_apply, one_apply_eq_self,
    o.toEuclideanCLM_monodromy_f, sub_self, map_zero]

/-- Matrix-vector right-nullvector identity $\Gamma(t) f(\gamma(t)) = 0$. -/
@[simp] theorem gammaOp_mulVec_f (t : ℝ) : o.gammaOp t *ᵥ (o.f (o.γ t)).ofLp = 0 := by
  simpa only [← Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using
    congrArg WithLp.ofLp (o.toEuclideanCLM_gammaOp_f t)

end PeriodicOrbit

/-! ### Part 2: Hyperbolic Periodic Orbits & State-Space Projections -/

/-- A periodic orbit equipped with $w \in \mathbb{R}^n$ such that
$Q(0) = I_n - f(\gamma(0)) w^{\mathsf{T}}$ is idempotent, $Q(t) = X(t) Q(0) X^{-1}(t)$ is
`1`-periodic, and $\Gamma(0)$ restricts to a bijection on $\mathrm{Im}\,Q(0)$. -/
@[ext] structure HyperbolicPeriodicOrbit (n : ℕ) extends PeriodicOrbit n where
  /-- Initial left vector parameterizing $Q(0) = I_n - f(\gamma(0)) w^{\mathsf{T}}$. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Idempotence $Q(0)^2 = Q(0)$. -/
  proj0_idemp :
    (1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp) *
      (1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp) =
      1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp
  /-- Unit periodicity of $Q(t) = X(t) Q(0) X^{-1}(t)$. -/
  proj_periodic : Function.Periodic
    (fun t ↦ toPeriodicOrbit.fundMat t *
      (1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp) * toPeriodicOrbit.fundMatInv t) 1
  /-- Bijectivity of $\Gamma(0)$ on $\mathrm{Im}\,Q(0)$. -/
  gammaOp_bijOn_range : Set.BijOn
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (toPeriodicOrbit.gammaOp 0))
    (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp)).toLinearMap : Set (EuclideanSpace ℝ (Fin n)))
    (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (1 - Matrix.vecMulVec (f (γ 0)).ofLp w.ofLp)).toLinearMap : Set (EuclideanSpace ℝ (Fin n)))

namespace HyperbolicPeriodicOrbit

variable {n : ℕ} (o : HyperbolicPeriodicOrbit n)

/-- Initial projection matrix $Q(0) = I_n - f(\gamma(0)) w^{\mathsf{T}}$. -/
noncomputable def proj0 : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp

/-- Explicit definition of `HyperbolicPeriodicOrbit.proj0`. -/
theorem proj0_def : o.proj0 = 1 - Matrix.vecMulVec (o.f (o.γ 0)).ofLp o.w.ofLp := by rfl

/-- Time-dependent projection matrix $Q(t) = X(t) Q(0) X^{-1}(t)$. -/
noncomputable def proj (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.fundMat t * o.proj0 * o.fundMatInv t

/-- Explicit definition of `HyperbolicPeriodicOrbit.proj`. -/
theorem proj_def (t : ℝ) : o.proj t = o.fundMat t * o.proj0 * o.fundMatInv t := by rfl

/-- Evaluation $Q(0) = \mathrm{proj}_0$. -/
@[simp] theorem proj_zero : o.proj 0 = o.proj0 := by simp [proj_def]

/-- Idempotence $Q(0)^2 = Q(0)$. -/
@[simp] theorem proj0_mul_self : o.proj0 * o.proj0 = o.proj0 := o.proj0_def ▸ o.proj0_idemp

/-- Pointwise idempotence $Q(t)^2 = Q(t)$. -/
@[simp] theorem proj_idemp (t : ℝ) : o.proj t * o.proj t = o.proj t := by
  calc
    o.proj t * o.proj t
        = o.fundMat t * o.proj0 * (o.fundMatInv t * o.fundMat t) * o.proj0 * o.fundMatInv t := by
          simp only [proj_def, mul_assoc]
    _ = o.proj t := by
          rw [o.inv_mul_fundMat, mul_one, mul_assoc (o.fundMat t), o.proj0_mul_self, ← proj_def]

/-- Intertwining identity $X(t) Q(0) = Q(t) X(t)$. -/
theorem fundMat_mul_proj0 (t : ℝ) : o.fundMat t * o.proj0 = o.proj t * o.fundMat t := by
  rw [proj_def, mul_assoc, o.inv_mul_fundMat, mul_one]

/-- Inverse intertwining identity $X^{-1}(t) Q(t) = Q(0) X^{-1}(t)$. -/
theorem fundMatInv_mul_proj (t : ℝ) : o.fundMatInv t * o.proj t = o.proj0 * o.fundMatInv t := by
  rw [proj_def, ← mul_assoc, ← mul_assoc, o.inv_mul_fundMat, one_mul]

/-- Unit periodicity $Q(t + 1) = Q(t)$ of `o.proj`. -/
theorem isPeriodic_proj : Function.Periodic o.proj 1 := fun t ↦ by
  simpa only [proj_def, proj0_def] using o.proj_periodic t

/-- Evaluation $Q(k) = Q(0)$ at every natural-number period $k \in \mathbb{N}$. -/
@[simp] theorem proj_natCast (k : ℕ) : o.proj k = o.proj0 := by
  simpa using o.isPeriodic_proj.nat_mul_eq k

/-- `C¹` regularity of `o.proj`. -/
theorem contDiff_proj : ContDiff ℝ 1 o.proj := by
  rw [show o.proj = fun t ↦ o.fundMat t * o.proj0 * o.fundMatInv t from funext o.proj_def]
  exact ((o.contDiff_fundMat.mul contDiff_const).mul o.contDiff_fundMatInv).of_le (by norm_num)

/-- Bijectivity of $\Gamma(t)$ on $\mathrm{Im}\,Q(t)$ for every $t \in \mathbb{R}$. -/
theorem gammaOp_bijOn_range_proj (t : ℝ) :
    Set.BijOn (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n)))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n))) := by
  have hbij0 : Set.BijOn (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n)))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n))) := o.proj0_def ▸ o.gammaOp_bijOn_range
  set Xt := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat t)
  set Xti := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv t)
  have hX_left : Function.LeftInverse Xti Xt := fun v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, o.inv_mul_fundMat, map_one, one_apply_eq_self]
  have himg : (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap :
      Set (EuclideanSpace ℝ (Fin n))) =
      Xt '' (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n))) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0 (Xti x), ⟨_, rfl⟩,
        by simp [Xt, Xti, proj_def, map_mul]⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨Xt u, ?_⟩
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) (Xt u) = Xt _
      rw [proj_def, mul_assoc, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hX_left u]
      rfl
  have hΓt : ∀ v, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) (Xt v) =
      Xt (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0) v) := fun v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, o.gammaOp_mul_fundMat, map_mul, mul_apply_eq_comp]
  rw [himg]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hbij0.mapsTo hv, (hΓt v).symm⟩
  · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hEq
    rw [hΓt, hΓt] at hEq; rw [hbij0.injOn hv₁ hv₂ (hX_left.injective hEq)]
  · rintro _ ⟨w₀, hw₀, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hbij0.surjOn hw₀
    exact ⟨Xt v, ⟨v, hv, rfl⟩, hΓt v⟩

/-! ### Part 3: Normalization, Adjoint Nullvector, and Image/Kernel Structure -/

/-- Nonvanishing $w \neq 0$ of the projection covector. -/
theorem w_ne_zero : o.w ≠ 0 := by
  intro hw
  have hproj0 : o.proj0 = 1 := eq_of_toEuclideanCLM fun x ↦ by simp [proj0_def, hw]
  have hbij0 := o.gammaOp_bijOn_range_proj 0
  rw [o.proj_zero] at hbij0
  have hf_mem : o.f (o.γ 0) ∈
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n))) := ⟨o.f (o.γ 0), by simp [hproj0]⟩
  have hinj := hbij0.injOn hf_mem ⟨0, map_zero _⟩
  rw [o.toEuclideanCLM_gammaOp_f 0, map_zero] at hinj
  exact o.hf_ne (hinj rfl)

/-- Normalization identity $\langle w, f(\gamma(0))\rangle = 1$. -/
theorem inner_w_f_zero : ⟪o.w, o.f (o.γ 0)⟫ = 1 := by
  have hid := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M o.w) o.proj0_mul_self
  simp only [proj0_def, map_mul, map_sub, map_one, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, toEuclideanCLM_vecMulVec, inner_smul_right] at hid
  rw [← sub_smul, sub_eq_self] at hid
  rcases smul_eq_zero.mp hid with hscalar | hf0
  · have hmul : ⟪o.w, o.w⟫ * (1 - ⟪o.w, o.f (o.γ 0)⟫) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).elim (fun hww ↦ absurd (inner_self_eq_zero.mp hww) o.w_ne_zero)
      (fun hn ↦ by linarith)
  · exact absurd hf0 o.hf_ne

/-- Adjoint trajectory $\lambda(t) = X^{-1,\mathsf{T}}(t) w$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def adjointSol (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((o.fundMatInv t)ᵀ *ᵥ o.w.ofLp)

/-- Explicit definition of `HyperbolicPeriodicOrbit.adjointSol`. -/
theorem adjointSol_def (t : ℝ) :
    o.adjointSol t = WithLp.toLp 2 ((o.fundMatInv t)ᵀ *ᵥ o.w.ofLp) := by rfl

/-- Representation of `o.adjointSol t` via `Matrix.toEuclideanCLM`. -/
theorem adjointSol_eq_toEuclideanCLM (t : ℝ) :
    o.adjointSol t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv t)ᵀ o.w := by
  ext i; simp [adjointSol_def]

/-- Initial value $\lambda(0) = w$. -/
@[simp] theorem adjointSol_zero : o.adjointSol 0 = o.w := by
  rw [adjointSol_eq_toEuclideanCLM, o.fundMatInv_zero, Matrix.transpose_one, map_one,
    one_apply_eq_self]

/-- Time-invariant normalization $\langle \lambda(t), f(\gamma(t))\rangle = 1$. -/
@[simp] theorem inner_adjointSol_f (t : ℝ) : ⟪o.adjointSol t, o.f (o.γ t)⟫ = 1 := by
  rw [adjointSol_eq_toEuclideanCLM, inner_toEuclideanCLM_transpose,
    o.toEuclideanCLM_fundMatInv_f, o.inner_w_f_zero]

/-- Explicit outer-product formula $Q(t) = I_n - f(\gamma(t)) \lambda(t)^{\mathsf{T}}$. -/
theorem proj_eq_sub_outer (t : ℝ) :
    o.proj t = 1 - Matrix.vecMulVec (o.f (o.γ t)).ofLp (o.adjointSol t).ofLp := by
  refine eq_of_toEuclideanCLM fun x ↦ ?_
  rw [proj_def, proj0_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
    map_one, sub_apply, one_apply_eq_self, toEuclideanCLM_vecMulVec, map_sub, map_smul,
    o.toEuclideanCLM_fundMat_f, ← mul_apply_eq_comp, ← map_mul, o.fundMat_mul_inv, map_one,
    one_apply_eq_self, map_sub, map_one, sub_apply, one_apply_eq_self, toEuclideanCLM_vecMulVec,
    adjointSol_eq_toEuclideanCLM, inner_toEuclideanCLM_transpose]

/-- Action of `o.proj t` on `v : EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanCLM_proj_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) v = v - ⟪o.adjointSol t, v⟫ • o.f (o.γ t) := by
  rw [o.proj_eq_sub_outer t, map_sub, map_one, sub_apply, one_apply_eq_self,
    toEuclideanCLM_vecMulVec]

/-- Tangential annihilation $Q(t) f(\gamma(t)) = 0$. -/
theorem proj_apply_f (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) (o.f (o.γ t)) = 0 := by
  rw [o.toEuclideanCLM_proj_apply, o.inner_adjointSol_f, one_smul, sub_self]

/-- Matrix-vector tangential annihilation $Q(t) f(\gamma(t)) = 0$. -/
@[simp] theorem proj_mulVec_f (t : ℝ) : o.proj t *ᵥ (o.f (o.γ t)).ofLp = 0 := by
  simpa only [← Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using
    congrArg WithLp.ofLp (o.proj_apply_f t)

/-- Orthogonality $\langle \lambda(t), Q(t) v\rangle = 0$ for every $v \in \mathbb{R}^n$. -/
theorem inner_adjointSol_proj (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪o.adjointSol t, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) v⟫ = 0 := by
  rw [o.toEuclideanCLM_proj_apply, inner_sub_right, inner_smul_right, o.inner_adjointSol_f,
    mul_one, sub_self]

/-- Matrix-transpose annihilation $Q(t)^{\mathsf{T}} \lambda(t) = 0$. -/
@[simp] theorem proj_transpose_mulVec_adjointSol (t : ℝ) :
    (o.proj t)ᵀ *ᵥ (o.adjointSol t).ofLp = 0 := by
  suffices h : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)ᵀ (o.adjointSol t) = 0 by
    simpa only [← Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using congrArg WithLp.ofLp h
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  rw [inner_toEuclideanCLM_transpose, o.inner_adjointSol_proj]

/-- A vector $v$ is fixed by $Q(t)$ if and only if $\langle \lambda(t), v\rangle = 0$. -/
theorem toEuclideanCLM_proj_eq_self_iff (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) v = v ↔ ⟪o.adjointSol t, v⟫ = 0 :=
  ⟨fun hv ↦ hv ▸ o.inner_adjointSol_proj t v,
    fun hv ↦ by rw [o.toEuclideanCLM_proj_apply, hv, zero_smul, sub_zero]⟩

/-- Image characterization $\mathrm{Im}\,Q(t) = (\mathrm{span}\{\lambda(t)\})^{\perp}$. -/
theorem range_proj_eq_ortho (t : ℝ) :
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap =
      (Submodule.span ℝ {o.adjointSol t})ᗮ := by
  ext v; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ o.inner_adjointSol_proj t u,
    fun hv ↦ ⟨v, (o.toEuclideanCLM_proj_eq_self_iff t v).mpr hv⟩⟩

/-- Kernel characterization $\ker Q(t) = \mathrm{span}\{f(\gamma(t))\}$. -/
theorem ker_proj_eq_span (t : ℝ) :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ t)} := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) v = 0 at hv
    exact ⟨⟪o.adjointSol t, v⟫, (sub_eq_zero.mp (o.toEuclideanCLM_proj_apply t v ▸ hv)).symm⟩
  · rw [← hc]; change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) (c • o.f (o.γ t)) = 0
    rw [map_smul, o.proj_apply_f, smul_zero]

/-- Initial left fixed-point identity $X(1)^{\mathsf{T}} w = w$. -/
theorem monodromy_transpose_w :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ o.w = o.w := by
  have hper1 : o.proj 1 = o.proj0 := by simpa [proj_def, proj0_def] using o.proj_periodic 0
  have hcomm : o.fundMat 1 * o.proj0 = o.proj0 * o.fundMat 1 := hper1 ▸ o.fundMat_mul_proj0 1
  set d := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ o.w - o.w
  have hd : ⟪d, d⟫ • o.f (o.γ 0) = 0 := by
    have hx := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M d) hcomm
    simp only [proj0_def, map_mul, map_sub, map_one, mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, toEuclideanCLM_vecMulVec, map_smul, o.toEuclideanCLM_monodromy_f,
      ← inner_toEuclideanCLM_transpose] at hx
    have hsub : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ o.w, d⟫ • o.f (o.γ 0) -
        ⟪o.w, d⟫ • o.f (o.γ 0) = 0 := by
      have h1 := sub_eq_zero.mpr hx; abel_nf at h1 ⊢; exact h1
    rwa [← sub_smul, ← inner_sub_left] at hsub
  exact (smul_eq_zero.mp hd).elim (fun h0 ↦ sub_eq_zero.mp (inner_self_eq_zero.mp h0))
    (fun hf0 ↦ absurd hf0 o.hf_ne)

/-- Matrix-vector left fixed-point identity $X(1)^{\mathsf{T}} w = w$. -/
theorem monodromy_transpose_mulVec_w : (o.fundMat 1)ᵀ *ᵥ o.w.ofLp = o.w.ofLp := by
  simpa only [← Matrix.ofLp_toEuclideanCLM] using congrArg WithLp.ofLp o.monodromy_transpose_w

/-- Left-nullvector identity $\Gamma(t)^{\mathsf{T}} \lambda(t) = 0$. -/
theorem gammaOp_transpose_adjointSol (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)ᵀ (o.adjointSol t) = 0 := by
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)ᵀ o.w = 0 := by
    rw [o.gammaOp_zero, Matrix.transpose_sub, Matrix.transpose_one, map_sub, map_one, sub_apply,
      one_apply_eq_self, o.monodromy_transpose_w, sub_self]
  have ht : (o.gammaOp t)ᵀ = (o.fundMatInv t)ᵀ * (o.gammaOp 0)ᵀ * (o.fundMat t)ᵀ := by
    rw [PeriodicOrbit.gammaOp_def, PeriodicOrbit.gammaOp_zero, Matrix.transpose_mul,
      Matrix.transpose_mul, mul_assoc]
  have hXt : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat t)ᵀ (o.adjointSol t) = o.w := by
    rw [adjointSol_eq_toEuclideanCLM, ← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul,
      o.inv_mul_fundMat, Matrix.transpose_one, map_one, one_apply_eq_self]
  rw [ht, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hXt, h0, map_zero]

/-- Any left nullvector $v$ of $\Gamma(t)$ satisfies
$v = \langle v, f(\gamma(t))\rangle \lambda(t)$. -/
theorem eq_smul_adjointSol_of_gammaOp_transpose_eq_zero {t : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)ᵀ v = 0) :
    v = ⟪v, o.f (o.γ t)⟫ • o.adjointSol t := by
  have horth : ∀ z, ⟪v - ⟪v, o.f (o.γ t)⟫ • o.adjointSol t, z⟫ = 0 := fun z ↦ by
    obtain ⟨u, _, hu⟩ := (o.gammaOp_bijOn_range_proj t).surjOn ⟨z, rfl⟩
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) u =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) z at hu
    have hvQ : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) z⟫ = 0 := by
      rw [← hu, ← inner_toEuclideanCLM_transpose, hv, inner_zero_left]
    rw [o.toEuclideanCLM_proj_apply, inner_sub_right, inner_smul_right] at hvQ
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _))

/-- Existence and uniqueness of the normalized left nullvector $\lambda(t)$ of $\Gamma(t)$. -/
theorem existsUnique_leftNullvector_gammaOp (t : ℝ) :
    ∃! v : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)ᵀ v = 0 ∧ ⟪v, o.f (o.γ t)⟫ = 1 :=
  ⟨o.adjointSol t, ⟨o.gammaOp_transpose_adjointSol t, o.inner_adjointSol_f t⟩,
    fun _ ⟨hv0, hvn⟩ ↦ by rw [o.eq_smul_adjointSol_of_gammaOp_transpose_eq_zero hv0, hvn, one_smul]⟩

/-- Right-absorption identity $\Gamma(t) Q(t) = \Gamma(t)$. -/
theorem gammaOp_mul_proj (t : ℝ) : o.gammaOp t * o.proj t = o.gammaOp t :=
  eq_of_toEuclideanCLM fun x ↦ by
    rw [map_mul, mul_apply_eq_comp, o.toEuclideanCLM_proj_apply, map_sub, map_smul,
      o.toEuclideanCLM_gammaOp_f, smul_zero, sub_zero]

/-- Left-absorption identity $Q(t) \Gamma(t) = \Gamma(t)$. -/
theorem proj_mul_gammaOp (t : ℝ) : o.proj t * o.gammaOp t = o.gammaOp t :=
  eq_of_toEuclideanCLM fun x ↦ by
    rw [map_mul, mul_apply_eq_comp, o.toEuclideanCLM_proj_apply, ← inner_toEuclideanCLM_transpose,
      o.gammaOp_transpose_adjointSol, inner_zero_left, zero_smul, sub_zero]

/-- Right nullspace characterization $\ker \Gamma(t) = \mathrm{span}\{f(\gamma(t))\}$. -/
theorem ker_gammaOp_eq_span (t : ℝ) :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ t)} := by
  ext v; rw [LinearMap.mem_ker]; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) v = 0 at hv
    have hQv : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) v) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, o.gammaOp_mul_proj, hv, map_zero]
    rw [← o.ker_proj_eq_span t, LinearMap.mem_ker]
    exact (o.gammaOp_bijOn_range_proj t).injOn ⟨v, rfl⟩ ⟨0, map_zero _⟩ hQv
  · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t) (c • o.f (o.γ t)) = 0
    rw [map_smul, o.toEuclideanCLM_gammaOp_f, smul_zero]

/-- Tangential right nullspace characterization
$\ker \Gamma(t) = \mathrm{span}\{\dot{\gamma}(t)\}$. -/
theorem ker_gammaOp_eq_span_deriv (t : ℝ) :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp t)).toLinearMap =
      Submodule.span ℝ {deriv o.γ t} := by
  rw [o.ker_gammaOp_eq_span t, (o.hγ_ode t).deriv]
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 o.T o.hT.ne') _).symm

/-- Algebraic simplicity $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$. -/
theorem ker_gammaOp_sq_eq_span :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ 0)} := by
  ext v; rw [LinearMap.mem_ker]; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2) v = 0 at hv
    rw [sq, map_mul, mul_apply_eq_comp] at hv
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0) v ∈
        LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)).toLinearMap := hv
    rw [o.ker_gammaOp_eq_span 0, Submodule.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have h := congrArg (fun z ↦ ⟪o.adjointSol 0, z⟫) hc
      rwa [inner_smul_right, o.inner_adjointSol_f 0, mul_one, ← inner_toEuclideanCLM_transpose,
        o.gammaOp_transpose_adjointSol 0, inner_zero_left] at h
    rw [hc0, zero_smul] at hc
    exact o.ker_gammaOp_eq_span 0 ▸ (hc.symm :
      v ∈ LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)).toLinearMap)
  · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2) (c • o.f (o.γ 0)) = 0
    rw [sq, map_mul, mul_apply_eq_comp, map_smul, o.toEuclideanCLM_gammaOp_f 0, smul_zero, map_zero]

end HyperbolicPeriodicOrbit

end Papers.arxiv_2404_13429
