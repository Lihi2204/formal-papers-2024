module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_11604.HeckeBaxter
public import Papers.arxiv_2412_11604.UEAFactorization
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Matrix.Basis

/-!
# Matrix-Schwartz Realization of `𝔥𝔤𝔩_{ℓ+1}` and Theorem 4.2

This file formalizes the analytic matrix-Schwartz realization of `𝔥𝔤𝔩_n` (`n = ℓ + 1`),
the Gaussian spherical vector, the Dirac-delta Whittaker distribution, the integrated
`GL_n(ℝ) × GL_n(ℝ)` group action, generalized Whittaker matrix elements, and Theorem 4.2
of Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`).

## Main declarations

- `matrixEuclideanEquiv`, `matrixGaussian`: Frobenius-Euclidean equivalence on `Mat_n(ℝ)` and
  the Gaussian spherical vector `exp(-Tr(xᵀ x) / (2c)) ∈ 𝓢(Mat_n(ℝ), ℂ)`.
- `schwartzCoordMul`, `schwartzPDeriv`, `schwartzMatX`, `schwartzMatY`, `schwartzMatC`,
  `schwartzMatEL`, `schwartzMatER`, `schwartzHglRep`: differential-operator Lie-algebra
  representation of `𝔥𝔤𝔩_n` on `𝓢(Mat_n(ℝ), ℂ)`.
- `matrixGaussian_spherical_heis`, `matrixGaussian_spherical_soL`,
  `matrixGaussian_spherical_soR`: spherical vector equations for `matrixGaussian`.
- `matrixWhittakerDist`, `matrixWhittakerDist_X`, `matrixWhittakerDist_diag_e`:
  Whittaker tempered distribution `δ_I ∈ 𝓢'(Mat_n(ℝ), ℂ)` and its eigenrelations.
- `matrixActionCLE`, `matrixGroupAction`, `matrixGroupAction_one`, `matrixGroupAction_mul`,
  `matrixGroupAction_orth_gaussian`, `matrixWhittakerDist_diag_invariant`: integrated
  `GL_n(ℝ) × GL_n(ℝ)` representation on `𝓢(Mat_n(ℝ), ℂ)`.
- `hglMatrixElement`, `glOneDimRep`, `glOneDimSphericalFunc`, `hglOneDimMatrixElement`,
  `theorem_ubo12_heckeBaxter_eq_matrixElement`: generalized matrix element and proof that
  `Q_{iκ + 1/2, c}(g) = ⟨ψ, π_{κ,c}(1, g) φ⟩`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`), Section 4:
- Representation on `𝓢(Mat_{ℓ+1})`: `schwartzMatX`–`schwartzMatER`,
  `schwartzHglRep`.
- Spherical vector: `matrixGaussian`,
  `matrixGaussian_spherical_heis`, `matrixGaussian_spherical_soL`,
  `matrixGaussian_spherical_soR`.
- Whittaker vector: `matrixWhittakerDist`,
  `matrixWhittakerDist_X`, `matrixWhittakerDist_diag_e`,
  `matrixWhittakerDist_diag_invariant`.
- Generalized matrix element and Theorem 4.2: `hglMatrixElement`, `glOneDimRep`,
  `glOneDimSphericalFunc`, `hglOneDimMatrixElement`,
  `theorem_ubo12_heckeBaxter_eq_matrixElement`.
-/

public section

namespace Papers.arxiv_2412_11604

open Complex Matrix
open scoped ContDiff Matrix.Norms.Elementwise SchwartzMap

/-! ### 1. Matrix Schwartz space and Gaussian spherical vector -/

/-- Canonical Frobenius-Euclidean equivalence `Mat_n(ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def matrixEuclideanEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun p : Fin n × Fin n ↦ x p.1 p.2)
      invFun := fun v ↦ Matrix.of (fun i j ↦ v (i, j))
      left_inv := fun x ↦ by ext i j; rfl
      right_inv := fun v ↦ by ext p; rfl
      map_add' := fun x y ↦ by ext p; rfl
      map_smul' := fun r x ↦ by ext p; rfl }

@[simp]
theorem matrixEuclideanEquiv_apply (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    matrixEuclideanEquiv n x p = x p.1 p.2 := by
  rfl

/-- The squared Euclidean norm under `matrixEuclideanEquiv` equals the Frobenius trace
`Tr(xᵀ x)`. -/
theorem matrixEuclideanEquiv_norm_sq (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixEuclideanEquiv n x‖ ^ 2 = (xᵀ * x).trace := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [matrixEuclideanEquiv_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The Gaussian spherical vector `x ↦ exp(-Tr(xᵀ x) / (2c))` in `𝓢(Mat_n(ℝ), ℂ)` (`0 < c`). -/
noncomputable def matrixGaussian (n : ℕ) (c : ℝ) (hc : 0 < c) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matrixEuclideanEquiv n)
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n × Fin n))
      (b := ((1 / (2 * c) : ℝ) : ℂ)) (by simp [hc]))

theorem matrixGaussian_def (n : ℕ) (c : ℝ) (hc : 0 < c) :
    matrixGaussian n c hc =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matrixEuclideanEquiv n)
        (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n × Fin n))
          (b := ((1 / (2 * c) : ℝ) : ℂ)) (by simp [hc])) := by
  rfl

@[simp]
theorem matrixGaussian_apply (n : ℕ) (c : ℝ) (hc : 0 < c) (x : Matrix (Fin n) (Fin n) ℝ) :
    matrixGaussian n c hc x =
      Complex.exp (-(1 / (2 * (c : ℂ))) * ((xᵀ * x).trace : ℂ)) := by
  rw [matrixGaussian_def]
  change SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n × Fin n))
    (b := ((1 / (2 * c) : ℝ) : ℂ)) (by simp [hc]) (matrixEuclideanEquiv n x) = _
  rw [SchwartzMap.gaussian_apply]
  congr 1
  have hcast : ((‖matrixEuclideanEquiv n x‖ : ℂ) ^ 2) = (((xᵀ * x).trace : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, matrixEuclideanEquiv_norm_sq]
  rw [hcast]
  push_cast
  ring

/-! ### 2. Differential-operator realization of `𝔥𝔤𝔩_n` on `𝓢(Mat_n(ℝ), ℂ)` -/

private noncomputable def coordRealCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℝ) i)

private lemma coordRealCLM_apply (n : ℕ) (i j : Fin n) (x : Matrix (Fin n) (Fin n) ℝ) :
    coordRealCLM n i j x = x i j := by
  rfl

private noncomputable def coordCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coordRealCLM n i j)

private lemma coordCLM_apply (n : ℕ) (i j : Fin n) (x : Matrix (Fin n) (Fin n) ℝ) :
    coordCLM n i j x = (x i j : ℂ) := by
  rfl

private lemma coordCLM_hasTemperateGrowth (n : ℕ) (i j : Fin n) :
    Function.HasTemperateGrowth (fun x : Matrix (Fin n) (Fin n) ℝ ↦ (x i j : ℂ)) :=
  (coordCLM n i j).hasTemperateGrowth

/-- Multiplication by the matrix coordinate `x_{ij}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
noncomputable def schwartzCoordMul (n : ℕ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Matrix (Fin n) (Fin n) ℝ ↦ (x i j : ℂ))

theorem schwartzCoordMul_def (n : ℕ) (i j : Fin n) :
    schwartzCoordMul n i j =
      SchwartzMap.smulLeftCLM ℂ (fun x : Matrix (Fin n) (Fin n) ℝ ↦ (x i j : ℂ)) := by
  rfl

@[simp]
theorem schwartzCoordMul_apply (n : ℕ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzCoordMul n i j f x = (x i j : ℂ) * f x := by
  rw [schwartzCoordMul_def,
    SchwartzMap.smulLeftCLM_apply_apply (coordCLM_hasTemperateGrowth n i j)]
  rfl

/-- Partial derivative `∂ / ∂x_{ij}` on `𝓢(Mat_n(ℝ), ℂ)` along the matrix unit `E_{ij}`. -/
noncomputable def schwartzPDeriv (n : ℕ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) (Matrix.single i j (1 : ℝ))

theorem schwartzPDeriv_def (n : ℕ) (i j : Fin n) :
    schwartzPDeriv n i j =
      LineDeriv.lineDerivOpCLM ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)
        (Matrix.single i j (1 : ℝ)) := by
  rfl

@[simp]
theorem schwartzPDeriv_apply (n : ℕ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzPDeriv n i j f x = fderiv ℝ f x (Matrix.single i j (1 : ℝ)) := by
  rw [schwartzPDeriv_def, LineDeriv.lineDerivOpCLM_apply]
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv (Matrix.single i j (1 : ℝ)) f x

/-- Coordinate multiplication operators commute: `M_{ij} M_{kl} = M_{kl} M_{ij}`. -/
theorem schwartzCoordMul_comm (n : ℕ) (i j k l : Fin n) :
    (schwartzCoordMul n i j).comp (schwartzCoordMul n k l) =
      (schwartzCoordMul n k l).comp (schwartzCoordMul n i j) := by
  ext f x
  change schwartzCoordMul n i j (schwartzCoordMul n k l f) x =
    schwartzCoordMul n k l (schwartzCoordMul n i j f) x
  simp only [schwartzCoordMul_apply]
  ring

private lemma schwartz_lineDerivOp_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (f : 𝓢(E, ℂ)) (x : E) :
    LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w f) x =
      LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) w (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) v f) x := by
  simp only [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ (f : E → ℂ)) x := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (f : E → ℂ)) := (contDiff_succ_iff_fderiv.mp h2).2.2
    exact h1.differentiable (by simp) x
  have hstep : ∀ (a b : E),
      fderiv ℝ (LineDeriv.lineDerivOp b f : E → ℂ) x a =
      fderiv ℝ (fderiv ℝ (f : E → ℂ)) x a b := by
    intro a b
    have hfun : (LineDeriv.lineDerivOp b f : E → ℂ) =
        fun y ↦ ContinuousLinearMap.apply ℝ ℂ b (fderiv ℝ (f : E → ℂ) y) := by
      ext y; exact SchwartzMap.lineDerivOp_apply_eq_fderiv b f y
    rw [hfun]
    have hhd : HasFDerivAt
        (fun y ↦ ContinuousLinearMap.apply ℝ ℂ b (fderiv ℝ (f : E → ℂ) y))
        ((ContinuousLinearMap.apply ℝ ℂ b).comp (fderiv ℝ (fderiv ℝ (f : E → ℂ)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp x hdiff_df.hasFDerivAt
    rw [hhd.fderiv]
    rfl
  rw [hstep v w, hstep w v]
  exact (h2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

/-- Mixed partial derivatives commute on `𝓢(Mat_n(ℝ), ℂ)`: `∂_{ij} ∂_{kl} = ∂_{kl} ∂_{ij}`. -/
theorem schwartzPDeriv_comm (n : ℕ) (i j k l : Fin n) :
    (schwartzPDeriv n i j).comp (schwartzPDeriv n k l) =
      (schwartzPDeriv n k l).comp (schwartzPDeriv n i j) := by
  ext f x
  change schwartzPDeriv n i j (schwartzPDeriv n k l f) x =
    schwartzPDeriv n k l (schwartzPDeriv n i j f) x
  rw [schwartzPDeriv_def, schwartzPDeriv_def]
  exact schwartz_lineDerivOp_comm (Matrix.single i j (1 : ℝ)) (Matrix.single k l (1 : ℝ)) f x

/-- Canonical Weyl commutator `[∂_{ij}, M_{kl}] = δ_{ik} δ_{jl} · id` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzPDeriv_comp_coordMul (n : ℕ) (i j k l : Fin n) :
    (schwartzPDeriv n i j).comp (schwartzCoordMul n k l) -
        (schwartzCoordMul n k l).comp (schwartzPDeriv n i j) =
      (if i = k ∧ j = l then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
  ext f x
  change schwartzPDeriv n i j (schwartzCoordMul n k l f) x -
      schwartzCoordMul n k l (schwartzPDeriv n i j f) x =
    (if i = k ∧ j = l then (1 : ℂ) else 0) * f x
  simp only [schwartzPDeriv_apply, schwartzCoordMul_apply]
  have hfun : (schwartzCoordMul n k l f : Matrix (Fin n) (Fin n) ℝ → ℂ) =
      fun y ↦ coordCLM n k l y * f y := by
    ext y; exact schwartzCoordMul_apply n k l f y
  rw [hfun]
  have hhd : HasFDerivAt (fun y ↦ coordCLM n k l y * f y)
      ((coordCLM n k l x) • fderiv ℝ (f : Matrix (Fin n) (Fin n) ℝ → ℂ) x +
        (f x) • coordCLM n k l) x :=
    (coordCLM n k l).hasFDerivAt.mul (f.hasFDerivAt x)
  rw [hhd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordCLM_apply, Matrix.single, Matrix.of_apply]
  by_cases h : i = k ∧ j = l
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Position operator `π(X_{ij}) = i x_{ij}` on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex` eq. `(1101)`). -/
noncomputable def schwartzMatX (n : ℕ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  Complex.I • schwartzCoordMul n i j

/-- Momentum operator `π(Y_{ij}) = -c ∂/∂x_{ij}` on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex` eq. `(1102)`). -/
noncomputable def schwartzMatY (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  -(c : ℂ) • schwartzPDeriv n i j

/-- Central operator `π(C) = i c · id` on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex` eq. `(1103)`). -/
noncomputable def schwartzMatC (n : ℕ) (c : ℝ) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (Complex.I * (c : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)

/-- Left `𝔤𝔩_n` oscillator operator
`π(e^L_{ij}) = -∑_k x_{jk} ∂/∂x_{ik} - (n/2) δ_{ij}` (`main.tex` eq. `(1104)`–`(1106)`). -/
noncomputable def schwartzMatEL (n : ℕ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  -(∑ k : Fin n, (schwartzCoordMul n j k).comp (schwartzPDeriv n i k)) -
    (((n : ℂ) / 2) * (if i = j then 1 else 0)) •
      ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)

/-- Right `𝔤𝔩_n` oscillator operator
`π(e^R_{ij}) = ∑_k x_{ki} ∂/∂x_{kj} + (n/2) δ_{ij}` (`main.tex` eq. `(1108)`–`(1110)`). -/
noncomputable def schwartzMatER (n : ℕ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (∑ k : Fin n, (schwartzCoordMul n k i).comp (schwartzPDeriv n k j)) +
    (((n : ℂ) / 2) * (if i = j then 1 else 0)) •
      ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)

theorem schwartzMatX_def (n : ℕ) (i j : Fin n) :
    schwartzMatX n i j = Complex.I • schwartzCoordMul n i j := by rfl

theorem schwartzMatY_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatY n c i j = -(c : ℂ) • schwartzPDeriv n i j := by rfl

theorem schwartzMatC_def (n : ℕ) (c : ℝ) :
    schwartzMatC n c =
      (Complex.I * (c : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by rfl

theorem schwartzMatEL_def (n : ℕ) (i j : Fin n) :
    schwartzMatEL n i j =
      -(∑ k : Fin n, (schwartzCoordMul n j k).comp (schwartzPDeriv n i k)) -
        (((n : ℂ) / 2) * (if i = j then 1 else 0)) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by rfl

theorem schwartzMatER_def (n : ℕ) (i j : Fin n) :
    schwartzMatER n i j =
      (∑ k : Fin n, (schwartzCoordMul n k i).comp (schwartzPDeriv n k j)) +
        (((n : ℂ) / 2) * (if i = j then 1 else 0)) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by rfl

@[simp]
theorem schwartzMatX_apply (n : ℕ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatX n i j f x = Complex.I * (x i j : ℂ) * f x := by
  rw [schwartzMatX_def]
  change Complex.I * schwartzCoordMul n i j f x = _
  rw [schwartzCoordMul_apply]; ring

@[simp]
theorem schwartzMatY_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatY n c i j f x = -(c : ℂ) * fderiv ℝ f x (Matrix.single i j (1 : ℝ)) := by
  rw [schwartzMatY_def]
  change -(c : ℂ) * schwartzPDeriv n i j f x = _
  rw [schwartzPDeriv_apply]

@[simp]
theorem schwartzMatC_apply (n : ℕ) (c : ℝ)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatC n c f x = (Complex.I * (c : ℂ)) * f x := by
  rfl

@[simp]
theorem schwartzMatEL_apply (n : ℕ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatEL n i j f x =
      -(∑ k : Fin n, (x j k : ℂ) * fderiv ℝ f x (Matrix.single i k (1 : ℝ))) -
        (((n : ℂ) / 2) * (if i = j then 1 else 0)) * f x := by
  rw [schwartzMatEL_def]
  simp only [sub_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, schwartzCoordMul_apply,
    schwartzPDeriv_apply]

@[simp]
theorem schwartzMatER_apply (n : ℕ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatER n i j f x =
      (∑ k : Fin n, (x k i : ℂ) * fderiv ℝ f x (Matrix.single k j (1 : ℝ))) +
        (((n : ℂ) / 2) * (if i = j then 1 else 0)) * f x := by
  rw [schwartzMatER_def]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, schwartzCoordMul_apply,
    schwartzPDeriv_apply]

section CommutationRelations

private lemma clm_mul_eq_comp {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A B : E →L[ℂ] E) : A * B = A.comp B := by rfl

private lemma clm_comm_id_right {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A : E →L[ℂ] E) (z : ℂ) :
    A * (z • ContinuousLinearMap.id ℂ E) - (z • ContinuousLinearMap.id ℂ E) * A = 0 := by
  rw [mul_smul_comm, smul_mul_assoc]
  change z • (A.comp (ContinuousLinearMap.id ℂ E)) -
    z • ((ContinuousLinearMap.id ℂ E).comp A) = 0
  simp

private lemma clm_comm_shift {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A B : E →L[ℂ] E) (a b : ℂ) :
    (A + a • ContinuousLinearMap.id ℂ E) * (B + b • ContinuousLinearMap.id ℂ E) -
      (B + b • ContinuousLinearMap.id ℂ E) * (A + a • ContinuousLinearMap.id ℂ E) =
    A * B - B * A := by
  have h1 := clm_comm_id_right A b
  have h2 := clm_comm_id_right B a
  have h3 := clm_comm_id_right (a • ContinuousLinearMap.id ℂ E) b
  have h4 : (A + a • ContinuousLinearMap.id ℂ E) * (B + b • ContinuousLinearMap.id ℂ E) -
      (B + b • ContinuousLinearMap.id ℂ E) * (A + a • ContinuousLinearMap.id ℂ E) =
      (A * B - B * A) +
      (A * (b • ContinuousLinearMap.id ℂ E) - (b • ContinuousLinearMap.id ℂ E) * A) -
      (B * (a • ContinuousLinearMap.id ℂ E) - (a • ContinuousLinearMap.id ℂ E) * B) +
      ((a • ContinuousLinearMap.id ℂ E) * (b • ContinuousLinearMap.id ℂ E) -
        (b • ContinuousLinearMap.id ℂ E) * (a • ContinuousLinearMap.id ℂ E)) := by
    simp only [add_mul, mul_add]; abel
  rw [h4, h1, h2, h3, add_zero, sub_zero, add_zero]

private lemma clm_comm_shift_left {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A B : E →L[ℂ] E) (a : ℂ) :
    (A + a • ContinuousLinearMap.id ℂ E) * B - B * (A + a • ContinuousLinearMap.id ℂ E) =
    A * B - B * A := by
  simpa using clm_comm_shift A B a 0

private lemma clm_comm_neg_shift_left {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A B : E →L[ℂ] E) (a : ℂ) :
    (-A - a • ContinuousLinearMap.id ℂ E) * B - B * (-A - a • ContinuousLinearMap.id ℂ E) =
    -(A * B - B * A) := by
  have h := clm_comm_shift_left (-A) B (-a)
  simp only [neg_smul, ← sub_eq_add_neg, neg_mul, mul_neg] at h
  rw [h]; abel

private lemma clm_comm_coord_pderiv (n : ℕ) (i j k l : Fin n) :
    schwartzCoordMul n i j * schwartzPDeriv n k l -
        schwartzPDeriv n k l * schwartzCoordMul n i j =
      -(if k = i ∧ l = j then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
  have h : schwartzPDeriv n k l * schwartzCoordMul n i j -
      schwartzCoordMul n i j * schwartzPDeriv n k l =
      (if k = i ∧ l = j then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    schwartzPDeriv_comp_coordMul n k l i j
  calc
    schwartzCoordMul n i j * schwartzPDeriv n k l -
        schwartzPDeriv n k l * schwartzCoordMul n i j
        = -(schwartzPDeriv n k l * schwartzCoordMul n i j -
            schwartzCoordMul n i j * schwartzPDeriv n k l) := by abel
    _ = -(if k = i ∧ l = j then (1 : ℂ) else 0) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by rw [h, neg_smul]

private lemma clm_comm_MD_M (n : ℕ) (a b c d k l : Fin n) :
    (schwartzCoordMul n a b * schwartzPDeriv n c d) * schwartzCoordMul n k l -
        schwartzCoordMul n k l * (schwartzCoordMul n a b * schwartzPDeriv n c d) =
      (if c = k ∧ d = l then (1 : ℂ) else 0) • schwartzCoordMul n a b := by
  have hM : schwartzCoordMul n k l * schwartzCoordMul n a b =
      schwartzCoordMul n a b * schwartzCoordMul n k l := schwartzCoordMul_comm n k l a b
  have hDM : schwartzPDeriv n c d * schwartzCoordMul n k l -
      schwartzCoordMul n k l * schwartzPDeriv n c d =
      (if c = k ∧ d = l then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    schwartzPDeriv_comp_coordMul n c d k l
  calc
    (schwartzCoordMul n a b * schwartzPDeriv n c d) * schwartzCoordMul n k l -
        schwartzCoordMul n k l * (schwartzCoordMul n a b * schwartzPDeriv n c d)
        = schwartzCoordMul n a b * (schwartzPDeriv n c d * schwartzCoordMul n k l -
            schwartzCoordMul n k l * schwartzPDeriv n c d) := by
          rw [mul_assoc, ← mul_assoc (schwartzCoordMul n k l), hM, mul_assoc, mul_sub]
    _ = (if c = k ∧ d = l then (1 : ℂ) else 0) • schwartzCoordMul n a b := by
          rw [hDM, mul_smul_comm]; rfl

private lemma clm_comm_MD_D (n : ℕ) (a b c d k l : Fin n) :
    (schwartzCoordMul n a b * schwartzPDeriv n c d) * schwartzPDeriv n k l -
        schwartzPDeriv n k l * (schwartzCoordMul n a b * schwartzPDeriv n c d) =
      -(if k = a ∧ l = b then (1 : ℂ) else 0) • schwartzPDeriv n c d := by
  have hD : schwartzPDeriv n c d * schwartzPDeriv n k l =
      schwartzPDeriv n k l * schwartzPDeriv n c d := schwartzPDeriv_comm n c d k l
  calc
    (schwartzCoordMul n a b * schwartzPDeriv n c d) * schwartzPDeriv n k l -
        schwartzPDeriv n k l * (schwartzCoordMul n a b * schwartzPDeriv n c d)
        = (schwartzCoordMul n a b * schwartzPDeriv n k l -
            schwartzPDeriv n k l * schwartzCoordMul n a b) * schwartzPDeriv n c d := by
          rw [mul_assoc, hD, ← mul_assoc, ← mul_assoc, sub_mul]
    _ = -(if k = a ∧ l = b then (1 : ℂ) else 0) • schwartzPDeriv n c d := by
          rw [clm_comm_coord_pderiv, smul_mul_assoc]; rfl

private lemma clm_comm_MD_MD (n : ℕ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n) :
    (schwartzCoordMul n a₁ b₁ * schwartzPDeriv n c₁ d₁) *
        (schwartzCoordMul n a₂ b₂ * schwartzPDeriv n c₂ d₂) -
      (schwartzCoordMul n a₂ b₂ * schwartzPDeriv n c₂ d₂) *
        (schwartzCoordMul n a₁ b₁ * schwartzPDeriv n c₁ d₁) =
      (if c₁ = a₂ ∧ d₁ = b₂ then (1 : ℂ) else 0) •
          (schwartzCoordMul n a₁ b₁ * schwartzPDeriv n c₂ d₂) -
        (if c₂ = a₁ ∧ d₂ = b₁ then (1 : ℂ) else 0) •
          (schwartzCoordMul n a₂ b₂ * schwartzPDeriv n c₁ d₁) := by
  set M₁ := schwartzCoordMul n a₁ b₁
  set D₁ := schwartzPDeriv n c₁ d₁
  set M₂ := schwartzCoordMul n a₂ b₂
  set D₂ := schwartzPDeriv n c₂ d₂
  calc
    (M₁ * D₁) * (M₂ * D₂) - (M₂ * D₂) * (M₁ * D₁)
        = ((M₁ * D₁) * M₂ - M₂ * (M₁ * D₁)) * D₂ +
          M₂ * ((M₁ * D₁) * D₂ - D₂ * (M₁ * D₁)) := by
            simp only [sub_mul, mul_sub, mul_assoc]; abel
    _ = ((if c₁ = a₂ ∧ d₁ = b₂ then (1 : ℂ) else 0) • M₁) * D₂ +
          M₂ * (-(if c₂ = a₁ ∧ d₂ = b₁ then (1 : ℂ) else 0) • D₁) := by
            rw [clm_comm_MD_M, clm_comm_MD_D]
    _ = (if c₁ = a₂ ∧ d₁ = b₂ then (1 : ℂ) else 0) • (M₁ * D₂) -
          (if c₂ = a₁ ∧ d₂ = b₁ then (1 : ℂ) else 0) • (M₂ * D₁) := by
            rw [smul_mul_assoc, mul_smul_comm, neg_smul, sub_eq_add_neg]

/-- `[X_{ij}, X_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_X_X (n : ℕ) (i j k l : Fin n) :
    (schwartzMatX n i j).comp (schwartzMatX n k l) -
        (schwartzMatX n k l).comp (schwartzMatX n i j) = 0 := by
  simp only [schwartzMatX_def, ← clm_mul_eq_comp, smul_mul_assoc, mul_smul_comm]
  rw [clm_mul_eq_comp, schwartzCoordMul_comm n i j k l, ← clm_mul_eq_comp, sub_self]

/-- `[Y_{ij}, Y_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_Y_Y (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatY n c i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatY n c i j) = 0 := by
  simp only [schwartzMatY_def, ← clm_mul_eq_comp, smul_mul_assoc, mul_smul_comm]
  rw [clm_mul_eq_comp, schwartzPDeriv_comm n i j k l, ← clm_mul_eq_comp, sub_self]

/-- `[X_{ij}, Y_{kl}] = δ_{ik} δ_{jl} C` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_X_Y (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatX n i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatX n i j) =
      (if i = k ∧ j = l then (1 : ℂ) else 0) • schwartzMatC n c := by
  simp only [schwartzMatX_def, schwartzMatY_def, schwartzMatC_def, ← clm_mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (-(c : ℂ)) Complex.I, ← smul_sub, clm_comm_coord_pderiv, smul_smul]
  congr 1
  by_cases hij : i = k ∧ j = l <;> simp [hij, eq_comm]

/-- `[e^L_{ij}, X_{kl}] = -δ_{ik} X_{jl}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_EL_X (n : ℕ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatX n k l) -
        (schwartzMatX n k l).comp (schwartzMatEL n i j) =
      -(if i = k then (1 : ℂ) else 0) • schwartzMatX n j l := by
  simp only [schwartzMatEL_def, schwartzMatX_def, ← clm_mul_eq_comp]
  rw [clm_comm_neg_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_MD_M]
  rw [Finset.sum_eq_single l]
  · rw [smul_smul, smul_smul, ← neg_smul]
    congr 1; by_cases hik : i = k <;> simp [hik]
  · intro r _ hrl; have : ¬(i = k ∧ r = l) := fun h ↦ hrl h.2; simp [this]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- `[e^L_{ij}, Y_{kl}] = δ_{jk} Y_{il}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_EL_Y (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatEL n i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatY n c i l := by
  simp only [schwartzMatEL_def, schwartzMatY_def, ← clm_mul_eq_comp]
  rw [clm_comm_neg_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_MD_D]
  rw [Finset.sum_eq_single l]
  · rw [smul_smul, smul_smul, ← neg_smul]
    congr 1; by_cases hjk : j = k <;> simp [hjk, eq_comm]
  · intro r _ hrl; have : ¬(k = j ∧ l = r) := fun h ↦ hrl h.2.symm; simp [this]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- `[e^R_{ij}, X_{kl}] = δ_{jl} X_{ki}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_ER_X (n : ℕ) (i j k l : Fin n) :
    (schwartzMatER n i j).comp (schwartzMatX n k l) -
        (schwartzMatX n k l).comp (schwartzMatER n i j) =
      (if j = l then (1 : ℂ) else 0) • schwartzMatX n k i := by
  simp only [schwartzMatER_def, schwartzMatX_def, ← clm_mul_eq_comp]
  rw [clm_comm_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_MD_M]
  rw [Finset.sum_eq_single k]
  · rw [smul_smul, smul_smul]; congr 1; by_cases hjl : j = l <;> simp [hjl]
  · intro r _ hrk; have : ¬(r = k ∧ j = l) := fun h ↦ hrk h.1; simp [this]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- `[e^R_{ij}, Y_{kl}] = -δ_{il} Y_{kj}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_ER_Y (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatER n i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatER n i j) =
      -(if i = l then (1 : ℂ) else 0) • schwartzMatY n c k j := by
  simp only [schwartzMatER_def, schwartzMatY_def, ← clm_mul_eq_comp]
  rw [clm_comm_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_MD_D]
  rw [Finset.sum_eq_single k]
  · rw [smul_smul, smul_smul]; congr 1; by_cases hil : i = l <;> simp [hil, eq_comm]
  · intro r _ hrk; have : ¬(k = r ∧ l = i) := fun h ↦ hrk h.1.symm; simp [this]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma clm_comm_sum_sum {R : Type*} [Ring R] {ι : Type*} [Fintype ι] (A B : ι → R) :
    (∑ r : ι, A r) * (∑ s : ι, B s) - (∑ s : ι, B s) * (∑ r : ι, A r) =
      ∑ r : ι, ∑ s : ι, (A r * B s - B s * A r) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun s r ↦ B s * A r)]
  simp_rw [← Finset.sum_sub_distrib]

/-- `[e^L_{ij}, e^L_{kl}] = δ_{jk} e^L_{il} - δ_{il} e^L_{kj}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_EL_EL (n : ℕ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatEL n k l) -
        (schwartzMatEL n k l).comp (schwartzMatEL n i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatEL n i l -
        (if l = i then (1 : ℂ) else 0) • schwartzMatEL n k j := by
  simp only [schwartzMatEL_def, ← clm_mul_eq_comp]
  set L : Fin n → Fin n → 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ]
      𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    fun a b ↦ ∑ r : Fin n, schwartzCoordMul n b r * schwartzPDeriv n a r
  have hshift :
      (-L i j - (((n : ℂ) / 2) * (if i = j then 1 else 0)) • ContinuousLinearMap.id ℂ _) *
        (-L k l - (((n : ℂ) / 2) * (if k = l then 1 else 0)) • ContinuousLinearMap.id ℂ _) -
      (-L k l - (((n : ℂ) / 2) * (if k = l then 1 else 0)) • ContinuousLinearMap.id ℂ _) *
        (-L i j - (((n : ℂ) / 2) * (if i = j then 1 else 0)) • ContinuousLinearMap.id ℂ _) =
      L i j * L k l - L k l * L i j := by
    have h := clm_comm_shift (-L i j) (-L k l)
      (-(((n : ℂ) / 2) * (if i = j then 1 else 0)))
      (-(((n : ℂ) / 2) * (if k = l then 1 else 0)))
    simp only [neg_smul, ← sub_eq_add_neg, neg_mul_neg] at h
    exact h
  rw [hshift]
  have hLL : L i j * L k l - L k l * L i j =
      (if l = i then (1 : ℂ) else 0) • L k j - (if j = k then (1 : ℂ) else 0) • L i l := by
    dsimp only [L]
    rw [clm_comm_sum_sum]
    have hinner : ∀ r : Fin n,
        ∑ s : Fin n,
          ((schwartzCoordMul n j r * schwartzPDeriv n i r) *
              (schwartzCoordMul n l s * schwartzPDeriv n k s) -
            (schwartzCoordMul n l s * schwartzPDeriv n k s) *
              (schwartzCoordMul n j r * schwartzPDeriv n i r)) =
          (if l = i then (1 : ℂ) else 0) • (schwartzCoordMul n j r * schwartzPDeriv n k r) -
            (if j = k then (1 : ℂ) else 0) • (schwartzCoordMul n l r * schwartzPDeriv n i r) := by
      intro r
      simp_rw [clm_comm_MD_MD]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_single r, Finset.sum_eq_single r]
      · by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm]
      · intro s _ hsr; have : ¬(k = j ∧ s = r) := fun h ↦ hsr h.2; simp [this]
      · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro s _ hsr; have : ¬(i = l ∧ r = s) := fun h ↦ hsr h.2.symm; simp [this]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [hLL]
  have hscalar :
      ((if j = k then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if i = l then 1 else 0))) -
      ((if l = i then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if k = j then 1 else 0))) = 0 := by
    by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]
  simp only [smul_sub, smul_neg, smul_smul]
  have hid :
      ((if j = k then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if i = l then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) -
      ((if l = i then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if k = j then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) = 0 := by
    rw [← sub_smul, hscalar, zero_smul]
  rw [← sub_zero ((if l = i then (1 : ℂ) else 0) • L k j - (if j = k then (1 : ℂ) else 0) • L i l),
    ← hid]
  abel

/-- `[e^R_{ij}, e^R_{kl}] = δ_{jk} e^R_{il} - δ_{il} e^R_{kj}` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_ER_ER (n : ℕ) (i j k l : Fin n) :
    (schwartzMatER n i j).comp (schwartzMatER n k l) -
        (schwartzMatER n k l).comp (schwartzMatER n i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatER n i l -
        (if l = i then (1 : ℂ) else 0) • schwartzMatER n k j := by
  simp only [schwartzMatER_def, ← clm_mul_eq_comp]
  set R : Fin n → Fin n → 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ]
      𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    fun a b ↦ ∑ r : Fin n, schwartzCoordMul n r a * schwartzPDeriv n r b
  rw [clm_comm_shift (R i j) (R k l)]
  have hRR : R i j * R k l - R k l * R i j =
      (if j = k then (1 : ℂ) else 0) • R i l - (if l = i then (1 : ℂ) else 0) • R k j := by
    dsimp only [R]
    rw [clm_comm_sum_sum]
    have hinner : ∀ r : Fin n,
        ∑ s : Fin n,
          ((schwartzCoordMul n r i * schwartzPDeriv n r j) *
              (schwartzCoordMul n s k * schwartzPDeriv n s l) -
            (schwartzCoordMul n s k * schwartzPDeriv n s l) *
              (schwartzCoordMul n r i * schwartzPDeriv n r j)) =
          (if j = k then (1 : ℂ) else 0) • (schwartzCoordMul n r i * schwartzPDeriv n r l) -
            (if l = i then (1 : ℂ) else 0) • (schwartzCoordMul n r k * schwartzPDeriv n r j) := by
      intro r
      simp_rw [clm_comm_MD_MD]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_single r, Finset.sum_eq_single r]
      · by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
      · intro s _ hsr; have : ¬(s = r ∧ l = i) := fun h ↦ hsr h.1; simp [this]
      · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro s _ hsr; have : ¬(r = s ∧ j = k) := fun h ↦ hsr h.1.symm; simp [this]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [hRR]
  have hscalar :
      ((if j = k then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if i = l then 1 else 0))) -
      ((if l = i then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if k = j then 1 else 0))) = 0 := by
    by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]
  simp only [smul_add, smul_smul]
  have hid :
      ((if j = k then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if i = l then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) -
      ((if l = i then (1 : ℂ) else 0) * (((n : ℂ) / 2) * (if k = j then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) = 0 := by
    rw [← sub_smul, hscalar, zero_smul]
  rw [← add_zero ((if j = k then (1 : ℂ) else 0) • R i l - (if l = i then (1 : ℂ) else 0) • R k j),
    ← hid]
  abel

/-- `[e^L_{ij}, e^R_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_EL_ER (n : ℕ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatER n k l) -
        (schwartzMatER n k l).comp (schwartzMatEL n i j) = 0 := by
  simp only [schwartzMatEL_def, schwartzMatER_def, ← clm_mul_eq_comp]
  set L := ∑ r : Fin n, schwartzCoordMul n j r * schwartzPDeriv n i r
  set R := ∑ s : Fin n, schwartzCoordMul n s k * schwartzPDeriv n s l
  have hshift :
      (-L - (((n : ℂ) / 2) * (if i = j then 1 else 0)) • ContinuousLinearMap.id ℂ _) *
        (R + (((n : ℂ) / 2) * (if k = l then 1 else 0)) • ContinuousLinearMap.id ℂ _) -
      (R + (((n : ℂ) / 2) * (if k = l then 1 else 0)) • ContinuousLinearMap.id ℂ _) *
        (-L - (((n : ℂ) / 2) * (if i = j then 1 else 0)) • ContinuousLinearMap.id ℂ _) =
      -(L * R - R * L) := by
    have h := clm_comm_shift (-L) R
      (-(((n : ℂ) / 2) * (if i = j then 1 else 0)))
      (((n : ℂ) / 2) * (if k = l then 1 else 0))
    simp only [neg_smul, ← sub_eq_add_neg, neg_mul, mul_neg] at h
    rw [h]; abel
  rw [hshift]
  have hLR : L * R - R * L = 0 := by
    dsimp only [L, R]
    rw [clm_comm_sum_sum]
    simp_rw [clm_comm_MD_MD, Finset.sum_sub_distrib]
    have h1 : ∑ r : Fin n, ∑ s : Fin n,
        (if i = s ∧ r = k then (1 : ℂ) else 0) •
          (schwartzCoordMul n j r * schwartzPDeriv n s l) =
        schwartzCoordMul n j k * schwartzPDeriv n i l := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro s _ hsi; simp [hsi.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hrk
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have : ¬(i = s ∧ r = k) := fun h ↦ hrk h.2; simp [this]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : ∑ r : Fin n, ∑ s : Fin n,
        (if s = j ∧ l = r then (1 : ℂ) else 0) •
          (schwartzCoordMul n s k * schwartzPDeriv n i r) =
        schwartzCoordMul n j k * schwartzPDeriv n i l := by
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hsj; simp [hsj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hrl
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have : ¬(s = j ∧ l = r) := fun h ↦ hrl h.2.symm; simp [this]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [h1, h2, sub_self]
  rw [hLR, neg_zero]

end CommutationRelations

section SchwartzHglRepSection

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma sum_single_smul {M : Type*} [AddCommMonoid M] [Module ℝ M] {n : ℕ}
    (i j : Fin n) (F : Fin n → Fin n → M) :
    (∑ a : Fin n, ∑ b : Fin n, Matrix.single i j (1 : ℝ) a b • F a b) = F i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hbj; simp [Matrix.single, hbj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.single, hai.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def schwartzHglLinearMap (n : ℕ) (c : ℝ) :
    HglLieAlgebra ℝ n →ₗ[ℝ] Module.End ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) where
  toFun z :=
    (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • (schwartzMatX n i j).toLinearMap) +
    (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • (schwartzMatY n c i j).toLinearMap) +
    z.left.C • (schwartzMatC n c).toLinearMap +
    (∑ i : Fin n, ∑ j : Fin n, z.right.1 i j • (schwartzMatEL n i j).toLinearMap) +
    (∑ i : Fin n, ∑ j : Fin n, z.right.2 i j • (schwartzMatER n i j).toLinearMap)
  map_add' z₁ z₂ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk,
      MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y, MatrixHeisenberg.add_C,
      Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r z := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk,
      MatrixHeisenberg.smul_X, MatrixHeisenberg.smul_Y, MatrixHeisenberg.smul_C,
      Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add, RingHom.id_apply]

private lemma schwartzHglLinearMap_hglX (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglLinearMap n c (hglX i j) = (schwartzMatX n i j).toLinearMap := by
  simp only [schwartzHglLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hglX_def,
    LieAlgebra.SemiDirectSum.inl_eq_mk, heisX_X, heisX_Y, heisX_C,
    Prod.fst_zero, Prod.snd_zero, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  exact sum_single_smul i j (fun a b ↦ (schwartzMatX n a b).toLinearMap)

private lemma schwartzHglLinearMap_hglY (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglLinearMap n c (hglY i j) = (schwartzMatY n c i j).toLinearMap := by
  simp only [schwartzHglLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hglY_def,
    LieAlgebra.SemiDirectSum.inl_eq_mk, heisY_X, heisY_Y, heisY_C,
    Prod.fst_zero, Prod.snd_zero, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  exact sum_single_smul i j (fun a b ↦ (schwartzMatY n c a b).toLinearMap)

private lemma schwartzHglLinearMap_hglC (n : ℕ) (c : ℝ) :
    schwartzHglLinearMap n c hglC = (schwartzMatC n c).toLinearMap := by
  simp [schwartzHglLinearMap, hglC_def, LieAlgebra.SemiDirectSum.inl_eq_mk]

private lemma schwartzHglLinearMap_hglEL (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglLinearMap n c (hglEL i j) = (schwartzMatEL n i j).toLinearMap := by
  simp only [schwartzHglLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hglEL_def,
    LieAlgebra.SemiDirectSum.inr_eq_mk, MatrixHeisenberg.zero_X, MatrixHeisenberg.zero_Y,
    MatrixHeisenberg.zero_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  exact sum_single_smul i j (fun a b ↦ (schwartzMatEL n a b).toLinearMap)

private lemma schwartzHglLinearMap_hglER (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglLinearMap n c (hglER i j) = (schwartzMatER n i j).toLinearMap := by
  simp only [schwartzHglLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hglER_def,
    LieAlgebra.SemiDirectSum.inr_eq_mk, MatrixHeisenberg.zero_X, MatrixHeisenberg.zero_Y,
    MatrixHeisenberg.zero_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  exact sum_single_smul i j (fun a b ↦ (schwartzMatER n a b).toLinearMap)

private lemma toLinearMap_comm {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (A B : E →L[ℂ] E) :
    ⁅A.toLinearMap, B.toLinearMap⁆ = (A.comp B - B.comp A).toLinearMap := by rfl

private lemma clm_real_smul_toLinearMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [ContinuousConstSMul ℂ E]
    (r : ℝ) (A : E →L[ℂ] E) :
    r • A.toLinearMap = ((r : ℂ) • A).toLinearMap := by
  ext f; rfl

private lemma lie_compat_skew (n : ℕ) (c : ℝ) {u v : HglLieAlgebra ℝ n}
    (h : schwartzHglLinearMap n c ⁅u, v⁆ =
      ⁅schwartzHglLinearMap n c u, schwartzHglLinearMap n c v⁆) :
    schwartzHglLinearMap n c ⁅v, u⁆ =
      ⁅schwartzHglLinearMap n c v, schwartzHglLinearMap n c u⁆ := by
  rw [← lie_skew v u, map_neg, h, lie_skew]

private lemma lie_compat_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (a : ι → HglLieAlgebra ℝ n) (b : HglLieAlgebra ℝ n)
    (h : ∀ i ∈ s, schwartzHglLinearMap n c ⁅a i, b⁆ =
      ⁅schwartzHglLinearMap n c (a i), schwartzHglLinearMap n c b⁆) :
    schwartzHglLinearMap n c ⁅∑ i ∈ s, a i, b⁆ =
      ⁅schwartzHglLinearMap n c (∑ i ∈ s, a i), schwartzHglLinearMap n c b⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_lie, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_lie, map_add, map_add, add_lie,
      h i (Finset.mem_insert_self i s), ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma lie_compat_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (a : HglLieAlgebra ℝ n) (b : ι → HglLieAlgebra ℝ n)
    (h : ∀ i ∈ s, schwartzHglLinearMap n c ⁅a, b i⁆ =
      ⁅schwartzHglLinearMap n c a, schwartzHglLinearMap n c (b i)⁆) :
    schwartzHglLinearMap n c ⁅a, ∑ i ∈ s, b i⁆ =
      ⁅schwartzHglLinearMap n c a, schwartzHglLinearMap n c (∑ i ∈ s, b i)⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, lie_zero, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, lie_add, map_add, map_add, lie_add,
      h i (Finset.mem_insert_self i s), ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma schwartzHglLinearMap_lie_C_right (n : ℕ) (c : ℝ) (z : HglLieAlgebra ℝ n) :
    schwartzHglLinearMap n c ⁅z, hglC⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c hglC⁆ := by
  rw [hgl_lie_C_right, map_zero, schwartzHglLinearMap_hglC]
  apply LinearMap.ext; intro f
  change 0 = (schwartzHglLinearMap n c z) (schwartzMatC n c f) -
    schwartzMatC n c ((schwartzHglLinearMap n c z) f)
  have hC : ∀ g, schwartzMatC n c g = (Complex.I * (c : ℂ)) • g := fun _ ↦ rfl
  rw [hC, hC, LinearMap.map_smul, sub_self]

private lemma schwartzHglLinearMap_lie_gen_right (n : ℕ) (c : ℝ) (z : HglLieAlgebra ℝ n)
    (hX : ∀ k l, schwartzHglLinearMap n c ⁅z, hglX k l⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (hglX k l)⁆)
    (hY : ∀ k l, schwartzHglLinearMap n c ⁅z, hglY k l⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (hglY k l)⁆)
    (hEL : ∀ k l, schwartzHglLinearMap n c ⁅z, hglEL k l⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (hglEL k l)⁆)
    (hER : ∀ k l, schwartzHglLinearMap n c ⁅z, hglER k l⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (hglER k l)⁆)
    (w : HglLieAlgebra ℝ n) :
    schwartzHglLinearMap n c ⁅z, w⁆ =
      ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c w⁆ := by
  have hadd : ∀ {b₁ b₂ : HglLieAlgebra ℝ n},
      schwartzHglLinearMap n c ⁅z, b₁⁆ =
        ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c b₁⁆ →
      schwartzHglLinearMap n c ⁅z, b₂⁆ =
        ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c b₂⁆ →
      schwartzHglLinearMap n c ⁅z, b₁ + b₂⁆ =
        ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (b₁ + b₂)⁆ := by
    intro b₁ b₂ h1 h2; rw [lie_add, map_add, map_add, lie_add, h1, h2]
  have hsmul : ∀ (r : ℝ) {b : HglLieAlgebra ℝ n},
      schwartzHglLinearMap n c ⁅z, b⁆ =
        ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c b⁆ →
      schwartzHglLinearMap n c ⁅z, r • b⁆ =
        ⁅schwartzHglLinearMap n c z, schwartzHglLinearMap n c (r • b)⁆ := by
    intro r b h; rw [lie_smul, map_smul, map_smul, lie_smul, h]
  conv_lhs => rw [HglLieAlgebra.eq_sum_generators w]
  conv_rhs => rw [HglLieAlgebra.eq_sum_generators w]
  refine hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_
  · exact lie_compat_sum_right _ n c _ _ fun k _ ↦
      lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hX k l)
  · exact lie_compat_sum_right _ n c _ _ fun k _ ↦
      lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hY k l)
  · exact hsmul _ (schwartzHglLinearMap_lie_C_right n c z)
  · exact lie_compat_sum_right _ n c _ _ fun k _ ↦
      lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hEL k l)
  · exact lie_compat_sum_right _ n c _ _ fun k _ ↦
      lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hER k l)

private lemma schwartzHglLinearMap_map_lie (n : ℕ) (c : ℝ) (u v : HglLieAlgebra ℝ n) :
    schwartzHglLinearMap n c ⁅u, v⁆ =
      ⁅schwartzHglLinearMap n c u, schwartzHglLinearMap n c v⁆ := by
  have hXX : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglX i j : HglLieAlgebra ℝ n), hglX k l⁆ =
      ⁅schwartzHglLinearMap n c (hglX i j), schwartzHglLinearMap n c (hglX k l)⁆ := by
    intro i j k l
    rw [hgl_lie_X_X, map_zero, schwartzHglLinearMap_hglX, schwartzHglLinearMap_hglX,
      toLinearMap_comm, schwartzMat_comm_X_X]; rfl
  have hYY : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglY i j : HglLieAlgebra ℝ n), hglY k l⁆ =
      ⁅schwartzHglLinearMap n c (hglY i j), schwartzHglLinearMap n c (hglY k l)⁆ := by
    intro i j k l
    rw [hgl_lie_Y_Y, map_zero, schwartzHglLinearMap_hglY, schwartzHglLinearMap_hglY,
      toLinearMap_comm, schwartzMat_comm_Y_Y]; rfl
  have hXY : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglX i j : HglLieAlgebra ℝ n), hglY k l⁆ =
      ⁅schwartzHglLinearMap n c (hglX i j), schwartzHglLinearMap n c (hglY k l)⁆ := by
    intro i j k l
    rw [hgl_lie_X_Y, map_smul, schwartzHglLinearMap_hglC, schwartzHglLinearMap_hglX,
      schwartzHglLinearMap_hglY, toLinearMap_comm, schwartzMat_comm_X_Y,
      clm_real_smul_toLinearMap]
    by_cases h : i = k ∧ j = l <;> simp [h]
  have hELX : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglEL i j : HglLieAlgebra ℝ n), hglX k l⁆ =
      ⁅schwartzHglLinearMap n c (hglEL i j), schwartzHglLinearMap n c (hglX k l)⁆ := by
    intro i j k l
    rw [hgl_lie_EL_X, map_smul, schwartzHglLinearMap_hglX, schwartzHglLinearMap_hglEL,
      schwartzHglLinearMap_hglX, toLinearMap_comm, schwartzMat_comm_EL_X,
      clm_real_smul_toLinearMap]
    by_cases h : i = k <;> simp [h]
  have hELY : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglEL i j : HglLieAlgebra ℝ n), hglY k l⁆ =
      ⁅schwartzHglLinearMap n c (hglEL i j), schwartzHglLinearMap n c (hglY k l)⁆ := by
    intro i j k l
    rw [hgl_lie_EL_Y, map_smul, schwartzHglLinearMap_hglY, schwartzHglLinearMap_hglEL,
      schwartzHglLinearMap_hglY, toLinearMap_comm, schwartzMat_comm_EL_Y,
      clm_real_smul_toLinearMap]
    by_cases h : j = k <;> simp [h]
  have hERX : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglER i j : HglLieAlgebra ℝ n), hglX k l⁆ =
      ⁅schwartzHglLinearMap n c (hglER i j), schwartzHglLinearMap n c (hglX k l)⁆ := by
    intro i j k l
    rw [hgl_lie_ER_X, map_smul, schwartzHglLinearMap_hglX, schwartzHglLinearMap_hglER,
      schwartzHglLinearMap_hglX, toLinearMap_comm, schwartzMat_comm_ER_X,
      clm_real_smul_toLinearMap]
    by_cases h : j = l <;> simp [h]
  have hERY : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglER i j : HglLieAlgebra ℝ n), hglY k l⁆ =
      ⁅schwartzHglLinearMap n c (hglER i j), schwartzHglLinearMap n c (hglY k l)⁆ := by
    intro i j k l
    rw [hgl_lie_ER_Y, map_smul, schwartzHglLinearMap_hglY, schwartzHglLinearMap_hglER,
      schwartzHglLinearMap_hglY, toLinearMap_comm, schwartzMat_comm_ER_Y,
      clm_real_smul_toLinearMap]
    by_cases h : i = l <;> simp [h]
  have hELEL : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglEL i j : HglLieAlgebra ℝ n), hglEL k l⁆ =
      ⁅schwartzHglLinearMap n c (hglEL i j), schwartzHglLinearMap n c (hglEL k l)⁆ := by
    intro i j k l
    rw [hgl_lie_EL_EL, map_sub, map_smul, map_smul, schwartzHglLinearMap_hglEL,
      schwartzHglLinearMap_hglEL, schwartzHglLinearMap_hglEL, schwartzHglLinearMap_hglEL,
      toLinearMap_comm, schwartzMat_comm_EL_EL,
      clm_real_smul_toLinearMap, clm_real_smul_toLinearMap]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  have hERER : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglER i j : HglLieAlgebra ℝ n), hglER k l⁆ =
      ⁅schwartzHglLinearMap n c (hglER i j), schwartzHglLinearMap n c (hglER k l)⁆ := by
    intro i j k l
    rw [hgl_lie_ER_ER, map_sub, map_smul, map_smul, schwartzHglLinearMap_hglER,
      schwartzHglLinearMap_hglER, schwartzHglLinearMap_hglER, schwartzHglLinearMap_hglER,
      toLinearMap_comm, schwartzMat_comm_ER_ER,
      clm_real_smul_toLinearMap, clm_real_smul_toLinearMap]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  have hELER : ∀ i j k l : Fin n,
      schwartzHglLinearMap n c ⁅(hglEL i j : HglLieAlgebra ℝ n), hglER k l⁆ =
      ⁅schwartzHglLinearMap n c (hglEL i j), schwartzHglLinearMap n c (hglER k l)⁆ := by
    intro i j k l
    rw [hgl_lie_EL_ER, map_zero, schwartzHglLinearMap_hglEL, schwartzHglLinearMap_hglER,
      toLinearMap_comm, schwartzMat_comm_EL_ER]; rfl
  have hadd : ∀ {a₁ a₂ : HglLieAlgebra ℝ n},
      schwartzHglLinearMap n c ⁅a₁, v⁆ =
        ⁅schwartzHglLinearMap n c a₁, schwartzHglLinearMap n c v⁆ →
      schwartzHglLinearMap n c ⁅a₂, v⁆ =
        ⁅schwartzHglLinearMap n c a₂, schwartzHglLinearMap n c v⁆ →
      schwartzHglLinearMap n c ⁅a₁ + a₂, v⁆ =
        ⁅schwartzHglLinearMap n c (a₁ + a₂), schwartzHglLinearMap n c v⁆ := by
    intro a₁ a₂ h1 h2; rw [add_lie, map_add, map_add, add_lie, h1, h2]
  have hsmul : ∀ (r : ℝ) {a : HglLieAlgebra ℝ n},
      schwartzHglLinearMap n c ⁅a, v⁆ =
        ⁅schwartzHglLinearMap n c a, schwartzHglLinearMap n c v⁆ →
      schwartzHglLinearMap n c ⁅r • a, v⁆ =
        ⁅schwartzHglLinearMap n c (r • a), schwartzHglLinearMap n c v⁆ := by
    intro r a h; rw [smul_lie, map_smul, map_smul, smul_lie, h]
  conv_lhs => rw [HglLieAlgebra.eq_sum_generators u]
  conv_rhs => rw [HglLieAlgebra.eq_sum_generators u]
  refine hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_
  · exact lie_compat_sum_left _ n c _ _ fun i _ ↦ lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHglLinearMap_lie_gen_right n c _ (hXX i j) (hXY i j)
        (fun k l ↦ lie_compat_skew n c (hELX k l i j))
        (fun k l ↦ lie_compat_skew n c (hERX k l i j)) v)
  · exact lie_compat_sum_left _ n c _ _ fun i _ ↦ lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHglLinearMap_lie_gen_right n c _
        (fun k l ↦ lie_compat_skew n c (hXY k l i j)) (hYY i j)
        (fun k l ↦ lie_compat_skew n c (hELY k l i j))
        (fun k l ↦ lie_compat_skew n c (hERY k l i j)) v)
  · exact hsmul _ (lie_compat_skew n c (schwartzHglLinearMap_lie_C_right n c v))
  · exact lie_compat_sum_left _ n c _ _ fun i _ ↦ lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHglLinearMap_lie_gen_right n c _
        (hELX i j) (hELY i j) (hELEL i j) (hELER i j) v)
  · exact lie_compat_sum_left _ n c _ _ fun i _ ↦ lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHglLinearMap_lie_gen_right n c _
        (hERX i j) (hERY i j)
        (fun k l ↦ lie_compat_skew n c (hELER k l i j)) (hERER i j) v)

/-- The Lie-algebra representation `𝔥𝔤𝔩_n →ₗ⁅ℝ⁆ End_ℂ(𝓢(Mat_n(ℝ), ℂ))` realizing
`main.tex` eqs. `(1101)`–`(1111)`. -/
noncomputable def schwartzHglRep (n : ℕ) (c : ℝ) :
    HglLieAlgebra ℝ n →ₗ⁅ℝ⁆ Module.End ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) where
  toLinearMap := schwartzHglLinearMap n c
  map_lie' {u v} := schwartzHglLinearMap_map_lie n c u v

@[simp]
theorem schwartzHglRep_hglX (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglRep n c (hglX i j) = (schwartzMatX n i j).toLinearMap :=
  schwartzHglLinearMap_hglX n c i j

@[simp]
theorem schwartzHglRep_hglY (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglRep n c (hglY i j) = (schwartzMatY n c i j).toLinearMap :=
  schwartzHglLinearMap_hglY n c i j

@[simp]
theorem schwartzHglRep_hglC (n : ℕ) (c : ℝ) :
    schwartzHglRep n c hglC = (schwartzMatC n c).toLinearMap :=
  schwartzHglLinearMap_hglC n c

@[simp]
theorem schwartzHglRep_hglEL (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglRep n c (hglEL i j) = (schwartzMatEL n i j).toLinearMap :=
  schwartzHglLinearMap_hglEL n c i j

@[simp]
theorem schwartzHglRep_hglER (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHglRep n c (hglER i j) = (schwartzMatER n i j).toLinearMap :=
  schwartzHglLinearMap_hglER n c i j

end SchwartzHglRepSection

/-! ### 3. Spherical vector equations (`main.tex` eqs. `(1171)`–`(1185)`) -/

private lemma hasFDerivAt_trace_transpose_mul (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun y : Matrix (Fin n) (Fin n) ℝ ↦ (yᵀ * y).trace)
      (∑ a : Fin n, ∑ b : Fin n, (2 * x a b) • coordRealCLM n a b) x := by
  have hfun : (fun y : Matrix (Fin n) (Fin n) ℝ ↦ (yᵀ * y).trace) =
      fun y ↦ ∑ a : Fin n, ∑ b : Fin n, coordRealCLM n a b y * coordRealCLM n a b y := by
    ext y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      coordRealCLM_apply]
    exact Finset.sum_comm
  rw [hfun]
  refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ ?_
  have h := (coordRealCLM n a b).hasFDerivAt.fun_mul (coordRealCLM n a b).hasFDerivAt (x := x)
  have heq : (coordRealCLM n a b x) • coordRealCLM n a b +
      (coordRealCLM n a b x) • coordRealCLM n a b = (2 * x a b) • coordRealCLM n a b := by
    rw [← add_smul, coordRealCLM_apply, two_mul]
  rw [← heq]
  exact h

private lemma fderiv_matrixGaussian_single (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (matrixGaussian n c hc : Matrix (Fin n) (Fin n) ℝ → ℂ) x
        (Matrix.single i j (1 : ℝ)) =
      -((x i j : ℂ) / (c : ℂ)) * matrixGaussian n c hc x := by
  have hfun : (matrixGaussian n c hc : Matrix (Fin n) (Fin n) ℝ → ℂ) =
      fun y ↦ Complex.exp (-(1 / (2 * (c : ℂ))) * ((yᵀ * y).trace : ℂ)) := by
    ext y; exact matrixGaussian_apply n c hc y
  rw [hfun]
  have htr : HasFDerivAt (fun y : Matrix (Fin n) (Fin n) ℝ ↦ ((yᵀ * y).trace : ℂ))
      (Complex.ofRealCLM.comp (∑ a : Fin n, ∑ b : Fin n, (2 * x a b) • coordRealCLM n a b)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_trace_transpose_mul n x)
  have harg : HasFDerivAt
      (fun y : Matrix (Fin n) (Fin n) ℝ ↦ -(1 / (2 * (c : ℂ))) * ((yᵀ * y).trace : ℂ))
      (-(1 / (2 * (c : ℂ))) •
        (Complex.ofRealCLM.comp (∑ a : Fin n, ∑ b : Fin n, (2 * x a b) • coordRealCLM n a b))) x :=
    htr.const_mul (-(1 / (2 * (c : ℂ))))
  have hexp : HasFDerivAt
      (fun y : Matrix (Fin n) (Fin n) ℝ ↦ Complex.exp (-(1 / (2 * (c : ℂ))) * ((yᵀ * y).trace : ℂ)))
      (Complex.exp (-(1 / (2 * (c : ℂ))) * ((xᵀ * x).trace : ℂ)) •
        (-(1 / (2 * (c : ℂ))) •
          (Complex.ofRealCLM.comp
            (∑ a : Fin n, ∑ b : Fin n, (2 * x a b) • coordRealCLM n a b)))) x :=
    harg.cexp
  rw [hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, coordRealCLM_apply]
  have hsingle : (∑ a : Fin n, ∑ b : Fin n, 2 * x a b * Matrix.single i j (1 : ℝ) a b) =
      2 * x i j := by
    have h := sum_single_smul i j (fun a b ↦ 2 * x a b)
    simpa [smul_eq_mul, mul_comm] using h
  rw [hsingle]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast
  field_simp [hc_ne]

/-- Spherical Heisenberg relation `π(X_{ij}) φ = i π(Y_{ij}) φ` (`main.tex` eq. `(1172)`). -/
theorem matrixGaussian_spherical_heis (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n) :
    schwartzMatX n i j (matrixGaussian n c hc) =
      Complex.I • schwartzMatY n c i j (matrixGaussian n c hc) := by
  ext x
  change schwartzMatX n i j (matrixGaussian n c hc) x =
    Complex.I * schwartzMatY n c i j (matrixGaussian n c hc) x
  rw [schwartzMatX_apply, schwartzMatY_apply, fderiv_matrixGaussian_single]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp [hc_ne]

/-- Left spherical orthogonal relation `π(e^L_{ij} - e^L_{ji}) φ = 0` (`main.tex` eq. `(1174)`). -/
theorem matrixGaussian_spherical_soL (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (schwartzMatEL n i j - schwartzMatEL n j i) (matrixGaussian n c hc) = 0 := by
  ext x
  change schwartzMatEL n i j (matrixGaussian n c hc) x -
    schwartzMatEL n j i (matrixGaussian n c hc) x = 0
  rw [schwartzMatEL_apply, schwartzMatEL_apply]
  simp_rw [fderiv_matrixGaussian_single]
  have hsum : (∑ k : Fin n, (x j k : ℂ) * (-((x i k : ℂ) / (c : ℂ)) * matrixGaussian n c hc x)) =
      ∑ k : Fin n, (x i k : ℂ) * (-((x j k : ℂ) / (c : ℂ)) * matrixGaussian n c hc x) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hite : (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hsum, hite, sub_self]

/-- Right spherical orthogonal relation `π(e^R_{ij} - e^R_{ji}) φ = 0` (`main.tex` eq. `(1174)`). -/
theorem matrixGaussian_spherical_soR (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (schwartzMatER n i j - schwartzMatER n j i) (matrixGaussian n c hc) = 0 := by
  ext x
  change schwartzMatER n i j (matrixGaussian n c hc) x -
    schwartzMatER n j i (matrixGaussian n c hc) x = 0
  rw [schwartzMatER_apply, schwartzMatER_apply]
  simp_rw [fderiv_matrixGaussian_single]
  have hsum : (∑ k : Fin n, (x k i : ℂ) * (-((x k j : ℂ) / (c : ℂ)) * matrixGaussian n c hc x)) =
      ∑ k : Fin n, (x k j : ℂ) * (-((x k i : ℂ) / (c : ℂ)) * matrixGaussian n c hc x) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hite : (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hsum, hite, sub_self]

/-! ### 4. Whittaker tempered distribution `ψ = δ_I` (`main.tex` eqs. `(1190)`–`(1216)`) -/

/-- The Whittaker tempered distribution `ψ = δ_I ∈ 𝓢'(Mat_n(ℝ), ℂ)` supported at the identity
matrix (`main.tex` eq. `(1205)`). -/
noncomputable def matrixWhittakerDist (n : ℕ) : 𝓢'(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  TemperedDistribution.delta (1 : Matrix (Fin n) (Fin n) ℝ)

theorem matrixWhittakerDist_def (n : ℕ) :
    matrixWhittakerDist n = TemperedDistribution.delta (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp]
theorem matrixWhittakerDist_apply (n : ℕ) (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    matrixWhittakerDist n f = f 1 := by
  rw [matrixWhittakerDist_def, TemperedDistribution.delta_apply]

/-- Whittaker eigenrelation `⟨δ_I, π(X_{ij}) f⟩ = i δ_{ij} ⟨δ_I, f⟩` (`main.tex` eq. `(1191)`). -/
theorem matrixWhittakerDist_X (n : ℕ) (i j : Fin n) (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    matrixWhittakerDist n (schwartzMatX n i j f) =
      (if i = j then Complex.I else 0) * matrixWhittakerDist n f := by
  rw [matrixWhittakerDist_apply, matrixWhittakerDist_apply, schwartzMatX_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Diagonal `𝔤𝔩_n`-invariance `⟨δ_I, π(e^L_{ij} + e^R_{ij}) f⟩ = 0` (`main.tex` eq. `(1193)`). -/
theorem matrixWhittakerDist_diag_e (n : ℕ) (i j : Fin n) (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    matrixWhittakerDist n ((schwartzMatEL n i j + schwartzMatER n i j) f) = 0 := by
  rw [matrixWhittakerDist_apply]
  change schwartzMatEL n i j f 1 + schwartzMatER n i j f 1 = 0
  rw [schwartzMatEL_apply, schwartzMatER_apply]
  have h1 : (∑ k : Fin n,
      (((1 : Matrix (Fin n) (Fin n) ℝ) j k : ℝ) : ℂ) *
        fderiv ℝ f 1 (Matrix.single i k (1 : ℝ))) =
      fderiv ℝ f 1 (Matrix.single i j (1 : ℝ)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (∑ k : Fin n,
      (((1 : Matrix (Fin n) (Fin n) ℝ) k i : ℝ) : ℂ) *
        fderiv ℝ f 1 (Matrix.single k j (1 : ℝ))) =
      fderiv ℝ f 1 (Matrix.single i j (1 : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2]
  ring

/-! ### 5. Integrated `GL_n(ℝ) × GL_n(ℝ)` group action on `𝓢(Mat_n(ℝ), ℂ)` -/

/-- Continuous linear equivalence `x ↦ g₁⁻¹ x g₂` on `Mat_n(ℝ)` for `(g₁, g₂) ∈ GL_n(ℝ)²`. -/
noncomputable def matrixActionCLE {n : ℕ} (g₁ g₂ : GL (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ g₁⁻¹.val * x * g₂.val
      invFun := fun x ↦ g₁.val * x * g₂⁻¹.val
      left_inv := fun x ↦ by
        have h1 : g₁.val * g₁⁻¹.val = 1 := by simp
        have h2 : g₂.val * g₂⁻¹.val = 1 := by simp
        calc
          g₁.val * (g₁⁻¹.val * x * g₂.val) * g₂⁻¹.val
              = (g₁.val * g₁⁻¹.val) * x * (g₂.val * g₂⁻¹.val) := by simp [Matrix.mul_assoc]
          _ = x := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun x ↦ by
        have h1 : g₁⁻¹.val * g₁.val = 1 := by simp
        have h2 : g₂⁻¹.val * g₂.val = 1 := by simp
        calc
          g₁⁻¹.val * (g₁.val * x * g₂⁻¹.val) * g₂.val
              = (g₁⁻¹.val * g₁.val) * x * (g₂⁻¹.val * g₂.val) := by simp [Matrix.mul_assoc]
          _ = x := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun x y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r x ↦ by simp }

@[simp]
theorem matrixActionCLE_apply {n : ℕ} (g₁ g₂ : GL (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    matrixActionCLE g₁ g₂ x = g₁⁻¹.val * x * g₂.val := by
  rfl

/-- The integrated `GL_n(ℝ) × GL_n(ℝ)` representation
`(π(g₁, g₂) f)(x) = |det(g₁⁻¹ g₂)|^{n/2} f(g₁⁻¹ x g₂)` on `𝓢(Mat_n(ℝ), ℂ)`. -/
noncomputable def matrixGroupAction (n : ℕ) (g₁ g₂ : GL (Fin n) ℝ) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ ((n : ℂ) / 2)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matrixActionCLE g₁ g₂)

theorem matrixGroupAction_def (n : ℕ) (g₁ g₂ : GL (Fin n) ℝ) :
    matrixGroupAction n g₁ g₂ =
      (((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ ((n : ℂ) / 2)) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matrixActionCLE g₁ g₂) := by
  rfl

@[simp]
theorem matrixGroupAction_apply (n : ℕ) (g₁ g₂ : GL (Fin n) ℝ)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    matrixGroupAction n g₁ g₂ f x =
      ((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ ((n : ℂ) / 2) * f (g₁⁻¹.val * x * g₂.val) := by
  rw [matrixGroupAction_def]
  change ((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ ((n : ℂ) / 2) *
    f (matrixActionCLE g₁ g₂ x) = _
  rw [matrixActionCLE_apply]

theorem matrixGroupAction_one (n : ℕ) :
    matrixGroupAction n 1 1 = ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
  ext f x
  simp [matrixGroupAction_apply]

theorem matrixGroupAction_mul (n : ℕ) (g₁ g₂ h₁ h₂ : GL (Fin n) ℝ) :
    matrixGroupAction n (g₁ * h₁) (g₂ * h₂) =
      (matrixGroupAction n g₁ g₂).comp (matrixGroupAction n h₁ h₂) := by
  ext f x
  change matrixGroupAction n (g₁ * h₁) (g₂ * h₂) f x =
    matrixGroupAction n g₁ g₂ (matrixGroupAction n h₁ h₂ f) x
  simp only [matrixGroupAction_apply]
  have harg : (g₁ * h₁)⁻¹.val * x * (g₂ * h₂).val =
      h₁⁻¹.val * (g₁⁻¹.val * x * g₂.val) * h₂.val := by
    simp [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have hdet : |((g₁ * h₁)⁻¹ * (g₂ * h₂)).val.det| =
      |(g₁⁻¹ * g₂).val.det| * |(h₁⁻¹ * h₂).val.det| := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.det_mul, abs_mul]
    ring
  rw [harg, hdet, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _), mul_assoc]

private lemma abs_det_orthogonal_mat {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  have hmem : (k : Matrix (Fin n) (Fin n) ℝ)ᵀ * (k : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2
  have hsq : (k : Matrix (Fin n) (Fin n) ℝ).det * (k : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hmem
  have hsq' : |(k : Matrix (Fin n) (Fin n) ℝ).det| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
  nlinarith [abs_nonneg (k : Matrix (Fin n) (Fin n) ℝ).det]

private lemma orthogonalToGL_inv_val {n : ℕ} (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalToGL k)⁻¹.val = k.1ᵀ := by
  have hmul : (orthogonalToGL k)⁻¹.val * k.1 = 1 := by
    rw [← orthogonalToGL_coe, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hk : k.1 * k.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2
  calc
    (orthogonalToGL k)⁻¹.val
        = (orthogonalToGL k)⁻¹.val * (k.1 * k.1ᵀ) := by rw [hk, Matrix.mul_one]
    _ = ((orthogonalToGL k)⁻¹.val * k.1) * k.1ᵀ := by rw [Matrix.mul_assoc]
    _ = k.1ᵀ := by rw [hmul, Matrix.one_mul]

/-- `O_n × O_n` stabilizes the Gaussian spherical vector `matrixGaussian n c hc`. -/
theorem matrixGroupAction_orth_gaussian (n : ℕ) (c : ℝ) (hc : 0 < c)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixGroupAction n (orthogonalToGL k₁) (orthogonalToGL k₂) (matrixGaussian n c hc) =
      matrixGaussian n c hc := by
  ext x
  rw [matrixGroupAction_apply, matrixGaussian_apply, matrixGaussian_apply]
  have hdet : |((orthogonalToGL k₁)⁻¹ * orthogonalToGL k₂).val.det| = 1 := by
    simp [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_orthogonal_mat]
  have hk1 : k₁.1 * k₁.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k₁.2
  have hk2 : k₂.1 * k₂.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k₂.2
  have htr : (((orthogonalToGL k₁)⁻¹.val * x * (orthogonalToGL k₂).val)ᵀ *
      ((orthogonalToGL k₁)⁻¹.val * x * (orthogonalToGL k₂).val)).trace = (xᵀ * x).trace := by
    simp only [orthogonalToGL_inv_val, orthogonalToGL_coe, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      (k₂.1ᵀ * (xᵀ * k₁.1) * (k₁.1ᵀ * x * k₂.1)).trace
          = (k₂.1ᵀ * (xᵀ * (k₁.1 * k₁.1ᵀ) * x) * k₂.1).trace := by simp [Matrix.mul_assoc]
      _ = (k₂.1ᵀ * (xᵀ * x) * k₂.1).trace := by rw [hk1, Matrix.mul_one]
      _ = ((xᵀ * x) * (k₂.1 * k₂.1ᵀ)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm k₂.1ᵀ, ← Matrix.mul_assoc]
      _ = (xᵀ * x).trace := by rw [hk2, Matrix.mul_one]
  rw [hdet, htr]
  simp

/-- The Whittaker distribution `δ_I` is invariant under the diagonal `GL_n(ℝ)` action
(`main.tex` L1211–1216). -/
theorem matrixWhittakerDist_diag_invariant (n : ℕ) (g : GL (Fin n) ℝ)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    matrixWhittakerDist n (matrixGroupAction n g g f) = matrixWhittakerDist n f := by
  rw [matrixWhittakerDist_apply, matrixWhittakerDist_apply, matrixGroupAction_apply]
  have h1 : g⁻¹.val * (1 : Matrix (Fin n) (Fin n) ℝ) * g.val = 1 := by
    rw [Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [inv_mul_cancel, h1]
  simp

/-! ### 6. Generalized matrix element and Theorem 4.2 -/

/-- Generalized `ℋGL_{ℓ+1}` Whittaker matrix element
`W_{Φ,c}(g₁, g₂) = Φ(g₁⁻¹ g₂) ⟨δ_I, π(g₁, g₂) φ_c⟩` (`main.tex` eqs. `(1222)`–`(1245)`). -/
noncomputable def hglMatrixElement (l : ℕ) (Φ : GL (Fin (l + 1)) ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) : ℂ :=
  Φ (g₁⁻¹ * g₂) *
    matrixWhittakerDist (l + 1)
      (matrixGroupAction (l + 1) g₁ g₂ (matrixGaussian (l + 1) c hc))

theorem hglMatrixElement_def (l : ℕ) (Φ : GL (Fin (l + 1)) ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglMatrixElement l Φ c hc g₁ g₂ =
      Φ (g₁⁻¹ * g₂) *
        matrixWhittakerDist (l + 1)
          (matrixGroupAction (l + 1) g₁ g₂ (matrixGaussian (l + 1) c hc)) := by
  rfl

/-- Explicit evaluation of `hglMatrixElement` (`main.tex` eq. `(1228)`–`(1234)`). -/
theorem hglMatrixElement_eval (l : ℕ) (Φ : GL (Fin (l + 1)) ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglMatrixElement l Φ c hc g₁ g₂ =
      Φ (g₁⁻¹ * g₂) *
        ((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ (((l + 1 : ℕ) : ℂ) / 2) *
        Complex.exp (-(1 / (2 * (c : ℂ))) *
          (((g₁⁻¹ * g₂).valᵀ * (g₁⁻¹ * g₂).val).trace : ℂ)) := by
  rw [hglMatrixElement_def, matrixWhittakerDist_apply, matrixGroupAction_apply,
    matrixGaussian_apply]
  have h1 : g₁⁻¹.val * (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) * g₂.val = (g₁⁻¹ * g₂).val := by
    rw [Matrix.mul_one, Units.val_mul]
  rw [h1, mul_assoc]

/-- Specialization of `hglMatrixElement` at `g₁ = 1` (`main.tex` eq. `(1241)`–`(1245)`). -/
theorem hglMatrixElement_one_left (l : ℕ) (Φ : GL (Fin (l + 1)) ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (g : GL (Fin (l + 1)) ℝ) :
    hglMatrixElement l Φ c hc 1 g =
      Φ g * ((|g.val.det| : ℝ) : ℂ) ^ (((l + 1 : ℕ) : ℂ) / 2) *
        Complex.exp (-(1 / (2 * (c : ℂ))) * ((g.valᵀ * g.val).trace : ℂ)) := by
  rw [hglMatrixElement_eval]
  simp

/-- Diagonal left-invariance `W_{Φ,c}(h g₁, h g₂) = W_{Φ,c}(g₁, g₂)`. -/
theorem hglMatrixElement_diag_left (l : ℕ) (Φ : GL (Fin (l + 1)) ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglMatrixElement l Φ c hc (h * g₁) (h * g₂) = hglMatrixElement l Φ c hc g₁ g₂ := by
  rw [hglMatrixElement_eval, hglMatrixElement_eval]
  have hinv : (h * g₁)⁻¹ * (h * g₂) = g₁⁻¹ * g₂ := by simp [_root_.mul_inv_rev, mul_assoc]
  rw [hinv]

private lemma gl_abs_det_pos {n : ℕ} (g : GL (Fin n) ℝ) : 0 < |g.val.det| :=
  abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)

/-- The one-dimensional representation
`π_κ : GL_{ℓ+1}(ℝ) × GL_{ℓ+1}(ℝ) →* ℂˣ`, `(g₁, g₂) ↦ |det(g₁⁻¹ g₂)|^{iκ}`
(`main.tex` eq. `(1254)`–`(1255)`). -/
noncomputable def glOneDimRep (l : ℕ) (κ : ℝ) :
    (GL (Fin (l + 1)) ℝ × GL (Fin (l + 1)) ℝ) →* ℂˣ where
  toFun p :=
    Units.mk0 (((|(p.1⁻¹ * p.2).val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ)))
      (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr (gl_abs_det_pos _).ne')))
  map_one' := by ext; simp
  map_mul' p q := by
    ext
    change ((|((p.1 * q.1)⁻¹ * (p.2 * q.2)).val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ)) =
      ((|(p.1⁻¹ * p.2).val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ)) *
        ((|(q.1⁻¹ * q.2).val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ))
    have hdet : |((p.1 * q.1)⁻¹ * (p.2 * q.2)).val.det| =
        |(p.1⁻¹ * p.2).val.det| * |(q.1⁻¹ * q.2).val.det| := by
      simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.det_mul, abs_mul]; ring
    rw [hdet, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]

@[simp]
theorem glOneDimRep_apply (l : ℕ) (κ : ℝ) (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    ((glOneDimRep l κ (g₁, g₂) : ℂˣ) : ℂ) =
      ((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ)) := by
  rfl

/-- Right `O_{ℓ+1} × O_{ℓ+1}`-invariance of the one-dimensional representation `π_κ`. -/
theorem glOneDimRep_orth_invariant (l : ℕ) (κ : ℝ)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    glOneDimRep l κ (g₁ * orthogonalToGL k₁, g₂ * orthogonalToGL k₂) =
      glOneDimRep l κ (g₁, g₂) := by
  ext
  simp only [glOneDimRep_apply]
  have hdet : |((g₁ * orthogonalToGL k₁)⁻¹ * (g₂ * orthogonalToGL k₂)).val.det| =
      |(g₁⁻¹ * g₂).val.det| := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.det_mul, abs_mul, orthogonalToGL_inv_val,
      orthogonalToGL_coe, Matrix.det_transpose, abs_det_orthogonal_mat]
    ring
  rw [hdet]

/-- The zonal spherical function `Φ_κ(g) = |det g|^{iκ}` of the one-dimensional
`GL_{ℓ+1}(ℝ)`-representation (`main.tex` L1295). -/
noncomputable def glOneDimSphericalFunc (l : ℕ) (κ : ℝ) (g : GL (Fin (l + 1)) ℝ) : ℂ :=
  ((|g.val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ))

theorem glOneDimSphericalFunc_def (l : ℕ) (κ : ℝ) (g : GL (Fin (l + 1)) ℝ) :
    glOneDimSphericalFunc l κ g = ((|g.val.det| : ℝ) : ℂ) ^ (Complex.I * (κ : ℂ)) := by
  rfl

/-- `O_{ℓ+1}`-biinvariance of `glOneDimSphericalFunc`. -/
theorem glOneDimSphericalFunc_biinvariant (l : ℕ) (κ : ℝ)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) (g : GL (Fin (l + 1)) ℝ) :
    glOneDimSphericalFunc l κ (orthogonalToGL k₁ * g * orthogonalToGL k₂) =
      glOneDimSphericalFunc l κ g := by
  rw [glOneDimSphericalFunc_def, glOneDimSphericalFunc_def]
  have hdet : |(orthogonalToGL k₁ * g * orthogonalToGL k₂).val.det| = |g.val.det| := by
    simp [Units.val_mul, Matrix.det_mul, abs_mul, abs_det_orthogonal_mat]
  rw [hdet]

/-- The `ℋGL_{ℓ+1}` matrix element `W_{κ,c}(g₁, g₂)` attached to the one-dimensional
representation `π_κ`. -/
noncomputable def hglOneDimMatrixElement (l : ℕ) (κ c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) : ℂ :=
  hglMatrixElement l (glOneDimSphericalFunc l κ) c hc g₁ g₂

theorem hglOneDimMatrixElement_def (l : ℕ) (κ c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglOneDimMatrixElement l κ c hc g₁ g₂ =
      hglMatrixElement l (glOneDimSphericalFunc l κ) c hc g₁ g₂ := by
  rfl

/-- Two-variable Theorem 4.2 identity:
`W_{κ,c}(g₁, g₂) = Q_{iκ + 1/2, c}(g₁⁻¹ g₂)`. -/
theorem hglOneDimMatrixElement_eq_heckeBaxterKernel (l : ℕ) (κ c : ℝ) (hc : 0 < c)
    (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglOneDimMatrixElement l κ c hc g₁ g₂ =
      heckeBaxterKernel l (Complex.I * (κ : ℂ) + 1 / 2) c (g₁⁻¹ * g₂) := by
  rw [hglOneDimMatrixElement_def, hglMatrixElement_eval, glOneDimSphericalFunc_def,
    heckeBaxterKernel_def]
  have hne : (((|(g₁⁻¹ * g₂).val.det| : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gl_abs_det_pos _).ne'
  rw [← Complex.cpow_add _ _ hne]
  congr 2
  push_cast
  ring

/-- **Theorem 4.2 (`\label{1dimRP}`, `main.tex` L1249–1305)**:
the `GL_{ℓ+1}(ℝ)` Hecke-Baxter kernel `Q_{s,c}(g)` at `s = iκ + 1/2` equals the
`ℋGL_{ℓ+1}` generalized Whittaker matrix element `⟨ψ, π_{κ,c}(1, g) φ⟩`. -/
theorem theorem_ubo12_heckeBaxter_eq_matrixElement (l : ℕ) (κ c : ℝ) (hc : 0 < c)
    (g : GL (Fin (l + 1)) ℝ) :
    heckeBaxterKernel l (Complex.I * (κ : ℂ) + 1 / 2) c g =
      hglOneDimMatrixElement l κ c hc 1 g := by
  rw [hglOneDimMatrixElement_eq_heckeBaxterKernel]
  simp

/-- `O_{ℓ+1} × O_{ℓ+1}` right-invariance of the two-variable matrix element `W_{κ,c}(g₁, g₂)`. -/
theorem hglOneDimMatrixElement_orth_biinvariant (l : ℕ) (κ c : ℝ) (hc : 0 < c)
    (k₁ k₂ : Matrix.orthogonalGroup (Fin (l + 1)) ℝ) (g₁ g₂ : GL (Fin (l + 1)) ℝ) :
    hglOneDimMatrixElement l κ c hc (g₁ * orthogonalToGL k₁) (g₂ * orthogonalToGL k₂) =
      hglOneDimMatrixElement l κ c hc g₁ g₂ := by
  rw [hglOneDimMatrixElement_eq_heckeBaxterKernel, hglOneDimMatrixElement_eq_heckeBaxterKernel]
  have h1 : (g₁ * orthogonalToGL k₁)⁻¹ * (g₂ * orthogonalToGL k₂) =
      orthogonalToGL k₁⁻¹ * (g₁⁻¹ * g₂) * orthogonalToGL k₂ := by
    have hk : (orthogonalToGL k₁)⁻¹ = orthogonalToGL k₁⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      apply Units.ext
      rw [Units.val_mul, Units.val_one, orthogonalToGL_coe, orthogonalToGL_coe]
      exact congrArg Subtype.val (mul_inv_cancel k₁)
    rw [_root_.mul_inv_rev, hk]
    simp [mul_assoc]
  rw [h1]
  exact heckeBaxterKernel_biinvariant l (Complex.I * (κ : ℂ) + 1 / 2) c k₁⁻¹ k₂ (g₁⁻¹ * g₂)

end Papers.arxiv_2412_11604
