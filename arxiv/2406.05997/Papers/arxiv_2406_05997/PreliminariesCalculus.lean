module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.MinimalSurface.MinimalGraph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix and Vector Partial-Derivative Calculus on `ℝ²`

This supporting module develops entrywise $3 \times 3$ matrix partial-derivative calculus,
matrix-commutator identities, and vector-field partial-derivative rules on
`EuclideanSpace ℝ (Fin 2)` used throughout the curvature-line surface and Gol'denweizer shell
formalization of Yoshiki Jikumaru, *Symmetries in the linear theory of the deformation of thin
shells*, `arXiv:2406.05997v2`, under standard Lean axioms.

## Main declarations

- `matPartialX`, `matPartialY`, `matComm`: entrywise matrix partial derivatives and commutator.
- `partialX_mul`, `partialY_mul`, `partialX_div`, `partialY_div`, `matPartialX_mul`,
  `matPartialY_mul`, `matPartialX_matPartialY_eq`, `matPartialX_eq_fderiv`, `matPartialY_eq_fderiv`,
  `matComm_jacobi`: Leibniz product/quotient rules, Schwarz mixed-partial symmetry, Fréchet
  derivative bridges, and the Jacobi identity.
- `ofLp_paramTangent_zero`, `ofLp_paramTangent_one`, `paramTangent_congr_nhds`,
  `paramTangent_smul`, `partialX_inner`, `partialY_inner`, `paramTangent_cross3`: coordinate-wise,
  scalar-vector, inner-product, and cross-product differentiation rules for
  `ParametricSurface.paramTangent`.

## Source correspondence

Foundational matrix and vector calculus supporting Section 2 (*Preliminaries*) and Section 6
(*The compatibility condition of the strains*) of `arXiv:2406.05997v2`.

## Formalization Notes

None.
-/

public section

open Matrix Set WithLp
open scoped ContDiff EuclideanSpace Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Matrix and vector partial-derivative calculus on `ℝ²` -/

section MatrixAndVectorCalculus

/-- Entrywise first-coordinate partial derivative $M_\alpha(x)$ of a $3 \times 3$ real matrix field
$M : \mathbb{R}^2 \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$. -/
def matPartialX (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ MinimalSurface.partialX (fun y ↦ M y i j) x

/-- Entrywise second-coordinate partial derivative $M_\beta(x)$ of a $3 \times 3$ real matrix field
$M : \mathbb{R}^2 \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$. -/
def matPartialY (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ MinimalSurface.partialY (fun y ↦ M y i j) x

/-- Commutator $[X, Y] = X Y - Y X$ of two $3 \times 3$ real matrices. -/
@[expose]
def matComm (X Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  X * Y - Y * X

/-- Definitional unfolding of `matPartialX`. -/
theorem matPartialX_def (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialX M x = Matrix.of fun i j ↦ MinimalSurface.partialX (fun y ↦ M y i j) x := by rfl

/-- Definitional unfolding of `matPartialY`. -/
theorem matPartialY_def (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialY M x = Matrix.of fun i j ↦ MinimalSurface.partialY (fun y ↦ M y i j) x := by rfl

/-- Definitional unfolding of `matComm`. -/
theorem matComm_def (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X Y = X * Y - Y * X := by rfl

/-- Entrywise evaluation of `matPartialX`. -/
@[simp, grind =]
theorem matPartialX_apply (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) (i j : Fin 3) :
    matPartialX M x i j = MinimalSurface.partialX (fun y ↦ M y i j) x := by rfl

/-- Entrywise evaluation of `matPartialY`. -/
@[simp, grind =]
theorem matPartialY_apply (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) (i j : Fin 3) :
    matPartialY M x i j = MinimalSurface.partialY (fun y ↦ M y i j) x := by rfl

/-- Entrywise evaluation of `matComm`. -/
@[simp, grind =]
theorem matComm_apply (X Y : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matComm X Y i j = (X * Y) i j - (Y * X) i j := by rfl

/-- `matPartialX` vanishes on constant matrix fields. -/
@[simp]
theorem matPartialX_const (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialX (fun _ ↦ C) x = 0 := by
  ext i j; simp

/-- `matPartialY` vanishes on constant matrix fields. -/
@[simp]
theorem matPartialY_const (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialY (fun _ ↦ C) x = 0 := by
  ext i j; simp

/-- `matPartialX` commutes with negation unconditionally. -/
@[simp]
theorem matPartialX_neg (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialX (fun y ↦ -M y) x = -matPartialX M x := by
  ext i j
  change MinimalSurface.partialX (-(fun y ↦ M y i j)) x = _
  simp

/-- `matPartialY` commutes with negation unconditionally. -/
@[simp]
theorem matPartialY_neg (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialY (fun y ↦ -M y) x = -matPartialY M x := by
  ext i j
  change MinimalSurface.partialY (-(fun y ↦ M y i j)) x = _
  simp

/-- `matPartialX` commutes with constant scalar multiplication unconditionally. -/
@[simp]
theorem matPartialX_const_smul (c : ℝ) (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialX (fun y ↦ c • M y) x = c • matPartialX M x := by
  ext i j
  simp [Matrix.smul_apply]

/-- `matPartialY` commutes with constant scalar multiplication unconditionally. -/
@[simp]
theorem matPartialY_const_smul (c : ℝ) (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialY (fun y ↦ c • M y) x = c • matPartialY M x := by
  ext i j
  simp [Matrix.smul_apply]

/-- `matPartialX` commutes with matrix transpose. -/
theorem matPartialX_transpose (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialX (fun y ↦ (M y)ᵀ) x = (matPartialX M x)ᵀ := by
  ext i j; rfl

/-- `matPartialY` commutes with matrix transpose. -/
theorem matPartialY_transpose (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    matPartialY (fun y ↦ (M y)ᵀ) x = (matPartialY M x)ᵀ := by
  ext i j; rfl

/-- Local germ congruence for `matPartialX`. -/
theorem matPartialX_congr_nhds {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (h : M =ᶠ[𝓝 x] N) : matPartialX M x = matPartialX N x := by
  ext i j
  exact MinimalSurface.partialX_congr_nhds (h.mono fun _ hy ↦ congrFun (congrFun hy i) j)

/-- Local germ congruence for `matPartialY`. -/
theorem matPartialY_congr_nhds {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (h : M =ᶠ[𝓝 x] N) : matPartialY M x = matPartialY N x := by
  ext i j
  exact MinimalSurface.partialY_congr_nhds (h.mono fun _ hy ↦ congrFun (congrFun hy i) j)

/-- Additivity of `matPartialX` under entrywise differentiability at `x`. -/
theorem matPartialX_add {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialX (fun y ↦ M y + N y) x = matPartialX M x + matPartialX N x := by
  ext i j
  exact MinimalSurface.partialX_add (hM i j) (hN i j)

/-- Additivity of `matPartialY` under entrywise differentiability at `x`. -/
theorem matPartialY_add {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialY (fun y ↦ M y + N y) x = matPartialY M x + matPartialY N x := by
  ext i j
  exact MinimalSurface.partialY_add (hM i j) (hN i j)

/-- Subtractivity of `matPartialX` under entrywise differentiability at `x`. -/
theorem matPartialX_sub {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialX (fun y ↦ M y - N y) x = matPartialX M x - matPartialX N x := by
  ext i j
  exact MinimalSurface.partialX_sub (hM i j) (hN i j)

/-- Subtractivity of `matPartialY` under entrywise differentiability at `x`. -/
theorem matPartialY_sub {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialY (fun y ↦ M y - N y) x = matPartialY M x - matPartialY N x := by
  ext i j
  exact MinimalSurface.partialY_sub (hM i j) (hN i j)

private lemma hasDerivAt_coordX (x : ℝ²) :
    HasDerivAt (fun t : ℝ ↦ toLp 2 ![t, x 1]) (EuclideanSpace.single 0 1) (x 0) := by
  let e₀ : ℝ² := EuclideanSpace.single 0 1
  let e₁ : ℝ² := EuclideanSpace.single 1 1
  have hfun : (fun t : ℝ ↦ toLp 2 ![t, x 1]) = fun t ↦ t • e₀ + x 1 • e₁ := by
    ext t i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun]
  simpa only [one_smul] using ((hasDerivAt_id' (x 0)).smul_const e₀).add_const (x 1 • e₁)

private lemma hasDerivAt_coordY (x : ℝ²) :
    HasDerivAt (fun t : ℝ ↦ toLp 2 ![x 0, t]) (EuclideanSpace.single 1 1) (x 1) := by
  let e₀ : ℝ² := EuclideanSpace.single 0 1
  let e₁ : ℝ² := EuclideanSpace.single 1 1
  have hfun : (fun t : ℝ ↦ toLp 2 ![x 0, t]) = fun t ↦ x 0 • e₀ + t • e₁ := by
    ext t i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun]
  simpa only [one_smul] using ((hasDerivAt_id' (x 1)).smul_const e₁).const_add (x 0 • e₀)

private lemma hasDerivAt_sliceX {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun t : ℝ ↦ u (toLp 2 ![t, x 1])) (MinimalSurface.partialX u x) (x 0) := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [MinimalSurface.partialX_def]
  exact (show HasFDerivAt u (fderiv ℝ u x) (toLp 2 ![x 0, x 1]) from
    hpt.symm ▸ hu.hasFDerivAt).comp_hasDerivAt (x 0) (hasDerivAt_coordX x)

private lemma hasDerivAt_sliceY {u : ℝ² → ℝ} {x : ℝ²} (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun t : ℝ ↦ u (toLp 2 ![x 0, t])) (MinimalSurface.partialY u x) (x 1) := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [MinimalSurface.partialY_def]
  exact (show HasFDerivAt u (fderiv ℝ u x) (toLp 2 ![x 0, x 1]) from
    hpt.symm ▸ hu.hasFDerivAt).comp_hasDerivAt (x 1) (hasDerivAt_coordY x)

/-- Scalar product rule for `MinimalSurface.partialX`. -/
theorem partialX_mul {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    MinimalSurface.partialX (fun y ↦ f y * g y) x =
      MinimalSurface.partialX f x * g x + f x * MinimalSurface.partialX g x := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  refine MinimalSurface.partialX_eq_of_hasDerivAt (hf.fun_mul hg) ?_
  exact ((hasDerivAt_sliceX hf).mul (hasDerivAt_sliceX hg)).congr_deriv (by simp only [hpt])

/-- Scalar product rule for `MinimalSurface.partialY`. -/
theorem partialY_mul {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    MinimalSurface.partialY (fun y ↦ f y * g y) x =
      MinimalSurface.partialY f x * g x + f x * MinimalSurface.partialY g x := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  refine MinimalSurface.partialY_eq_of_hasDerivAt (hf.fun_mul hg) ?_
  exact ((hasDerivAt_sliceY hf).mul (hasDerivAt_sliceY hg)).congr_deriv (by simp only [hpt])

/-- Scalar quotient rule for `MinimalSurface.partialX`. -/
theorem partialX_div {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    MinimalSurface.partialX (fun y ↦ f y / g y) x =
      (MinimalSurface.partialX f x * g x - f x * MinimalSurface.partialX g x) / (g x) ^ 2 := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    ((hasDerivAt_inv hg0).differentiableAt.comp x hg)
  have hdiv : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.fun_mul hginv
  refine MinimalSurface.partialX_eq_of_hasDerivAt hdiv ?_
  exact (hasDerivAt_sliceX hf).div (hasDerivAt_sliceX hg) (by rwa [hpt]) |>.congr_deriv
    (by simp only [hpt])

/-- Scalar quotient rule for `MinimalSurface.partialY`. -/
theorem partialY_div {f g : ℝ² → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    MinimalSurface.partialY (fun y ↦ f y / g y) x =
      (MinimalSurface.partialY f x * g x - f x * MinimalSurface.partialY g x) / (g x) ^ 2 := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    ((hasDerivAt_inv hg0).differentiableAt.comp x hg)
  have hdiv : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.fun_mul hginv
  refine MinimalSurface.partialY_eq_of_hasDerivAt hdiv ?_
  exact (hasDerivAt_sliceY hf).div (hasDerivAt_sliceY hg) (by rwa [hpt]) |>.congr_deriv
    (by simp only [hpt])

/-- **Leibniz product rule** for `matPartialX` under entrywise differentiability at `x`:
$(M N)_\alpha = M_\alpha N + M N_\alpha$. -/
theorem matPartialX_mul {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialX (fun y ↦ M y * N y) x =
      matPartialX M x * N x + M x * matPartialX N x := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext k; fin_cases k <;> rfl
  ext i j
  simp only [matPartialX_apply, Matrix.add_apply, Matrix.mul_apply]
  refine MinimalSurface.partialX_eq_of_hasDerivAt
    (DifferentiableAt.fun_sum fun k _ ↦ (hM i k).fun_mul (hN k j)) ?_
  have hd := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_sliceX (hM i k)).mul (hasDerivAt_sliceX (hN k j))
  exact hd.congr_deriv (by simp only [hpt, Finset.sum_add_distrib])

/-- **Leibniz product rule** for `matPartialY` under entrywise differentiability at `x`:
$(M N)_\beta = M_\beta N + M N_\beta$. -/
theorem matPartialY_mul {M N : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matPartialY (fun y ↦ M y * N y) x =
      matPartialY M x * N x + M x * matPartialY N x := by
  have hpt : toLp 2 ![x 0, x 1] = x := by ext k; fin_cases k <;> rfl
  ext i j
  simp only [matPartialY_apply, Matrix.add_apply, Matrix.mul_apply]
  refine MinimalSurface.partialY_eq_of_hasDerivAt
    (DifferentiableAt.fun_sum fun k _ ↦ (hM i k).fun_mul (hN k j)) ?_
  have hd := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_sliceY (hM i k)).mul (hasDerivAt_sliceY (hN k j))
  exact hd.congr_deriv (by simp only [hpt, Finset.sum_add_distrib])

/-- **Schwarz symmetry** for matrix partial derivatives: $(M_\beta)_\alpha = (M_\alpha)_\beta$ at
any point where every entry of $M$ is $C^2$. -/
theorem matPartialX_matPartialY_eq {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ M y i j) x) :
    matPartialX (matPartialY M) x = matPartialY (matPartialX M) x := by
  ext i j
  rw [matPartialX_apply, matPartialY_apply]
  have h1 : (fun y ↦ matPartialY M y i j) = MinimalSurface.partialY (fun y ↦ M y i j) :=
    funext fun y ↦ matPartialY_apply M y i j
  have h2 : (fun y ↦ matPartialX M y i j) = MinimalSurface.partialX (fun y ↦ M y i j) :=
    funext fun y ↦ matPartialX_apply M y i j
  refine (MinimalSurface.partialX_congr_nhds (Filter.EventuallyEq.of_eq h1)).trans ?_
  rw [MinimalSurface.partialX_partialY_eq_partialXY (hM i j), MinimalSurface.partialXY_def]
  exact MinimalSurface.partialY_congr_nhds (Filter.EventuallyEq.of_eq h2.symm)

private def matOfCLM : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    3
    fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖f i j‖₊) ≤
          (3 : NNReal) * ‖f‖₊ := by
        refine Finset.sup_le fun i _ ↦ ?_
        calc
          ∑ j : Fin 3, ‖f i j‖₊ ≤ ∑ _j : Fin 3, ‖f‖₊ :=
            Finset.sum_le_sum fun j _ ↦
              (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)
          _ = (3 : NNReal) * ‖f‖₊ := by simp
      change ‖Matrix.of f‖ ≤ (3 : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup

private lemma matOfCLM_apply (f : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    matOfCLM f i j = f i j := rfl

private lemma hasFDerivAt_matrix_of_entrywise {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    HasFDerivAt M (matOfCLM.comp (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun y ↦ M y i j) x)) x := by
  have hpi : HasFDerivAt (fun y i j ↦ M y i j)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun y ↦ M y i j) x) x :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hM i j).hasFDerivAt
  exact matOfCLM.hasFDerivAt.comp x hpi

/-- Under entrywise differentiability at `x`, `matPartialX M x` coincides with the Fréchet
derivative `fderiv ℝ M x (EuclideanSpace.single 0 1)` with respect to the $L^\infty$ matrix
operator norm. -/
theorem matPartialX_eq_fderiv {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    matPartialX M x = fderiv ℝ M x (EuclideanSpace.single 0 1) := by
  rw [(hasFDerivAt_matrix_of_entrywise hM).fderiv]
  ext i j
  simp [matPartialX_apply, MinimalSurface.partialX_def, matOfCLM_apply]

/-- Under entrywise differentiability at `x`, `matPartialY M x` coincides with the Fréchet
derivative `fderiv ℝ M x (EuclideanSpace.single 1 1)` with respect to the $L^\infty$ matrix
operator norm. -/
theorem matPartialY_eq_fderiv {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    matPartialY M x = fderiv ℝ M x (EuclideanSpace.single 1 1) := by
  rw [(hasFDerivAt_matrix_of_entrywise hM).fderiv]
  ext i j
  simp [matPartialY_apply, MinimalSurface.partialY_def, matOfCLM_apply]

/-- Self-commutator vanishes: $[X, X] = 0$. -/
@[simp]
theorem matComm_self (X : Matrix (Fin 3) (Fin 3) ℝ) : matComm X X = 0 :=
  sub_self (X * X)

/-- Skew-symmetry of the matrix commutator: $[X, Y] = -[Y, X]$. -/
theorem matComm_anticomm (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X Y = -matComm Y X := by
  simp [matComm_def]

/-- Left additivity of `matComm`. -/
theorem matComm_add_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm (X₁ + X₂) Y = matComm X₁ Y + matComm X₂ Y := by
  simp only [matComm_def, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Right additivity of `matComm`. -/
theorem matComm_add_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X (Y₁ + Y₂) = matComm X Y₁ + matComm X Y₂ := by
  simp only [matComm_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Left scalar linearity of `matComm`. -/
@[simp]
theorem matComm_smul_left (c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm (c • X) Y = c • matComm X Y := by
  simp [matComm_def, smul_sub]

/-- Right scalar linearity of `matComm`. -/
@[simp]
theorem matComm_smul_right (c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X (c • Y) = c • matComm X Y := by
  simp [matComm_def, smul_sub]

/-- **Jacobi identity** for the $3 \times 3$ matrix commutator:
$[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0$. -/
theorem matComm_jacobi (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X (matComm Y Z) + matComm Y (matComm Z X) + matComm Z (matComm X Y) = 0 := by
  simp only [matComm_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Derivation form of the Jacobi identity for `matComm`:
$[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]$. -/
theorem matComm_jacobi_deriv (X Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    matComm X (matComm Y Z) = matComm (matComm X Y) Z + matComm Y (matComm X Z) := by
  simp only [matComm_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-! #### Coordinate-wise and product rules for Euclidean vector fields `ℝ² → ℝ³` -/

private lemma differentiableAt_euclidean3_iff {V : ℝ² → ℝ³} {x : ℝ²} :
    DifferentiableAt ℝ V x ↔ ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ (V y).ofLp k) x := by
  refine ⟨fun hV k ↦ ?_, fun hk ↦ ?_⟩
  · let proj : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
    exact (proj.hasFDerivAt.comp x hV.hasFDerivAt).differentiableAt
  · have hfun : V = fun y ↦ ∑ k : Fin 3, (V y).ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      funext y; ext k
      fin_cases k <;> simp [Fin.sum_univ_three]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hk k).smul_const _

/-- Coordinate-wise evaluation of `ParametricSurface.paramTangent V x 0` via `partialX` under
differentiability at `x`. -/
theorem ofLp_paramTangent_zero {V : ℝ² → ℝ³} {x : ℝ²} (hV : DifferentiableAt ℝ V x) (k : Fin 3) :
    (ParametricSurface.paramTangent V x 0).ofLp k =
      MinimalSurface.partialX (fun y ↦ (V y).ofLp k) x := by
  let proj : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
  have hc : HasFDerivAt (fun y ↦ (V y).ofLp k) (proj.comp (fderiv ℝ V x)) x :=
    proj.hasFDerivAt.comp x hV.hasFDerivAt
  rw [MinimalSurface.partialX_def, hc.fderiv, ContinuousLinearMap.comp_apply,
    ← ParametricSurface.paramTangent_def]
  rfl

/-- Coordinate-wise evaluation of `ParametricSurface.paramTangent V x 1` via `partialY` under
differentiability at `x`. -/
theorem ofLp_paramTangent_one {V : ℝ² → ℝ³} {x : ℝ²} (hV : DifferentiableAt ℝ V x) (k : Fin 3) :
    (ParametricSurface.paramTangent V x 1).ofLp k =
      MinimalSurface.partialY (fun y ↦ (V y).ofLp k) x := by
  let proj : ℝ³ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
  have hc : HasFDerivAt (fun y ↦ (V y).ofLp k) (proj.comp (fderiv ℝ V x)) x :=
    proj.hasFDerivAt.comp x hV.hasFDerivAt
  rw [MinimalSurface.partialY_def, hc.fderiv, ContinuousLinearMap.comp_apply,
    ← ParametricSurface.paramTangent_def]
  rfl

/-- Local germ congruence for `ParametricSurface.paramTangent`. -/
theorem paramTangent_congr_nhds {V W : ℝ² → ℝ³} {x : ℝ²} (h : V =ᶠ[𝓝 x] W) (i : Fin 2) :
    ParametricSurface.paramTangent V x i = ParametricSurface.paramTangent W x i := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def, h.fderiv_eq]

/-- `paramTangent` vanishes on constant vector fields. -/
@[simp]
theorem paramTangent_const (c : ℝ³) (x : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (fun _ ↦ c) x i = 0 := by
  rw [ParametricSurface.paramTangent_def, fderiv_const_apply]; rfl

/-- `paramTangent` commutes with negation unconditionally. -/
@[simp]
theorem paramTangent_neg (V : ℝ² → ℝ³) (x : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ -V y) x i = -ParametricSurface.paramTangent V x i := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    show (fun y ↦ -V y) = -V from rfl, fderiv_neg]
  rfl

/-- Additivity of `ParametricSurface.paramTangent` for differentiable vector fields. -/
theorem paramTangent_add {V W : ℝ² → ℝ³} {x : ℝ²}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (i : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ V y + W y) x i =
      ParametricSurface.paramTangent V x i + ParametricSurface.paramTangent W x i := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def, fderiv_fun_add hV hW]
  rfl

/-- Subtractivity of `ParametricSurface.paramTangent` for differentiable vector fields. -/
theorem paramTangent_sub {V W : ℝ² → ℝ³} {x : ℝ²}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (i : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ V y - W y) x i =
      ParametricSurface.paramTangent V x i - ParametricSurface.paramTangent W x i := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def, fderiv_fun_sub hV hW]
  rfl

/-- Unified scalar-vector Leibniz rule for `ParametricSurface.paramTangent`. -/
theorem paramTangent_smul {f : ℝ² → ℝ} {V : ℝ² → ℝ³} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) (i : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ f y • V y) x i =
      fderiv ℝ f x (EuclideanSpace.single i 1) • V x +
        f x • ParametricSurface.paramTangent V x i := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    show (fun y ↦ f y • V y) = f • V from rfl, (hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv]
  simp [add_comm]

/-- **Scalar-vector Leibniz rule** for `ParametricSurface.paramTangent` (`i = 0`):
$(f V)_\alpha = f_\alpha V + f V_\alpha$. -/
theorem paramTangent_smul_zero {f : ℝ² → ℝ} {V : ℝ² → ℝ³} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    ParametricSurface.paramTangent (fun y ↦ f y • V y) x 0 =
      MinimalSurface.partialX f x • V x + f x • ParametricSurface.paramTangent V x 0 := by
  rw [MinimalSurface.partialX_def]
  exact paramTangent_smul hf hV 0

/-- **Scalar-vector Leibniz rule** for `ParametricSurface.paramTangent` (`i = 1`):
$(f V)_\beta = f_\beta V + f V_\beta$. -/
theorem paramTangent_smul_one {f : ℝ² → ℝ} {V : ℝ² → ℝ³} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    ParametricSurface.paramTangent (fun y ↦ f y • V y) x 1 =
      MinimalSurface.partialY f x • V x + f x • ParametricSurface.paramTangent V x 1 := by
  rw [MinimalSurface.partialY_def]
  exact paramTangent_smul hf hV 1

/-- **Inner-product Leibniz rule** for `MinimalSurface.partialX`:
$\partial_\alpha \langle V, W \rangle = \langle V_\alpha, W \rangle + \langle V, W_\alpha \rangle$.
-/
theorem partialX_inner {V W : ℝ² → ℝ³} {x : ℝ²}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    MinimalSurface.partialX (fun y ↦ ⟪V y, W y⟫) x =
      ⟪ParametricSurface.paramTangent V x 0, W x⟫ +
        ⟪V x, ParametricSurface.paramTangent W x 0⟫ := by
  rw [MinimalSurface.partialX_def, (hV.hasFDerivAt.inner ℝ hW.hasFDerivAt).fderiv]
  simp [ParametricSurface.paramTangent_def, add_comm]

/-- **Inner-product Leibniz rule** for `MinimalSurface.partialY`:
$\partial_\beta \langle V, W \rangle = \langle V_\beta, W \rangle + \langle V, W_\beta \rangle$. -/
theorem partialY_inner {V W : ℝ² → ℝ³} {x : ℝ²}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    MinimalSurface.partialY (fun y ↦ ⟪V y, W y⟫) x =
      ⟪ParametricSurface.paramTangent V x 1, W x⟫ +
        ⟪V x, ParametricSurface.paramTangent W x 1⟫ := by
  rw [MinimalSurface.partialY_def, (hV.hasFDerivAt.inner ℝ hW.hasFDerivAt).fderiv]
  simp [ParametricSurface.paramTangent_def, add_comm]

/-- **Cross-product Leibniz rule** for `ParametricSurface.paramTangent`:
$\partial_i (V \times W) = (\partial_i V) \times W + V \times (\partial_i W)$. -/
theorem paramTangent_cross3 {V W : ℝ² → ℝ³} {x : ℝ²}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (i : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ InnerProductGeometry.cross3 (V y) (W y)) x i =
      InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x i) (W x) +
        InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x i) := by
  have hVc := differentiableAt_euclidean3_iff.mp hV
  have hWc := differentiableAt_euclidean3_iff.mp hW
  have hc0 : (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 0) =
      fun y ↦ (V y).ofLp 1 * (W y).ofLp 2 - (V y).ofLp 2 * (W y).ofLp 1 :=
    funext fun y ↦ InnerProductGeometry.cross3_apply_zero (V y) (W y)
  have hc1 : (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 1) =
      fun y ↦ (V y).ofLp 2 * (W y).ofLp 0 - (V y).ofLp 0 * (W y).ofLp 2 :=
    funext fun y ↦ InnerProductGeometry.cross3_apply_one (V y) (W y)
  have hc2 : (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 2) =
      fun y ↦ (V y).ofLp 0 * (W y).ofLp 1 - (V y).ofLp 1 * (W y).ofLp 0 :=
    funext fun y ↦ InnerProductGeometry.cross3_apply_two (V y) (W y)
  have hVW : DifferentiableAt ℝ (fun y ↦ InnerProductGeometry.cross3 (V y) (W y)) x := by
    refine differentiableAt_euclidean3_iff.mpr fun k ↦ ?_
    fin_cases k
    · change DifferentiableAt ℝ (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 0) x
      rw [hc0]; exact ((hVc 1).fun_mul (hWc 2)).fun_sub ((hVc 2).fun_mul (hWc 1))
    · change DifferentiableAt ℝ (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 1) x
      rw [hc1]; exact ((hVc 2).fun_mul (hWc 0)).fun_sub ((hVc 0).fun_mul (hWc 2))
    · change DifferentiableAt ℝ (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 2) x
      rw [hc2]; exact ((hVc 0).fun_mul (hWc 1)).fun_sub ((hVc 1).fun_mul (hWc 0))
  fin_cases i
  · ext k
    change (ParametricSurface.paramTangent (fun y ↦ InnerProductGeometry.cross3 (V y) (W y)) x
        0).ofLp k =
      (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 0) (W x) +
        InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 0)).ofLp k
    rw [ofLp_paramTangent_zero hVW k, PiLp.add_apply]
    fin_cases k
    · change MinimalSurface.partialX
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 0) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 0) (W x)).ofLp 0 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 0)).ofLp 0
      rw [hc0, MinimalSurface.partialX_sub ((hVc 1).fun_mul (hWc 2)) ((hVc 2).fun_mul (hWc 1)),
        partialX_mul (hVc 1) (hWc 2), partialX_mul (hVc 2) (hWc 1),
        InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_zero,
        ofLp_paramTangent_zero hV, ofLp_paramTangent_zero hV,
        ofLp_paramTangent_zero hW, ofLp_paramTangent_zero hW]
      ring
    · change MinimalSurface.partialX
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 1) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 0) (W x)).ofLp 1 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 0)).ofLp 1
      rw [hc1, MinimalSurface.partialX_sub ((hVc 2).fun_mul (hWc 0)) ((hVc 0).fun_mul (hWc 2)),
        partialX_mul (hVc 2) (hWc 0), partialX_mul (hVc 0) (hWc 2),
        InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_one,
        ofLp_paramTangent_zero hV, ofLp_paramTangent_zero hV,
        ofLp_paramTangent_zero hW, ofLp_paramTangent_zero hW]
      ring
    · change MinimalSurface.partialX
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 2) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 0) (W x)).ofLp 2 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 0)).ofLp 2
      rw [hc2, MinimalSurface.partialX_sub ((hVc 0).fun_mul (hWc 1)) ((hVc 1).fun_mul (hWc 0)),
        partialX_mul (hVc 0) (hWc 1), partialX_mul (hVc 1) (hWc 0),
        InnerProductGeometry.cross3_apply_two, InnerProductGeometry.cross3_apply_two,
        ofLp_paramTangent_zero hV, ofLp_paramTangent_zero hV,
        ofLp_paramTangent_zero hW, ofLp_paramTangent_zero hW]
      ring
  · ext k
    change (ParametricSurface.paramTangent (fun y ↦ InnerProductGeometry.cross3 (V y) (W y)) x
        1).ofLp k =
      (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 1) (W x) +
        InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 1)).ofLp k
    rw [ofLp_paramTangent_one hVW k, PiLp.add_apply]
    fin_cases k
    · change MinimalSurface.partialY
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 0) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 1) (W x)).ofLp 0 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 1)).ofLp 0
      rw [hc0, MinimalSurface.partialY_sub ((hVc 1).fun_mul (hWc 2)) ((hVc 2).fun_mul (hWc 1)),
        partialY_mul (hVc 1) (hWc 2), partialY_mul (hVc 2) (hWc 1),
        InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_zero,
        ofLp_paramTangent_one hV, ofLp_paramTangent_one hV,
        ofLp_paramTangent_one hW, ofLp_paramTangent_one hW]
      ring
    · change MinimalSurface.partialY
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 1) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 1) (W x)).ofLp 1 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 1)).ofLp 1
      rw [hc1, MinimalSurface.partialY_sub ((hVc 2).fun_mul (hWc 0)) ((hVc 0).fun_mul (hWc 2)),
        partialY_mul (hVc 2) (hWc 0), partialY_mul (hVc 0) (hWc 2),
        InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_one,
        ofLp_paramTangent_one hV, ofLp_paramTangent_one hV,
        ofLp_paramTangent_one hW, ofLp_paramTangent_one hW]
      ring
    · change MinimalSurface.partialY
          (fun y ↦ (InnerProductGeometry.cross3 (V y) (W y)).ofLp 2) x =
        (InnerProductGeometry.cross3 (ParametricSurface.paramTangent V x 1) (W x)).ofLp 2 +
          (InnerProductGeometry.cross3 (V x) (ParametricSurface.paramTangent W x 1)).ofLp 2
      rw [hc2, MinimalSurface.partialY_sub ((hVc 0).fun_mul (hWc 1)) ((hVc 1).fun_mul (hWc 0)),
        partialY_mul (hVc 0) (hWc 1), partialY_mul (hVc 1) (hWc 0),
        InnerProductGeometry.cross3_apply_two, InnerProductGeometry.cross3_apply_two,
        ofLp_paramTangent_one hV, ofLp_paramTangent_one hV,
        ofLp_paramTangent_one hW, ofLp_paramTangent_one hW]
      ring

end MatrixAndVectorCalculus

end Papers.arxiv_2406_05997
