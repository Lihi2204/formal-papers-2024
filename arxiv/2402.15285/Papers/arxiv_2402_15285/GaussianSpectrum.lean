module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_15285.Defs
public import Papers.arxiv_2402_15285.LinearOperators
public import Papers.arxiv_2402_15285.NonlinearOperators
public import Papers.arxiv_2402_15285.ProjectionRetraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2402_15285.FTTRankBounds

/-!
# Spectrum and Stiffness Bounds for Gaussian Linearized HJB Operators

Formalization of the discrete linearized Hamilton–Jacobi–Bellman (HJB) operator at quadratic
(zero-mean Gaussian) potentials on degree-$\le 2$ orthonormal Legendre tensor spaces, its
diagonal-covariance mode decomposition, complete point spectrum, explicit eigenvectors, spectral
upper bounds, and boundary-case counterexamples for `arXiv:2402.15285v1`. All results in this
module are proved unconditionally from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_15285.halfQuadForm`,
  `Papers.arxiv_2402_15285.gradVec_halfQuadForm_of_isSymm`,
  `Papers.arxiv_2402_15285.linearizedHJB_halfQuadForm_rhs_of_isSymm`.
* `Papers.arxiv_2402_15285.gaussFirstDerivMat`, `Papers.arxiv_2402_15285.monomialCoordMulMat`,
  `Papers.arxiv_2402_15285.legendreCoordMulMat`, `Papers.arxiv_2402_15285.gaussianGradBilinOp`,
  `Papers.arxiv_2402_15285.polyEval_gaussianGradBilinOp_of_halfQuadForm`.
* `Papers.arxiv_2402_15285.monomialDiagStiffMat`,
  `Papers.arxiv_2402_15285.legendreDiagStiffMat`,
  `Papers.arxiv_2402_15285.diagGaussianStiffnessOp`,
  `Papers.arxiv_2402_15285.discreteLinOp_add_two_proj_linNonLin_eq_diagGaussianStiffnessOp`.
* `Papers.arxiv_2402_15285.hasEigenvalue_legendreDiagStiffMat_iff`,
  `Papers.arxiv_2402_15285.principalModeEigenvector`,
  `Papers.arxiv_2402_15285.finrank_ker_legendreDiagStiffMat_half`,
  `Papers.arxiv_2402_15285.outerProd_eigenvector_diagGaussianStiffnessOp`,
  `Papers.arxiv_2402_15285.hasEigenvalue_diagGaussianStiffnessOp_iff`.
* `Papers.arxiv_2402_15285.maxAbsDiagGaussianEigenvalue`,
  `Papers.arxiv_2402_15285.abs_eigenvalue_diagGaussianStiffnessOp_le`,
  `Papers.arxiv_2402_15285.maxAbsDiagGaussianEigenvalue_eq_two_sum_abs_iff`,
  `Papers.arxiv_2402_15285.errata_diagGaussian_mixed_sign_two`.

## Source correspondence

* `08_Appendix.tex` (`arXiv:2402.15285v1`),
  Subsection `\label{app:eigenvalues}` (lines 403–460).
* `04_Solver.tex` (`arXiv:2402.15285v1`),
  `\eqref{eq:stifness_op}` and Gaussian eigenvalue upper bound (lines 139–148).

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in `08_Appendix.tex` lines
425 and 455–460: (i) extraneous $T_{i,2}^{-1}$ / trailing $T_{i,2}$ typos in lines 425 and 457;
(ii) nilpotent Jordan degeneracy at the SPD parameter $a_{ii} = 1/2$ where $1 - 2a_{ii} = 0$ and
$\dim \ker H_i = 2 < 3$ (`finrank_ker_legendreDiagStiffMat_half`); and (iii) strictness of the
upper bound $2\sum_{i=1}^d |1 - 2a_{ii}|$ relative to the exact spectral radius when $1 - 2a_{ii}$
changes sign across modes (`errata_diagGaussian_mixed_sign_two`).
-/

public section

namespace Papers.arxiv_2402_15285

open Finset Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Quadratic Potentials, Univariate Mode Matrices, and Bilinear Gradient Operator -/

/-- Half-quadratic potential $g(x) = \frac{1}{2} x^\intercal A x$ for
$A \in \mathbb{R}^{d\times d}$. -/
noncomputable def halfQuadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x))

/-- Unapplied definitional formula for `halfQuadForm`. -/
theorem halfQuadForm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    halfQuadForm A = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) := by rfl

/-- Pointwise evaluation of `halfQuadForm`. -/
@[simp] theorem halfQuadForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    halfQuadForm A x = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) := by rfl

/-- Every half-quadratic potential belongs to `polySpace a b deg` when `∀ i, a i < b i` and
`∀ i, 2 ≤ deg i`. -/
theorem halfQuadForm_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {deg : Fin d → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (A : Matrix (Fin d) (Fin d) ℝ) :
    halfQuadForm A ∈ polySpace a b deg :=
  (polySpace a b deg).smul_mem (1 / 2 : ℝ) (quadraticForm_mem_polySpace hab hdeg A)

private lemma hasDerivAt_update_coord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (s : ℝ) (k : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t k) (if k = i then 1 else 0) s := by
  by_cases hki : k = i
  · subst hki; simpa only [Function.update_self, ↓reduceIte] using hasDerivAt_id' s
  · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using hasDerivAt_const s (x k)

/-- Coordinate partial derivative of `halfQuadForm A` for an arbitrary matrix $A$. -/
theorem partialDeriv_halfQuadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (i : Fin d) :
    partialDeriv i (halfQuadForm A) x = (1 / 2 : ℝ) * ((A *ᵥ x) i + (Aᵀ *ᵥ x) i) := by
  have hu := hasDerivAt_update_coord x i (x i)
  have hinner : ∀ k : Fin d,
      HasDerivAt (fun t : ℝ ↦ ∑ l : Fin d, A k l * Function.update x i t l) (A k i) (x i) :=
    fun k ↦ by simpa [ite_and] using
      HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ (hu l).const_mul (A k l)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hu k).mul (hinner k)
  simp only [Function.update_eq_self, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hfn : (fun s ↦ halfQuadForm A (Function.update x i s)) = fun s ↦ (1 / 2 : ℝ) *
      ∑ k : Fin d, Function.update x i s k * ∑ l : Fin d, A k l * Function.update x i s l := by
    ext s; simp [halfQuadForm_apply, dotProduct, Matrix.mulVec]
  have hdr : (∑ l : Fin d, A i l * x l) + (∑ k : Fin d, x k * A k i) =
      (A *ᵥ x) i + (Aᵀ *ᵥ x) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [partialDeriv_def, hfn, ← hdr]
  exact (hsum.const_mul (1 / 2 : ℝ)).deriv

/-- For symmetric $A$, $\partial_{x_i} (\frac{1}{2} x^\intercal A x) = (Ax)_i$. -/
theorem partialDeriv_halfQuadForm_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (x : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (halfQuadForm A) x = (A *ᵥ x) i := by
  rw [partialDeriv_halfQuadForm, hA.eq]; ring

/-- Spatial gradient $\nabla g(x) = Ax$ for $g(x) = \frac{1}{2} x^\intercal A x$ with symmetric
$A$. -/
theorem gradVec_halfQuadForm_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x : Fin d → ℝ) : (gradVec (halfQuadForm A) x).ofLp = A *ᵥ x := by
  ext i; exact partialDeriv_halfQuadForm_of_isSymm hA x i

/-- Euclidean gradient inner product $\langle \nabla g(x), \nabla v(x) \rangle =
(Ax) \cdot \nabla v(x) = \sum_{i,j} a_{ij} x_j \partial_{x_i} v(x)$ for symmetric $A$. -/
theorem inner_gradVec_halfQuadForm_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ⟪gradVec (halfQuadForm A) x, gradVec v x⟫_ℝ = (A *ᵥ x) ⬝ᵥ (gradVec v x).ofLp ∧
      ⟪gradVec (halfQuadForm A) x, gradVec v x⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, A i j * x j * partialDeriv i v x := by
  have hdot : ⟪gradVec (halfQuadForm A) x, gradVec v x⟫_ℝ = (A *ᵥ x) ⬝ᵥ (gradVec v x).ofLp := by
    rw [inner_gradVec]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [partialDeriv_halfQuadForm_of_isSymm hA, gradVec_ofLp_apply]
  exact ⟨hdot, hdot.trans (by simp only [dotProduct, Matrix.mulVec, gradVec_ofLp_apply, sum_mul])⟩

/-- Continuous linearized HJB right-hand side around $g(x) = \frac{1}{2} x^\intercal A x$ for
symmetric $A$: $\mathrm{Lin}(v) - 2\langle \nabla g, \nabla v \rangle + \|\nabla g\|_2^2 =
x \cdot \nabla v + \Delta v - 2\langle Ax, \nabla v \rangle + \langle Ax, Ax \rangle$. -/
theorem linearizedHJB_halfQuadForm_rhs_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbLin v x - 2 * ⟪gradVec (halfQuadForm A) x, gradVec v x⟫_ℝ +
        ‖gradVec (halfQuadForm A) x‖ ^ 2 =
      x ⬝ᵥ (gradVec v x).ofLp + laplacian v x - 2 * ((A *ᵥ x) ⬝ᵥ (gradVec v x).ofLp) +
        (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  have hx : ⟪WithLp.toLp 2 x, gradVec v x⟫_ℝ = x ⬝ᵥ (gradVec v x).ofLp := by
    rw [inner_toLp_gradVec]; rfl
  have hnorm : ‖gradVec (halfQuadForm A) x‖ ^ 2 = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [norm_gradVec_sq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [partialDeriv_halfQuadForm_of_isSymm hA, sq]
  rw [hjbLin_def, hx, (inner_gradVec_halfQuadForm_of_isSymm hA v x).1, hnorm]; ring

/-- Degree-$2$ univariate orthonormal Legendre first-derivative matrix
$P_i = T_{i,2}^{-1} M_d^i T_{i,2} \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def gaussFirstDerivMat (a₀ b₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  legendreFirstDerivMat a₀ b₀ 2

/-- Definitional formula for `gaussFirstDerivMat`. -/
theorem gaussFirstDerivMat_def (a₀ b₀ : ℝ) :
    gaussFirstDerivMat a₀ b₀ = legendreFirstDerivMat a₀ b₀ 2 := by rfl

/-- Explicit entries of `monomialFirstDerivMat 2`: $(0, 1) \mapsto 1$, $(1, 2) \mapsto 2$, and
$0$ elsewhere. -/
theorem monomialFirstDerivMat_two_apply (β α : Fin 3) :
    monomialFirstDerivMat 2 β α =
      if β = 0 ∧ α = 1 then 1 else if β = 1 ∧ α = 2 then 2 else 0 := by
  fin_cases β <;> fin_cases α <;> simp [monomialFirstDerivMat_apply]

/-- Degree-$2$ univariate monomial coordinate-multiplication shift matrix with subdiagonal entries
$(1, 0) \mapsto 1$ and $(2, 1) \mapsto 1$, and $0$ elsewhere. -/
def monomialCoordMulMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun β α ↦ if α.1 + 1 = β.1 then 1 else 0

/-- Definitional formula for `monomialCoordMulMat`. -/
theorem monomialCoordMulMat_def :
    monomialCoordMulMat = Matrix.of fun β α ↦ if α.1 + 1 = β.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `monomialCoordMulMat`. -/
@[simp] theorem monomialCoordMulMat_apply (β α : Fin 3) :
    monomialCoordMulMat β α = if α.1 + 1 = β.1 then 1 else 0 := by rfl

/-- Degree-$2$ univariate orthonormal Legendre coordinate-multiplication matrix
$X_j = T_{j,2}^{-1} M_x^j T_{j,2} \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def legendreCoordMulMat (a₀ b₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialCoordMulMat * legendreToMonomialMat a₀ b₀ 2

/-- Definitional formula for `legendreCoordMulMat`. -/
theorem legendreCoordMulMat_def (a₀ b₀ : ℝ) :
    legendreCoordMulMat a₀ b₀ =
      (legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialCoordMulMat * legendreToMonomialMat a₀ b₀ 2 := by
  rfl

/-- Matrix product identity $M_x^i M_d^i = M_{xd}^i = \mathrm{diag}(0, 1, 2)$ in the degree-$2$
monomial basis. -/
theorem monomialCoordMulMat_mul_monomialFirstDerivMat :
    monomialCoordMulMat * monomialFirstDerivMat 2 = monomialEulerMat 2 := by
  ext β α; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases β <;> fin_cases α <;>
    simp [monomialCoordMulMat_apply, monomialFirstDerivMat_apply, monomialEulerMat_apply]

/-- Same-mode product identity $X_i P_i = T_{i,2}^{-1} M_{xd}^i T_{i,2}$ when $a_0 < b_0$. -/
theorem legendreCoordMulMat_mul_gaussFirstDerivMat {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    legendreCoordMulMat a₀ b₀ * gaussFirstDerivMat a₀ b₀ =
      (legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialEulerMat 2 * legendreToMonomialMat a₀ b₀ 2 := by
  let T := legendreToMonomialMat a₀ b₀ 2
  calc legendreCoordMulMat a₀ b₀ * gaussFirstDerivMat a₀ b₀
      = T⁻¹ * monomialCoordMulMat * (T * T⁻¹) * monomialFirstDerivMat 2 * T := by
        simp only [legendreCoordMulMat_def, gaussFirstDerivMat_def, legendreFirstDerivMat_def,
          T, Matrix.mul_assoc]
    _ = T⁻¹ * (monomialCoordMulMat * monomialFirstDerivMat 2) * T := by
        rw [legendreToMonomialMat_mul_inv hab 2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = T⁻¹ * monomialEulerMat 2 * T := by rw [monomialCoordMulMat_mul_monomialFirstDerivMat]

private lemma coord_mul_sum_monomial_of_quad_eq_zero {m : Fin 3 → ℝ} (hm : m 2 = 0) (x : ℝ) :
    x * (∑ α : Fin 3, m α * x ^ α.1) = ∑ β : Fin 3, (monomialCoordMulMat *ᵥ m) β * x ^ β.1 := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.mulVec,
    dotProduct, monomialCoordMulMat_apply, hm]; norm_num; ring

/-- Multiplying a univariate Legendre expansion whose quadratic monomial coefficient vanishes by
$x$ transforms its Legendre coefficients via `legendreCoordMulMat a₀ b₀`. -/
theorem coord_mul_sum_orthonormalLegendre_of_quad_eq_zero {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {c : Fin 3 → ℝ} (hc : (legendreToMonomialMat a₀ b₀ 2 *ᵥ c) 2 = 0) (x : ℝ) :
    x * (∑ α : Fin 3, c α * orthonormalLegendre a₀ b₀ α.1 x) =
      ∑ β : Fin 3, (legendreCoordMulMat a₀ b₀ *ᵥ c) β * orthonormalLegendre a₀ b₀ β.1 x := by
  rw [sum_orthonormalLegendre_eq_sum_monomial hab 2 c, coord_mul_sum_monomial_of_quad_eq_zero hc,
    sum_monomial_eq_sum_orthonormalLegendre hab 2]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [legendreCoordMulMat_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private noncomputable def modeSliceCoeff {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d)
    (C : ((j : Fin d) → Fin (n j + 1)) → ℝ) (x : Fin d → ℝ) (α_i : Fin (n i + 1)) : ℝ :=
  let e := Equiv.piSplitAt i (fun j : Fin d ↦ Fin (n j + 1))
  ∑ rest : (j : {j : Fin d // j ≠ i}) → Fin (n j.1 + 1),
    C (e.symm (α_i, rest)) *
      ∏ j ∈ Finset.univ.erase i, orthonormalLegendre (a j) (b j) (e.symm (0, rest) j).1 (x j)

private lemma polyEval_update_eq_sum_modeSliceCoeff {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (i : Fin d) (C : ((j : Fin d) → Fin (n j + 1)) → ℝ) (x : Fin d → ℝ) (s : ℝ) :
    polyEval a b n C (Function.update x i s) = ∑ α_i : Fin (n i + 1),
      modeSliceCoeff a b n i C x α_i * orthonormalLegendre (a i) (b i) α_i.1 s := by
  let e := Equiv.piSplitAt i (fun j : Fin d ↦ Fin (n j + 1))
  rw [polyEval_def, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α_i _ ↦ ?_
  simp only [modeSliceCoeff, Finset.sum_mul]; refine Finset.sum_congr rfl fun rest _ ↦ ?_
  rw [mul_assoc]; congr 1
  rw [tensorLegendre_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show e.symm (α_i, rest) i = α_i by simp [e], Function.update_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [e, Equiv.piSplitAt, Finset.ne_of_mem_erase hj]

private lemma polyEval_modeEndo_eq_sum_modeSliceCoeff {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (i : Fin d) (M : Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℝ)
    (C : ((j : Fin d) → Fin (n j + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (Matrix.modeEndo i M C) x = ∑ β_i : Fin (n i + 1),
      (M *ᵥ modeSliceCoeff a b n i C x) β_i * orthonormalLegendre (a i) (b i) β_i.1 (x i) := by
  let e := Equiv.piSplitAt i (fun j : Fin d ↦ Fin (n j + 1))
  rw [polyEval_def, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β_i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, modeSliceCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rest _ ↦ ?_
  rw [Matrix.modeEndo_apply, show e.symm (β_i, rest) i = β_i by simp [e], tensorLegendre_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show e.symm (β_i, rest) i = β_i by simp [e], Finset.sum_mul]
  refine Finset.sum_congr rfl fun α_i _ ↦ ?_
  have hC : C (Function.update (e.symm (β_i, rest)) i α_i) = C (e.symm (α_i, rest)) :=
    congr_arg C (funext fun j ↦ by obtain rfl | hj := eq_or_ne j i <;> simp [e, Equiv.piSplitAt, *])
  have hP : (∏ j ∈ Finset.univ.erase i, orthonormalLegendre (a j) (b j)
        (e.symm (β_i, rest) j).1 (x j)) =
      ∏ j ∈ Finset.univ.erase i, orthonormalLegendre (a j) (b j) (e.symm (0, rest) j).1 (x j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [e, Equiv.piSplitAt, Finset.ne_of_mem_erase hj]
  change M β_i α_i * C (Function.update (e.symm (β_i, rest)) i α_i) * _ =
    M β_i α_i * (C (e.symm (α_i, rest)) * _) * _
  rw [hC, hP]; ring

/-- Multivariate discrete bilinear gradient operator
$\bm{M} = \sum_{i,j=1}^d a_{ij} (I \otimes \dots \otimes X_j \otimes \dots \otimes I)
(I \otimes \dots \otimes P_i \otimes \dots \otimes I)$ on $\mathbb{R}^{3^d}$. -/
noncomputable def gaussianGradBilinOp {d : ℕ} (a b : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (((i : Fin d) → Fin 3) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin 3) → ℝ) :=
  ∑ i : Fin d, ∑ j : Fin d, A i j •
    ((Matrix.modeEndoLinearMap j (legendreCoordMulMat (a j) (b j))).comp
      (Matrix.modeEndoLinearMap i (gaussFirstDerivMat (a i) (b i))))

/-- Definitional formula for `gaussianGradBilinOp`. -/
theorem gaussianGradBilinOp_def {d : ℕ} (a b : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    gaussianGradBilinOp a b A = ∑ i : Fin d, ∑ j : Fin d, A i j •
      ((Matrix.modeEndoLinearMap j (legendreCoordMulMat (a j) (b j))).comp
        (Matrix.modeEndoLinearMap i (gaussFirstDerivMat (a i) (b i)))) := by rfl

/-- Evaluation of `gaussianGradBilinOp` in terms of `Matrix.modeEndo`. -/
@[simp] theorem gaussianGradBilinOp_apply {d : ℕ} (a b : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : ((i : Fin d) → Fin 3) → ℝ) :
    gaussianGradBilinOp a b A C = ∑ i : Fin d, ∑ j : Fin d, A i j •
      Matrix.modeEndo j (legendreCoordMulMat (a j) (b j))
        (Matrix.modeEndo i (gaussFirstDerivMat (a i) (b i)) C) := by simp [gaussianGradBilinOp]

private lemma quad_coeff_eq_zero_of_affine {m : Fin 3 → ℝ} {u₀ u₁ : ℝ}
    (h : ∀ s : ℝ, (∑ α : Fin 3, m α * s ^ α.1) = u₀ + u₁ * s) : m 2 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 hm1; linarith

/-- For any coefficient tensor $\bm{C} \in \mathbb{R}^{3^d}$ representing a homogeneous quadratic
form $v_{\bm{C}}(x) = \frac{1}{2} x^\intercal \hat{C} x$, `gaussianGradBilinOp a b A` satisfies
$\langle Ax, \nabla v_{\bm{C}}(x) \rangle = v_{\bm{M}\bm{C}}(x)$ for all $x \in \mathbb{R}^d$. -/
theorem polyEval_gaussianGradBilinOp_of_halfQuadForm {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (A Chat : Matrix (Fin d) (Fin d) ℝ) {C : ((i : Fin d) → Fin 3) → ℝ}
    (hC : ∀ x : Fin d → ℝ, polyEval a b (fun _ ↦ 2) C x = halfQuadForm Chat x)
    (x : Fin d → ℝ) :
    (A *ᵥ x) ⬝ᵥ (gradVec (polyEval a b (fun _ ↦ 2) C) x).ofLp =
      polyEval a b (fun _ ↦ 2) (gaussianGradBilinOp a b A C) x := by
  have hfun : polyEval a b (fun _ ↦ 2) C = halfQuadForm Chat := funext hC
  have hmode : ∀ i j : Fin d, x j * partialDeriv i (polyEval a b (fun _ ↦ 2) C) x =
      polyEval a b (fun _ ↦ 2) (Matrix.modeEndo j (legendreCoordMulMat (a j) (b j))
        (Matrix.modeEndo i (gaussFirstDerivMat (a i) (b i)) C)) x := fun i j ↦ by
    let D := Matrix.modeEndo i (gaussFirstDerivMat (a i) (b i)) C
    have hD : polyEval a b (fun _ ↦ 2) D = partialDeriv i (halfQuadForm Chat) := by
      rw [← hfun, partialDeriv_polyEval_eq hab (fun _ ↦ 2) i C, discretePartialOp_apply,
        ← gaussFirstDerivMat_def]
    let c := modeSliceCoeff a b (fun _ ↦ 2) j D x
    have hc2 : (legendreToMonomialMat (a j) (b j) 2 *ᵥ c) 2 = 0 := by
      refine quad_coeff_eq_zero_of_affine
        (u₀ := (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase j, (Chat i k + Chatᵀ i k) * x k)
        (u₁ := (1 / 2 : ℝ) * (Chat i j + Chatᵀ i j)) fun s ↦ ?_
      rw [← sum_orthonormalLegendre_eq_sum_monomial (hab j) 2 c s,
        ← polyEval_update_eq_sum_modeSliceCoeff a b (fun _ ↦ 2) j D x s, hD,
        partialDeriv_halfQuadForm]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Chat i k * Function.update x j s k)
          (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ Chatᵀ i k * Function.update x j s k)
          (Finset.mem_univ j), Function.update_self]
      have h1 : (∑ k ∈ Finset.univ.erase j, Chat i k * Function.update x j s k) =
          ∑ k ∈ Finset.univ.erase j, Chat i k * x k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have h2 : (∑ k ∈ Finset.univ.erase j, Chatᵀ i k * Function.update x j s k) =
          ∑ k ∈ Finset.univ.erase j, Chatᵀ i k * x k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have h3 : (∑ k ∈ Finset.univ.erase j, Chat i k * x k) +
          (∑ k ∈ Finset.univ.erase j, Chatᵀ i k * x k) =
          ∑ k ∈ Finset.univ.erase j, (Chat i k + Chatᵀ i k) * x k := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2]
      calc (1 / 2 : ℝ) * (Chat i j * s + (∑ k ∈ Finset.univ.erase j, Chat i k * x k) +
            (Chatᵀ i j * s + ∑ k ∈ Finset.univ.erase j, Chatᵀ i k * x k))
          = (1 / 2 : ℝ) * (((∑ k ∈ Finset.univ.erase j, Chat i k * x k) +
              ∑ k ∈ Finset.univ.erase j, Chatᵀ i k * x k) + (Chat i j + Chatᵀ i j) * s) := by ring
        _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.univ.erase j, (Chat i k + Chatᵀ i k) * x k) +
              (1 / 2 : ℝ) * (Chat i j + Chatᵀ i j) * s := by rw [h3]; ring
    have hxj := polyEval_update_eq_sum_modeSliceCoeff a b (fun _ ↦ 2) j D x (x j)
    rw [Function.update_eq_self] at hxj
    rw [hfun, ← hD, hxj, coord_mul_sum_orthonormalLegendre_of_quad_eq_zero (hab j) hc2 (x j),
      polyEval_modeEndo_eq_sum_modeSliceCoeff a b (fun _ ↦ 2) j
        (legendreCoordMulMat (a j) (b j)) D x]
  simp only [dotProduct, Matrix.mulVec, gradVec_ofLp_apply, Finset.sum_mul]
  change _ = polyEvalLinearMap a b (fun _ ↦ 2) (gaussianGradBilinOp a b A C) x
  rw [gaussianGradBilinOp_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact congr_arg (A i j * ·) (hmode i j)

/-! ### 2. Diagonal Covariance Specialization and Stiffness Operator Agreement -/

/-- When $A = \mathrm{diag}(a_{ii})$ is diagonal and `∀ i, a i < b i`, `gaussianGradBilinOp`
reduces to $\sum_{i=1}^d a_{ii} (I \otimes \dots \otimes T_{i,2}^{-1} M_{xd}^i T_{i,2} \otimes
\dots \otimes I)$. -/
theorem gaussianGradBilinOp_diagonal {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (diagA : Fin d → ℝ) :
    gaussianGradBilinOp a b (Matrix.diagonal diagA) =
      ∑ i : Fin d, diagA i • Matrix.modeEndoLinearMap i
        ((legendreToMonomialMat (a i) (b i) 2)⁻¹ * monomialEulerMat 2 *
          legendreToMonomialMat (a i) (b i) 2) := by
  refine LinearMap.ext fun C ↦ ?_
  rw [gaussianGradBilinOp_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne' _ hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [Matrix.diagonal_apply_eq, Matrix.modeEndo_modeEndo_same,
    legendreCoordMulMat_mul_gaussFirstDerivMat (hab i)]

private lemma euler_sum_orthonormalLegendre {a₀ b₀ : ℝ} (hab : a₀ < b₀) (n : ℕ)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    x * deriv (fun s : ℝ ↦ ∑ α : Fin (n + 1), c α * orthonormalLegendre a₀ b₀ α.1 s) x =
      ∑ β : Fin (n + 1), (((legendreToMonomialMat a₀ b₀ n)⁻¹ * monomialEulerMat n *
        legendreToMonomialMat a₀ b₀ n) *ᵥ c) β * orthonormalLegendre a₀ b₀ β.1 x := by
  rw [funext (sum_orthonormalLegendre_eq_sum_monomial hab n c), euler_sum_monomial,
    sum_monomial_eq_sum_orthonormalLegendre hab n]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- In the diagonal case $A = \mathrm{diag}(a_{ii})$, `gaussianGradBilinOp` represents
$\langle Ax, \nabla v_{\bm{C}}(x) \rangle$ for **every** tensor $\bm{C} \in \mathbb{R}^{3^d}$
(without restricting $v_{\bm{C}}$ to homogeneous quadratics). -/
theorem polyEval_gaussianGradBilinOp_diagonal {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (diagA : Fin d → ℝ) (C : ((i : Fin d) → Fin 3) → ℝ) (x : Fin d → ℝ) :
    (Matrix.diagonal diagA *ᵥ x) ⬝ᵥ (gradVec (polyEval a b (fun _ ↦ 2) C) x).ofLp =
      polyEval a b (fun _ ↦ 2) (gaussianGradBilinOp a b (Matrix.diagonal diagA) C) x := by
  rw [gaussianGradBilinOp_diagonal hab]
  change _ = polyEvalLinearMap a b (fun _ ↦ 2) _ x
  rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
  simp only [dotProduct, Matrix.mulVec_diagonal, gradVec_ofLp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, Matrix.modeEndoLinearMap_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc]; congr 1
  rw [partialDeriv_def, funext (polyEval_update_eq_sum_modeSliceCoeff a b (fun _ ↦ 2) i C x),
    euler_sum_orthonormalLegendre (hab i) 2 (modeSliceCoeff a b (fun _ ↦ 2) i C x) (x i)]
  exact (polyEval_modeEndo_eq_sum_modeSliceCoeff a b (fun _ ↦ 2) i _ C x).symm

/-- Univariate monomial stiffness matrix
$M_{dd}^i + (1 - 2a_{ii}) M_{xd}^i \in \mathbb{R}^{3\times 3}$. -/
def monomialDiagStiffMat (a_ii : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  monomialSecondDerivMat 2 + (1 - 2 * a_ii) • monomialEulerMat 2

/-- Definitional formula for `monomialDiagStiffMat`. -/
theorem monomialDiagStiffMat_def (a_ii : ℝ) :
    monomialDiagStiffMat a_ii = monomialSecondDerivMat 2 + (1 - 2 * a_ii) • monomialEulerMat 2 := by
  rfl

/-- Explicit entry formula for `monomialDiagStiffMat a_ii`: $(0, 2) \mapsto 2$,
$(1, 1) \mapsto 1 - 2a_{ii}$, $(2, 2) \mapsto 2(1 - 2a_{ii})$, and $0$ elsewhere. -/
theorem monomialDiagStiffMat_apply_eq (a_ii : ℝ) (β α : Fin 3) :
    monomialDiagStiffMat a_ii β α =
      if β = 0 ∧ α = 2 then 2 else if β = 1 ∧ α = 1 then 1 - 2 * a_ii
      else if β = 2 ∧ α = 2 then 2 * (1 - 2 * a_ii) else 0 := by
  fin_cases β <;> fin_cases α <;>
    simp [monomialDiagStiffMat_def, monomialSecondDerivMat_apply, monomialEulerMat_apply]
  ring

private lemma monomialDiagStiffMat_mulVec (a_ii : ℝ) (w : Fin 3 → ℝ) :
    monomialDiagStiffMat a_ii *ᵥ w =
      ![2 * w 2, (1 - 2 * a_ii) * w 1, 2 * (1 - 2 * a_ii) * w 2] := by
  ext β; fin_cases β <;> simp [Matrix.mulVec, dotProduct, monomialDiagStiffMat_apply_eq]

/-- Univariate orthonormal Legendre stiffness matrix
$H_i = T_{i,2}^{-1} (M_{dd}^i + (1 - 2a_{ii}) M_{xd}^i) T_{i,2} \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def legendreDiagStiffMat (a₀ b₀ a_ii : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialDiagStiffMat a_ii * legendreToMonomialMat a₀ b₀ 2

/-- Definitional formula for `legendreDiagStiffMat`. -/
theorem legendreDiagStiffMat_def (a₀ b₀ a_ii : ℝ) :
    legendreDiagStiffMat a₀ b₀ a_ii =
      (legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialDiagStiffMat a_ii *
        legendreToMonomialMat a₀ b₀ 2 := by rfl

/-- Decomposition $H_i = D_i - 2a_{ii} T_{i,2}^{-1} M_{xd}^i T_{i,2}$. -/
theorem legendreDiagStiffMat_eq_sub (a₀ b₀ a_ii : ℝ) :
    legendreDiagStiffMat a₀ b₀ a_ii = legendreLinMat a₀ b₀ 2 - (2 * a_ii) •
      ((legendreToMonomialMat a₀ b₀ 2)⁻¹ * monomialEulerMat 2 *
        legendreToMonomialMat a₀ b₀ 2) := by
  have hmid : monomialDiagStiffMat a_ii =
      (monomialSecondDerivMat 2 + monomialEulerMat 2) - (2 * a_ii) • monomialEulerMat 2 := by
    ext β α
    simp only [monomialDiagStiffMat_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [legendreDiagStiffMat_def, hmid, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, legendreLinMat_def]

/-- Full multivariate discrete Gaussian stiffness operator
$\sum_{i=1}^d I \otimes \dots \otimes H_i \otimes \dots \otimes I$ on $\mathbb{R}^{3^d}$. -/
noncomputable def diagGaussianStiffnessOp {d : ℕ} (a b diagA : Fin d → ℝ) :
    (((i : Fin d) → Fin 3) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin 3) → ℝ) :=
  ∑ i : Fin d, Matrix.modeEndoLinearMap i (legendreDiagStiffMat (a i) (b i) (diagA i))

/-- Definitional formula for `diagGaussianStiffnessOp`. -/
theorem diagGaussianStiffnessOp_def {d : ℕ} (a b diagA : Fin d → ℝ) :
    diagGaussianStiffnessOp a b diagA =
      ∑ i : Fin d, Matrix.modeEndoLinearMap i (legendreDiagStiffMat (a i) (b i) (diagA i)) := by
  rfl

/-- Evaluation of `diagGaussianStiffnessOp` as a sum of single-mode contractions. -/
@[simp] theorem diagGaussianStiffnessOp_apply {d : ℕ} (a b diagA : Fin d → ℝ)
    (C : ((i : Fin d) → Fin 3) → ℝ) :
    diagGaussianStiffnessOp a b diagA C =
      ∑ i : Fin d, Matrix.modeEndo i (legendreDiagStiffMat (a i) (b i) (diagA i)) C := by
  simp [diagGaussianStiffnessOp]

/-- Operator decomposition $\sum_{i=1}^d I \otimes \dots \otimes H_i \otimes \dots \otimes I =
\bm{L} - 2\bm{M}$ for diagonal covariance $A = \mathrm{diag}(a_{ii})$ when `∀ i, a i < b i`. -/
theorem diagGaussianStiffnessOp_eq_sub {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (diagA : Fin d → ℝ) :
    diagGaussianStiffnessOp a b diagA = discreteLinOp a b (fun _ ↦ 2) -
      (2 : ℝ) • gaussianGradBilinOp a b (Matrix.diagonal diagA) := by
  have hmode_sub : ∀ (i : Fin d) (P Q : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ),
      Matrix.modeEndoLinearMap i (P - s • Q) =
        (Matrix.modeEndoLinearMap (Θ := fun _ : Fin d ↦ Fin 3) i P :
            (((j : Fin d) → Fin 3) → ℝ) →ₗ[ℝ] (((j : Fin d) → Fin 3) → ℝ)) -
          s • Matrix.modeEndoLinearMap i Q := fun i P Q s ↦ LinearMap.ext fun C ↦ by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.modeEndoLinearMap_apply,
      Matrix.modeEndoLinearMap_apply, Matrix.modeEndoLinearMap_apply]; ext α
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.modeEndo_apply, Matrix.sub_apply,
      Matrix.smul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [diagGaussianStiffnessOp_def, gaussianGradBilinOp_diagonal hab, Finset.smul_sum]
  change (∑ i : Fin d, Matrix.modeEndoLinearMap i (legendreDiagStiffMat (a i) (b i) (diagA i))) =
    (∑ i : Fin d, discreteLinModeOp a b (fun _ ↦ 2) i) - _
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [legendreDiagStiffMat_eq_sub, hmode_sub, smul_smul]; rfl

/-- Exact agreement between the projected discrete HJB stiffness operator
$\bm{H}_{\bm{B}} = \bm{L} + 2\bm{P}\bm{N}\!\!\bm{L}_{\bm{B}}$ at the Legendre coefficient tensor
$\bm{B}$ of $g(x) = \frac{1}{2} x^\intercal \mathrm{diag}(a_{ii}) x$ and
`diagGaussianStiffnessOp a b diagA` across the degree-$\le 2$ tensor space $\mathbb{R}^{3^d}$. -/
theorem discreteLinOp_add_two_proj_linNonLin_eq_diagGaussianStiffnessOp {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (diagA : Fin d → ℝ) :
    let B := l2LegendreCoeff a b (fun _ ↦ 2) (halfQuadForm (Matrix.diagonal diagA))
    discreteLinOp a b (fun _ ↦ 2) +
        (2 : ℝ) • ((discreteProjOp (fun _ : Fin d ↦ (by decide : 2 ≤ 2 * 2))).comp
          (discreteLinNonLinOp a b (fun _ ↦ 2) B)) =
      diagGaussianStiffnessOp a b diagA := by
  intro B
  have hB : polyEval a b (fun _ ↦ 2) B = halfQuadForm (Matrix.diagonal diagA) :=
    polyEval_l2LegendreCoeff_of_mem_polySpace hab (fun _ ↦ 2)
      (halfQuadForm_mem_polySpace hab (fun _ ↦ le_rfl) (Matrix.diagonal diagA))
  have hsym : (Matrix.diagonal diagA).IsSymm := Matrix.isSymm_diagonal diagA
  refine LinearMap.ext fun C ↦ polyEval_injective hab (fun _ ↦ 2) ?_
  have hnl : polyEval a b (fun _ ↦ 2 * 2) (discreteLinNonLinOp a b (fun _ ↦ 2) B C) =
      polyEval a b (fun _ ↦ 2) (-gaussianGradBilinOp a b (Matrix.diagonal diagA) C) := by
    ext x
    rw [← neg_inner_gradVec_polyEval_eq hab (fun _ ↦ 2) B C x, hB,
      (inner_gradVec_halfQuadForm_of_isSymm hsym _ x).1,
      polyEval_gaussianGradBilinOp_diagonal hab diagA C x, polyEval_neg]
  have hproj : polyEval a b (fun _ ↦ 2)
      (discreteProjOp (fun _ : Fin d ↦ (by decide : 2 ≤ 2 * 2))
        (discreteLinNonLinOp a b (fun _ ↦ 2) B C)) =
      polyEval a b (fun _ ↦ 2) (-gaussianGradBilinOp a b (Matrix.diagonal diagA) C) := by
    rw [← polyProjOp_polyEval_eq hab (fun _ : Fin d ↦ (by decide : 2 ≤ 2 * 2)), hnl,
      polyProjOp_polyEval_self hab (fun _ ↦ 2)]
  rw [diagGaussianStiffnessOp_eq_sub hab]; ext x
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, polyEval_add, polyEval_smul, polyEval_sub, polyEval_smul,
    congr_fun hproj x, polyEval_neg]; ring

/-! ### 3. Point Spectrum, Eigenvectors, Nilpotent Degeneracy, and Spectral Radius -/

private lemma fin3_eq_or (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private noncomputable def monomialModeEigenvector (a_ii : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => if a_ii = 1 / 2 then ![1, 0, 0] else ![(1 - 2 * a_ii)⁻¹, 0, 1]

private lemma monomialModeEigenvector_ne_zero (a_ii : ℝ) (k : Fin 3) :
    monomialModeEigenvector a_ii k ≠ 0 := by
  fin_cases k
  · exact fun h ↦ one_ne_zero (congr_fun h 0)
  · exact fun h ↦ one_ne_zero (congr_fun h 1)
  · dsimp [monomialModeEigenvector]; split_ifs
    · exact fun h ↦ one_ne_zero (congr_fun h 0)
    · exact fun h ↦ one_ne_zero (congr_fun h 2)

private lemma monomialDiagStiffMat_mulVec_modeEigenvector (a_ii : ℝ) (k : Fin 3) :
    monomialDiagStiffMat a_ii *ᵥ monomialModeEigenvector a_ii k =
      (![0, 1 - 2 * a_ii, 2 * (1 - 2 * a_ii)] k) • monomialModeEigenvector a_ii k := by
  fin_cases k
  · ext β; fin_cases β <;> simp [monomialModeEigenvector, monomialDiagStiffMat_mulVec]
  · ext β; fin_cases β <;> simp [monomialModeEigenvector, monomialDiagStiffMat_mulVec]
  · dsimp [monomialModeEigenvector]; split_ifs with ha
    · subst ha; ext β; fin_cases β <;> simp [monomialDiagStiffMat_mulVec]
    · have h12 : 1 - 2 * a_ii ≠ 0 := fun h0 ↦ ha (by linarith)
      ext β; fin_cases β
      · simp only [monomialDiagStiffMat_mulVec, Fin.zero_eta, Fin.isValue, Matrix.cons_val,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_inv_cancel₀ h12, mul_one]
      · simp [monomialDiagStiffMat_mulVec]
      · simp [monomialDiagStiffMat_mulVec]

/-- Univariate constant-mode eigenvector $T_{i,2}^{-1}(1, 0, 0)^\intercal$ of `legendreDiagStiffMat`
for eigenvalue $0$. -/
noncomputable def zeroModeEigenvector (a₀ b₀ : ℝ) : Fin 3 → ℝ :=
  (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![1, 0, 0]

/-- Definitional formula for `zeroModeEigenvector`. -/
theorem zeroModeEigenvector_def (a₀ b₀ : ℝ) :
    zeroModeEigenvector a₀ b₀ = (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![1, 0, 0] := by rfl

/-- Univariate linear-mode eigenvector $T_{i,2}^{-1}(0, 1, 0)^\intercal$ of `legendreDiagStiffMat`
for eigenvalue $1 - 2a_{ii}$. -/
noncomputable def linearModeEigenvector (a₀ b₀ : ℝ) : Fin 3 → ℝ :=
  (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![0, 1, 0]

/-- Definitional formula for `linearModeEigenvector`. -/
theorem linearModeEigenvector_def (a₀ b₀ : ℝ) :
    linearModeEigenvector a₀ b₀ = (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![0, 1, 0] := by rfl

/-- Univariate principal-mode eigenvector
$\hat{v}_i = T_{i,2}^{-1}((1 - 2a_{ii})^{-1}, 0, 1)^\intercal$ of `legendreDiagStiffMat` for
eigenvalue $2(1 - 2a_{ii})$ when $a_{ii} \neq 1/2$. -/
noncomputable def principalModeEigenvector (a₀ b₀ a_ii : ℝ) : Fin 3 → ℝ :=
  (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![(1 - 2 * a_ii)⁻¹, 0, 1]

/-- Definitional formula for `principalModeEigenvector`. -/
theorem principalModeEigenvector_def (a₀ b₀ a_ii : ℝ) :
    principalModeEigenvector a₀ b₀ a_ii =
      (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ ![(1 - 2 * a_ii)⁻¹, 0, 1] := by rfl

private lemma inv_legendreToMonomialMat_mulVec_ne_zero {a₀ b₀ : ℝ} (hab : a₀ < b₀) {w : Fin 3 → ℝ}
    (hw : w ≠ 0) : (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ w ≠ 0 := fun h0 ↦ hw <| by
  calc w = (legendreToMonomialMat a₀ b₀ 2 * (legendreToMonomialMat a₀ b₀ 2)⁻¹) *ᵥ w := by
        rw [legendreToMonomialMat_mul_inv hab 2, Matrix.one_mulVec]
    _ = legendreToMonomialMat a₀ b₀ 2 *ᵥ ((legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ w) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

private lemma legendreDiagStiffMat_mulVec_inv_mulVec {a₀ b₀ : ℝ} (hab : a₀ < b₀) (a_ii : ℝ)
    (w : Fin 3 → ℝ) :
    legendreDiagStiffMat a₀ b₀ a_ii *ᵥ ((legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ w) =
      (legendreToMonomialMat a₀ b₀ 2)⁻¹ *ᵥ (monomialDiagStiffMat a_ii *ᵥ w) := by
  let T := legendreToMonomialMat a₀ b₀ 2
  calc legendreDiagStiffMat a₀ b₀ a_ii *ᵥ (T⁻¹ *ᵥ w)
      = (T⁻¹ * monomialDiagStiffMat a_ii * (T * T⁻¹)) *ᵥ w := by
        rw [legendreDiagStiffMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = T⁻¹ *ᵥ (monomialDiagStiffMat a_ii *ᵥ w) := by
        rw [legendreToMonomialMat_mul_inv hab 2, Matrix.mul_one, Matrix.mulVec_mulVec]

/-- `zeroModeEigenvector` is nonzero and satisfies $H_i v = 0$ whenever $a_0 < b_0$. -/
theorem zeroModeEigenvector_spec {a₀ b₀ : ℝ} (hab : a₀ < b₀) (a_ii : ℝ) :
    zeroModeEigenvector a₀ b₀ ≠ 0 ∧
      legendreDiagStiffMat a₀ b₀ a_ii *ᵥ zeroModeEigenvector a₀ b₀ =
        (0 : ℝ) • zeroModeEigenvector a₀ b₀ := by
  have hm : (![1, 0, 0] : Fin 3 → ℝ) = monomialModeEigenvector a_ii 0 := rfl
  refine ⟨by rw [zeroModeEigenvector_def, hm]
             exact inv_legendreToMonomialMat_mulVec_ne_zero hab
               (monomialModeEigenvector_ne_zero a_ii 0), ?_⟩
  rw [zeroModeEigenvector_def, legendreDiagStiffMat_mulVec_inv_mulVec hab, hm,
    monomialDiagStiffMat_mulVec_modeEigenvector a_ii 0, Matrix.mulVec_smul]; rfl

/-- `linearModeEigenvector` is nonzero and satisfies $H_i v = (1 - 2a_{ii}) v$ whenever
$a_0 < b_0$. -/
theorem linearModeEigenvector_spec {a₀ b₀ : ℝ} (hab : a₀ < b₀) (a_ii : ℝ) :
    linearModeEigenvector a₀ b₀ ≠ 0 ∧
      legendreDiagStiffMat a₀ b₀ a_ii *ᵥ linearModeEigenvector a₀ b₀ =
        (1 - 2 * a_ii) • linearModeEigenvector a₀ b₀ := by
  have hm : (![0, 1, 0] : Fin 3 → ℝ) = monomialModeEigenvector a_ii 1 := rfl
  refine ⟨by rw [linearModeEigenvector_def, hm]
             exact inv_legendreToMonomialMat_mulVec_ne_zero hab
               (monomialModeEigenvector_ne_zero a_ii 1), ?_⟩
  rw [linearModeEigenvector_def, legendreDiagStiffMat_mulVec_inv_mulVec hab, hm,
    monomialDiagStiffMat_mulVec_modeEigenvector a_ii 1, Matrix.mulVec_smul]; rfl

/-- For $a_0 < b_0$ and $a_{ii} \neq 1/2$, `principalModeEigenvector` is nonzero and satisfies
$H_i \hat{v}_i = 2(1 - 2a_{ii}) \hat{v}_i$. -/
theorem principalModeEigenvector_spec {a₀ b₀ a_ii : ℝ} (hab : a₀ < b₀) (ha : a_ii ≠ 1 / 2) :
    principalModeEigenvector a₀ b₀ a_ii ≠ 0 ∧
      legendreDiagStiffMat a₀ b₀ a_ii *ᵥ principalModeEigenvector a₀ b₀ a_ii =
        (2 * (1 - 2 * a_ii)) • principalModeEigenvector a₀ b₀ a_ii := by
  have hm : monomialModeEigenvector a_ii 2 = ![(1 - 2 * a_ii)⁻¹, 0, 1] := by
    dsimp [monomialModeEigenvector]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ha
  refine ⟨by rw [principalModeEigenvector_def, ← hm]
             exact inv_legendreToMonomialMat_mulVec_ne_zero hab
               (monomialModeEigenvector_ne_zero a_ii 2), ?_⟩
  rw [principalModeEigenvector_def, legendreDiagStiffMat_mulVec_inv_mulVec hab, ← hm,
    monomialDiagStiffMat_mulVec_modeEigenvector a_ii 2, Matrix.mulVec_smul]; rfl

/-- Exact point spectrum $\sigma(H_i) = \{0, 1 - 2a_{ii}, 2(1 - 2a_{ii})\}$ of
`legendreDiagStiffMat a₀ b₀ a_ii` for $a_0 < b_0$ and **all** $a_{ii} \in \mathbb{R}$. -/
theorem hasEigenvalue_legendreDiagStiffMat_iff {a₀ b₀ : ℝ} (hab : a₀ < b₀) (a_ii μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (legendreDiagStiffMat a₀ b₀ a_ii)) μ ↔
      μ = 0 ∨ μ = 1 - 2 * a_ii ∨ μ = 2 * (1 - 2 * a_ii) := by
  let T := legendreToMonomialMat a₀ b₀ 2
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    rcases hv with ⟨hv_eq, hv_ne⟩
    let w := T *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| by
      calc v = (T⁻¹ * T) *ᵥ v := by rw [inv_mul_legendreToMonomialMat hab 2, Matrix.one_mulVec]
        _ = T⁻¹ *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hw_eq : monomialDiagStiffMat a_ii *ᵥ w = μ • w := by
      calc monomialDiagStiffMat a_ii *ᵥ (T *ᵥ v)
          = ((T * T⁻¹) * monomialDiagStiffMat a_ii * T) *ᵥ v := by
            rw [legendreToMonomialMat_mul_inv hab 2, Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = T *ᵥ (legendreDiagStiffMat a₀ b₀ a_ii *ᵥ v) := by
            simp only [legendreDiagStiffMat_def, T, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = μ • w := by rw [hv_eq, Matrix.mulVec_smul]
    by_cases hw2 : w 2 ≠ 0
    · right; right; have h2 := congr_fun hw_eq 2
      simp only [monomialDiagStiffMat_mulVec, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h2
      exact (mul_right_cancel₀ hw2 h2).symm
    · push Not at hw2
      by_cases hw1 : w 1 ≠ 0
      · right; left; have h1 := congr_fun hw_eq 1
        simp only [monomialDiagStiffMat_mulVec, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h1
        exact (mul_right_cancel₀ hw1 h1).symm
      · push Not at hw1; left
        have hw0 : w 0 ≠ 0 := fun hw0 ↦ hw_ne (by ext β; fin_cases β <;> simp [hw0, hw1, hw2])
        have h0 := congr_fun hw_eq 0
        simp only [monomialDiagStiffMat_mulVec, hw2, mul_zero, Matrix.cons_val_zero,
          Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right hw0
  · intro hμ
    have hex : ∃ k : Fin 3, μ = ![0, 1 - 2 * a_ii, 2 * (1 - 2 * a_ii)] k := by
      rcases hμ with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨k, rfl⟩ := hex
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := T⁻¹ *ᵥ monomialModeEigenvector a_ii k) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    refine ⟨?_,
      inv_legendreToMonomialMat_mulVec_ne_zero hab (monomialModeEigenvector_ne_zero a_ii k)⟩
    rw [legendreDiagStiffMat_mulVec_inv_mulVec hab,
      monomialDiagStiffMat_mulVec_modeEigenvector a_ii k, Matrix.mulVec_smul]

/-- At $a_{ii} = 1/2$, `legendreDiagStiffMat a₀ b₀ (1 / 2)` is nonzero whenever $a_0 < b_0$. -/
theorem legendreDiagStiffMat_half_ne_zero {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    legendreDiagStiffMat a₀ b₀ (1 / 2) ≠ 0 := by
  let T := legendreToMonomialMat a₀ b₀ 2; intro h0
  have hm0 : monomialDiagStiffMat (1 / 2) = 0 := by
    calc monomialDiagStiffMat (1 / 2)
        = (T * T⁻¹) * monomialDiagStiffMat (1 / 2) * (T * T⁻¹) := by
          rw [legendreToMonomialMat_mul_inv hab 2, Matrix.one_mul, Matrix.mul_one]
      _ = T * legendreDiagStiffMat a₀ b₀ (1 / 2) * T⁻¹ := by
          simp only [legendreDiagStiffMat_def, T, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have h02 := congr_fun (congr_fun hm0 0) 2
  simp [monomialDiagStiffMat_apply_eq] at h02

/-- At $a_{ii} = 1/2$, `legendreDiagStiffMat a₀ b₀ (1 / 2)` satisfies $H_i^2 = 0$. -/
theorem legendreDiagStiffMat_half_mul_self {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    legendreDiagStiffMat a₀ b₀ (1 / 2) * legendreDiagStiffMat a₀ b₀ (1 / 2) = 0 := by
  let T := legendreToMonomialMat a₀ b₀ 2
  have hsq : monomialDiagStiffMat (1 / 2) * monomialDiagStiffMat (1 / 2) = 0 := by
    ext β α; fin_cases β <;> fin_cases α <;> simp [Matrix.mul_apply, monomialDiagStiffMat_apply_eq]
  calc legendreDiagStiffMat a₀ b₀ (1 / 2) * legendreDiagStiffMat a₀ b₀ (1 / 2)
      = T⁻¹ * monomialDiagStiffMat (1 / 2) * (T * T⁻¹) * monomialDiagStiffMat (1 / 2) * T := by
        simp only [legendreDiagStiffMat_def, T, Matrix.mul_assoc]
    _ = T⁻¹ * (monomialDiagStiffMat (1 / 2) * monomialDiagStiffMat (1 / 2)) * T := by
        rw [legendreToMonomialMat_mul_inv hab 2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsq, Matrix.mul_zero, Matrix.zero_mul]

/-- At $a_{ii} = 1/2$, $\dim \ker H_i = 2 < 3$, so $H_i$ has geometric multiplicity $2$ for its
unique eigenvalue $0$ and is not diagonalizable over $\mathbb{R}$. -/
theorem finrank_ker_legendreDiagStiffMat_half {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (legendreDiagStiffMat a₀ b₀ (1 / 2)))) = 2 := by
  let T := legendreToMonomialMat a₀ b₀ 2
  let emb : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ T⁻¹ *ᵥ ![u 0, u 1, 0]
      map_add' := fun u₁ u₂ ↦ by rw [← Matrix.mulVec_add]; congr 1; ext β; fin_cases β <;> simp
      map_smul' := fun c u ↦ by rw [← Matrix.mulVec_smul]; congr 1; ext β; fin_cases β <;> simp }
  have hemb_ker : ∀ u : Fin 2 → ℝ,
      emb u ∈ LinearMap.ker (Matrix.toLin' (legendreDiagStiffMat a₀ b₀ (1 / 2))) := fun u ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    change legendreDiagStiffMat a₀ b₀ (1 / 2) *ᵥ (T⁻¹ *ᵥ ![u 0, u 1, 0]) = 0
    rw [legendreDiagStiffMat_mulVec_inv_mulVec hab]
    have hm0 : monomialDiagStiffMat (1 / 2) *ᵥ ![u 0, u 1, 0] = 0 := by
      ext β; fin_cases β <;> simp [monomialDiagStiffMat_mulVec]
    rw [hm0, Matrix.mulVec_zero]
  let eKer : (Fin 2 → ℝ) ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toLin' (legendreDiagStiffMat a₀ b₀ (1 / 2))) :=
    { toFun := fun u ↦ ⟨emb u, hemb_ker u⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (emb.map_add u₁ u₂)
      map_smul' := fun c u ↦ Subtype.ext (emb.map_smul c u)
      invFun := fun v ↦ ![(T *ᵥ v.1) 0, (T *ᵥ v.1) 1]
      left_inv := fun u ↦ by
        have hTu : T *ᵥ (emb u) = ![u 0, u 1, 0] := by
          change T *ᵥ (T⁻¹ *ᵥ ![u 0, u 1, 0]) = _
          rw [Matrix.mulVec_mulVec, legendreToMonomialMat_mul_inv hab 2, Matrix.one_mulVec]
        ext j; fin_cases j <;> simp [hTu]
      right_inv := fun ⟨v, hv⟩ ↦ by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
        have hTv : monomialDiagStiffMat (1 / 2) *ᵥ (T *ᵥ v) = 0 := by
          calc monomialDiagStiffMat (1 / 2) *ᵥ (T *ᵥ v)
              = ((T * T⁻¹) * monomialDiagStiffMat (1 / 2) * T) *ᵥ v := by
                rw [legendreToMonomialMat_mul_inv hab 2, Matrix.one_mul, Matrix.mulVec_mulVec]
            _ = T *ᵥ (legendreDiagStiffMat a₀ b₀ (1 / 2) *ᵥ v) := by
                simp only [legendreDiagStiffMat_def, T, Matrix.mul_assoc, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hv, Matrix.mulVec_zero]
        have h2 : (T *ᵥ v) 2 = 0 := by
          have h0 := congr_fun hTv 0
          simp only [monomialDiagStiffMat_mulVec, Matrix.cons_val_zero, Pi.zero_apply] at h0
          linarith
        have hvec : ![(T *ᵥ v) 0, (T *ᵥ v) 1, 0] = T *ᵥ v := by ext β; fin_cases β <;> simp [h2]
        apply Subtype.ext; change T⁻¹ *ᵥ ![(T *ᵥ v) 0, (T *ᵥ v) 1, 0] = v
        rw [hvec, Matrix.mulVec_mulVec, inv_mul_legendreToMonomialMat hab 2, Matrix.one_mulVec] }
  simpa [Module.finrank_fin_fun] using eKer.symm.finrank_eq

/-- If $v_i \in \mathbb{R}^3 \setminus \{0\}$ satisfies $H_i v_i = \lambda_i v_i$ for each $i$,
then $v_1 \otimes \dots \otimes v_d$ is a nonzero eigenvector of `diagGaussianStiffnessOp` with
eigenvalue $\sum_{i=1}^d \lambda_i$. -/
theorem outerProd_eigenvector_diagGaussianStiffnessOp {d : ℕ} (a b diagA lam : Fin d → ℝ)
    {v : Fin d → Fin 3 → ℝ} (hv_ne : ∀ i, v i ≠ 0)
    (hv_eig : ∀ i, legendreDiagStiffMat (a i) (b i) (diagA i) *ᵥ v i = lam i • v i) :
    Matrix.outerProd v ≠ 0 ∧
      diagGaussianStiffnessOp a b diagA (Matrix.outerProd v) =
        (∑ i : Fin d, lam i) • Matrix.outerProd v := by
  choose α hα using fun i ↦ Function.ne_iff.mp (hv_ne i)
  refine ⟨fun h0 ↦ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hα i)
    (by simpa [Matrix.outerProd_apply] using congr_fun h0 α), ?_⟩
  rw [diagGaussianStiffnessOp_apply, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.modeEndo_outerProd, hv_eig i]; ext θ
  simp only [Matrix.outerProd_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ v j (θ j)) (Finset.mem_univ i),
    Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Complete multivariate point spectrum of `diagGaussianStiffnessOp a b diagA` for `∀ i, a i < b i`
and **all** `diagA : Fin d → ℝ` (including `diagA i = 1 / 2`). -/
theorem hasEigenvalue_diagGaussianStiffnessOp_iff {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (diagA : Fin d → ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μ ↔
      ∃ k : Fin d → Fin 3,
        μ = ∑ i : Fin d, ![0, 1 - 2 * diagA i, 2 * (1 - 2 * diagA i)] (k i) := by
  let T : Fin d → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ legendreToMonomialMat (a j) (b j) 2
  let Tinv : Fin d → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ (legendreToMonomialMat (a j) (b j) 2)⁻¹
  let M_all : (((i : Fin d) → Fin 3) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin 3) → ℝ) :=
    ∑ i : Fin d, Matrix.modeEndoLinearMap i (monomialDiagStiffMat (diagA i))
  have hintertwine : ∀ G : ((i : Fin d) → Fin 3) → ℝ,
      Matrix.multilinearContract T (diagGaussianStiffnessOp a b diagA G) =
        M_all (Matrix.multilinearContract T G) := fun G ↦ by
    simp only [diagGaussianStiffnessOp_apply, M_all, LinearMap.sum_apply,
      Matrix.modeEndoLinearMap_apply, Matrix.multilinearContract_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.modeEndo_def, Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract,
      Matrix.multilinearContract_multilinearContract]
    congr 1; ext j β α; obtain rfl | hji := eq_or_ne j i
    · simp only [Matrix.singleModeEndo_same]
      have hmul : T j * legendreDiagStiffMat (a j) (b j) (diagA j) =
          monomialDiagStiffMat (diagA j) * T j := by
        calc T j * legendreDiagStiffMat (a j) (b j) (diagA j)
            = (T j * Tinv j) * monomialDiagStiffMat (diagA j) * T j := by
              simp only [legendreDiagStiffMat_def, T, Tinv, Matrix.mul_assoc]
          _ = monomialDiagStiffMat (diagA j) * T j := by
              rw [legendreToMonomialMat_mul_inv (hab j) 2, Matrix.one_mul]
      exact congr_fun (congr_fun hmul β) α
    · simp [Matrix.singleModeEndo_ne i _ hji]
  constructor
  · intro hμ; obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    rcases hv with ⟨hv_eq, hv_ne⟩
    let w := Matrix.multilinearContract T v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| by
      calc v = Matrix.multilinearContract (fun j ↦ Tinv j * T j) v := by
            simp only [Tinv, T, inv_mul_legendreToMonomialMat (hab _) 2,
              Matrix.multilinearContract_one]
        _ = Matrix.multilinearContract Tinv w :=
            (Matrix.multilinearContract_multilinearContract Tinv T v).symm
        _ = 0 := by rw [hw0, Matrix.multilinearContract_zero]
    have hw_eq : M_all w = μ • w := by
      rw [← hintertwine v, hv_eq, Matrix.multilinearContract_smul]
    let S := Finset.univ.filter fun α : Fin d → Fin 3 ↦ w α ≠ 0
    obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hw_ne
    obtain ⟨γ, hγS, hγmax⟩ := S.exists_max_image (fun α ↦ ∑ i : Fin d, (α i).1)
      ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ α₀, hα₀⟩⟩
    have hwγ : w γ ≠ 0 := (Finset.mem_filter.mp hγS).2
    refine ⟨γ, ?_⟩
    have hval := congr_fun hw_eq γ
    simp only [M_all, LinearMap.sum_apply, Matrix.modeEndoLinearMap_apply, Finset.sum_apply,
      Matrix.modeEndo_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hterm : ∀ i : Fin d,
        (∑ s : Fin 3, monomialDiagStiffMat (diagA i) (γ i) s * w (Function.update γ i s)) =
          (![0, 1 - 2 * diagA i, 2 * (1 - 2 * diagA i)] (γ i)) * w γ := fun i ↦ by
      rcases fin3_eq_or (γ i) with hγi | hγi | hγi
      · have hzero : w (Function.update γ i 2) = 0 := by
          by_contra hne
          have hle := hγmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hlt : (∑ j : Fin d, (γ j).1) < ∑ j : Fin d, (Function.update γ i 2 j).1 := by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (γ j).1) (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ (fun j ↦ (Function.update γ i 2 j).1)
                (Finset.mem_univ i), hγi, Function.update_self]
            have heq : (∑ j ∈ Finset.univ.erase i, (Function.update γ i 2 j).1) =
                ∑ j ∈ Finset.univ.erase i, (γ j).1 :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [heq]; dsimp; omega
          omega
        rw [hγi]; simp [monomialDiagStiffMat_apply_eq, hzero]
      · have hupd : Function.update γ i 1 = γ := by rw [← hγi, Function.update_eq_self]
        rw [hγi]; simp [monomialDiagStiffMat_apply_eq, hupd]
      · have hupd : Function.update γ i 2 = γ := by rw [← hγi, Function.update_eq_self]
        rw [hγi]; simp [monomialDiagStiffMat_apply_eq, hupd]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul] at hval
    exact (mul_right_cancel₀ hwγ hval).symm
  · rintro ⟨k, rfl⟩
    have hv := outerProd_eigenvector_diagGaussianStiffnessOp a b diagA
      (fun i ↦ ![0, 1 - 2 * diagA i, 2 * (1 - 2 * diagA i)] (k i))
      (v := fun i ↦ Tinv i *ᵥ monomialModeEigenvector (diagA i) (k i))
      (fun i ↦ inv_legendreToMonomialMat_mulVec_ne_zero (hab i)
        (monomialModeEigenvector_ne_zero (diagA i) (k i)))
      (fun i ↦ by
        dsimp [Tinv]
        rw [legendreDiagStiffMat_mulVec_inv_mulVec (hab i),
          monomialDiagStiffMat_mulVec_modeEigenvector (diagA i) (k i), Matrix.mulVec_smul])
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv.2, hv.1⟩)

/-- Exact largest absolute eigenvalue
$\max\!\left(2\sum_{i=1}^d \max(1 - 2a_{ii}, 0),\, 2\sum_{i=1}^d \max(2a_{ii} - 1, 0)\right)$
of `diagGaussianStiffnessOp a b diagA`. -/
def maxAbsDiagGaussianEigenvalue {d : ℕ} (diagA : Fin d → ℝ) : ℝ :=
  max (2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0) (2 * ∑ i : Fin d, max (2 * diagA i - 1) 0)

/-- Definitional formula for `maxAbsDiagGaussianEigenvalue`. -/
theorem maxAbsDiagGaussianEigenvalue_def {d : ℕ} (diagA : Fin d → ℝ) :
    maxAbsDiagGaussianEigenvalue diagA =
      max (2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0)
        (2 * ∑ i : Fin d, max (2 * diagA i - 1) 0) := by rfl

private lemma maxAbsDiagGaussianEigenvalue_le_two_sum_abs {d : ℕ} (diagA : Fin d → ℝ) :
    maxAbsDiagGaussianEigenvalue diagA ≤ 2 * ∑ i : Fin d, |1 - 2 * diagA i| := by
  rw [maxAbsDiagGaussianEigenvalue_def, max_le_iff]
  refine ⟨by gcongr with i; exact max_le (le_abs_self _) (abs_nonneg _), ?_⟩
  gcongr with i
  exact max_le (by rw [show 2 * diagA i - 1 = -(1 - 2 * diagA i) by ring]; exact neg_le_abs _)
    (abs_nonneg _)

/-- Every eigenvalue $\mu$ of `diagGaussianStiffnessOp a b diagA` satisfies
$|\mu| \le \mathrm{maxAbsDiagGaussianEigenvalue}(a_{ii})$ when `∀ i, a i < b i`. -/
theorem abs_eigenvalue_diagGaussianStiffnessOp_le_maxAbs {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (diagA : Fin d → ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μ) :
    |μ| ≤ maxAbsDiagGaussianEigenvalue diagA := by
  obtain ⟨k, rfl⟩ := (hasEigenvalue_diagGaussianStiffnessOp_iff hab diagA μ).mp hμ
  have hup : (∑ i : Fin d, ![0, 1 - 2 * diagA i, 2 * (1 - 2 * diagA i)] (k i)) ≤
      2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ max (1 - 2 * diagA i) 0 := le_max_right _ _
    have h1 : 1 - 2 * diagA i ≤ max (1 - 2 * diagA i) 0 := le_max_left _ _
    rcases fin3_eq_or (k i) with hk | hk | hk <;> rw [hk] <;> dsimp <;> linarith
  have hlo : -(2 * ∑ i : Fin d, max (2 * diagA i - 1) 0) ≤
      ∑ i : Fin d, ![0, 1 - 2 * diagA i, 2 * (1 - 2 * diagA i)] (k i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ max (2 * diagA i - 1) 0 := le_max_right _ _
    have h1 : 2 * diagA i - 1 ≤ max (2 * diagA i - 1) 0 := le_max_left _ _
    rcases fin3_eq_or (k i) with hk | hk | hk <;> rw [hk] <;> dsimp <;> linarith
  have hm := le_max_right (2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0)
    (2 * ∑ i : Fin d, max (2 * diagA i - 1) 0)
  rw [maxAbsDiagGaussianEigenvalue_def, abs_le]
  exact ⟨by linarith, hup.trans (le_max_left _ _)⟩

/-- `maxAbsDiagGaussianEigenvalue diagA` is attained as $|\mu|$ by an eigenvalue $\mu$ of
`diagGaussianStiffnessOp a b diagA` whenever `∀ i, a i < b i`. -/
theorem exists_eigenvalue_abs_eq_maxAbsDiagGaussianEigenvalue {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (diagA : Fin d → ℝ) :
    ∃ μ : ℝ, Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μ ∧
      |μ| = maxAbsDiagGaussianEigenvalue diagA := by
  let μpos := 2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0
  let μneg := -(2 * ∑ i : Fin d, max (2 * diagA i - 1) 0)
  have hpos_eig : Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μpos := by
    rw [hasEigenvalue_diagGaussianStiffnessOp_iff hab]
    refine ⟨fun i ↦ if 0 ≤ 1 - 2 * diagA i then 2 else 0, ?_⟩
    dsimp [μpos]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp [max_eq_left hi]
    · push Not at hi; simp [max_eq_right hi.le]
  have hneg_eig : Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μneg := by
    rw [hasEigenvalue_diagGaussianStiffnessOp_iff hab]
    refine ⟨fun i ↦ if 1 - 2 * diagA i ≤ 0 then 2 else 0, ?_⟩
    dsimp [μneg]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp [max_eq_left (show 0 ≤ 2 * diagA i - 1 by linarith)]; ring
    · push Not at hi; simp [max_eq_right (show 2 * diagA i - 1 ≤ 0 by linarith)]
  have hpos_nn : 0 ≤ 2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hneg_nn : 0 ≤ 2 * ∑ i : Fin d, max (2 * diagA i - 1) 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  rcases le_total (2 * ∑ i : Fin d, max (2 * diagA i - 1) 0)
      (2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0) with hle | hle
  · exact ⟨μpos, hpos_eig, by
      rw [abs_of_nonneg hpos_nn, maxAbsDiagGaussianEigenvalue_def, max_eq_left hle]⟩
  · exact ⟨μneg, hneg_eig, by
      rw [abs_neg, abs_of_nonneg hneg_nn, maxAbsDiagGaussianEigenvalue_def, max_eq_right hle]⟩

/-- Global upper bound $|\mu| \le 2 \sum_{i=1}^d |1 - 2a_{ii}|$ on every eigenvalue $\mu$ of
`diagGaussianStiffnessOp a b diagA`. -/
theorem abs_eigenvalue_diagGaussianStiffnessOp_le {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (diagA : Fin d → ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (diagGaussianStiffnessOp a b diagA) μ) :
    |μ| ≤ 2 * ∑ i : Fin d, |1 - 2 * diagA i| :=
  (abs_eigenvalue_diagGaussianStiffnessOp_le_maxAbs hab diagA hμ).trans
    (maxAbsDiagGaussianEigenvalue_le_two_sum_abs diagA)

/-- Necessary and sufficient sign-coherence criterion for $2 \sum_{i=1}^d |1 - 2a_{ii}|$ to equal
`maxAbsDiagGaussianEigenvalue diagA`: either $1 - 2a_{ii} \ge 0$ for all $i$, or
$1 - 2a_{ii} \le 0$ for all $i$. -/
theorem maxAbsDiagGaussianEigenvalue_eq_two_sum_abs_iff {d : ℕ} (diagA : Fin d → ℝ) :
    maxAbsDiagGaussianEigenvalue diagA = 2 * ∑ i : Fin d, |1 - 2 * diagA i| ↔
      (∀ i : Fin d, 0 ≤ 1 - 2 * diagA i) ∨ (∀ i : Fin d, 1 - 2 * diagA i ≤ 0) := by
  constructor
  · intro heq; rw [maxAbsDiagGaussianEigenvalue_def] at heq
    rcases max_choice (2 * ∑ i : Fin d, max (1 - 2 * diagA i) 0)
        (2 * ∑ i : Fin d, max (2 * diagA i - 1) 0) with hmax | hmax
    · left
      have hsum : (∑ i : Fin d, max (1 - 2 * diagA i) 0) = ∑ i : Fin d, |1 - 2 * diagA i| := by
        linarith [heq, hmax]
      have hterm := (Finset.sum_eq_sum_iff_of_le fun i _ ↦
        max_le (le_abs_self (1 - 2 * diagA i)) (abs_nonneg _)).mp hsum
      intro i; have hi := hterm i (Finset.mem_univ i)
      by_contra hlt; push Not at hlt; rw [max_eq_right hlt.le, abs_of_neg hlt] at hi; linarith
    · right
      have hsum : (∑ i : Fin d, max (2 * diagA i - 1) 0) = ∑ i : Fin d, |1 - 2 * diagA i| := by
        linarith [heq, hmax]
      have hterm := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ max_le
        (by rw [show 2 * diagA i - 1 = -(1 - 2 * diagA i) by ring]; exact neg_le_abs _)
        (abs_nonneg _)).mp hsum
      intro i; have hi := hterm i (Finset.mem_univ i)
      by_contra hgt; push Not at hgt
      rw [max_eq_right (show 2 * diagA i - 1 ≤ 0 by linarith), abs_of_pos hgt] at hi; linarith
  · rintro (hpos | hneg) <;> rw [maxAbsDiagGaussianEigenvalue_def]
    · have h1 : (∑ i : Fin d, max (1 - 2 * diagA i) 0) = ∑ i : Fin d, |1 - 2 * diagA i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_left (hpos i), abs_of_nonneg (hpos i)]
      have h2 : (∑ i : Fin d, max (2 * diagA i - 1) 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_right (by linarith [hpos i])
      rw [h1, h2, mul_zero]
      exact max_eq_left (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have h1 : (∑ i : Fin d, max (1 - 2 * diagA i) 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_right (hneg i)
      have h2 : (∑ i : Fin d, max (2 * diagA i - 1) 0) = ∑ i : Fin d, |1 - 2 * diagA i| :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [max_eq_left (show 0 ≤ 2 * diagA i - 1 by linarith [hneg i]),
            abs_of_nonpos (hneg i)]; ring
      rw [h1, h2, mul_zero]
      exact max_eq_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Concrete $2 \times 2$ symmetric positive-definite diagonal Gaussian counterexample
$A = \mathrm{diag}(1/4, 3/4)$ on $[-5, 5]^2$: $A$ is positive definite, the exact largest
absolute eigenvalue of `diagGaussianStiffnessOp` is $1$ (with both $1$ and $-1$ attained), whereas
$2\sum_{i=1}^2 |1 - 2a_{ii}| = 2$, and neither $2$ nor $-2$ is an eigenvalue. -/
theorem errata_diagGaussian_mixed_sign_two :
    let a : Fin 2 → ℝ := fun _ ↦ -5
    let b : Fin 2 → ℝ := fun _ ↦ 5
    let diagA : Fin 2 → ℝ := ![(1 / 4 : ℝ), 3 / 4]
    let H := diagGaussianStiffnessOp a b diagA
    (Matrix.diagonal diagA).PosDef ∧
      maxAbsDiagGaussianEigenvalue diagA = 1 ∧
      Module.End.HasEigenvalue H 1 ∧
      Module.End.HasEigenvalue H (-1) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue H μ → |μ| ≤ 1) ∧
      2 * (∑ i : Fin 2, |1 - 2 * diagA i|) = 2 ∧
      ¬ Module.End.HasEigenvalue H 2 ∧
      ¬ Module.End.HasEigenvalue H (-2) := by
  intro a b diagA H
  have hab : ∀ i : Fin 2, a i < b i := fun _ ↦ by norm_num [a, b]
  have hpd : (Matrix.diagonal diagA).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [diagA]
  have hmax : maxAbsDiagGaussianEigenvalue diagA = 1 := by
    rw [maxAbsDiagGaussianEigenvalue_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [diagA]
  have heig1 : Module.End.HasEigenvalue H 1 :=
    (hasEigenvalue_diagGaussianStiffnessOp_iff hab diagA 1).mpr
      ⟨![2, 0], by rw [Fin.sum_univ_two]; norm_num [diagA]⟩
  have heigm1 : Module.End.HasEigenvalue H (-1) :=
    (hasEigenvalue_diagGaussianStiffnessOp_iff hab diagA (-1)).mpr
      ⟨![0, 2], by rw [Fin.sum_univ_two]; norm_num [diagA]⟩
  have hbound : ∀ μ : ℝ, Module.End.HasEigenvalue H μ → |μ| ≤ 1 := fun μ hμ ↦
    hmax ▸ abs_eigenvalue_diagGaussianStiffnessOp_le_maxAbs hab diagA hμ
  refine ⟨hpd, hmax, heig1, heigm1, hbound, by rw [Fin.sum_univ_two]; norm_num [diagA], ?_, ?_⟩
  · intro h2; have := hbound 2 h2; norm_num at this
  · intro hm2; have := hbound (-2) hm2; norm_num at this

end Papers.arxiv_2402_15285

end
