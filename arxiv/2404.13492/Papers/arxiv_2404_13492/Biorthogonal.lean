module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Matrix-Valued `θ`-Deformed Biorthogonal Polynomials and Bilinear Forms

This module formalizes scalar evaluation and coefficient-wise matrix transpose on matrix
polynomials `(Matrix (Fin p) (Fin p) 𝕜)[X]`, the Bochner-integral `θ`-deformed bilinear form
`⟨f, g⟩_θ^(α)` with respect to `α`-shifted weights `W^(α)(x) = x^α • W(x)`, its bimodule and
quasi-symmetry laws, matrix moment expansions, `θ`-biorthogonality, `GL_p(ℝ)` gauge invariance,
and monomial orthogonality equivalence.

## Main declarations

- `evalMatPoly`, `polyTranspose`: scalar evaluation `f(x)` and coefficient-wise matrix transpose
  `fᵀ(x)` on `(Matrix (Fin p) (Fin p) 𝕜)[X]`.
- `HasIntegrableMoments`, `HasIntegrableZMoments`, `thetaBilinearForm`, `adjacentWeight`,
  `adjacentThetaBilinearForm`: Bochner-integral `θ`-deformed bilinear form `⟨f, g⟩_θ^(α)` with
  weight `W^(α)(x) = x^α W(x)`, left/right bimodule properties, quasi-symmetry
  `⟨X^θ f, g⟩_θ = ⟨f, X g⟩_θ`, and `α`-shift invariance `⟨X f, g⟩_θ^(α) = ⟨f, g⟩_θ^(α + 1)`.
- `matrixMoment`, `deformedMomentMatrix`, `IsThetaBiorthogonal`: `θ`-deformed Hankel/moment
  matrices `(m_{α + i + j θ})`, definition of `θ`-biorthogonality, `GL_p(ℝ)` gauge invariance,
  monic basis expansion (`exists_monic_seq_coeff`, `eq_zero_of_sum_monic_seq_eq_zero`), and
  monomial orthogonality equivalence (`isThetaBiorthogonal_iff_monomial`).

## Source correspondence

- Zheng Wang, Shi-Hao Li, Kang-Ya Lu, and Jian-Qing Sun, *Discrete non-commutative hungry Toda
  lattice and its application in matrix computation* (`arXiv:2404.13492v1`), Section 2 & Section 3.1
  (lines 143–265):
  - Eq. `\eqref{b}` and Proposition 2.1 (`\label{bimodule}`, `\label{qs}`):
    `thetaBilinearForm`, `thetaBilinearForm_left_bimodule`, `thetaBilinearForm_right_bimodule`,
    `thetaBilinearForm_quasi_symm`.
  - Definition 2.2, eq. (2.5), and Section 3.1 eqs. (3.1)–(3.3):
    `IsThetaBiorthogonal`, `matrixMoment`, `deformedMomentMatrix`, `adjacentWeight`,
    `adjacentThetaBilinearForm`, `adjacentThetaBilinearForm_X_mul`, `isThetaBiorthogonal_gauge`,
    `isThetaBiorthogonal_iff_monomial`.
-/

@[expose] public section

namespace Papers.arxiv_2404_13492

open Matrix Polynomial MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Matrix polynomial evaluation and coefficient-wise matrix transpose -/

section MatPoly

variable {p : ℕ} {𝕜 : Type*}

/-- Scalar evaluation `f(x)` of a matrix polynomial `f : (Matrix (Fin p) (Fin p) 𝕜)[X]` at `x : 𝕜`,
substituting the central scalar matrix `algebraMap 𝕜 (Matrix (Fin p) (Fin p) 𝕜) x`. -/
def evalMatPoly [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    Matrix (Fin p) (Fin p) 𝕜 :=
  f.eval₂ (RingHom.id _) (algebraMap 𝕜 (Matrix (Fin p) (Fin p) 𝕜) x)

/-- Definitional expansion of `evalMatPoly`. -/
theorem evalMatPoly_def [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly f x = f.eval₂ (RingHom.id _) (algebraMap 𝕜 (Matrix (Fin p) (Fin p) 𝕜) x) := rfl

private def evalMatPolyHom [CommSemiring 𝕜] (x : 𝕜) :
    (Matrix (Fin p) (Fin p) 𝕜)[X] →+* Matrix (Fin p) (Fin p) 𝕜 :=
  Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap 𝕜 (Matrix (Fin p) (Fin p) 𝕜) x)
    fun A ↦ (Algebra.commutes x A).symm

private lemma evalMatPoly_eq_hom [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly f x = evalMatPolyHom x f := rfl

/-- Evaluation of the zero matrix polynomial vanishes. -/
@[simp, grind =]
theorem evalMatPoly_zero [CommSemiring 𝕜] (x : 𝕜) :
    evalMatPoly (0 : (Matrix (Fin p) (Fin p) 𝕜)[X]) x = 0 :=
  map_zero (evalMatPolyHom x)

/-- Evaluation of the identity matrix polynomial equals `1`. -/
@[simp, grind =]
theorem evalMatPoly_one [CommSemiring 𝕜] (x : 𝕜) :
    evalMatPoly (1 : (Matrix (Fin p) (Fin p) 𝕜)[X]) x = 1 :=
  map_one (evalMatPolyHom x)

/-- Evaluation of a constant matrix polynomial `C A` equals `A`. -/
@[simp, grind =]
theorem evalMatPoly_C [CommSemiring 𝕜] (A : Matrix (Fin p) (Fin p) 𝕜) (x : 𝕜) :
    evalMatPoly (C A) x = A := by
  simp [evalMatPoly_def]

/-- Evaluation of the indeterminate `X` at `x` equals `x • 1`. -/
@[simp, grind =]
theorem evalMatPoly_X [CommSemiring 𝕜] (x : 𝕜) :
    evalMatPoly (X : (Matrix (Fin p) (Fin p) 𝕜)[X]) x = x • 1 := by
  simp [evalMatPoly_def, Algebra.algebraMap_eq_smul_one]

/-- `evalMatPoly` distributes over polynomial addition. -/
@[simp, grind =]
theorem evalMatPoly_add [CommSemiring 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly (f + g) x = evalMatPoly f x + evalMatPoly g x :=
  map_add (evalMatPolyHom x) f g

/-- `evalMatPoly` commutes with negation. -/
@[simp, grind =]
theorem evalMatPoly_neg [CommRing 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly (-f) x = -evalMatPoly f x :=
  map_neg (evalMatPolyHom x) f

/-- `evalMatPoly` distributes over polynomial subtraction. -/
@[simp, grind =]
theorem evalMatPoly_sub [CommRing 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly (f - g) x = evalMatPoly f x - evalMatPoly g x :=
  map_sub (evalMatPolyHom x) f g

/-- `evalMatPoly` preserves matrix-polynomial multiplication. -/
@[simp, grind =]
theorem evalMatPoly_mul [CommSemiring 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly (f * g) x = evalMatPoly f x * evalMatPoly g x :=
  map_mul (evalMatPolyHom x) f g

/-- `evalMatPoly` preserves natural-number powers. -/
@[simp, grind =]
theorem evalMatPoly_pow [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (k : ℕ) (x : 𝕜) :
    evalMatPoly (f ^ k) x = evalMatPoly f x ^ k :=
  map_pow (evalMatPolyHom x) f k

/-- Evaluation of `X ^ k` at `x` equals `x ^ k • 1`. -/
theorem evalMatPoly_X_pow [CommSemiring 𝕜] (k : ℕ) (x : 𝕜) :
    evalMatPoly ((X : (Matrix (Fin p) (Fin p) 𝕜)[X]) ^ k) x = x ^ k • 1 := by
  simp [smul_pow]

/-- Evaluation of a monomial `monomial k A` at `x` equals `x ^ k • A`. -/
@[simp, grind =]
theorem evalMatPoly_monomial [CommSemiring 𝕜] (k : ℕ) (A : Matrix (Fin p) (Fin p) 𝕜) (x : 𝕜) :
    evalMatPoly (monomial k A) x = x ^ k • A := by
  rw [← C_mul_X_pow_eq_monomial, evalMatPoly_mul, evalMatPoly_C, evalMatPoly_X_pow,
    mul_smul_comm, mul_one]

/-- Finite-sum expansion of `evalMatPoly f x` in terms of coefficients `f.coeff i`. -/
theorem evalMatPoly_eq_sum_range [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly f x = ∑ i ∈ Finset.range (f.natDegree + 1), x ^ i • f.coeff i := by
  rw [evalMatPoly_def, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one, smul_pow]

private lemma finset_sum_coeff_aux {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Coefficient-wise matrix transpose `fᵀ(x) = ∑_k (f_k)ᵀ x^k` of a matrix polynomial
`f : (Matrix (Fin p) (Fin p) 𝕜)[X]`. -/
noncomputable def polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    (Matrix (Fin p) (Fin p) 𝕜)[X] :=
  ∑ k ∈ f.support, monomial k (f.coeff k)ᵀ

/-- Definitional expansion of `polyTranspose`. -/
theorem polyTranspose_def [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose f = ∑ k ∈ f.support, monomial k (f.coeff k)ᵀ := rfl

/-- The `n`-th coefficient of `polyTranspose f` is `(f.coeff n)ᵀ`. -/
@[simp, grind =]
theorem coeff_polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (n : ℕ) :
    (polyTranspose f).coeff n = (f.coeff n)ᵀ := by
  rw [polyTranspose_def, finset_sum_coeff_aux]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same]
    · intro k _ hkn; rw [Polynomial.coeff_monomial_of_ne _ hkn.symm]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : f.coeff n = 0 := notMem_support_iff.mp hn
      simp [h0]
    · intro k hk
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      rw [Polynomial.coeff_monomial_of_ne _ hkn.symm]

/-- Applying `polyTranspose` twice recovers the original matrix polynomial. -/
@[simp, grind =]
theorem polyTranspose_polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (polyTranspose f) = f := by
  ext n; simp

/-- `polyTranspose` of `0` is `0`. -/
@[simp, grind =]
theorem polyTranspose_zero [CommSemiring 𝕜] :
    polyTranspose (0 : (Matrix (Fin p) (Fin p) 𝕜)[X]) = 0 := by
  ext n; simp

/-- `polyTranspose` of `1` is `1`. -/
@[simp, grind =]
theorem polyTranspose_one [CommSemiring 𝕜] :
    polyTranspose (1 : (Matrix (Fin p) (Fin p) 𝕜)[X]) = 1 := by
  ext n i j; simp only [coeff_polyTranspose, coeff_one, Matrix.transpose_apply]
  split_ifs <;> simp [Matrix.one_apply, eq_comm]

/-- `polyTranspose` of a constant matrix polynomial `C A` is `C Aᵀ`. -/
@[simp, grind =]
theorem polyTranspose_C [CommSemiring 𝕜] (A : Matrix (Fin p) (Fin p) 𝕜) :
    polyTranspose (C A) = C Aᵀ := by
  ext n; simp only [coeff_polyTranspose, coeff_C]; split_ifs <;> simp

/-- `polyTranspose` fixes `X`. -/
@[simp, grind =]
theorem polyTranspose_X [CommSemiring 𝕜] :
    polyTranspose (X : (Matrix (Fin p) (Fin p) 𝕜)[X]) = X := by
  ext n i j; simp only [coeff_polyTranspose, coeff_X, Matrix.transpose_apply]
  split_ifs <;> simp [Matrix.one_apply, eq_comm]

/-- `polyTranspose` fixes `X ^ k`. -/
@[simp, grind =]
theorem polyTranspose_X_pow [CommSemiring 𝕜] (k : ℕ) :
    polyTranspose ((X : (Matrix (Fin p) (Fin p) 𝕜)[X]) ^ k) = X ^ k := by
  ext n i j; simp only [coeff_polyTranspose, coeff_X_pow, Matrix.transpose_apply]
  split_ifs <;> simp [Matrix.one_apply, eq_comm]

/-- `polyTranspose` of `monomial k A` is `monomial k Aᵀ`. -/
@[simp, grind =]
theorem polyTranspose_monomial [CommSemiring 𝕜] (k : ℕ) (A : Matrix (Fin p) (Fin p) 𝕜) :
    polyTranspose (monomial k A) = monomial k Aᵀ := by
  ext n; simp only [coeff_polyTranspose, coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp

/-- `polyTranspose` distributes over addition. -/
@[simp, grind =]
theorem polyTranspose_add [CommSemiring 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (f + g) = polyTranspose f + polyTranspose g := by
  ext n; simp

/-- `polyTranspose` commutes with negation. -/
@[simp, grind =]
theorem polyTranspose_neg [CommRing 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (-f) = -polyTranspose f := by
  ext n; simp

/-- `polyTranspose` distributes over subtraction. -/
@[simp, grind =]
theorem polyTranspose_sub [CommRing 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (f - g) = polyTranspose f - polyTranspose g := by
  ext n; simp

/-- `polyTranspose` reverses multiplication of matrix polynomials. -/
theorem polyTranspose_mul [CommSemiring 𝕜] (f g : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (f * g) = polyTranspose g * polyTranspose f := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  simp only [coeff_polyTranspose, coeff_mul, transpose_sum, transpose_mul]
  apply Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
  · intro uv; simp [Finset.mem_antidiagonal, add_comm]
  · intro uv _; rfl

/-- `polyTranspose` of `C A * f` equals `polyTranspose f * C Aᵀ`. -/
theorem polyTranspose_C_mul [CommSemiring 𝕜] (A : Matrix (Fin p) (Fin p) 𝕜)
    (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    polyTranspose (C A * f) = polyTranspose f * C Aᵀ := by
  rw [polyTranspose_mul, polyTranspose_C]

private lemma coeff_polyTranspose_eq_zero_iff [CommSemiring 𝕜]
    (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (n : ℕ) :
    (polyTranspose f).coeff n = 0 ↔ f.coeff n = 0 := by
  rw [coeff_polyTranspose]
  exact ⟨fun h ↦ by simpa using congrArg Matrix.transpose h, fun h ↦ by simp [h]⟩

/-- `polyTranspose` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    (polyTranspose f).natDegree = f.natDegree := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_polyTranspose_eq_zero_iff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [← coeff_polyTranspose_eq_zero_iff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- `polyTranspose` preserves `degree`. -/
@[simp, grind =]
theorem degree_polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    (polyTranspose f).degree = f.degree := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hft : polyTranspose f ≠ 0 := fun h ↦ hf (by
      have := congrArg polyTranspose h
      simpa using this)
    rw [Polynomial.degree_eq_natDegree hft, Polynomial.degree_eq_natDegree hf,
      natDegree_polyTranspose]

/-- `polyTranspose f` is monic if and only if `f` is monic. -/
@[simp, grind =]
theorem monic_polyTranspose_iff [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) :
    (polyTranspose f).Monic ↔ f.Monic := by
  simp only [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyTranspose,
    coeff_polyTranspose]
  exact ⟨fun h ↦ by simpa using congrArg Matrix.transpose h, fun h ↦ by simp [h]⟩

/-- Evaluating `polyTranspose f` at `x` equals `(evalMatPoly f x)ᵀ`. -/
@[simp, grind =]
theorem evalMatPoly_polyTranspose [CommSemiring 𝕜] (f : (Matrix (Fin p) (Fin p) 𝕜)[X]) (x : 𝕜) :
    evalMatPoly (polyTranspose f) x = (evalMatPoly f x)ᵀ := by
  rw [evalMatPoly_eq_sum_range, evalMatPoly_eq_sum_range, natDegree_polyTranspose, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end MatPoly

/-! ### Bochner-integral `θ`-deformed bilinear form and adjacent weights -/

section BilinearForm

variable {p : ℕ}

/-- All nonnegative-integer moments `x ↦ x^k • W(x)` (`k ∈ ℕ`) of a matrix weight `W` are Bochner
integrable on `ℝ`. -/
def HasIntegrableMoments (W : ℝ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ ↦ (x ^ k) • W x)

/-- Definitional unfolding of `HasIntegrableMoments`. -/
theorem hasIntegrableMoments_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    HasIntegrableMoments W ↔ ∀ k : ℕ, Integrable (fun x : ℝ ↦ (x ^ k) • W x) := Iff.rfl

/-- All integer moments `x ↦ x^k • W(x)` (`k ∈ ℤ`) of a matrix weight `W` are Bochner integrable on
`ℝ`. -/
def HasIntegrableZMoments (W : ℝ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ k : ℤ, Integrable (fun x : ℝ ↦ (x ^ k) • W x)

/-- Definitional unfolding of `HasIntegrableZMoments`. -/
theorem hasIntegrableZMoments_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    HasIntegrableZMoments W ↔ ∀ k : ℤ, Integrable (fun x : ℝ ↦ (x ^ k) • W x) := Iff.rfl

/-- `HasIntegrableZMoments W` implies `HasIntegrableMoments W` by restricting to nonnegative
exponents. -/
theorem HasIntegrableZMoments.hasIntegrableMoments {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) : HasIntegrableMoments W :=
  fun k ↦ by simpa only [zpow_natCast] using hW (k : ℤ)

/-- The `θ`-deformed matrix-valued bilinear form
`⟨f, g⟩_θ = ∫_ℝ f(x) W(x) (g(x^θ))ᵀ dx` on `(Matrix (Fin p) (Fin p) ℝ)[X]`. -/
noncomputable def thetaBilinearForm (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) : Matrix (Fin p) (Fin p) ℝ :=
  ∫ x : ℝ, evalMatPoly f x * W x * (evalMatPoly g (x ^ θ))ᵀ

/-- Definitional expansion of `thetaBilinearForm`. -/
theorem thetaBilinearForm_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ f g = ∫ x : ℝ, evalMatPoly f x * W x * (evalMatPoly g (x ^ θ))ᵀ := rfl

/-- The `α`-shifted adjacent matrix weight `W^(α)(x) = x^α • W(x)` (`α ∈ ℤ`). -/
noncomputable def adjacentWeight (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (α : ℤ) (x : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (x ^ α) • W x

/-- Definitional expansion of `adjacentWeight`. -/
theorem adjacentWeight_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (α : ℤ) (x : ℝ) :
    adjacentWeight W α x = (x ^ α) • W x := rfl

/-- Pointwise evaluation of `adjacentWeight`. -/
@[simp, grind =]
theorem adjacentWeight_apply (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (α : ℤ) (x : ℝ) :
    adjacentWeight W α x = (x ^ α) • W x := rfl

/-- At `α = 0`, `adjacentWeight W 0` equals `W`. -/
@[simp, grind =]
theorem adjacentWeight_zero (W : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    adjacentWeight W 0 = W := by
  ext x i j; simp

/-- The `α`-th adjacent `θ`-deformed bilinear form `⟨f, g⟩_θ^(α) = ⟨f, g⟩_θ` with respect to the
shifted weight `W^(α)(x) = x^α • W(x)`. -/
noncomputable def adjacentThetaBilinearForm (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) (α : ℤ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) : Matrix (Fin p) (Fin p) ℝ :=
  thetaBilinearForm (adjacentWeight W α) θ f g

/-- Definitional expansion of `adjacentThetaBilinearForm`. -/
theorem adjacentThetaBilinearForm_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) (α : ℤ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f g = thetaBilinearForm (adjacentWeight W α) θ f g := rfl

/-- At `α = 0`, `adjacentThetaBilinearForm W θ 0` equals `thetaBilinearForm W θ`. -/
@[simp, grind =]
theorem adjacentThetaBilinearForm_zero (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) :
    adjacentThetaBilinearForm W θ 0 = thetaBilinearForm W θ := by
  ext f g i j; simp [adjacentThetaBilinearForm_def]

private noncomputable def bimulCLM (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M * B
      map_add' := fun M N ↦ by simp [mul_add, add_mul]
      map_smul' := fun c M ↦ by simp }

private lemma bimulCLM_apply (A B M : Matrix (Fin p) (Fin p) ℝ) :
    bimulCLM A B M = A * M * B := rfl

private lemma thetaIntegrand_eq_sum (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) (x : ℝ) :
    evalMatPoly f x * W x * (evalMatPoly g (x ^ θ))ᵀ =
      ∑ i ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
        bimulCLM (f.coeff i) (g.coeff j)ᵀ ((x ^ (i + j * θ)) • W x) := by
  rw [evalMatPoly_eq_sum_range, evalMatPoly_eq_sum_range, transpose_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, bimulCLM_apply, pow_add,
    pow_mul]
  ring_nf

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Matrix (Fin p) (Fin p) ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `HasIntegrableMoments W`, the integrand of `thetaBilinearForm W θ f g` is Bochner
integrable for all `θ, f, g`. -/
theorem HasIntegrableMoments.integrable_thetaBilinearForm {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    Integrable (fun x : ℝ ↦ evalMatPoly f x * W x * (evalMatPoly g (x ^ θ))ᵀ) := by
  simp_rw [thetaIntegrand_eq_sum]
  refine integrable_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦ ?_
  exact (bimulCLM (f.coeff i) (g.coeff j)ᵀ).integrable_comp (hW (i + j * θ))

/-- Under `HasIntegrableZMoments W`, every shifted weight `adjacentWeight W α` (`α : ℤ`) has
integrable nonnegative moments. -/
theorem HasIntegrableZMoments.hasIntegrableMoments_adjacentWeight
    {W : ℝ → Matrix (Fin p) (Fin p) ℝ} (hW : HasIntegrableZMoments W) (α : ℤ) :
    HasIntegrableMoments (adjacentWeight W α) := by
  intro k
  refine (hW (α + (k : ℤ))).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  simp [adjacentWeight_apply, smul_smul, zpow_add₀ hx, zpow_natCast, mul_comm]

/-- Under `HasIntegrableZMoments W`, the integrand of `adjacentThetaBilinearForm W θ α f g` is
Bochner integrable for all `θ, α, f, g`. -/
theorem HasIntegrableZMoments.integrable_adjacentThetaBilinearForm
    {W : ℝ → Matrix (Fin p) (Fin p) ℝ} (hW : HasIntegrableZMoments W) (θ : ℕ) (α : ℤ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    Integrable (fun x : ℝ ↦ evalMatPoly f x * adjacentWeight W α x * (evalMatPoly g (x ^ θ))ᵀ) :=
  (hW.hasIntegrableMoments_adjacentWeight α).integrable_thetaBilinearForm θ f g

/-- Left bimodule linearity of `thetaBilinearForm`:
`⟨C L₁ * f₁ + C L₂ * f₂, g⟩_θ = L₁ * ⟨f₁, g⟩_θ + L₂ * ⟨f₂, g⟩_θ`. -/
theorem thetaBilinearForm_left_bimodule {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (L₁ L₂ : Matrix (Fin p) (Fin p) ℝ)
    (f₁ f₂ g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ (C L₁ * f₁ + C L₂ * f₂) g =
      L₁ * thetaBilinearForm W θ f₁ g + L₂ * thetaBilinearForm W θ f₂ g := by
  have h1 := (bimulCLM L₁ 1).integral_comp_comm (hW.integrable_thetaBilinearForm θ f₁ g)
  have h2 := (bimulCLM L₂ 1).integral_comp_comm (hW.integrable_thetaBilinearForm θ f₂ g)
  have hint1 : Integrable (fun x : ℝ ↦ L₁ * (evalMatPoly f₁ x * W x * (evalMatPoly g (x ^ θ))ᵀ)) :=
    by simpa [bimulCLM_apply] using
      (bimulCLM L₁ 1).integrable_comp (hW.integrable_thetaBilinearForm θ f₁ g)
  have hint2 : Integrable (fun x : ℝ ↦ L₂ * (evalMatPoly f₂ x * W x * (evalMatPoly g (x ^ θ))ᵀ)) :=
    by simpa [bimulCLM_apply] using
      (bimulCLM L₂ 1).integrable_comp (hW.integrable_thetaBilinearForm θ f₂ g)
  simp only [bimulCLM_apply, mul_one] at h1 h2
  rw [thetaBilinearForm_def, thetaBilinearForm_def, thetaBilinearForm_def,
    ← h1, ← h2, ← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [add_mul, mul_assoc]

/-- Right transpose-bimodule linearity of `thetaBilinearForm`:
`⟨f, C R₁ * g₁ + C R₂ * g₂⟩_θ = ⟨f, g₁⟩_θ * R₁ᵀ + ⟨f, g₂⟩_θ * R₂ᵀ`. -/
theorem thetaBilinearForm_right_bimodule {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (R₁ R₂ : Matrix (Fin p) (Fin p) ℝ)
    (f g₁ g₂ : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ f (C R₁ * g₁ + C R₂ * g₂) =
      thetaBilinearForm W θ f g₁ * R₁ᵀ + thetaBilinearForm W θ f g₂ * R₂ᵀ := by
  have h1 := (bimulCLM 1 R₁ᵀ).integral_comp_comm (hW.integrable_thetaBilinearForm θ f g₁)
  have h2 := (bimulCLM 1 R₂ᵀ).integral_comp_comm (hW.integrable_thetaBilinearForm θ f g₂)
  have hint1 : Integrable (fun x : ℝ ↦ evalMatPoly f x * W x * (evalMatPoly g₁ (x ^ θ))ᵀ * R₁ᵀ) :=
    by simpa [bimulCLM_apply] using
      (bimulCLM 1 R₁ᵀ).integrable_comp (hW.integrable_thetaBilinearForm θ f g₁)
  have hint2 : Integrable (fun x : ℝ ↦ evalMatPoly f x * W x * (evalMatPoly g₂ (x ^ θ))ᵀ * R₂ᵀ) :=
    by simpa [bimulCLM_apply] using
      (bimulCLM 1 R₂ᵀ).integrable_comp (hW.integrable_thetaBilinearForm θ f g₂)
  simp only [bimulCLM_apply, one_mul] at h1 h2
  rw [thetaBilinearForm_def, thetaBilinearForm_def, thetaBilinearForm_def,
    ← h1, ← h2, ← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_add, mul_assoc]

/-- Left additivity of `thetaBilinearForm`. -/
theorem thetaBilinearForm_left_add {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (f₁ f₂ g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ (f₁ + f₂) g =
      thetaBilinearForm W θ f₁ g + thetaBilinearForm W θ f₂ g := by
  simpa using thetaBilinearForm_left_bimodule hW θ 1 1 f₁ f₂ g

/-- Right additivity of `thetaBilinearForm`. -/
theorem thetaBilinearForm_right_add {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (f g₁ g₂ : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ f (g₁ + g₂) =
      thetaBilinearForm W θ f g₁ + thetaBilinearForm W θ f g₂ := by
  simpa using thetaBilinearForm_right_bimodule hW θ 1 1 f g₁ g₂

/-- Left constant-matrix multiplication for `thetaBilinearForm`. -/
theorem thetaBilinearForm_C_mul_left {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (L : Matrix (Fin p) (Fin p) ℝ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ (C L * f) g = L * thetaBilinearForm W θ f g := by
  have h := thetaBilinearForm_left_bimodule hW θ L 0 f 0 g
  simpa [thetaBilinearForm_def] using h

/-- Right constant-matrix multiplication for `thetaBilinearForm`. -/
theorem thetaBilinearForm_C_mul_right {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (R : Matrix (Fin p) (Fin p) ℝ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ f (C R * g) = thetaBilinearForm W θ f g * Rᵀ := by
  have h := thetaBilinearForm_right_bimodule hW θ R 0 f g 0
  simpa [thetaBilinearForm_def] using h

/-- Quasi-symmetry property `⟨X^θ * f, g⟩_θ = ⟨f, X * g⟩_θ` of the `θ`-deformed bilinear form. -/
theorem thetaBilinearForm_quasi_symm (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ (X ^ θ * f) g = thetaBilinearForm W θ f (X * g) := by
  simp only [thetaBilinearForm_def, evalMatPoly_mul, evalMatPoly_X_pow, evalMatPoly_X,
    transpose_smul, smul_mul_assoc, mul_smul_comm, one_mul]

/-- Index-shift law `⟨X * f, g⟩_θ^(α) = ⟨f, g⟩_θ^(α + 1)` for adjacent `θ`-deformed bilinear
forms (`α ∈ ℤ`). -/
theorem adjacentThetaBilinearForm_X_mul (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) (α : ℤ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (X * f) g = adjacentThetaBilinearForm W θ (α + 1) f g := by
  simp only [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  simp only [evalMatPoly_mul, evalMatPoly_X, adjacentWeight_apply, smul_mul_assoc, mul_smul_comm,
    one_mul, smul_smul]
  rw [← zpow_add_one₀ hx α]

/-- Iterated index-shift law `⟨X^k * f, g⟩_θ^(α) = ⟨f, g⟩_θ^(α + k)` for `k : ℕ`, `α : ℤ`. -/
theorem adjacentThetaBilinearForm_X_pow_mul (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) (α : ℤ)
    (k : ℕ) (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (X ^ k * f) g =
      adjacentThetaBilinearForm W θ (α + (k : ℤ)) f g := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc, adjacentThetaBilinearForm_X_mul, ih,
        show α + 1 + (k : ℤ) = α + ((k + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Right `X`-multiplication shift law `⟨f, X * g⟩_θ^(α) = ⟨f, g⟩_θ^(α + θ)`. -/
theorem adjacentThetaBilinearForm_shift_right (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ) (α : ℤ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (X * g) =
      adjacentThetaBilinearForm W θ (α + (θ : ℤ)) f g := by
  rw [adjacentThetaBilinearForm_def, ← thetaBilinearForm_quasi_symm,
    ← adjacentThetaBilinearForm_def, adjacentThetaBilinearForm_X_pow_mul]

end BilinearForm

/-! ### Moments, `θ`-biorthogonality, and quasi-determinant representations -/

section MomentsAndQuasiDet

variable {p : ℕ}

/-- The `k`-th matrix moment `m_k = ∫_ℝ x^k • W(x) dx` (`k ∈ ℤ`) of a matrix weight `W`. -/
noncomputable def matrixMoment (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (k : ℤ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∫ x : ℝ, (x ^ k) • W x

/-- Definitional expansion of `matrixMoment`. -/
theorem matrixMoment_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (k : ℤ) :
    matrixMoment W k = ∫ x : ℝ, (x ^ k) • W x := rfl

/-- Shifted-weight moments satisfy
`matrixMoment (adjacentWeight W α) k = matrixMoment W (α + k)`. -/
theorem matrixMoment_adjacentWeight (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (α k : ℤ) :
    matrixMoment (adjacentWeight W α) k = matrixMoment W (α + k) := by
  simp only [matrixMoment_def]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  simp only [adjacentWeight_apply, smul_smul]
  rw [add_comm α k, zpow_add₀ hx]

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Matrix (Fin p) (Fin p) ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Coefficient-wise moment expansion of `thetaBilinearForm W θ f g` under
`HasIntegrableMoments W`. -/
theorem thetaBilinearForm_eq_sum_matrixMoment {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    thetaBilinearForm W θ f g =
      ∑ i ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
        f.coeff i * matrixMoment W ((i : ℤ) + (j : ℤ) * (θ : ℤ)) * (g.coeff j)ᵀ := by
  rw [thetaBilinearForm_def]
  simp_rw [thetaIntegrand_eq_sum]
  rw [integral_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦
    (bimulCLM (f.coeff i) (g.coeff j)ᵀ).integrable_comp (hW (i + j * θ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_aux _ fun j _ ↦
    (bimulCLM (f.coeff i) (g.coeff j)ᵀ).integrable_comp (hW (i + j * θ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(bimulCLM (f.coeff i) (g.coeff j)ᵀ).integral_comp_comm (hW (i + j * θ))]
  simp only [bimulCLM_apply, matrixMoment_def]
  norm_cast

/-- Coefficient-wise moment expansion of `adjacentThetaBilinearForm W θ α f g` under
`HasIntegrableMoments (adjacentWeight W α)`. -/
theorem adjacentThetaBilinearForm_eq_sum_matrixMoment {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {α : ℤ} (hW : HasIntegrableMoments (adjacentWeight W α)) (θ : ℕ)
    (f g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f g =
      ∑ i ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
        f.coeff i * matrixMoment W (α + (i : ℤ) + (j : ℤ) * (θ : ℤ)) * (g.coeff j)ᵀ := by
  rw [adjacentThetaBilinearForm_def, thetaBilinearForm_eq_sum_matrixMoment hW]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matrixMoment_adjacentWeight, add_assoc]

/-- The `n × n` `θ`-deformed Hankel/moment matrix `(m_{α + i + j θ})_{0 ≤ i, j < n}` over an
arbitrary type `R`. -/
def deformedMomentMatrix {R : Type*} (m : ℤ → R) (θ : ℕ) (α : ℤ) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ))

/-- Definitional expansion of `deformedMomentMatrix`. -/
theorem deformedMomentMatrix_def {R : Type*} (m : ℤ → R) (θ : ℕ) (α : ℤ) (n : ℕ) :
    deformedMomentMatrix m θ α n =
      Matrix.of fun i j ↦ m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ)) := rfl

/-- Entrywise evaluation of `deformedMomentMatrix`. -/
@[simp, grind =]
theorem deformedMomentMatrix_apply {R : Type*} (m : ℤ → R) (θ : ℕ) (α : ℤ) (n : ℕ)
    (i j : Fin n) :
    deformedMomentMatrix m θ α n i j = m (α + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ)) := rfl

/-- Shifting the moment sequence by `α` turns `deformedMomentMatrix _ θ 0 n` into
`deformedMomentMatrix m θ α n`. -/
theorem deformedMomentMatrix_adjacent {R : Type*} (m : ℤ → R) (θ : ℕ) (α : ℤ) (n : ℕ) :
    deformedMomentMatrix (fun k ↦ m (α + k)) θ 0 n = deformedMomentMatrix m θ α n := by
  ext i j; simp [add_assoc]

/-- The leading `Fin n × Fin n` principal submatrix of `deformedMomentMatrix m θ α (n + 1)` is
`deformedMomentMatrix m θ α n`. -/
theorem deformedMomentMatrix_submatrix_castSucc {R : Type*} (m : ℤ → R) (θ : ℕ) (α : ℤ) (n : ℕ) :
    (deformedMomentMatrix m θ α (n + 1)).submatrix Fin.castSucc Fin.castSucc =
      deformedMomentMatrix m θ α n := by
  ext i j; rfl

/-- Two sequences `{P_n}` and `{Q_n}` in `(Matrix (Fin p) (Fin p) ℝ)[X]` are `θ`-biorthogonal
with respect to the weight `W` and invertible normalization factors `{H_n}` when `deg P_n = n`,
`deg Q_n = n`, `IsUnit (H n)`, and `⟨P_n, Q_m⟩_θ = δ_{n, m} H_n`. -/
def IsThetaBiorthogonal (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℕ → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ n, (P n).degree = (n : WithBot ℕ) ∧ (Q n).degree = (n : WithBot ℕ)) ∧
    (∀ n, IsUnit (H n)) ∧
    (∀ n m, thetaBilinearForm W θ (P n) (Q m) = if n = m then H n else 0)

/-- Definitional unfolding of `IsThetaBiorthogonal`. -/
theorem isThetaBiorthogonal_def (W : ℝ → Matrix (Fin p) (Fin p) ℝ) (θ : ℕ)
    (P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]) (H : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    IsThetaBiorthogonal W θ P Q H ↔
      (∀ n, (P n).degree = (n : WithBot ℕ) ∧ (Q n).degree = (n : WithBot ℕ)) ∧
        (∀ n, IsUnit (H n)) ∧
        (∀ n m, thetaBilinearForm W θ (P n) (Q m) = if n = m then H n else 0) := Iff.rfl

private lemma degree_C_mul_of_isUnit {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    {f : (Matrix (Fin p) (Fin p) ℝ)[X]} {n : ℕ} (hf : f.degree = (n : WithBot ℕ)) :
    (C A * f).degree = (n : WithBot ℕ) := by
  have hfnat : f.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hf
  have hfnz : f ≠ 0 := by intro h0; subst h0; simp at hf
  have hlead : f.coeff n ≠ 0 := hfnat ▸ Polynomial.leadingCoeff_ne_zero.mpr hfnz
  have hne : C A * f ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (Matrix (Fin p) (Fin p) ℝ)[X] ↦ q.coeff n) h0
    simp only [coeff_C_mul, coeff_zero] at hc
    exact hlead (hA.mul_right_eq_zero.mp hc)
  rw [Polynomial.degree_eq_natDegree hne]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hfnat ▸ hk)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [coeff_C_mul, ne_eq, hA.mul_right_eq_zero]
    exact hlead

private lemma isUnit_transpose {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) : IsUnit Aᵀ := by
  rcases hA with ⟨u, rfl⟩
  refine ⟨⟨u.valᵀ, u.invᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]

/-- `GL_p(ℝ)` gauge invariance of `θ`-biorthogonality: left-multiplying `P n` by invertible
matrices `A n` and `Q n` by invertible matrices `B n` preserves `IsThetaBiorthogonal` with
normalization `A n * H n * (B n)ᵀ`. -/
theorem isThetaBiorthogonal_gauge {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) {θ : ℕ} {P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]}
    {H : ℕ → Matrix (Fin p) (Fin p) ℝ} (hPQ : IsThetaBiorthogonal W θ P Q H)
    {A B : ℕ → Matrix (Fin p) (Fin p) ℝ} (hA : ∀ n, IsUnit (A n)) (hB : ∀ n, IsUnit (B n)) :
    IsThetaBiorthogonal W θ (fun n ↦ C (A n) * P n) (fun n ↦ C (B n) * Q n)
      (fun n ↦ A n * H n * (B n)ᵀ) := by
  refine ⟨fun n ↦ ⟨degree_C_mul_of_isUnit (hA n) (hPQ.1 n).1,
      degree_C_mul_of_isUnit (hB n) (hPQ.1 n).2⟩,
    fun n ↦ ((hA n).mul (hPQ.2.1 n)).mul (isUnit_transpose (hB n)),
    fun n m ↦ ?_⟩
  rw [thetaBilinearForm_C_mul_left hW, thetaBilinearForm_C_mul_right hW, hPQ.2.2 n m]
  split_ifs with hnm
  · subst hnm; simp [Matrix.mul_assoc]
  · simp

/-- Any matrix polynomial `f` of `natDegree ≤ m` expands as a left `C`-linear combination
`∑ j ∈ Finset.range (m + 1), C (c j) * P j` for any monic sequence `{P_j}` with
`(P j).natDegree = j`. -/
theorem exists_monic_seq_coeff {R : Type*} [Ring R] {P : ℕ → R[X]}
    (hmon : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) :
    ∀ (m : ℕ) (f : R[X]), f.natDegree ≤ m →
      ∃ c : ℕ → R, f = ∑ j ∈ Finset.range (m + 1), C (c j) * P j := by
  intro m
  induction m with
  | zero =>
      intro f hf
      refine ⟨fun _ ↦ f.coeff 0, ?_⟩
      have hP0 : P 0 = 1 := by
        have h0 := Polynomial.eq_C_of_natDegree_eq_zero (hdeg 0)
        have hc : (P 0).coeff 0 = 1 := by
          have := (hmon 0).leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg 0] at this
        rwa [hc, map_one] at h0
      rw [Finset.sum_range_one, hP0, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
  | succ m ih =>
      intro f hf
      let a := f.coeff (m + 1)
      let g := f - C a * P (m + 1)
      have hg_deg : g.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        by_cases hkm : k = m + 1
        · subst hkm
          have hP : (P (m + 1)).coeff (m + 1) = 1 := by
            have := (hmon (m + 1)).leadingCoeff
            rwa [Polynomial.leadingCoeff, hdeg (m + 1)] at this
          simp [g, a, hP]
        · have hgt : m + 1 < k := by omega
          have hf0 : f.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt)
          have hgt' : (P (m + 1)).natDegree < k := by rw [hdeg (m + 1)]; exact hgt
          have hP0 : (P (m + 1)).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt'
          simp [g, hf0, hP0]
      obtain ⟨c, hc⟩ := ih g hg_deg
      refine ⟨fun j ↦ if j = m + 1 then a else c j, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hsum : ∑ j ∈ Finset.range (m + 1), C (if j = m + 1 then a else c j) * P j = g := by
        rw [hc]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega)]
      rw [hsum]
      simp [g]

/-- Uniqueness of left `C`-linear expansion coefficients in a monic sequence `{P_j}` with
`(P j).natDegree = j`: if `∑ j ∈ Finset.range (N + 1), C (c j) * P j = 0`, then `c j = 0` for
all `j ≤ N`. -/
theorem eq_zero_of_sum_monic_seq_eq_zero {R : Type*} [Ring R] {P : ℕ → R[X]}
    (hmon : ∀ k, (P k).Monic) (hdeg : ∀ k, (P k).natDegree = k) (N : ℕ)
    (c : ℕ → R) (hc : ∑ j ∈ Finset.range (N + 1), C (c j) * P j = 0) :
    ∀ j ≤ N, c j = 0 := by
  induction N with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      have h0 := congrArg (fun q : R[X] ↦ q.coeff 0) hc
      have hP0 : (P 0).coeff 0 = 1 := by
        have := (hmon 0).leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg 0] at this
      simpa [hP0] using h0
  | succ N ih =>
      have htop := congrArg (fun q : R[X] ↦ q.coeff (N + 1)) hc
      rw [Finset.sum_range_succ, coeff_add, coeff_zero, finset_sum_coeff_aux] at htop
      have hlow : ∑ j ∈ Finset.range (N + 1), (C (c j) * P j).coeff (N + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt' : (P j).natDegree < N + 1 := by rw [hdeg j]; omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt']
      have hPtop : (P (N + 1)).coeff (N + 1) = 1 := by
        have := (hmon (N + 1)).leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg (N + 1)] at this
      rw [hlow, zero_add, coeff_C_mul, hPtop, mul_one] at htop
      rw [Finset.sum_range_succ, htop, map_zero, zero_mul, add_zero] at hc
      intro j hj
      by_cases hjN : j = N + 1
      · exact hjN ▸ htop
      · exact ih hc j (by omega)

/-- Monomial orthogonality characterization: for monic polynomial sequences `{P_n}` and `{Q_n}` of
degrees `natDegree = n` under `[NeZero p]` and `HasIntegrableMoments W`,
`IsThetaBiorthogonal W θ P Q H` holds if and only if `⟨P_n, X^i⟩_θ = 0` for `i < n`,
`⟨P_n, X^n⟩_θ = H_n`, `⟨X^i, Q_n⟩_θ = 0` for `i < n`, and `IsUnit (H n)`. -/
theorem isThetaBiorthogonal_iff_monomial [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableMoments W) (θ : ℕ) {P Q : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]}
    (hPmon : ∀ n, (P n).Monic) (hPdeg : ∀ n, (P n).natDegree = n)
    (hQmon : ∀ n, (Q n).Monic) (hQdeg : ∀ n, (Q n).natDegree = n)
    (H : ℕ → Matrix (Fin p) (Fin p) ℝ) :
    IsThetaBiorthogonal W θ P Q H ↔
      (∀ n, IsUnit (H n)) ∧
        (∀ n i, i < n → thetaBilinearForm W θ (P n) (X ^ i) = 0) ∧
        (∀ n, thetaBilinearForm W θ (P n) (X ^ n) = H n) ∧
        (∀ n i, i < n → thetaBilinearForm W θ (X ^ i) (Q n) = 0) := by
  have hsumL : ∀ (s : Finset ℕ) (f : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X])
      (g : (Matrix (Fin p) (Fin p) ℝ)[X]),
      thetaBilinearForm W θ (∑ j ∈ s, f j) g = ∑ j ∈ s, thetaBilinearForm W θ (f j) g := by
    intro s f g
    induction s using Finset.induction_on with
    | empty => simp [thetaBilinearForm_def]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, thetaBilinearForm_left_add hW, ih, Finset.sum_insert ha]
  have hsumR : ∀ (s : Finset ℕ) (f : (Matrix (Fin p) (Fin p) ℝ)[X])
      (g : ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]),
      thetaBilinearForm W θ f (∑ j ∈ s, g j) = ∑ j ∈ s, thetaBilinearForm W θ f (g j) := by
    intro s f g
    induction s using Finset.induction_on with
    | empty => simp [thetaBilinearForm_def]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, thetaBilinearForm_right_add hW, ih, Finset.sum_insert ha]
  constructor
  · intro hPQ
    refine ⟨hPQ.2.1, fun n i hin ↦ ?_, fun n ↦ ?_, fun n i hin ↦ ?_⟩
    · obtain ⟨c, hc⟩ := exists_monic_seq_coeff hQmon hQdeg i (X ^ i) (by simp)
      rw [hc, hsumR]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [thetaBilinearForm_C_mul_right hW, hPQ.2.2 n j, ite_eq_right (by omega), zero_mul]
    · obtain ⟨c, hc⟩ := exists_monic_seq_coeff hQmon hQdeg n (X ^ n) (by simp)
      have hcn : c n = 1 := by
        have htop := congrArg (fun q : (Matrix (Fin p) (Fin p) ℝ)[X] ↦ q.coeff n) hc
        rw [Finset.sum_range_succ, coeff_add, coeff_X_pow, ite_eq_left rfl,
          finset_sum_coeff_aux] at htop
        have hlow : ∑ j ∈ Finset.range n, (C (c j) * Q j).coeff n = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hlt' : (Q j).natDegree < n := by rw [hQdeg j]; exact hj
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt']
        have hQn : (Q n).coeff n = 1 := by
          have := (hQmon n).leadingCoeff
          rwa [Polynomial.leadingCoeff, hQdeg n] at this
        rw [hlow, zero_add, coeff_C_mul, hQn, mul_one] at htop
        exact htop.symm
      rw [hc, hsumR, Finset.sum_range_succ, thetaBilinearForm_C_mul_right hW, hPQ.2.2 n n,
        ite_eq_left rfl, hcn, transpose_one, mul_one]
      have hzero : ∑ j ∈ Finset.range n, thetaBilinearForm W θ (P n) (C (c j) * Q j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [thetaBilinearForm_C_mul_right hW, hPQ.2.2 n j, ite_eq_right (by omega), zero_mul]
      rw [hzero, zero_add]
    · obtain ⟨c, hc⟩ := exists_monic_seq_coeff hPmon hPdeg i (X ^ i) (by simp)
      rw [hc, hsumL]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [thetaBilinearForm_C_mul_left hW, hPQ.2.2 j n, ite_eq_right (by omega), mul_zero]
  · rintro ⟨hH, hP_lt, hP_eq, hQ_lt⟩
    refine ⟨fun n ↦ ⟨?_, ?_⟩, hH, fun n m ↦ ?_⟩
    · have hd := Polynomial.degree_eq_natDegree (hPmon n).ne_zero
      rwa [hPdeg n] at hd
    · have hd := Polynomial.degree_eq_natDegree (hQmon n).ne_zero
      rwa [hQdeg n] at hd
    · by_cases hnm : n = m
      · subst hnm
        rw [ite_eq_left rfl, Polynomial.as_sum_range' (Q n) (n := n + 1) (by rw [hQdeg n]; omega),
          hsumR, Finset.sum_range_succ]
        have hQn : (Q n).coeff n = 1 := by
          have := (hQmon n).leadingCoeff
          rwa [Polynomial.leadingCoeff, hQdeg n] at this
        have hzero :
            ∑ i ∈ Finset.range n, thetaBilinearForm W θ (P n) (monomial i ((Q n).coeff i)) =
              0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← C_mul_X_pow_eq_monomial, thetaBilinearForm_C_mul_right hW, hP_lt n i hi, zero_mul]
        rw [hzero, zero_add, ← C_mul_X_pow_eq_monomial, thetaBilinearForm_C_mul_right hW, hP_eq n,
          hQn, transpose_one, mul_one]
      · rw [ite_eq_right hnm]
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · rw [Polynomial.as_sum_range' (P n) (n := n + 1) (by rw [hPdeg n]; omega), hsumL]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← C_mul_X_pow_eq_monomial, thetaBilinearForm_C_mul_left hW, hQ_lt m i (by omega),
            mul_zero]
        · exact (hnm rfl).elim
        · rw [Polynomial.as_sum_range' (Q m) (n := m + 1) (by rw [hQdeg m]; omega), hsumR]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← C_mul_X_pow_eq_monomial, thetaBilinearForm_C_mul_right hW, hP_lt n i (by omega),
            zero_mul]

end MomentsAndQuasiDet

end Papers.arxiv_2404_13492
