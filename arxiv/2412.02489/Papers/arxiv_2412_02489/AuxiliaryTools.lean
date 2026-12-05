module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Auxiliary Tools for Exact Discretization via D-Optimal Designs

This module formalizes the auxiliary linear-algebraic, spectral, measure-theoretic, and convex-
geometric tools from Section 2 of Bartel, Kämmerer, Pozharska,
Schäfer, and Ullrich (`arXiv:2412.02489v1`):

1. **Rank-one Hermitian outer products and weighted discrete Gramians**:
   `Papers.arxiv_2412_02489.rankOneHermitian` ($\bm\psi(x)\cdot\bm\psi(x)^\ast$) and
   `Papers.arxiv_2412_02489.discreteGramian`
   ($\sum_i \alpha_i \bm\psi(x_i)\cdot\bm\psi(x_i)^\ast$), with Hermitian, positive semidefinite,
   trace, and `EuclideanSpace` quadratic-form identities.
2. **Expectation of the empirical Gramian determinant**: pointwise Leibniz expansion canceling
   non-injective index tuples prior to integration, the general finite-measure formula
   `Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure`, the
   probability-measure identity `Papers.arxiv_2412_02489.integral_det_empiricalGramian`, an
   `Lp` orthonormality bridge, a finite-measure scaling counterexample on $[0, 2]$, and
   existence of unweighted samples with empirical Gramian determinant at least $1 - \varepsilon$
   (`Papers.arxiv_2412_02489.exists_empiricalGramian_det_ge_one_sub`).
3. **Determinant-trace-Christoffel inequalities and AM-GM equality**: spectral AM-GM bounds for
   positive semidefinite complex matrices, the identity-matrix characterization
   `Papers.arxiv_2412_02489.posSemidef_eq_one_of_det_eq_one_of_trace_eq_card`, and both
   extended-nonnegative and bounded real supremum bounds
   (`Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_sup`,
   `Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_iSup_of_bddAbove`).
4. **Function-space and Hermitian-matrix span dimensions**: equality of function-span and
   point-evaluation-span dimensions
   (`Papers.arxiv_2412_02489.finrank_span_functions_eq_finrank_span_eval`), equality of complex
   product-function span and complex/real rank-one Gramian span dimensions
   (`Papers.arxiv_2412_02489.finrank_pairConjSpan_eq_finrank_gramianRange`), and the
   $\{1, \mathrm{i}\}$ counterexample
   (`Papers.arxiv_2412_02489.exists_pairConjSpan_finrank_complex_ne_real`).
5. **Carathéodory subsampling for Hermitian Gramians**: conic reduction to $N$ nodes and convex
   reduction to $N + 1$ nodes (`Papers.arxiv_2412_02489.exists_conic_caratheodory_gramian`,
   `Papers.arxiv_2412_02489.exists_convex_caratheodory_gramian`), hull versions, and
   compactness of `convexHull ℝ (Papers.arxiv_2412_02489.gramianRange ψ)`
   (`Papers.arxiv_2412_02489.isCompact_convexHull_gramianRange`).

## Main declarations

* `Papers.arxiv_2412_02489.rankOneHermitian`, `Papers.arxiv_2412_02489.discreteGramian`,
  `Papers.arxiv_2412_02489.gramianRange`.
* `Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure`,
  `Papers.arxiv_2412_02489.integral_det_empiricalGramian`,
  `Papers.arxiv_2412_02489.integral_det_empiricalGramian_re`,
  `Papers.arxiv_2412_02489.integral_det_empiricalGramian_of_orthonormal_Lp`,
  `Papers.arxiv_2412_02489.exists_counterexample_meandeterminant_nonprob`.
* `Papers.arxiv_2412_02489.exists_empiricalGramian_det_ge_one_sub`.
* `Papers.arxiv_2412_02489.posSemidef_rpow_det_re_le_trace_re_div_card`,
  `Papers.arxiv_2412_02489.posSemidef_eq_one_of_det_eq_one_of_trace_eq_card`,
  `Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_sup`,
  `Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_iSup_of_bddAbove`.
* `Papers.arxiv_2412_02489.finrank_span_functions_eq_finrank_span_eval`,
  `Papers.arxiv_2412_02489.span_eval_eq_top_iff_linearIndependent`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_eq_finrank_gramianRange`,
  `Papers.arxiv_2412_02489.exists_pairConjSpan_finrank_complex_ne_real`.
* `Papers.arxiv_2412_02489.exists_pos_conic_caratheodory_gramian`,
  `Papers.arxiv_2412_02489.exists_conic_caratheodory_gramian`,
  `Papers.arxiv_2412_02489.exists_conic_caratheodory_mem_hull_gramianRange`,
  `Papers.arxiv_2412_02489.exists_convex_caratheodory_gramian`,
  `Papers.arxiv_2412_02489.exists_convex_caratheodory_mem_convexHull_gramianRange`,
  `Papers.arxiv_2412_02489.isCompact_convexHull_gramianRange`.

## Source correspondence

* Section 2:
  * Proposition 2.1:
    `Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure`,
    `Papers.arxiv_2412_02489.integral_det_empiricalGramian`,
    `Papers.arxiv_2412_02489.integral_det_empiricalGramian_re`,
    `Papers.arxiv_2412_02489.integral_det_empiricalGramian_of_orthonormal_Lp`,
    `Papers.arxiv_2412_02489.exists_counterexample_meandeterminant_nonprob`.
  * Corollary 2.3:
    `Papers.arxiv_2412_02489.exists_empiricalGramian_det_ge_one_sub`.
  * Proposition 2.4:
    `Papers.arxiv_2412_02489.posSemidef_rpow_det_re_le_trace_re_div_card`,
    `Papers.arxiv_2412_02489.posSemidef_eq_one_of_det_eq_one_of_trace_eq_card`,
    `Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_sup`,
    `Papers.arxiv_2412_02489.rpow_det_discreteGramian_le_trace_and_iSup_of_bddAbove`.
  * Lemma 2.5:
    `Papers.arxiv_2412_02489.finrank_span_functions_eq_finrank_span_eval`,
    `Papers.arxiv_2412_02489.span_eval_eq_top_iff_linearIndependent`.
  * Lemma 2.6:
    `Papers.arxiv_2412_02489.gramianRange`,
    `Papers.arxiv_2412_02489.finrank_pairConjSpan_eq_finrank_gramianRange`.
  * Remark 2.7:
    `Papers.arxiv_2412_02489.exists_pairConjSpan_finrank_complex_ne_real`.
  * Proposition 2.8:
    `Papers.arxiv_2412_02489.exists_pos_conic_caratheodory_gramian`,
    `Papers.arxiv_2412_02489.exists_conic_caratheodory_gramian`,
    `Papers.arxiv_2412_02489.exists_conic_caratheodory_mem_hull_gramianRange`,
    `Papers.arxiv_2412_02489.exists_convex_caratheodory_gramian`,
    `Papers.arxiv_2412_02489.exists_convex_caratheodory_mem_convexHull_gramianRange`,
    `Papers.arxiv_2412_02489.isCompact_convexHull_gramianRange`.

## Formalization Notes

* **Note on finite-measure scaling in Proposition 2.1 (`\label{meandeterminant}`,
  `arXiv:2412.02489v1`, lines 241--320)**: Proposition 2.1 states the iterated integral over
  $\Omega^M$ for $\psi_1, \dots, \psi_m$ orthonormal with respect to a general measure $\mu$,
  while its Fubini step integrates the $M - m$ uninvolved variables $x_j$ over $\Omega$ as $1$,
  contributing an omitted factor $\mu(\Omega)^{M - m}$ when $\mu(\Omega) \neq 1$ (Corollary 2.3
  subsequently makes the probability-measure assumption explicit). Both the general finite-measure
  formula with factor $\mu(\Omega)^{M - m}$
  (`Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure`), the
  probability-measure specialization
  (`Papers.arxiv_2412_02489.integral_det_empiricalGramian`), and a concrete counterexample on
  $\Omega = [0, 2]$ with Lebesgue measure and $m = 1, M = 2$
  (`Papers.arxiv_2412_02489.exists_counterexample_meandeterminant_nonprob`) are formalized
  below.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace Papers.arxiv_2412_02489

/-! ### Spectral AM-GM inequality and equality characterization for PSD complex matrices -/

section SpectralAMGM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_re_eq_prod_eigenvalues {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.det.re = ∏ k : ι, hA.1.eigenvalues k := by
  have hdet : A.det = ((∏ k : ι, hA.1.eigenvalues k : ℝ) : ℂ) := by
    rw [hA.1.det_eq_prod_eigenvalues]
    push_cast
    rfl
  rw [hdet, Complex.ofReal_re]

private lemma trace_re_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace.re = ∑ k : ι, hA.1.eigenvalues k := by
  have htr : A.trace = ((∑ k : ι, hA.1.eigenvalues k : ℝ) : ℂ) := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    push_cast
    rfl
  rw [htr, Complex.ofReal_re]

/-- For a positive semidefinite complex matrix `A` on a nonempty finite index type `ι`, the
`(1 / card ι)`-th power of `A.det.re` is bounded above by `A.trace.re / card ι`. -/
theorem posSemidef_rpow_det_re_le_trace_re_div_card {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hι : 0 < Fintype.card ι) :
    A.det.re ^ ((1 : ℝ) / Fintype.card ι) ≤ A.trace.re / Fintype.card ι := by
  rw [det_re_eq_prod_eigenvalues hA, trace_re_eq_sum_eigenvalues hA]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  let w : ι → ℝ := fun _ ↦ (1 : ℝ) / Fintype.card ι
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k := fun _ _ ↦ by positivity
  have hw_sum : ∑ k ∈ (Finset.univ : Finset ι), w k = 1 := by
    simp [w, div_eq_inv_mul, hn_pos.ne']
  have hz_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ hA.1.eigenvalues k :=
    fun k _ ↦ hA.eigenvalues_nonneg k
  calc
    (∏ k : ι, hA.1.eigenvalues k) ^ ((1 : ℝ) / Fintype.card ι)
        = ∏ k : ι, (hA.1.eigenvalues k) ^ w k :=
      (Real.finsetProd_rpow Finset.univ hA.1.eigenvalues hz_nonneg ((1 : ℝ) / Fintype.card ι)).symm
    _ ≤ ∑ k : ι, w k * hA.1.eigenvalues k :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ w hA.1.eigenvalues hw_nonneg hw_sum
        hz_nonneg
    _ = (∑ k : ι, hA.1.eigenvalues k) / Fintype.card ι := by
      simp [w, ← Finset.mul_sum, div_eq_inv_mul]

/-- **Equality characterization in the spectral AM-GM inequality**: if a positive semidefinite
complex matrix `A : Matrix ι ι ℂ` has determinant `1` and trace `Fintype.card ι`, then `A = 1`. -/
theorem posSemidef_eq_one_of_det_eq_one_of_trace_eq_card {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hdet : A.det = 1) (htr : A.trace = Fintype.card ι) : A = 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hzero | hpos
  · have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    ext i
    exact (hEmpty.false i).elim
  · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
    let w : ι → ℝ := fun _ ↦ (1 : ℝ) / Fintype.card ι
    have hw_pos : ∀ k ∈ (Finset.univ : Finset ι), 0 < w k := fun _ _ ↦ by positivity
    have hw_sum : ∑ k ∈ (Finset.univ : Finset ι), w k = 1 := by
      simp [w, div_eq_inv_mul, hn_pos.ne']
    have hz_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ hA.1.eigenvalues k :=
      fun k _ ↦ hA.eigenvalues_nonneg k
    have hprod_one : ∏ k : ι, hA.1.eigenvalues k = 1 := by
      have hre := congrArg Complex.re hdet
      rwa [det_re_eq_prod_eigenvalues hA, Complex.one_re] at hre
    have hsum_card : ∑ k : ι, hA.1.eigenvalues k = Fintype.card ι := by
      have hre := congrArg Complex.re htr
      rwa [trace_re_eq_sum_eigenvalues hA, Complex.natCast_re] at hre
    have hgm : ∏ k : ι, (hA.1.eigenvalues k) ^ w k = 1 := by
      dsimp only [w]
      rw [Real.finsetProd_rpow Finset.univ hA.1.eigenvalues hz_nonneg, hprod_one, Real.one_rpow]
    have ham : ∑ k : ι, w k * hA.1.eigenvalues k = 1 := by
      simp [w, ← Finset.mul_sum, hsum_card, hn_pos.ne']
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w hA.1.eigenvalues
      hw_pos hw_sum hz_nonneg).mp (hgm.trans ham.symm)
    have heig : hA.1.eigenvalues = fun _ ↦ 1 :=
      funext fun k ↦ (hall k (Finset.mem_univ k)).trans ham
    have hspec := hA.1.spectral_theorem
    have hdiag : diagonal (RCLike.ofReal ∘ hA.1.eigenvalues : ι → ℂ) = 1 := by
      rw [heig]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hdiag, map_one] at hspec
    exact hspec

end SpectralAMGM

/-! ### Rank-one Hermitian outer products and weighted discrete Gramians -/

section RankOneAndDiscreteGramian

/-- The rank-one Hermitian outer product matrix `v ⋅ v*` with `(k, l)`-entry `v k * star (v l)`. -/
def rankOneHermitian {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- Definitional unfolding of `Papers.arxiv_2412_02489.rankOneHermitian`. -/
theorem rankOneHermitian_def {ι : Type*} (v : ι → ℂ) :
    rankOneHermitian v = Matrix.vecMulVec v (star v) :=
  rfl

@[simp, grind =]
theorem rankOneHermitian_apply {ι : Type*} (v : ι → ℂ) (k l : ι) :
    rankOneHermitian v k l = v k * star (v l) :=
  rfl

/-- Every rank-one outer product `rankOneHermitian v` is Hermitian. -/
theorem isHermitian_rankOneHermitian {ι : Type*} (v : ι → ℂ) :
    (rankOneHermitian v).IsHermitian := by
  rw [Matrix.IsHermitian, rankOneHermitian_def, Matrix.conjTranspose_vecMulVec, star_star]

/-- Quadratic-form identity for `rankOneHermitian v` with respect to `dotProduct` on `ι → ℂ`. -/
theorem star_dotProduct_rankOneHermitian_mulVec {ι : Type*} [Fintype ι] (v a : ι → ℂ) :
    star a ⬝ᵥ (rankOneHermitian v *ᵥ a) = (‖∑ k : ι, star (a k) * v k‖ ^ 2 : ℂ) := by
  have hval : star a ⬝ᵥ (rankOneHermitian v *ᵥ a) =
      (∑ k : ι, star (a k) * v k) * star (∑ l : ι, star (a l) * v l) := by
    simp only [dotProduct, mulVec, rankOneHermitian_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hval, Complex.star_def, Complex.mul_conj']

/-- Quadratic-form identity for `rankOneHermitian v` on `EuclideanSpace ℂ ι`. -/
theorem inner_toEuclideanLin_rankOneHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (a : EuclideanSpace ℂ ι) :
    @inner ℂ (EuclideanSpace ℂ ι) _ a (Matrix.toEuclideanLin (rankOneHermitian v) a) =
      (‖@inner ℂ (EuclideanSpace ℂ ι) _ a (WithLp.toLp 2 v)‖ ^ 2 : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm _ (star a.ofLp),
    star_dotProduct_rankOneHermitian_mulVec, dotProduct_comm v (star a.ofLp)]
  rfl

/-- Every rank-one outer product `rankOneHermitian v` is positive semidefinite. -/
theorem posSemidef_rankOneHermitian {ι : Type*} [Finite ι] (v : ι → ℂ) :
    (rankOneHermitian v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

@[simp, grind =]
theorem trace_rankOneHermitian {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (rankOneHermitian v).trace = ∑ k : ι, (‖v k‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneHermitian_apply, Complex.star_def,
    Complex.mul_conj']

/-- The weighted discrete Gramian matrix `∑ i, α i • (ψ(x i) ⋅ ψ(x i)*)` associated with a family
of functions `ψ : ι → Ω → ℂ`, real weights `α : σ → ℝ`, and sample nodes `x : σ → Ω`. -/
def discreteGramian {Ω ι σ : Type*} [Fintype σ] (ψ : ι → Ω → ℂ) (α : σ → ℝ) (x : σ → Ω) :
    Matrix ι ι ℂ :=
  ∑ i : σ, (α i : ℂ) • rankOneHermitian (fun k ↦ ψ k (x i))

/-- Definitional unfolding of `Papers.arxiv_2412_02489.discreteGramian`. -/
theorem discreteGramian_def {Ω ι σ : Type*} [Fintype σ] (ψ : ι → Ω → ℂ) (α : σ → ℝ) (x : σ → Ω) :
    discreteGramian ψ α x = ∑ i : σ, (α i : ℂ) • rankOneHermitian (fun k ↦ ψ k (x i)) :=
  rfl

@[simp, grind =]
theorem discreteGramian_apply {Ω ι σ : Type*} [Fintype σ] (ψ : ι → Ω → ℂ) (α : σ → ℝ) (x : σ → Ω)
    (k l : ι) :
    discreteGramian ψ α x k l = ∑ i : σ, (α i : ℂ) * (ψ k (x i) * star (ψ l (x i))) := by
  simp [discreteGramian_def, Matrix.sum_apply]

/-- Every weighted discrete Gramian with real weights is Hermitian. -/
theorem isHermitian_discreteGramian {Ω ι σ : Type*} [Fintype σ] (ψ : ι → Ω → ℂ) (α : σ → ℝ)
    (x : σ → Ω) : (discreteGramian ψ α x).IsHermitian := by
  rw [Matrix.IsHermitian, discreteGramian_def, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_rankOneHermitian _).eq]

/-- Quadratic-form identity for `discreteGramian ψ α x` with respect to `dotProduct` on `ι → ℂ`. -/
theorem star_dotProduct_discreteGramian_mulVec {Ω ι σ : Type*} [Fintype ι] [Fintype σ]
    (ψ : ι → Ω → ℂ) (α : σ → ℝ) (x : σ → Ω) (a : ι → ℂ) :
    star a ⬝ᵥ (discreteGramian ψ α x *ᵥ a) =
      ∑ i : σ, (α i : ℂ) * (‖∑ k : ι, star (a k) * ψ k (x i)‖ ^ 2 : ℂ) := by
  rw [discreteGramian_def, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_rankOneHermitian_mulVec]

/-- When all weights `α i` are nonnegative, `discreteGramian ψ α x` is positive semidefinite. -/
theorem posSemidef_discreteGramian {Ω ι σ : Type*} [Finite ι] [Fintype σ] (ψ : ι → Ω → ℂ)
    {α : σ → ℝ} (hα : ∀ i, 0 ≤ α i) (x : σ → Ω) :
    (discreteGramian ψ α x).PosSemidef := by
  rw [discreteGramian_def]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℂ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun i _ ↦ ?_
  change (α i • rankOneHermitian (fun k ↦ ψ k (x i))).PosSemidef
  exact (posSemidef_rankOneHermitian _).smul (hα i)

/-- Trace of `discreteGramian ψ α x` expressed as the weighted sum of squared point norms. -/
theorem trace_discreteGramian {Ω ι σ : Type*} [Fintype ι] [Fintype σ] (ψ : ι → Ω → ℂ)
    (α : σ → ℝ) (x : σ → Ω) :
    (discreteGramian ψ α x).trace =
      ∑ i : σ, (α i : ℂ) * ∑ k : ι, (‖ψ k (x i)‖ ^ 2 : ℂ) := by
  rw [discreteGramian_def, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_smul, trace_rankOneHermitian, smul_eq_mul]

/-- Real part of the trace of `discreteGramian ψ α x`. -/
theorem trace_discreteGramian_re {Ω ι σ : Type*} [Fintype ι] [Fintype σ] (ψ : ι → Ω → ℂ)
    (α : σ → ℝ) (x : σ → Ω) :
    (discreteGramian ψ α x).trace.re = ∑ i : σ, α i * ∑ k : ι, ‖ψ k (x i)‖ ^ 2 := by
  rw [trace_discreteGramian]
  norm_cast

end RankOneAndDiscreteGramian

/-! ### Expectation of the empirical Gramian determinant and Corollary 2.3 -/

section EmpiricalGramianDeterminant

/-- Pointwise cancellation in the Leibniz expansion: for any non-injective index tuple
`i : Fin m → Fin M`, the alternating permutation sum vanishes identically. -/
private lemma sum_perm_sign_prod_eq_zero_of_not_injective {Ω : Type*} {m M : ℕ}
    (ψ : Fin m → Ω → ℂ) (x : Fin M → Ω) {i : Fin m → Fin M} (hi : ¬Function.Injective i) :
    ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k)))) = 0 := by
  rw [Function.Injective] at hi
  push Not at hi
  rcases hi with ⟨k₁, k₂, hik, hk_ne⟩
  let τ : Equiv.Perm (Fin m) := Equiv.swap k₁ k₂
  have hiτ : ∀ k : Fin m, i (τ k) = i k := fun k ↦ by
    rcases eq_or_ne k k₁ with rfl | hk1
    · simp [τ, hik.symm]
    · rcases eq_or_ne k k₂ with rfl | hk2
      · simp [τ, hik]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  let S : ℂ := ∑ σ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k))))
  have hneg : S = -S := by
    conv_lhs =>
      dsimp only [S]
      rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm (Fin m) ↦
        (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k))))]
    conv_rhs =>
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hmul : (Equiv.mulRight τ) σ = σ * τ := rfl
    have hsign : Equiv.Perm.sign (σ * τ) = -Equiv.Perm.sign σ := by
      rw [map_mul, Equiv.Perm.sign_swap hk_ne]
      simp
    have hprod : ∏ k : Fin m, (ψ k (x (i k)) * star (ψ ((σ * τ) k) (x (i k)))) =
        ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k)))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      have hshift : ∏ k : Fin m, star (ψ ((σ * τ) k) (x (i k))) =
          ∏ k : Fin m, star (ψ (σ (τ k)) (x (i (τ k)))) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [Equiv.Perm.mul_apply, hiτ k]
      rw [hshift]
      exact Equiv.prod_comp τ fun k : Fin m ↦ star (ψ (σ k) (x (i k)))
    rw [hmul, hprod, hsign, Units.val_neg, neg_zsmul]
  have htwo : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Pointwise Leibniz expansion of `(discreteGramian ψ (fun _ ↦ 1) x).det` restricted to
injective index tuples `i : Fin m → Fin M`. -/
private lemma det_unweighted_discreteGramian_eq_sum_injective {Ω : Type*} {m M : ℕ}
    (ψ : Fin m → Ω → ℂ) (x : Fin M → Ω) :
    (discreteGramian ψ (fun _ : Fin M ↦ 1) x).det =
      ∑ i ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
        ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℤ) •
            ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k)))) := by
  rw [Matrix.det_apply]
  have hexpand :
      ∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • ∏ k : Fin m, discreteGramian ψ (fun _ : Fin M ↦ 1) x (σ k) k =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) •
          ∑ i : Fin m → Fin M, ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k)))) := by
    refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, discreteGramian_apply,
      Complex.ofReal_one, one_mul]
    congr 1
    have hprod_reindex :
        ∏ k : Fin m, ∑ j : Fin M, ψ (σ⁻¹ k) (x j) * star (ψ k (x j)) =
          ∏ k : Fin m, ∑ j : Fin M, ψ k (x j) * star (ψ (σ k) (x j)) := by
      refine (Equiv.prod_comp σ
        (fun k : Fin m ↦ ∑ j : Fin M, ψ (σ⁻¹ k) (x j) * star (ψ k (x j)))).symm.trans ?_
      exact Finset.prod_congr rfl fun k _ ↦ by simp
    rw [hprod_reindex, Fintype.prod_sum]
  rw [hexpand]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact sum_perm_sign_prod_eq_zero_of_not_injective ψ x fun hinj ↦ hi ⟨Finset.mem_univ i, hinj⟩

private noncomputable def coordFactor {Ω : Type*} {m M : ℕ} (ψ : Fin m → Ω → ℂ)
    (i : Fin m → Fin M) (σ : Equiv.Perm (Fin m)) (j : Fin M) (y : Ω) : ℂ := by
  classical
  exact if h : ∃ k : Fin m, i k = j then
    ψ (Classical.choose h) y * star (ψ (σ (Classical.choose h)) y)
  else 1

private lemma prod_coordFactor_eq {Ω : Type*} {m M : ℕ} (ψ : Fin m → Ω → ℂ)
    {i : Fin m → Fin M} (hi : Function.Injective i) (σ : Equiv.Perm (Fin m)) (x : Fin M → Ω) :
    ∏ j : Fin M, coordFactor ψ i σ j (x j) =
      ∏ k : Fin m, (ψ k (x (i k)) * star (ψ (σ k) (x (i k)))) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image i))]
  · rw [Finset.prod_image fun a _ b _ hab ↦ hi hab]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hex : ∃ k' : Fin m, i k' = i k := ⟨k, rfl⟩
    simp [coordFactor, hex, hi (Classical.choose_spec hex)]
  · intro j _ hj
    have hnot : ¬∃ k : Fin m, i k = j := fun ⟨k, hk⟩ ↦
      hj (hk ▸ Finset.mem_image_of_mem i (Finset.mem_univ k))
    simp [coordFactor, hnot]

private lemma integrable_mul_star_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ f y * star (g y)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hfy hgy
  simp [hfy, hgy]

private lemma integrable_coordFactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m M : ℕ} {ψ : Fin m → Ω → ℂ} (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (i : Fin m → Fin M) (σ : Equiv.Perm (Fin m)) (j : Fin M) :
    Integrable (coordFactor ψ i σ j) μ := by
  classical
  by_cases h : ∃ k : Fin m, i k = j
  · have heq : coordFactor ψ i σ j =
        fun y ↦ ψ (Classical.choose h) y * star (ψ (σ (Classical.choose h)) y) := by
      funext y; simp [coordFactor, h]
    rw [heq]
    exact integrable_mul_star_of_memLp (hLp _) (hLp _)
  · have heq : coordFactor ψ i σ j = fun _ ↦ (1 : ℂ) := by
      funext y; simp [coordFactor, h]
    rw [heq]
    exact integrable_const (1 : ℂ)

private lemma integrable_det_empiricalGramian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m M : ℕ} {ψ : Fin m → Ω → ℂ} (hLp : ∀ k, MemLp (ψ k) 2 μ) (c : ℂ) :
    Integrable (fun x : Fin M → Ω ↦ (c • discreteGramian ψ (fun _ ↦ 1) x).det)
      (Measure.pi fun _ : Fin M ↦ μ) := by
  have hfun : (fun x : Fin M → Ω ↦ (c • discreteGramian ψ (fun _ ↦ 1) x).det) =
      fun x : Fin M → Ω ↦ c ^ m *
        ∑ i ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
          ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin M, coordFactor ψ i σ j (x j) := by
    funext x
    rw [Matrix.det_smul, Fintype.card_fin, det_unweighted_discreteGramian_eq_sum_injective]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [prod_coordFactor_eq ψ (Finset.mem_filter.mp hi).2 σ x]
  rw [hfun]
  refine Integrable.const_mul ?_ (c ^ m)
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun σ _ ↦ ?_
  have hprod : Integrable (fun x : Fin M → Ω ↦ ∏ j : Fin M, coordFactor ψ i σ j (x j))
      (Measure.pi fun _ : Fin M ↦ μ) :=
    Integrable.fintype_prod fun j ↦ integrable_coordFactor hLp i σ j
  simpa [zsmul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- **General finite-measure formula for the expected empirical Gramian determinant**: for a finite
measure `μ` on `Ω` and `L_2(μ)`-orthonormal functions `ψ : Fin m → Ω → ℂ`, if `0 < M` and `m ≤ M`,
the integral over `Ω^M` of `det ((1 / M) • discreteGramian ψ 1 x)` equals
`μ(Ω)^{M - m} * ∏ k : Fin m, ((M - k) / M)`. -/
theorem integral_det_empiricalGramian_finiteMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {m M : ℕ} (hM : 0 < M) (hmM : m ≤ M) {ψ : Fin m → Ω → ℂ}
    (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) :
    ∫ x : Fin M → Ω, ((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
      ∂(Measure.pi fun _ ↦ μ) =
      ((μ.real Set.univ : ℂ) ^ (M - m)) * ∏ k : Fin m, (((M - k.1 : ℕ) : ℂ) / (M : ℂ)) := by
  classical
  let ν : Measure (Fin M → Ω) := Measure.pi fun _ ↦ μ
  let injSet : Finset (Fin m → Fin M) := Finset.univ.filter Function.Injective
  have hfun : (fun x : Fin M → Ω ↦ ((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det) =
      fun x : Fin M → Ω ↦ (1 / (M : ℂ)) ^ m *
        ∑ i ∈ injSet, ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin M, coordFactor ψ i σ j (x j) := by
    funext x
    rw [Matrix.det_smul, Fintype.card_fin, det_unweighted_discreteGramian_eq_sum_injective]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [prod_coordFactor_eq ψ (Finset.mem_filter.mp hi).2 σ x, zsmul_eq_mul]
  rw [hfun, integral_const_mul, integral_finsetSum]
  · have hinterior : ∀ i ∈ injSet,
        (∫ x : Fin M → Ω, ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin M, coordFactor ψ i σ j (x j) ∂ν) =
          (μ.real Set.univ : ℂ) ^ (M - m) := by
      intro i hi
      have hinj : Function.Injective i := (Finset.mem_filter.mp hi).2
      rw [integral_finsetSum]
      · have hterm : ∀ σ : Equiv.Perm (Fin m),
            (∫ x : Fin M → Ω,
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin M, coordFactor ψ i σ j (x j) ∂ν) =
              if σ = 1 then (μ.real Set.univ : ℂ) ^ (M - m) else 0 := by
          intro σ
          rw [integral_const_mul, integral_fintype_prod_eq_prod]
          let s : Finset (Fin M) := Finset.univ.image i
          rw [← Finset.prod_mul_prod_compl s]
          have hs_prod : ∏ j ∈ s, (∫ y, coordFactor ψ i σ j y ∂μ) =
              if σ = 1 then 1 else 0 := by
            rw [Finset.prod_image fun a _ b _ hab ↦ hinj hab]
            have hfactors : ∏ k : Fin m, (∫ y, coordFactor ψ i σ (i k) y ∂μ) =
                ∏ k : Fin m, (if k = σ k then (1 : ℂ) else 0) := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              have hex : ∃ k' : Fin m, i k' = i k := ⟨k, rfl⟩
              have hcf : coordFactor ψ i σ (i k) = fun y ↦ ψ k y * star (ψ (σ k) y) := by
                funext y; simp [coordFactor, hex, hinj (Classical.choose_spec hex)]
              rw [hcf, horth k (σ k)]
            rw [hfactors]
            by_cases hσ : σ = 1
            · subst hσ; simp
            · simp only [hσ, ↓reduceIte]
              have hne : ∃ k : Fin m, k ≠ σ k := by
                by_contra hall
                push Not at hall
                exact hσ (Equiv.ext fun k ↦ (hall k).symm)
              rcases hne with ⟨k₀, hk₀⟩
              exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
          have hsc_prod : ∏ j ∈ sᶜ, (∫ y, coordFactor ψ i σ j y ∂μ) =
              (μ.real Set.univ : ℂ) ^ (M - m) := by
            have hconst : ∀ j ∈ sᶜ, (∫ y, coordFactor ψ i σ j y ∂μ) = (μ.real Set.univ : ℂ) := by
              intro j hj
              rw [Finset.mem_compl, Finset.mem_image] at hj
              have hnot : ¬∃ k : Fin m, i k = j := fun ⟨k, hk⟩ ↦ hj ⟨k, Finset.mem_univ k, hk⟩
              have hcf : coordFactor ψ i σ j = fun _ ↦ (1 : ℂ) := by
                funext y; simp [coordFactor, hnot]
              rw [hcf, integral_const]
              simp [Complex.real_smul]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_compl,
              Fintype.card_fin, Finset.card_image_of_injective _ hinj, Finset.card_fin]
          rw [hs_prod, hsc_prod]
          by_cases hσ : σ = 1 <;> simp [hσ]
        simp [hterm]
      · intro σ _
        exact (Integrable.fintype_prod fun j ↦ integrable_coordFactor hLp i σ j).const_mul _
    rw [Finset.sum_congr rfl hinterior, Finset.sum_const, nsmul_eq_mul]
    have hcard_inj : (injSet.card : ℂ) = ∏ k : Fin m, ((M : ℂ) - (k.1 : ℂ)) := by
      have hemb : injSet.card = Fintype.card (Fin m ↪ Fin M) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
            invFun := fun e ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hemb, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun k _ ↦ Nat.cast_sub (k.2.le.trans hmM)
    have hprod_sub : ∏ k : Fin m, (((M - k.1 : ℕ) : ℂ) / (M : ℂ)) =
        ∏ k : Fin m, (((M : ℂ) - (k.1 : ℂ)) / (M : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Nat.cast_sub (k.2.le.trans hmM)]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [hcard_inj, hprod_sub, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      one_div, inv_pow]
    ring
  · intro i _
    exact integrable_finsetSum _ fun σ _ ↦
      (Integrable.fintype_prod fun j ↦ integrable_coordFactor hLp i σ j).const_mul _

/-- Real-part version of `Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure`. -/
theorem integral_det_empiricalGramian_finiteMeasure_re {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m M : ℕ} (hM : 0 < M) (hmM : m ≤ M)
    {ψ : Fin m → Ω → ℂ} (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) :
    (∫ x : Fin M → Ω, (((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det).re
      ∂(Measure.pi fun _ ↦ μ)) =
      (μ.real Set.univ) ^ (M - m) * ∏ k : Fin m, (((M - k.1 : ℕ) : ℝ) / (M : ℝ)) := by
  have hint := integrable_det_empiricalGramian (μ := μ) (M := M) hLp (1 / (M : ℂ))
  have hre : (∫ x : Fin M → Ω, (((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det).re
      ∂(Measure.pi fun _ ↦ μ)) =
      (∫ x : Fin M → Ω, ((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
        ∂(Measure.pi fun _ ↦ μ)).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hre, integral_det_empiricalGramian_finiteMeasure μ hM hmM hLp horth]
  have hcast : (((μ.real Set.univ : ℂ) ^ (M - m)) *
      ∏ k : Fin m, (((M - k.1 : ℕ) : ℂ) / (M : ℂ))) =
      (((μ.real Set.univ ^ (M - m) * ∏ k : Fin m, (((M - k.1 : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- **Expected empirical Gramian determinant under a probability measure**: for a probability
measure `μ` on `Ω` and `L_2(μ)`-orthonormal functions `ψ : Fin m → Ω → ℂ`, if `0 < M` and `m ≤ M`,
the expectation over `Ω^M` of `det ((1 / M) • discreteGramian ψ 1 x)` equals
`∏ k : Fin m, ((M - k) / M)`. -/
theorem integral_det_empiricalGramian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m M : ℕ} (hM : 0 < M) (hmM : m ≤ M) {ψ : Fin m → Ω → ℂ}
    (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) :
    ∫ x : Fin M → Ω, ((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
      ∂(Measure.pi fun _ ↦ μ) =
      ∏ k : Fin m, (((M - k.1 : ℕ) : ℂ) / (M : ℂ)) := by
  rw [integral_det_empiricalGramian_finiteMeasure μ hM hmM hLp horth]
  simp [probReal_univ]

/-- Real-part expectation of the empirical Gramian determinant under a probability measure `μ`. -/
theorem integral_det_empiricalGramian_re {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m M : ℕ} (hM : 0 < M) (hmM : m ≤ M) {ψ : Fin m → Ω → ℂ}
    (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) :
    (∫ x : Fin M → Ω, (((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det).re
      ∂(Measure.pi fun _ ↦ μ)) =
      ∏ k : Fin m, (((M - k.1 : ℕ) : ℝ) / (M : ℝ)) := by
  rw [integral_det_empiricalGramian_finiteMeasure_re μ hM hmM hLp horth]
  simp [probReal_univ]

/-- Bridge from `Orthonormal ℂ (v : Fin m → Lp ℂ 2 μ)` to `MemLp` and integral orthonormality of
representatives. -/
theorem memLp_and_integral_mul_star_of_orthonormal_Lp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {v : Fin m → Lp ℂ 2 μ} (hv : Orthonormal ℂ v) :
    (∀ k, MemLp (v k) 2 μ) ∧
      ∀ k l, ∫ y, v k y * star (v l y) ∂μ = if k = l then 1 else 0 := by
  refine ⟨fun k ↦ Lp.mem_Lp_iff_memLp.mp (v k).2, fun k l ↦ ?_⟩
  have hinner : @inner ℂ (Lp ℂ 2 μ) _ (v l) (v k) = if l = k then 1 else 0 :=
    orthonormal_iff_ite.mp hv l k
  rw [L2.inner_def] at hinner
  have hcomm : (∫ y, @inner ℂ ℂ _ (v l y) (v k y) ∂μ) = ∫ y, v k y * star (v l y) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [← hcomm, hinner]
  by_cases hkl : k = l <;> simp [hkl, eq_comm]

/-- Specialization of `Papers.arxiv_2412_02489.integral_det_empiricalGramian` to an orthonormal
family `v : Fin m → Lp ℂ 2 μ`. -/
theorem integral_det_empiricalGramian_of_orthonormal_Lp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m M : ℕ} (hM : 0 < M) (hmM : m ≤ M)
    {v : Fin m → Lp ℂ 2 μ} (hv : Orthonormal ℂ v) :
    ∫ x : Fin M → Ω,
      ((1 / (M : ℂ)) • discreteGramian (fun k y ↦ v k y) (fun _ ↦ 1) x).det
        ∂(Measure.pi fun _ ↦ μ) =
      ∏ k : Fin m, (((M - k.1 : ℕ) : ℂ) / (M : ℂ)) := by
  obtain ⟨hLp, horth⟩ := memLp_and_integral_mul_star_of_orthonormal_Lp hv
  exact integral_det_empiricalGramian μ hM hmM hLp horth

/-- **Finite-measure scaling counterexample**: on the compact interval `Ω = Set.Icc (0 : ℝ) 2`
equipped with subtype Lebesgue measure `μ = Measure.comap Subtype.val volume`
(`μ.real Set.univ = 2`), there exists a continuous `L_2(μ)`-orthonormal family
`ψ : Fin 1 → Set.Icc (0 : ℝ) 2 → ℂ` for which, at `m = 1` and `M = 2` (`1 ≤ 2`), the integral over
`Fin 2 → Ω` of the empirical Gramian determinant equals `2`, which differs from
`∏ k : Fin 1, ((2 - k.1) / 2) = 1`. -/
theorem exists_counterexample_meandeterminant_nonprob :
    let Ω := Set.Icc (0 : ℝ) 2
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    IsFiniteMeasure μ ∧ ∃ ψ : Fin 1 → Ω → ℂ,
      μ.real Set.univ = 2 ∧
      Continuous (ψ 0) ∧
      (∀ k, MemLp (ψ k) 2 μ) ∧
      (∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) ∧
      ∫ x : Fin 2 → Ω, ((1 / (2 : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
        ∂(Measure.pi fun _ ↦ μ) = 2 ∧
      ∫ x : Fin 2 → Ω, ((1 / (2 : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
        ∂(Measure.pi fun _ ↦ μ) ≠ ∏ k : Fin 1, (((2 - k.1 : ℕ) : ℂ) / (2 : ℂ)) := by
  intro Ω μ
  have hemb : MeasurableEmbedding (Subtype.val : Ω → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hμ_univ : μ Set.univ = 2 := by
    rw [hemb.comap_apply, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofNat_lt_top⟩
  have hμ_real : μ.real Set.univ = 2 := by rw [measureReal_def, hμ_univ]; norm_num
  let ψ : Fin 1 → Ω → ℂ := fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hLp : ∀ k : Fin 1, MemLp (ψ k) 2 μ := fun _ ↦ memLp_const _
  have horth : ∀ k l : Fin 1, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0 := by
    intro k l
    fin_cases k; fin_cases l
    have hconst : (fun y : Ω ↦ ψ 0 y * star (ψ 0 y)) = fun _ ↦ ((2⁻¹ : ℝ) : ℂ) := by
      funext y
      simp only [ψ, Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    rw [hconst, integral_const, hμ_real]
    simp [Complex.real_smul]
  have hint_eq : ∫ x : Fin 2 → Ω, ((1 / (2 : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det
      ∂(Measure.pi fun _ ↦ μ) = 2 := by
    have h2 := integral_det_empiricalGramian_finiteMeasure μ (by decide : 0 < 2)
      (by decide : 1 ≤ 2) hLp horth
    rw [Nat.cast_ofNat] at h2
    rw [h2, hμ_real]
    norm_num
  refine ⟨hfin, ψ, hμ_real, continuous_const, hLp, horth, hint_eq, ?_⟩
  rw [hint_eq]; norm_num

private lemma one_sub_sq_div_le_prod_desc {M : ℕ} (hM : 0 < M) :
    ∀ n : ℕ, n ≤ M →
      1 - (n ^ 2 : ℝ) / (M : ℝ) ≤ ∏ k : Fin n, (((M - k.1 : ℕ) : ℝ) / (M : ℝ)) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hnM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hn_le : n ≤ M := Nat.le_of_succ_le hnM
    have hprev := ih hn_le
    have hlast_eq : (((M - n : ℕ) : ℝ) / (M : ℝ)) = 1 - (n : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub hn_le, sub_div, div_self hM_pos.ne']
    rw [hlast_eq]
    have hlast_nonneg : 0 ≤ 1 - (n : ℝ) / (M : ℝ) := hlast_eq ▸ by positivity
    by_cases h1 : 1 - (n ^ 2 : ℝ) / (M : ℝ) ≤ 0
    · have hprod_nonneg : 0 ≤ (∏ i : Fin n, (((M - i.1 : ℕ) : ℝ) / (M : ℝ))) *
          (1 - (n : ℝ) / (M : ℝ)) :=
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) hlast_nonneg
      have hstep : 1 - (((n + 1 : ℕ) ^ 2 : ℝ) / (M : ℝ)) ≤ 1 - (n ^ 2 : ℝ) / (M : ℝ) := by
        gcongr; exact Nat.le_succ n
      exact hstep.trans (h1.trans hprod_nonneg)
    · push Not at h1
      calc
        1 - (((n + 1 : ℕ) ^ 2 : ℝ) / (M : ℝ))
            ≤ 1 - (n ^ 2 : ℝ) / (M : ℝ) - (n : ℝ) / (M : ℝ) := by
          push_cast
          have hsub : ((n : ℝ) ^ 2 + (n : ℝ)) / (M : ℝ) ≤ (((n : ℝ) + 1) ^ 2) / (M : ℝ) := by
            gcongr; nlinarith
          linarith [add_div ((n : ℝ) ^ 2) (n : ℝ) (M : ℝ)]
        _ ≤ (1 - (n ^ 2 : ℝ) / (M : ℝ)) * (1 - (n : ℝ) / (M : ℝ)) := by
          have ha : 0 ≤ (n ^ 2 : ℝ) / (M : ℝ) := by positivity
          have hb : 0 ≤ (n : ℝ) / (M : ℝ) := by positivity
          nlinarith [mul_nonneg ha hb]
        _ ≤ (∏ i : Fin n, (((M - i.1 : ℕ) : ℝ) / (M : ℝ))) * (1 - (n : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hprev hlast_nonneg

/-- **Existence of unweighted samples with determinant close to `1`**: for a probability measure
`μ` on `Ω`, an `L_2(μ)`-orthonormal system `ψ : Fin m → Ω → ℂ`, and any `ε > 0`, there exist
`M : ℕ` (`0 < M`, `m ≤ M`) and `x : Fin M → Ω` such that the empirical Gramian determinant is at
least `1 - ε`. -/
theorem exists_empiricalGramian_det_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {ψ : Fin m → Ω → ℂ} (hLp : ∀ k, MemLp (ψ k) 2 μ)
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ m ≤ M ∧
      ∃ x : Fin M → Ω, 1 - ε ≤ (((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det).re := by
  let M : ℕ := max (max 1 m) (Nat.ceil ((m ^ 2 : ℝ) / ε) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 m).trans (le_max_left _ _))
  have hmM : m ≤ M := (le_max_right 1 m).trans (le_max_left _ _)
  have hceil_lt : (m ^ 2 : ℝ) / ε < (M : ℝ) := by
    have hle : Nat.ceil ((m ^ 2 : ℝ) / ε) + 1 ≤ M := le_max_right _ _
    have h1 : (m ^ 2 : ℝ) / ε ≤ Nat.ceil ((m ^ 2 : ℝ) / ε) := Nat.le_ceil _
    have h2 : (Nat.ceil ((m ^ 2 : ℝ) / ε) : ℝ) < (M : ℝ) := by exact_mod_cast hle
    exact h1.trans_lt h2
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hfrac_lt : (m ^ 2 : ℝ) / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_real_pos]
    linarith [(div_lt_iff₀ hε).mp hceil_lt]
  let ν : Measure (Fin M → Ω) := Measure.pi fun _ ↦ μ
  let g : (Fin M → Ω) → ℝ :=
    fun x ↦ (((1 / (M : ℂ)) • discreteGramian ψ (fun _ ↦ 1) x).det).re
  have hg_int : Integrable g ν :=
    Complex.reCLM.integrable_comp (integrable_det_empiricalGramian (μ := μ) hLp (1 / (M : ℂ)))
  have hmean : ∫ x, g x ∂ν = ∏ k : Fin m, (((M - k.1 : ℕ) : ℝ) / (M : ℝ)) :=
    integral_det_empiricalGramian_re μ hM_pos hmM hLp horth
  have hmean_gt : 1 - ε < ∫ x, g x ∂ν := by linarith [one_sub_sq_div_le_prod_desc hM_pos m hmM]
  refine ⟨M, hM_pos, hmM, ?_⟩
  by_contra hnone
  push Not at hnone
  have hle : ∫ x, g x ∂ν ≤ ∫ _, (1 - ε) ∂ν :=
    integral_mono hg_int (integrable_const (1 - ε)) fun x ↦ (hnone x).le
  rw [integral_const, probReal_univ, one_smul] at hle
  linarith

end EmpiricalGramianDeterminant

/-! ### Determinant-trace-Christoffel bounds for weighted discrete Gramians -/

section DetTraceBounds

/-- **Determinant-trace-supremum bound in `ℝ≥0∞`**: for `0 < m`, nonnegative weights `α : Fin M → ℝ`
summing to `1`, and nodes `x : Fin M → Ω`, the `m`-th root of `(discreteGramian ψ α x).det.re` is
at most `(discreteGramian ψ α x).trace.re / m`, whose `ENNReal.ofReal` is at most
`(⨆ y : Ω, ENNReal.ofReal (∑ k, ‖ψ k y‖ ^ 2)) / m`. -/
theorem rpow_det_discreteGramian_le_trace_and_sup {Ω : Type*} {m M : ℕ} (hm : 0 < m)
    (ψ : Fin m → Ω → ℂ) {α : Fin M → ℝ} (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (x : Fin M → Ω) :
    (discreteGramian ψ α x).det.re ^ ((1 : ℝ) / m) ≤ (discreteGramian ψ α x).trace.re / m ∧
      ENNReal.ofReal ((discreteGramian ψ α x).det.re ^ ((1 : ℝ) / m)) ≤
        ENNReal.ofReal ((discreteGramian ψ α x).trace.re / m) ∧
      ENNReal.ofReal ((discreteGramian ψ α x).trace.re / m) ≤
        (⨆ y : Ω, ENNReal.ofReal (∑ k : Fin m, ‖ψ k y‖ ^ 2)) / m := by
  have hpsd := posSemidef_discreteGramian ψ hα x
  have hdet_tr :
      (discreteGramian ψ α x).det.re ^ ((1 : ℝ) / m) ≤ (discreteGramian ψ α x).trace.re / m := by
    simpa [Fintype.card_fin] using
      posSemidef_rpow_det_re_le_trace_re_div_card hpsd (by simpa [Fintype.card_fin] using hm)
  refine ⟨hdet_tr, ENNReal.ofReal_le_ofReal hdet_tr, ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ?_ (m : ℝ≥0∞)
  rw [trace_discreteGramian_re,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (hα i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  let S : ℝ≥0∞ := ⨆ y : Ω, ENNReal.ofReal (∑ k : Fin m, ‖ψ k y‖ ^ 2)
  calc
    ∑ i : Fin M, ENNReal.ofReal (α i * ∑ k : Fin m, ‖ψ k (x i)‖ ^ 2)
        = ∑ i : Fin M, ENNReal.ofReal (α i) * ENNReal.ofReal (∑ k : Fin m, ‖ψ k (x i)‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hα i)
    _ ≤ ∑ i : Fin M, ENNReal.ofReal (α i) * S := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      gcongr
      exact le_iSup (fun y : Ω ↦ ENNReal.ofReal (∑ k : Fin m, ‖ψ k y‖ ^ 2)) (x i)
    _ = (∑ i : Fin M, ENNReal.ofReal (α i)) * S := (Finset.sum_mul _ _ S).symm
    _ = S := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hα i, hα_sum, ENNReal.ofReal_one, one_mul]

/-- Companion real `⨆` bound for `(discreteGramian ψ α x).det.re ^ (1 / m)` when the point-norm sum
`y ↦ ∑ k, ‖ψ k y‖ ^ 2` is bounded above on `Ω`. -/
theorem rpow_det_discreteGramian_le_trace_and_iSup_of_bddAbove {Ω : Type*} {m M : ℕ} (hm : 0 < m)
    (ψ : Fin m → Ω → ℂ) {α : Fin M → ℝ} (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (x : Fin M → Ω) (hBdd : BddAbove (Set.range fun y : Ω ↦ ∑ k : Fin m, ‖ψ k y‖ ^ 2)) :
    (discreteGramian ψ α x).det.re ^ ((1 : ℝ) / m) ≤ (discreteGramian ψ α x).trace.re / m ∧
      (discreteGramian ψ α x).trace.re / m ≤ (⨆ y : Ω, ∑ k : Fin m, ‖ψ k y‖ ^ 2) / m := by
  refine ⟨(rpow_det_discreteGramian_le_trace_and_sup hm ψ hα hα_sum x).1, ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  rw [trace_discreteGramian_re]
  calc
    ∑ i : Fin M, α i * ∑ k : Fin m, ‖ψ k (x i)‖ ^ 2
        ≤ ∑ i : Fin M, α i * (⨆ y : Ω, ∑ k : Fin m, ‖ψ k y‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_ciSup hBdd (x i)) (hα i)
    _ = (∑ i : Fin M, α i) * (⨆ y : Ω, ∑ k : Fin m, ‖ψ k y‖ ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = ⨆ y : Ω, ∑ k : Fin m, ‖ψ k y‖ ^ 2 := by rw [hα_sum, one_mul]

end DetTraceBounds

/-! ### Function-space and Hermitian-matrix span dimensions (Lemmas 2.5--2.6 and Remark 2.7) -/

section SpanDimensions

/-- **Equality of function-span and point-evaluation-span dimensions**: for any finite index type
`ι` and family `ψ : ι → Ω → ℂ`, the complex dimension of `span ℂ (range ψ)` in `Ω → ℂ` equals the
complex dimension of `span ℂ {k ↦ ψ k x | x : Ω}` in `ι → ℂ`. -/
theorem finrank_span_functions_eq_finrank_span_eval {Ω ι : Type*} [Finite ι] (ψ : ι → Ω → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range ψ)) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun x : Ω ↦ fun k : ι ↦ ψ k x)) := by
  classical
  cases nonempty_fintype ι
  let T : (ι → ℂ) →ₗ[ℂ] (Ω → ℂ) := Fintype.linearCombination ℂ ψ
  let W : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range fun x : Ω ↦ fun k : ι ↦ ψ k x)
  let Φ : (ι → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (ι → ℂ) :=
    { toFun := fun c ↦
        { toFun := fun v ↦ ∑ k : ι, c k * v k
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a v ↦ by simp [Finset.mul_sum, mul_left_comm] }
      invFun := fun f k ↦ f (Pi.single k 1)
      map_add' := fun c₁ c₂ ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext v; simp [Finset.mul_sum, mul_assoc]
      left_inv := fun c ↦ by funext k; simp [Pi.single_apply]
      right_inv := fun f ↦ by
        apply LinearMap.ext
        intro u
        have hu : u = ∑ k : ι, u k • Pi.single k (1 : ℂ) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm] }
  have hΦ_apply : ∀ (c v : ι → ℂ), Φ c v = ∑ k : ι, c k * v k := fun _ _ ↦ rfl
  have hker_map : (LinearMap.ker T).map (Φ : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ (ι → ℂ)) =
      W.dualAnnihilator := by
    ext f
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      refine Submodule.span_induction (p := fun v _ ↦ Φ c v = 0) ?_ (map_zero _)
        (fun u w _ _ hu hw ↦ by rw [map_add, hu, hw, add_zero])
        (fun a u _ hu ↦ by rw [map_smul, hu, smul_zero]) hv
      rintro _ ⟨x, rfl⟩
      simpa [T, Fintype.linearCombination_apply, hΦ_apply] using congrFun hc x
    · intro hf
      rw [Submodule.mem_dualAnnihilator] at hf
      refine ⟨Φ.symm f, ?_, Φ.apply_symm_apply f⟩
      change Φ.symm f ∈ LinearMap.ker T
      rw [LinearMap.mem_ker]
      funext x
      have hx : f (fun k ↦ ψ k x) = 0 := hf (fun k ↦ ψ k x) (Submodule.subset_span ⟨x, rfl⟩)
      have hsymm : Φ (Φ.symm f) (fun k ↦ ψ k x) = f (fun k ↦ ψ k x) := by simp
      rw [hΦ_apply] at hsymm
      simpa [T, Fintype.linearCombination_apply] using hsymm.trans hx
  have hker_finrank : Module.finrank ℂ (LinearMap.ker T) = Module.finrank ℂ W.dualAnnihilator := by
    rw [← hker_map]
    exact (Φ.finrank_map_eq (LinearMap.ker T)).symm
  have hrk_T := LinearMap.finrank_range_add_finrank_ker T
  rw [Fintype.range_linearCombination] at hrk_T
  have hrk_W := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ψ)) = Module.finrank ℂ W
  omega

/-- The evaluation vectors `fun k ↦ ψ k x` (`x : Ω`) span `ι → ℂ` over `ℂ` if and only if `ψ` is
linearly independent over `ℂ`. -/
theorem span_eval_eq_top_iff_linearIndependent {Ω ι : Type*} [Finite ι] (ψ : ι → Ω → ℂ) :
    Submodule.span ℂ (Set.range fun x : Ω ↦ fun k : ι ↦ ψ k x) = ⊤ ↔ LinearIndependent ℂ ψ := by
  cases nonempty_fintype ι
  let W : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range fun x : Ω ↦ fun k : ι ↦ ψ k x)
  have hW_top : W = ⊤ ↔ Module.finrank ℂ W = Fintype.card ι := by
    rw [← Module.finrank_pi (R := ℂ) (ι := ι)]
    exact ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩
  rw [hW_top, ← finrank_span_functions_eq_finrank_span_eval ψ,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

/-- The set `mathcal{M} = {ψ(x) ⋅ ψ(x)* | x : Ω}` of rank-one Hermitian evaluation matrices. -/
def gramianRange {Ω ι : Type*} (ψ : ι → Ω → ℂ) : Set (Matrix ι ι ℂ) :=
  Set.range fun x : Ω ↦ rankOneHermitian (fun k ↦ ψ k x)

/-- Definitional unfolding of `Papers.arxiv_2412_02489.gramianRange`. -/
theorem gramianRange_def {Ω ι : Type*} (ψ : ι → Ω → ℂ) :
    gramianRange ψ = Set.range fun x : Ω ↦ rankOneHermitian (fun k ↦ ψ k x) :=
  rfl

@[simp, grind =]
theorem mem_gramianRange_iff {Ω ι : Type*} (ψ : ι → Ω → ℂ) (A : Matrix ι ι ℂ) :
    A ∈ gramianRange ψ ↔ ∃ x : Ω, rankOneHermitian (fun k ↦ ψ k x) = A :=
  Iff.rfl

/-- **Equality of pairwise conjugate-product function dimension and complex/real Gramian-span
dimensions**: for a finite index type `ι` and `ψ : ι → Ω → ℂ`,
`dim_ℂ span_ℂ {ψ_k * conj ψ_l} = dim_ℂ span_ℂ (gramianRange ψ) = dim_ℝ span_ℝ (gramianRange ψ)`,
bounded above by `(card ι)^2`. -/
theorem finrank_pairConjSpan_eq_finrank_gramianRange {Ω ι : Type*} [Fintype ι] (ψ : ι → Ω → ℂ) :
    Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun x : Ω ↦ ψ p.1 x * star (ψ p.2 x))) =
      Module.finrank ℂ (Submodule.span ℂ (gramianRange ψ)) ∧
    Module.finrank ℂ (Submodule.span ℂ (gramianRange ψ)) =
      Module.finrank ℝ (Submodule.span ℝ (gramianRange ψ)) ∧
    Module.finrank ℝ (Submodule.span ℝ (gramianRange ψ)) ≤ Fintype.card ι ^ 2 := by
  let φ : ι × ι → Ω → ℂ := fun p x ↦ ψ p.1 x * star (ψ p.2 x)
  have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range φ)) =
      Module.finrank ℂ (Submodule.span ℂ (gramianRange ψ)) := by
    rw [finrank_span_functions_eq_finrank_span_eval φ]
    let E : (ι × ι → ℂ) ≃ₗ[ℂ] Matrix ι ι ℂ :=
      { toFun := fun f ↦ Matrix.of fun k l ↦ f (k, l)
        invFun := fun M p ↦ M p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have himg : (E : (ι × ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ) ''
        (Set.range fun x : Ω ↦ fun p : ι × ι ↦ φ p x) = gramianRange ψ := by
      ext M
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_gramianRange_iff]
      refine exists_congr fun x ↦ ?_
      simp only [← Matrix.ext_iff]
      exact forall₂_congr fun _ _ ↦ Iff.rfl
    rw [← himg, ← Submodule.map_span]
    exact (E.finrank_map_eq _).symm
  let W_ℝ : Submodule ℝ (Matrix ι ι ℂ) := Submodule.span ℝ (gramianRange ψ)
  let W_ℂ : Submodule ℂ (Matrix ι ι ℂ) := Submodule.span ℂ (gramianRange ψ)
  have hW_herm : ∀ A ∈ W_ℝ, A.IsHermitian := by
    intro A hA
    refine Submodule.span_induction (p := fun A _ ↦ A.IsHermitian) ?_ isHermitian_zero
      (fun _ _ _ _ hM hN ↦ hM.add hN) ?_ hA
    · rintro _ ⟨x, rfl⟩; exact isHermitian_rankOneHermitian _
    · intro c M _ hM
      rw [Matrix.IsHermitian, ← Complex.coe_smul, conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hM.eq]
  have hW_sub : W_ℝ ≤ W_ℂ.restrictScalars ℝ := Submodule.span_le.mpr Submodule.subset_span
  let Φ : W_ℝ × W_ℝ →ₗ[ℝ] W_ℂ.restrictScalars ℝ :=
    { toFun := fun p ↦
        ⟨(p.1 : Matrix ι ι ℂ) + Complex.I • (p.2 : Matrix ι ι ℂ),
          W_ℂ.add_mem (hW_sub p.1.2) (W_ℂ.smul_mem Complex.I (hW_sub p.2.2))⟩
      map_add' := fun p q ↦ by apply Subtype.ext; simp [smul_add, add_add_add_comm]
      map_smul' := fun r p ↦ by
        apply Subtype.ext; ext k l
        simp only [RingHom.id_apply, SetLike.val_smul, Prod.smul_fst, Prod.smul_snd,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        ring }
  have hΦ_inj : Function.Injective Φ := by
    intro p q hpq
    rw [← sub_eq_zero] at hpq ⊢
    rw [← map_sub] at hpq
    set d := p - q
    have hd0 : (d.1 : Matrix ι ι ℂ) + Complex.I • (d.2 : Matrix ι ι ℂ) = 0 :=
      congrArg Subtype.val hpq
    have hd_conj : ((d.1 : Matrix ι ι ℂ) + Complex.I • (d.2 : Matrix ι ι ℂ))ᴴ = 0 := by
      rw [hd0, conjTranspose_zero]
    rw [conjTranspose_add, conjTranspose_smul, (hW_herm d.1 d.1.2).eq, (hW_herm d.2 d.2.2).eq,
      Complex.star_def, Complex.conj_I, neg_smul] at hd_conj
    have hd1 : (d.1 : Matrix ι ι ℂ) = 0 := by
      have htwo : (2 : ℂ) • (d.1 : Matrix ι ι ℂ) = 0 := by
        calc
          (2 : ℂ) • (d.1 : Matrix ι ι ℂ)
              = ((d.1 : Matrix ι ι ℂ) + Complex.I • (d.2 : Matrix ι ι ℂ)) +
                  ((d.1 : Matrix ι ι ℂ) + -(Complex.I • (d.2 : Matrix ι ι ℂ))) := by
            ext k l
            simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
            ring
          _ = 0 := by rw [hd0, hd_conj, add_zero]
      exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    have hd2 : (d.2 : Matrix ι ι ℂ) = 0 := by
      rw [hd1, zero_add, smul_eq_zero] at hd0
      exact hd0.resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hd1) (Subtype.ext hd2)
  have hΦ_surj : Function.Surjective Φ := by
    let U : Submodule ℂ (Matrix ι ι ℂ) :=
      { carrier := {M | ∃ a b : W_ℝ, (a : Matrix ι ι ℂ) + Complex.I • (b : Matrix ι ι ℂ) = M}
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by simp [smul_add, add_add_add_comm]⟩
        smul_mem' := by
          rintro z _ ⟨a, b, rfl⟩
          refine ⟨z.re • a - z.im • b, z.im • a + z.re • b, ?_⟩
          ext k l
          simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, Matrix.add_apply,
            Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
          have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
          conv_rhs => rw [hz]
          ring_nf
          simp [Complex.I_sq]
          ring }
    have hW_le_U : W_ℂ ≤ U :=
      Submodule.span_le.mpr fun M hM ↦ ⟨⟨M, Submodule.subset_span hM⟩, 0, by simp⟩
    intro y
    obtain ⟨a, b, hab⟩ := hW_le_U y.2
    exact ⟨(a, b), Subtype.ext hab⟩
  have h2 : Module.finrank ℂ W_ℂ = Module.finrank ℝ W_ℝ := by
    have he := (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq
    rw [Module.finrank_prod] at he
    have hmul := Module.finrank_mul_finrank ℝ ℂ W_ℂ
    rw [Complex.finrank_real_complex] at hmul
    change Module.finrank ℝ W_ℝ + Module.finrank ℝ W_ℝ = Module.finrank ℝ W_ℂ at he
    omega
  have h3 : Module.finrank ℝ W_ℝ ≤ Fintype.card ι ^ 2 := by
    rw [← h2]
    calc
      Module.finrank ℂ W_ℂ ≤ Module.finrank ℂ (Matrix ι ι ℂ) := Submodule.finrank_le W_ℂ
      _ = Fintype.card ι ^ 2 := by rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  exact ⟨h1, h2, h3⟩

/-- **Discrepancy between complex and real spans of conjugate products**: for the constant system
`ψ : Fin 2 → Unit → ℂ` with `ψ 0 _ = 1` and `ψ 1 _ = Complex.I`, the complex span of
`{ψ_k * conj ψ_l}` has complex dimension `1` while its real span has real dimension `2`. -/
theorem exists_pairConjSpan_finrank_complex_ne_real :
    let ψ : Fin 2 → Unit → ℂ := ![fun _ ↦ 1, fun _ ↦ Complex.I]
    let S : Set (Unit → ℂ) :=
      Set.range fun p : Fin 2 × Fin 2 ↦ fun x : Unit ↦ ψ p.1 x * star (ψ p.2 x)
    Module.finrank ℂ (Submodule.span ℂ S) = 1 ∧
      Module.finrank ℝ (Submodule.span ℝ S) = 2 := by
  intro ψ S
  have h1_mem : (fun _ : Unit ↦ (1 : ℂ)) ∈ S := ⟨(0, 0), by funext u; simp [ψ]⟩
  have hI_mem : (fun _ : Unit ↦ Complex.I) ∈ S := ⟨(1, 0), by funext u; simp [ψ]⟩
  have hspan_C : Submodule.span ℂ S = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = f () • (fun _ : Unit ↦ (1 : ℂ)) := by funext u; simp
    rw [hf]
    exact Submodule.smul_mem _ (f ()) (Submodule.subset_span h1_mem)
  have hspan_R : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = (f ()).re • (fun _ : Unit ↦ (1 : ℂ)) +
        (f ()).im • (fun _ : Unit ↦ Complex.I) := by
      funext u; simp [Complex.real_smul]
    rw [hf]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span h1_mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span hI_mem))
  refine ⟨?_, ?_⟩
  · rw [hspan_C, finrank_top, Module.finrank_pi, Fintype.card_unit]
  · rw [hspan_R, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, one_smul, Complex.finrank_real_complex]

end SpanDimensions

/-! ### Carathéodory subsampling and compactness for Hermitian Gramians (Proposition 2.8) -/

section CaratheodorySubsampling

/-- Zero-weight padding of a discrete Gramian along an injective index embedding `emb : κ ↪ σ`. -/
private lemma extend_discreteGramian {Ω ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (ψ : ι → Ω → ℂ) (emb : κ ↪ σ) (y₀ : κ → Ω) (x₀ : Ω) (β₀ : κ → ℝ)
    (hβ₀ : ∀ i, 0 ≤ β₀ i) (T : Set Ω) (hy₀ : ∀ i, y₀ i ∈ T) (hx₀ : x₀ ∈ T) :
    let y : σ → Ω := Function.extend emb y₀ (fun _ ↦ x₀)
    let β : σ → ℝ := Function.extend emb β₀ 0
    (∀ j, y j ∈ T) ∧ (∀ j, 0 ≤ β j) ∧ (∑ j, β j = ∑ i, β₀ i) ∧
      discreteGramian ψ β₀ y₀ = discreteGramian ψ β y := by
  classical
  intro y β
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only [y]
    by_cases hj : ∃ i : κ, emb i = j
    · rcases hj with ⟨i, rfl⟩; rw [emb.injective.extend_apply]; exact hy₀ i
    · rw [Function.extend_apply' _ _ _ hj]; exact hx₀
  · dsimp only [β]
    by_cases hj : ∃ i : κ, emb i = j
    · rcases hj with ⟨i, rfl⟩; rw [emb.injective.extend_apply]; exact hβ₀ i
    · rw [Function.extend_apply' _ _ _ hj]; exact le_rfl
  · exact (Fintype.sum_of_injective emb emb.injective β₀ β
      (fun j hj ↦ Function.extend_apply' β₀ (0 : σ → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply β₀ 0 i).symm).symm
  · rw [discreteGramian_def, discreteGramian_def]
    exact Fintype.sum_of_injective emb emb.injective
      (fun i ↦ (β₀ i : ℂ) • rankOneHermitian (fun k ↦ ψ k (y₀ i)))
      (fun j ↦ (β j : ℂ) • rankOneHermitian (fun k ↦ ψ k (y j)))
      (fun j hj ↦ by simp [β, Function.extend_apply' _ _ _ hj])
      (fun i ↦ by simp [β, y, emb.injective.extend_apply])

/-- **Positive-weight conic Carathéodory subsampling**: any weighted discrete Gramian
`discreteGramian ψ α x` with nonnegative weights `α : Fin M → ℝ` equals `discreteGramian ψ β y`
for at most `N = dim_ℂ span_ℂ {ψ_k * conj ψ_l}` nodes `y j ∈ range x` with strictly positive
weights `β j > 0`. -/
theorem exists_pos_conic_caratheodory_gramian {Ω ι : Type*} [Finite ι] (ψ : ι → Ω → ℂ)
    {M : ℕ} {α : Fin M → ℝ} (hα : ∀ i, 0 ≤ α i) (x : Fin M → Ω) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun y : Ω ↦ ψ p.1 y * star (ψ p.2 y)))
    ∃ (K : ℕ) (_ : K ≤ N) (y : Fin K → Ω) (β : Fin K → ℝ),
      (∀ j, y j ∈ Set.range x) ∧ (∀ j, 0 < β j) ∧
        discreteGramian ψ α x = discreteGramian ψ β y := by
  cases nonempty_fintype ι
  intro N
  let W : Submodule ℝ (Matrix ι ι ℂ) := Submodule.span ℝ (gramianRange ψ)
  have hNW : Module.finrank ℝ W = N := by
    have hdim := finrank_pairConjSpan_eq_finrank_gramianRange ψ
    exact hdim.2.1.symm.trans hdim.1.symm
  let gW : Fin M → W := fun i ↦
    ⟨rankOneHermitian (fun k ↦ ψ k (x i)), Submodule.subset_span ⟨x i, rfl⟩⟩
  let S_x : Set W := Set.range gW
  let a_W : W := ∑ i : Fin M, α i • gW i
  have ha_mem : a_W ∈ PointedCone.hull ℝ S_x :=
    Submodule.sum_mem (PointedCone.hull ℝ S_x) fun i _ ↦
      PointedCone.smul_mem (PointedCone.hull ℝ S_x) (hα i) (PointedCone.subset_hull ⟨i, rfl⟩)
  obtain ⟨K, hKW, β, v, hβ_pos, hv_mem, -, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull ha_mem
  choose idx hidx using fun j : Fin K ↦ hv_mem j
  refine ⟨K, hNW ▸ hKW, fun j ↦ x (idx j), β, fun j ↦ ⟨idx j, rfl⟩, hβ_pos, ?_⟩
  have hval := congrArg Subtype.val hsum
  simp only [a_W, Submodule.coe_sum, SetLike.val_smul, gW, ← hidx, ← Complex.coe_smul] at hval
  exact hval.symm

/-- **Conic Carathéodory subsampling (`Fin N` form)**: for `0 < M`, nonnegative weights
`α : Fin M → ℝ`, and nodes `x : Fin M → Ω`, there exist `y : Fin N → Ω` inside `Set.range x` and
nonnegative weights `β : Fin N → ℝ` such that `discreteGramian ψ α x = discreteGramian ψ β y`. -/
theorem exists_conic_caratheodory_gramian {Ω ι : Type*} [Finite ι] (ψ : ι → Ω → ℂ)
    {M : ℕ} (hM : 0 < M) {α : Fin M → ℝ} (hα : ∀ i, 0 ≤ α i) (x : Fin M → Ω) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun y : Ω ↦ ψ p.1 y * star (ψ p.2 y)))
    ∃ (y : Fin N → Ω) (β : Fin N → ℝ),
      (∀ j, y j ∈ Set.range x) ∧ (∀ j, 0 ≤ β j) ∧
        discreteGramian ψ α x = discreteGramian ψ β y := by
  classical
  intro N
  obtain ⟨K, hKN, y₀, β₀, hy₀, hβ₀, heq⟩ := exists_pos_conic_caratheodory_gramian ψ hα x
  obtain ⟨hy, hβ, -, hgram⟩ := extend_discreteGramian ψ (Fin.castLEEmb hKN) y₀ (x ⟨0, hM⟩) β₀
    (fun i ↦ (hβ₀ i).le) (Set.range x) hy₀ ⟨⟨0, hM⟩, rfl⟩
  exact ⟨_, _, hy, hβ, heq.trans hgram⟩

/-- **Conic Carathéodory representation on `PointedCone.hull ℝ (gramianRange ψ)`**: on a nonempty
domain `Ω`, every matrix `A ∈ PointedCone.hull ℝ (gramianRange ψ)` is of the form
`discreteGramian ψ β y` for `y : Fin N → Ω` and nonnegative `β : Fin N → ℝ`. -/
theorem exists_conic_caratheodory_mem_hull_gramianRange {Ω ι : Type*} [Nonempty Ω] [Finite ι]
    (ψ : ι → Ω → ℂ) {A : Matrix ι ι ℂ} (hA : A ∈ PointedCone.hull ℝ (gramianRange ψ)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun y : Ω ↦ ψ p.1 y * star (ψ p.2 y)))
    ∃ (y : Fin N → Ω) (β : Fin N → ℝ),
      (∀ j, 0 ≤ β j) ∧ A = discreteGramian ψ β y := by
  classical
  intro N
  rw [PointedCone.mem_hull_set] at hA
  rcases hA with ⟨f, hf_supp, hf_nonneg, hf_sum⟩
  let e : Fin f.support.card ≃ f.support := f.support.equivFin.symm
  choose node hnode using fun i : Fin f.support.card ↦ hf_supp (e i).2
  let α : Fin f.support.card → ℝ := fun i ↦ f (e i)
  have hα : ∀ i, 0 ≤ α i := fun i ↦ hf_nonneg (e i)
  have hA_eq : A = discreteGramian ψ α node := by
    rw [← hf_sum, Finsupp.sum, discreteGramian_def, ← Finset.sum_coe_sort f.support]
    refine (Equiv.sum_comp e fun m : f.support ↦ (f m : ℝ) • (m : Matrix ι ι ℂ)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [α, ← hnode i]
  obtain ⟨K, hKN, y₀, β₀, -, hβ₀, heq⟩ := exists_pos_conic_caratheodory_gramian ψ hα node
  obtain ⟨-, hβ, -, hgram⟩ := extend_discreteGramian ψ (Fin.castLEEmb hKN) y₀
    (Classical.arbitrary Ω) β₀ (fun i ↦ (hβ₀ i).le) Set.univ (fun _ ↦ Set.mem_univ _)
    (Set.mem_univ _)
  exact ⟨_, _, hβ, hA_eq.trans (heq.trans hgram)⟩

/-- **Convex Carathéodory subsampling**: for nonnegative weights `α : Fin M → ℝ` summing to `1` and
nodes `x : Fin M → Ω`, there exist `z : Fin (N + 1) → Ω` inside `Set.range x` and nonnegative
weights `γ : Fin (N + 1) → ℝ` summing to `1` such that
`discreteGramian ψ α x = discreteGramian ψ γ z`. -/
theorem exists_convex_caratheodory_gramian {Ω ι : Type*} [Finite ι] (ψ : ι → Ω → ℂ)
    {M : ℕ} {α : Fin M → ℝ} (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) (x : Fin M → Ω) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun y : Ω ↦ ψ p.1 y * star (ψ p.2 y)))
    ∃ (z : Fin (N + 1) → Ω) (γ : Fin (N + 1) → ℝ),
      (∀ j, z j ∈ Set.range x) ∧ (∀ j, 0 ≤ γ j) ∧ ∑ j, γ j = 1 ∧
        discreteGramian ψ α x = discreteGramian ψ γ z := by
  classical
  cases nonempty_fintype ι
  intro N
  let W : Submodule ℝ (Matrix ι ι ℂ) := Submodule.span ℝ (gramianRange ψ)
  have hNW : Module.finrank ℝ W = N := by
    have hdim := finrank_pairConjSpan_eq_finrank_gramianRange ψ
    exact hdim.2.1.symm.trans hdim.1.symm
  let gW : Fin M → W := fun i ↦
    ⟨rankOneHermitian (fun k ↦ ψ k (x i)), Submodule.subset_span ⟨x i, rfl⟩⟩
  let S_x : Set W := Set.range gW
  let a_W : W := ∑ i : Fin M, α i • gW i
  have ha_mem : a_W ∈ convexHull ℝ S_x :=
    (convex_convexHull ℝ S_x).sum_mem (fun i _ ↦ hα i) hα_sum
      fun i _ ↦ subset_convexHull ℝ S_x ⟨i, rfl⟩
  obtain ⟨κ, _, zW, w, hzs, haff, hw₀, hw₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull ha_mem
  have hκ_ne : Nonempty κ := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw₁
  obtain ⟨i₀⟩ := hκ_ne
  have hcard : Fintype.card κ ≤ Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin, ← hNW]
    exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose idx hidx using fun i : κ ↦ hzs (Set.mem_range_self i)
  let z₀ : κ → Ω := fun i ↦ x (idx i)
  have hval := congrArg Subtype.val hsum
  simp only [a_W, Submodule.coe_sum, SetLike.val_smul, gW, ← hidx, ← Complex.coe_smul] at hval
  have hdg : discreteGramian ψ α x = discreteGramian ψ w z₀ := hval.symm
  obtain ⟨hz, hγ, hγ_sum, hgram⟩ := extend_discreteGramian ψ emb z₀ (z₀ i₀) w
    (fun i ↦ (hw₀ i).le) (Set.range x) (fun i ↦ ⟨idx i, rfl⟩) ⟨idx i₀, rfl⟩
  exact ⟨_, _, hz, hγ, hγ_sum.trans hw₁, hdg.trans hgram⟩

/-- **Convex Carathéodory representation on `convexHull ℝ (gramianRange ψ)`**: every matrix
`A ∈ convexHull ℝ (gramianRange ψ)` is of the form `discreteGramian ψ γ z` for
`z : Fin (N + 1) → Ω` and nonnegative weights `γ : Fin (N + 1) → ℝ` summing to `1`. -/
theorem exists_convex_caratheodory_mem_convexHull_gramianRange {Ω ι : Type*} [Finite ι]
    (ψ : ι → Ω → ℂ) {A : Matrix ι ι ℂ} (hA : A ∈ convexHull ℝ (gramianRange ψ)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : ι × ι ↦ fun y : Ω ↦ ψ p.1 y * star (ψ p.2 y)))
    ∃ (z : Fin (N + 1) → Ω) (γ : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ γ j) ∧ ∑ j, γ j = 1 ∧ A = discreteGramian ψ γ z := by
  classical
  intro N
  obtain ⟨κ, _, zM, w, hzs, -, hw₀, hw₁, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hA
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  choose node hnode using fun i : Fin (Fintype.card κ) ↦ hzs (Set.mem_range_self (e i))
  let α : Fin (Fintype.card κ) → ℝ := fun i ↦ w (e i)
  have hα : ∀ i, 0 ≤ α i := fun i ↦ (hw₀ (e i)).le
  have hα_sum : ∑ i, α i = 1 := by
    rw [← hw₁]
    exact Equiv.sum_comp e w
  have hA_eq : A = discreteGramian ψ α node := by
    rw [← hsum, discreteGramian_def]
    refine (Equiv.sum_comp e fun k : κ ↦ w k • zM k).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [α, ← hnode i]
  obtain ⟨z, γ, -, hγ, hγ_sum, heq⟩ := exists_convex_caratheodory_gramian ψ hα hα_sum node
  exact ⟨z, γ, hγ, hγ_sum, hA_eq.trans heq⟩

/-- **Compactness of the convex hull of rank-one Gramians**: when `Ω` is a compact topological
space and every `ψ k : Ω → ℂ` is continuous (`[Finite ι]`), `convexHull ℝ (gramianRange ψ)` is
compact in `Matrix ι ι ℂ`. -/
theorem isCompact_convexHull_gramianRange {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Finite ι] {ψ : ι → Ω → ℂ} (hψ : ∀ k, Continuous (ψ k)) :
    IsCompact (convexHull ℝ (gramianRange ψ)) := by
  cases nonempty_fintype ι
  have hcont : Continuous (fun x : Ω ↦ rankOneHermitian (fun k ↦ ψ k x)) :=
    continuous_matrix fun k l ↦ (hψ k).mul (hψ l).star
  exact (isCompact_range hcont).convexHull

end CaratheodorySubsampling

end Papers.arxiv_2412_02489
