module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Papers.arxiv_2404_08297.RKHS
public import Papers.arxiv_2404_08297.SignalSpaces

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis

/-!
# Legendre Signal Basis, Finite-Subspace Reduction, and Benchmark Kernels

This module formalizes the shifted Legendre orthonormal basis on the finite-horizon signal space
`L₂([0, T], ℝ)` (`ContFiniteSignal T ℝ`), arbitrary-precision polynomial approximation, the
isometric Legendre coefficient representation in `ℓ₂(ℕ, ℝ)` (`DiscHalfLineSignal ℝ`), finite
`m`-term subspace reduction to `ℝᵐ` (`EuclideanSpace ℝ (Fin m)`), the `9`-signal benchmark input
dataset on `[0, 20]`, and the operator-valued Gaussian, Laplacian, and bilinear reproducing kernels
from `arXiv:2404.08297v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.legendreRealPoly`, `Papers.arxiv_2404_08297.legendreOneIndexed`,
  `Papers.arxiv_2404_08297.derivative_legendreOneIndexed_add_two`,
  `Papers.arxiv_2404_08297.deriv_eval_legendreOneIndexed_add_two`,
  `Papers.arxiv_2404_08297.not_exists_orthogonal_of_literal_legendre_recurrence`: `0`-indexed and
  `1`-indexed Legendre polynomials over `ℝ`, the repaired `(2i + 1)` derivative recurrence, and
  impossibility of orthogonality under the literal `(2i + 2)` recurrence (including after nonzero
  scalar rescaling or affine pullback to `[0, T]`).
* `Papers.arxiv_2404_08297.integral_legendreRealPoly_mul`,
  `Papers.arxiv_2404_08297.shiftedLegendreOnPoly`,
  `Papers.arxiv_2404_08297.integral_shiftedLegendreOnPoly_mul`,
  `Papers.arxiv_2404_08297.legendreSignalBasis`,
  `Papers.arxiv_2404_08297.exists_norm_sub_legendre_partialSum_lt`: `L₂([-1, 1])` orthogonality
  and squared norms of Legendre polynomials, normalized shifted Legendre polynomials on `[0, T]`,
  the complete orthonormal `HilbertBasis` of `ContFiniteSignal T ℝ`, and arbitrary-precision
  finite-degree polynomial approximation.
* `Papers.arxiv_2404_08297.legendreCoeffs`, `Papers.arxiv_2404_08297.legendreCoeffOp`,
  `Papers.arxiv_2404_08297.isNonnegOp_legendreCoeffOp_iff`,
  `Papers.arxiv_2404_08297.legendreSynthesisLI`, `Papers.arxiv_2404_08297.legendreAnalysisCLM`,
  `Papers.arxiv_2404_08297.legendreSubspace`, `Papers.arxiv_2404_08297.legendreSubspaceEquiv`,
  `Papers.arxiv_2404_08297.finrank_legendreSubspace`,
  `Papers.arxiv_2404_08297.legendreSubspaceOp`, `Papers.arxiv_2404_08297.legendreProjectedOp`:
  Legendre coefficient isometry, equivalence of operator nonnegativity in signal and coefficient
  coordinates, and `m`-dimensional Legendre subspace synthesis/analysis operators.
* `Papers.arxiv_2404_08297.exampleInputSignal`,
  `Papers.arxiv_2404_08297.exampleInputSignal_mem_legendreSubspace_five`,
  `Papers.arxiv_2404_08297.exampleInputCoeffVec`,
  `Papers.arxiv_2404_08297.injective_exampleInputCoeffVec`: the `9` benchmark input signals on
  `[0, 20]`, exact membership in the `5`-term and `10`-term Legendre subspaces, and injectivity of
  their `10`-dimensional Legendre coefficient vectors.
* `Papers.arxiv_2404_08297.gaussianOpKernel`, `Papers.arxiv_2404_08297.laplacianOpKernel`,
  `Papers.arxiv_2404_08297.bilinearOpKernel`,
  `Papers.arxiv_2404_08297.isSymmetricKernel_and_isPosSemidefKernel_smul_id`: scalar-multiplier
  identity-operator kernels, symmetry and positive semidefiniteness of the Gaussian, Laplacian, and
  bilinear operator kernels on any real Hilbert space, and nontriviality of their benchmark Gram
  operators at `σ = 100`.

## Source correspondence

* Section VII (`sec:example`, lines 589–596, equation (62)): `legendreRealPoly`,
  `legendreOneIndexed`, `legendreOneIndexed_one`, `legendreOneIndexed_two`,
  `eval_one_legendreOneIndexed`, `derivative_legendreOneIndexed_add_two`,
  `deriv_eval_legendreOneIndexed_add_two`, `not_exists_orthogonal_of_literal_legendre_recurrence`,
  `not_orthogonal_rescaled_literal_legendre_recurrence`,
  `not_orthogonal_shifted_literal_legendre_recurrence`, `integral_legendreRealPoly_mul`,
  `shiftedLegendreOnPoly`, `degree_shiftedLegendreOnPoly`, `integral_shiftedLegendreOnPoly_mul`,
  `legendreSignalBasis`, `coeFn_legendreSignalBasis`, `norm_legendreSignalBasis`,
  `exists_norm_sub_legendre_partialSum_lt`, `legendreCoeffs`, `legendreCoeffOp`,
  `isNonnegOp_legendreCoeffOp_iff`.
* Section VII (`sec:example`, lines 597–602, equation (63) / `eq:ex_data_coefficients`):
  `legendreSynthesisLI`, `legendreAnalysisCLM`, `legendreSubspace`, `legendreSubspaceEquiv`,
  `finrank_legendreSubspace`, `legendreSubspaceOp`, `isNonnegOp_legendreSubspaceOp_iff`,
  `legendreProjectedOp`, `isNonnegOp_legendreProjectedOp_of_isNonnegOp`,
  `isNonnegOp_legendreProjectedOp_iff`.
* Section VII (`sec:example`, lines 603–639, equations (64)–(66)): `instFactTwentyPos`,
  `exampleInputSignal`, `exampleInputSignal_mem_legendreSubspace_five`,
  `exampleInputSignal_mem_legendreSubspace_ten`, `exampleInputCoeffVec`,
  `legendreSynthesisLI_exampleInputCoeffVec`, `norm_exampleInputCoeffVec_zero`,
  `exampleInputCoeffVec_zero_ne_zero`, `injective_exampleInputCoeffVec`, `gaussianOpKernel`,
  `laplacianOpKernel`, `bilinearOpKernel`, `isSymmetricKernel_and_isPosSemidefKernel_smul_id`,
  `isSymmetricKernel_gaussianOpKernel`, `isPosSemidefKernel_gaussianOpKernel`,
  `isSymmetricKernel_laplacianOpKernel`, `isPosSemidefKernel_laplacianOpKernel`,
  `isSymmetricKernel_bilinearOpKernel`, `isPosSemidefKernel_bilinearOpKernel`,
  `gramOp_gaussianOpKernel_exampleInputCoeffVec_ne_zero`,
  `gramOp_laplacianOpKernel_exampleInputCoeffVec_ne_zero`,
  `gramOp_bilinearOpKernel_exampleInputCoeffVec_ne_zero`.

## Formalization Notes

* In Section VII (`arXiv:2404.08297v1`, line 593, equation (62)), the `1`-indexed Legendre
  polynomials (`L₁(t) = 1`, `L₂(t) = t`, corresponding to classical `P_{i-1}`) are stated to obey
  `d/dt L_{i+2} = d/dt L_i + (2i + 2) L_{i+1}` for `i ∈ {1, 2, …}`. Because classical `0`-indexed
  Legendre polynomials satisfy `P_{k+2}' - P_k' = (2k + 3) P_{k+1}`, shifting to `k = i - 1`
  yields `(2(i - 1) + 3) = 2i + 1` rather than `2i + 2`. Under the literal `(2i + 2)` recurrence,
  integrating `i = 1` and `i = 2` forces `L₃(t) = 2 t² + c₃` (with `⟨L₁, L₃⟩ = 0` fixing
  `c₃ = -2/3`) and `L₄(t) = 4 t³ - 3 t + c₄`, giving `∫_{-1}^1 L₂(t) L₄(t) dt = -2/5 ≠ 0`
  regardless of `c₄`; hence no nonzero scalar rescalings can be orthogonal on `[-1, 1]` or on
  `[0, T]` (`not_exists_orthogonal_of_literal_legendre_recurrence`,
  `not_orthogonal_rescaled_literal_legendre_recurrence`,
  `not_orthogonal_shifted_literal_legendre_recurrence`). Both this impossibility result and the
  repaired `(2i + 1)` recurrence (`derivative_legendreOneIndexed_add_two`,
  `deriv_eval_legendreOneIndexed_add_two`) are formalized below.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2404_08297

/-! ### 1. Legendre polynomials on `[-1, 1]`, repaired recurrence, and literal-recurrence errata -/

section LegendreRecurrenceAndErrata

/-- The `k`-th classical (`0`-indexed) Legendre polynomial over `ℝ`, obtained by mapping
`Polynomial.legendre k ∈ ℚ[X]` along `algebraMap ℚ ℝ`. -/
def legendreRealPoly (k : ℕ) : Polynomial ℝ :=
  (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)

/-- Unapplied definitional equation for `legendreRealPoly`. -/
theorem legendreRealPoly_def (k : ℕ) :
    legendreRealPoly k = (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ) := by
  rfl

/-- Evaluating `legendreRealPoly k` at `t : ℝ` coincides with `Polynomial.aeval t` of
`PaperLib.Polynomial.legendre k`. -/
theorem eval_legendreRealPoly_eq_aeval (k : ℕ) (t : ℝ) :
    (legendreRealPoly k).eval t = Polynomial.aeval t (PaperLib.Polynomial.legendre k) := by
  rw [legendreRealPoly_def, Polynomial.eval_map_algebraMap]

/-- The degree-`0` real Legendre polynomial is `1`. -/
@[simp, grind =]
theorem legendreRealPoly_zero : legendreRealPoly 0 = 1 := by
  simp [legendreRealPoly_def, PaperLib.Polynomial.legendre_zero]

/-- The degree-`1` real Legendre polynomial is `X`. -/
@[simp, grind =]
theorem legendreRealPoly_one : legendreRealPoly 1 = Polynomial.X := by
  simp [legendreRealPoly_def, PaperLib.Polynomial.legendre_one]

/-- Every `legendreRealPoly k` has exact polynomial degree `k`. -/
@[simp]
theorem degree_legendreRealPoly (k : ℕ) : (legendreRealPoly k).degree = k := by
  rw [legendreRealPoly_def, PaperLib.Polynomial.degree_map_legendre]

/-- Every `legendreRealPoly k` has natural degree `k`. -/
@[simp]
theorem natDegree_legendreRealPoly (k : ℕ) : (legendreRealPoly k).natDegree = k := by
  rw [legendreRealPoly_def, PaperLib.Polynomial.natDegree_map_legendre]

/-- Endpoint value of `legendreRealPoly k` at `1`. -/
@[simp, grind =]
theorem eval_one_legendreRealPoly (k : ℕ) : (legendreRealPoly k).eval 1 = 1 := by
  rw [eval_legendreRealPoly_eq_aeval, PaperLib.Polynomial.aeval_one_legendre]

/-- Endpoint value of `legendreRealPoly k` at `-1`. -/
@[simp, grind =]
theorem eval_neg_one_legendreRealPoly (k : ℕ) :
    (legendreRealPoly k).eval (-1) = (-1 : ℝ) ^ k := by
  rw [eval_legendreRealPoly_eq_aeval, PaperLib.Polynomial.aeval_neg_one_legendre]

/-- Telescoping polynomial derivative identity for `legendreRealPoly`:
`P_{k+2}' - P_k' = (2k + 3) P_{k+1}`. -/
theorem derivative_legendreRealPoly_add_two_sub (k : ℕ) :
    Polynomial.derivative (legendreRealPoly (k + 2)) -
        Polynomial.derivative (legendreRealPoly k) =
      Polynomial.C (2 * (k : ℝ) + 3) * legendreRealPoly (k + 1) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ))
    (PaperLib.Polynomial.derivative_legendre_add_two_sub_derivative_legendre k)
  simpa [legendreRealPoly_def, Polynomial.derivative_map, map_ofNat] using h

/-- Sturm–Liouville polynomial ODE for `legendreRealPoly`:
`((1 - X²) P_k')' = -k(k + 1) P_k`. -/
theorem derivative_one_sub_X_sq_mul_derivative_legendreRealPoly (k : ℕ) :
    Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative (legendreRealPoly k)) =
      -Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * legendreRealPoly k := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (PaperLib.Polynomial.legendre_ode k)
  rw [Polynomial.map_add, Polynomial.map_zero, ← Polynomial.derivative_map,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, ← Polynomial.derivative_map, Polynomial.map_mul, Polynomial.map_C,
    ← legendreRealPoly_def] at h
  have hc : (algebraMap ℚ ℝ) ((k : ℚ) * ((k : ℚ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) := by
    push_cast
    ring
  rw [hc] at h
  linear_combination h

/-- The `1`-indexed Legendre polynomial `L_i := P_{i-1} ∈ ℝ[X]`, matching `L₁(t) = 1` and
`L₂(t) = t` for `i ≥ 1`. -/
def legendreOneIndexed (i : ℕ) : Polynomial ℝ :=
  legendreRealPoly (i - 1)

/-- Unapplied definitional equation for `legendreOneIndexed`. -/
theorem legendreOneIndexed_def (i : ℕ) :
    legendreOneIndexed i = legendreRealPoly (i - 1) := by
  rfl

/-- First `1`-indexed Legendre polynomial: `L₁ = 1`. -/
@[simp, grind =]
theorem legendreOneIndexed_one : legendreOneIndexed 1 = 1 := by
  rw [legendreOneIndexed_def, Nat.sub_self, legendreRealPoly_zero]

/-- Second `1`-indexed Legendre polynomial: `L₂ = X`. -/
@[simp, grind =]
theorem legendreOneIndexed_two : legendreOneIndexed 2 = Polynomial.X := by
  rw [legendreOneIndexed_def, show 2 - 1 = 1 by rfl, legendreRealPoly_one]

/-- Degree of the `1`-indexed Legendre polynomial `L_i` for `1 ≤ i`. -/
theorem degree_legendreOneIndexed {i : ℕ} (hi : 1 ≤ i) :
    (legendreOneIndexed i).degree = ((i - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [legendreOneIndexed_def, Nat.add_sub_cancel, degree_legendreRealPoly]

/-- Right-endpoint normalization `L_i(1) = 1` for all `1 ≤ i`. -/
theorem eval_one_legendreOneIndexed {i : ℕ} (hi : 1 ≤ i) :
    (legendreOneIndexed i).eval 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [legendreOneIndexed_def, Nat.add_sub_cancel, eval_one_legendreRealPoly]

/-- Left-endpoint value `L_i(-1) = (-1)^{i - 1}` for all `1 ≤ i`. -/
theorem eval_neg_one_legendreOneIndexed {i : ℕ} (hi : 1 ≤ i) :
    (legendreOneIndexed i).eval (-1) = (-1 : ℝ) ^ (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [legendreOneIndexed_def, Nat.add_sub_cancel, eval_neg_one_legendreRealPoly]

/-- Repaired polynomial derivative recurrence for `1`-indexed Legendre polynomials (`1 ≤ i`):
`L_{i+2}' = L_i' + (2i + 1) L_{i+1}`. -/
theorem derivative_legendreOneIndexed_add_two {i : ℕ} (hi : 1 ≤ i) :
    Polynomial.derivative (legendreOneIndexed (i + 2)) =
      Polynomial.derivative (legendreOneIndexed i) +
        Polynomial.C (2 * (i : ℝ) + 1) * legendreOneIndexed (i + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h := derivative_legendreRealPoly_add_two_sub k
  have hcoef : (2 * ((k + 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) + 3 := by
    push_cast
    ring
  rw [legendreOneIndexed_def, legendreOneIndexed_def, legendreOneIndexed_def,
    show k + 1 + 2 - 1 = k + 2 by omega, Nat.add_sub_cancel,
    show k + 1 + 1 - 1 = k + 1 by omega, hcoef]
  linear_combination h

/-- Pointwise real `deriv` form of the repaired `1`-indexed Legendre derivative recurrence on `ℝ`
for `1 ≤ i`. -/
theorem deriv_eval_legendreOneIndexed_add_two {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    deriv (fun s : ℝ ↦ (legendreOneIndexed (i + 2)).eval s) t =
      deriv (fun s : ℝ ↦ (legendreOneIndexed i).eval s) t +
        (2 * (i : ℝ) + 1) * (legendreOneIndexed (i + 1)).eval t := by
  rw [(legendreOneIndexed (i + 2)).deriv, (legendreOneIndexed i).deriv,
    derivative_legendreOneIndexed_add_two hi, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Private FTC helper evaluating the interval integral of an exact polynomial derivative. -/
private theorem integral_polynomial_derivative_eval (q : Polynomial ℝ) (a b : ℝ) :
    ∫ s in a..b, q.derivative.eval s = q.eval b - q.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ q.hasDerivAt s)
    (q.derivative.continuous.intervalIntegrable a b)

/-- Private helper: any real differentiable function with prescribed polynomial derivative differs
from that polynomial by an additive constant `f 0 - p.eval 0`. -/
private theorem eq_eval_add_const_of_deriv_eq {f : ℝ → ℝ} {p : Polynomial ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ t : ℝ, deriv f t = p.derivative.eval t) :
    ∃ c : ℝ, ∀ t : ℝ, f t = p.eval t + c := by
  refine ⟨f 0 - p.eval 0, fun t ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ f s - p.eval s) := hf.sub p.differentiable
  have hzero : ∀ s : ℝ, deriv (fun u : ℝ ↦ f u - p.eval u) s = 0 := fun s ↦ by
    change deriv (f - fun u : ℝ ↦ p.eval u) s = 0
    rw [((hf s).hasDerivAt.sub (p.hasDerivAt s)).deriv, hderiv s, sub_self]
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  linarith

/-- Impossibility of orthogonality on `[-1, 1]` under the literal `(2i + 2)` derivative recurrence:
no differentiable family `L : ℕ → ℝ → ℝ` with `L₁ = 1`, `L₂(t) = t`, and
`L_{i+2}' = L_i' + (2i + 2) L_{i+1}` for `i ≥ 1` can have both `⟨L₁, L₃⟩ = 0` and `⟨L₂, L₄⟩ = 0`
on `[-1, 1]`. -/
theorem not_exists_orthogonal_of_literal_legendre_recurrence :
    ¬ ∃ L : ℕ → ℝ → ℝ,
      (∀ i : ℕ, 1 ≤ i → Differentiable ℝ (L i)) ∧
      L 1 = (fun _ ↦ 1) ∧ L 2 = (fun t ↦ t) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ t : ℝ,
        deriv (L (i + 2)) t = deriv (L i) t + (2 * (i : ℝ) + 2) * L (i + 1) t) ∧
      (∫ t in (-1 : ℝ)..1, L 1 t * L 3 t = 0) ∧
      (∫ t in (-1 : ℝ)..1, L 2 t * L 4 t = 0) := by
  rintro ⟨L, hdiff, hL1, hL2, hrec, horth13, horth24⟩
  let p₃ : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2
  have hp₃_der : ∀ t : ℝ, deriv (L 3) t = p₃.derivative.eval t := fun t ↦ by
    have h1 := hrec 1 le_rfl t
    rw [hL1, hL2] at h1
    simp only [deriv_const, zero_add, Nat.cast_one] at h1
    rw [h1]; dsimp [p₃]; simp; ring
  obtain ⟨c₃, hc₃⟩ := eq_eval_add_const_of_deriv_eq (hdiff 3 (by omega)) hp₃_der
  have hL3 : ∀ t : ℝ, L 3 t = 2 * t ^ 2 + c₃ := fun t ↦ by dsimp [p₃] at hc₃; simpa using hc₃ t
  let q₃ : Polynomial ℝ :=
    Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 3 + Polynomial.C c₃ * Polynomial.X
  have h13_eval : (∫ t in (-1 : ℝ)..1, L 1 t * L 3 t) = 4 / 3 + 2 * c₃ := by
    have hcongr : ∀ t : ℝ, L 1 t * L 3 t = q₃.derivative.eval t := fun t ↦ by
      rw [hL1, hL3 t]; dsimp [q₃]; simp; ring
    simp_rw [hcongr]
    rw [integral_polynomial_derivative_eval]; dsimp [q₃]; simp; ring
  have hc₃_val : c₃ = -2 / 3 := by linarith [horth13, h13_eval]
  let p₄ : Polynomial ℝ := Polynomial.C 4 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X
  have hp₄_der : ∀ t : ℝ, deriv (L 4) t = p₄.derivative.eval t := fun t ↦ by
    have h2 := hrec 2 (by omega) t
    rw [hL2, hL3 t, hc₃_val] at h2
    simp only [deriv_id'', Nat.cast_ofNat] at h2
    rw [h2]; dsimp [p₄]; simp; ring
  obtain ⟨c₄, hc₄⟩ := eq_eval_add_const_of_deriv_eq (hdiff 4 (by omega)) hp₄_der
  have hL4 : ∀ t : ℝ, L 4 t = 4 * t ^ 3 - 3 * t + c₄ := fun t ↦ by
    dsimp [p₄] at hc₄; simpa using hc₄ t
  let q₄ : Polynomial ℝ :=
    Polynomial.C (4 / 5 : ℝ) * Polynomial.X ^ 5 - Polynomial.X ^ 3 +
      Polynomial.C (c₄ / 2) * Polynomial.X ^ 2
  have h24_eval : (∫ t in (-1 : ℝ)..1, L 2 t * L 4 t) = -2 / 5 := by
    have hcongr : ∀ t : ℝ, L 2 t * L 4 t = q₄.derivative.eval t := fun t ↦ by
      rw [hL2, hL4 t]; dsimp [q₄]; simp; ring
    simp_rw [hcongr]
    rw [integral_polynomial_derivative_eval]; dsimp [q₄]; simp; ring
  linarith [horth24, h24_eval]

/-- Nonzero scalar rescalings `α i • L i` of a differentiable family satisfying the literal
`(2i + 2)` recurrence cannot be pairwise orthogonal on `[-1, 1]`. -/
theorem not_orthogonal_rescaled_literal_legendre_recurrence
    {L : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hdiff : ∀ i : ℕ, 1 ≤ i → Differentiable ℝ (L i))
    (hL1 : L 1 = fun _ ↦ 1) (hL2 : L 2 = fun t ↦ t)
    (hrec : ∀ i : ℕ, 1 ≤ i → ∀ t : ℝ,
      deriv (L (i + 2)) t = deriv (L i) t + (2 * (i : ℝ) + 2) * L (i + 1) t)
    (hα : ∀ i : ℕ, 1 ≤ i → α i ≠ 0) :
    ¬ ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → i ≠ j →
      ∫ s in (-1 : ℝ)..1, (α i * L i s) * (α j * L j s) = 0 := by
  intro horth
  have hcancel : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j → i ≠ j →
      ∫ s in (-1 : ℝ)..1, L i s * L j s = 0 := fun {i j} hi hj hij ↦ by
    have h0 := horth hi hj hij
    have hrew : (fun s : ℝ ↦ (α i * L i s) * (α j * L j s)) =
        fun s : ℝ ↦ (α i * α j) * (L i s * L j s) := funext fun _ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul,
      mul_eq_zero_iff_left (mul_ne_zero (hα i hi) (hα j hj))] at h0
    exact h0
  exact not_exists_orthogonal_of_literal_legendre_recurrence
    ⟨L, hdiff, hL1, hL2, hrec,
      hcancel le_rfl (by omega) (by omega), hcancel (by omega) (by omega) (by omega)⟩

/-- Private affine change-of-variables identity relating integrals over `Set.Icc 0 T` of a pullback
along `t ↦ (2 / T) * t - 1` to interval integrals over `(-1)..1`. -/
private theorem setIntegral_Icc_comp_two_div_mul_sub_one {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    (∫ t in Set.Icc (0 : ℝ) T, g ((2 / T) * t - 1)) = (T / 2) * ∫ s in (-1 : ℝ)..1, g s := by
  have h2T : (2 / T : ℝ) ≠ 0 := div_ne_zero two_ne_zero hT.ne'
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_mul_sub g h2T 1]
  have ha : (2 / T) * (0 : ℝ) - 1 = -1 := by ring
  have hb : (2 / T) * T - 1 = 1 := by field_simp [hT.ne']; ring
  rw [ha, hb, smul_eq_mul, inv_div]

/-- Nonzero scalar rescalings of a differentiable family satisfying the literal `(2i + 2)`
recurrence cannot become pairwise orthogonal on `[0, T]` (`0 < T`) after the affine transformation
between `[-1, 1]` and `[0, T]`. -/
theorem not_orthogonal_shifted_literal_legendre_recurrence
    {T : ℝ} (hT : 0 < T) {L : ℕ → ℝ → ℝ} {α : ℕ → ℝ}
    (hdiff : ∀ i : ℕ, 1 ≤ i → Differentiable ℝ (L i))
    (hL1 : L 1 = fun _ ↦ 1) (hL2 : L 2 = fun t ↦ t)
    (hrec : ∀ i : ℕ, 1 ≤ i → ∀ t : ℝ,
      deriv (L (i + 2)) t = deriv (L i) t + (2 * (i : ℝ) + 2) * L (i + 1) t)
    (hα : ∀ i : ℕ, 1 ≤ i → α i ≠ 0) :
    ¬ ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → i ≠ j →
      ∫ t in Set.Icc (0 : ℝ) T,
        (α i * L i ((2 / T) * t - 1)) * (α j * L j ((2 / T) * t - 1)) = 0 := by
  intro horth
  refine not_orthogonal_rescaled_literal_legendre_recurrence hdiff hL1 hL2 hrec hα ?_
  intro i j hi hj hij
  have h0 := horth hi hj hij
  have hpull := setIntegral_Icc_comp_two_div_mul_sub_one hT
    (fun s : ℝ ↦ (α i * L i s) * (α j * L j s))
  rw [hpull, mul_eq_zero_iff_left (by positivity : T / 2 ≠ 0)] at h0
  exact h0

end LegendreRecurrenceAndErrata

/-! ### 2. Shifted Legendre orthonormal basis on `[0, T]`, coefficient operator, and `m`-subspace -/

section ShiftedLegendreBasis

/-- Private orthogonality helper: `legendreRealPoly j` and `legendreRealPoly k` are orthogonal on
`[-1, 1]` whenever `j ≠ k`, proved via Sturm–Liouville Lagrange identity on `legendre_ode`. -/
private theorem integral_legendreRealPoly_mul_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ s in (-1 : ℝ)..1, (legendreRealPoly j).eval s * (legendreRealPoly k).eval s = 0 := by
  let Pj := legendreRealPoly j
  let Pk := legendreRealPoly k
  let W : Polynomial ℝ :=
    Pj * ((1 - Polynomial.X ^ 2) * Pk.derivative) -
      Pk * ((1 - Polynomial.X ^ 2) * Pj.derivative)
  have hW_der :
      W.derivative =
        Polynomial.C ((j : ℝ) * ((j : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) * (Pj * Pk) := by
    dsimp only [W, Pj, Pk]
    rw [Polynomial.derivative_sub, Pj.derivative_mul, Pk.derivative_mul,
      derivative_one_sub_X_sq_mul_derivative_legendreRealPoly k,
      derivative_one_sub_X_sq_mul_derivative_legendreRealPoly j,
      Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_mul]
    ring
  have hIntW : ∫ s in (-1 : ℝ)..1, W.derivative.eval s = 0 := by
    rw [integral_polynomial_derivative_eval]; dsimp [W]; simp
  have hIntProd :
      ((j : ℝ) * ((j : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) *
        ∫ s in (-1 : ℝ)..1, Pj.eval s * Pk.eval s = 0 := by
    rw [← intervalIntegral.integral_const_mul, ← hIntW]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hW_der, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul]
  have hne : (j : ℝ) * ((j : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hjlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hlt
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    · have hklt : (k : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hgt
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
  exact (mul_eq_zero.mp hIntProd).resolve_left hne

/-- Private normalization helper: `(2k + 1) ∫_{-1}^1 P_k(s)² ds = 2` for every `k : ℕ`, proved by
induction using Bonnet's three-term recurrence and orthogonality. -/
private theorem mul_integral_legendreRealPoly_sq (k : ℕ) :
    (2 * (k : ℝ) + 1) *
      (∫ s in (-1 : ℝ)..1, (legendreRealPoly k).eval s * (legendreRealPoly k).eval s) = 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
      norm_num
    · simp only [zero_add, Nat.cast_one, legendreRealPoly_one, Polynomial.eval_X]
      let q₁ : Polynomial ℝ := Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3
      have hcongr : ∀ s : ℝ, s * s = q₁.derivative.eval s := fun s ↦ by
        dsimp [q₁]; simp; ring
      simp_rw [hcongr]
      rw [integral_polynomial_derivative_eval]; dsimp [q₁]; simp; norm_num
    · have hbon1 : ∀ s : ℝ,
          ((m : ℝ) + 2) * (legendreRealPoly (m + 2)).eval s +
            ((m : ℝ) + 1) * (legendreRealPoly m).eval s =
            (2 * (m : ℝ) + 3) * s * (legendreRealPoly (m + 1)).eval s := fun s ↦ by
        have hb := PaperLib.Polynomial.aeval_legendre_mul_add_two m s
        simp only [← eval_legendreRealPoly_eq_aeval] at hb
        linarith
      have hbon2 : ∀ s : ℝ,
          ((m : ℝ) + 3) * (legendreRealPoly (m + 3)).eval s +
            ((m : ℝ) + 2) * (legendreRealPoly (m + 1)).eval s =
            (2 * (m : ℝ) + 5) * s * (legendreRealPoly (m + 2)).eval s := fun s ↦ by
        have hb := PaperLib.Polynomial.aeval_legendre_mul_add_two (m + 1) s
        simp only [← eval_legendreRealPoly_eq_aeval, Nat.cast_add, Nat.cast_one] at hb
        linarith
      have hcross : ∀ s : ℝ,
          (2 * (m : ℝ) + 5) * ((m : ℝ) + 2) *
              ((legendreRealPoly (m + 2)).eval s * (legendreRealPoly (m + 2)).eval s) +
            (2 * (m : ℝ) + 5) * ((m : ℝ) + 1) *
              ((legendreRealPoly m).eval s * (legendreRealPoly (m + 2)).eval s) =
          (2 * (m : ℝ) + 3) * ((m : ℝ) + 3) *
              ((legendreRealPoly (m + 1)).eval s * (legendreRealPoly (m + 3)).eval s) +
            (2 * (m : ℝ) + 3) * ((m : ℝ) + 2) *
              ((legendreRealPoly (m + 1)).eval s * (legendreRealPoly (m + 1)).eval s) := fun s ↦ by
        have h1 := congrArg (fun x ↦ (2 * (m : ℝ) + 5) * (legendreRealPoly (m + 2)).eval s * x)
          (hbon1 s)
        have h2 := congrArg (fun x ↦ (2 * (m : ℝ) + 3) * (legendreRealPoly (m + 1)).eval s * x)
          (hbon2 s)
        linarith
      have hint_eq :
          (∫ s in (-1 : ℝ)..1,
            ((2 * (m : ℝ) + 5) * ((m : ℝ) + 2) *
                ((legendreRealPoly (m + 2)).eval s * (legendreRealPoly (m + 2)).eval s) +
              (2 * (m : ℝ) + 5) * ((m : ℝ) + 1) *
                ((legendreRealPoly m).eval s * (legendreRealPoly (m + 2)).eval s))) =
          ∫ s in (-1 : ℝ)..1,
            ((2 * (m : ℝ) + 3) * ((m : ℝ) + 3) *
                ((legendreRealPoly (m + 1)).eval s * (legendreRealPoly (m + 3)).eval s) +
              (2 * (m : ℝ) + 3) * ((m : ℝ) + 2) *
                ((legendreRealPoly (m + 1)).eval s * (legendreRealPoly (m + 1)).eval s)) :=
        intervalIntegral.integral_congr fun s _ ↦ hcross s
      have hcont : ∀ a b : ℕ, Continuous (fun s : ℝ ↦
          (legendreRealPoly a).eval s * (legendreRealPoly b).eval s) := fun a b ↦
        (legendreRealPoly a).continuous.mul (legendreRealPoly b).continuous
      rw [intervalIntegral.integral_add
            (((hcont (m + 2) (m + 2)).const_mul _).intervalIntegrable _ _)
            (((hcont m (m + 2)).const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_add
            (((hcont (m + 1) (m + 3)).const_mul _).intervalIntegrable _ _)
            (((hcont (m + 1) (m + 1)).const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_legendreRealPoly_mul_eq_zero_of_ne (by omega : m ≠ m + 2),
          integral_legendreRealPoly_mul_eq_zero_of_ne (by omega : m + 1 ≠ m + 3),
          mul_zero, mul_zero, add_zero, zero_add] at hint_eq
      have hm1 := ih (m + 1) (by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hm1
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep :
          ((m : ℝ) + 2) *
            ((2 * ((m + 2 : ℕ) : ℝ) + 1) *
              ∫ s in (-1 : ℝ)..1,
                (legendreRealPoly (m + 2)).eval s * (legendreRealPoly (m + 2)).eval s) =
          ((m : ℝ) + 2) * 2 := by
        have hcast : 2 * ((m + 2 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 5 := by push_cast; ring
        have hcast1 : 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 := by ring
        rw [hcast]
        rw [hcast1] at hm1
        linear_combination hint_eq + ((m : ℝ) + 2) * hm1
      exact mul_left_cancel₀ hm2_pos.ne' hstep

/-- `L₂([-1, 1])` orthogonality and squared-norm identity for classical real Legendre polynomials:
`∫_{-1}^1 P_j(s) P_k(s) ds = 2 / (2k + 1)` if `j = k` and `0` otherwise. -/
theorem integral_legendreRealPoly_mul (j k : ℕ) :
    (∫ s in (-1 : ℝ)..1, (legendreRealPoly j).eval s * (legendreRealPoly k).eval s) =
      if j = k then 2 / (2 * (k : ℝ) + 1) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hpos (by rw [mul_comm]; exact mul_integral_legendreRealPoly_sq j)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    exact integral_legendreRealPoly_mul_eq_zero_of_ne hjk

/-- Normalized shifted Legendre polynomial on `[0, T]`, obtained by pulling `legendreRealPoly k`
back along the inverse `t ↦ (2 / T) t - 1` of the affine bijection `[-1, 1] → [0, T]`,
`s ↦ (T / 2) (s + 1)`, and scaling by `√((2k + 1) / T)` to unit `L₂([0, T])` norm. -/
def shiftedLegendreOnPoly (T : ℝ) (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / T)) *
    (legendreRealPoly k).comp (Polynomial.C (2 / T) * Polynomial.X - 1)

/-- Unapplied definitional equation for `shiftedLegendreOnPoly`. -/
theorem shiftedLegendreOnPoly_def (T : ℝ) (k : ℕ) :
    shiftedLegendreOnPoly T k =
      Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / T)) *
        (legendreRealPoly k).comp (Polynomial.C (2 / T) * Polynomial.X - 1) := by
  rfl

/-- Pointwise evaluation formula for `shiftedLegendreOnPoly T k`. -/
@[simp, grind =]
theorem eval_shiftedLegendreOnPoly (T : ℝ) (k : ℕ) (t : ℝ) :
    (shiftedLegendreOnPoly T k).eval t =
      Real.sqrt ((2 * (k : ℝ) + 1) / T) * (legendreRealPoly k).eval ((2 / T) * t - 1) := by
  simp [shiftedLegendreOnPoly_def]

/-- Evaluating `shiftedLegendreOnPoly T k` at the forward affine image `(T / 2) * (s + 1)` for
`T ≠ 0` recovers the scaled classical Legendre value `√((2k + 1) / T) P_k(s)`. -/
theorem eval_shiftedLegendreOnPoly_affine {T : ℝ} (hT : T ≠ 0) (k : ℕ) (s : ℝ) :
    (shiftedLegendreOnPoly T k).eval ((T / 2) * (s + 1)) =
      Real.sqrt ((2 * (k : ℝ) + 1) / T) * (legendreRealPoly k).eval s := by
  rw [eval_shiftedLegendreOnPoly]
  congr 2
  field_simp [hT]
  ring

/-- For `0 < T`, the `k`-th normalized shifted Legendre polynomial on `[0, T]` has exact degree
`k`. -/
@[simp]
theorem degree_shiftedLegendreOnPoly (T : ℝ) [hT : Fact (0 < T)] (k : ℕ) :
    (shiftedLegendreOnPoly T k).degree = (k : WithBot ℕ) := by
  have hTpos : 0 < T := hT.out
  have hscale : Real.sqrt ((2 * (k : ℝ) + 1) / T) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2T : (2 / T : ℝ) ≠ 0 := div_ne_zero two_ne_zero hTpos.ne'
  have haff_eq :
      (Polynomial.C (2 / T) * Polynomial.X - 1 : Polynomial ℝ) =
        Polynomial.C (2 / T) * Polynomial.X + Polynomial.C (-1) := by
    rw [Polynomial.C_neg, sub_eq_add_neg, Polynomial.C_1]
  have haff_deg : (Polynomial.C (2 / T) * Polynomial.X - 1 : Polynomial ℝ).degree = 1 := by
    rw [haff_eq, Polynomial.degree_add_C
      (by rw [Polynomial.degree_C_mul_X h2T]; exact zero_lt_one),
      Polynomial.degree_C_mul_X h2T]
  have haff_pos : (0 : WithBot ℕ) <
      (Polynomial.C (2 / T) * Polynomial.X - 1 : Polynomial ℝ).degree := by
    rw [haff_deg]
    exact zero_lt_one
  rw [shiftedLegendreOnPoly_def, Polynomial.degree_C_mul hscale,
    Polynomial.degree_comp haff_pos, degree_legendreRealPoly, haff_deg, mul_one]

/-- Orthonormality of `shiftedLegendreOnPoly T` with respect to Lebesgue measure on `[0, T]` for
`0 < T`. -/
theorem integral_shiftedLegendreOnPoly_mul (T : ℝ) [hT : Fact (0 < T)] (j k : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) T,
      (shiftedLegendreOnPoly T j).eval t * (shiftedLegendreOnPoly T k).eval t) =
      if j = k then 1 else 0 := by
  have hTpos : 0 < T := hT.out
  let sj := Real.sqrt ((2 * (j : ℝ) + 1) / T)
  let sk := Real.sqrt ((2 * (k : ℝ) + 1) / T)
  have hrew : (fun t : ℝ ↦
      (shiftedLegendreOnPoly T j).eval t * (shiftedLegendreOnPoly T k).eval t) =
      fun t : ℝ ↦ (sj * sk) *
        ((legendreRealPoly j).eval ((2 / T) * t - 1) *
          (legendreRealPoly k).eval ((2 / T) * t - 1)) := by
    ext t
    simp only [eval_shiftedLegendreOnPoly, sj, sk]
    ring
  rw [hrew, MeasureTheory.integral_const_mul,
    setIntegral_Icc_comp_two_div_mul_sub_one hTpos
      (fun s : ℝ ↦ (legendreRealPoly j).eval s * (legendreRealPoly k).eval s),
    integral_legendreRealPoly_mul]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hnn : 0 ≤ (2 * (j : ℝ) + 1) / T := by positivity
    have hsq : sj * sj = (2 * (j : ℝ) + 1) / T := Real.mul_self_sqrt hnn
    rw [← mul_assoc, hsq]
    have h2j : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hTpos.ne', h2j]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
      mul_zero, mul_zero]

/-- Private exponential-moment witness for unit weight on `volume.restrict (Set.Icc 0 T)`. -/
private theorem exists_integrable_exp_Icc_withDensity_one (T : ℝ) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)).withDensity
        fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hwd :
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)).withDensity
        fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T) := by
    simp [ENNReal.ofReal_one]
  rw [hwd]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
    |>.integrableOn_compact isCompact_Icc

/-- Orthonormal Hilbert basis of `ContFiniteSignal T ℝ` (`L₂([0, T], ℝ)`) formed by the normalized
shifted Legendre polynomials for `0 < T`. -/
def legendreSignalBasis (T : ℝ) [Fact (0 < T)] : HilbertBasis ℕ ℝ (ContFiniteSignal T ℝ) :=
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)
  let hexp := exists_integrable_exp_Icc_withDensity_one T
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) (μ := μ)
    (fun k t ↦ (shiftedLegendreOnPoly T k).eval t) (fun _ ↦ 1) (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    aemeasurable_const
    (fun _ ↦ zero_lt_one)
    (fun j k ↦ by simpa [μ] using integral_shiftedLegendreOnPoly_mul T j k)
    (fun k ↦ TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) hexp (shiftedLegendreOnPoly T)
      (fun _ ↦ 1) k)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ) (μ := μ)
      (shiftedLegendreOnPoly T) (fun _ ↦ 1) (fun _ ↦ 1)
      (degree_shiftedLegendreOnPoly T) (fun _ ↦ zero_lt_one) hexp)

/-- Almost-everywhere evaluation pin identifying the `k`-th basis vector of `legendreSignalBasis T`
with `(shiftedLegendreOnPoly T k).eval` on `[0, T]`. -/
theorem coeFn_legendreSignalBasis (T : ℝ) [Fact (0 < T)] (k : ℕ) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      legendreSignalBasis T k t = (shiftedLegendreOnPoly T k).eval t := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)
  let hexp := exists_integrable_exp_Icc_withDensity_one T
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) (μ := μ)
    (fun n t ↦ (shiftedLegendreOnPoly T n).eval t) (fun _ ↦ 1) (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    aemeasurable_const
    (fun _ ↦ zero_lt_one)
    (fun j n ↦ by simpa [μ] using integral_shiftedLegendreOnPoly_mul T j n)
    (fun n ↦ TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) hexp (shiftedLegendreOnPoly T)
      (fun _ ↦ 1) n)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ) (μ := μ)
      (shiftedLegendreOnPoly T) (fun _ ↦ 1) (fun _ ↦ 1)
      (degree_shiftedLegendreOnPoly T) (fun _ ↦ zero_lt_one) hexp) k] with t ht
  simpa [legendreSignalBasis] using ht

/-- Every shifted Legendre basis element in `ContFiniteSignal T ℝ` has unit `L₂` norm. -/
@[simp, grind =]
theorem norm_legendreSignalBasis (T : ℝ) [Fact (0 < T)] (k : ℕ) :
    ‖legendreSignalBasis T k‖ = 1 :=
  (legendreSignalBasis T).orthonormal.1 k

/-- Inner-product orthonormality formula for `legendreSignalBasis T`. -/
theorem inner_legendreSignalBasis (T : ℝ) [Fact (0 < T)] (j k : ℕ) :
    ⟪legendreSignalBasis T j, legendreSignalBasis T k⟫_ℝ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp (legendreSignalBasis T).orthonormal j k

/-- Arbitrary-precision finite-degree Legendre approximation in `ContFiniteSignal T ℝ`: for every
signal `u` and tolerance `0 < ε`, there exists a truncation order `m : ℕ` whose `m`-term Legendre
partial sum approximates `u` within `L₂` error strictly less than `ε`. -/
theorem exists_norm_sub_legendre_partialSum_lt (T : ℝ) [Fact (0 < T)]
    (u : ContFiniteSignal T ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ,
      ‖u - ∑ j ∈ Finset.range m, ⟪legendreSignalBasis T j, u⟫_ℝ • legendreSignalBasis T j‖ < ε := by
  have hsum : HasSum (fun j : ℕ ↦ ⟪legendreSignalBasis T j, u⟫_ℝ • legendreSignalBasis T j) u := by
    simpa only [HilbertBasis.repr_apply_apply] using (legendreSignalBasis T).hasSum_repr u
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat ε hε
  refine ⟨m, ?_⟩
  have hdist := hm m le_rfl
  rwa [dist_comm, dist_eq_norm] at hdist

/-! #### Infinite Legendre coefficient isometry and operator nonnegativity -/

/-- Linear isometric equivalence mapping each signal `u ∈ ContFiniteSignal T ℝ` to its sequence of
Legendre coefficients in `DiscHalfLineSignal ℝ` (`ℓ₂(ℕ, ℝ)`). -/
def legendreCoeffs (T : ℝ) [Fact (0 < T)] :
    ContFiniteSignal T ℝ ≃ₗᵢ[ℝ] DiscHalfLineSignal ℝ :=
  (legendreSignalBasis T).repr

/-- Unapplied definitional equation for `legendreCoeffs`. -/
theorem legendreCoeffs_def (T : ℝ) [Fact (0 < T)] :
    legendreCoeffs T = (legendreSignalBasis T).repr := by
  rfl

/-- The `k`-th Legendre coefficient of `u` is `⟪legendreSignalBasis T k, u⟫_ℝ`. -/
@[simp, grind =]
theorem legendreCoeffs_apply_coeff (T : ℝ) [Fact (0 < T)] (u : ContFiniteSignal T ℝ) (k : ℕ) :
    legendreCoeffs T u k = ⟪legendreSignalBasis T k, u⟫_ℝ := by
  exact (legendreSignalBasis T).repr_apply_apply u k

/-- Unconditional Hilbert-series expansion `u = ∑_{k=0}^∞ c_k L_k` of every signal in
`ContFiniteSignal T ℝ` in terms of its Legendre coefficients. -/
theorem hasSum_legendreCoeffs (T : ℝ) [Fact (0 < T)] (u : ContFiniteSignal T ℝ) :
    HasSum (fun k : ℕ ↦ legendreCoeffs T u k • legendreSignalBasis T k) u := by
  exact (legendreSignalBasis T).hasSum_repr u

/-- Legendre-coefficient representation `G̃` of an operator `G` on `ContFiniteSignal T ℝ`, mapping
the Legendre coefficients of `u` to the Legendre coefficients of `G u`. -/
def legendreCoeffOp (T : ℝ) [Fact (0 < T)]
    (G : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ) :
    DiscHalfLineSignal ℝ → DiscHalfLineSignal ℝ :=
  fun c ↦ legendreCoeffs T (G ((legendreCoeffs T).symm c))

/-- Unapplied definitional equation for `legendreCoeffOp`. -/
theorem legendreCoeffOp_def (T : ℝ) [Fact (0 < T)]
    (G : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ) :
    legendreCoeffOp T G = fun c ↦ legendreCoeffs T (G ((legendreCoeffs T).symm c)) := by
  rfl

/-- Pointwise evaluation of `legendreCoeffOp`. -/
@[simp, grind =]
theorem legendreCoeffOp_apply (T : ℝ) [Fact (0 < T)]
    (G : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ) (c : DiscHalfLineSignal ℝ) :
    legendreCoeffOp T G c = legendreCoeffs T (G ((legendreCoeffs T).symm c)) := by
  rfl

/-- Because the scaled shifted Legendre polynomials form an orthonormal basis, an operator `G` on
`ContFiniteSignal T ℝ` is nonnegative if and only if its Legendre-coefficient operator
`legendreCoeffOp T G` on `DiscHalfLineSignal ℝ` is nonnegative. -/
theorem isNonnegOp_legendreCoeffOp_iff (T : ℝ) [Fact (0 < T)]
    (G : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ) :
    IsNonnegOp (legendreCoeffOp T G) ↔ IsNonnegOp G := by
  rw [isNonnegOp_iff, isNonnegOp_iff]
  constructor
  · intro h u
    have hu := h (legendreCoeffs T u)
    rwa [legendreCoeffOp_apply, (legendreCoeffs T).symm_apply_apply,
      (legendreCoeffs T).inner_map_map] at hu
  · intro h c
    have hc := h ((legendreCoeffs T).symm c)
    rwa [← (legendreCoeffs T).inner_map_map, (legendreCoeffs T).apply_symm_apply,
      ← legendreCoeffOp_apply] at hc

/-! #### Finite `m`-term Legendre synthesis, analysis, and subspace operators -/

/-- Isometric synthesis operator `ℝᵐ →ₗᵢ[ℝ] ContFiniteSignal T ℝ` mapping a coefficient vector
`v : EuclideanSpace ℝ (Fin m)` to the `m`-term Legendre combination `∑ j : Fin m, v j • L_j`. -/
def legendreSynthesisLI (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] ContFiniteSignal T ℝ where
  toLinearMap :=
    { toFun := fun v ↦ ∑ j : Fin m, v j • legendreSignalBasis T j.val
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  norm_map' v := by
    have hsq : ‖∑ j : Fin m, v j • legendreSignalBasis T j.val‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_legendreSignalBasis]
      have hdiag : ∀ i : Fin m,
          (∑ j : Fin m, v i * (v j * if i.val = j.val then (1 : ℝ) else 0)) = v i ^ 2 := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji
          have hval : i.val ≠ j.val := fun h ↦ hji (Fin.ext h).symm
          simp [hval]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      simp_rw [hdiag]
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise evaluation formula for `legendreSynthesisLI T m`. -/
@[simp, grind =]
theorem legendreSynthesisLI_apply (T : ℝ) [Fact (0 < T)] (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    legendreSynthesisLI T m v = ∑ j : Fin m, v j • legendreSignalBasis T j.val := by
  rfl

/-- Mapping the `j`-th standard basis vector under `legendreSynthesisLI T m` yields the `j`-th
orthonormal Legendre signal `legendreSignalBasis T j.val`. -/
@[grind =]
theorem legendreSynthesisLI_single (T : ℝ) [Fact (0 < T)] {m : ℕ} (j : Fin m) (r : ℝ) :
    legendreSynthesisLI T m (EuclideanSpace.single j r) = r • legendreSignalBasis T j.val := by
  rw [legendreSynthesisLI_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Bounded linear analysis operator `ContFiniteSignal T ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)` defined
as the Hilbert adjoint of `legendreSynthesisLI T m`, extracting the first `m` Legendre
coefficients. -/
def legendreAnalysisCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    ContFiniteSignal T ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (legendreSynthesisLI T m).toContinuousLinearMap.adjoint

/-- Unapplied definitional equation for `legendreAnalysisCLM`. -/
theorem legendreAnalysisCLM_def (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    legendreAnalysisCLM T m = (legendreSynthesisLI T m).toContinuousLinearMap.adjoint := by
  rfl

/-- The `j`-th coordinate of `legendreAnalysisCLM T m u` is `⟪legendreSignalBasis T j.val, u⟫_ℝ`. -/
@[simp, grind =]
theorem legendreAnalysisCLM_apply (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (u : ContFiniteSignal T ℝ) (j : Fin m) :
    legendreAnalysisCLM T m u j = ⟪legendreSignalBasis T j.val, u⟫_ℝ := by
  have hinner : ⟪EuclideanSpace.single j (1 : ℝ), legendreAnalysisCLM T m u⟫_ℝ =
      legendreAnalysisCLM T m u j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [← hinner, legendreAnalysisCLM_def, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, legendreSynthesisLI_single, one_smul]

/-- Left-inverse identity `legendreAnalysisCLM T m (legendreSynthesisLI T m v) = v`. -/
@[grind =]
theorem legendreAnalysisCLM_synthesis (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) :
    legendreAnalysisCLM T m (legendreSynthesisLI T m v) = v := by
  ext j
  rw [legendreAnalysisCLM_apply, legendreSynthesisLI_apply, inner_sum]
  simp_rw [real_inner_smul_right, inner_legendreSignalBasis]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hval : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
    simp [hval]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The `m`-dimensional subspace `Ũ ⊆ ContFiniteSignal T ℝ` spanned by the first `m` orthonormal
Legendre signals, defined as the range of `legendreSynthesisLI T m`. -/
def legendreSubspace (T : ℝ) [Fact (0 < T)] (m : ℕ) : Submodule ℝ (ContFiniteSignal T ℝ) :=
  LinearMap.range (legendreSynthesisLI T m).toLinearMap

/-- Unapplied definitional equation for `legendreSubspace`. -/
theorem legendreSubspace_def (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    legendreSubspace T m = LinearMap.range (legendreSynthesisLI T m).toLinearMap := by
  rfl

/-- `legendreSubspace T m` coincides with the `ℝ`-linear span of the first `m` orthonormal Legendre
basis signals. -/
theorem legendreSubspace_eq_span (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    legendreSubspace T m =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ legendreSignalBasis T j.val) := by
  apply le_antisymm
  · rintro u ⟨v, rfl⟩
    change ∑ j : Fin m, v j • legendreSignalBasis T j.val ∈ _
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.single j 1, legendreSynthesisLI_single T j 1 |>.trans (one_smul _ _)⟩

/-- Each of the first `m` Legendre basis signals (`k < m`) belongs to `legendreSubspace T m`. -/
theorem legendreSignalBasis_mem_legendreSubspace (T : ℝ) [Fact (0 < T)] {k m : ℕ} (hk : k < m) :
    legendreSignalBasis T k ∈ legendreSubspace T m :=
  ⟨EuclideanSpace.single ⟨k, hk⟩ 1,
    (legendreSynthesisLI_single T ⟨k, hk⟩ 1).trans (one_smul _ _)⟩

/-- Monotonicity of `legendreSubspace T m` in the truncation order `m`. -/
theorem legendreSubspace_mono (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    legendreSubspace T m₁ ≤ legendreSubspace T m₂ := by
  rw [legendreSubspace_eq_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact legendreSignalBasis_mem_legendreSubspace T (j.isLt.trans_le hm)

/-- Exact reconstruction of any signal `u ∈ legendreSubspace T m` from its `m`-dimensional Legendre
coefficient vector `legendreAnalysisCLM T m u`. -/
theorem legendreSynthesisLI_analysis_eq_of_mem (T : ℝ) [Fact (0 < T)] {m : ℕ}
    {u : ContFiniteSignal T ℝ} (hu : u ∈ legendreSubspace T m) :
    legendreSynthesisLI T m (legendreAnalysisCLM T m u) = u := by
  rcases hu with ⟨v, rfl⟩
  change legendreSynthesisLI T m (legendreAnalysisCLM T m (legendreSynthesisLI T m v)) =
    legendreSynthesisLI T m v
  rw [legendreAnalysisCLM_synthesis]

/-- Linear isometric equivalence `EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] legendreSubspace T m` identifying
`ℝᵐ` with the `m`-term Legendre signal subspace. -/
def legendreSubspaceEquiv (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] legendreSubspace T m where
  toLinearEquiv := LinearEquiv.ofInjective
    (legendreSynthesisLI T m).toLinearMap (legendreSynthesisLI T m).injective
  norm_map' v := (legendreSynthesisLI T m).norm_map v

/-- Coercion of `legendreSubspaceEquiv T m v` into `ContFiniteSignal T ℝ` equals
`legendreSynthesisLI T m v`. -/
@[simp, grind =]
theorem coe_legendreSubspaceEquiv_apply (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (legendreSubspaceEquiv T m v : ContFiniteSignal T ℝ) = legendreSynthesisLI T m v := by
  rfl

/-- Inverse of `legendreSubspaceEquiv T m` agrees with `legendreAnalysisCLM T m` on
`legendreSubspace T m`. -/
@[simp, grind =]
theorem legendreSubspaceEquiv_symm_apply (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (u : legendreSubspace T m) :
    (legendreSubspaceEquiv T m).symm u = legendreAnalysisCLM T m (u : ContFiniteSignal T ℝ) := by
  apply (legendreSubspaceEquiv T m).injective
  rw [(legendreSubspaceEquiv T m).apply_symm_apply]
  apply Subtype.ext
  rw [coe_legendreSubspaceEquiv_apply]
  exact (legendreSynthesisLI_analysis_eq_of_mem T u.2).symm

/-- Finite-dimensionality of the `m`-term Legendre subspace `legendreSubspace T m`. -/
instance instFiniteDimensionalLegendreSubspace (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    FiniteDimensional ℝ (legendreSubspace T m) :=
  FiniteDimensional.of_injective
    (legendreSubspaceEquiv T m).symm.toLinearMap (legendreSubspaceEquiv T m).symm.injective

/-- The `m`-term Legendre subspace `legendreSubspace T m` has dimension `m`. -/
@[simp]
theorem finrank_legendreSubspace (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    Module.finrank ℝ (legendreSubspace T m) = m := by
  rw [← (legendreSubspaceEquiv T m).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Operator on `legendreSubspace T m` corresponding to a coefficient-space operator
`Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)`. -/
def legendreSubspaceOp (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    legendreSubspace T m → legendreSubspace T m :=
  fun u ↦ legendreSubspaceEquiv T m (Gtilde ((legendreSubspaceEquiv T m).symm u))

/-- Unapplied definitional equation for `legendreSubspaceOp`. -/
theorem legendreSubspaceOp_def (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    legendreSubspaceOp T m Gtilde =
      fun u ↦ legendreSubspaceEquiv T m (Gtilde ((legendreSubspaceEquiv T m).symm u)) := by
  rfl

/-- Pointwise evaluation of `legendreSubspaceOp`. -/
@[simp, grind =]
theorem legendreSubspaceOp_apply (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (u : legendreSubspace T m) :
    legendreSubspaceOp T m Gtilde u =
      legendreSubspaceEquiv T m (Gtilde ((legendreSubspaceEquiv T m).symm u)) := by
  rfl

/-- Equivalence of nonnegativity between `Gtilde` on `EuclideanSpace ℝ (Fin m)` and the induced
subspace operator `legendreSubspaceOp T m Gtilde` on `legendreSubspace T m`. -/
theorem isNonnegOp_legendreSubspaceOp_iff (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsNonnegOp (legendreSubspaceOp T m Gtilde) ↔ IsNonnegOp Gtilde := by
  rw [isNonnegOp_iff, isNonnegOp_iff]
  constructor
  · intro h v
    have hv := h (legendreSubspaceEquiv T m v)
    rwa [legendreSubspaceOp_apply, (legendreSubspaceEquiv T m).symm_apply_apply,
      (legendreSubspaceEquiv T m).inner_map_map] at hv
  · intro h u
    have hu := h ((legendreSubspaceEquiv T m).symm u)
    rwa [← (legendreSubspaceEquiv T m).inner_map_map, (legendreSubspaceEquiv T m).apply_symm_apply,
      ← legendreSubspaceOp_apply] at hu

/-- Ambient projected extension of `Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)`
to all of `ContFiniteSignal T ℝ` via analysis followed by `Gtilde` and synthesis. -/
def legendreProjectedOp (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ContFiniteSignal T ℝ) : ContFiniteSignal T ℝ :=
  legendreSynthesisLI T m (Gtilde (legendreAnalysisCLM T m u))

/-- Unapplied definitional equation for `legendreProjectedOp`. -/
theorem legendreProjectedOp_def (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    legendreProjectedOp T m Gtilde =
      fun u ↦ legendreSynthesisLI T m (Gtilde (legendreAnalysisCLM T m u)) := by
  rfl

/-- Pointwise evaluation of `legendreProjectedOp`. -/
@[simp, grind =]
theorem legendreProjectedOp_apply (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : ContFiniteSignal T ℝ) :
    legendreProjectedOp T m Gtilde u =
      legendreSynthesisLI T m (Gtilde (legendreAnalysisCLM T m u)) := by
  rfl

/-- On `legendreSubspace T m`, `legendreProjectedOp T m Gtilde` restricts to
`legendreSubspaceOp T m Gtilde`. -/
theorem legendreProjectedOp_coe_subspace (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (u : legendreSubspace T m) :
    legendreProjectedOp T m Gtilde (u : ContFiniteSignal T ℝ) =
      (legendreSubspaceOp T m Gtilde u : ContFiniteSignal T ℝ) := by
  rw [legendreProjectedOp_apply, legendreSubspaceOp_apply, coe_legendreSubspaceEquiv_apply,
    legendreSubspaceEquiv_symm_apply]

/-- If `Gtilde` is nonnegative on `EuclideanSpace ℝ (Fin m)`, then its projected extension
`legendreProjectedOp T m Gtilde` is nonnegative on `ContFiniteSignal T ℝ`. -/
theorem isNonnegOp_legendreProjectedOp_of_isNonnegOp (T : ℝ) [Fact (0 < T)] (m : ℕ)
    {Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hG : IsNonnegOp Gtilde) :
    IsNonnegOp (legendreProjectedOp T m Gtilde) := by
  exact IsNonnegOp.conj_adjoint_clm (legendreSynthesisLI T m).toContinuousLinearMap hG

/-- Exact equivalence: `legendreProjectedOp T m Gtilde` is nonnegative on `ContFiniteSignal T ℝ`
if and only if `Gtilde` is nonnegative on `EuclideanSpace ℝ (Fin m)`. -/
theorem isNonnegOp_legendreProjectedOp_iff (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (Gtilde : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsNonnegOp (legendreProjectedOp T m Gtilde) ↔ IsNonnegOp Gtilde := by
  refine ⟨fun h ↦ isNonnegOp_iff.mpr fun v ↦ ?_, isNonnegOp_legendreProjectedOp_of_isNonnegOp T m⟩
  have hv := isNonnegOp_iff.mp h (legendreSynthesisLI T m v)
  rw [legendreProjectedOp_apply, legendreAnalysisCLM_synthesis,
    (legendreSynthesisLI T m).inner_map_map] at hv
  exact hv

end ShiftedLegendreBasis

/-! ### 3. Benchmark dataset (`T = 20, n = 9, m = 10`) and Gaussian, Laplacian, bilinear kernels -/

section BenchmarkAndKernels

/-- Scoped horizon positivity instance `0 < (20 : ℝ)` for the benchmark signal space
`ContFiniteSignal 20 ℝ`. -/
scoped instance instFactTwentyPos : Fact ((0 : ℝ) < 20) := ⟨by norm_num⟩

/-- The `9` benchmark input signals on `[0, 20]`: `L_i` (in `0`-based index `i.val`) for
`i.val < 5`, and `L_{i-5} + L_{i-4}` for `5 ≤ i.val < 9`. -/
def exampleInputSignal (i : Fin 9) : ContFiniteSignal 20 ℝ :=
  if i.val < 5 then legendreSignalBasis 20 i.val
  else legendreSignalBasis 20 (i.val - 5) + legendreSignalBasis 20 (i.val - 4)

/-- Unapplied definitional equation for `exampleInputSignal`. -/
theorem exampleInputSignal_def (i : Fin 9) :
    exampleInputSignal i =
      if i.val < 5 then legendreSignalBasis 20 i.val
      else legendreSignalBasis 20 (i.val - 5) + legendreSignalBasis 20 (i.val - 4) := by
  rfl

/-- Every benchmark input signal `exampleInputSignal i` (`i : Fin 9`) belongs to the `5`-term
Legendre subspace `legendreSubspace 20 5`. -/
theorem exampleInputSignal_mem_legendreSubspace_five (i : Fin 9) :
    exampleInputSignal i ∈ legendreSubspace 20 5 := by
  rw [exampleInputSignal_def]
  split_ifs with hi
  · exact legendreSignalBasis_mem_legendreSubspace 20 hi
  · exact Submodule.add_mem _
      (legendreSignalBasis_mem_legendreSubspace 20 (by omega))
      (legendreSignalBasis_mem_legendreSubspace 20 (by omega))

/-- Every benchmark input signal `exampleInputSignal i` (`i : Fin 9`) belongs to the `10`-term
Legendre subspace `legendreSubspace 20 10`. -/
theorem exampleInputSignal_mem_legendreSubspace_ten (i : Fin 9) :
    exampleInputSignal i ∈ legendreSubspace 20 10 :=
  legendreSubspace_mono 20 (by decide : 5 ≤ 10) (exampleInputSignal_mem_legendreSubspace_five i)

/-- The `10`-dimensional Legendre coefficient vector in `EuclideanSpace ℝ (Fin 10)` of the `i`-th
benchmark input signal on `[0, 20]`. -/
def exampleInputCoeffVec (i : Fin 9) : EuclideanSpace ℝ (Fin 10) :=
  legendreAnalysisCLM 20 10 (exampleInputSignal i)

/-- Unapplied definitional equation for `exampleInputCoeffVec`. -/
theorem exampleInputCoeffVec_def (i : Fin 9) :
    exampleInputCoeffVec i = legendreAnalysisCLM 20 10 (exampleInputSignal i) := by
  rfl

/-- Exact representation of every benchmark input signal from its `10`-dimensional Legendre
coefficient vector. -/
@[grind =]
theorem legendreSynthesisLI_exampleInputCoeffVec (i : Fin 9) :
    legendreSynthesisLI 20 10 (exampleInputCoeffVec i) = exampleInputSignal i := by
  exact legendreSynthesisLI_analysis_eq_of_mem 20 (exampleInputSignal_mem_legendreSubspace_ten i)

/-- Explicit coordinate formula for `exampleInputCoeffVec i k` (`i : Fin 9`, `k : Fin 10`). -/
theorem exampleInputCoeffVec_apply (i : Fin 9) (k : Fin 10) :
    exampleInputCoeffVec i k =
      if i.val < 5 then (if k.val = i.val then 1 else 0)
      else (if k.val = i.val - 5 then 1 else 0) + (if k.val = i.val - 4 then 1 else 0) := by
  rw [exampleInputCoeffVec_def, legendreAnalysisCLM_apply, exampleInputSignal_def]
  by_cases hi : i.val < 5
  · simp [hi, inner_legendreSignalBasis]
  · simp [hi, inner_add_right, inner_legendreSignalBasis]

/-- The first benchmark coefficient vector `exampleInputCoeffVec 0` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_exampleInputCoeffVec_zero : ‖exampleInputCoeffVec 0‖ = 1 := by
  rw [← (legendreSynthesisLI 20 10).norm_map, legendreSynthesisLI_exampleInputCoeffVec,
    exampleInputSignal_def]
  simp

/-- Nondegeneracy: `exampleInputCoeffVec 0 ≠ 0`. -/
theorem exampleInputCoeffVec_zero_ne_zero : exampleInputCoeffVec 0 ≠ 0 := by
  intro h0
  have hn := norm_exampleInputCoeffVec_zero
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- The `9` benchmark Legendre coefficient vectors in `EuclideanSpace ℝ (Fin 10)` are pairwise
distinct. -/
theorem injective_exampleInputCoeffVec : Function.Injective exampleInputCoeffVec := by
  intro i j hij
  have hsum : ∀ a : Fin 9,
      (∑ k : Fin 10, exampleInputCoeffVec a k) = if a.val < 5 then 1 else 2 := fun a ↦ by
    simp_rw [exampleInputCoeffVec_apply a]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · simp
      · intro k _ hk
        have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin 10, if k.val = a.val - 5 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨a.val - 5, by omega⟩]
        · simp
        · intro k _ hk
          have hne : k.val ≠ a.val - 5 := fun h ↦ hk (Fin.ext h)
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      have hs2 : (∑ k : Fin 10, if k.val = a.val - 4 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨a.val - 4, by omega⟩]
        · simp
        · intro k _ hk
          have hne : k.val ≠ a.val - 4 := fun h ↦ hk (Fin.ext h)
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hs1, hs2]
      norm_num
  have hsum_eq : (if i.val < 5 then (1 : ℝ) else 2) = if j.val < 5 then 1 else 2 := by
    rw [← hsum i, ← hsum j, hij]
  by_cases hi : i.val < 5
  · have hj : j.val < 5 := by
      by_contra hj
      simp [hi, hj] at hsum_eq
    have hk : exampleInputCoeffVec i ⟨i.val, by omega⟩ =
        exampleInputCoeffVec j ⟨i.val, by omega⟩ := by rw [hij]
    rw [exampleInputCoeffVec_apply, exampleInputCoeffVec_apply] at hk
    simp only [hi, hj, ↓reduceIte] at hk
    by_cases hval : i.val = j.val
    · exact Fin.ext hval
    · simp [hval] at hk
  · have hj : ¬ j.val < 5 := by
      intro hj
      simp [hi, hj] at hsum_eq
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hk : exampleInputCoeffVec i ⟨i.val - 5, by omega⟩ =
          exampleInputCoeffVec j ⟨i.val - 5, by omega⟩ := by rw [hij]
      rw [exampleInputCoeffVec_apply, exampleInputCoeffVec_apply] at hk
      simp only [hi, hj, ↓reduceIte] at hk
      have h1 : i.val - 5 ≠ i.val - 4 := by omega
      have h2 : i.val - 5 ≠ j.val - 5 := by omega
      have h3 : i.val - 5 ≠ j.val - 4 := by omega
      simp [h1, h2, h3] at hk
    · exact Fin.ext heq
    · have hk : exampleInputCoeffVec i ⟨j.val - 5, by omega⟩ =
          exampleInputCoeffVec j ⟨j.val - 5, by omega⟩ := by rw [hij]
      rw [exampleInputCoeffVec_apply, exampleInputCoeffVec_apply] at hk
      simp only [hi, hj, ↓reduceIte] at hk
      have h1 : j.val - 5 ≠ i.val - 5 := by omega
      have h2 : j.val - 5 ≠ i.val - 4 := by omega
      have h3 : j.val - 5 ≠ j.val - 4 := by omega
      simp [h1, h2, h3] at hk

/-! #### Operator-valued Gaussian, Laplacian, and bilinear kernels -/

/-- Operator-valued Gaussian kernel `k(v₁, v₂) = exp(-‖v₁ - v₂‖² / σ²) I` on a real inner product
space `U`. -/
def gaussianOpKernel (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ : U) : U →L[ℝ] U :=
  Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) • ContinuousLinearMap.id ℝ U

/-- Unapplied definitional equation for `gaussianOpKernel`. -/
theorem gaussianOpKernel_def (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ : U) :
    gaussianOpKernel U σ v₁ v₂ =
      Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) • ContinuousLinearMap.id ℝ U := by
  rfl

/-- Pointwise evaluation of `gaussianOpKernel`. -/
@[simp, grind =]
theorem gaussianOpKernel_apply (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ x : U) :
    gaussianOpKernel U σ v₁ v₂ x = Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) • x := by
  rfl

/-- Operator-valued Laplacian kernel `k(v₁, v₂) = exp(-‖v₁ - v₂‖ / σ) I` on a real inner product
space `U`. -/
def laplacianOpKernel (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ : U) : U →L[ℝ] U :=
  Real.exp (-‖v₁ - v₂‖ / σ) • ContinuousLinearMap.id ℝ U

/-- Unapplied definitional equation for `laplacianOpKernel`. -/
theorem laplacianOpKernel_def (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ : U) :
    laplacianOpKernel U σ v₁ v₂ =
      Real.exp (-‖v₁ - v₂‖ / σ) • ContinuousLinearMap.id ℝ U := by
  rfl

/-- Pointwise evaluation of `laplacianOpKernel`. -/
@[simp, grind =]
theorem laplacianOpKernel_apply (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (σ : ℝ) (v₁ v₂ x : U) :
    laplacianOpKernel U σ v₁ v₂ x = Real.exp (-‖v₁ - v₂‖ / σ) • x := by
  rfl

/-- Operator-valued bilinear kernel `k(v₁, v₂) = ⟪v₁, v₂⟫_ℝ I` on a real inner product space `U`. -/
def bilinearOpKernel (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (v₁ v₂ : U) : U →L[ℝ] U :=
  ⟪v₁, v₂⟫_ℝ • ContinuousLinearMap.id ℝ U

/-- Unapplied definitional equation for `bilinearOpKernel`. -/
theorem bilinearOpKernel_def (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (v₁ v₂ : U) :
    bilinearOpKernel U v₁ v₂ = ⟪v₁, v₂⟫_ℝ • ContinuousLinearMap.id ℝ U := by
  rfl

/-- Pointwise evaluation of `bilinearOpKernel`. -/
@[simp, grind =]
theorem bilinearOpKernel_apply (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (v₁ v₂ x : U) :
    bilinearOpKernel U v₁ v₂ x = ⟪v₁, v₂⟫_ℝ • x := by
  rfl

/-- Private helper: positive semidefiniteness of `(v₁, v₂) ↦ s v₁ v₂ • id` from finite-sample
positive semidefiniteness of `s` (without requiring completeness of `U`). -/
private theorem isPosSemidefKernel_smul_id
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {s : U → U → ℝ}
    (hs_psd : ∀ (n : ℕ) (u : Fin n → U), (Matrix.of fun i j ↦ s (u i) (u j)).PosSemidef) :
    IsPosSemidefKernel (fun v₁ v₂ : U ↦ s v₁ v₂ • ContinuousLinearMap.id ℝ U) := by
  rw [isPosSemidefKernel_iff]
  intro n u w
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ s (u i) (u j)
  have hP : P.PosSemidef := hs_psd n u
  let q : Fin n → Fin n → ℝ := fun i r ↦ (hP.1.eigenvectorBasis r) i
  let ev : Fin n → ℝ := hP.1.eigenvalues
  have hentry : ∀ i j : Fin n, P i j = ∑ r : Fin n, ev r * (q i r * q j r) := fun i j ↦ by
    have hspec := congr_fun (congr_fun hP.1.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec
    rw [hspec]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      hP.1.eigenvectorUnitary_apply, hP.1.eigenvectorUnitary_apply]
    dsimp only [q]
    ring
  have hterm : ∀ i j : Fin n,
      ⟪w i, (s (u i) (u j) • ContinuousLinearMap.id ℝ U) (w j)⟫_ℝ =
        ∑ r : Fin n, ev r * ⟪q i r • w i, q j r • w j⟫_ℝ := fun i j ↦ by
    change ⟪w i, s (u i) (u j) • w j⟫_ℝ = _
    rw [real_inner_smul_right, show s (u i) (u j) = P i j by rfl, hentry i j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hcomm1 : ∀ i : Fin n,
      (∑ j : Fin n, ∑ r : Fin n, ev r * ⟪q i r • w i, q j r • w j⟫_ℝ) =
        ∑ r : Fin n, ∑ j : Fin n, ev r * ⟪q i r • w i, q j r • w j⟫_ℝ := fun _ ↦ Finset.sum_comm
  simp_rw [hterm, hcomm1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hinner :
      (∑ i : Fin n, ∑ j : Fin n, ev r * ⟪q i r • w i, q j r • w j⟫_ℝ) =
        ev r * ‖∑ i : Fin n, q i r • w i‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [hinner]
  exact mul_nonneg (hP.eigenvalues_nonneg r) (sq_nonneg _)

/-- Any symmetric scalar kernel `s : U → U → ℝ` whose finite sample matrices are positive
semidefinite induces an operator-valued kernel `(v₁, v₂) ↦ s v₁ v₂ • id` that is both symmetric
(`IsSymmetricKernel`) and positive semidefinite (`IsPosSemidefKernel`). -/
theorem isSymmetricKernel_and_isPosSemidefKernel_smul_id
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {s : U → U → ℝ} (hs_symm : ∀ v₁ v₂ : U, s v₁ v₂ = s v₂ v₁)
    (hs_psd : ∀ (n : ℕ) (u : Fin n → U), (Matrix.of fun i j ↦ s (u i) (u j)).PosSemidef) :
    IsSymmetricKernel (fun v₁ v₂ : U ↦ s v₁ v₂ • ContinuousLinearMap.id ℝ U) ∧
      IsPosSemidefKernel (fun v₁ v₂ : U ↦ s v₁ v₂ • ContinuousLinearMap.id ℝ U) := by
  refine ⟨isSymmetricKernel_iff.mpr fun v₁ v₂ ↦ ?_, isPosSemidefKernel_smul_id hs_psd⟩
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial, ContinuousLinearMap.adjoint_id, hs_symm v₁ v₂]

/-- Private helper: positive semidefiniteness of the Gaussian scalar kernel for every `σ : ℝ`. -/
private theorem posSemidef_gaussianScalar (U : Type*) [SeminormedAddCommGroup U]
    [InnerProductSpace ℝ U] (σ : ℝ) :
    Matrix.PosSemidef (fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2)) := by
  have h := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := U) (β := 2) (t := (σ ^ 2)⁻¹)
    (by norm_num) le_rfl (inv_nonneg.mpr (sq_nonneg σ))
  have heq : (fun v₁ v₂ : U ↦ Real.exp (-((σ ^ 2)⁻¹ * ‖v₁ - v₂‖ ^ (2 : ℝ)))) =
      fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) := by
    ext v₁ v₂; rw [Real.rpow_two]; ring_nf
  rwa [heq] at h

/-- Symmetry of `gaussianOpKernel U σ` on any complete real Hilbert space `U` and any `σ : ℝ`. -/
theorem isSymmetricKernel_gaussianOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (σ : ℝ) :
    IsSymmetricKernel (gaussianOpKernel U σ) := by
  have hfun : gaussianOpKernel U σ =
      fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) • ContinuousLinearMap.id ℝ U :=
    funext fun v₁ ↦ funext fun v₂ ↦ gaussianOpKernel_def U σ v₁ v₂
  rw [hfun]
  exact (isSymmetricKernel_and_isPosSemidefKernel_smul_id
    (s := fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2))
    (fun v₁ v₂ ↦ by rw [norm_sub_rev])
    (fun _ u ↦ (posSemidef_gaussianScalar U σ).submatrix u)).1

/-- Positive semidefiniteness of `gaussianOpKernel U σ` on any real inner product space `U` and
any `σ : ℝ`. -/
theorem isPosSemidefKernel_gaussianOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (σ : ℝ) :
    IsPosSemidefKernel (gaussianOpKernel U σ) := by
  have hfun : gaussianOpKernel U σ =
      fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ ^ 2 / σ ^ 2) • ContinuousLinearMap.id ℝ U :=
    funext fun v₁ ↦ funext fun v₂ ↦ gaussianOpKernel_def U σ v₁ v₂
  rw [hfun]
  exact isPosSemidefKernel_smul_id fun _ u ↦ (posSemidef_gaussianScalar U σ).submatrix u

/-- Private helper: positive semidefiniteness of the Laplacian scalar kernel for `0 ≤ σ`. -/
private theorem posSemidef_laplacianScalar (U : Type*) [SeminormedAddCommGroup U]
    [InnerProductSpace ℝ U] {σ : ℝ} (hσ : 0 ≤ σ) :
    Matrix.PosSemidef (fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ / σ)) := by
  have h := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := U) (β := 1) (t := σ⁻¹)
    zero_lt_one (by norm_num) (inv_nonneg.mpr hσ)
  have heq : (fun v₁ v₂ : U ↦ Real.exp (-(σ⁻¹ * ‖v₁ - v₂‖ ^ (1 : ℝ)))) =
      fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ / σ) := by
    ext v₁ v₂; rw [Real.rpow_one]; ring_nf
  rwa [heq] at h

/-- Symmetry of `laplacianOpKernel U σ` on any complete real Hilbert space `U` and any `σ : ℝ`. -/
theorem isSymmetricKernel_laplacianOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (σ : ℝ) :
    IsSymmetricKernel (laplacianOpKernel U σ) := by
  rw [isSymmetricKernel_iff]
  intro v₁ v₂
  rw [laplacianOpKernel_def, laplacianOpKernel_def, map_smulₛₗ, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_id, norm_sub_rev]

/-- Positive semidefiniteness of `laplacianOpKernel U σ` for `0 ≤ σ` on any real inner product
space `U`. -/
theorem isPosSemidefKernel_laplacianOpKernel_of_nonneg (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {σ : ℝ} (hσ : 0 ≤ σ) :
    IsPosSemidefKernel (laplacianOpKernel U σ) := by
  have hfun : laplacianOpKernel U σ =
      fun v₁ v₂ : U ↦ Real.exp (-‖v₁ - v₂‖ / σ) • ContinuousLinearMap.id ℝ U :=
    funext fun v₁ ↦ funext fun v₂ ↦ laplacianOpKernel_def U σ v₁ v₂
  rw [hfun]
  exact isPosSemidefKernel_smul_id fun _ u ↦ (posSemidef_laplacianScalar U hσ).submatrix u

/-- Positive semidefiniteness of `laplacianOpKernel U σ` for `0 < σ` on any real inner product
space `U`. -/
theorem isPosSemidefKernel_laplacianOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {σ : ℝ} (hσ : 0 < σ) :
    IsPosSemidefKernel (laplacianOpKernel U σ) :=
  isPosSemidefKernel_laplacianOpKernel_of_nonneg U hσ.le

/-- Private helper: positive semidefiniteness of finite scalar Gram matrices `⟪u i, u j⟫_ℝ`. -/
private theorem posSemidef_inner_matrix {U : Type*} [SeminormedAddCommGroup U]
    [InnerProductSpace ℝ U] {n : ℕ} (u : Fin n → U) :
    (Matrix.of fun i j ↦ ⟪u i, u j⟫_ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hnorm : (∑ i : Fin n, c i * ∑ j : Fin n, ⟪u i, u j⟫_ℝ * c j) =
        ‖∑ i : Fin n, c i • u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hnorm]
    exact sq_nonneg _

/-- Symmetry of `bilinearOpKernel U` on any complete real Hilbert space `U`. -/
theorem isSymmetricKernel_bilinearOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] :
    IsSymmetricKernel (bilinearOpKernel U) := by
  have hfun : bilinearOpKernel U =
      fun v₁ v₂ : U ↦ ⟪v₁, v₂⟫_ℝ • ContinuousLinearMap.id ℝ U :=
    funext fun v₁ ↦ funext fun v₂ ↦ bilinearOpKernel_def U v₁ v₂
  rw [hfun]
  exact (isSymmetricKernel_and_isPosSemidefKernel_smul_id
    (fun v₁ v₂ ↦ real_inner_comm v₂ v₁)
    (fun _ u ↦ posSemidef_inner_matrix u)).1

/-- Positive semidefiniteness of `bilinearOpKernel U` on any real inner product space `U`. -/
theorem isPosSemidefKernel_bilinearOpKernel (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] :
    IsPosSemidefKernel (bilinearOpKernel U) := by
  have hfun : bilinearOpKernel U =
      fun v₁ v₂ : U ↦ ⟪v₁, v₂⟫_ℝ • ContinuousLinearMap.id ℝ U :=
    funext fun v₁ ↦ funext fun v₂ ↦ bilinearOpKernel_def U v₁ v₂
  rw [hfun]
  exact isPosSemidefKernel_smul_id fun _ u ↦ posSemidef_inner_matrix u

/-- Private nonvanishing helper for Gram operators on nonempty sample families when the `(0, 0)`
diagonal kernel block acts nontrivially on `u 0`. -/
private theorem gramOp_ne_zero_of_apply_zero_ne_zero
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ} [NeZero n]
    {k : U → U → (U →L[ℝ] U)} {u : Fin n → U}
    (h0 : k (u 0) (u 0) (u 0) ≠ 0) :
    gramOp k u ≠ 0 := by
  intro hzero
  let v : SignalTuple n U := WithLp.toLp 2 (Pi.single (0 : Fin n) (u 0))
  have hv : gramOp k u v 0 = 0 := by
    rw [hzero]
    rfl
  rw [gramOp_apply, Finset.sum_eq_single (0 : Fin n)] at hv
  · simp only [v, Pi.single_eq_same] at hv
    exact h0 hv
  · intro j _ hj
    simp [v, Pi.single_eq_of_ne hj]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Nontriviality of the benchmark Gaussian Gram operator (`σ = 100`) on `exampleInputCoeffVec`. -/
theorem gramOp_gaussianOpKernel_exampleInputCoeffVec_ne_zero :
    gramOp (gaussianOpKernel (EuclideanSpace ℝ (Fin 10)) 100) exampleInputCoeffVec ≠ 0 := by
  refine gramOp_ne_zero_of_apply_zero_ne_zero ?_
  rw [gaussianOpKernel_apply, sub_self, norm_zero]
  simpa using exampleInputCoeffVec_zero_ne_zero

/-- Nontriviality of the benchmark Laplacian Gram operator (`σ = 100`) on `exampleInputCoeffVec`. -/
theorem gramOp_laplacianOpKernel_exampleInputCoeffVec_ne_zero :
    gramOp (laplacianOpKernel (EuclideanSpace ℝ (Fin 10)) 100) exampleInputCoeffVec ≠ 0 := by
  refine gramOp_ne_zero_of_apply_zero_ne_zero ?_
  rw [laplacianOpKernel_apply, sub_self, norm_zero, neg_zero, zero_div, Real.exp_zero, one_smul]
  exact exampleInputCoeffVec_zero_ne_zero

/-- Nontriviality of the benchmark bilinear Gram operator on `exampleInputCoeffVec`. -/
theorem gramOp_bilinearOpKernel_exampleInputCoeffVec_ne_zero :
    gramOp (bilinearOpKernel (EuclideanSpace ℝ (Fin 10))) exampleInputCoeffVec ≠ 0 := by
  refine gramOp_ne_zero_of_apply_zero_ne_zero ?_
  rw [bilinearOpKernel_apply, real_inner_self_eq_norm_sq, norm_exampleInputCoeffVec_zero,
    one_pow, one_smul]
  exact exampleInputCoeffVec_zero_ne_zero

end BenchmarkAndKernels

end Papers.arxiv_2404_08297
