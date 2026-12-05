/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_01731.Defs

import PaperLib.Order.Partition.Pairing
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gradient Estimation Variance and Exact Gaussian Moments

Moment and variance computations for the stochastic gradient step in Dynamic Anisotropic Smoothing
(`arXiv:2405.01731v1`), proved under standard Lean axioms:

- Quadratic Taylor step components `quadApproxFirstOrder`, `quadApproxSecondOrder`,
  `taylorQuadStep`, empirical DAS step `empiricalDASStep`, and total gradient error
  `totalGradError`.
- Sample-average variance scaling `variance_avg_eq_inv_mul_variance`,
  `variance_empiricalDASStep_coord`, and `totalGradError_empiricalDASStep`.
- Exact standard Gaussian coordinate moments of orders 1, 2, 3, 4, and 6 via Isserlis' theorem.
- Closed-form means, variances, covariances, diagonal and 1D specializations, and total summed
  variance of the quadratic Taylor approximation.
-/

namespace Papers.arxiv_2405_01731

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix InnerProductSpace

public section

section Definitions

/-- First-order term `X(v) = L v` in the quadratic expansion of the DAS gradient step. -/
noncomputable def quadApproxFirstOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) L v

theorem quadApproxFirstOrder_def {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) :
    quadApproxFirstOrder L = fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L v := by rfl

@[simp] theorem quadApproxFirstOrder_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadApproxFirstOrder L v = Matrix.toEuclideanCLM (𝕜 := ℝ) L v := by rfl

theorem quadApproxFirstOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    quadApproxFirstOrder L v i = ∑ j : ι, L i j * v j := by
  rw [quadApproxFirstOrder_apply, Matrix.toEuclideanCLM_apply_apply]

/-- Second-order term `Y(v) = ⟨v, (Lᵀ H L) v⟩ (L v)` in the quadratic expansion. -/
noncomputable def quadApproxSecondOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Lᵀ * H * L) v⟫_ℝ • Matrix.toEuclideanCLM (𝕜 := ℝ) L v

theorem quadApproxSecondOrder_def {ι : Type*} [Fintype ι] [DecidableEq ι] (H L : Matrix ι ι ℝ) :
    quadApproxSecondOrder H L = fun v ↦
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Lᵀ * H * L) v⟫_ℝ • Matrix.toEuclideanCLM (𝕜 := ℝ) L v :=
  by rfl

@[simp] theorem quadApproxSecondOrder_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadApproxSecondOrder H L v =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Lᵀ * H * L) v⟫_ℝ • Matrix.toEuclideanCLM (𝕜 := ℝ) L v :=
  by rfl

theorem quadApproxSecondOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    quadApproxSecondOrder H L v i =
      ∑ j : ι, ∑ k : ι, ∑ l : ι, L i j * (Lᵀ * H * L) k l * (v j * v k * v l) := by
  rw [quadApproxSecondOrder_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toEuclideanCLM_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanCLM_apply_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Quadratic Taylor approximation `v ↦ c • X(v) + d • Y(v)` to a single DAS gradient sample. -/
noncomputable def taylorQuadStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : ℝ) (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  c • quadApproxFirstOrder L v + d • quadApproxSecondOrder H L v

theorem taylorQuadStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c d : ℝ) (H L : Matrix ι ι ℝ) :
    taylorQuadStep c d H L =
      fun v ↦ c • quadApproxFirstOrder L v + d • quadApproxSecondOrder H L v := by rfl

@[simp] theorem taylorQuadStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : ℝ) (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    taylorQuadStep c d H L v =
      c • quadApproxFirstOrder L v + d • quadApproxSecondOrder H L v := by rfl

theorem taylorQuadStep_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : ℝ) (H L : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    taylorQuadStep c d H L v i =
      c * quadApproxFirstOrder L v i + d * quadApproxSecondOrder H L v i := by
  simp [taylorQuadStep_apply]

/-- Total gradient estimation error `E = ∑_i Var[(dx)_i]` of a random vector `dx`. -/
noncomputable def totalGradError {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (dx : Ω → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, Var[fun ω ↦ dx ω i; μ]

theorem totalGradError_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) :
    totalGradError (ι := ι) μ = fun dx ↦ ∑ i : ι, Var[fun ω ↦ dx ω i; μ] := by rfl

@[simp] theorem totalGradError_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (dx : Ω → EuclideanSpace ℝ ι) :
    totalGradError μ dx = ∑ i : ι, Var[fun ω ↦ dx ω i; μ] := by rfl

/-- The total gradient estimation error equals the trace of the coordinate covariance matrix. -/
theorem totalGradError_eq_trace_covMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (dx : Ω → EuclideanSpace ℝ ι)
    (hdx : ∀ i : ι, AEMeasurable (fun ω ↦ dx ω i) μ) :
    totalGradError μ dx =
      (Matrix.of fun i j : ι ↦ cov[fun ω ↦ dx ω i, fun ω ↦ dx ω j; μ]).trace := by
  simp only [totalGradError_apply, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (covariance_self (hdx i)).symm

/-- Empirical DAS gradient step averaged over `nS` Monte Carlo samples `(V_k, Z_k)`. -/
noncomputable def empiricalDASStep {Ω Ξ ι : Type*} [Fintype ι] [DecidableEq ι] {nS : ℕ}
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (fHat : EuclideanSpace ℝ ι → Ξ → ℝ)
    (V : Fin nS → Ω → EuclideanSpace ℝ ι) (Z : Fin nS → Ω → Ξ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  (nS : ℝ)⁻¹ • ∑ k : Fin nS, Matrix.toEuclideanCLM (𝕜 := ℝ) L
    (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω)

theorem empiricalDASStep_def {Ω Ξ ι : Type*} [Fintype ι] [DecidableEq ι] {nS : ℕ}
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (fHat : EuclideanSpace ℝ ι → Ξ → ℝ)
    (V : Fin nS → Ω → EuclideanSpace ℝ ι) (Z : Fin nS → Ω → Ξ) :
    empiricalDASStep L x fHat V Z = fun ω ↦ (nS : ℝ)⁻¹ • ∑ k : Fin nS, Matrix.toEuclideanCLM
      (𝕜 := ℝ) L (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω) := by rfl

@[simp] theorem empiricalDASStep_apply {Ω Ξ ι : Type*} [Fintype ι] [DecidableEq ι] {nS : ℕ}
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (fHat : EuclideanSpace ℝ ι → Ξ → ℝ)
    (V : Fin nS → Ω → EuclideanSpace ℝ ι) (Z : Fin nS → Ω → Ξ) (ω : Ω) :
    empiricalDASStep L x fHat V Z ω = (nS : ℝ)⁻¹ • ∑ k : Fin nS, Matrix.toEuclideanCLM (𝕜 := ℝ) L
      (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω) := by rfl

end Definitions

section EmpiricalVariance

/-- Variance of the empirical mean of `nS` pairwise i.i.d. square-integrable random variables
equals `nS⁻¹` times the single-sample variance. -/
theorem variance_avg_eq_inv_mul_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {nS : ℕ} (hnS : 0 < nS) {S : Fin nS → Ω → ℝ}
    (hindep : Pairwise fun a b ↦ IndepFun (S a) (S b) μ)
    (hident : ∀ k : Fin nS, IdentDistrib (S k) (S ⟨0, hnS⟩) μ μ)
    (hmem : MemLp (S ⟨0, hnS⟩) 2 μ) :
    Var[fun ω ↦ (nS : ℝ)⁻¹ * ∑ k : Fin nS, S k ω; μ] = (nS : ℝ)⁻¹ * Var[S ⟨0, hnS⟩; μ] := by
  have hmem_all : ∀ k : Fin nS, MemLp (S k) 2 μ := fun k ↦ (hident k).memLp_iff.mpr hmem
  have hsum_fn : (fun ω ↦ ∑ k : Fin nS, S k ω) = ∑ k : Fin nS, S k := by ext ω; simp
  have hsum : Var[fun ω ↦ ∑ k : Fin nS, S k ω; μ] = ∑ k : Fin nS, Var[S k; μ] := by
    rw [hsum_fn]; exact IndepFun.variance_sum (fun k _ ↦ hmem_all k) (fun _ _ _ _ h ↦ hindep h)
  rw [variance_const_mul, hsum]
  simp_rw [fun k ↦ (hident k).variance_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hnS.ne']

/-- Coordinatewise variance scaling by `nS⁻¹` for the empirical DAS gradient step. -/
theorem variance_empiricalDASStep_coord {Ω Ξ ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {nS : ℕ} (hnS : 0 < nS)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (fHat : EuclideanSpace ℝ ι → Ξ → ℝ)
    (V : Fin nS → Ω → EuclideanSpace ℝ ι) (Z : Fin nS → Ω → Ξ) (i : ι)
    (hindep : Pairwise fun a b ↦ IndepFun
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V a ω) + x) (Z a ω) • V a ω) i)
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V b ω) + x) (Z b ω) • V b ω) i) μ)
    (hident : ∀ k : Fin nS, IdentDistrib
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω) i)
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
          (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω) i) μ μ)
    (hmem : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
      (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
        (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω) i) 2 μ) :
    Var[fun ω ↦ empiricalDASStep L x fHat V Z ω i; μ] =
      (nS : ℝ)⁻¹ * Var[fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
          (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω) i; μ] := by
  rw [show (fun ω ↦ empiricalDASStep L x fHat V Z ω i) = fun ω ↦ (nS : ℝ)⁻¹ * ∑ k : Fin nS,
    Matrix.toEuclideanCLM (𝕜 := ℝ) L
      (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω) i from
    funext fun ω ↦ by simp [empiricalDASStep_apply, PiLp.smul_apply, smul_eq_mul]]
  exact variance_avg_eq_inv_mul_variance hnS hindep hident hmem

/-- Total gradient estimation error of the `nS`-sample empirical DAS step equals `nS⁻¹` times
the total error of a single sample. -/
theorem totalGradError_empiricalDASStep {Ω Ξ ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {nS : ℕ} (hnS : 0 < nS)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (fHat : EuclideanSpace ℝ ι → Ξ → ℝ)
    (V : Fin nS → Ω → EuclideanSpace ℝ ι) (Z : Fin nS → Ω → Ξ)
    (hindep : ∀ i : ι, Pairwise fun a b ↦ IndepFun
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V a ω) + x) (Z a ω) • V a ω) i)
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V b ω) + x) (Z b ω) • V b ω) i) μ)
    (hident : ∀ i : ι, ∀ k : Fin nS, IdentDistrib
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V k ω) + x) (Z k ω) • V k ω) i)
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
          (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω) i) μ μ)
    (hmem : ∀ i : ι, MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
      (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
        (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω) i) 2 μ) :
    totalGradError μ (empiricalDASStep L x fHat V Z) =
      (nS : ℝ)⁻¹ * totalGradError μ (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L
        (fHat (Matrix.toEuclideanCLM (𝕜 := ℝ) L (V ⟨0, hnS⟩ ω) + x)
          (Z ⟨0, hnS⟩ ω) • V ⟨0, hnS⟩ ω)) := by
  simp only [totalGradError_apply]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    variance_empiricalDASStep_coord hnS L x fHat V Z i (hindep i) (hident i) (hmem i)

end EmpiricalVariance

section StandardGaussianMoments

private lemma stdGaussian_eq_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]; simp [CFC.sqrt_one]

private lemma integrable_coord_prod_stdGaussian {ι α : Type*} [Fintype ι]
    (s : Finset α) (idx : α → ι) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ ∏ u ∈ s, v (idx u))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  exact integrable_prod_eval_multivariateGaussian_zero 1 s idx

private lemma sum_isPairing_empty {α : Type*} [DecidableEq α] (g : Finset α → ℝ) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition (∅ : Finset α))).filter
      (fun P ↦ P.IsPairing), ∏ B ∈ P.parts, g B = 1 := by
  have hfilter : (Finset.univ : Finset (Finpartition (∅ : Finset α))).filter
      (fun P ↦ P.IsPairing) = {Finpartition.empty (Finset α)} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ by
      ext B; simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      exact fun hB ↦ P.ne_bot hB (Finset.subset_empty.mp (P.le hB)), fun h ↦ by
      rw [h, Finpartition.isPairing_iff]; intro B hB; simp [Finpartition.empty_parts] at hB⟩
  rw [hfilter, Finset.sum_singleton, Finpartition.empty_parts, Finset.prod_empty]

private lemma sum_isPairing_pair {α : Type*} [DecidableEq α] (g : Finset α → ℝ)
    {x y : α} (hxy : x ≠ y) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition ({x, y} : Finset α))).filter
      (fun P ↦ P.IsPairing), ∏ B ∈ P.parts, g B = g {x, y} := by
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (x := x) (by simp) g,
    Finset.erase_insert (by simp [hxy]), Finset.sum_singleton,
    show ({y} : Finset α).erase y = ∅ by simp, sum_isPairing_empty, mul_one]

private lemma sum_isPairing_four_of_eq {α : Type*} [DecidableEq α] {s : Finset α}
    (g : Finset α → ℝ) (a b c d : α) (hs : s = {a, b, c, d})
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter
      (fun P ↦ P.IsPairing), ∏ B ∈ P.parts, g B =
      g {a, b} * g {c, d} + g {a, c} * g {b, d} + g {a, d} * g {b, c} := by
  rcases hnd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  subst hs; rw [Finpartition.sum_filter_isPairing_eq_sum_erase (x := a) (by simp) g,
    Finset.erase_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton,
    Finset.erase_insert (by simp [hbc, hbd]),
    show ({b, c, d} : Finset α).erase c = {b, d} by
      rw [Finset.insert_comm b c]; exact Finset.erase_insert (by simp [hbc.symm, hcd]),
    show ({b, c, d} : Finset α).erase d = {b, c} by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind,
    sum_isPairing_pair g hcd, sum_isPairing_pair g hbd, sum_isPairing_pair g hbc]
  ring

/-- First coordinate moment under the standard multivariate Gaussian vanishes. -/
theorem integral_coord_stdGaussian {ι : Type*} [Fintype ι] (a : ι) :
    ∫ v : EuclideanSpace ℝ ι, v a ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  classical
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  simpa using TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) a

/-- Second coordinate product moment under the standard multivariate Gaussian is `δ_{ab}`. -/
theorem integral_coord_mul_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ∫ v : EuclideanSpace ℝ ι, v a * v b ∂stdGaussian (EuclideanSpace ℝ ι) =
      if a = b then 1 else 0 := by
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  let idx : Fin 2 → ι := fun u ↦ match u with | 0 => a | 1 => b
  rw [show (fun v : EuclideanSpace ℝ ι ↦ v a * v b) =
      fun v ↦ ∏ u ∈ (Finset.univ : Finset (Fin 2)), v (idx u) from
      funext fun v ↦ by simp [Fin.prod_univ_two, idx],
    integral_prod_eval_multivariateGaussian_zero Matrix.PosSemidef.one,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, sum_isPairing_pair _ (by decide),
    pairBlockWeight_pair (by decide)] <;> simp [idx, Matrix.one_apply, eq_comm]

/-- Third coordinate product moment under the standard multivariate Gaussian vanishes. -/
theorem integral_coord_three_stdGaussian {ι : Type*} [Fintype ι] (a b c : ι) :
    ∫ v : EuclideanSpace ℝ ι, v a * v b * v c ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  classical
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  let idx : Fin 3 → ι := fun u ↦ match u with | 0 => a | 1 => b | 2 => c
  rw [show (fun v : EuclideanSpace ℝ ι ↦ v a * v b * v c) =
      fun v ↦ ∏ u ∈ (Finset.univ : Finset (Fin 3)), v (idx u) from
      funext fun v ↦ by simp [Fin.prod_univ_three, idx]]
  exact integral_prod_eval_multivariateGaussian_zero_of_odd Matrix.PosSemidef.one
    (by decide : Odd #(Finset.univ : Finset (Fin 3))) idx

/-- Fourth coordinate product moment under `stdGaussian` (Isserlis' theorem). -/
theorem integral_coord_pow_four_mul_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d : ι) :
    ∫ v : EuclideanSpace ℝ ι, v a * v b * v c * v d ∂stdGaussian (EuclideanSpace ℝ ι) =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) +
      (if a = c then 1 else 0) * (if b = d then 1 else 0) +
      (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  simpa [Matrix.one_apply] using
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian
      (S := (1 : Matrix ι ι ℝ)) Matrix.PosSemidef.one a b c d

/-- Sixth coordinate product moment under `stdGaussian` (15-term Isserlis–Wick expansion). -/
theorem integral_coord_six_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d e f : ι) :
    ∫ v : EuclideanSpace ℝ ι,
        v a * v b * v c * v d * v e * v f ∂stdGaussian (EuclideanSpace ℝ ι) =
      (if a = b then (1 : ℝ) else 0) *
        ((if c = d then 1 else 0) * (if e = f then 1 else 0) +
         (if c = e then 1 else 0) * (if d = f then 1 else 0) +
         (if c = f then 1 else 0) * (if d = e then 1 else 0)) +
      (if a = c then (1 : ℝ) else 0) *
        ((if b = d then 1 else 0) * (if e = f then 1 else 0) +
         (if b = e then 1 else 0) * (if d = f then 1 else 0) +
         (if b = f then 1 else 0) * (if d = e then 1 else 0)) +
      (if a = d then (1 : ℝ) else 0) *
        ((if b = c then 1 else 0) * (if e = f then 1 else 0) +
         (if b = e then 1 else 0) * (if c = f then 1 else 0) +
         (if b = f then 1 else 0) * (if c = e then 1 else 0)) +
      (if a = e then (1 : ℝ) else 0) *
        ((if b = c then 1 else 0) * (if d = f then 1 else 0) +
         (if b = d then 1 else 0) * (if c = f then 1 else 0) +
         (if b = f then 1 else 0) * (if c = d then 1 else 0)) +
      (if a = f then (1 : ℝ) else 0) *
        ((if b = c then 1 else 0) * (if d = e then 1 else 0) +
         (if b = d then 1 else 0) * (if c = e then 1 else 0) +
         (if b = e then 1 else 0) * (if c = d then 1 else 0)) := by
  rw [stdGaussian_eq_multivariateGaussian_zero_one]
  let idx : Fin 6 → ι := fun u ↦ match u with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  have hprod : (fun v : EuclideanSpace ℝ ι ↦ v a * v b * v c * v d * v e * v f) =
      fun v ↦ ∏ u ∈ (Finset.univ : Finset (Fin 6)), v (idx u) := by
    ext v; simp [Fin.prod_univ_six, idx, mul_assoc]
  rw [hprod, integral_prod_eval_multivariateGaussian_zero Matrix.PosSemidef.one]
  let g : Finset (Fin 6) → ℝ :=
    pairBlockWeight (fun u v : Fin 6 ↦ (1 : Matrix ι ι ℝ) (idx u) (idx v))
  have hg : ∀ u v : Fin 6, g {u, v} = if u = v then 0 else if idx u = idx v then 1 else 0 := by
    intro u v; by_cases huv : u = v
    · subst huv; simp [g, pairBlockWeight_singleton]
    · simp only [huv, ↓reduceIte, g]; rw [pairBlockWeight_pair huv] <;>
        simp [Matrix.one_apply, eq_comm]
  change ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin 6)) ↦
    P.IsPairing), ∏ B ∈ P.parts, g B = _
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (x := (0 : Fin 6)) (by simp) g,
    show (Finset.univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sum_isPairing_four_of_eq g 2 3 4 5 (by decide) (by decide),
    sum_isPairing_four_of_eq g 1 3 4 5 (by decide) (by decide),
    sum_isPairing_four_of_eq g 1 2 4 5 (by decide) (by decide),
    sum_isPairing_four_of_eq g 1 2 3 5 (by decide) (by decide),
    sum_isPairing_four_of_eq g 1 2 3 4 (by decide) (by decide)]
  simp only [hg]; dsimp [idx]; norm_num [Fin.ext_iff]; ring

end StandardGaussianMoments

section QuadraticStepMoments

private lemma memLp_coord_stdGaussian {ι : Type*} [Fintype ι] (j : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ v j) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine (memLp_two_iff_integrable_sq
    (EuclideanSpace.proj j).continuous.aestronglyMeasurable).mpr ?_
  simpa [sq] using integrable_coord_prod_stdGaussian (Finset.univ : Finset (Fin 2)) (fun _ ↦ j)

private lemma memLp_coord_triple_stdGaussian {ι : Type*} [Fintype ι] (j k l : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ v j * v k * v l) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let idx : Fin 6 → ι := fun u ↦ match u with
    | 0 => j | 1 => k | 2 => l | 3 => j | 4 => k | 5 => l
  have heq : (fun v : EuclideanSpace ℝ ι ↦ (v j * v k * v l) ^ 2) =
      fun v ↦ ∏ u ∈ (Finset.univ : Finset (Fin 6)), v (idx u) := by
    ext v; simp only [Fin.prod_univ_six, idx]; ring
  exact (memLp_two_iff_integrable_sq
    ((((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj k).continuous).mul
      (EuclideanSpace.proj l).continuous).aestronglyMeasurable)).mpr
    (heq ▸ integrable_coord_prod_stdGaussian Finset.univ idx)

private lemma integral_sum_two {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    (f : ι → ι → EuclideanSpace ℝ ι → ℝ) (hf : ∀ a b, Integrable (f a b) μ) :
    ∫ v, ∑ a : ι, ∑ b : ι, f a b v ∂μ = ∑ a : ι, ∑ b : ι, ∫ v, f a b v ∂μ := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hf a b

private lemma integral_sum_four {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    (f : ι → ι → ι → ι → EuclideanSpace ℝ ι → ℝ) (hf : ∀ a b c d, Integrable (f a b c d) μ) :
    ∫ v, ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a b c d v ∂μ =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∫ v, f a b c d v ∂μ := by
  rw [integral_sum_two _ _ fun a b ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun d _ ↦ hf a b c d]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ integral_sum_two _ _ (hf a b)

private lemma integral_sum_six {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    (f : ι → ι → ι → ι → ι → ι → EuclideanSpace ℝ ι → ℝ)
    (hf : ∀ a b c d e g, Integrable (f a b c d e g) μ) :
    ∫ v, ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ g : ι, f a b c d e g v ∂μ =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ g : ι, ∫ v, f a b c d e g v ∂μ := by
  rw [integral_sum_two _ _ fun a b ↦ integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _
    fun d _ ↦ integrable_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun g _ ↦ hf a b c d e g]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ integral_sum_four _ _ (hf a b)

/-- Every coordinate of `quadApproxFirstOrder L` is square-integrable under `stdGaussian`. -/
theorem memLp_quadApproxFirstOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ quadApproxFirstOrder L v i) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ quadApproxFirstOrder L v i) =
    fun v ↦ ∑ j : ι, L i j * v j from funext fun v ↦ quadApproxFirstOrder_coord L v i]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (memLp_coord_stdGaussian j).const_mul _

/-- Every coordinate of `quadApproxSecondOrder H L` is square-integrable under `stdGaussian`. -/
theorem memLp_quadApproxSecondOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H L : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ quadApproxSecondOrder H L v i) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ quadApproxSecondOrder H L v i) =
    fun v ↦ ∑ j : ι, ∑ k : ι, ∑ l : ι, L i j * (Lᵀ * H * L) k l * (v j * v k * v l) from
    funext fun v ↦ quadApproxSecondOrder_coord H L v i]
  exact memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
    memLp_finsetSum Finset.univ fun l _ ↦ (memLp_coord_triple_stdGaussian j k l).const_mul _

/-- Every coordinate of `quadApproxFirstOrder L` has zero expectation under `stdGaussian`. -/
theorem integral_quadApproxFirstOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (i : ι) :
    ∫ v : EuclideanSpace ℝ ι, quadApproxFirstOrder L v i
      ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  simp_rw [quadApproxFirstOrder_coord]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((memLp_coord_stdGaussian j).integrable one_le_two).const_mul (L i j)]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, integral_coord_stdGaussian, mul_zero]

/-- Every coordinate of `quadApproxSecondOrder H L` has zero expectation under `stdGaussian`. -/
theorem integral_quadApproxSecondOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H L : Matrix ι ι ℝ) (i : ι) :
    ∫ v : EuclideanSpace ℝ ι, quadApproxSecondOrder H L v i
      ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  simp_rw [quadApproxSecondOrder_coord]
  have hint : ∀ j k l : ι, Integrable (fun v : EuclideanSpace ℝ ι ↦
      L i j * (Lᵀ * H * L) k l * (v j * v k * v l)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun j k l ↦ ((memLp_coord_triple_stdGaussian j k l).integrable one_le_two).const_mul _
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hint j k l]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [integral_sum_two _ _ (hint j)]
  exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
    rw [integral_const_mul, integral_coord_three_stdGaussian, mul_zero]

/-- Exact coordinate variance of the first-order term: `Var[X_i(v)] = (L Lᵀ)_{ii}`. -/
theorem variance_quadApproxFirstOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (i : ι) :
    Var[fun v : EuclideanSpace ℝ ι ↦ quadApproxFirstOrder L v i;
      stdGaussian (EuclideanSpace ℝ ι)] = (L * Lᵀ) i i := by
  rw [variance_eq_integral (memLp_quadApproxFirstOrder_coord L i).aemeasurable,
    integral_quadApproxFirstOrder_coord]; simp only [sub_zero]
  rw [show (fun v : EuclideanSpace ℝ ι ↦ (quadApproxFirstOrder L v i) ^ 2) =
      fun v ↦ ∑ j : ι, ∑ k : ι, (L i j * L i k) * (v j * v k) from funext fun v ↦ by
      simp_rw [quadApproxFirstOrder_coord, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_sum_two _ _ fun j k ↦ (by simpa [Fin.prod_univ_two] using
      integrable_coord_prod_stdGaussian (Finset.univ : Finset (Fin 2)) ![j, k] :
      Integrable (fun v ↦ v j * v k) (stdGaussian (EuclideanSpace ℝ ι))).const_mul _]
  simp_rw [integral_const_mul, integral_coord_mul_stdGaussian]; simp [Matrix.mul_apply]

private noncomputable def wickFour {ι : Type*} [DecidableEq ι] (x y z w : ι) : ℝ :=
  (if x = y then 1 else 0) * (if z = w then 1 else 0) +
  (if x = z then 1 else 0) * (if y = w then 1 else 0) +
  (if x = w then 1 else 0) * (if y = z then 1 else 0)

private lemma wickFour_perm {ι : Type*} [DecidableEq ι] (b c d f : ι) :
    wickFour b c d f = wickFour f d b c := by dsimp only [wickFour]; simp only [eq_comm]; ring

private lemma mul_boole_ite {P : Prop} [Decidable P] (a b : ℝ) :
    a * ((if P then (1 : ℝ) else 0) * b) = if P then a * b else 0 := by split_ifs <;> ring

private lemma mul_boole_two {P Q : Prop} [Decidable P] [Decidable Q] (x : ℝ) :
    x * ((if P then (1 : ℝ) else 0) * (if Q then 1 else 0)) =
      if P then (if Q then x else 0) else 0 := by split_ifs <;> ring

private lemma sum_if_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P] (f : α → ℝ) :
    (∑ x ∈ s, if P then f x else 0) = if P then ∑ x ∈ s, f x else 0 := by split_ifs <;> simp

private lemma sum_wickFour {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, g a b c d * wickFour a b c d =
      (∑ a : ι, ∑ c : ι, g a a c c) + (∑ a : ι, ∑ b : ι, g a b a b) +
      (∑ a : ι, ∑ b : ι, g a b b a) := by
  simp_rw [wickFour, mul_add, Finset.sum_add_distrib, mul_boole_two]
  simp only [sum_if_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact coordinate covariance between the first- and second-order terms for symmetric `H`:
`Cov[X_i(v), Y_i(v)] = (L Lᵀ)_{ii} tr(Lᵀ H L) + 2 (L (Lᵀ H L) Lᵀ)_{ii}`. -/
theorem covariance_quadApproxFirstOrder_secondOrder_coord {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) (i : ι) :
    cov[fun v : EuclideanSpace ℝ ι ↦ quadApproxFirstOrder L v i,
        fun v : EuclideanSpace ℝ ι ↦ quadApproxSecondOrder H L v i;
        stdGaussian (EuclideanSpace ℝ ι)] =
      (L * Lᵀ) i i * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ) i i := by
  set M : Matrix ι ι ℝ := Lᵀ * H * L
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, ← Matrix.mul_assoc]
  rw [covariance_eq_sub (memLp_quadApproxFirstOrder_coord L i)
    (memLp_quadApproxSecondOrder_coord H L i),
    integral_quadApproxFirstOrder_coord, integral_quadApproxSecondOrder_coord]
  simp only [mul_zero, sub_zero, Pi.mul_apply]
  have hexp : (fun v : EuclideanSpace ℝ ι ↦
      quadApproxFirstOrder L v i * quadApproxSecondOrder H L v i) =
      fun v ↦ ∑ a : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (L i a * L i j * M k l) * (v a * v j * v k * v l) := by
    ext v; simp_rw [quadApproxFirstOrder_coord, quadApproxSecondOrder_coord, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint : ∀ a j k l : ι, Integrable (fun v : EuclideanSpace ℝ ι ↦
      (L i a * L i j * M k l) * (v a * v j * v k * v l)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun a j k l ↦ (by simpa [Fin.prod_univ_four, mul_assoc] using
      integrable_coord_prod_stdGaussian (Finset.univ : Finset (Fin 4)) ![a, j, k, l] :
      Integrable (fun v ↦ v a * v j * v k * v l) (stdGaussian (EuclideanSpace ℝ ι))).const_mul _
  rw [hexp, integral_sum_four _ _ hint]
  have h4 : ∀ a j k l : ι,
      ∫ v, (L i a * L i j * M k l) * (v a * v j * v k * v l) ∂stdGaussian (EuclideanSpace ℝ ι) =
        (L i a * L i j * M k l) * wickFour a j k l := fun a j k l ↦ by
    rw [integral_const_mul, integral_coord_pow_four_mul_stdGaussian]; rfl
  simp_rw [h4, sum_wickFour]
  have ht1 : (∑ a : ι, ∑ k : ι, L i a * L i a * M k k) = (L * Lᵀ) i i * M.trace := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply,
      Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  have ht2 : (∑ a : ι, ∑ j : ι, L i a * L i j * M a j) = (L * M * Lᵀ) i i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have ht3 : (∑ a : ι, ∑ j : ι, L i a * L i j * M j a) = (L * M * Lᵀ) i i := by
    rw [← ht2]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
      by rw [hM.apply j a]
  rw [ht1, ht2, ht3]; ring

private lemma sum_diag_wickFour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M : Matrix ι ι ℝ) (hM : M.IsSymm) (i : ι) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, ∑ f : ι,
      L i a * M b c * L i a * M e f * wickFour b c e f =
      (L * Lᵀ) i i * (M.trace ^ 2 + 2 * (M * M).trace) := by
  have hw : ∑ b : ι, ∑ c : ι, ∑ e : ι, ∑ f : ι, M b c * M e f * wickFour b c e f =
      M.trace ^ 2 + 2 * (M * M).trace := by
    rw [sum_wickFour (fun b c e f ↦ M b c * M e f)]
    have h1 : (∑ b : ι, ∑ e : ι, M b b * M e e) = M.trace ^ 2 := by
      simp only [sq, Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : (∑ b : ι, ∑ c : ι, M b c * M b c) = (M * M).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hM.apply b c]
    have h3 : (∑ b : ι, ∑ c : ι, M b c * M c b) = (M * M).trace := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [h1, h2, h3]; ring
  rw [show (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ e : ι, ∑ f : ι,
      L i a * M b c * L i a * M e f * wickFour b c e f) =
      ∑ a : ι, (L i a * L i a) *
        ∑ b : ι, ∑ c : ι, ∑ e : ι, ∑ f : ι, M b c * M e f * wickFour b c e f from
    Finset.sum_congr rfl fun a _ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦
          Finset.sum_congr rfl fun f _ ↦ by ring,
    hw, ← Finset.sum_mul]
  simp [Matrix.mul_apply]

private lemma sum_cross_wickFour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M : Matrix ι ι ℝ) (hM : M.IsSymm) (i : ι) :
    ∑ a : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
      L i a * M a c * L i d * M e f * wickFour c d e f =
      (L * M * Lᵀ) i i * M.trace + 2 * (L * M * M * Lᵀ) i i := by
  simp_rw [sum_wickFour (fun c d e f ↦ L i _ * M _ c * L i d * M e f), Finset.sum_add_distrib]
  have h1 : (∑ a : ι, ∑ c : ι, ∑ e : ι, L i a * M a c * L i c * M e e) =
      (L * M * Lᵀ) i i * M.trace := by
    calc (∑ a : ι, ∑ c : ι, ∑ e : ι, L i a * M a c * L i c * M e e)
        = (∑ a : ι, ∑ c : ι, L i a * M a c * L i c) * (∑ e : ι, M e e) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
      _ = (L * M * Lᵀ) i i * M.trace := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply,
            Finset.sum_mul]; rw [Finset.sum_comm]
  have h2 : (∑ a : ι, ∑ c : ι, ∑ d : ι, L i a * M a c * L i d * M c d) =
      (L * M * M * Lᵀ) i i := by
    calc (∑ a : ι, ∑ c : ι, ∑ d : ι, L i a * M a c * L i d * M c d)
        = ∑ a : ι, ∑ d : ι, ∑ c : ι, L i a * M a c * M c d * L i d := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ d : ι, ∑ c : ι, ∑ a : ι, L i a * M a c * M c d * L i d := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
      _ = (L * M * M * Lᵀ) i i := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have h3 : (∑ a : ι, ∑ c : ι, ∑ d : ι, L i a * M a c * L i d * M d c) =
      (L * M * M * Lᵀ) i i := by
    rw [← h2]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ by rw [hM.apply d c]
  rw [h1, h2, h3]; ring

private lemma hopp_wickFour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M : Matrix ι ι ℝ) (i a : ι) :
    ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ f : ι, L i a * M b c * L i d * M a f * wickFour b c d f =
    ∑ f : ι, ∑ d : ι, ∑ b : ι, ∑ c : ι, L i a * M a f * L i d * M b c * wickFour f d b c := by
  have hs : (∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ f : ι,
      L i a * M b c * L i d * M a f * wickFour b c d f) =
      ∑ f : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        L i a * M b c * L i d * M a f * wickFour b c d f := by
    calc _ = ∑ b : ι, ∑ c : ι, ∑ f : ι, ∑ d : ι,
          L i a * M b c * L i d * M a f * wickFour b c d f :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ b : ι, ∑ f : ι, ∑ c : ι, ∑ d : ι,
          L i a * M b c * L i d * M a f * wickFour b c d f :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hs]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  calc (∑ b : ι, ∑ c : ι, ∑ d : ι, L i a * M b c * L i d * M a f * wickFour b c d f)
      = ∑ b : ι, ∑ d : ι, ∑ c : ι, L i a * M b c * L i d * M a f * wickFour b c d f :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ d : ι, ∑ b : ι, ∑ c : ι, L i a * M b c * L i d * M a f * wickFour b c d f :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by rw [wickFour_perm b c d f]; ring

/-- Exact coordinate variance of the second-order term `Y(v) = ⟨v, M v⟩ (L v)` for symmetric `H`,
with `M = Lᵀ H L`:
`Var[Y_i(v)] = (L Lᵀ)_{ii} (tr(M)^2 + 2 tr(M^2)) + 4 (L M Lᵀ)_{ii} tr(M) + 8 (L M^2 Lᵀ)_{ii}`. -/
theorem variance_quadApproxSecondOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) (i : ι) :
    Var[fun v : EuclideanSpace ℝ ι ↦ quadApproxSecondOrder H L v i;
      stdGaussian (EuclideanSpace ℝ ι)] =
      (L * Lᵀ) i i * ((Lᵀ * H * L).trace ^ 2 + 2 * ((Lᵀ * H * L) * (Lᵀ * H * L)).trace) +
      4 * (L * (Lᵀ * H * L) * Lᵀ) i i * (Lᵀ * H * L).trace +
      8 * (L * (Lᵀ * H * L) * (Lᵀ * H * L) * Lᵀ) i i := by
  set M : Matrix ι ι ℝ := Lᵀ * H * L
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, ← Matrix.mul_assoc]
  rw [variance_eq_integral (memLp_quadApproxSecondOrder_coord H L i).aemeasurable,
    integral_quadApproxSecondOrder_coord]; simp only [sub_zero]
  have hexp : (fun v : EuclideanSpace ℝ ι ↦ (quadApproxSecondOrder H L v i) ^ 2) =
      fun v ↦ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
        (L i a * M b c * L i d * M e f) * (v a * v b * v c * v d * v e * v f) := by
    ext v; rw [quadApproxSecondOrder_coord, sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
        Finset.sum_congr rfl fun f _ ↦ by ring
  have hint : ∀ a b c d e f : ι, Integrable (fun v : EuclideanSpace ℝ ι ↦
      (L i a * M b c * L i d * M e f) * (v a * v b * v c * v d * v e * v f))
      (stdGaussian (EuclideanSpace ℝ ι)) := fun a b c d e f ↦
    (by simpa [Fin.prod_univ_six, mul_assoc] using
      integrable_coord_prod_stdGaussian (Finset.univ : Finset (Fin 6)) ![a, b, c, d, e, f] :
      Integrable (fun v ↦ v a * v b * v c * v d * v e * v f)
        (stdGaussian (EuclideanSpace ℝ ι))).const_mul _
  rw [hexp, integral_sum_six _ _ hint]
  have h6 : ∀ a b c d e f : ι, ∫ v,
      (L i a * M b c * L i d * M e f) * (v a * v b * v c * v d * v e * v f)
      ∂stdGaussian (EuclideanSpace ℝ ι) =
      L i a * M b c * L i d * M e f *
        ((if a = b then (1 : ℝ) else 0) * wickFour c d e f +
         (if a = c then 1 else 0) * wickFour b d e f +
         (if a = d then 1 else 0) * wickFour b c e f +
         (if a = e then 1 else 0) * wickFour b c d f +
         (if a = f then 1 else 0) * wickFour b c d e) := fun a b c d e f ↦ by
    rw [integral_const_mul, integral_coord_six_stdGaussian]; rfl
  simp_rw [h6, mul_add, Finset.sum_add_distrib, mul_boole_ite]
  simp only [sum_if_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hc : (∑ a : ι, ∑ b : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
      L i a * M b a * L i d * M e f * wickFour b d e f) =
      ∑ a : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
        L i a * M a c * L i d * M e f * wickFour c d e f :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by rw [hM.apply b a]
  have he : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ f : ι,
      L i a * M b c * L i d * M a f * wickFour b c d f) =
      ∑ a : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
        L i a * M a c * L i d * M e f * wickFour c d e f :=
    Finset.sum_congr rfl fun a _ ↦ hopp_wickFour L M i a
  have hf : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι,
      L i a * M b c * L i d * M e a * wickFour b c d e) =
      ∑ a : ι, ∑ c : ι, ∑ d : ι, ∑ e : ι, ∑ f : ι,
        L i a * M a c * L i d * M e f * wickFour c d e f := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← hopp_wickFour L M i a]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ by rw [hM.apply e a]
  rw [hc, he, hf, sum_cross_wickFour L M hM i, sum_diag_wickFour L M hM i]; ring

/-- One-dimensional specialization of `variance_quadApproxSecondOrder_coord`: the 15-term Wick
expansion collapses to `15 L_{00}^2 (Lᵀ H L)_{00}^2`. -/
theorem variance_quadApproxSecondOrder_fin1 (H L : Matrix (Fin 1) (Fin 1) ℝ) :
    Var[fun v : EuclideanSpace ℝ (Fin 1) ↦ quadApproxSecondOrder H L v 0;
      stdGaussian (EuclideanSpace ℝ (Fin 1))] = 15 * (L 0 0) ^ 2 * ((Lᵀ * H * L) 0 0) ^ 2 := by
  have hH : H.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  rw [variance_quadApproxSecondOrder_coord hH L 0]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; ring

/-- Diagonal specialization of `variance_quadApproxSecondOrder_coord` for `L = diag(l)` and
`H = diag(h)`, expressed via `m k = l k ^ 2 * h k`. -/
theorem variance_quadApproxSecondOrder_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l h : ι → ℝ) (i : ι) :
    let m : ι → ℝ := fun k ↦ l k ^ 2 * h k
    Var[fun v : EuclideanSpace ℝ ι ↦
        quadApproxSecondOrder (Matrix.diagonal h) (Matrix.diagonal l) v i;
      stdGaussian (EuclideanSpace ℝ ι)] =
      l i ^ 2 * ((∑ k : ι, m k) ^ 2 + 2 * ∑ k : ι, m k ^ 2 +
        4 * m i * ∑ k : ι, m k + 8 * m i ^ 2) := by
  intro m
  rw [variance_quadApproxSecondOrder_coord (Matrix.isSymm_diagonal h) (Matrix.diagonal l) i,
    show (Matrix.diagonal l)ᵀ * Matrix.diagonal h * Matrix.diagonal l = Matrix.diagonal m from by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; dsimp only [m]; ring]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.trace, Matrix.diag_apply, sq]; ring

/-- Exact coordinate variance of `v ↦ c • X(v) + d • Y(v)` for symmetric `H`. -/
theorem variance_taylorQuadStep_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) (i : ι) :
    Var[fun v : EuclideanSpace ℝ ι ↦ taylorQuadStep c d H L v i;
      stdGaussian (EuclideanSpace ℝ ι)] =
      c ^ 2 * (L * Lᵀ) i i +
      2 * c * d * ((L * Lᵀ) i i * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ) i i) +
      d ^ 2 * ((L * Lᵀ) i i *
          ((Lᵀ * H * L).trace ^ 2 + 2 * ((Lᵀ * H * L) * (Lᵀ * H * L)).trace) +
        4 * (L * (Lᵀ * H * L) * Lᵀ) i i * (Lᵀ * H * L).trace +
        8 * (L * (Lᵀ * H * L) * (Lᵀ * H * L) * Lᵀ) i i) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ taylorQuadStep c d H L v i) =
      (fun v ↦ c * quadApproxFirstOrder L v i) + (fun v ↦ d * quadApproxSecondOrder H L v i) from
      funext fun v ↦ by simp only [taylorQuadStep_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Pi.add_apply],
    variance_add ((memLp_quadApproxFirstOrder_coord L i).const_mul c)
      ((memLp_quadApproxSecondOrder_coord H L i).const_mul d), variance_const_mul,
    variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
    variance_quadApproxFirstOrder_coord, covariance_quadApproxFirstOrder_secondOrder_coord hH,
    variance_quadApproxSecondOrder_coord hH]; ring

/-- Exact summed variance across all coordinates of `taylorQuadStep c d H L` under `stdGaussian`
for symmetric `H`. -/
theorem sum_variance_taylorQuadStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c d : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    totalGradError (stdGaussian (EuclideanSpace ℝ ι)) (taylorQuadStep c d H L) =
      c ^ 2 * (L * Lᵀ).trace +
      2 * c * d * ((L * Lᵀ).trace * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ).trace) +
      d ^ 2 * ((L * Lᵀ).trace *
          ((Lᵀ * H * L).trace ^ 2 + 2 * ((Lᵀ * H * L) * (Lᵀ * H * L)).trace) +
        4 * (L * (Lᵀ * H * L) * Lᵀ).trace * (Lᵀ * H * L).trace +
        8 * (L * (Lᵀ * H * L) * (Lᵀ * H * L) * Lᵀ).trace) := by
  simp only [totalGradError_apply]; simp_rw [variance_taylorQuadStep_coord c d hH L]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace,
    Matrix.diag_apply]

/-- Exact Taylor specialization (`c = fBar`, `d = 1 / 2`, `H = -A` for symmetric `A`) exhibiting
the negative covariance cross-term `-fBar * (tr(L Lᵀ) tr(Lᵀ A L) + 2 tr(L (Lᵀ A L) Lᵀ))`. -/
theorem sum_variance_taylorQuadStep_exactTaylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fBar : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (L : Matrix ι ι ℝ) :
    totalGradError (stdGaussian (EuclideanSpace ℝ ι)) (taylorQuadStep fBar (1 / 2) (-A) L) =
      fBar ^ 2 * (L * Lᵀ).trace -
      fBar * ((L * Lᵀ).trace * (Lᵀ * A * L).trace + 2 * (L * (Lᵀ * A * L) * Lᵀ).trace) +
      (1 / 4 : ℝ) * ((L * Lᵀ).trace *
          ((Lᵀ * A * L).trace ^ 2 + 2 * ((Lᵀ * A * L) * (Lᵀ * A * L)).trace) +
        4 * (L * (Lᵀ * A * L) * Lᵀ).trace * (Lᵀ * A * L).trace +
        8 * (L * (Lᵀ * A * L) * (Lᵀ * A * L) * Lᵀ).trace) := by
  rw [sum_variance_taylorQuadStep fBar (1 / 2) hA.neg L,
    show Lᵀ * (-A) * L = -(Lᵀ * A * L) by simp]
  simp only [Matrix.trace_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; ring

end QuadraticStepMoments

end

end Papers.arxiv_2405_01731
