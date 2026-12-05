module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jon Henshaw, Aviv Gibali, and Thomas Humphries,
"Plug-and-play superiorization", arXiv:2410.23401 (v2), https://arxiv.org/abs/2410.23401.
Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Computed Tomography Forward Model, SIRT, and Block-Iterative SART

Formalizes the computed tomography (CT) physical measurement model, discretized algebraic
reconstruction equations, Simultaneous Iterative Reconstruction Technique (SIRT), and
Block-Iterative Simultaneous Algebraic Reconstruction Technique (BI-SART) from Sections 2.3, 2.4,
and 3.1 of Jon Henshaw, Aviv Gibali, and Thomas Humphries, *Plug-and-play superiorization*
(`arXiv:2410.23401v2`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2410_23401`:

- **Beer–Lambert attenuation law and low-dose Poisson SNR** (Section 2.3):
  `xrayLineAttenuation`, `intervalIntegrable_ray`, `beerLambertIntensity`,
  `beerLambertIntensity_pos`, `beerLambert_log_iff`, `beerLambert_xrayLineAttenuation_log_iff`,
  `poissonRaySNR`, `poissonRaySNR_eq_sqrt`, `beerLambert_snr_lt_of_lt`.
- **Discretized CT system, row hyperplanes, and residual proximity** (Sections 2.3 and 3.1):
  `rowHyperplane`, `convex_rowHyperplane`, `isClosed_rowHyperplane`,
  `iInter_rowHyperplane_eq_linearSolSet`, `residualProximity`, `residualProximity_nonneg`,
  `residualProximity_eq_zero_iff`, `exists_lipschitzWith_residualProximity`,
  `uniformContinuous_residualProximity`.
- **Diagonal scaling, SIRT, Schur bounds, and least-squares convergence** (Section 2.4):
  `HasPosRowColSums`, `colAbsSum`, `rowAbsSum`, `sirtColDiag`, `sirtRowDiag`,
  `weightedLeastSquaresObj`, `diagWeightedDist`, `diagScaleEquiv`,
  `exists_equiv_bounds_diagWeightedDist`, `sirtStep`, `sirtStep_ofLp_eq_mulVec`,
  `sirt_schur_quad_le`, `diagWeightedDist_sirtStep_le`, `exists_weightedLeastSquares_minimizer`,
  `sirtStep_eq_self_iff_weightedLeastSquares_minimizer`,
  `toEuclideanLin_eq_of_weightedLeastSquares_minimizer`, `tendsto_sirtStep_weightedLeastSquares`.
- **Nonnegative orthant projection, BI-SART, discrepancy witnesses, and global-weight BI-SART**
  (Section 2.4): `nonnegOrthantProj`, `firmlyNonexpansive_nonnegOrthantProj`,
  `diagWeightedDist_nonnegOrthantProj_le`, `biSartBlock`, `biSartUniform`,
  `exists_sirtStep_not_euclidean_nonexpansive`, `biSartCounterexampleMatrix`,
  `biSartCounterexampleSubsets`, `biSart_counterexample_not_nonexpansive`,
  `biSart_counterexample_norm_tendsto_atTop`, `biSart_counterexample_no_uniform_eps_output`,
  `globalBiSartBlock`, `globalBiSartUniform`, `diagWeightedDist_globalBiSartUniform_le`,
  `tendsto_globalBiSartUniform_consistent`.

## Source correspondence

- `arXiv:2410.23401v2`, Section 2.3 (Eqs. (8)–(9)): Beer–Lambert law, low-dose Poisson SNR, and
  row-hyperplane feasibility formulation of $Ax = b$.
- `arXiv:2410.23401v2`, Section 2.4 (Eqs. (10)–(14)): SIRT, diagonal matrices $D, M$, Censor–Elfving
  weighted least-squares convergence, nonnegative orthant projection, and ordered-subset BI-SART.
- `arXiv:2410.23401v2`, Section 3.1 (Eq. (16)): residual proximity
  $\mathrm{Pr}_T(x) = \|Ax - b\|_2$.

## Formalization notes

Section 2.4 (`arXiv:2410.23401v2`, lines 435–439) contains two statement discrepancies:
1. SIRT is non-expansive in the $D^{-1}$-weighted norm (`diagWeightedDist_sirtStep_le`), not the
   unweighted Euclidean norm (`exists_sirtStep_not_euclidean_nonexpansive`).
2. In multi-subset BI-SART (Eqs. (12)–(13)), each block $\mathbf{B}_w$ is non-expansive in its own
   subset norm $D_{s(w)}^{-1}$; composing blocks across distinct weighted norms with
   $\omega \in (0, 2)$ need not preserve non-expansiveness in any norm-equivalent metric, bounded
   convergence, or uniform $\varepsilon$-outputs even on a consistent nonnegative system
   (`biSart_counterexample_not_nonexpansive`, `biSart_counterexample_norm_tendsto_atTop`,
   `biSart_counterexample_no_uniform_eps_output`). Using the shared global column-sum matrix $D$
   restores $D^{-1}$-weighted non-expansiveness and convergence on consistent nonnegative systems
   (`diagWeightedDist_globalBiSartUniform_le`, `tendsto_globalBiSartUniform_consistent`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2410_23401

/-! ## Section 2.3: Beer–Lambert Law and Low-Dose Signal-to-Noise Scaling -/

section BeerLambert

/-- Every continuous attenuation map `μ` is `IntervalIntegrable` along any Euclidean ray. -/
theorem intervalIntegrable_ray {d : ℕ} (μ : C(EuclideanSpace ℝ (Fin d), ℝ))
    (p v : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ μ (p + t • v)) volume 0 L :=
  (μ.continuous.comp (continuous_const.add
    (continuous_id.smul continuous_const))).intervalIntegrable 0 L
/-- Line integral of a continuous attenuation map `μ` along `t ↦ p + t • v` on `[0, L]`. -/
noncomputable def xrayLineAttenuation {d : ℕ} (μ : C(EuclideanSpace ℝ (Fin d), ℝ))
    (p v : EuclideanSpace ℝ (Fin d)) (L : ℝ) : ℝ := ∫ t in (0 : ℝ)..L, μ (p + t • v)
theorem xrayLineAttenuation_def {d : ℕ} (μ : C(EuclideanSpace ℝ (Fin d), ℝ))
    (p v : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    xrayLineAttenuation μ p v L = ∫ t in (0 : ℝ)..L, μ (p + t • v) := rfl
@[simp] theorem xrayLineAttenuation_zero {d : ℕ} (μ : C(EuclideanSpace ℝ (Fin d), ℝ))
    (p v : EuclideanSpace ℝ (Fin d)) : xrayLineAttenuation μ p v 0 = 0 := by
  simp [xrayLineAttenuation]
/-- Idealized Beer–Lambert transmitted intensity `I₀ * exp (-opticalDepth)`. -/
noncomputable def beerLambertIntensity (I₀ opticalDepth : ℝ) : ℝ := I₀ * Real.exp (-opticalDepth)
theorem beerLambertIntensity_def (I₀ opticalDepth : ℝ) :
    beerLambertIntensity I₀ opticalDepth = I₀ * Real.exp (-opticalDepth) := rfl
@[simp] theorem beerLambertIntensity_apply (I₀ opticalDepth : ℝ) :
    beerLambertIntensity I₀ opticalDepth = I₀ * Real.exp (-opticalDepth) := rfl
/-- For `0 < I₀`, the Beer–Lambert transmitted intensity is strictly positive. -/
theorem beerLambertIntensity_pos {I₀ : ℝ} (hI₀ : 0 < I₀) (opticalDepth : ℝ) :
    0 < beerLambertIntensity I₀ opticalDepth := mul_pos hI₀ (Real.exp_pos _)
/-- Logarithmic inversion equivalence of the Beer–Lambert law (`0 < I₀`, `0 < IHat`). -/
theorem beerLambert_log_iff {I₀ IHat : ℝ} (hI₀ : 0 < I₀) (hIHat : 0 < IHat) (opticalDepth : ℝ) :
    IHat = beerLambertIntensity I₀ opticalDepth ↔ Real.log (I₀ / IHat) = opticalDepth := by
  rw [beerLambertIntensity_apply]
  refine ⟨by rintro rfl; rw [div_mul_eq_div_div, div_self hI₀.ne', one_div, ← Real.exp_neg,
      neg_neg, Real.log_exp], fun hlog ↦ ?_⟩
  rw [Real.exp_neg, show Real.exp opticalDepth = I₀ / IHat by
    rw [← hlog, Real.exp_log (div_pos hI₀ hIHat)], inv_div]
  exact (mul_div_cancel₀ IHat hI₀.ne').symm
/-- Beer–Lambert logarithmic equivalence specialized to `xrayLineAttenuation μ p v L`. -/
theorem beerLambert_xrayLineAttenuation_log_iff {d : ℕ} (μ : C(EuclideanSpace ℝ (Fin d), ℝ))
    (p v : EuclideanSpace ℝ (Fin d)) (L : ℝ) {I₀ IHat : ℝ} (hI₀ : 0 < I₀) (hIHat : 0 < IHat) :
    IHat = beerLambertIntensity I₀ (xrayLineAttenuation μ p v L) ↔
      Real.log (I₀ / IHat) = xrayLineAttenuation μ p v L := beerLambert_log_iff hI₀ hIHat _
/-- Poisson signal-to-noise ratio `IHat / √IHat` of a ray measurement with mean count `IHat`. -/
noncomputable def poissonRaySNR (IHat : ℝ) : ℝ := IHat / Real.sqrt IHat
theorem poissonRaySNR_def (IHat : ℝ) : poissonRaySNR IHat = IHat / Real.sqrt IHat := rfl
/-- For `0 < IHat`, the Poisson ray signal-to-noise ratio equals `√IHat`. -/
theorem poissonRaySNR_eq_sqrt {IHat : ℝ} (hIHat : 0 < IHat) :
    poissonRaySNR IHat = Real.sqrt IHat := by
  rw [poissonRaySNR_def, div_eq_iff (Real.sqrt_pos.mpr hIHat).ne', Real.mul_self_sqrt hIHat.le]
/-- Reducing beam intensity from `I₂` to `I₁` (`0 < I₁ < I₂`) strictly reduces ray Poisson SNR. -/
theorem beerLambert_snr_lt_of_lt {I₁ I₂ : ℝ} (hI₁ : 0 < I₁) (hI₁₂ : I₁ < I₂) (τ : ℝ) :
    poissonRaySNR (beerLambertIntensity I₁ τ) < poissonRaySNR (beerLambertIntensity I₂ τ) := by
  rw [poissonRaySNR_eq_sqrt (beerLambertIntensity_pos hI₁ τ),
    poissonRaySNR_eq_sqrt (beerLambertIntensity_pos (hI₁.trans hI₁₂) τ)]
  exact Real.sqrt_lt_sqrt (beerLambertIntensity_pos hI₁ τ).le
    (mul_lt_mul_of_pos_right hI₁₂ (Real.exp_pos _))
end BeerLambert

/-! ## Sections 2.3 & 3.1: Discretized CT System, Row Hyperplanes, and Residual Proximity -/

section LinearSystemAndProximity

/-- The `i`-th row hyperplane `{x | ∑ j, A i j * x j = b i}` of `A x = b`. -/
def rowHyperplane {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (b : EuclideanSpace ℝ (Fin I))
    (i : Fin I) : Set (EuclideanSpace ℝ (Fin J)) := {x | ∑ j : Fin J, A i j * x j = b i}
theorem rowHyperplane_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (b : EuclideanSpace ℝ (Fin I))
    (i : Fin I) :
    rowHyperplane A b i = {x : EuclideanSpace ℝ (Fin J) | ∑ j : Fin J, A i j * x j = b i} := rfl
@[simp, grind =] theorem mem_rowHyperplane_iff {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    {b : EuclideanSpace ℝ (Fin I)} {i : Fin I} {x : EuclideanSpace ℝ (Fin J)} :
    x ∈ rowHyperplane A b i ↔ ∑ j : Fin J, A i j * x j = b i := Iff.rfl

/-- Each row hyperplane `rowHyperplane A b i` is convex in `EuclideanSpace ℝ (Fin J)`. -/
theorem convex_rowHyperplane {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (i : Fin I) : Convex ℝ (rowHyperplane A b i) := by
  intro x hx y hy u v _ _ huv; rw [mem_rowHyperplane_iff] at hx hy ⊢
  calc ∑ j : Fin J, A i j * (u • x + v • y) j
      = u * (∑ j : Fin J, A i j * x j) + v * (∑ j : Fin J, A i j * y j) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = b i := by rw [hx, hy, ← add_mul, huv, one_mul]

/-- Each row hyperplane `rowHyperplane A b i` is closed in `EuclideanSpace ℝ (Fin J)`. -/
theorem isClosed_rowHyperplane {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (i : Fin I) : IsClosed (rowHyperplane A b i) := by
  have hproj (j : Fin J) : Continuous (fun x : EuclideanSpace ℝ (Fin J) ↦ x j) :=
    (EuclideanSpace.proj j).continuous
  exact isClosed_eq (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin J) ↦
    ∑ j : Fin J, A i j * x j) continuous_const

private lemma toEuclideanLin_apply_coord {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (i : Fin I) :
    Matrix.toEuclideanLin A x i = ∑ j : Fin J, A i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The intersection `⋂ i, rowHyperplane A b i` equals `{x | Matrix.toEuclideanLin A x = b}`. -/
theorem iInter_rowHyperplane_eq_linearSolSet {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) :
    (⋂ i : Fin I, rowHyperplane A b i) = {x | Matrix.toEuclideanLin A x = b} := by
  ext x; simp only [Set.mem_iInter, mem_rowHyperplane_iff, Set.mem_ofPred_eq, PiLp.ext_iff,
    toEuclideanLin_apply_coord]

/-- Euclidean 2-norm residual proximity function `‖Matrix.toEuclideanLin A x - b‖`. -/
noncomputable def residualProximity {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ‖Matrix.toEuclideanLin A x - b‖
theorem residualProximity_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    residualProximity A b x = ‖Matrix.toEuclideanLin A x - b‖ := rfl
@[simp] theorem residualProximity_apply {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    residualProximity A b x = ‖Matrix.toEuclideanLin A x - b‖ := rfl
/-- `residualProximity A b x` is nonnegative. -/
theorem residualProximity_nonneg {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    0 ≤ residualProximity A b x := norm_nonneg _
/-- `residualProximity A b x = 0` holds if and only if `Matrix.toEuclideanLin A x = b`. -/
@[grind =] theorem residualProximity_eq_zero_iff {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    {b : EuclideanSpace ℝ (Fin I)} {x : EuclideanSpace ℝ (Fin J)} :
    residualProximity A b x = 0 ↔ Matrix.toEuclideanLin A x = b := by
  rw [residualProximity_def, norm_eq_zero, sub_eq_zero]

/-- `residualProximity A b` is globally Lipschitz on `EuclideanSpace ℝ (Fin J)`. -/
theorem exists_lipschitzWith_residualProximity {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) : ∃ K : ℝ≥0, LipschitzWith K (residualProximity A b) := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  refine ⟨‖L‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  calc dist (residualProximity A b x) (residualProximity A b y)
      ≤ ‖(L x - b) - (L y - b)‖ := abs_norm_sub_norm_le _ _
    _ = ‖L (x - y)‖ := by rw [sub_sub_sub_cancel_right, ← map_sub]
    _ ≤ (‖L‖₊ : ℝ) * dist x y := by rw [coe_nnNorm, dist_eq_norm]; exact L.le_opNorm _

/-- `residualProximity A b` is uniformly continuous on `EuclideanSpace ℝ (Fin J)`. -/
theorem uniformContinuous_residualProximity {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) : UniformContinuous (residualProximity A b) :=
  (exists_lipschitzWith_residualProximity A b).choose_spec.uniformContinuous
end LinearSystemAndProximity

/-! ## Section 2.4: SIRT, Weighted Euclidean Geometry, and Least-Squares Convergence -/

section SIRT

/-- Standing positivity condition: every row and column of `A` has strictly positive `ℓ¹` sum. -/
def HasPosRowColSums {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) : Prop :=
  (∀ i : Fin I, 0 < ∑ j : Fin J, |A i j|) ∧ (∀ j : Fin J, 0 < ∑ i : Fin I, |A i j|)

theorem hasPosRowColSums_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) :
    HasPosRowColSums A =
      ((∀ i : Fin I, 0 < ∑ j : Fin J, |A i j|) ∧ (∀ j : Fin J, 0 < ∑ i : Fin I, |A i j|)) := rfl
@[simp, grind =] theorem hasPosRowColSums_iff {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ} :
    HasPosRowColSums A ↔
      (∀ i : Fin I, 0 < ∑ j : Fin J, |A i j|) ∧ (∀ j : Fin J, 0 < ∑ i : Fin I, |A i j|) := Iff.rfl

/-- Absolute `ℓ¹` sum `∑ i, |A i j|` of column `j` of `A`. -/
noncomputable def colAbsSum {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (j : Fin J) : ℝ :=
  ∑ i : Fin I, |A i j|
theorem colAbsSum_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (j : Fin J) :
    colAbsSum A j = ∑ i : Fin I, |A i j| := rfl
/-- Absolute `ℓ¹` sum `∑ j, |A i j|` of row `i` of `A`. -/
noncomputable def rowAbsSum {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (i : Fin I) : ℝ :=
  ∑ j : Fin J, |A i j|
theorem rowAbsSum_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (i : Fin I) :
    rowAbsSum A i = ∑ j : Fin J, |A i j| := rfl
private lemma HasPosRowColSums.rowAbsSum_pos {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (i : Fin I) : 0 < rowAbsSum A i := hA.1 i
private lemma HasPosRowColSums.colAbsSum_pos {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (j : Fin J) : 0 < colAbsSum A j := hA.2 j

/-- Diagonal column-scaling matrix `D = diag((colAbsSum A j)⁻¹)` in SIRT. -/
noncomputable def sirtColDiag {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.diagonal (fun j ↦ (colAbsSum A j)⁻¹)
theorem sirtColDiag_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) :
    sirtColDiag A = Matrix.diagonal (fun j ↦ (colAbsSum A j)⁻¹) := rfl
/-- Diagonal row-scaling matrix `M = diag((rowAbsSum A i)⁻¹)` in SIRT. -/
noncomputable def sirtRowDiag {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) : Matrix (Fin I) (Fin I) ℝ :=
  Matrix.diagonal (fun i ↦ (rowAbsSum A i)⁻¹)
theorem sirtRowDiag_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) :
    sirtRowDiag A = Matrix.diagonal (fun i ↦ (rowAbsSum A i)⁻¹) := rfl

/-- `M`-weighted least-squares objective
`(1 / 2) * ∑ i, (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i) ^ 2`. -/
noncomputable def weightedLeastSquaresObj {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin I, (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i) ^ 2
theorem weightedLeastSquaresObj_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    weightedLeastSquaresObj A b x =
      (1 / 2 : ℝ) * ∑ i : Fin I, (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i) ^ 2 := rfl
/-- Under `HasPosRowColSums A`, `weightedLeastSquaresObj A b x` is nonnegative. -/
theorem weightedLeastSquaresObj_nonneg {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    0 ≤ weightedLeastSquaresObj A b x :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr (hA.1 i).le) (sq_nonneg _)

/-- Diagonal-weighted Euclidean distance `√(∑ j, w j * (x j - y j) ^ 2)`. -/
noncomputable def diagWeightedDist {J : ℕ} (w : Fin J → ℝ)
    (x y : EuclideanSpace ℝ (Fin J)) : ℝ := Real.sqrt (∑ j : Fin J, w j * (x j - y j) ^ 2)
theorem diagWeightedDist_def {J : ℕ} (w : Fin J → ℝ) (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist w x y = Real.sqrt (∑ j : Fin J, w j * (x j - y j) ^ 2) := rfl

/-- Coordinatewise `√w`-rescaling linear equivalence mapping `diagWeightedDist w` isometrically onto
the Euclidean metric on `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def diagScaleEquiv {J : ℕ} (w : Fin J → ℝ) (hw : ∀ j, 0 < w j) :
    EuclideanSpace ℝ (Fin J) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin J) where
  toFun x := WithLp.toLp 2 (fun j ↦ Real.sqrt (w j) * x j)
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp [mul_left_comm]
  invFun z := WithLp.toLp 2 (fun j ↦ (Real.sqrt (w j))⁻¹ * z j)
  left_inv _ := by ext j; simp [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne']
  right_inv _ := by ext j; simp [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne']
@[simp, grind =] theorem diagScaleEquiv_apply {J : ℕ} (w : Fin J → ℝ) (hw : ∀ j, 0 < w j)
    (x : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    diagScaleEquiv w hw x j = Real.sqrt (w j) * x j := rfl
@[simp, grind =] theorem diagScaleEquiv_symm_apply {J : ℕ} (w : Fin J → ℝ) (hw : ∀ j, 0 < w j)
    (z : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    (diagScaleEquiv w hw).symm z j = (Real.sqrt (w j))⁻¹ * z j := rfl

/-- Isometric representation of `diagWeightedDist w x y` via `diagScaleEquiv w hw`. -/
theorem diagWeightedDist_eq_norm_diagScaleEquiv {J : ℕ} {w : Fin J → ℝ} (hw : ∀ j, 0 < w j)
    (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist w x y = ‖diagScaleEquiv w hw x - diagScaleEquiv w hw y‖ := by
  rw [diagWeightedDist_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PiLp.sub_apply, diagScaleEquiv_apply, diagScaleEquiv_apply, ← mul_sub, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hw j).le]
@[simp, grind =] theorem diagWeightedDist_self {J : ℕ} (w : Fin J → ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : diagWeightedDist w x x = 0 := by simp [diagWeightedDist]
/-- Symmetry of `diagWeightedDist w`. -/
theorem diagWeightedDist_comm {J : ℕ} (w : Fin J → ℝ) (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist w x y = diagWeightedDist w y x := by
  rw [diagWeightedDist_def, diagWeightedDist_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Triangle inequality for `diagWeightedDist w` when `∀ j, 0 < w j`. -/
theorem diagWeightedDist_triangle {J : ℕ} {w : Fin J → ℝ} (hw : ∀ j, 0 < w j)
    (x y z : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist w x z ≤ diagWeightedDist w x y + diagWeightedDist w y z := by
  simp only [diagWeightedDist_eq_norm_diagScaleEquiv hw]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Two-sided equivalence bounds between `diagWeightedDist w` and Euclidean distance. -/
theorem exists_equiv_bounds_diagWeightedDist {J : ℕ} {w : Fin J → ℝ} (hw : ∀ j, 0 < w j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin J),
      c₁ * ‖x - y‖ ≤ diagWeightedDist w x y ∧ diagWeightedDist w x y ≤ c₂ * ‖x - y‖ := by
  cases J with
  | zero => exact ⟨1, 1, zero_lt_one, zero_lt_one, fun x y ↦ by rw [Subsingleton.elim x y]; simp⟩
  | succ n =>
    have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
    let m := Finset.univ.inf' hne w; let M := Finset.univ.sup' hne w
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hw j
    have hM : 0 < M := lt_of_lt_of_le (hw 0) (Finset.le_sup' w (Finset.mem_univ 0))
    refine ⟨Real.sqrt m, Real.sqrt M, Real.sqrt_pos.mpr hm, Real.sqrt_pos.mpr hM, fun x y ↦ ?_⟩
    have hnorm : ‖x - y‖ = Real.sqrt (∑ j : Fin (n + 1), (x j - y j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm, diagWeightedDist_def, ← Real.sqrt_mul hm.le, ← Real.sqrt_mul hM.le,
      Finset.mul_sum, Finset.mul_sum]
    exact ⟨Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le w hj) (sq_nonneg _),
      Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' w hj) (sq_nonneg _)⟩

/-- One step `x - ω D Aᵀ M (A x - b)` of SIRT on `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def sirtStep {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (ω : ℝ) (x : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  x - ω • Matrix.toEuclideanLin (sirtColDiag A * A.transpose * sirtRowDiag A)
    (Matrix.toEuclideanLin A x - b)

theorem sirtStep_def {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ) (b : EuclideanSpace ℝ (Fin I))
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin J)) :
    sirtStep A b ω x = x - ω • Matrix.toEuclideanLin (sirtColDiag A * A.transpose * sirtRowDiag A)
      (Matrix.toEuclideanLin A x - b) := rfl

/-- Matrix–vector `mulVec` representation of `(sirtStep A b ω x).ofLp`. -/
theorem sirtStep_ofLp_eq_mulVec {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (ω : ℝ) (x : EuclideanSpace ℝ (Fin J)) :
    (sirtStep A b ω x).ofLp =
      x.ofLp - ω • ((sirtColDiag A * Aᵀ * sirtRowDiag A) *ᵥ (A *ᵥ x.ofLp - b.ofLp)) := rfl

/-- Coordinatewise evaluation formula for `sirtStep A b ω x j`. -/
theorem sirtStep_apply {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (ω : ℝ) (x : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    sirtStep A b ω x j =
      x j - ω * (colAbsSum A j)⁻¹ *
        ∑ i : Fin I, A i j * ((rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i)) := by
  have h := congr_fun (sirtStep_ofLp_eq_mulVec A b ω x) j; change sirtStep A b ω x j = _ at h
  rw [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, sirtColDiag_def, Matrix.mulVec_diagonal, ← mul_assoc]; congr 2
  have hrow : ∀ i : Fin I, (sirtRowDiag A *ᵥ (A *ᵥ x.ofLp - b.ofLp)) i =
      (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i) := fun i ↦ by
    rw [sirtRowDiag_def, Matrix.mulVec_diagonal, Pi.sub_apply, toEuclideanLin_apply_coord]; rfl
  change ∑ i : Fin I, Aᵀ j i * (sirtRowDiag A *ᵥ (A *ᵥ x.ofLp - b.ofLp)) i = _
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, hrow i]

/-! ### Normalized Block Matrix, Schur Quadratic Bounds, and Fejér Convergence Helpers -/

private noncomputable def normBlockMat {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    (r : Fin m → ℝ) (c : Fin J → ℝ) : Matrix (Fin m) (Fin J) ℝ :=
  Matrix.of fun k j ↦ (Real.sqrt (r k))⁻¹ * G k j * (Real.sqrt (c j))⁻¹

private noncomputable def invSqrtScaleVec {m : ℕ} (r : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ (Real.sqrt (r k))⁻¹ * y k)

private lemma normBlockMat_diagScaleEquiv_apply {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    (r : Fin m → ℝ) {c : Fin J → ℝ} (hc : ∀ j, 0 < c j)
    (x : EuclideanSpace ℝ (Fin J)) (k : Fin m) :
    Matrix.toEuclideanLin (normBlockMat G r c) (diagScaleEquiv c hc x) k =
      (Real.sqrt (r k))⁻¹ * Matrix.toEuclideanLin G x k := by
  rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hc j)).ne' (x j)
  calc normBlockMat G r c k j * diagScaleEquiv c hc x j
      = ((Real.sqrt (r k))⁻¹ * G k j) * ((Real.sqrt (c j))⁻¹ * (Real.sqrt (c j) * x j)) := by
          simp only [normBlockMat, Matrix.of_apply, diagScaleEquiv_apply]; ring
    _ = (Real.sqrt (r k))⁻¹ * (G k j * x j) := by rw [hcj]; ring

private lemma schur_weighted_quad_le {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k)
    (hr_le : ∀ k, ∑ j : Fin J, |G k j| ≤ r k) (hc_le : ∀ j, ∑ k : Fin m, |G k j| ≤ c j)
    (x : Fin J → ℝ) :
    ∑ k : Fin m, (r k)⁻¹ * (∑ j : Fin J, G k j * x j) ^ 2 ≤ ∑ j : Fin J, c j * (x j) ^ 2 := by
  have hrow : ∀ k : Fin m,
      (r k)⁻¹ * (∑ j : Fin J, G k j * x j) ^ 2 ≤ ∑ j : Fin J, |G k j| * (x j) ^ 2 := fun k ↦ by
    let u : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun j ↦ Real.sqrt |G k j|)
    let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun j ↦ Real.sqrt |G k j| * |x j|)
    have hinner : ⟪u, v⟫ = ∑ j : Fin J, |G k j| * |x j| := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Real.sqrt |G k j| * |x j|) * Real.sqrt |G k j| = _
      rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg _)]
    have hu_sq : ‖u‖ ^ 2 = ∑ j : Fin J, |G k j| := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin J, |G k j| * (x j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (Real.sqrt |G k j| * |x j|) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    have habs : |∑ j : Fin J, G k j * x j| ≤ ⟪u, v⟫ := by
      rw [hinner]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul]
    have hcs : (∑ j : Fin J, G k j * x j) ^ 2 ≤ r k * ∑ j : Fin J, |G k j| * (x j) ^ 2 := by
      calc (∑ j : Fin J, G k j * x j) ^ 2 = |∑ j : Fin J, G k j * x j| ^ 2 := (sq_abs _).symm
        _ ≤ ⟪u, v⟫ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ (‖u‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ ((abs_nonneg _).trans habs) (real_inner_le_norm u v) 2
        _ = (∑ j : Fin J, |G k j|) * ∑ j : Fin J, |G k j| * (x j) ^ 2 := by
            rw [mul_pow, hu_sq, hv_sq]
        _ ≤ r k * ∑ j : Fin J, |G k j| * (x j) ^ 2 := mul_le_mul_of_nonneg_right (hr_le k)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (hr k).le)).trans_eq
      (inv_mul_cancel_left₀ (hr k).ne' _)
  calc ∑ k : Fin m, (r k)⁻¹ * (∑ j : Fin J, G k j * x j) ^ 2
      ≤ ∑ k : Fin m, ∑ j : Fin J, |G k j| * (x j) ^ 2 := Finset.sum_le_sum fun k _ ↦ hrow k
    _ = ∑ j : Fin J, (∑ k : Fin m, |G k j|) * (x j) ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin J, c j * (x j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc_le j) (sq_nonneg _)

/-- Schur quadratic inequality for SIRT: under `HasPosRowColSums A`, the `M`-weighted squared
forward residual is bounded above by the `D⁻¹`-weighted squared norm. -/
theorem sirt_schur_quad_le {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (u : EuclideanSpace ℝ (Fin J)) :
    ∑ i : Fin I, (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A u i) ^ 2 ≤
      ∑ j : Fin J, colAbsSum A j * (u j) ^ 2 := by
  simpa only [toEuclideanLin_apply_coord] using schur_weighted_quad_le A (r := rowAbsSum A)
    (c := colAbsSum A) hA.rowAbsSum_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) u

private lemma norm_sq_toEuclideanLin_normBlockMat_le {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k) (hc : ∀ j, 0 < c j)
    (hr_le : ∀ k, ∑ j : Fin J, |G k j| ≤ r k) (hc_le : ∀ j, ∑ k : Fin m, |G k j| ≤ c j)
    (u : EuclideanSpace ℝ (Fin J)) :
    ‖Matrix.toEuclideanLin (normBlockMat G r c) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := schur_weighted_quad_le G hr hr_le hc_le (fun j ↦ (Real.sqrt (c j))⁻¹ * u j)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hL : ∑ k : Fin m, (Matrix.toEuclideanLin (normBlockMat G r c) u k) ^ 2 =
      ∑ k : Fin m, (r k)⁻¹ * (∑ j : Fin J, G k j * ((Real.sqrt (c j))⁻¹ * u j)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [toEuclideanLin_apply_coord, show ∑ j : Fin J, normBlockMat G r c k j * u j =
        (Real.sqrt (r k))⁻¹ * ∑ j : Fin J, G k j * ((Real.sqrt (c j))⁻¹ * u j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [normBlockMat, Matrix.of_apply]; ring,
        mul_pow, inv_pow, Real.sq_sqrt (hr k).le]
  have hR : ∑ j : Fin J, c j * ((Real.sqrt (c j))⁻¹ * u j) ^ 2 = ∑ j : Fin J, (u j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt (hc j).le, ← mul_assoc,
        mul_inv_cancel₀ (hc j).ne', one_mul]
  linarith

private lemma inner_toEuclideanLin_transpose_left {m J : ℕ} (B : Matrix (Fin m) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin J)) :
    ⟪Matrix.toEuclideanLin B.transpose v, u⟫ = ⟪v, Matrix.toEuclideanLin B u⟫ := by
  simp only [PiLp.inner_apply, toEuclideanLin_apply_coord, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_sq_sub_smul_bt_b_le {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k) (hc : ∀ j, 0 < c j)
    (hr_le : ∀ k, ∑ j : Fin J, |G k j| ≤ r k) (hc_le : ∀ j, ∑ k : Fin m, |G k j| ≤ c j)
    {ω : ℝ} (hω₀ : 0 ≤ ω) (u : EuclideanSpace ℝ (Fin J)) :
    ‖u - ω • Matrix.toEuclideanLin (normBlockMat G r c).transpose
        (Matrix.toEuclideanLin (normBlockMat G r c) u)‖ ^ 2 +
      ω * (2 - ω) * ‖Matrix.toEuclideanLin (normBlockMat G r c).transpose
        (Matrix.toEuclideanLin (normBlockMat G r c) u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let B := normBlockMat G r c
  let d := Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B u)
  change ‖u - ω • d‖ ^ 2 + ω * (2 - ω) * ‖d‖ ^ 2 ≤ ‖u‖ ^ 2
  have htr : B.transpose = normBlockMat G.transpose c r := by
    ext j k; simp only [Matrix.transpose_apply, B, normBlockMat, Matrix.of_apply]; ring
  have hd_le : ‖d‖ ^ 2 ≤ ‖Matrix.toEuclideanLin B u‖ ^ 2 := by
    change ‖Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B u)‖ ^ 2 ≤ _
    rw [htr]; exact norm_sq_toEuclideanLin_normBlockMat_le G.transpose hc hr hc_le hr_le _
  have hinner : ⟪u, d⟫ = ‖Matrix.toEuclideanLin B u‖ ^ 2 := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose_left, real_inner_self_eq_norm_sq]
  have hexp : ‖u - ω • d‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * ω * ‖Matrix.toEuclideanLin B u‖ ^ 2 + ω ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  nlinarith

private lemma diagScaleEquiv_weightedStep {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k) (hc : ∀ j, 0 < c j)
    (y : EuclideanSpace ℝ (Fin m)) (ω : ℝ)
    {T : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)}
    (hT : ∀ x j, T x j = x j - ω * (c j)⁻¹ *
      ∑ k : Fin m, G k j * ((r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k)))
    (x : EuclideanSpace ℝ (Fin J)) :
    diagScaleEquiv c hc (T x) =
      diagScaleEquiv c hc x - ω • Matrix.toEuclideanLin (normBlockMat G r c).transpose
        (Matrix.toEuclideanLin (normBlockMat G r c) (diagScaleEquiv c hc x) -
          invSqrtScaleVec r y) := by
  let e := diagScaleEquiv c hc; let B := normBlockMat G r c; let yTilde := invSqrtScaleVec r y
  change e (T x) = e x - ω • Matrix.toEuclideanLin B.transpose
    (Matrix.toEuclideanLin B (e x) - yTilde)
  ext j; change Real.sqrt (c j) * T x j =
    (e x) j - ω * Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x) - yTilde) j
  rw [hT, toEuclideanLin_apply_coord, mul_sub]
  change Real.sqrt (c j) * x j - Real.sqrt (c j) * _ = Real.sqrt (c j) * x j - _; congr 1
  have hcj : Real.sqrt (c j) * (c j)⁻¹ = (Real.sqrt (c j))⁻¹ := by
    rw [show (c j)⁻¹ = (Real.sqrt (c j))⁻¹ * (Real.sqrt (c j))⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt (hc j).le], ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hc j)).ne', one_mul]
  have hres : ∀ k : Fin m, (r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k) =
      (Real.sqrt (r k))⁻¹ * (Matrix.toEuclideanLin B (e x) - yTilde) k := fun k ↦ by
    rw [show (r k)⁻¹ = (Real.sqrt (r k))⁻¹ * (Real.sqrt (r k))⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt (hr k).le], mul_assoc, PiLp.sub_apply,
      normBlockMat_diagScaleEquiv_apply G r hc x k]
    change _ * (_ * (_ - _)) = _ * (_ - _ * _); rw [mul_sub]
  calc Real.sqrt (c j) * (ω * (c j)⁻¹ *
        ∑ k : Fin m, G k j * ((r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k)))
      = ω * ((Real.sqrt (c j) * (c j)⁻¹) *
          ∑ k : Fin m, G k j * ((r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k))) := by ring
    _ = ω * ((Real.sqrt (c j))⁻¹ * ∑ k : Fin m, G k j *
          ((Real.sqrt (r k))⁻¹ * (Matrix.toEuclideanLin B (e x) - yTilde) k)) := by
        rw [hcj]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hres k]
    _ = ω * ∑ k : Fin m, B.transpose j k * (Matrix.toEuclideanLin B (e x) - yTilde) k := by
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [B, normBlockMat, Matrix.transpose_apply, Matrix.of_apply]; ring

private lemma diagWeightedDist_weightedStep_le {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k) (hc : ∀ j, 0 < c j)
    (hr_le : ∀ k, ∑ j : Fin J, |G k j| ≤ r k) (hc_le : ∀ j, ∑ k : Fin m, |G k j| ≤ c j)
    (y : EuclideanSpace ℝ (Fin m)) {ω : ℝ} (hω : ω ∈ Set.Icc 0 2)
    {T : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)}
    (hT : ∀ x j, T x j = x j - ω * (c j)⁻¹ *
      ∑ k : Fin m, G k j * ((r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k)))
    (x₁ x₂ : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist c (T x₁) (T x₂) ≤ diagWeightedDist c x₁ x₂ := by
  let e := diagScaleEquiv c hc; let B := normBlockMat G r c; let yTilde := invSqrtScaleVec r y
  rw [diagWeightedDist_eq_norm_diagScaleEquiv hc, diagWeightedDist_eq_norm_diagScaleEquiv hc,
    diagScaleEquiv_weightedStep G hr hc y ω hT x₁, diagScaleEquiv_weightedStep G hr hc y ω hT x₂]
  have hdiff :
      (e x₁ - ω • Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x₁) - yTilde)) -
        (e x₂ - ω • Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x₂) - yTilde)) =
        (e x₁ - e x₂) - ω • Matrix.toEuclideanLin B.transpose
          (Matrix.toEuclideanLin B (e x₁ - e x₂)) := by
    rw [sub_sub_sub_comm, ← smul_sub, ← (Matrix.toEuclideanLin B.transpose).map_sub,
      sub_sub_sub_cancel_right, ← (Matrix.toEuclideanLin B).map_sub]
  change ‖(e x₁ - ω • Matrix.toEuclideanLin B.transpose
      (Matrix.toEuclideanLin B (e x₁) - yTilde)) -
    (e x₂ - ω • Matrix.toEuclideanLin B.transpose
      (Matrix.toEuclideanLin B (e x₂) - yTilde))‖ ≤ ‖e x₁ - e x₂‖
  rw [hdiff]
  have hsq := norm_sq_sub_smul_bt_b_le G hr hc hr_le hc_le hω.1 (e x₁ - e x₂)
  have hnn : 0 ≤ ω * (2 - ω) *
      ‖Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x₁ - e x₂))‖ ^ 2 :=
    mul_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma fejer_weightedStep_of_fixed {m J : ℕ} (G : Matrix (Fin m) (Fin J) ℝ)
    {r : Fin m → ℝ} {c : Fin J → ℝ} (hr : ∀ k, 0 < r k) (hc : ∀ j, 0 < c j)
    (hr_le : ∀ k, ∑ j : Fin J, |G k j| ≤ r k) (hc_le : ∀ j, ∑ k : Fin m, |G k j| ≤ c j)
    (y : EuclideanSpace ℝ (Fin m)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    {T : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)}
    (hT : ∀ x j, T x j = x j - ω * (c j)⁻¹ *
      ∑ k : Fin m, G k j * ((r k)⁻¹ * (Matrix.toEuclideanLin G x k - y k)))
    {p : EuclideanSpace ℝ (Fin J)} (hp : T p = p) (x : EuclideanSpace ℝ (Fin J)) :
    ‖diagScaleEquiv c hc (T x) - diagScaleEquiv c hc p‖ ^ 2 +
      ((2 - ω) / ω) * ‖diagScaleEquiv c hc x - diagScaleEquiv c hc (T x)‖ ^ 2 ≤
      ‖diagScaleEquiv c hc x - diagScaleEquiv c hc p‖ ^ 2 := by
  let e := diagScaleEquiv c hc; let B := normBlockMat G r c; let yTilde := invSqrtScaleVec r y
  change ‖e (T x) - e p‖ ^ 2 + ((2 - ω) / ω) * ‖e x - e (T x)‖ ^ 2 ≤ ‖e x - e p‖ ^ 2
  have hTx := diagScaleEquiv_weightedStep G hr hc y ω hT x
  have hTp := diagScaleEquiv_weightedStep G hr hc y ω hT p; rw [hp] at hTp
  have hp_zero :
      ω • Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e p) - yTilde) = 0 := by
    have hsub : e p - (e p - ω • Matrix.toEuclideanLin B.transpose
        (Matrix.toEuclideanLin B (e p) - yTilde)) = 0 := by rw [← hTp, sub_self]
    rwa [sub_sub_cancel] at hsub
  let d := Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x - e p))
  have hstep : e x - e (T x) = ω • d := by
    have hlin : (Matrix.toEuclideanLin B (e x) - yTilde) =
        Matrix.toEuclideanLin B (e x - e p) + (Matrix.toEuclideanLin B (e p) - yTilde) := by
      rw [(Matrix.toEuclideanLin B).map_sub]; abel
    change e x - e (T x) = ω • d
    rw [hTx, sub_sub_cancel, hlin, (Matrix.toEuclideanLin B.transpose).map_add,
      smul_add, hp_zero, add_zero]
  rw [show e (T x) - e p = (e x - e p) - ω • d by rw [← hstep]; abel, hstep]
  have hsq := norm_sq_sub_smul_bt_b_le G hr hc hr_le hc_le hω.1.le (e x - e p)
  have hscale : ((2 - ω) / ω) * ‖ω • d‖ ^ 2 = ω * (2 - ω) * ‖d‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hω.1.ne']
  linarith

private lemma tendsto_zero_of_fejer_telescoping {α β : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hα_nn : ∀ k, 0 ≤ α k) (hβ_nn : ∀ k, 0 ≤ β k)
    (hstep : ∀ k, α (k + 1) + c * β k ≤ α k) : Filter.Tendsto β Filter.atTop (nhds 0) := by
  have hsum_bdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, β k ≤ α 0 / c := fun N ↦ by
    rw [le_div_iff₀' hc, Finset.mul_sum]
    have htel : α N + ∑ k ∈ Finset.range N, c * β k ≤ α 0 := by
      induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ]; linarith [hstep N]
    linarith [hα_nn N]
  exact (summable_of_sum_range_le hβ_nn hsum_bdd).tendsto_atTop_zero

private lemma exists_fixedPt_tendsto_iterate_of_fejer {J : ℕ}
    (T : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
    (hT_nonexp : ∀ u v, ‖T u - T v‖ ≤ ‖u - v‖)
    {p : EuclideanSpace ℝ (Fin J)} (hp : T p = p) (z₀ : EuclideanSpace ℝ (Fin J))
    (hstep_sq : Filter.Tendsto (fun k ↦ ‖T^[k] z₀ - T (T^[k] z₀)‖ ^ 2) Filter.atTop (nhds 0)) :
    ∃ zStar : EuclideanSpace ℝ (Fin J),
      T zStar = zStar ∧ Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
  have hstep : Filter.Tendsto (fun k ↦ ‖T^[k] z₀ - T (T^[k] z₀)‖) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hstep_sq
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hbound : ∀ k : ℕ, ‖T^[k] z₀ - p‖ ≤ ‖z₀ - p‖ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']; have h1 := hT_nonexp (T^[k] z₀) p; rw [hp] at h1
      exact h1.trans ih
  have hz_bdd : Bornology.IsBounded (Set.range (fun k : ℕ ↦ T^[k] z₀)) := by
    rw [Metric.isBounded_iff_subset_closedBall p]
    exact ⟨‖z₀ - p‖, by rintro _ ⟨k, rfl⟩; simp [Metric.mem_closedBall, dist_eq_norm, hbound k]⟩
  obtain ⟨zStar, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hz_bdd fun k ↦ Set.mem_range_self k
  have hT_cont : Continuous T := (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    simpa [dist_eq_norm] using hT_nonexp u v).continuous
  have hlim1 : Filter.Tendsto (fun n ↦ T (T^[φ n] z₀)) Filter.atTop (nhds (T zStar)) :=
    (hT_cont.tendsto zStar).comp hlim
  have hlim2 : Filter.Tendsto (fun n ↦ T (T^[φ n] z₀)) Filter.atTop (nhds zStar) := by
    simpa using hlim.sub (tendsto_zero_iff_norm_tendsto_zero.mpr (hstep.comp hφ.tendsto_atTop))
  have hfixed : T zStar = zStar := tendsto_nhds_unique hlim1 hlim2
  refine ⟨zStar, hfixed, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hantitone : Antitone (fun k : ℕ ↦ ‖T^[k] z₀ - zStar‖) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Function.iterate_succ_apply']; have h1 := hT_nonexp (T^[k] z₀) zStar; rwa [hfixed] at h1
  have hsub_norm := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  rw [Metric.tendsto_atTop] at hsub_norm ⊢; intro ε hε; obtain ⟨N, hN⟩ := hsub_norm ε hε
  refine ⟨φ N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (hantitone hk).trans_lt
    (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl)

/-! ### Main SIRT Non-expansiveness and Least-Squares Convergence Theorems -/

/-- Under `HasPosRowColSums A` and `ω ∈ Set.Icc 0 2`, `sirtStep A b ω` is non-expansive with
respect to `diagWeightedDist (colAbsSum A)`. -/
theorem diagWeightedDist_sirtStep_le {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist (colAbsSum A) (sirtStep A b ω x) (sirtStep A b ω y) ≤
      diagWeightedDist (colAbsSum A) x y :=
  diagWeightedDist_weightedStep_le A hA.rowAbsSum_pos hA.colAbsSum_pos
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) b hω (sirtStep_apply A b ω) x y

private lemma weightedLeastSquaresObj_eq_half_norm_sq {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) (x : EuclideanSpace ℝ (Fin J)) :
    weightedLeastSquaresObj A b x =
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (normBlockMat A (rowAbsSum A) (colAbsSum A))
          (diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos x) -
        invSqrtScaleVec (rowAbsSum A) b‖ ^ 2 := by
  rw [weightedLeastSquaresObj_def, EuclideanSpace.real_norm_sq_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (Matrix.toEuclideanLin (normBlockMat A (rowAbsSum A) (colAbsSum A))
      (diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos x) - invSqrtScaleVec (rowAbsSum A) b) i =
      (Real.sqrt (rowAbsSum A i))⁻¹ * (Matrix.toEuclideanLin A x i - b i) := by
    rw [PiLp.sub_apply, normBlockMat_diagScaleEquiv_apply A (rowAbsSum A) hA.colAbsSum_pos x i]
    change _ - (Real.sqrt (rowAbsSum A i))⁻¹ * b i = _; rw [mul_sub]
  rw [hcoord, mul_pow, inv_pow, Real.sq_sqrt (hA.rowAbsSum_pos i).le]

private lemma norm_sq_sub_eq_add_of_ortho {I J : ℕ} (B : Matrix (Fin I) (Fin J) ℝ)
    (bTilde : EuclideanSpace ℝ (Fin I)) (u v : EuclideanSpace ℝ (Fin J))
    (horth : ⟪Matrix.toEuclideanLin B (v - u), Matrix.toEuclideanLin B u - bTilde⟫ = 0) :
    ‖Matrix.toEuclideanLin B v - bTilde‖ ^ 2 =
      ‖Matrix.toEuclideanLin B (v - u)‖ ^ 2 + ‖Matrix.toEuclideanLin B u - bTilde‖ ^ 2 := by
  rw [show Matrix.toEuclideanLin B v - bTilde =
    Matrix.toEuclideanLin B (v - u) + (Matrix.toEuclideanLin B u - bTilde) by
      rw [(Matrix.toEuclideanLin B).map_sub]; abel, norm_add_sq_real, horth]; ring

/-- Under `HasPosRowColSums A`, `weightedLeastSquaresObj A b` attains a global minimum. -/
theorem exists_weightedLeastSquares_minimizer {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) :
    ∃ xStar : EuclideanSpace ℝ (Fin J),
      ∀ y : EuclideanSpace ℝ (Fin J),
        weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let B := normBlockMat A (rowAbsSum A) (colAbsSum A)
  let L := Matrix.toEuclideanLin B; let bTilde := invSqrtScaleVec (rowAbsSum A) b
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin I)) := LinearMap.range L
  obtain ⟨zStar, hzStar⟩ : K.starProjection bTilde ∈ LinearMap.range L :=
    K.starProjection_apply_mem bTilde
  refine ⟨e.symm zStar, fun y ↦ ?_⟩
  rw [weightedLeastSquaresObj_eq_half_norm_sq hA b (e.symm zStar),
    weightedLeastSquaresObj_eq_half_norm_sq hA b y]
  change (1 / 2 : ℝ) * ‖L (e (e.symm zStar)) - bTilde‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖L (e y) - bTilde‖ ^ 2
  rw [e.apply_symm_apply]
  have horth : ⟪L (e y - zStar), L zStar - bTilde⟫ = 0 := by
    have h0 := K.starProjection_inner_eq_zero bTilde (L (e y - zStar))
      (LinearMap.mem_range_self L _)
    rwa [← hzStar, real_inner_comm, ← neg_sub (L zStar) bTilde, inner_neg_right, neg_eq_zero] at h0
  have hpyth := norm_sq_sub_eq_add_of_ortho B bTilde zStar (e y) horth
  nlinarith [sq_nonneg ‖L (e y - zStar)‖]

/-- For `HasPosRowColSums A` and `ω ≠ 0`, `x` is a fixed point of `sirtStep A b ω` if and only if
`x` globally minimizes `weightedLeastSquaresObj A b`. -/
theorem sirtStep_eq_self_iff_weightedLeastSquares_minimizer {I J : ℕ}
    {A : Matrix (Fin I) (Fin J) ℝ} (hA : HasPosRowColSums A)
    (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ≠ 0) (x : EuclideanSpace ℝ (Fin J)) :
    sirtStep A b ω x = x ↔
      ∀ y : EuclideanSpace ℝ (Fin J),
        weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let B := normBlockMat A (rowAbsSum A) (colAbsSum A)
  let bTilde := invSqrtScaleVec (rowAbsSum A) b
  have hstep := diagScaleEquiv_weightedStep A hA.rowAbsSum_pos hA.colAbsSum_pos b ω
    (sirtStep_apply A b ω) x
  have hfix_iff : sirtStep A b ω x = x ↔
      Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x) - bTilde) = 0 := by
    rw [← e.injective.eq_iff]; change e (sirtStep A b ω x) = e x ↔ _
    rw [hstep, sub_eq_self, smul_eq_zero_iff_right hω]
  rw [hfix_iff]
  constructor
  · intro hzero y
    rw [weightedLeastSquaresObj_eq_half_norm_sq hA b x,
      weightedLeastSquaresObj_eq_half_norm_sq hA b y]
    change (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e x) - bTilde‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e y) - bTilde‖ ^ 2
    have hpyth := norm_sq_sub_eq_add_of_ortho B bTilde (e x) (e y) (by
      rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, hzero, inner_zero_left])
    nlinarith [sq_nonneg ‖Matrix.toEuclideanLin B (e y - e x)‖]
  · intro hmin
    let d := Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x) - bTilde)
    by_contra hd_ne
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd_ne)
    have hBd_le : ‖Matrix.toEuclideanLin B d‖ ^ 2 ≤ ‖d‖ ^ 2 :=
      norm_sq_toEuclideanLin_normBlockMat_le A hA.rowAbsSum_pos hA.colAbsSum_pos
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) d
    have hle := hmin (e.symm (e x - d))
    rw [weightedLeastSquaresObj_eq_half_norm_sq hA b x,
      weightedLeastSquaresObj_eq_half_norm_sq hA b (e.symm (e x - d))] at hle
    change (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e x) - bTilde‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e (e.symm (e x - d))) - bTilde‖ ^ 2 at hle
    rw [e.apply_symm_apply] at hle
    have hinner : ⟪Matrix.toEuclideanLin B (e x) - bTilde, Matrix.toEuclideanLin B d⟫ =
        ‖d‖ ^ 2 := by rw [← inner_toEuclideanLin_transpose_left, real_inner_self_eq_norm_sq]
    have hexp : ‖Matrix.toEuclideanLin B (e x - d) - bTilde‖ ^ 2 =
        ‖Matrix.toEuclideanLin B (e x) - bTilde‖ ^ 2 - 2 * ‖d‖ ^ 2 +
          ‖Matrix.toEuclideanLin B d‖ ^ 2 := by
      rw [show Matrix.toEuclideanLin B (e x - d) - bTilde =
        (Matrix.toEuclideanLin B (e x) - bTilde) - Matrix.toEuclideanLin B d by
        rw [(Matrix.toEuclideanLin B).map_sub]; abel, norm_sub_sq_real, hinner]
    linarith

/-- Any two global minimizers `x₁, x₂` of `weightedLeastSquaresObj A b` under
`HasPosRowColSums A` satisfy `Matrix.toEuclideanLin A x₁ = Matrix.toEuclideanLin A x₂`. -/
theorem toEuclideanLin_eq_of_weightedLeastSquares_minimizer {I J : ℕ}
    {A : Matrix (Fin I) (Fin J) ℝ} (hA : HasPosRowColSums A)
    {b : EuclideanSpace ℝ (Fin I)} {x₁ x₂ : EuclideanSpace ℝ (Fin J)}
    (hx₁ : ∀ y, weightedLeastSquaresObj A b x₁ ≤ weightedLeastSquaresObj A b y)
    (hx₂ : ∀ y, weightedLeastSquaresObj A b x₂ ≤ weightedLeastSquaresObj A b y) :
    Matrix.toEuclideanLin A x₁ = Matrix.toEuclideanLin A x₂ := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let B := normBlockMat A (rowAbsSum A) (colAbsSum A)
  let bTilde := invSqrtScaleVec (rowAbsSum A) b
  have hstep₁ := diagScaleEquiv_weightedStep A hA.rowAbsSum_pos hA.colAbsSum_pos b 1
    (sirtStep_apply A b 1) x₁
  rw [(sirtStep_eq_self_iff_weightedLeastSquares_minimizer hA b one_ne_zero x₁).mpr hx₁] at hstep₁
  have hzero₁ :
      Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin B (e x₁) - bTilde) = 0 := by
    have hsub : e x₁ - (e x₁ - (1 : ℝ) • Matrix.toEuclideanLin B.transpose
        (Matrix.toEuclideanLin B (e x₁) - bTilde)) = 0 := by rw [← hstep₁, sub_self]
    rwa [sub_sub_cancel, one_smul] at hsub
  have hpyth := norm_sq_sub_eq_add_of_ortho B bTilde (e x₁) (e x₂) (by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, hzero₁, inner_zero_left])
  have hle := hx₂ x₁
  rw [weightedLeastSquaresObj_eq_half_norm_sq hA b x₂,
    weightedLeastSquaresObj_eq_half_norm_sq hA b x₁] at hle
  change (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e x₂) - bTilde‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin B (e x₁) - bTilde‖ ^ 2 at hle
  have hBeq : Matrix.toEuclideanLin B (e x₁) = Matrix.toEuclideanLin B (e x₂) := by
    have h0 : ‖Matrix.toEuclideanLin B (e x₂ - e x₁)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hsub : Matrix.toEuclideanLin B (e x₂) - Matrix.toEuclideanLin B (e x₁) = 0 := by
      rw [← (Matrix.toEuclideanLin B).map_sub]; exact norm_eq_zero.mp h0
    exact (sub_eq_zero.mp hsub).symm
  ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin I) ↦ v i) hBeq; dsimp only at hi
  rw [normBlockMat_diagScaleEquiv_apply A (rowAbsSum A) hA.colAbsSum_pos x₁ i,
    normBlockMat_diagScaleEquiv_apply A (rowAbsSum A) hA.colAbsSum_pos x₂ i] at hi
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hA.rowAbsSum_pos i)).ne') hi

/-- Global convergence and bounded convergence of SIRT (Censor–Elfving): under
`HasPosRowColSums A` and `ω ∈ Set.Ioo 0 2`, for every initial vector `x₀`, `(sirtStep A b ω)^[k] x₀`
converges to a global minimizer of `weightedLeastSquaresObj A b`, and there is a uniform bound
`B ≥ 0` bounding `residualProximity A b xStar` across all SIRT limits `xStar`. -/
theorem tendsto_sirtStep_weightedLeastSquares {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2) :
    (∀ x₀ : EuclideanSpace ℝ (Fin J), ∃ xStar : EuclideanSpace ℝ (Fin J),
      Filter.Tendsto (fun k ↦ (sirtStep A b ω)^[k] x₀) Filter.atTop (nhds xStar) ∧
      ∀ y : EuclideanSpace ℝ (Fin J),
        weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x₀ xStar : EuclideanSpace ℝ (Fin J),
      Filter.Tendsto (fun k ↦ (sirtStep A b ω)^[k] x₀) Filter.atTop (nhds xStar) →
      residualProximity A b xStar ≤ B) := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let Tz : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) :=
    fun z ↦ e (sirtStep A b ω (e.symm z))
  have hTz_conj : ∀ k x, e ((sirtStep A b ω)^[k] x) = Tz^[k] (e x) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; simp [Tz]
  have hTz_nonexp : ∀ u v, ‖Tz u - Tz v‖ ≤ ‖u - v‖ := fun u v ↦ by
    have h := diagWeightedDist_sirtStep_le hA b ⟨hω.1.le, hω.2.le⟩ (e.symm u) (e.symm v)
    rw [diagWeightedDist_eq_norm_diagScaleEquiv hA.colAbsSum_pos,
      diagWeightedDist_eq_norm_diagScaleEquiv hA.colAbsSum_pos] at h
    change ‖Tz u - Tz v‖ ≤ ‖e (e.symm u) - e (e.symm v)‖ at h
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  obtain ⟨xStar₀, hxStar₀⟩ := exists_weightedLeastSquares_minimizer hA b
  have hp₀ : sirtStep A b ω xStar₀ = xStar₀ :=
    (sirtStep_eq_self_iff_weightedLeastSquares_minimizer hA b hω.1.ne' xStar₀).mpr hxStar₀
  have hTz_p₀ : Tz (e xStar₀) = e xStar₀ := by simp [Tz, hp₀]
  have hconv : ∀ x₀ : EuclideanSpace ℝ (Fin J), ∃ xStar : EuclideanSpace ℝ (Fin J),
      Filter.Tendsto (fun k ↦ (sirtStep A b ω)^[k] x₀) Filter.atTop (nhds xStar) ∧
      ∀ y : EuclideanSpace ℝ (Fin J),
        weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y := fun x₀ ↦ by
    let z₀ := e x₀
    have hstep_sq := tendsto_zero_of_fejer_telescoping
      (α := fun k ↦ ‖Tz^[k] z₀ - e xStar₀‖ ^ 2) (β := fun k ↦ ‖Tz^[k] z₀ - Tz (Tz^[k] z₀)‖ ^ 2)
      (div_pos (sub_pos.mpr hω.2) hω.1) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) fun k ↦ by
        rw [Function.iterate_succ_apply']
        have hf := fejer_weightedStep_of_fixed A hA.rowAbsSum_pos hA.colAbsSum_pos
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) b hω (sirtStep_apply A b ω) hp₀ (e.symm (Tz^[k] z₀))
        change ‖Tz (Tz^[k] z₀) - e xStar₀‖ ^ 2 +
          ((2 - ω) / ω) * ‖e (e.symm (Tz^[k] z₀)) - Tz (Tz^[k] z₀)‖ ^ 2 ≤
          ‖e (e.symm (Tz^[k] z₀)) - e xStar₀‖ ^ 2 at hf
        rwa [e.apply_symm_apply] at hf
    obtain ⟨zStar, hzStar_fix, hzStar_lim⟩ :=
      exists_fixedPt_tendsto_iterate_of_fejer Tz hTz_nonexp hTz_p₀ z₀ hstep_sq
    refine ⟨e.symm zStar, ((e.symm.toLinearMap.continuous_of_finiteDimensional.tendsto
        zStar).comp hzStar_lim).congr fun k ↦ by
        change e.symm (Tz^[k] z₀) = _; rw [← hTz_conj, e.symm_apply_apply],
      (sirtStep_eq_self_iff_weightedLeastSquares_minimizer hA b hω.1.ne' (e.symm zStar)).mp
        (e.injective (by simpa [Tz] using hzStar_fix))⟩
  refine ⟨hconv, residualProximity A b xStar₀, residualProximity_nonneg A b xStar₀,
    fun x₀ xStar hlim ↦ ?_⟩
  obtain ⟨xStar', hlim', hmin'⟩ := hconv x₀
  rw [tendsto_nhds_unique hlim hlim', residualProximity_def, residualProximity_def,
    toEuclideanLin_eq_of_weightedLeastSquares_minimizer hA hmin' hxStar₀]
end SIRT

/-! ## Section 2.4: Nonnegative Orthant Projection, BI-SART, Discrepancy Witnesses, and
Global-Weight BI-SART Convergence -/

section NonnegOrthantAndBISART

/-- Euclidean projection `x ↦ (max (x j) 0)_j` onto the nonnegative orthant. -/
noncomputable def nonnegOrthantProj {J : ℕ} (x : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun j ↦ max (x j) 0)
theorem nonnegOrthantProj_def {J : ℕ} (x : EuclideanSpace ℝ (Fin J)) :
    nonnegOrthantProj x = WithLp.toLp 2 (fun j ↦ max (x j) 0) := rfl
@[simp, grind =]
theorem nonnegOrthantProj_apply {J : ℕ} (x : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    nonnegOrthantProj x j = max (x j) 0 := rfl
/-- Every coordinate of `nonnegOrthantProj x` is nonnegative. -/
theorem nonnegOrthantProj_nonneg {J : ℕ} (x : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    0 ≤ nonnegOrthantProj x j := le_max_right _ _
@[simp] theorem nonnegOrthantProj_eq_self_iff {J : ℕ} {x : EuclideanSpace ℝ (Fin J)} :
    nonnegOrthantProj x = x ↔ ∀ j : Fin J, 0 ≤ x j := by
  simp only [PiLp.ext_iff, nonnegOrthantProj_apply, max_eq_left_iff]

/-- Firm non-expansiveness of `nonnegOrthantProj` in `EuclideanSpace ℝ (Fin J)`. -/
theorem firmlyNonexpansive_nonnegOrthantProj {J : ℕ} (z u : EuclideanSpace ℝ (Fin J)) :
    ‖nonnegOrthantProj z - nonnegOrthantProj u‖ ^ 2 +
      ‖(z - nonnegOrthantProj z) - (u - nonnegOrthantProj u)‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, nonnegOrthantProj_apply]
  rcases le_total (z j) 0 with hz | hz <;> rcases le_total (u j) 0 with hu | hu <;>
    simp only [max_eq_right, max_eq_left, hz, hu] <;> nlinarith

/-- Non-expansiveness of `nonnegOrthantProj` in every positive diagonal-weighted distance. -/
theorem diagWeightedDist_nonnegOrthantProj_le {J : ℕ} {w : Fin J → ℝ} (hw : ∀ j, 0 < w j)
    (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist w (nonnegOrthantProj x) (nonnegOrthantProj y) ≤ diagWeightedDist w x y := by
  rw [diagWeightedDist_def, diagWeightedDist_def]
  refine Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw j).le
  simp only [nonnegOrthantProj_apply]
  rcases le_total (x j) 0 with hx | hx <;> rcases le_total (y j) 0 with hy | hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;> nlinarith

/-- Single subset block update `B_w(x)` of block-iterative SART on row subset `S`. -/
noncomputable def biSartBlock {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (S : Fin m → Fin I) (ω : ℝ) :
    EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) :=
  sirtStep (A.submatrix S id) (WithLp.toLp 2 (fun r ↦ b (S r))) ω
theorem biSartBlock_def {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (S : Fin m → Fin I) (ω : ℝ) :
    biSartBlock A b S ω = sirtStep (A.submatrix S id) (WithLp.toLp 2 (fun r ↦ b (S r))) ω := rfl
/-- Full sweep of uniform-size block-iterative SART followed by nonnegative orthant projection. -/
noncomputable def biSartUniform {I J W m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (subsets : Fin W → Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  nonnegOrthantProj ((List.finRange W).foldl (fun acc w ↦ biSartBlock A b (subsets w) ω acc) x)
theorem biSartUniform_def {I J W m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (subsets : Fin W → Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    biSartUniform A b subsets ω x = nonnegOrthantProj
      ((List.finRange W).foldl (fun acc w ↦ biSartBlock A b (subsets w) ω acc) x) := rfl

/-! ### Statement-Discrepancy Counterexamples (Section 2.4) -/

/-- SIRT need not be non-expansive in the unweighted Euclidean norm: for `(1, 10)` with `b = 0`
and `ω = 19 / 10 ∈ (0, 2)`, `HasPosRowColSums A` holds yet `‖x - y‖ < ‖T x - T y‖`. -/
theorem exists_sirtStep_not_euclidean_nonexpansive :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ), (∀ i j, 0 < A i j) ∧ HasPosRowColSums A ∧
      ∃ x y : EuclideanSpace ℝ (Fin 2),
        ‖x - y‖ < ‖sirtStep A 0 (19 / 10) x - sirtStep A 0 (19 / 10) y‖ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j.val with | 0 => 1 | _ => 10
  have hpos : ∀ i j, 0 < A i j := fun i j ↦ by fin_cases i; fin_cases j <;> simp [A]
  have hA : HasPosRowColSums A := ⟨fun i ↦ by fin_cases i; simp [A, Fin.sum_univ_two]; norm_num,
    fun j ↦ by fin_cases j <;> simp [A]⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hT0 : sirtStep A 0 (19 / 10) 0 = 0 := by ext j; rw [sirtStep_apply, Fin.sum_univ_one]; simp
  have hTx0 : sirtStep A 0 (19 / 10) x 0 = -(19 / 11 : ℝ) := by
    rw [sirtStep_apply, Fin.sum_univ_one, rowAbsSum_def, colAbsSum_def, toEuclideanLin_apply_coord,
      Fin.sum_univ_one, Fin.sum_univ_two]; simp [A, x]; norm_num
  have hTx1 : sirtStep A 0 (19 / 10) x 1 = -(8 / 11 : ℝ) := by
    rw [sirtStep_apply, Fin.sum_univ_one, rowAbsSum_def, colAbsSum_def, toEuclideanLin_apply_coord,
      Fin.sum_univ_one, Fin.sum_univ_two]; simp [A, x]; norm_num
  refine ⟨A, hpos, hA, x, 0, ?_⟩
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hT0, sub_zero, sub_zero,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, hTx0, hTx1]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Explicit `6 × 3` nonnegative system matrix exhibiting divergence of multi-subset BI-SART
with subset-dependent column weights `D_{s(w)}` at `ω = 19 / 10 ∈ (0, 2)`. -/
def biSartCounterexampleMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 5 | 2, 0 => 5 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1
    | 4, 0 => 1 | 4, 1 => 1 | 5, 0 => 1 | 5, 2 => 5 | _, _ => 0

/-- Partition of `Fin 6` into `W = 3` disjoint ordered subsets of `m = 2` rows each. -/
def biSartCounterexampleSubsets : Fin 3 → Fin 2 → Fin 6 := fun w r ↦ ⟨2 * w.val + r.val, by omega⟩

/-- Every entry of `biSartCounterexampleMatrix` is nonnegative. -/
theorem biSartCounterexampleMatrix_nonneg (i : Fin 6) (j : Fin 3) :
    0 ≤ biSartCounterexampleMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp [biSartCounterexampleMatrix]

/-- `biSartCounterexampleMatrix` satisfies `HasPosRowColSums`. -/
theorem hasPosRowColSums_biSartCounterexampleMatrix :
    HasPosRowColSums biSartCounterexampleMatrix := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.sum_univ_three, biSartCounterexampleMatrix, Matrix.of_apply] <;>
      norm_num
  · fin_cases j <;> simp only [Fin.sum_univ_six, biSartCounterexampleMatrix, Matrix.of_apply] <;>
      norm_num

/-- Every subset submatrix of `biSartCounterexampleMatrix` satisfies `HasPosRowColSums`. -/
theorem hasPosRowColSums_biSartCounterexampleSubmatrix (w : Fin 3) :
    HasPosRowColSums (biSartCounterexampleMatrix.submatrix (biSartCounterexampleSubsets w) id) := by
  fin_cases w <;> refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩ <;> (try fin_cases r) <;> (try fin_cases j) <;>
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.submatrix_apply, id_eq,
      biSartCounterexampleMatrix, biSartCounterexampleSubsets, Matrix.of_apply] <;> norm_num

/-- The homogeneous system `biSartCounterexampleMatrix * x = 0` is consistent at `x = 0`. -/
theorem residualProximity_biSartCounterexample_zero :
    residualProximity biSartCounterexampleMatrix 0 0 = 0 := by simp [residualProximity]

private lemma biSartCounterexample_blocks (u : EuclideanSpace ℝ (Fin 3)) :
    (biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 0) (19 / 10) u 0 =
        (41 / 60 : ℝ) * u 0 - (19 / 12 : ℝ) * u 1 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 0) (19 / 10) u 1 =
        -(19 / 60 : ℝ) * u 0 - (7 / 12 : ℝ) * u 1 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 0) (19 / 10) u 2 =
        -(9 / 10 : ℝ) * u 2) ∧
    (biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 1) (19 / 10) u 0 =
        -(43 / 90 : ℝ) * u 0 - (19 / 120 : ℝ) * u 1 - (19 / 72 : ℝ) * u 2 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 1) (19 / 10) u 1 =
        -(19 / 20 : ℝ) * u 0 + (1 / 20 : ℝ) * u 1 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 1) (19 / 10) u 2 =
        -(19 / 12 : ℝ) * u 0 + (41 / 60 : ℝ) * u 2) ∧
    (biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 2) (19 / 10) u 0 =
        (11 / 30 : ℝ) * u 0 - (19 / 40 : ℝ) * u 1 - (19 / 24 : ℝ) * u 2 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 2) (19 / 10) u 1 =
        -(19 / 20 : ℝ) * u 0 + (1 / 20 : ℝ) * u 1 ∧
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 2) (19 / 10) u 2 =
        -(19 / 60 : ℝ) * u 0 - (7 / 12 : ℝ) * u 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · rw [biSartBlock_def, sirtStep_apply]
    simp only [toEuclideanLin_apply_coord, colAbsSum_def, rowAbsSum_def, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.submatrix_apply, id_eq, PiLp.zero_apply, sub_zero,
      biSartCounterexampleMatrix, biSartCounterexampleSubsets, Matrix.of_apply]
    norm_num; ring

private def inBiSartCone (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 ≤ x 0 ∧ (2 / 100 : ℝ) * x 0 ≤ x 1 ∧ x 1 ≤ (7 / 100 : ℝ) * x 0 ∧
    (60 / 100 : ℝ) * x 0 ≤ x 2 ∧ x 2 ≤ (64 / 100 : ℝ) * x 0

private lemma biSartCounterexample_cone_step {x : EuclideanSpace ℝ (Fin 3)} (hx : inBiSartCone x) :
    (6 / 5 : ℝ) * x 0 ≤
      biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) x 0 ∧
    inBiSartCone
      (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) x) := by
  obtain ⟨hx0, hx1l, hx1u, hx2l, hx2u⟩ := hx
  let u1 := biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 0) (19 / 10) x
  let u2 := biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 1) (19 / 10) u1
  let u3 := biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets 2) (19 / 10) u2
  have hP : biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) x =
      nonnegOrthantProj u3 := by simp [biSartUniform_def, u1, u2, u3, List.finRange_succ]
  obtain ⟨⟨h10, h11, h12⟩, -, -⟩ := biSartCounterexample_blocks x
  obtain ⟨-, ⟨h20, h21, h22⟩, -⟩ := biSartCounterexample_blocks u1
  obtain ⟨-, -, ⟨h30, h31, h32⟩⟩ := biSartCounterexample_blocks u2
  change u1 0 = _ at h10; change u1 1 = _ at h11; change u1 2 = _ at h12
  change u2 0 = _ at h20; change u2 1 = _ at h21; change u2 2 = _ at h22
  change u3 0 = _ at h30; change u3 1 = _ at h31; change u3 2 = _ at h32
  have hu30 : u3 0 = (1388131 / 1296000 : ℝ) * x 0 - (615353 / 259200 : ℝ) * x 1 +
      (551 / 960 : ℝ) * x 2 := by rw [h30, h20, h21, h22, h10, h11, h12]; ring
  have hu31 : u3 1 = (99047 / 432000 : ℝ) * x 0 - (63301 / 86400 : ℝ) * x 1 -
      (361 / 1600 : ℝ) * x 2 := by rw [h31, h20, h21, h10, h11, h12]; ring
  have hu32 : u3 2 = (931361 / 1296000 : ℝ) * x 0 - (448723 / 259200 : ℝ) * x 1 +
      (1361 / 4800 : ℝ) * x 2 := by rw [h32, h20, h22, h10, h11, h12]; ring
  have hnn0 : 0 ≤ u3 0 := by linarith
  have hnn1 : 0 ≤ u3 1 := by linarith
  have hnn2 : 0 ≤ u3 2 := by linarith
  rw [hP, inBiSartCone]
  simp only [nonnegOrthantProj_apply, max_eq_left hnn0, max_eq_left hnn1, max_eq_left hnn2]
  exact ⟨by linarith, hnn0, by linarith, by linarith, by linarith, by linarith⟩

private lemma biSartCounterexample_iter_cone {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx : inBiSartCone x₀) (k : ℕ) :
    (6 / 5 : ℝ) ^ k * x₀ 0 ≤
      (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10))^[k] x₀ 0 ∧
    inBiSartCone ((biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets
      (19 / 10))^[k] x₀) := by
  induction k with
  | zero => exact ⟨by simp, hx⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hstep0, hcone⟩ := biSartCounterexample_cone_step ih.2
    refine ⟨?_, hcone⟩
    calc (6 / 5 : ℝ) ^ (k + 1) * x₀ 0 = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ k * x₀ 0) := by ring
      _ ≤ (6 / 5 : ℝ) * _ := mul_le_mul_of_nonneg_left ih.1 (by norm_num)
      _ ≤ _ := hstep0

private lemma biSartCounterexample_norm_ge_pow (k : ℕ) :
    (6 / 5 : ℝ) ^ k ≤
      ‖(biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10))^[k]
        (WithLp.toLp 2 ![1, 1 / 20, 62 / 100])‖ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 20, 62 / 100]
  have hx : inBiSartCone x₀ := by
    simp only [inBiSartCone, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  have h1 := (biSartCounterexample_iter_cone hx k).1
  have hx₀0 : x₀ 0 = 1 := rfl; rw [hx₀0, mul_one] at h1
  exact h1.trans <| (le_abs_self _).trans <|
    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ 0)

/-- Multi-subset BI-SART on `biSartCounterexampleMatrix` with `b = 0` and `ω = 19 / 10 ∈ (0, 2)`
is not non-expansive in the Euclidean norm, nor in any metric equivalent to the Euclidean norm. -/
theorem biSart_counterexample_not_nonexpansive :
    (∃ x y : EuclideanSpace ℝ (Fin 3), ‖x - y‖ <
      ‖biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) x -
        biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) y‖) ∧
    (∀ (d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x y, c₁ * ‖x - y‖ ≤ d x y ∧ d x y ≤ c₂ * ‖x - y‖) →
      ¬ ∀ x y,
        d (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) x)
          (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10) y) ≤
        d x y) := by
  let P := biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10)
  have hP0 : P 0 = 0 := by
    have hblk : ∀ w : Fin 3, biSartBlock biSartCounterexampleMatrix 0
        (biSartCounterexampleSubsets w) (19 / 10) 0 = 0 := fun w ↦ by
      ext j
      obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := biSartCounterexample_blocks 0
      fin_cases w <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    change nonnegOrthantProj ((List.finRange 3).foldl (fun acc w ↦
      biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets w) (19 / 10) acc) 0) = 0
    have hfold : (List.finRange 3).foldl (fun acc w ↦
        biSartBlock biSartCounterexampleMatrix 0 (biSartCounterexampleSubsets w) (19 / 10) acc) 0 =
        0 := by simp [List.finRange_succ, hblk]
    rw [hfold]; ext j; simp [nonnegOrthantProj_apply]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 20, 62 / 100]
  have hx : inBiSartCone x₀ := by
    simp only [inBiSartCone, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; norm_num
  constructor
  · refine ⟨x₀, 0, ?_⟩; change ‖x₀ - 0‖ < ‖P x₀ - P 0‖
    rw [hP0, sub_zero, sub_zero, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    obtain ⟨hP0_ge, -, -, -, hP2_ge, -⟩ := biSartCounterexample_cone_step hx
    have hP0_ge' : (6 / 5 : ℝ) ≤ P x₀ 0 := by simpa [x₀, P] using hP0_ge
    have hx0_sq : (x₀ 0) ^ 2 + (x₀ 1) ^ 2 + (x₀ 2) ^ 2 = 1 + (1 / 20 : ℝ) ^ 2 + (62 / 100) ^ 2 := by
      simp [x₀]
    rw [hx0_sq]; nlinarith [sq_nonneg (P x₀ 1)]
  · rintro d ⟨c₁, c₂, hc₁, hc₂, hcd⟩ hnonexp
    have hd_iter : ∀ k : ℕ, d (P^[k] x₀) 0 ≤ d x₀ 0 := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hnonexp (P^[k] x₀) 0
        change d (P (P^[k] x₀)) (P 0) ≤ d (P^[k] x₀) 0 at hstep
        rw [hP0] at hstep; exact hstep.trans ih
    have hbound : ∀ k : ℕ, (6 / 5 : ℝ) ^ k ≤ (c₂ / c₁) * ‖x₀‖ := fun k ↦ by
      have h1 : c₁ * (6 / 5 : ℝ) ^ k ≤ c₁ * ‖P^[k] x₀ - 0‖ := by
        rw [sub_zero]; exact mul_le_mul_of_nonneg_left (biSartCounterexample_norm_ge_pow k) hc₁.le
      have h2 := h1.trans ((hcd _ _).1.trans ((hd_iter k).trans (by simpa using (hcd x₀ 0).2)))
      rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]; linarith
    have htop : Filter.Tendsto (fun k : ℕ ↦ (6 / 5 : ℝ) ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp htop ((c₂ / c₁) * ‖x₀‖ + 1)).exists
    linarith [hbound k]

/-- For `x₀ = (1, 1 / 20, 62 / 100)`, the norms of the multi-subset BI-SART iterates on
`biSartCounterexampleMatrix` with `b = 0` and `ω = 19 / 10` diverge to `+∞`. -/
theorem biSart_counterexample_norm_tendsto_atTop :
    Filter.Tendsto
      (fun k ↦ ‖(biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets
        (19 / 10))^[k] (WithLp.toLp 2 ![1, 1 / 20, 62 / 100])‖)
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono biSartCounterexample_norm_ge_pow
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- Multi-subset BI-SART on `biSartCounterexampleMatrix` with `b = 0` and `ω = 19 / 10` fails
the uniform `ε`-output condition for every `ε > 0`. -/
theorem biSart_counterexample_no_uniform_eps_output :
    ∀ ε > 0, ∃ x₀ : EuclideanSpace ℝ (Fin 3), ∀ k : ℕ,
      ε < residualProximity biSartCounterexampleMatrix 0
        ((biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets
          (19 / 10))^[k] x₀) := by
  intro ε hε
  let s : ℝ := 2 * ε
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![s, (1 / 20 : ℝ) * s, (62 / 100 : ℝ) * s]
  have hx : inBiSartCone x₀ := by
    simp only [inBiSartCone, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨x₀, fun k ↦ ?_⟩
  let y := (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10))^[k] x₀
  obtain ⟨h0_pow, -, hy1l, -, -, -⟩ := biSartCounterexample_iter_cone hx k
  have hpow_ge : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h0_ge : s ≤ y 0 := by have h1 : (6 / 5 : ℝ) ^ k * s ≤ y 0 := h0_pow; nlinarith
  have hrow1 : Matrix.toEuclideanLin biSartCounterexampleMatrix y 1 = y 0 + 5 * y 1 := by
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_three]; simp [biSartCounterexampleMatrix]
  have hres_ge : s ≤ residualProximity biSartCounterexampleMatrix 0 y := by
    rw [residualProximity_def, sub_zero]
    calc s ≤ y 0 + 5 * y 1 := by linarith
      _ ≤ |y 0 + 5 * y 1| := le_abs_self _
      _ = ‖Matrix.toEuclideanLin biSartCounterexampleMatrix y 1‖ := by rw [hrow1, Real.norm_eq_abs]
      _ ≤ ‖Matrix.toEuclideanLin biSartCounterexampleMatrix y‖ := PiLp.norm_apply_le _ 1
  linarith

/-! ### Sharp Repaired Global-Weight BI-SART Convergence Theorem -/

/-- Single block update of global-weight BI-SART using the shared global column-sum scaling
`colAbsSum A` and global row-sum scaling `rowAbsSum A (S r)`. -/
noncomputable def globalBiSartBlock {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (S : Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 fun j ↦ x j - ω * (colAbsSum A j)⁻¹ *
    ∑ r : Fin m, A (S r) j * ((rowAbsSum A (S r))⁻¹ * (Matrix.toEuclideanLin A x (S r) - b (S r)))
theorem globalBiSartBlock_def {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (S : Fin m → Fin I) (ω : ℝ) (x : EuclideanSpace ℝ (Fin J)) :
    globalBiSartBlock A b S ω x = WithLp.toLp 2 (fun j ↦ x j - ω * (colAbsSum A j)⁻¹ *
      ∑ r : Fin m, A (S r) j *
        ((rowAbsSum A (S r))⁻¹ * (Matrix.toEuclideanLin A x (S r) - b (S r)))) := rfl
/-- Full cycle of global-weight BI-SART: sequentially applies `globalBiSartBlock A b (subsets w) ω`
for `w = 0, ..., W - 1`, followed by `nonnegOrthantProj`. -/
noncomputable def globalBiSartUniform {I J W m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (subsets : Fin W → Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  nonnegOrthantProj
    ((List.finRange W).foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) x)
theorem globalBiSartUniform_def {I J W m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (subsets : Fin W → Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    globalBiSartUniform A b subsets ω x = nonnegOrthantProj
      ((List.finRange W).foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) x) := rfl

private lemma globalBiSartBlock_apply_eq {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) (S : Fin m → Fin I) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    globalBiSartBlock A b S ω x j = x j - ω * (colAbsSum A j)⁻¹ *
      ∑ r : Fin m, (A.submatrix S id) r j * ((rowAbsSum A (S r))⁻¹ *
        (Matrix.toEuclideanLin (A.submatrix S id) x r -
          (WithLp.toLp 2 (fun r' ↦ b (S r'))) r)) := by
  simp only [globalBiSartBlock_def, WithLp.ofLp_toLp, Matrix.submatrix_apply, id_eq,
    toEuclideanLin_apply_coord]

private lemma globalBiSartBlock_colSum_le {I J m : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    {S : Fin m → Fin I} (hS : Function.Injective S) (j : Fin J) :
    ∑ r : Fin m, |(A.submatrix S id) r j| ≤ colAbsSum A j := by
  rw [colAbsSum_def]
  calc ∑ r : Fin m, |(A.submatrix S id) r j| = ∑ i ∈ Finset.univ.image S, |A i j| := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hS h)]; rfl
    _ ≤ ∑ i : Fin I, |A i j| := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- Under `HasPosRowColSums A`, injective subset maps `subsets w`, and `ω ∈ Set.Icc 0 2`,
`globalBiSartUniform A b subsets ω` is non-expansive in `diagWeightedDist (colAbsSum A)`. -/
theorem diagWeightedDist_globalBiSartUniform_le {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) (x y : EuclideanSpace ℝ (Fin J)) :
    diagWeightedDist (colAbsSum A)
        (globalBiSartUniform A b subsets ω x) (globalBiSartUniform A b subsets ω y) ≤
      diagWeightedDist (colAbsSum A) x y := by
  rw [globalBiSartUniform_def, globalBiSartUniform_def]
  refine (diagWeightedDist_nonnegOrthantProj_le hA.colAbsSum_pos _ _).trans ?_
  have hfold : ∀ (l : List (Fin W)) (u v : EuclideanSpace ℝ (Fin J)),
      diagWeightedDist (colAbsSum A)
          (l.foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) u)
          (l.foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) v) ≤
        diagWeightedDist (colAbsSum A) u v := fun l ↦ by
    induction l with
    | nil => intro _ _; exact le_rfl
    | cons w ws ih =>
      intro u v; simp only [List.foldl_cons]
      exact (ih _ _).trans <| diagWeightedDist_weightedStep_le (A.submatrix (subsets w) id)
        (fun r ↦ hA.rowAbsSum_pos (subsets w r)) hA.colAbsSum_pos (fun _ ↦ le_rfl)
        (globalBiSartBlock_colSum_le A (hsub w)) (WithLp.toLp 2 (fun r ↦ b (subsets w r)))
        hω (globalBiSartBlock_apply_eq A b (subsets w) ω) u v
  exact hfold (List.finRange W) x y

private lemma diagScaleEquiv_nonnegOrthantProj_comm {J : ℕ} {w : Fin J → ℝ} (hw : ∀ j, 0 < w j)
    (x : EuclideanSpace ℝ (Fin J)) :
    diagScaleEquiv w hw (nonnegOrthantProj x) = nonnegOrthantProj (diagScaleEquiv w hw x) := by
  ext j; simp only [diagScaleEquiv_apply, nonnegOrthantProj_apply]
  have hpos := (Real.sqrt_pos.mpr (hw j)).le
  rcases le_total (x j) 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hpos hx)]
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hpos hx)]

private noncomputable def blockStepSqSum {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    (subsets : Fin W → Fin m → Fin I) (ω : ℝ) : List (Fin W) → EuclideanSpace ℝ (Fin J) → ℝ
  | [], _ => 0
  | w :: ws, x =>
    ‖diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos x -
      diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
        (globalBiSartBlock A b (subsets w) ω x)‖ ^ 2 +
      blockStepSqSum hA b subsets ω ws (globalBiSartBlock A b (subsets w) ω x)

private lemma blockStepSqSum_nonneg {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    (subsets : Fin W → Fin m → Fin I) (ω : ℝ) (l : List (Fin W)) (x : EuclideanSpace ℝ (Fin J)) :
    0 ≤ blockStepSqSum hA b subsets ω l x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (sq_nonneg _) (ih _)

private lemma blockStepSqSum_fejer {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) {b : EuclideanSpace ℝ (Fin I)}
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2) {p : EuclideanSpace ℝ (Fin J)}
    (hp_sol : Matrix.toEuclideanLin A p = b) (l : List (Fin W)) (x : EuclideanSpace ℝ (Fin J)) :
    ‖diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
        (l.foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) x) -
      diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos p‖ ^ 2 +
      ((2 - ω) / ω) * blockStepSqSum hA b subsets ω l x ≤
      ‖diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos x -
        diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos p‖ ^ 2 := by
  have hp_fix : ∀ w : Fin W, globalBiSartBlock A b (subsets w) ω p = p := fun w ↦ by
    ext j; simp [globalBiSartBlock_def, hp_sol]
  induction l generalizing x with
  | nil => simp [blockStepSqSum]
  | cons w ws ih =>
    simp only [List.foldl_cons, blockStepSqSum]
    have hstep := fejer_weightedStep_of_fixed (A.submatrix (subsets w) id)
      (fun r ↦ hA.rowAbsSum_pos (subsets w r)) hA.colAbsSum_pos (fun _ ↦ le_rfl)
      (globalBiSartBlock_colSum_le A (hsub w)) (WithLp.toLp 2 (fun r ↦ b (subsets w r)))
      hω (globalBiSartBlock_apply_eq A b (subsets w) ω) (hp_fix w) x
    have hih := ih (globalBiSartBlock A b (subsets w) ω x); linarith

private lemma blockStepSqSum_dist_sq_le {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    (subsets : Fin W → Fin m → Fin I) (ω : ℝ) (l : List (Fin W)) (x : EuclideanSpace ℝ (Fin J)) :
    ‖diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos x -
      diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
        (l.foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) x)‖ ^ 2 ≤
      (l.length : ℝ) * blockStepSqSum hA b subsets ω l x := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  induction l generalizing x with
  | nil => simp [blockStepSqSum]
  | cons w ws ih =>
    let x₁ := globalBiSartBlock A b (subsets w) ω x
    let y := ws.foldl (fun acc w' ↦ globalBiSartBlock A b (subsets w') ω acc) x₁
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one, blockStepSqSum]
    change ‖e x - e y‖ ^ 2 ≤ ((ws.length : ℝ) + 1) *
      (‖e x - e x₁‖ ^ 2 + blockStepSqSum hA b subsets ω ws x₁)
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (e x) (e x₁) (e y)) 2
    have hih : ‖e x₁ - e y‖ ^ 2 ≤ (ws.length : ℝ) * blockStepSqSum hA b subsets ω ws x₁ := ih x₁
    cases ws with
    | nil =>
      simp only [y, List.foldl_nil, List.length_nil, Nat.cast_zero, zero_add, one_mul, sub_self,
        norm_zero, blockStepSqSum] at hsq_le ⊢; linarith
    | cons w' ws' =>
      have hlen_pos : (0 : ℝ) < ((w' :: ws').length : ℝ) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity
      have hcs : ((w' :: ws').length : ℝ) * (‖e x - e x₁‖ + ‖e x₁ - e y‖) ^ 2 ≤
          (((w' :: ws').length : ℝ) + 1) *
            (((w' :: ws').length : ℝ) * ‖e x - e x₁‖ ^ 2 + ‖e x₁ - e y‖ ^ 2) := by
        nlinarith [sq_nonneg (((w' :: ws').length : ℝ) * ‖e x - e x₁‖ - ‖e x₁ - e y‖)]
      exact le_of_mul_le_mul_left (by nlinarith) hlen_pos

private lemma blockStepSqSum_eq_zero_fixed {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    (subsets : Fin W → Fin m → Fin I) (ω : ℝ) (l : List (Fin W))
    (x : EuclideanSpace ℝ (Fin J)) (hzero : blockStepSqSum hA b subsets ω l x = 0) :
    ∀ w ∈ l, globalBiSartBlock A b (subsets w) ω x = x := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  induction l generalizing x with
  | nil => intro _ hw; cases hw
  | cons w ws ih =>
    simp only [blockStepSqSum] at hzero
    have hnn2 := blockStepSqSum_nonneg hA b subsets ω ws (globalBiSartBlock A b (subsets w) ω x)
    have hfirst0 : ‖e x - e (globalBiSartBlock A b (subsets w) ω x)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖e x - e (globalBiSartBlock A b (subsets w) ω x)‖]
    have hfix_w : globalBiSartBlock A b (subsets w) ω x = x :=
      (e.injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hfirst0)))).symm
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'_mem
    · exact hfix_w
    · exact ih x (by rw [hfix_w] at hzero; simpa using hzero) w' hw'_mem

private lemma row_eq_of_globalBiSartBlock_fixed {I J m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) {b : EuclideanSpace ℝ (Fin I)} {S : Fin m → Fin I}
    {ω : ℝ} (hω : ω ≠ 0) {p x : EuclideanSpace ℝ (Fin J)} (hp_sol : Matrix.toEuclideanLin A p = b)
    (hfix : globalBiSartBlock A b S ω x = x) (r : Fin m) :
    Matrix.toEuclideanLin A x (S r) = b (S r) := by
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let Gw := A.submatrix S id; let rw_fn : Fin m → ℝ := fun r' ↦ rowAbsSum A (S r')
  let Bw := normBlockMat Gw rw_fn (colAbsSum A)
  let bw : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun r' ↦ b (S r'))
  let bwTilde := invSqrtScaleVec rw_fn bw
  have hstep_x := diagScaleEquiv_weightedStep Gw (fun r' ↦ hA.rowAbsSum_pos (S r'))
    hA.colAbsSum_pos bw ω (globalBiSartBlock_apply_eq A b S ω) x
  rw [hfix] at hstep_x
  have hzero_x :
      Matrix.toEuclideanLin Bw.transpose (Matrix.toEuclideanLin Bw (e x) - bwTilde) = 0 := by
    have hsub : e x - (e x - ω • Matrix.toEuclideanLin Bw.transpose
        (Matrix.toEuclideanLin Bw (e x) - bwTilde)) = 0 := by rw [← hstep_x, sub_self]
    rw [sub_sub_cancel] at hsub; exact (smul_eq_zero.mp hsub).resolve_left hω
  have hBp : Matrix.toEuclideanLin Bw (e p) = bwTilde := by
    ext r'; rw [normBlockMat_diagScaleEquiv_apply Gw rw_fn hA.colAbsSum_pos p r']
    change (Real.sqrt (rw_fn r'))⁻¹ * Matrix.toEuclideanLin Gw p r' =
      (Real.sqrt (rw_fn r'))⁻¹ * b (S r')
    rw [show Matrix.toEuclideanLin Gw p r' = Matrix.toEuclideanLin A p (S r') by
      simp only [toEuclideanLin_apply_coord, Gw, Matrix.submatrix_apply, id_eq], hp_sol]
  have hBw_diff : Matrix.toEuclideanLin Bw (e x - e p) =
      Matrix.toEuclideanLin Bw (e x) - bwTilde := by rw [(Matrix.toEuclideanLin Bw).map_sub, hBp]
  have hnorm0 : ‖Matrix.toEuclideanLin Bw (e x - e p)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose_left, hBw_diff,
      hzero_x, inner_zero_left]
  have hr_zero := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v r)
    (show Matrix.toEuclideanLin Bw (e x) - bwTilde = 0 by
      rw [← hBw_diff]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  rw [PiLp.sub_apply, PiLp.zero_apply,
    normBlockMat_diagScaleEquiv_apply Gw rw_fn hA.colAbsSum_pos x r] at hr_zero
  have hr_sub : (Real.sqrt (rw_fn r))⁻¹ * (Matrix.toEuclideanLin A x (S r) - b (S r)) = 0 := by
    rw [mul_sub, ← show Matrix.toEuclideanLin Gw x r = Matrix.toEuclideanLin A x (S r) by
      simp only [toEuclideanLin_apply_coord, Gw, Matrix.submatrix_apply, id_eq]]; exact hr_zero
  exact sub_eq_zero.mp <| (mul_eq_zero.mp hr_sub).resolve_left
    (inv_ne_zero (Real.sqrt_pos.mpr (hA.rowAbsSum_pos (S r))).ne')

/-- Sharp repaired convergence theorem for global-weight BI-SART: under `HasPosRowColSums A`,
injective subset maps covering every row of `A`, `ω ∈ Set.Ioo 0 2`, and consistency of the
nonnegative CT system `{x | (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty`, for
every initial vector `x₀` the iterates `(globalBiSartUniform A b subsets ω)^[k] x₀` converge to a
nonnegative exact solution `xStar`. -/
theorem tendsto_globalBiSartUniform_consistent {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    (hcov : ∀ i : Fin I, ∃ w r, subsets w r = i) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    (hcons : {x : EuclideanSpace ℝ (Fin J) |
      (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty) :
    ∀ x₀ : EuclideanSpace ℝ (Fin J), ∃ xStar : EuclideanSpace ℝ (Fin J),
      Filter.Tendsto (fun k ↦ (globalBiSartUniform A b subsets ω)^[k] x₀) Filter.atTop
        (nhds xStar) ∧
      (∀ j : Fin J, 0 ≤ xStar j) ∧ Matrix.toEuclideanLin A xStar = b := by
  obtain ⟨p, hp_nn, hp_sol⟩ := hcons
  let e := diagScaleEquiv (colAbsSum A) hA.colAbsSum_pos
  let F : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) :=
    fun x ↦ (List.finRange W).foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) x
  let G := globalBiSartUniform A b subsets ω
  let Tz : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) := fun z ↦ e (G (e.symm z))
  let Ssum := blockStepSqSum hA b subsets ω (List.finRange W)
  have hp_fix_blk : ∀ w : Fin W, globalBiSartBlock A b (subsets w) ω p = p := fun w ↦ by
    ext j; simp [globalBiSartBlock_def, hp_sol]
  have hp_fix_F : F p = p := by
    have hfold : ∀ l : List (Fin W),
        l.foldl (fun acc w ↦ globalBiSartBlock A b (subsets w) ω acc) p = p := fun l ↦ by
      induction l with | nil => rfl | cons w _ ih => simp [List.foldl_cons, hp_fix_blk w, ih]
    exact hfold (List.finRange W)
  have hp_fix_G : G p = p := by
    rw [show G p = nonnegOrthantProj (F p) from rfl, hp_fix_F,
      nonnegOrthantProj_eq_self_iff.mpr hp_nn]
  have hTz_p : Tz (e p) = e p := by simp [Tz, hp_fix_G]
  have hTz_conj : ∀ k x, e (G^[k] x) = Tz^[k] (e x) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; simp [Tz]
  have hTz_nonexp : ∀ u v, ‖Tz u - Tz v‖ ≤ ‖u - v‖ := fun u v ↦ by
    have h := diagWeightedDist_globalBiSartUniform_le hA b hsub ⟨hω.1.le, hω.2.le⟩
      (e.symm u) (e.symm v)
    rw [diagWeightedDist_eq_norm_diagScaleEquiv hA.colAbsSum_pos,
      diagWeightedDist_eq_norm_diagScaleEquiv hA.colAbsSum_pos] at h
    change ‖Tz u - Tz v‖ ≤ ‖e (e.symm u) - e (e.symm v)‖ at h
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  have hc_pos : 0 < min ((2 - ω) / ω) 1 := lt_min (div_pos (sub_pos.mpr hω.2) hω.1) zero_lt_one
  have hfejer_one : ∀ x : EuclideanSpace ℝ (Fin J),
      ‖e (G x) - e p‖ ^ 2 + min ((2 - ω) / ω) 1 * (Ssum x + ‖e (F x) - e (G x)‖ ^ 2) ≤
        ‖e x - e p‖ ^ 2 := fun x ↦ by
    have h1 := blockStepSqSum_fejer hA hsub hω hp_sol (List.finRange W) x
    have h2 : ‖e (G x) - e p‖ ^ 2 + ‖e (F x) - e (G x)‖ ^ 2 ≤ ‖e (F x) - e p‖ ^ 2 := by
      have hfirm := firmlyNonexpansive_nonnegOrthantProj (e (F x)) (e p)
      have hp_proj : nonnegOrthantProj (e p) = e p := nonnegOrthantProj_eq_self_iff.mpr fun j ↦
        mul_nonneg (Real.sqrt_pos.mpr (hA.colAbsSum_pos j)).le (hp_nn j)
      have hGx_proj : e (G x) = nonnegOrthantProj (e (F x)) :=
        diagScaleEquiv_nonnegOrthantProj_comm hA.colAbsSum_pos (F x)
      rwa [hp_proj, sub_self, sub_zero, ← hGx_proj] at hfirm
    have hS_nn := blockStepSqSum_nonneg hA b subsets ω (List.finRange W) x
    have hm1 : min ((2 - ω) / ω) 1 ≤ (2 - ω) / ω := min_le_left _ _
    have hm2 : min ((2 - ω) / ω) 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg ‖e (F x) - e (G x)‖]
  intro x₀; let z₀ := e x₀
  have hdisp_sq := tendsto_zero_of_fejer_telescoping (α := fun k ↦ ‖e (G^[k] x₀) - e p‖ ^ 2)
    (β := fun k ↦ Ssum (G^[k] x₀) + ‖e (F (G^[k] x₀)) - e (G (G^[k] x₀))‖ ^ 2) hc_pos
    (fun _ ↦ sq_nonneg _)
    (fun _ ↦ add_nonneg (blockStepSqSum_nonneg hA b subsets ω (List.finRange W) _) (sq_nonneg _))
    fun k ↦ by rw [Function.iterate_succ_apply']; exact hfejer_one (G^[k] x₀)
  have hstep_sq : Filter.Tendsto (fun k ↦ ‖Tz^[k] z₀ - Tz (Tz^[k] z₀)‖ ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero (g := fun k ↦ 2 * ((W : ℝ) + 1) *
        (Ssum (G^[k] x₀) + ‖e (F (G^[k] x₀)) - e (G (G^[k] x₀))‖ ^ 2))
      (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hz_k : Tz^[k] z₀ = e (G^[k] x₀) := (hTz_conj k x₀).symm
      rw [show Tz (Tz^[k] z₀) = e (G (G^[k] x₀)) by rw [hz_k]; simp [Tz], hz_k]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
        (e (G^[k] x₀)) (e (F (G^[k] x₀))) (e (G (G^[k] x₀)))) 2
      have hF_le := blockStepSqSum_dist_sq_le hA b subsets ω (List.finRange W) (G^[k] x₀)
      rw [List.length_finRange] at hF_le
      have hS_nn := blockStepSqSum_nonneg hA b subsets ω (List.finRange W) (G^[k] x₀)
      nlinarith [sq_nonneg (‖e (G^[k] x₀) - e (F (G^[k] x₀))‖ -
        ‖e (F (G^[k] x₀)) - e (G (G^[k] x₀))‖),
        Nat.cast_nonneg (α := ℝ) W, sq_nonneg ‖e (F (G^[k] x₀)) - e (G (G^[k] x₀))‖])
      (by simpa using hdisp_sq.const_mul (2 * ((W : ℝ) + 1)))
  obtain ⟨zStar, hzStar_fix, hzStar_lim⟩ :=
    exists_fixedPt_tendsto_iterate_of_fejer Tz hTz_nonexp hTz_p z₀ hstep_sq
  let xStar := e.symm zStar
  have hxStar_fix : G xStar = xStar := e.injective (by simpa [Tz, xStar] using hzStar_fix)
  have hSsum_zero : Ssum xStar = 0 := by
    have hfejer_xStar := hfejer_one xStar; rw [hxStar_fix] at hfejer_xStar
    have hsum_le : Ssum xStar + ‖e (F xStar) - e xStar‖ ^ 2 ≤ 0 := by nlinarith
    linarith [blockStepSqSum_nonneg hA b subsets ω (List.finRange W) xStar,
      sq_nonneg ‖e (F xStar) - e xStar‖]
  have hblk_fix := blockStepSqSum_eq_zero_fixed hA b subsets ω (List.finRange W) xStar hSsum_zero
  refine ⟨xStar, ((e.symm.toLinearMap.continuous_of_finiteDimensional.tendsto zStar).comp
      hzStar_lim).congr fun k ↦ by
      change e.symm (Tz^[k] z₀) = _; rw [← hTz_conj, e.symm_apply_apply],
    fun j ↦ by rw [← hxStar_fix]; exact nonnegOrthantProj_nonneg _ j, ?_⟩
  ext i; obtain ⟨w, r, rfl⟩ := hcov i
  exact row_eq_of_globalBiSartBlock_fixed hA hω.1.ne' hp_sol (hblk_fix w (List.mem_finRange w)) r
end NonnegOrthantAndBISART
end Papers.arxiv_2410_23401
