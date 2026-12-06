module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2404_03761.Combinatorics
public import Papers.arxiv_2404_03761.Defs
public import Papers.arxiv_2404_03761.TanhBasics
public import Papers.arxiv_2404_03761.WeightedCSCore

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Tensor-Product Legendre Polynomials, Bochner Parseval Theory, and Sampling Discretizations

Formalizes Sections 4.1–4.3 and Section 6.2 of Ben Adcock, Simone Brugiapaglia, Nick Dexter, and
Sebastian Moraga, *Learning smooth functions in high dimensions: from sparse polynomials to deep
neural networks* (`arXiv:2404.03761v1`), establishing:

1. **Multivariate orthonormal Legendre polynomials on `UnitCubeInf` (Section 4.1)**:
   continuity, measurability, exact `L^∞` supremum `‖Ψ_ν‖_∞ = |Ψ_ν(1)| = u_ν`, 1D orthonormality
   on `uniformIntervalMeasure`, and infinite-dimensional tensor-product orthonormality on
   `(UnitCubeInf, uniformCubeMeasure)`.
2. **Bochner Legendre coefficients, partial sums, and `L^2_ϱ(U; V)` Parseval identity
   (Sections 4.2–4.3)**:
   `l2BochnerNorm`, `legendreCoeff`, `legendrePartialSum`, Stone–Weierstrass density of the
   Legendre span in `C(UnitCubeInf, ℝ)`, scalar and Hilbert-valued Parseval identities for
   `L^2_ϱ(U; V)` (`MemLp f 2 uniformCubeMeasure`, without separability assumptions on `V`),
   plus `*_of_continuous` corollaries, the Pythagorean error identity for arbitrary approximations
   supported on `S`, and the best `s`-term `L^2_ϱ(U; V)` error characterization.
3. **Christoffel function and oracle least-squares sampling discretization (Section 6.2)**:
   `christoffelFunc`, `christoffelSup`, the exact identity
   `christoffelSup S = weightedCard legendreWeight S`, and the high-probability two-sided
   sampling discretization bound via Matrix Chernoff.

## Main declarations

* **Multivariate Legendre polynomials on `UnitCubeInf` (`\label{psi-def}`, `\label{Psi-def}`,
  `\label{ONB}`, `\label{u-def}`)**:
  `legendreMultiCube`, `continuous_legendreMultiCube`,
  `measurable_legendreMultiCube`, `abs_legendreMultiCube_le`,
  `legendreMultiCube_ones`, `sSup_abs_legendreMultiCube_eq`,
  `integral_legendre1D_mul`, `integral_legendreMultiCube_mul`.
* **Bochner `L^2_ϱ(U; V)` norm, Legendre expansions, and Parseval (`\label{f_exp}`,
  `\label{f-S-def}`, `\label{Parseval}`, `\label{best-s-term-error}`)**:
  `l2BochnerNorm`, `l2BochnerNorm_nonneg`, `memLp_of_continuous`,
  `l2BochnerNorm_eq_eLpNorm`, `l2BochnerNorm_eq_eLpNorm_of_continuous`,
  `l2BochnerNorm_le_of_norm_le`, `l2BochnerNorm_add_le`,
  `l2BochnerNorm_add_le_of_continuous`, `l2BochnerNorm_sub_le`,
  `l2BochnerNorm_sub_le_of_continuous`, `l2BochnerNorm_const_smul`,
  `legendreCoeff`, `legendrePartialSum`,
  `legendreCoeff_legendrePartialSum`,
  `l2BochnerNorm_legendrePartialSum`,
  `dense_span_legendreMultiCube_continuousMap`,
  `summable_norm_sq_legendreCoeff`, `summable_norm_sq_legendreCoeff_of_continuous`,
  `parseval_legendre`, `parseval_legendre_of_continuous`,
  `l2BochnerNorm_sub_legendrePartialSum_pythagoras`,
  `l2BochnerNorm_sub_legendrePartialSum_pythagoras_of_continuous`,
  `l2BochnerNorm_sub_legendrePartialSum_sq`,
  `l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous`,
  `bestSTermError_two_eq_inf_l2`,
  `bestSTermError_two_eq_inf_l2_of_continuous`.
* **Christoffel function and sampling discretization (`\label{kappa-PS}`, `\label{K-PS}`,
  `\label{kappaPS-char}`, `\label{samp-comp-LS}`)**:
  `christoffelFunc`, `christoffelSup`,
  `christoffelSup_eq_weightedCard`,
  `sampling_discretization_matrixChernoff`,
  `sampling_discretization_sqrt_mul_counterexample`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Section 4.1: `\label{psi-def}`, `\label{Psi-def}`, `\label{ONB}`, `\label{u-def}`.
  - Sections 4.2–4.3: `\label{f_exp}`, `\label{f-S-def}`, `\label{Parseval}`,
    `\label{best-s-term-error}`.
  - Section 6.2 (`\label{ss:sampling-disc}`): `\label{samp-disc}`, `\label{kappa-PS}`,
    `\label{K-PS}`, `\label{samp-comp-LS}`, `\label{kappaPS-char}`, `\label{acc-rec-map}`.

## Formalization notes

In Section 6.2 (Remark after `\label{acc-rec-map}`), the printed lower bound on the
$\varepsilon$-Lipschitz constant $L_\varepsilon \ge (1 - \delta)\sqrt{\alpha}$ fails for
$\alpha > 1$ even on `C(UnitCubeInf, ℝ)` with pointwise sampling and $\delta > 0$
(`sampling_discretization_sqrt_mul_counterexample`; repaired bound $(1 - \delta)/\sqrt{\alpha}$ is
in `WeightedCSCore.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_03761

/-! ### 1. Multivariate Orthonormal Legendre Polynomials on `UnitCubeInf` -/

section LegendreMultiCube

/-- Multivariate orthonormal Legendre polynomial `Ψ_ν(y) = ∏_{i ∈ supp(ν)} ψ_{ν_i}(y_i)` evaluated
on the infinite-dimensional hypercube `UnitCubeInf = [-1, 1]^ℕ`. -/
noncomputable def legendreMultiCube (ν : ℕ →₀ ℕ) (y : UnitCubeInf) : ℝ :=
  legendreMulti ν (unitCubeToReal y)

theorem legendreMultiCube_def (ν : ℕ →₀ ℕ) (y : UnitCubeInf) :
    legendreMultiCube ν y = legendreMulti ν (unitCubeToReal y) := rfl

@[simp, grind =]
theorem legendreMultiCube_zero (y : UnitCubeInf) : legendreMultiCube 0 y = 1 := by
  simp [legendreMultiCube_def]

@[simp, grind =]
theorem legendreMultiCube_single (i k : ℕ) (y : UnitCubeInf) :
    legendreMultiCube (Finsupp.single i k) y = legendre1D k (y i : ℝ) := by
  simp [legendreMultiCube_def]

/-- Continuity of the univariate orthonormal Legendre polynomial `legendre1D k`. -/
@[fun_prop]
theorem continuous_legendre1D (k : ℕ) : Continuous (legendre1D k) := by
  rw [show legendre1D k = fun x : ℝ ↦
      Real.sqrt (2 * (k : ℝ) + 1) *
        ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval x from
    funext (legendre1D_eq_sqrt_mul_eval_map k)]
  exact continuous_const.mul ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).continuous

/-- Continuity of `legendreMultiCube ν : UnitCubeInf → ℝ`. -/
@[fun_prop]
theorem continuous_legendreMultiCube (ν : ℕ →₀ ℕ) : Continuous (legendreMultiCube ν) := by
  have hrew : legendreMultiCube ν = fun y : UnitCubeInf ↦
      ∏ i ∈ ν.support, legendre1D (ν i) (y i : ℝ) := by
    ext y; rfl
  rw [hrew]
  exact continuous_finsetProd ν.support fun i _ ↦
    (continuous_legendre1D (ν i)).comp (continuous_subtype_val.comp (continuous_apply i))

/-- Measurability of `legendreMultiCube ν : UnitCubeInf → ℝ`. -/
@[fun_prop]
theorem measurable_legendreMultiCube (ν : ℕ →₀ ℕ) : Measurable (legendreMultiCube ν) :=
  (continuous_legendreMultiCube ν).measurable

/-- Pointwise uniform bound `|Ψ_ν(y)| ≤ u_ν` on `UnitCubeInf`. -/
theorem abs_legendreMultiCube_le (ν : ℕ →₀ ℕ) (y : UnitCubeInf) :
    |legendreMultiCube ν y| ≤ legendreWeight ν := by
  rw [legendreMultiCube_def, legendreWeight_def]
  exact abs_legendreMulti_le ν fun i ↦ (y i).2

/-- Value of `legendreMultiCube ν` at the all-ones vertex `1 ∈ UnitCubeInf`: `Ψ_ν(1) = u_ν`. -/
theorem legendreMultiCube_ones (ν : ℕ →₀ ℕ) :
    legendreMultiCube ν (fun _ ↦ ⟨1, by norm_num⟩) = legendreWeight ν := by
  rw [legendreMultiCube_def, legendreMulti_def, legendreWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unitCubeToReal_apply, legendre1D_def, PaperLib.Polynomial.aeval_one_legendre, mul_one]

/-- Exact `L^∞` supremum norm of `Ψ_ν` on `UnitCubeInf`: `sup_{y ∈ U} |Ψ_ν(y)| = u_ν`
(`\label{u-def}`). -/
theorem sSup_abs_legendreMultiCube_eq (ν : ℕ →₀ ℕ) :
    sSup (Set.range (fun y : UnitCubeInf ↦ |legendreMultiCube ν y|)) = legendreWeight ν := by
  refine le_antisymm (csSup_le ⟨_, ⟨fun _ ↦ ⟨1, by norm_num⟩, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨y, rfl⟩; exact abs_legendreMultiCube_le ν y
  · have hbdd : BddAbove (Set.range (fun y : UnitCubeInf ↦ |legendreMultiCube ν y|)) :=
      ⟨legendreWeight ν, by rintro _ ⟨y, rfl⟩; exact abs_legendreMultiCube_le ν y⟩
    have h1 : |legendreMultiCube ν (fun _ ↦ ⟨1, by norm_num⟩)| = legendreWeight ν := by
      rw [legendreMultiCube_ones, abs_of_pos (legendreWeight_pos ν)]
    exact h1 ▸ le_csSup hbdd ⟨fun _ ↦ ⟨1, by norm_num⟩, rfl⟩

/-- Univariate `L^2([-1, 1], uniformIntervalMeasure)` orthonormality of `legendre1D`. -/
theorem integral_legendre1D_mul (k l : ℕ) :
    ∫ x : Set.Icc (-1 : ℝ) 1, legendre1D k (x : ℝ) * legendre1D l (x : ℝ)
        ∂uniformIntervalMeasure = if k = l then 1 else 0 := by
  rw [integral_uniformIntervalMeasure_real
    (g' := fun t : ℝ ↦ legendre1D k t * legendre1D l t) (fun _ ↦ rfl)]
  have hrew : (fun t : ℝ ↦ legendre1D k t * legendre1D l t) =
      fun t ↦ (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (l : ℝ) + 1)) *
        (Polynomial.aeval t (PaperLib.Polynomial.legendre k) *
          Polynomial.aeval t (PaperLib.Polynomial.legendre l)) := by
    ext t; rw [legendre1D_def, legendre1D_def]; ring
  rw [hrew, intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul]
  split_ifs with hkl
  · subst hkl
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt hpos.le]; field_simp [hpos.ne']
  · simp

/-- Infinite-dimensional tensor-product `L^2_ϱ(U)` orthonormality of `legendreMultiCube` on
`(UnitCubeInf, uniformCubeMeasure)` (`\label{ONB}`). -/
theorem integral_legendreMultiCube_mul (ν μ : ℕ →₀ ℕ) :
    ∫ y : UnitCubeInf, legendreMultiCube ν y * legendreMultiCube μ y ∂uniformCubeMeasure =
      if ν = μ then 1 else 0 := by
  classical
  let s : Finset ℕ := ν.support ∪ μ.support
  have hν_sub : ν.support ⊆ s := Finset.subset_union_left
  have hμ_sub : μ.support ⊆ s := Finset.subset_union_right
  let F : (s → Set.Icc (-1 : ℝ) 1) → ℝ :=
    fun z ↦ ∏ i : s, (legendre1D (ν i.1) (z i : ℝ) * legendre1D (μ i.1) (z i : ℝ))
  have hF_cont : Continuous F :=
    continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_legendre1D (ν i.1)).comp (continuous_subtype_val.comp (continuous_apply i))).mul
        ((continuous_legendre1D (μ i.1)).comp (continuous_subtype_val.comp (continuous_apply i)))
  have hcomp : (fun y : UnitCubeInf ↦ legendreMultiCube ν y * legendreMultiCube μ y) =
      fun y ↦ F (s.restrict y) := by
    ext y
    rw [legendreMultiCube_def, legendreMultiCube_def,
      legendreMulti_eq_prod_of_subset hν_sub, legendreMulti_eq_prod_of_subset hμ_sub,
      ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort s]; rfl
  have hmeas_res : Measurable (s.restrict : UnitCubeInf → (s → Set.Icc (-1 : ℝ) 1)) :=
    (continuous_pi fun i : s ↦ continuous_apply i.1).measurable
  have hmap_eq : uniformCubeMeasure.map s.restrict =
      Measure.pi (fun _ : s ↦ uniformIntervalMeasure) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ uniformIntervalMeasure)
  rw [hcomp, ← (integral_map hmeas_res.aemeasurable
      (hmap_eq.symm ▸ hF_cont.aestronglyMeasurable)), hmap_eq,
    integral_fintype_prod_eq_prod (f := fun (i : s) (x : Set.Icc (-1 : ℝ) 1) ↦
      legendre1D (ν i.1) (x : ℝ) * legendre1D (μ i.1) (x : ℝ))]
  simp_rw [integral_legendre1D_mul]
  split_ifs with hνμ
  · subst hνμ; simp
  · have hex : ∃ i : s, ν i.1 ≠ μ i.1 := by
      by_contra hall; push Not at hall
      apply hνμ; ext j
      by_cases hj : j ∈ s
      · exact hall ⟨j, hj⟩
      · rw [Finsupp.notMem_support_iff.mp fun h ↦ hj (hν_sub h),
          Finsupp.notMem_support_iff.mp fun h ↦ hj (hμ_sub h)]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

end LegendreMultiCube

/-! ### 2. Bochner `L^2_ϱ(U; V)` Norm, Legendre Coefficients, Partial Sums, and Parseval -/

section BochnerL2AndParseval

/-- The Bochner `L^2_ϱ(U; V)` norm `√(∫ y, ‖f y‖^2 ∂uniformCubeMeasure)` of a `V`-valued
function on `UnitCubeInf`. -/
noncomputable def l2BochnerNorm {V : Type*} [NormedAddCommGroup V] (f : UnitCubeInf → V) : ℝ :=
  Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂uniformCubeMeasure)

theorem l2BochnerNorm_def {V : Type*} [NormedAddCommGroup V] (f : UnitCubeInf → V) :
    l2BochnerNorm f = Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂uniformCubeMeasure) := rfl

theorem l2BochnerNorm_nonneg {V : Type*} [NormedAddCommGroup V] (f : UnitCubeInf → V) :
    0 ≤ l2BochnerNorm f := Real.sqrt_nonneg _

@[simp]
theorem l2BochnerNorm_zero {V : Type*} [NormedAddCommGroup V] :
    l2BochnerNorm (0 : UnitCubeInf → V) = 0 := by simp [l2BochnerNorm_def]

@[simp]
theorem l2BochnerNorm_neg {V : Type*} [NormedAddCommGroup V] (f : UnitCubeInf → V) :
    l2BochnerNorm (-f) = l2BochnerNorm f := by simp [l2BochnerNorm_def]

private lemma exists_norm_bound_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : UnitCubeInf, ‖f y‖ ≤ M := by
  have hcomp : IsCompact (Set.range (fun y : UnitCubeInf ↦ ‖f y‖)) :=
    isCompact_range hf.norm
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨max M 0, le_max_right _ _, fun y ↦ (hM ⟨y, rfl⟩).trans (le_max_left _ _)⟩

/-- Every continuous function on the compact space `UnitCubeInf` belongs to `L^p(ϱ)` for all
`p : ℝ≥0∞`. -/
theorem memLp_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p uniformCubeMeasure := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuous hf
  exact MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)

private lemma integrable_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} (hf : Continuous f) :
    Integrable f uniformCubeMeasure :=
  (memLp_of_continuous hf 1).integrable le_rfl

/-- For any `MemLp f 2 uniformCubeMeasure`, `l2BochnerNorm f` coincides with
`(MeasureTheory.eLpNorm f 2 uniformCubeMeasure).toReal`. -/
theorem l2BochnerNorm_eq_eLpNorm {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} (hf : MemLp f 2 uniformCubeMeasure) :
    l2BochnerNorm f = (MeasureTheory.eLpNorm f 2 uniformCubeMeasure).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have hnn : 0 ≤ ∫ y, ‖f y‖ ^ (2 : ℝ≥0∞).toReal ∂uniformCubeMeasure :=
    integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, l2BochnerNorm_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [Real.rpow_two])

/-- Continuous specialization of `l2BochnerNorm_eq_eLpNorm`. -/
theorem l2BochnerNorm_eq_eLpNorm_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} (hf : Continuous f) :
    l2BochnerNorm f = (MeasureTheory.eLpNorm f 2 uniformCubeMeasure).toReal :=
  l2BochnerNorm_eq_eLpNorm (memLp_of_continuous hf 2)

/-- Uniform domination `l2BochnerNorm f ≤ M` for any `f : UnitCubeInf → V` satisfying
`∀ y, ‖f y‖ ≤ M` (`0 ≤ M`), without requiring continuity: if `y ↦ ‖f y‖^2` is non-integrable its
Bochner integral is `0`, while if it is integrable the integral is bounded by `M^2`. -/
theorem l2BochnerNorm_le_of_norm_le {V : Type*} [NormedAddCommGroup V]
    {f : UnitCubeInf → V} {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y : UnitCubeInf, ‖f y‖ ≤ M) :
    l2BochnerNorm f ≤ M := by
  by_cases hint : Integrable (fun y : UnitCubeInf ↦ ‖f y‖ ^ 2) uniformCubeMeasure
  · have hle : ∫ y, ‖f y‖ ^ 2 ∂uniformCubeMeasure ≤ M ^ 2 := by
      calc ∫ y, ‖f y‖ ^ 2 ∂uniformCubeMeasure
          ≤ ∫ _ : UnitCubeInf, M ^ 2 ∂uniformCubeMeasure :=
            integral_mono hint (integrable_const _) fun y ↦
              pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
        _ = M ^ 2 := by simp
    calc l2BochnerNorm f ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hle
      _ = M := Real.sqrt_sq hM
  · rw [l2BochnerNorm_def, integral_undef hint, Real.sqrt_zero]; exact hM

/-- Triangle inequality for `l2BochnerNorm` on `L^2_ϱ(U; V)`. -/
theorem l2BochnerNorm_add_le {V : Type*} [NormedAddCommGroup V]
    {f g : UnitCubeInf → V} (hf : MemLp f 2 uniformCubeMeasure)
    (hg : MemLp g 2 uniformCubeMeasure) :
    l2BochnerNorm (f + g) ≤ l2BochnerNorm f + l2BochnerNorm g := by
  rw [l2BochnerNorm_eq_eLpNorm (hf.add hg), l2BochnerNorm_eq_eLpNorm hf,
    l2BochnerNorm_eq_eLpNorm hg]
  have hle : eLpNorm (f + g) 2 uniformCubeMeasure ≤
      eLpNorm f 2 uniformCubeMeasure + eLpNorm g 2 uniformCubeMeasure :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc (eLpNorm (f + g) 2 uniformCubeMeasure).toReal
      ≤ (eLpNorm f 2 uniformCubeMeasure + eLpNorm g 2 uniformCubeMeasure).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
          hle
    _ = (eLpNorm f 2 uniformCubeMeasure).toReal + (eLpNorm g 2 uniformCubeMeasure).toReal :=
        ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne

/-- Triangle inequality for `l2BochnerNorm` on continuous functions. -/
theorem l2BochnerNorm_add_le_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f g : UnitCubeInf → V} (hf : Continuous f) (hg : Continuous g) :
    l2BochnerNorm (f + g) ≤ l2BochnerNorm f + l2BochnerNorm g :=
  l2BochnerNorm_add_le (memLp_of_continuous hf 2) (memLp_of_continuous hg 2)

/-- Subadditivity of `l2BochnerNorm` for differences in `L^2_ϱ(U; V)`. -/
theorem l2BochnerNorm_sub_le {V : Type*} [NormedAddCommGroup V]
    {f g : UnitCubeInf → V} (hf : MemLp f 2 uniformCubeMeasure)
    (hg : MemLp g 2 uniformCubeMeasure) :
    l2BochnerNorm (f - g) ≤ l2BochnerNorm f + l2BochnerNorm g := by
  rw [sub_eq_add_neg]
  simpa only [l2BochnerNorm_neg] using l2BochnerNorm_add_le hf hg.neg

/-- Subadditivity of `l2BochnerNorm` for differences of continuous functions. -/
theorem l2BochnerNorm_sub_le_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f g : UnitCubeInf → V} (hf : Continuous f) (hg : Continuous g) :
    l2BochnerNorm (f - g) ≤ l2BochnerNorm f + l2BochnerNorm g :=
  l2BochnerNorm_sub_le (memLp_of_continuous hf 2) (memLp_of_continuous hg 2)

/-- Positive homogeneity of `l2BochnerNorm` under scalar multiplication. -/
theorem l2BochnerNorm_const_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (f : UnitCubeInf → V) :
    l2BochnerNorm (fun y ↦ a • f y) = |a| * l2BochnerNorm f := by
  have hrew : (fun y : UnitCubeInf ↦ ‖a • f y‖ ^ 2) = fun y ↦ a ^ 2 * ‖f y‖ ^ 2 := by
    ext y; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [l2BochnerNorm_def, l2BochnerNorm_def, hrew, integral_const_mul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- The `ν`-th Bochner Legendre coefficient `c_ν = ∫_U Ψ_ν(y) • f(y) dϱ(y) ∈ V` (`\label{f_exp}`).
-/
noncomputable def legendreCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : UnitCubeInf → V) (ν : ℕ →₀ ℕ) : V :=
  ∫ y : UnitCubeInf, legendreMultiCube ν y • f y ∂uniformCubeMeasure

theorem legendreCoeff_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : UnitCubeInf → V) (ν : ℕ →₀ ℕ) :
    legendreCoeff f ν = ∫ y : UnitCubeInf, legendreMultiCube ν y • f y ∂uniformCubeMeasure := rfl

/-- Finite Legendre partial sum `f_S(y) = ∑_{ν ∈ S} Ψ_ν(y) • c_ν` (`\label{f-S-def}`). -/
noncomputable def legendrePartialSum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → V) (y : UnitCubeInf) : V :=
  ∑ ν ∈ S, legendreMultiCube ν y • c ν

theorem legendrePartialSum_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → V) (y : UnitCubeInf) :
    legendrePartialSum S c y = ∑ ν ∈ S, legendreMultiCube ν y • c ν := rfl

@[fun_prop]
theorem continuous_legendrePartialSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → V) : Continuous (legendrePartialSum S c) :=
  continuous_finsetSum S fun ν _ ↦ (continuous_legendreMultiCube ν).smul continuous_const

/-- Orthonormality recovers coefficients of any finite Legendre partial sum:
`legendreCoeff (legendrePartialSum S c) ν = if ν ∈ S then c ν else 0`. -/
theorem legendreCoeff_legendrePartialSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → V) (ν : ℕ →₀ ℕ) :
    legendreCoeff (legendrePartialSum S c) ν = if ν ∈ S then c ν else 0 := by
  classical
  rw [legendreCoeff_def]
  have hrew : (fun y : UnitCubeInf ↦ legendreMultiCube ν y • legendrePartialSum S c y) =
      fun y ↦ ∑ μ ∈ S, (legendreMultiCube ν y * legendreMultiCube μ y) • c μ := by
    ext y
    rw [legendrePartialSum_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (mul_smul _ _ _).symm
  have hint_term : ∀ μ ∈ S, Integrable
      (fun y : UnitCubeInf ↦ (legendreMultiCube ν y * legendreMultiCube μ y) • c μ)
      uniformCubeMeasure := fun μ _ ↦
    integrable_of_continuous (((continuous_legendreMultiCube ν).mul
      (continuous_legendreMultiCube μ)).smul continuous_const)
  rw [hrew, integral_finsetSum S hint_term]
  have hterm : ∀ μ ∈ S, ∫ y : UnitCubeInf,
        (legendreMultiCube ν y * legendreMultiCube μ y) • c μ ∂uniformCubeMeasure =
      if ν = μ then c μ else 0 := fun μ _ ↦ by
    rw [integral_smul_const, integral_legendreMultiCube_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hν : ν ∈ S
  · rw [ite_eq_left hν, Finset.sum_eq_single ν (fun _ _ h ↦ ite_eq_right (Ne.symm h))
      (fun h ↦ absurd hν h), ite_eq_left rfl]
  · rw [ite_eq_right hν]
    exact Finset.sum_eq_zero fun μ hμ ↦ ite_eq_right (fun h : ν = μ ↦ hν (h ▸ hμ))

/-- Finite Parseval identity for `legendrePartialSum` in any real inner product space `V`. -/
theorem l2BochnerNorm_legendrePartialSum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → V) :
    ∫ y : UnitCubeInf, ‖legendrePartialSum S c y‖ ^ 2 ∂uniformCubeMeasure =
      ∑ ν ∈ S, ‖c ν‖ ^ 2 := by
  classical
  have hexpand : (fun y : UnitCubeInf ↦ ‖legendrePartialSum S c y‖ ^ 2) =
      fun y ↦ ∑ ν ∈ S, ∑ μ ∈ S,
        (legendreMultiCube ν y * legendreMultiCube μ y) * ⟪c ν, c μ⟫ := by
    ext y
    rw [← real_inner_self_eq_norm_sq, legendrePartialSum_def, sum_inner]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint : ∀ ν μ : ℕ →₀ ℕ, Integrable
      (fun y : UnitCubeInf ↦ (legendreMultiCube ν y * legendreMultiCube μ y) * ⟪c ν, c μ⟫)
      uniformCubeMeasure := fun ν μ ↦
    integrable_of_continuous (((continuous_legendreMultiCube ν).mul
      (continuous_legendreMultiCube μ)).mul continuous_const)
  rw [hexpand, integral_finsetSum S fun ν _ ↦ integrable_finsetSum S fun μ _ ↦ hint ν μ]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [integral_finsetSum S fun μ _ ↦ hint ν μ]
  have hterm : ∀ μ ∈ S, ∫ y : UnitCubeInf,
        (legendreMultiCube ν y * legendreMultiCube μ y) * ⟪c ν, c μ⟫ ∂uniformCubeMeasure =
      if ν = μ then ‖c ν‖ ^ 2 else 0 := fun μ _ ↦ by
    rw [integral_mul_const, integral_legendreMultiCube_mul]
    split_ifs with h
    · subst h; rw [one_mul, real_inner_self_eq_norm_sq]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single ν
    (fun _ _ h ↦ ite_eq_right (Ne.symm h)) (fun h ↦ absurd hν h), ite_eq_left rfl]

/-! #### Stone–Weierstrass Density of the Multivariate Legendre Span in `C(UnitCubeInf, ℝ)` -/

private lemma exists_poly_eq_sum_legendre1D (p : Polynomial ℝ) :
    ∃ (n : ℕ) (a : ℕ → ℝ), ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range n, a k * legendre1D k x := by
  suffices h : ∀ (n : ℕ) (p : Polynomial ℝ), p.degree < (n : WithBot ℕ) →
      ∃ a : ℕ → ℝ, ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range n, a k * legendre1D k x by
    obtain ⟨a, ha⟩ := h (p.natDegree + 1) p (by
      by_cases hp : p = 0
      · simp [hp]
      · rw [Polynomial.degree_eq_natDegree hp]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _))
    exact ⟨p.natDegree + 1, a, ha⟩
  intro n; induction n with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by
      by_contra hne; rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp; omega
    exact ⟨fun _ ↦ 0, fun x ↦ by simp [hp0]⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.degree < (n : WithBot ℕ)
    · obtain ⟨a, ha⟩ := ih p hlt
      refine ⟨fun k ↦ if k < n then a k else 0, fun x ↦ ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_right (lt_irrefl n), zero_mul, add_zero, ha x]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]
    · have hp0 : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = n := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp hlt
        have h1 : p.natDegree < n + 1 := Nat.cast_lt.mp hp
        have h2 : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let Pn : Polynomial ℝ := (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)
      have hPn_deg : Pn.natDegree = n := PaperLib.Polynomial.natDegree_map_legendre n
      have hlc_ne : Pn.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
        have h1 : Pn.eval 1 = 1 := by simp [Pn, Polynomial.eval_map]
        rw [h0, Polynomial.eval_zero] at h1; norm_num at h1
      let α : ℝ := p.leadingCoeff / Pn.leadingCoeff
      let q : Polynomial ℝ := p - Polynomial.C α * Pn
      have hq_lt : q.degree < (n : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
          refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
            (max_le hdeg.le ((Polynomial.natDegree_C_mul_le _ _).trans hPn_deg.le))) fun heq ↦ ?_
          apply Polynomial.leadingCoeff_ne_zero.mpr hq0
          rw [Polynomial.leadingCoeff, heq]
          simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rw [show p.coeff n = p.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree],
            show Pn.coeff n = Pn.leadingCoeff by rw [← hPn_deg, Polynomial.coeff_natDegree]]
          dsimp only [α]; field_simp [hlc_ne]; ring
      obtain ⟨a, ha⟩ := ih q hq_lt
      let β : ℝ := α / Real.sqrt (2 * (n : ℝ) + 1)
      refine ⟨fun k ↦ if k < n then a k else β, fun x ↦ ?_⟩
      rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_right (lt_irrefl n)]
      have hhead :
          ∑ k ∈ Finset.range n, (if k < n then a k else β) * legendre1D k x = q.eval x := by
        rw [ha x]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]
      have hsqrt : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hlast : β * legendre1D n x = α * Pn.eval x := by
        rw [legendre1D_eq_sqrt_mul_eval_map]; dsimp only [β, Pn]; field_simp [hsqrt]
      rw [hhead, hlast]
      simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

private lemma exists_legendre1D_mul_eq_sum (k l : ℕ) :
    ∃ (n : ℕ) (a : ℕ → ℝ), ∀ x : ℝ,
      legendre1D k x * legendre1D l x = ∑ m ∈ Finset.range n, a m * legendre1D m x := by
  let P : Polynomial ℝ :=
    (Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) *
      (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)) *
    (Polynomial.C (Real.sqrt (2 * (l : ℝ) + 1)) *
      (PaperLib.Polynomial.legendre l).map (algebraMap ℚ ℝ))
  obtain ⟨n, a, ha⟩ := exists_poly_eq_sum_legendre1D P
  refine ⟨n, a, fun x ↦ ?_⟩
  rw [← ha x]
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, legendre1D_eq_sqrt_mul_eval_map]

private noncomputable def legendreMultiCubeCont (ν : ℕ →₀ ℕ) : C(UnitCubeInf, ℝ) :=
  ⟨legendreMultiCube ν, continuous_legendreMultiCube ν⟩

private lemma legendreMultiCube_add_single {τ : ℕ →₀ ℕ} {j m : ℕ} (hjτ : j ∉ τ.support)
    (y : UnitCubeInf) :
    legendreMultiCube (τ + Finsupp.single j m) y =
      legendreMultiCube τ y * legendre1D m (y j : ℝ) := by
  classical
  have hsub_add : (τ + Finsupp.single j m).support ⊆ insert j τ.support := fun k hk ↦ by
    by_cases hkj : k = j
    · subst hkj; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by
        rw [Finsupp.mem_support_iff] at hk ⊢; simpa [Finsupp.single_eq_of_ne hkj] using hk)
  rw [legendreMultiCube_def, legendreMulti_eq_prod_of_subset hsub_add, Finset.prod_insert hjτ,
    legendreMultiCube_def, legendreMulti_def,
    show (τ + Finsupp.single j m) j = m by simp [Finsupp.notMem_support_iff.mp hjτ],
    unitCubeToReal_apply, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hval : (τ + Finsupp.single j m) k = τ k := by
    simp [Finsupp.single_eq_of_ne (fun h : k = j ↦ hjτ (h ▸ hk))]
  rw [hval]

private lemma legendreMultiCubeCont_mul_mem_span (ν μ : ℕ →₀ ℕ) :
    legendreMultiCubeCont ν * legendreMultiCubeCont μ ∈
      Submodule.span ℝ (Set.range legendreMultiCubeCont) := by
  classical
  have hprod_span : ∀ (t : Finset ℕ),
      ∃ (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → ℝ), (∀ τ ∈ S, τ.support ⊆ t) ∧
        ∀ y : UnitCubeInf,
          (∏ i ∈ t, (legendre1D (ν i) (y i : ℝ) * legendre1D (μ i) (y i : ℝ))) =
            ∑ τ ∈ S, c τ * legendreMultiCube τ y := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      exact ⟨{0}, fun _ ↦ 1, fun τ hτ ↦ by simp [Finset.mem_singleton.mp hτ], fun _ ↦ by simp⟩
    | @insert j t hj ih =>
      obtain ⟨S, c, hS_sub, hS_eq⟩ := ih
      obtain ⟨n, a, ha⟩ := exists_legendre1D_mul_eq_sum (ν j) (μ j)
      let S' := (S ×ˢ Finset.range n).image (fun p ↦ p.1 + Finsupp.single j p.2)
      have hinj : Set.InjOn (fun p : (ℕ →₀ ℕ) × ℕ ↦ p.1 + Finsupp.single j p.2)
          ((S ×ˢ Finset.range n : Finset ((ℕ →₀ ℕ) × ℕ)) : Set ((ℕ →₀ ℕ) × ℕ)) := by
        rintro ⟨τ₁, m₁⟩ h₁ ⟨τ₂, m₂⟩ h₂ heq
        have hj₁ : τ₁ j = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hj (hS_sub τ₁ (Finset.mem_product.mp h₁).1 h)
        have hj₂ : τ₂ j = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hj (hS_sub τ₂ (Finset.mem_product.mp h₂).1 h)
        refine Prod.ext ?_ (by simpa [hj₁, hj₂] using DFunLike.congr_fun heq j)
        ext k
        by_cases hk : k = j
        · subst hk; rw [hj₁, hj₂]
        · simpa [Finsupp.single_eq_of_ne hk] using DFunLike.congr_fun heq k
      refine ⟨S', fun σ ↦ c (σ.erase j) * a (σ j), ?_, fun y ↦ ?_⟩
      · intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨⟨τ, m⟩, htm, rfl⟩
        intro k hk
        by_cases hkj : k = j
        · exact hkj ▸ Finset.mem_insert_self j t
        · exact Finset.mem_insert_of_mem (hS_sub τ (Finset.mem_product.mp htm).1 (by
            rw [Finsupp.mem_support_iff] at hk ⊢; simpa [Finsupp.single_eq_of_ne hkj] using hk))
      · rw [Finset.prod_insert hj, hS_eq y, ha (y j : ℝ)]
        have hsum_prod : (∑ m ∈ Finset.range n, a m * legendre1D m (y j : ℝ)) *
              (∑ τ ∈ S, c τ * legendreMultiCube τ y) =
            ∑ p ∈ S ×ˢ Finset.range n,
              (c p.1 * a p.2) * legendreMultiCube (p.1 + Finsupp.single j p.2) y := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [legendreMultiCube_add_single (fun h ↦ hj (hS_sub τ hτ h)) y]; ring
        rw [hsum_prod, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpj : p.1 j = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hj (hS_sub p.1 (Finset.mem_product.mp hp).1 h)
        have herase : (p.1 + Finsupp.single j p.2).erase j = p.1 := by
          ext k; by_cases hk : k = j; · subst hk; simp [hpj]
          · simp [Finsupp.erase_ne hk]
        simp only [herase, show (p.1 + Finsupp.single j p.2) j = p.2 by simp [hpj]]
  let s : Finset ℕ := ν.support ∪ μ.support
  obtain ⟨S, c, _, hS_eq⟩ := hprod_span s
  have heq : legendreMultiCubeCont ν * legendreMultiCubeCont μ =
      ∑ τ ∈ S, c τ • legendreMultiCubeCont τ := by
    ext y
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, legendreMultiCubeCont, ContinuousMap.coe_mk]
    rw [legendreMultiCube_def, legendreMultiCube_def,
      legendreMulti_eq_prod_of_subset (Finset.subset_union_left : ν.support ⊆ s),
      legendreMulti_eq_prod_of_subset (Finset.subset_union_right : μ.support ⊆ s),
      ← Finset.prod_mul_distrib]
    simpa only [unitCubeToReal_apply] using hS_eq y
  rw [heq]
  exact Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩)

private noncomputable def legendreSubalgebra : Subalgebra ℝ C(UnitCubeInf, ℝ) where
  carrier := (Submodule.span ℝ (Set.range legendreMultiCubeCont) : Set C(UnitCubeInf, ℝ))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := by
    have h1 : (1 : C(UnitCubeInf, ℝ)) = legendreMultiCubeCont 0 := by
      ext y; simp [legendreMultiCubeCont]
    exact h1 ▸ Submodule.subset_span ⟨0, rfl⟩
  mul_mem' {f g} hf hg := by
    change f * g ∈ Submodule.span ℝ (Set.range legendreMultiCubeCont)
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨ν, rfl⟩
      induction hg using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨μ, rfl⟩
        exact legendreMultiCubeCont_mul_mem_span ν μ
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul a z _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul a x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih
  algebraMap_mem' r := by
    have h1 : algebraMap ℝ C(UnitCubeInf, ℝ) r = r • legendreMultiCubeCont 0 := by
      ext y; simp [legendreMultiCubeCont]
    exact h1 ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)

/-- **Stone–Weierstrass density of the multivariate Legendre span**: the `ℝ`-linear span of
`{⟨legendreMultiCube ν, continuous_legendreMultiCube ν⟩ | ν : ℕ →₀ ℕ}` is dense in
`C(UnitCubeInf, ℝ)`. -/
theorem dense_span_legendreMultiCube_continuousMap :
    Dense ((Submodule.span ℝ (Set.range
      (fun ν : ℕ →₀ ℕ ↦ (⟨legendreMultiCube ν, continuous_legendreMultiCube ν⟩ :
        C(UnitCubeInf, ℝ)))) : Set C(UnitCubeInf, ℝ))) := by
  have hsep : legendreSubalgebra.SeparatesPoints := by
    intro y₁ y₂ hne
    have hex : ∃ j : ℕ, (y₁ j : ℝ) ≠ (y₂ j : ℝ) := by
      by_contra hall; push Not at hall
      exact hne (funext fun j ↦ Subtype.ext (hall j))
    obtain ⟨j, hj⟩ := hex
    let g : C(UnitCubeInf, ℝ) := legendreMultiCubeCont (Finsupp.single j 1)
    refine ⟨g, ⟨g, Submodule.subset_span ⟨Finsupp.single j 1, rfl⟩, rfl⟩, ?_⟩
    simp only [g, legendreMultiCubeCont, ContinuousMap.coe_mk, legendreMultiCube_single,
      legendre1D_one]
    intro heq
    exact hj (mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' heq)
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    legendreSubalgebra hsep
  intro f
  have hmem : f ∈ (legendreSubalgebra.topologicalClosure : Set C(UnitCubeInf, ℝ)) :=
    htop.symm ▸ trivial
  rw [Subalgebra.topologicalClosure_coe] at hmem
  exact hmem

/-! #### Scalar and Hilbert-Valued Parseval Identities (Sections 4.2–4.3) -/

private lemma integral_sub_legendrePartialSum_sq_real {f : UnitCubeInf → ℝ}
    (hf : MemLp f 2 uniformCubeMeasure) (S : Finset (ℕ →₀ ℕ)) (cHat : (ℕ →₀ ℕ) → ℝ) :
    ∫ y : UnitCubeInf, (f y - legendrePartialSum S cHat y) ^ 2 ∂uniformCubeMeasure =
      (∫ y : UnitCubeInf, (f y) ^ 2 ∂uniformCubeMeasure) -
        ∑ ν ∈ S, (legendreCoeff f ν) ^ 2 +
        ∑ ν ∈ S, (legendreCoeff f ν - cHat ν) ^ 2 := by
  have hcont_p : Continuous (legendrePartialSum S cHat) := continuous_legendrePartialSum S cHat
  have hp_mem : MemLp (legendrePartialSum S cHat) 2 uniformCubeMeasure :=
    memLp_of_continuous hcont_p 2
  have hrew : (fun y : UnitCubeInf ↦ (f y - legendrePartialSum S cHat y) ^ 2) =
      fun y ↦ ((f y) ^ 2 - 2 * (f y * legendrePartialSum S cHat y)) +
        (legendrePartialSum S cHat y) ^ 2 := by
    ext y; ring
  have hcross : ∫ y : UnitCubeInf, f y * legendrePartialSum S cHat y ∂uniformCubeMeasure =
      ∑ ν ∈ S, cHat ν * legendreCoeff f ν := by
    have hr : (fun y : UnitCubeInf ↦ f y * legendrePartialSum S cHat y) =
        fun y ↦ ∑ ν ∈ S, cHat ν * (legendreMultiCube ν y * f y) := by
      ext y
      rw [legendrePartialSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_eq_mul]; ring
    have hint_c : ∀ ν ∈ S, Integrable
        (fun y : UnitCubeInf ↦ cHat ν * (legendreMultiCube ν y * f y)) uniformCubeMeasure :=
      fun ν _ ↦
        ((memLp_of_continuous (continuous_legendreMultiCube ν) 2).integrable_mul hf).const_mul _
    rw [hr, integral_finsetSum S hint_c]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [integral_const_mul, legendreCoeff_def]
    simp only [smul_eq_mul]
  have hp2 : ∫ y : UnitCubeInf, (legendrePartialSum S cHat y) ^ 2 ∂uniformCubeMeasure =
      ∑ ν ∈ S, (cHat ν) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using l2BochnerNorm_legendrePartialSum S cHat
  have hint_f2 : Integrable (fun y : UnitCubeInf ↦ (f y) ^ 2) uniformCubeMeasure := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint_2fp : Integrable (fun y : UnitCubeInf ↦ 2 * (f y * legendrePartialSum S cHat y))
      uniformCubeMeasure :=
    (hf.integrable_mul hp_mem).const_mul 2
  have hint_sub : Integrable
      (fun y : UnitCubeInf ↦ (f y) ^ 2 - 2 * (f y * legendrePartialSum S cHat y))
      uniformCubeMeasure := hint_f2.sub hint_2fp
  have hint_p2 : Integrable (fun y : UnitCubeInf ↦ (legendrePartialSum S cHat y) ^ 2)
      uniformCubeMeasure :=
    integrable_of_continuous (hcont_p.pow 2)
  rw [hrew, integral_add hint_sub hint_p2, integral_sub hint_f2 hint_2fp,
    integral_const_mul, hcross, hp2]
  have halg : ∑ ν ∈ S, (legendreCoeff f ν - cHat ν) ^ 2 =
      (∑ ν ∈ S, (legendreCoeff f ν) ^ 2) - 2 * (∑ ν ∈ S, cHat ν * legendreCoeff f ν) +
        ∑ ν ∈ S, (cHat ν) ^ 2 := by
    have h1 : ∀ ν ∈ S, (legendreCoeff f ν - cHat ν) ^ 2 =
        (legendreCoeff f ν) ^ 2 - 2 * (cHat ν * legendreCoeff f ν) + (cHat ν) ^ 2 := fun _ _ ↦ by
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

private lemma exists_legendrePartialSum_of_mem_span {g : C(UnitCubeInf, ℝ)}
    (hg : g ∈ Submodule.span ℝ (Set.range legendreMultiCubeCont)) :
    ∃ (S : Finset (ℕ →₀ ℕ)) (cHat : (ℕ →₀ ℕ) → ℝ),
      ∀ y : UnitCubeInf, g y = legendrePartialSum S cHat y := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨ν, rfl⟩
    exact ⟨{ν}, fun _ ↦ 1, fun y ↦ by simp [legendreMultiCubeCont, legendrePartialSum_def]⟩
  | zero => exact ⟨∅, fun _ ↦ 0, fun _ ↦ by simp [legendrePartialSum_def]⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨S₁, c₁, h₁⟩ := ih₁
    obtain ⟨S₂, c₂, h₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun ν ↦ (if ν ∈ S₁ then c₁ ν else 0) + (if ν ∈ S₂ then c₂ ν else 0),
      fun y ↦ ?_⟩
    simp only [ContinuousMap.add_apply, h₁ y, h₂ y, legendrePartialSum_def, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun ν _ hν ↦ by simp [hν])]
      exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun ν _ hν ↦ by simp [hν])]
      exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
  | smul a x _ ih =>
    obtain ⟨S, c, h⟩ := ih
    refine ⟨S, fun ν ↦ a * c ν, fun y ↦ ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, h y, legendrePartialSum_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring

private lemma parseval_real {f : UnitCubeInf → ℝ} (hf : MemLp f 2 uniformCubeMeasure) :
    Summable (fun ν : ℕ →₀ ℕ ↦ (legendreCoeff f ν) ^ 2) ∧
      ∫ y : UnitCubeInf, (f y) ^ 2 ∂uniformCubeMeasure =
        ∑' ν : ℕ →₀ ℕ, (legendreCoeff f ν) ^ 2 := by
  have hbessel : ∀ S : Finset (ℕ →₀ ℕ),
      ∑ ν ∈ S, (legendreCoeff f ν) ^ 2 ≤ ∫ y : UnitCubeInf, (f y) ^ 2 ∂uniformCubeMeasure := by
    intro S
    have hpy := integral_sub_legendrePartialSum_sq_real hf S (legendreCoeff f)
    have hnn : 0 ≤ ∫ y : UnitCubeInf, (f y - legendrePartialSum S (legendreCoeff f) y) ^ 2
        ∂uniformCubeMeasure := integral_nonneg fun _ ↦ sq_nonneg _
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at hpy
    linarith
  have hsum : Summable (fun ν : ℕ →₀ ℕ ↦ (legendreCoeff f ν) ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbessel
  refine ⟨hsum, le_antisymm ?_ (hsum.tsum_le_of_sum_le hbessel)⟩
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (∫ y : UnitCubeInf, (f y) ^ 2 ∂uniformCubeMeasure) -
    ∑' ν : ℕ →₀ ℕ, (legendreCoeff f ν) ^ 2
  have hε : 0 < ε := sub_pos.mpr hlt
  have hδ : 0 < Real.sqrt (ε / 2) / 2 := by positivity
  have : TopologicalSpace.MetrizableSpace UnitCubeInf := metrizableSpace_unitCubeInf
  have : uniformCubeMeasure.WeaklyRegular :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace uniformCubeMeasure).weaklyRegular_of_finite
  have hdense := ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) uniformCubeMeasure ℝ
    ENNReal.ofNat_ne_top
  obtain ⟨g₀, hg₀⟩ := hdense.exists_dist_lt (hf.toLp f) hδ
  have hmem := dense_span_legendreMultiCube_continuousMap g₀
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, hg_span, hg_dist⟩ := hmem (Real.sqrt (ε / 2) / 2) hδ
  obtain ⟨S, cHat, hg_eq⟩ := exists_legendrePartialSum_of_mem_span hg_span
  have hmem_sub : MemLp (fun y ↦ f y - g₀ y) 2 uniformCubeMeasure :=
    hf.sub (memLp_of_continuous g₀.continuous 2)
  have hfg₀_l2 : l2BochnerNorm (fun y ↦ f y - g₀ y) < Real.sqrt (ε / 2) / 2 := by
    have hg₀_lp : (memLp_of_continuous g₀.continuous 2).toLp g₀ =
        ContinuousMap.toLp (E := ℝ) 2 uniformCubeMeasure ℝ g₀ := by
      rw [← MemLp.toLp_congr (memLp_of_continuous g₀.continuous 2)
        (memLp_of_continuous g₀.continuous 2) (Eventually.of_forall fun _ ↦ rfl)]
      ext1
      exact (MemLp.coeFn_toLp (memLp_of_continuous g₀.continuous 2)).trans
        (ContinuousMap.coeFn_toLp (p := 2) (μ := uniformCubeMeasure) (𝕜 := ℝ) g₀).symm
    have hcoe : (fun y ↦ f y - g₀ y) =ᵐ[uniformCubeMeasure]
        ⇑(hf.toLp f - ContinuousMap.toLp (E := ℝ) 2 uniformCubeMeasure ℝ g₀) := by
      rw [← hg₀_lp, ← MemLp.toLp_sub hf (memLp_of_continuous g₀.continuous 2)]
      exact (MemLp.coeFn_toLp hmem_sub).symm
    have hl2_eq : l2BochnerNorm (fun y ↦ f y - g₀ y) =
        ‖hf.toLp f - ContinuousMap.toLp (E := ℝ) 2 uniformCubeMeasure ℝ g₀‖ := by
      rw [l2BochnerNorm_eq_eLpNorm hmem_sub, Lp.norm_def, eLpNorm_congr_ae hcoe]
    rw [hl2_eq, ← dist_eq_norm]
    exact hg₀
  have hgg₀_l2 : l2BochnerNorm (fun y ↦ g₀ y - g y) ≤ Real.sqrt (ε / 2) / 2 := by
    refine l2BochnerNorm_le_of_norm_le hδ.le fun y ↦ ?_
    have hle := (g₀ - g).norm_coe_le_norm y
    have hd : ‖g₀ - g‖ < Real.sqrt (ε / 2) / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hg_dist
    exact hle.trans hd.le
  have hfg_l2 : l2BochnerNorm (fun y ↦ f y - legendrePartialSum S cHat y) < Real.sqrt (ε / 2) := by
    have hsplit : (fun y ↦ f y - legendrePartialSum S cHat y) =
        (fun y ↦ f y - g₀ y) + (⇑g₀ - ⇑g) := by
      ext y; simp [hg_eq y]
    have htri := l2BochnerNorm_add_le hmem_sub
      (memLp_of_continuous (g₀.continuous.sub g.continuous) 2)
    rw [← hsplit] at htri
    rw [show (⇑g₀ - ⇑g) = fun y ↦ g₀ y - g y from rfl] at htri
    linarith
  have hdiff_le : ∫ y : UnitCubeInf, (f y - legendrePartialSum S cHat y) ^ 2
      ∂uniformCubeMeasure ≤ ε / 2 := by
    have h1 := pow_le_pow_left₀ (l2BochnerNorm_nonneg _) hfg_l2.le 2
    rw [l2BochnerNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (half_pos hε).le] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hpy := integral_sub_legendrePartialSum_sq_real hf S cHat
  have hS_le : ∑ ν ∈ S, (legendreCoeff f ν) ^ 2 ≤ ∑' ν : ℕ →₀ ℕ, (legendreCoeff f ν) ^ 2 :=
    hsum.sum_le_tsum S fun _ _ ↦ sq_nonneg _
  have hsq_nn : 0 ≤ ∑ ν ∈ S, (legendreCoeff f ν - cHat ν) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma legendreCoeff_inner_comm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) (v : V) (ν : ℕ →₀ ℕ) :
    legendreCoeff (fun y ↦ ⟪f y, v⟫) ν = ⟪legendreCoeff f ν, v⟫ := by
  let L : V →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.id ℝ V)
  have hL : ∀ x : V, L x = ⟪v, x⟫ := fun _ ↦ rfl
  have hint : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y) uniformCubeMeasure :=
    (MemLp.smul (memLp_of_continuous (continuous_legendreMultiCube ν) 2) hf).integrable le_rfl
  have hcomm := L.integral_comp_comm hint
  simp only [hL, real_inner_smul_right, legendreCoeff_def, smul_eq_mul] at hcomm ⊢
  calc ∫ y : UnitCubeInf, legendreMultiCube ν y * ⟪f y, v⟫ ∂uniformCubeMeasure
      = ∫ y : UnitCubeInf, legendreMultiCube ν y * ⟪v, f y⟫ ∂uniformCubeMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [real_inner_comm]
    _ = ⟪v, ∫ y : UnitCubeInf, legendreMultiCube ν y • f y ∂uniformCubeMeasure⟫ := hcomm
    _ = ⟪∫ y : UnitCubeInf, legendreMultiCube ν y • f y ∂uniformCubeMeasure, v⟫ :=
        real_inner_comm _ _

private lemma countable_of_hilbertBasis_separable {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι ℝ E) :
    Countable ι := by
  have horth : Orthonormal ℝ b := b.orthonormal
  let U : ι → Set E := fun i ↦ Metric.ball (b i) (1 / 2)
  refine Pairwise.countable_of_isOpen_disjoint (s := U) ?_ (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hdist : dist (b i) (b j) = Real.sqrt 2 := by
    rw [dist_eq_norm]
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, horth.1 i, horth.1 j, horth.2 hij]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg (b i - b j)), hsq]
  have htri : dist (b i) (b j) < 1 := by
    calc dist (b i) (b j) ≤ dist (b i) x + dist x (b j) := dist_triangle _ _ _
      _ = dist x (b i) + dist x (b j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hxi) (Metric.mem_ball.mp hxj)
      _ = 1 := by norm_num
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

private lemma tsum_sq_inner_hilbertBasis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i : ι ↦ ⟪x, b i⟫ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i ↦ ?_
  rw [real_inner_comm (b i) x, sq]

private lemma parseval_hilbert_core {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) :
    Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) ∧
      ∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure =
        ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 := by
  obtain ⟨t, ht_sep, ht_ae⟩ := hf.aestronglyMeasurable.isSeparable_ae_range
  let W : Submodule ℝ V := (Submodule.span ℝ t).topologicalClosure
  have hW_closed : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_sep : TopologicalSpace.IsSeparable (W : Set V) := ht_sep.span.closure
  have : TopologicalSpace.SeparableSpace W := hW_sep.separableSpace
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ W
  have : Countable ι := countable_of_hilbertBasis_separable b
  have hf_mem : ∀ᵐ y ∂uniformCubeMeasure, f y ∈ W := by
    filter_upwards [ht_ae] with y hy
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hy)
  have hc_mem : ∀ ν : ℕ →₀ ℕ, legendreCoeff f ν ∈ W := fun ν ↦ by
    have hproj : W.starProjection (legendreCoeff f ν) = legendreCoeff f ν := by
      have hint : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y)
          uniformCubeMeasure :=
        (MemLp.smul (memLp_of_continuous (continuous_legendreMultiCube ν) 2) hf).integrable le_rfl
      have hcomm := W.starProjection.integral_comp_comm hint
      rw [legendreCoeff_def, ← hcomm]
      refine integral_congr_ae ?_
      filter_upwards [hf_mem] with y hy
      exact (Submodule.starProjection_eq_self_iff).mpr (W.smul_mem _ hy)
    exact (Submodule.starProjection_eq_self_iff).mp hproj
  have hENN_int : ENNReal.ofReal (∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure) =
      ∑' ν : ℕ →₀ ℕ, ENNReal.ofReal (‖legendreCoeff f ν‖ ^ 2) := by
    have hint_f2 : Integrable (fun y : UnitCubeInf ↦ ‖f y‖ ^ 2) uniformCubeMeasure := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rw [ofReal_integral_eq_lintegral_ofReal hint_f2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hae_enn : (fun y : UnitCubeInf ↦ ENNReal.ofReal (‖f y‖ ^ 2)) =ᵐ[uniformCubeMeasure]
        fun y ↦ ∑' k : ι, ENNReal.ofReal (⟪f y, (b k : V)⟫ ^ 2) := by
      filter_upwards [hf_mem] with y hy
      have hs : HasSum (fun k : ι ↦ ⟪f y, (b k : V)⟫ ^ 2) (‖f y‖ ^ 2) :=
        tsum_sq_inner_hilbertBasis b ⟨f y, hy⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable, hs.tsum_eq]
    rw [lintegral_congr_ae hae_enn]
    have hk_mem : ∀ k : ι, MemLp (fun y : UnitCubeInf ↦ ⟪f y, (b k : V)⟫) 2 uniformCubeMeasure :=
      fun k ↦ by
        have h : MemLp (fun y : UnitCubeInf ↦ ⟪(b k : V), f y⟫) 2 uniformCubeMeasure :=
          (innerSL ℝ (b k : V)).comp_memLp' hf
        simpa only [real_inner_comm] using h
    have hmeas_k : ∀ k : ι, AEMeasurable
        (fun y : UnitCubeInf ↦ ENNReal.ofReal (⟪f y, (b k : V)⟫ ^ 2)) uniformCubeMeasure :=
      fun k ↦
        ((hk_mem k).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_tsum hmeas_k]
    have hinner_eq : ∀ k : ι,
        ∫⁻ y : UnitCubeInf, ENNReal.ofReal (⟪f y, (b k : V)⟫ ^ 2) ∂uniformCubeMeasure =
          ∑' ν : ℕ →₀ ℕ, ENNReal.ofReal (⟪legendreCoeff f ν, (b k : V)⟫ ^ 2) := fun k ↦ by
      have hk2_int : Integrable (fun y : UnitCubeInf ↦ ⟪f y,
        (b k : V)⟫ ^ 2) uniformCubeMeasure := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (hk_mem k).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      rw [← ofReal_integral_eq_lintegral_ofReal hk2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      obtain ⟨hs_k, heq_k⟩ := parseval_real (hk_mem k)
      rw [heq_k, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs_k]
      exact tsum_congr fun ν ↦ by rw [legendreCoeff_inner_comm hf (b k : V) ν]
    simp_rw [hinner_eq]
    rw [tsum_comm]
    refine tsum_congr fun ν ↦ ?_
    have hs : HasSum (fun k : ι ↦ ⟪legendreCoeff f ν, (b k : V)⟫ ^ 2) (‖legendreCoeff f ν‖ ^ 2) :=
      tsum_sq_inner_hilbertBasis b ⟨legendreCoeff f ν, hc_mem ν⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable, hs.tsum_eq]
  have hsum_enn_ne_top : ∑' ν : ℕ →₀ ℕ, ENNReal.ofReal (‖legendreCoeff f ν‖ ^ 2) ≠ ⊤ := by
    rw [← hENN_int]; exact ENNReal.ofReal_ne_top
  have hsummable : Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) :=
    ENNReal.summable_toReal hsum_enn_ne_top |>.congr fun ν ↦
      ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hsummable, ?_⟩
  have heq := congrArg ENNReal.toReal hENN_int
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsummable,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)] at heq
  exact heq

/-- Square-summability of the Bochner Legendre coefficients of any `f ∈ L^2_ϱ(U; V)` into a
real Hilbert space `V`. -/
theorem summable_norm_sq_legendreCoeff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) :
    Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) :=
  (parseval_hilbert_core hf).1

/-- Square-summability of the Bochner Legendre coefficients of any continuous Hilbert-valued
function `f : UnitCubeInf → V`. -/
theorem summable_norm_sq_legendreCoeff_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V} (hf : Continuous f) :
    Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) :=
  summable_norm_sq_legendreCoeff (memLp_of_continuous hf 2)

/-- **Hilbert-valued Parseval identity** (`\label{Parseval}`): for any
`f ∈ L^2_ϱ(U; V)` into a (not necessarily separable) real Hilbert space `V`,
`∫ y, ‖f y‖^2 ∂uniformCubeMeasure = ∑' ν, ‖legendreCoeff f ν‖^2`. -/
theorem parseval_legendre {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) :
    ∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure =
      ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 :=
  (parseval_hilbert_core hf).2

/-- **Hilbert-valued Parseval identity** for continuous `f : UnitCubeInf → V`. -/
theorem parseval_legendre_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V} (hf : Continuous f) :
    ∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure =
      ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 :=
  parseval_legendre (memLp_of_continuous hf 2)

private lemma legendreCoeff_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : UnitCubeInf → V} (hf : MemLp f 2 uniformCubeMeasure)
    (hg : MemLp g 2 uniformCubeMeasure) (ν : ℕ →₀ ℕ) :
    legendreCoeff (fun y ↦ f y - g y) ν = legendreCoeff f ν - legendreCoeff g ν := by
  rw [legendreCoeff_def, legendreCoeff_def, legendreCoeff_def]
  have hrew : (fun y : UnitCubeInf ↦ legendreMultiCube ν y • (f y - g y)) =
      fun y ↦ legendreMultiCube ν y • f y - legendreMultiCube ν y • g y := by
    ext y; exact smul_sub _ _ _
  have hψ : MemLp (legendreMultiCube ν) 2 uniformCubeMeasure :=
    memLp_of_continuous (continuous_legendreMultiCube ν) 2
  have hint_f : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y)
      uniformCubeMeasure :=
    (MemLp.smul hψ hf).integrable le_rfl
  have hint_g : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • g y)
      uniformCubeMeasure :=
    (MemLp.smul hψ hg).integrable le_rfl
  rw [hrew, integral_sub hint_f hint_g]

/-- **Pythagorean error identity** for arbitrary finite Legendre approximations
`legendrePartialSum S cHat` of `f ∈ L^2_ϱ(U; V)`:
`∫ ‖f - f̂_S‖^2 dϱ = ∑_{ν ∈ S} ‖c_ν - ĉ_ν‖^2 + ∑_{ν ∉ S} ‖c_ν‖^2`. -/
theorem l2BochnerNorm_sub_legendrePartialSum_pythagoras {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) (S : Finset (ℕ →₀ ℕ)) (cHat : (ℕ →₀ ℕ) → V) :
    ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S cHat y‖ ^ 2 ∂uniformCubeMeasure =
      (∑ ν ∈ S, ‖legendreCoeff f ν - cHat ν‖ ^ 2) +
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 := by
  classical
  have hp_mem : MemLp (legendrePartialSum S cHat) 2 uniformCubeMeasure :=
    memLp_of_continuous (continuous_legendrePartialSum S cHat) 2
  have hdiff_mem : MemLp (fun y : UnitCubeInf ↦ f y - legendrePartialSum S cHat y) 2
      uniformCubeMeasure := hf.sub hp_mem
  rw [parseval_legendre hdiff_mem]
  have hcoeff : ∀ ν : ℕ →₀ ℕ,
      ‖legendreCoeff (fun y ↦ f y - legendrePartialSum S cHat y) ν‖ ^ 2 =
        (if ν ∈ S then ‖legendreCoeff f ν - cHat ν‖ ^ 2 else 0) +
          (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) := fun ν ↦ by
    rw [legendreCoeff_sub hf hp_mem ν, legendreCoeff_legendrePartialSum]
    by_cases hν : ν ∈ S <;> simp [hν]
  simp_rw [hcoeff]
  have hs1 : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then ‖legendreCoeff f ν - cHat ν‖ ^ 2 else 0 :=
    summable_of_ne_finset_zero (s := S) fun ν hν ↦ ite_eq_right hν
  have hs2 : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
    (summable_norm_sq_legendreCoeff hf).of_nonneg_of_le
      (fun ν ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (fun ν ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  rw [hs1.tsum_add hs2, tsum_eq_sum (s := S) (fun ν hν ↦ ite_eq_right hν)]
  congr 1
  exact Finset.sum_congr rfl fun ν hν ↦ ite_eq_left hν

/-- Continuous specialization of `l2BochnerNorm_sub_legendrePartialSum_pythagoras`. -/
theorem l2BochnerNorm_sub_legendrePartialSum_pythagoras_of_continuous {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : Continuous f) (S : Finset (ℕ →₀ ℕ)) (cHat : (ℕ →₀ ℕ) → V) :
    ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S cHat y‖ ^ 2 ∂uniformCubeMeasure =
      (∑ ν ∈ S, ‖legendreCoeff f ν - cHat ν‖ ^ 2) +
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
  l2BochnerNorm_sub_legendrePartialSum_pythagoras (memLp_of_continuous hf 2) S cHat

/-- Exact tail error formula (`\label{Parseval}`):
`∫ ‖f - f_S‖^2 dϱ = ∑_{ν ∉ S} ‖c_ν‖^2` for the truncated Legendre expansion `f_S` of
`f ∈ L^2_ϱ(U; V)`. -/
theorem l2BochnerNorm_sub_legendrePartialSum_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) (S : Finset (ℕ →₀ ℕ)) :
    ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S (legendreCoeff f) y‖ ^ 2 ∂uniformCubeMeasure =
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 := by
  rw [l2BochnerNorm_sub_legendrePartialSum_pythagoras hf S (legendreCoeff f)]
  simp

/-- Continuous specialization of `l2BochnerNorm_sub_legendrePartialSum_sq`. -/
theorem l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : Continuous f) (S : Finset (ℕ →₀ ℕ)) :
    ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S (legendreCoeff f) y‖ ^ 2 ∂uniformCubeMeasure =
      ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
  l2BochnerNorm_sub_legendrePartialSum_sq (memLp_of_continuous hf 2) S

/-- Best `s`-term `L^2_ϱ(U; V)` error characterization (`\label{best-s-term-error}`):
`bestSTermError s 2 (legendreCoeff f)` equals the infimum of `l2BochnerNorm (f - f_S)` over all
finite multi-index sets `S` with `S.card ≤ s`, for any `f ∈ L^2_ϱ(U; V)`. -/
theorem bestSTermError_two_eq_inf_l2 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) (s : ℕ) :
    bestSTermError s 2 (legendreCoeff f) =
      sInf {r : ℝ | ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
        r = l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y)} := by
  classical
  let A : Set ℝ := {r : ℝ | ∃ z : (ℕ →₀ ℕ) → V, (Function.support z).Finite ∧
    (Function.support z).ncard ≤ s ∧ r = (∑' ν, ‖legendreCoeff f ν - z ν‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)}
  let B : Set ℝ := {r : ℝ | ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
    r = l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y)}
  have hB_ne : B.Nonempty :=
    ⟨l2BochnerNorm (fun y ↦ f y - legendrePartialSum ∅ (legendreCoeff f) y),
      ∅, Nat.zero_le s, rfl⟩
  have hB_bdd : BddBelow B := ⟨0, by rintro _ ⟨S, _, rfl⟩; exact l2BochnerNorm_nonneg _⟩
  have hA_ne : A.Nonempty :=
    ⟨(∑' ν, ‖legendreCoeff f ν - (0 : (ℕ →₀ ℕ) → V) ν‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ),
      0, by simp, by simp, rfl⟩
  rw [bestSTermError_def]
  change sInf A = sInf B
  refine le_antisymm ?_ ?_
  · refine le_csInf hB_ne ?_
    rintro r ⟨S, hS, rfl⟩
    have hle := bestSTermError_le_tsum_compl (c := legendreCoeff f) (p := 2) two_pos hS
    rw [bestSTermError_def] at hle
    refine hle.trans_eq ?_
    rw [l2BochnerNorm_def, l2BochnerNorm_sub_legendrePartialSum_sq hf S, Real.sqrt_eq_rpow]
    congr 1
    exact tsum_congr fun ν ↦ by split_ifs <;> [rfl; rw [Real.rpow_two]]
  · refine le_csInf hA_ne ?_
    rintro r ⟨z, hfin, hcard, rfl⟩
    let S : Finset (ℕ →₀ ℕ) := hfin.toFinset
    have hScard : S.card ≤ s := by
      simpa [S, Set.ncard_eq_toFinset_card _ hfin] using hcard
    have hmem : l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y) ∈ B :=
      ⟨S, hScard, rfl⟩
    refine (csInf_le hB_bdd hmem).trans ?_
    rw [l2BochnerNorm_def, l2BochnerNorm_sub_legendrePartialSum_sq hf S, Real.sqrt_eq_rpow]
    have hterm_le : ∀ ν : ℕ →₀ ℕ,
        (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) ≤ ‖legendreCoeff f ν - z ν‖ ^ (2 : ℝ) := by
      intro ν
      rw [Real.rpow_two]
      by_cases hν : ν ∈ S
      · rw [ite_eq_left hν]; exact sq_nonneg _
      · rw [ite_eq_right hν]
        have hz0 : z ν = 0 := by
          by_contra hne
          exact hν (hfin.mem_toFinset.mpr hne)
        rw [hz0, sub_zero]
    have hsum_z : Summable fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν - z ν‖ ^ (2 : ℝ) := by
      have heq : (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν - z ν‖ ^ (2 : ℝ)) =
          (fun ν : ℕ →₀ ℕ ↦ (if ν ∈ S then ‖legendreCoeff f ν - z ν‖ ^ 2 else 0) +
            (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2)) := by
        ext ν
        rw [Real.rpow_two]
        by_cases hν : ν ∈ S
        · simp [hν]
        · have hz0 : z ν = 0 := by
            by_contra hne; exact hν (hfin.mem_toFinset.mpr hne)
          simp [hν, hz0]
      rw [heq]
      refine (summable_of_ne_finset_zero (s := S) fun ν hν ↦ ite_eq_right hν).add ?_
      exact (summable_norm_sq_legendreCoeff hf).of_nonneg_of_le
        (fun ν ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (fun ν ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hsum_S : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
      (summable_norm_sq_legendreCoeff hf).of_nonneg_of_le
        (fun ν ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (fun ν ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    exact Real.rpow_le_rpow (tsum_nonneg fun ν ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (hsum_S.tsum_le_tsum hterm_le hsum_z) (by norm_num)

/-- Continuous specialization of `bestSTermError_two_eq_inf_l2`. -/
theorem bestSTermError_two_eq_inf_l2_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V} (hf : Continuous f) (s : ℕ) :
    bestSTermError s 2 (legendreCoeff f) =
      sInf {r : ℝ | ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
        r = l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y)} :=
  bestSTermError_two_eq_inf_l2 (memLp_of_continuous hf 2) s

end BochnerL2AndParseval

/-! ### 3. Christoffel Function and Oracle Least-Squares Sampling Discretization -/

section ChristoffelAndSampling

/-- The (reciprocal) Christoffel function `K(ℙ_S)(y) = ∑_{ν ∈ S} Ψ_ν(y)^2` (`\label{K-PS}`). -/
noncomputable def christoffelFunc (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) : ℝ :=
  ∑ ν ∈ S, (legendreMultiCube ν y) ^ 2

theorem christoffelFunc_def (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) :
    christoffelFunc S y = ∑ ν ∈ S, (legendreMultiCube ν y) ^ 2 := rfl

theorem christoffelFunc_nonneg (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) :
    0 ≤ christoffelFunc S y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem christoffelFunc_le_weightedCard (S : Finset (ℕ →₀ ℕ)) (y : UnitCubeInf) :
    christoffelFunc S y ≤ Matrix.weightedSupportCard legendreWeight S := by
  rw [christoffelFunc_def, Matrix.weightedSupportCard_def]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_legendreMultiCube_le ν y) 2

theorem christoffelFunc_ones (S : Finset (ℕ →₀ ℕ)) :
    christoffelFunc S (fun _ ↦ ⟨1, by norm_num⟩) = Matrix.weightedSupportCard legendreWeight S := by
  rw [christoffelFunc_def, Matrix.weightedSupportCard_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [legendreMultiCube_ones]

/-- The maximal Christoffel constant `κ(ℙ_S) = sup_{y ∈ U} K(ℙ_S)(y)` (`\label{kappa-PS}`). -/
noncomputable def christoffelSup (S : Finset (ℕ →₀ ℕ)) : ℝ :=
  sSup (Set.range (christoffelFunc S))

theorem christoffelSup_def (S : Finset (ℕ →₀ ℕ)) :
    christoffelSup S = sSup (Set.range (christoffelFunc S)) := rfl

/-- Exact characterization of the maximal Christoffel constant (`\label{kappaPS-char}`):
`κ(ℙ_S) = K(ℙ_S)(1) = ∑_{ν ∈ S} u_ν^2 = |S|_u`. -/
theorem christoffelSup_eq_weightedCard (S : Finset (ℕ →₀ ℕ)) :
    christoffelSup S = Matrix.weightedSupportCard legendreWeight S := by
  rw [christoffelSup_def]
  have hne : (Set.range (christoffelFunc S)).Nonempty :=
    ⟨christoffelFunc S (fun _ ↦ ⟨1, by norm_num⟩), ⟨_, rfl⟩⟩
  have hbdd : BddAbove (Set.range (christoffelFunc S)) :=
    ⟨Matrix.weightedSupportCard legendreWeight S, by
      rintro _ ⟨y, rfl⟩; exact christoffelFunc_le_weightedCard S y⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨y, rfl⟩; exact christoffelFunc_le_weightedCard S y
  · exact christoffelFunc_ones S ▸ le_csSup hbdd ⟨fun _ ↦ ⟨1, by norm_num⟩, rfl⟩

private lemma chernoffUpperRate_half_ge : (1 / 16 : ℝ) ≤ Matrix.chernoffUpperRate (1 / 2) := by
  rw [Matrix.chernoffUpperRate_def]
  have hlog : (3 / 8 : ℝ) ≤ Real.log (3 / 2) := by
    have hexp : Real.exp (3 / 8 : ℝ) ≤ 3 / 2 := by
      have h1 := Real.exp_bound (x := (3 / 8 : ℝ)) (n := 3)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2
      linarith
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog_le
  have h1 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  rw [h1]
  linarith

private lemma rankOne_posSemidef {d : Type*} [Finite d] (v : d → ℝ) :
    (Matrix.of fun a b : d ↦ v a * v b).PosSemidef := by
  have : Fintype d := Fintype.ofFinite d
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext a b; simp [mul_comm]
  · have hq : star x ⬝ᵥ (Matrix.of fun a b : d ↦ v a * v b).mulVec x =
        (∑ a : d, x a * v a) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hq]; exact sq_nonneg _

private lemma rankOne_norm_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (v : d → ℝ) {K : ℝ} (hK : ∑ a : d, (v a) ^ 2 ≤ K) :
    ‖Matrix.of fun a b : d ↦ v a * v b‖ ≤ K := by
  set M : Matrix d d ℝ := Matrix.of fun a b : d ↦ v a * v b
  have hpsd : M.PosSemidef := rankOne_posSemidef v
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  rw [← hpsd.lambdaMax_eq_norm, hsymm.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isSymm_one.smul K).sub hsymm
  · have hcs : (∑ a : d, x a * v a) ^ 2 ≤ (∑ a : d, (x a) ^ 2) * (∑ a : d, (v a) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
    have hq : star x ⬝ᵥ (K • (1 : Matrix d d ℝ) - M).mulVec x =
        K * (∑ a : d, (x a) ^ 2) - (∑ a : d, x a * v a) ^ 2 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      congr 1
      · simp only [dotProduct, sq]
      · simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hq]
    have h1 : (∑ a : d, (x a) ^ 2) * (∑ a : d, (v a) ^ 2) ≤ (∑ a : d, (x a) ^ 2) * K :=
      mul_le_mul_of_nonneg_left hK (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- **Oracle least-squares sampling discretization via Matrix Chernoff** (`\label{samp-comp-LS}`,
`\label{samp-disc}`): for any nonempty finite multi-index set `S`, sample size `m ≥ 1`, and
`0 < ε`, if `m ≥ 16 * |S|_u * log (2 |S| / ε)`, then with probability at least `1 - ε` under
i.i.d. draws `y : Fin m → UnitCubeInf` from `uniformCubeMeasure`, every polynomial
`p = ∑ ν ∈ S, c_ν Ψ_ν` satisfies the two-sided sampling discretization
`(1 / 2) ∑ c_ν^2 ≤ (1 / m) ∑_i (∑_ν c_ν Ψ_ν(y_i))^2 ≤ (3 / 2) ∑ c_ν^2`. -/
theorem sampling_discretization_matrixChernoff {S : Finset (ℕ →₀ ℕ)} (hS : S.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 16 * Matrix.weightedSupportCard legendreWeight S *
      Real.log (2 * (S.card : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤ (Measure.pi (fun _ : Fin m ↦ uniformCubeMeasure)).real
      {y : Fin m → UnitCubeInf | ∀ c : S → ℝ,
        (1 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2) ≤
          (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ≤
          (3 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2)} := by
  classical
  let μm : Measure (Fin m → UnitCubeInf) := Measure.pi (fun _ : Fin m ↦ uniformCubeMeasure)
  have : IsProbabilityMeasure μm := inferInstance
  have : Nonempty S := hS.to_subtype
  let K : ℝ := Matrix.weightedSupportCard legendreWeight S
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hS.card_pos) (card_le_weightedCard_legendreWeight S)
  let Φ : UnitCubeInf → Matrix S S ℝ := fun z ↦
    Matrix.of fun ν μ : S ↦ legendreMultiCube ν.1 z * legendreMultiCube μ.1 z
  have hΦ_cont : Continuous Φ := continuous_pi fun ν ↦ continuous_pi fun μ ↦
    (continuous_legendreMultiCube ν.1).mul (continuous_legendreMultiCube μ.1)
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  let X : Fin m → (Fin m → UnitCubeInf) → Matrix S S ℝ := fun i y ↦ Φ (y i)
  have hX_ind : iIndepFun X μm :=
    ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin m) ↦ Φ) fun _ ↦ hΦ_meas.aemeasurable
  have hX_meas : ∀ i : Fin m, AEMeasurable (X i) μm := fun i ↦
    (hΦ_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX_psd : ∀ i : Fin m, ∀ᵐ y ∂μm, (X i y).PosSemidef := fun i ↦
    Eventually.of_forall fun y ↦ rankOne_posSemidef (fun ν : S ↦ legendreMultiCube ν.1 (y i))
  have hΦ_norm : ∀ z : UnitCubeInf, ‖Φ z‖ ≤ K := fun z ↦
    rankOne_norm_le (fun ν : S ↦ legendreMultiCube ν.1 z) <| by
      rw [show ∑ ν : S, (legendreMultiCube ν.1 z) ^ 2 = christoffelFunc S z by
        rw [christoffelFunc_def, ← Finset.sum_coe_sort S]]
      exact christoffelFunc_le_weightedCard S z
  have hΦ_int : Integrable Φ uniformCubeMeasure :=
    Integrable.of_bound hΦ_cont.aestronglyMeasurable K (Eventually.of_forall hΦ_norm)
  have hΦ_mean : ∫ z : UnitCubeInf, Φ z ∂uniformCubeMeasure = (1 : Matrix S S ℝ) := by
    ext ν μ
    let L : Matrix S S ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M ν μ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcomm : (∫ z : UnitCubeInf, Φ z ∂uniformCubeMeasure) ν μ =
        ∫ z : UnitCubeInf, Φ z ν μ ∂uniformCubeMeasure := (L.integral_comp_comm hΦ_int).symm
    rw [hcomm]
    change ∫ z : UnitCubeInf, legendreMultiCube ν.1 z * legendreMultiCube μ.1 z
        ∂uniformCubeMeasure = (1 : Matrix S S ℝ) ν μ
    rw [integral_legendreMultiCube_mul, Matrix.one_apply]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h, show ν.1 ≠ μ.1 from fun hv ↦ h (Subtype.ext hv)]
  have hX_mean : ∀ i : Fin m, ∫ y, X i y ∂μm = 1 := fun i ↦ by
    have hmap_eq : μm.map (Function.eval i) = uniformCubeMeasure :=
      (measurePreserving_eval (fun _ : Fin m ↦ uniformCubeMeasure) i).map_eq
    have hint_map := integral_map (μ := μm) (φ := Function.eval i) (f := Φ)
      (measurable_pi_apply i).aemeasurable (hmap_eq.symm ▸ hΦ_cont.aestronglyMeasurable)
    rw [hmap_eq] at hint_map; exact hint_map.symm.trans hΦ_mean
  have hmc := Matrix.matrix_chernoff_loewner_avg (d := S) (Ω := Fin m → UnitCubeInf)
    (μ := μm) (M := m) (Nat.pos_of_ne_zero (by omega)) hX_ind hX_meas hX_psd hK_pos
    (fun i ↦ Eventually.of_forall fun y ↦ hΦ_norm (y i)) hX_mean
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have htail_le : 2 * (Fintype.card S : ℝ) *
      Real.exp (-(m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K) ≤ ε := by
    rw [show (Fintype.card S : ℝ) = (S.card : ℝ) by simp]
    have h2s : (0 : ℝ) < 2 * (S.card : ℝ) := by positivity
    have hexp_arg : -(m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K ≤
        -Real.log (2 * (S.card : ℝ) / ε) := by
      have h1 : (m : ℝ) * (1 / 16 : ℝ) ≤ (m : ℝ) * Matrix.chernoffUpperRate (1 / 2) :=
        mul_le_mul_of_nonneg_left chernoffUpperRate_half_ge (Nat.cast_nonneg m)
      have h2 : K * Real.log (2 * (S.card : ℝ) / ε) ≤ (m : ℝ) * (1 / 16 : ℝ) := by
        dsimp only [K]; linarith
      have h3 : Real.log (2 * (S.card : ℝ) / ε) ≤
          (m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K :=
        (le_div_iff₀ hK_pos).mpr (by rw [mul_comm]; exact h2.trans h1)
      linarith [show -(m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K =
        -((m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K) by ring]
    calc 2 * (S.card : ℝ) * Real.exp (-(m : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K)
        ≤ 2 * (S.card : ℝ) * Real.exp (-Real.log (2 * (S.card : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) h2s.le
      _ = 2 * (S.card : ℝ) * (2 * (S.card : ℝ) / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos h2s hε0)]
      _ = ε := by field_simp [h2s.ne', hε0.ne']
  have hsub : {y : Fin m → UnitCubeInf |
      (1 - (1 / 2 : ℝ)) • (1 : Matrix S S ℝ) ≤ (m : ℝ)⁻¹ • ∑ i : Fin m, X i y ∧
      (m : ℝ)⁻¹ • ∑ i : Fin m, X i y ≤ (1 + (1 / 2 : ℝ)) • (1 : Matrix S S ℝ)} ⊆
    {y : Fin m → UnitCubeInf | ∀ c : S → ℝ,
      (1 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2) ≤
        (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ∧
      (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ≤
        (3 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2)} := by
    rintro y ⟨hlo, hhi⟩ c
    set A : Matrix S S ℝ := (m : ℝ)⁻¹ • ∑ i : Fin m, X i y
    have hquad : star c ⬝ᵥ A.mulVec c =
        (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 := by
      simp only [A, star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_div]
      congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, X, Φ, Matrix.of_apply]
      calc ∑ ν : S, c ν * ∑ μ : S,
              (∑ i : Fin m, legendreMultiCube ν.1 (y i) * legendreMultiCube μ.1 (y i)) * c μ
          = ∑ ν : S, ∑ μ : S, ∑ i : Fin m,
              (c ν * legendreMultiCube ν.1 (y i)) * (c μ * legendreMultiCube μ.1 (y i)) :=
            Finset.sum_congr rfl fun ν _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ ν : S, ∑ i : Fin m, ∑ μ : S,
              (c ν * legendreMultiCube ν.1 (y i)) * (c μ * legendreMultiCube μ.1 (y i)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin m, ∑ ν : S, ∑ μ : S,
              (c ν * legendreMultiCube ν.1 (y i)) * (c μ * legendreMultiCube μ.1 (y i)) :=
            Finset.sum_comm
        _ = ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hnorm : star c ⬝ᵥ (1 : Matrix S S ℝ).mulVec c = ∑ ν : S, (c ν) ^ 2 := by
      simp only [star_trivial, Matrix.one_mulVec, dotProduct, sq]
    have hlo_q := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg c
    have hhi_q := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg c
    simp only [RCLike.re_to_real, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hquad, hnorm] at hlo_q hhi_q
    constructor <;> linarith
  have hmono : μm.real {y : Fin m → UnitCubeInf |
        (1 - (1 / 2 : ℝ)) • (1 : Matrix S S ℝ) ≤ (m : ℝ)⁻¹ • ∑ i : Fin m, X i y ∧
        (m : ℝ)⁻¹ • ∑ i : Fin m, X i y ≤ (1 + (1 / 2 : ℝ)) • (1 : Matrix S S ℝ)} ≤
      μm.real {y : Fin m → UnitCubeInf | ∀ c : S → ℝ,
        (1 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2) ≤
          (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ∧
        (1 / (m : ℝ)) * ∑ i : Fin m, (∑ ν : S, c ν * legendreMultiCube ν.1 (y i)) ^ 2 ≤
          (3 / 2 : ℝ) * (∑ ν : S, (c ν) ^ 2)} :=
    measureReal_mono hsub (measure_ne_top μm _)
  linarith

/-- Counterexample on `C(UnitCubeInf, ℝ)` showing that the printed inequality
`L_ε ≥ (1 - δ) √α` in Remark `\label{acc-rec-map}` fails when `α > 1` (even under `δ > 0`):
with `m = 1`, `y₁ = 1`, `S = {Finsupp.single 0 1}`, `ℙ_S = span {Ψ_{e₀}}`, pointwise sampling
`S_op(f) = (f(y₁)) / √1`, exact sampling discretization constant `α = 3`, `δ = 1 / 4 > 0`, and
`R(v) = ((3 / 4) * v₀ / √3) • Ψ_{e₀}`, `R` is `δ`-accurate on `ℙ_S` in `L^2_ϱ(U)` yet its
`ε`-Lipschitz quotient equals `(3 / 4) / √3 < (1 - 1 / 4) * √3` for all `f ∈ C(UnitCubeInf, ℝ)`
and `e ≠ 0`. -/
theorem sampling_discretization_sqrt_mul_counterexample :
    let y₀ : Fin 1 → UnitCubeInf := fun _ _ ↦ ⟨1, by norm_num⟩
    let ψ₀ : C(UnitCubeInf, ℝ) :=
      ⟨legendreMultiCube (Finsupp.single 0 1), continuous_legendreMultiCube _⟩
    let P_S : Submodule ℝ C(UnitCubeInf, ℝ) := Submodule.span ℝ {ψ₀}
    let S_op : C(UnitCubeInf, ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun f i ↦ f (y₀ i) / Real.sqrt (1 : ℝ)
        map_add' := fun f g ↦ by ext i; simp
        map_smul' := fun c f ↦ by ext i; simp }
    let R : (Fin 1 → ℝ) → C(UnitCubeInf, ℝ) := fun v ↦ ((3 / 4 : ℝ) * v 0 / Real.sqrt 3) • ψ₀
    let δ : ℝ := 1 / 4
    let α : ℝ := 3
    0 < δ ∧ δ < 1 ∧ 0 < α ∧
      (∀ p ∈ P_S, (hilbertL2Norm (S_op p)) ^ 2 = α * (l2BochnerNorm p) ^ 2) ∧
      (∀ p ∈ P_S, l2BochnerNorm (fun y ↦ p y - R (S_op p) y) ≤ δ * l2BochnerNorm p) ∧
      (∀ (f : C(UnitCubeInf, ℝ)) (e : Fin 1 → ℝ), 0 < hilbertL2Norm e →
        l2BochnerNorm (fun y ↦ R (S_op f + e) y - R (S_op f) y) / hilbertL2Norm e =
          (3 / 4 : ℝ) / Real.sqrt 3) ∧
      ((3 / 4 : ℝ) / Real.sqrt 3 < (1 - δ) * Real.sqrt α) := by
  intro y₀ ψ₀ P_S S_op R δ α
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hψ₀_one : ψ₀ (y₀ 0) = Real.sqrt 3 := by
    simp [ψ₀, y₀, legendreMultiCube_def, legendreMulti_single, legendre1D_one]
  have hψ₀_l2 : l2BochnerNorm (fun y ↦ ψ₀ y) = 1 := by
    have heq : (fun y : UnitCubeInf ↦ ψ₀ y) =
        legendrePartialSum {Finsupp.single 0 1} (fun _ ↦ (1 : ℝ)) := by
      ext y; simp [ψ₀, legendrePartialSum_def]
    rw [heq, l2BochnerNorm_def, l2BochnerNorm_legendrePartialSum]
    simp
  have hl2_mul : ∀ a : ℝ, l2BochnerNorm (fun y ↦ a * ψ₀ y) = |a| := fun a ↦ by
    simpa [smul_eq_mul, hψ₀_l2, mul_one] using l2BochnerNorm_const_smul a (fun y ↦ ψ₀ y)
  refine ⟨by norm_num, by norm_num, by norm_num, fun p hp ↦ ?_, fun p hp ↦ ?_,
      fun f e he ↦ ?_, ?_⟩
  · rcases Submodule.mem_span_singleton.mp hp with ⟨c, rfl⟩
    have hS : (hilbertL2Norm (S_op (c • ψ₀))) ^ 2 = 3 * c ^ 2 := by
      rw [sq_hilbertL2Norm]
      simp only [S_op, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one, ContinuousMap.smul_apply,
        smul_eq_mul, hψ₀_one, Real.sqrt_one, div_one, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hL2 : l2BochnerNorm (fun y ↦ (c • ψ₀) y) = |c| := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using hl2_mul c
    rw [hS, hL2, sq_abs]
  · rcases Submodule.mem_span_singleton.mp hp with ⟨c, rfl⟩
    have hSop : S_op (c • ψ₀) 0 = c * Real.sqrt 3 := by
      simp [S_op, hψ₀_one]
    have hdiff : (fun y : UnitCubeInf ↦ (c • ψ₀) y - R (S_op (c • ψ₀)) y) =
        fun y ↦ ((1 / 4 : ℝ) * c) * ψ₀ y := by
      ext y
      simp only [ContinuousMap.smul_apply, smul_eq_mul, R, hSop]
      have hdiv : (3 / 4 : ℝ) * (c * Real.sqrt 3) / Real.sqrt 3 = (3 / 4 : ℝ) * c := by
        field_simp [hsqrt3_pos.ne']
      rw [hdiv]; ring
    have hL2_p : l2BochnerNorm (fun y ↦ (c • ψ₀) y) = |c| := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using hl2_mul c
    rw [hdiff, hl2_mul, hL2_p, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  · have hdiff : (fun y : UnitCubeInf ↦ R (S_op f + e) y - R (S_op f) y) =
        fun y ↦ ((3 / 4 : ℝ) * e 0 / Real.sqrt 3) * ψ₀ y := by
      ext y
      simp only [R, ContinuousMap.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have he_norm : hilbertL2Norm e = |e 0| := by
      rw [← Real.sqrt_sq (hilbertL2Norm_nonneg e), sq_hilbertL2Norm, Fin.sum_univ_one,
        Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    have he0 : |e 0| ≠ 0 := by rw [← he_norm]; exact he.ne'
    rw [hdiff, hl2_mul, he_norm, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      abs_of_pos hsqrt3_pos]
    field_simp [he0, hsqrt3_pos.ne']
  · rw [div_lt_iff₀ hsqrt3_pos, mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num [δ, α]

end ChristoffelAndSampling

end Papers.arxiv_2404_03761
