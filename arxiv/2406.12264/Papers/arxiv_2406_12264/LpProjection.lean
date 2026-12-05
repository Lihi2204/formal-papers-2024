module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2406_12264.LeraySchauder

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Orthogonal Polynomial Projections and Universal Approximation in `Lᵖ` Spaces

This module formalizes Section 3 of `arXiv:2406.12264v5`, establishing:

1. **Multivariate polynomial density and Riesz representation on `Lᵖ_μ(S)`**:
   via Stone–Weierstrass on compact `S ⊆ EuclideanSpace ℝ (Fin d)` and density of continuous
   functions in `Lp ℝ p μ` (`1 ≤ p < ∞`), multivariate polynomials `MvPolynomial (Fin d) ℝ` are
   dense in `Lp ℝ p μ`. Any `‖·‖_p`-continuous linear functional `ℒ` on polynomials extends
   uniquely to `StrongDual ℝ (Lp ℝ p μ)` and is represented by a weight density `ρ ∈ Lp ℝ q μ`
   (`1/p + 1/q = 1`).
2. **Multiplication bounds**:
   defines `mulContinuousLp` (`mulContinuousLpCLM`) and proves Hölder integral continuity bounds
   used in `LpNeuralProjection` for orthogonal polynomial projections (`Definition 3.1`,
   `Theorem 3.2`) and in `HilbertProjectionWitness` for the Legendre witness.

## Main declarations

- `Papers.arxiv_2406_12264.coordCMap`,
  `Papers.arxiv_2406_12264.polyEvalCMap`,
  `Papers.arxiv_2406_12264.separatesPoints_polyEvalCMap_range`,
  `Papers.arxiv_2406_12264.exists_poly_uniform_approx_compact`,
  `Papers.arxiv_2406_12264.polyToLp`,
  `Papers.arxiv_2406_12264.injective_polyToLp_of_ae_ne_zero`,
  `Papers.arxiv_2406_12264.denseRange_polyToLp`,
  `Papers.arxiv_2406_12264.exists_poly_lp_approx`,
  `Papers.arxiv_2406_12264.polySubmodule`,
  `Papers.arxiv_2406_12264.extendPolyFunctional`,
  `Papers.arxiv_2406_12264.exists_riesz_density_of_polyFunctional`.
- `Papers.arxiv_2406_12264.mulContinuousLp`,
  `Papers.arxiv_2406_12264.mulContinuousLpCLM`,
  `Papers.arxiv_2406_12264.integral_mul_continuous_eq_toDual`,
  `Papers.arxiv_2406_12264.abs_integral_mul_continuous_le`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`):

- Polynomial density in `C(S, ℝ)` and `Lᵖ_μ(S)` and Riesz density `ρ ∈ L^q_μ(S)` (Section 3,
  lines 335–349 and lines 380–383): `polyEvalCMap`, `exists_poly_uniform_approx_compact`,
  `polyToLp`, `denseRange_polyToLp`, `extendPolyFunctional`,
  `exists_riesz_density_of_polyFunctional`.
- Hölder multiplication bounds (Section 3, lines 395 and 406): `mulContinuousLp`,
  `mulContinuousLpCLM`, `abs_integral_mul_continuous_le`. (See `LpNeuralProjection` for
  `\label{def:neural_proj}`, and the uniform boundedness
  criterion.)
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory NeuralNetwork

namespace Papers.arxiv_2406_12264

/-! ### 1. Multivariate Polynomial Density and Riesz Representation on `Lᵖ_μ(S)` -/

section PolynomialDensity

variable {d : ℕ}

/-- Coordinate projection `x ↦ x_i` on a subset `S ⊆ EuclideanSpace ℝ (Fin d)` as a continuous
map. -/
noncomputable def coordCMap (S : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) : C(S, ℝ) :=
  ⟨fun x : S ↦ x.1.ofLp i,
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val⟩

@[simp, grind =]
theorem coordCMap_apply (S : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) (x : S) :
    coordCMap S i x = x.1.ofLp i := by
  simp [coordCMap]

/-- Evaluation algebra homomorphism mapping a multivariate polynomial `P : MvPolynomial (Fin d) ℝ`
to its restriction on `S ⊆ EuclideanSpace ℝ (Fin d)` in `C(S, ℝ)`. -/
noncomputable def polyEvalCMap (S : Set (EuclideanSpace ℝ (Fin d))) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(S, ℝ) :=
  MvPolynomial.aeval (coordCMap S)

theorem polyEvalCMap_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    polyEvalCMap S = MvPolynomial.aeval (coordCMap S) := by
  simp [polyEvalCMap]

@[simp, grind =]
theorem polyEvalCMap_apply (S : Set (EuclideanSpace ℝ (Fin d)))
    (P : MvPolynomial (Fin d) ℝ) (x : S) :
    polyEvalCMap S P x = MvPolynomial.eval (fun i ↦ x.1.ofLp i) P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, ContinuousMap.add_apply, ihP, ihQ]
  | monomial n c =>
    simp only [polyEvalCMap_def, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
      ContinuousMap.mul_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    congr 1
    rw [Finsupp.prod, ContinuousMap.coe_prod]
    simp only [Finset.prod_apply, ContinuousMap.pow_apply, coordCMap_apply]
    rfl

/-- The polynomial subalgebra `(polyEvalCMap S).range` separates points on any subset
`S ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem separatesPoints_polyEvalCMap_range (S : Set (EuclideanSpace ℝ (Fin d))) :
    (polyEvalCMap S).range.SeparatesPoints := by
  intro x y hxy
  have hne : x.1.ofLp ≠ y.1.ofLp := by
    intro h
    apply hxy
    exact Subtype.ext (WithLp.ofLp_injective 2 h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨coordCMap S i, ⟨coordCMap S i, ⟨MvPolynomial.X i, ?_⟩, rfl⟩, hi⟩
  simp [polyEvalCMap_def]

/-- **Multivariate Stone–Weierstrass on Compact Subsets of `ℝ^d`**: every continuous real-valued
function on a compact `S ⊆ EuclideanSpace ℝ (Fin d)` is uniformly approximated within any `ε > 0`
by a multivariate polynomial. -/
theorem exists_poly_uniform_approx_compact {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsCompact S) (f : C(S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ,
      ∀ x : S, |MvPolynomial.eval (fun i ↦ x.1.ofLp i) P - f x| < ε := by
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hmem : f ∈ closure ((polyEvalCMap S).range : Set C(S, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      (polyEvalCMap S).range (separatesPoints_polyEvalCMap_range S) f
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, ⟨P, rfl⟩, hdist⟩ := hmem ε hε
  refine ⟨P, fun x ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  have hle : |polyEvalCMap S P x - f x| ≤ ‖polyEvalCMap S P - f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (polyEvalCMap S P - f) x
  simpa only [polyEvalCMap_apply] using lt_of_le_of_lt hle hdist

/-- Linear embedding of `MvPolynomial (Fin d) ℝ` into `Lp ℝ p μ` on a compact finite-measure
subset `S`. -/
noncomputable def polyToLp {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ] :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] Lp ℝ p μ :=
  (ContinuousMap.toLp p μ ℝ).toLinearMap.comp (polyEvalCMap S).toLinearMap

theorem polyToLp_def {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ] :
    polyToLp p μ = (ContinuousMap.toLp p μ ℝ).toLinearMap.comp (polyEvalCMap S).toLinearMap := by
  simp [polyToLp]

theorem polyToLp_apply {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d) ℝ) :
    polyToLp p μ P = ContinuousMap.toLp p μ ℝ (polyEvalCMap S P) := by
  simp [polyToLp]

theorem polyToLp_coeFn {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d) ℝ) :
    (polyToLp p μ P : S → ℝ) =ᵐ[μ] fun x ↦ MvPolynomial.eval (fun i ↦ x.1.ofLp i) P := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := ℝ) (polyEvalCMap S P)] with x hx
  rw [polyToLp_apply, hx, polyEvalCMap_apply]

/-- Injectivity of `polyToLp p μ` when no nonzero multivariate polynomial vanishes `μ`-a.e. on
`S` (Section 3, line 368). -/
theorem injective_polyToLp_of_ae_ne_zero {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (h_nonvanish : ∀ P : MvPolynomial (Fin d) ℝ, P ≠ 0 →
      ¬ (∀ᵐ x ∂μ, MvPolynomial.eval (fun i ↦ x.1.ofLp i) P = 0)) :
    Function.Injective (polyToLp p μ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  apply h_nonvanish P hP0
  have hae0 : (polyToLp p μ P : S → ℝ) =ᵐ[μ] 0 := by
    rw [hP]
    exact Lp.coeFn_zero ℝ p μ
  filter_upwards [polyToLp_coeFn p μ P, hae0] with x hx1 hx2
  rw [← hx1, hx2, Pi.zero_apply]

/-- **Multivariate Polynomial Density in `Lᵖ_μ(S)`**: for a compact subset `S ⊆ ℝ^d`, a finite
weakly-regular Borel measure `μ` on `S`, and `1 ≤ p < ∞`, `polyToLp p μ` has dense range in
`Lp ℝ p μ`. -/
theorem denseRange_polyToLp {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (polyToLp (S := S) p μ) := by
  have h_eval_dense : DenseRange (polyEvalCMap S) := by
    rw [Metric.denseRange_iff]
    intro f ε hε
    obtain ⟨P, hP⟩ := exists_poly_uniform_approx_compact (isCompact_iff_compactSpace.mpr ‹_›) f hε
    refine ⟨P, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun x ↦ ?_
    simpa [Real.norm_eq_abs] using hP x
  rw [polyToLp_def]
  exact (ContinuousMap.toLp_denseRange (α := S) (E := ℝ) (𝕜 := ℝ) (μ := μ) hp_top).comp
    h_eval_dense (ContinuousMap.toLp p μ ℝ).continuous

/-- For `1 ≤ p < ∞`, every `f : Lp ℝ p μ` on compact `S` is approximated within any `ε > 0` by a
multivariate polynomial. -/
theorem exists_poly_lp_approx {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : Measure S} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : Lp ℝ p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, ‖f - polyToLp p μ P‖ < ε := by
  obtain ⟨P, hP⟩ := Metric.denseRange_iff.mp (denseRange_polyToLp hp_top μ) f ε hε
  exact ⟨P, by simpa [dist_eq_norm] using hP⟩

/-- Submodule of `Lp ℝ p μ` spanned by multivariate polynomials on `S`. -/
noncomputable def polySubmodule {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ p μ) :=
  LinearMap.range (polyToLp p μ)

theorem topologicalClosure_polySubmodule_eq_top {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    (polySubmodule p μ).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_poly_lp_approx hp_top f hε
  refine ⟨polyToLp p μ P, ⟨P, rfl⟩, ?_⟩
  simpa [dist_eq_norm] using hP

/-- Continuous linear extension of a `‖·‖_p`-bounded linear functional `L_fun` on multivariate
polynomials to `StrongDual ℝ (Lp ℝ p μ)` when `S` is compact and `1 ≤ p < ∞`. -/
noncomputable def extendPolyFunctional {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖) :
    StrongDual ℝ (Lp ℝ p μ) :=
  let _ := hp_top
  let C : ℝ := max (Classical.choose hL_bound) 0
  have hC_bound : ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖ := fun P ↦
    (Classical.choose_spec hL_bound P).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let L_sub_lin : polySubmodule p μ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ L_fun (Classical.choose u.2)
      map_add' := fun u v ↦ by
        have hu := Classical.choose_spec u.2
        have hv := Classical.choose_spec v.2
        have huv := Classical.choose_spec (u + v).2
        have hdiff : polyToLp p μ (Classical.choose (u + v).2 -
            (Classical.choose u.2 + Classical.choose v.2)) = 0 := by
          rw [map_sub, map_add, hu, hv, huv]
          exact sub_self _
        have h0 : |L_fun (Classical.choose (u + v).2 -
            (Classical.choose u.2 + Classical.choose v.2))| ≤ 0 := by
          simpa [hdiff] using hC_bound
            (Classical.choose (u + v).2 - (Classical.choose u.2 + Classical.choose v.2))
        have heq := abs_nonpos_iff.mp h0
        rw [map_sub, map_add, sub_eq_zero] at heq
        exact heq
      map_smul' := fun c u ↦ by
        have hu := Classical.choose_spec u.2
        have hcu := Classical.choose_spec (c • u).2
        have hdiff : polyToLp p μ (Classical.choose (c • u).2 - c • Classical.choose u.2) = 0 := by
          rw [map_sub, map_smul, hu, hcu]
          exact sub_self _
        have h0 : |L_fun (Classical.choose (c • u).2 - c • Classical.choose u.2)| ≤ 0 := by
          simpa [hdiff] using hC_bound (Classical.choose (c • u).2 - c • Classical.choose u.2)
        have heq := abs_nonpos_iff.mp h0
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at heq
        exact heq }
  let L_sub : polySubmodule p μ →L[ℝ] ℝ :=
    L_sub_lin.mkContinuous C fun u ↦ by
      rw [Real.norm_eq_abs]
      have hu := Classical.choose_spec u.2
      calc
        |L_fun (Classical.choose u.2)| ≤ C * ‖polyToLp p μ (Classical.choose u.2)‖ :=
          hC_bound (Classical.choose u.2)
        _ = C * ‖(u : Lp ℝ p μ)‖ := by rw [hu]
        _ = C * ‖u‖ := rfl
  L_sub.extend (polySubmodule p μ).subtypeL

theorem extendPolyFunctional_polyToLp {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (P : MvPolynomial (Fin d) ℝ) :
    extendPolyFunctional hp_top μ L_fun hL_bound (polyToLp p μ P) = L_fun P := by
  have hdense : DenseRange (polySubmodule p μ).subtypeL := by
    rw [denseRange_iff_closure_range]
    have hcl := topologicalClosure_polySubmodule_eq_top hp_top μ
    simpa [Submodule.topologicalClosure_coe] using congrArg SetLike.coe hcl
  have hind : IsUniformInducing (polySubmodule p μ).subtypeL :=
    (polySubmodule p μ).subtypeₗᵢ.isometry.isUniformInducing
  let u : polySubmodule p μ := ⟨polyToLp p μ P, ⟨P, rfl⟩⟩
  change extendPolyFunctional hp_top μ L_fun hL_bound ((polySubmodule p μ).subtypeL u) = L_fun P
  unfold extendPolyFunctional
  rw [ContinuousLinearMap.extend_eq _ hdense hind u, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  let C : ℝ := max (Classical.choose hL_bound) 0
  have hC_bound : ∀ Q : MvPolynomial (Fin d) ℝ, |L_fun Q| ≤ C * ‖polyToLp p μ Q‖ := fun Q ↦
    (Classical.choose_spec hL_bound Q).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hu := Classical.choose_spec u.2
  have hdiff : polyToLp p μ (Classical.choose u.2 - P) = 0 := by
    rw [map_sub, hu]
    exact sub_self _
  have h0 : |L_fun (Classical.choose u.2 - P)| ≤ 0 := by
    simpa [hdiff] using hC_bound (Classical.choose u.2 - P)
  have heq := abs_nonpos_iff.mp h0
  rw [map_sub, sub_eq_zero] at heq
  exact heq

/-- **Riesz Representation Density for `Lᵖ_μ(S)` Polynomial Functionals**: every `‖·‖_p`-bounded
linear functional `L_fun` on `MvPolynomial (Fin d) ℝ` (`1 ≤ p < ∞`) is represented on `Lp ℝ p μ`
by a unique density `ρ : Lp ℝ q μ` (`1/p + 1/q = 1`) with `L_ext f = ∫ x, ρ x * f x ∂μ`. -/
theorem exists_riesz_density_of_polyFunctional {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖) :
    ∃ ρ : Lp ℝ q μ,
      (∀ f : Lp ℝ p μ, extendPolyFunctional hp_top μ L_fun hL_bound f = ∫ x, ρ x * f x ∂μ) ∧
      ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x, ρ x * (polyToLp p μ P) x ∂μ := by
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  have : q.HolderConjugate p := hpq.symm
  let L_ext := extendPolyFunctional hp_top μ L_fun hL_bound
  let ρ : Lp ℝ q μ := (Lp.dualEquivOfHolderConjugate ℝ μ q p hp_top).symm L_ext
  refine ⟨ρ, fun f ↦ ?_, fun P ↦ ?_⟩
  · exact (Lp.integral_dualEquivOfHolderConjugate_symm_mul
      (𝕜 := ℝ) (μ := μ) (p := q) (q := p) hp_top L_ext f).symm
  · rw [← extendPolyFunctional_polyToLp hp_top μ L_fun hL_bound P]
    exact (Lp.integral_dualEquivOfHolderConjugate_symm_mul
      (𝕜 := ℝ) (μ := μ) (p := q) (q := p) hp_top L_ext _).symm

end PolynomialDensity

/-! ### 2. Continuous Multiplication on `Lᵖ_μ(S)` and Hölder Pairing Bounds -/

section ContinuousMulLp

variable {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}

private lemma memLp_continuous_mul {p : ℝ≥0∞} {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) (f : Lp ℝ p μ) :
    MemLp (fun x : S ↦ g x * (f : S → ℝ) x) p μ := by
  refine (Lp.memLp f).of_le_mul (c := ‖g‖)
    (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g x)
    (norm_nonneg ((f : S → ℝ) x))

/-- Multiplication of `f : Lp ℝ p μ` by a continuous function `g : C(S, ℝ)` on compact `S`. -/
noncomputable def mulContinuousLp {p : ℝ≥0∞} {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) (f : Lp ℝ p μ) : Lp ℝ p μ :=
  (memLp_continuous_mul g f).toLp _

theorem mulContinuousLp_coeFn {p : ℝ≥0∞} {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) (f : Lp ℝ p μ) :
    (mulContinuousLp g f : S → ℝ) =ᵐ[μ] fun x ↦ g x * (f : S → ℝ) x :=
  (memLp_continuous_mul g f).coeFn_toLp

theorem norm_mulContinuousLp_le {p : ℝ≥0∞} {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) (f : Lp ℝ p μ) :
    ‖mulContinuousLp g f‖ ≤ ‖g‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulContinuousLp_coeFn g f] with x hx
  rw [hx, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g x)
    (norm_nonneg ((f : S → ℝ) x))

theorem mulContinuousLp_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure S}
    [CompactSpace S] [IsFiniteMeasure μ] (g h : C(S, ℝ)) :
    mulContinuousLp g (ContinuousMap.toLp p μ ℝ h) = ContinuousMap.toLp p μ ℝ (g * h) := by
  refine Lp.ext ?_
  filter_upwards [mulContinuousLp_coeFn g (ContinuousMap.toLp p μ ℝ h),
    ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := ℝ) h,
    ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := ℝ) (g * h)] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ContinuousMap.mul_apply]

/-- Continuous linear multiplication operator `f ↦ g · f` on `Lp ℝ p μ` for `g : C(S, ℝ)` on
compact `S`. -/
noncomputable def mulContinuousLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := mulContinuousLp g
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [mulContinuousLp_coeFn g (f₁ + f₂), mulContinuousLp_coeFn g f₁,
          mulContinuousLp_coeFn g f₂, Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add (mulContinuousLp g f₁) (mulContinuousLp g f₂)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢
        rw [h1, h4, h5, h2, h3, mul_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [mulContinuousLp_coeFn g (c • f), mulContinuousLp_coeFn g f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (mulContinuousLp g f)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
        rw [h1, h3, h4, h2]
        ring }
    ‖g‖ (norm_mulContinuousLp_le g)

@[simp, grind =]
theorem mulContinuousLpCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure S} [CompactSpace S]
    (g : C(S, ℝ)) (f : Lp ℝ p μ) :
    mulContinuousLpCLM g f = mulContinuousLp g f := by
  simp [mulContinuousLpCLM]

theorem integral_mul_continuous_eq_toDual [CompactSpace S] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    {μ : Measure S} [IsFiniteMeasure μ]
    (f : Lp ℝ p μ) (g : C(S, ℝ)) (h : Lp ℝ q μ) :
    (∫ x : S, f x * g x * h x ∂μ) = Lp.toDual ℝ μ q p h (mulContinuousLp g f) := by
  have _ : q.HolderConjugate p := hpq.symm
  rw [Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [mulContinuousLp_coeFn g f] with x hx
  rw [hx]
  ring

theorem abs_integral_mul_continuous_le [CompactSpace S] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    {μ : Measure S} [IsFiniteMeasure μ]
    (f : Lp ℝ p μ) (g : C(S, ℝ)) (h : Lp ℝ q μ) :
    |∫ x : S, f x * g x * h x ∂μ| ≤ ‖f‖ * ‖h‖ * ‖g‖ := by
  have _ : q.HolderConjugate p := hpq.symm
  rw [integral_mul_continuous_eq_toDual f g h]
  have h1 : |Lp.toDual ℝ μ q p h (mulContinuousLp g f)| ≤
      ‖Lp.toDual ℝ μ q p h‖ * ‖mulContinuousLp g f‖ :=
    (Lp.toDual ℝ μ q p h).le_opNorm (mulContinuousLp g f)
  rw [(Lp.toDual ℝ μ q p).norm_map h] at h1
  calc
    |Lp.toDual ℝ μ q p h (mulContinuousLp g f)| ≤ ‖h‖ * ‖mulContinuousLp g f‖ := h1
    _ ≤ ‖h‖ * (‖g‖ * ‖f‖) := mul_le_mul_of_nonneg_left (norm_mulContinuousLp_le g f) (norm_nonneg h)
    _ = ‖f‖ * ‖h‖ * ‖g‖ := by ring

end ContinuousMulLp

end Papers.arxiv_2406_12264
