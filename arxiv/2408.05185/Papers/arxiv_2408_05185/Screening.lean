module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.Models

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Deterministic, Robust, and Chance-Constrained UC Constraint Screening

This module formalizes the optimization-based transmission constraint screening models, soundness
and feasibility-invariance theorems, and low-bus benchmark comparisons from Section 3 and Figure 1
of `arXiv:2408.05185v1` ("Efficient Unit Commitment Constraint Screening under Uncertainty" by
Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, and Danny H. K. Tsang):

1. **Deterministic UC constraint screening**: `PowerGrid.detScreeningDomain`,
   `PowerGrid.detFlowPairAffine`, `PowerGrid.detScreenedActiveSet`, `PowerGrid.detRealActiveSet`,
   `detRealActiveSet_subset_detScreenedActiveSet`, `singleStepDet_screening_invariance`,
   `singleStepDet_screening_optVal_eq`, `det_multistep_screening_invariance`, and
   `det_multistep_screening_optVal_eq`.
2. **Robust UC constraint screening**: `PowerGrid.roRecourseScreeningDomain`,
   `PowerGrid.roScreeningDomain`, `PowerGrid.roFlowAffine`, `PowerGrid.roRecourseFlowAffine`,
   `PowerGrid.roRecourseScreenedActiveSet`, `PowerGrid.roScreenedActiveSet`,
   `PowerGrid.roRealActiveSet`, `roRecourseScreenedActiveSet_subset_roScreenedActiveSet`,
   `roRealActiveSet_subset_roScreenedActiveSet`, `robust_screening_invariance`,
   `robust_screening_optVal_eq`, `detScreenedActiveSet_subset_roScreenedActiveSet`,
   `detRealActiveSet_subset_roScreenedActiveSet`, `det_using_roScreening_invariance`, and
   `det_using_roScreening_optVal_eq`.
3. **Repaired chance-constrained UC screening**: `PowerGrid.ccScreeningDomain`,
   `PowerGrid.ccFlowTripleAffine`, `PowerGrid.ccScreenedActiveSet`, `PowerGrid.ccRealActiveSet`,
   `ccRealActiveSet_subset_ccScreenedActiveSet`, `cc_screening_invariance`, and
   `cc_screening_optVal_eq`.
4. **Nested screening regions and benchmark witnesses**: `ccScreening_proj_mem_detScreening`,
   `detScreening_embed_mem_roScreening`, `twoBus_screening_comparison_witness`,
   `twoBus_det_using_roScreening_witness`, `threeBusGrid`,
   and `threeBus_strict_cc_screening_witness`.

## Source correspondence

- `arxiv_ver.tex`: Section 3 deterministic screening (Eq. `(7)`), Section 3.1 robust screening
  models (Eqs. `(8)`–`(9)`), Lemma 1, and cross-model deterministic reduction (`Testing 3` in
  Fig. 3), chance-constrained screening (Eq. `(12)`) and Lemma 2.
- `Uncertain_influence.jpg`: Figure 1 nested screening regions and
  two-bus line-flow bounds (`3 MW`, `6 MW`, `< 3 MW`).

## Formalization Notes

- In `arxiv_ver.tex` Eq. `(12c)` inside Eq. `(12)`, the reserve lower bound omits the absolute
  value around `α_i`, and the prose formula following Eq. `(12)` (line 252) writes
  `σ²_{f_j(ω)} = ∑_i a²_{i,j} (σ²_{ω_i} + α²_i σ²_Ω)`, omitting cross-covariance between `ω_i`
  and `Ω = ∑_k ω_k`. Using `|α_i| * totalMismatchStd S_cov` and `ccFlowStd S_cov j` restores the
  exact equivalence with chance-constrained UC and yields the repaired active-set inclusion and
  invariance theorems.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_05185

/-! ### Private Convexity and Gaussian Tail Helpers -/

private lemma unit_interval_convex_comb {u₀ u₁ a b : ℝ}
    (hu₀ : 0 ≤ u₀ ∧ u₀ ≤ 1) (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 ≤ a * u₀ + b * u₁ ∧ a * u₀ + b * u₁ ≤ 1 := by
  refine ⟨add_nonneg (mul_nonneg ha hu₀.1) (mul_nonneg hb hu₁.1), ?_⟩
  calc
    a * u₀ + b * u₁ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hu₀.2 ha) (mul_le_mul_of_nonneg_left hu₁.2 hb)
    _ = 1 := by rw [← add_mul, hab, one_mul]

private lemma gen_bounds_convex_comb {u₀ u₁ x₀ x₁ gMin gMax a b : ℝ}
    (h₀ : u₀ * gMin ≤ x₀ ∧ x₀ ≤ u₀ * gMax) (h₁ : u₁ * gMin ≤ x₁ ∧ x₁ ≤ u₁ * gMax)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * u₀ + b * u₁) * gMin ≤ a * x₀ + b * x₁ ∧
      a * x₀ + b * x₁ ≤ (a * u₀ + b * u₁) * gMax := by
  have hmin : (a * u₀ + b * u₁) * gMin = a * (u₀ * gMin) + b * (u₁ * gMin) := by ring
  have hmax : (a * u₀ + b * u₁) * gMax = a * (u₀ * gMax) + b * (u₁ * gMax) := by ring
  rw [hmin, hmax]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₀.1 ha) (mul_le_mul_of_nonneg_left h₁.1 hb),
    add_le_add (mul_le_mul_of_nonneg_left h₀.2 ha) (mul_le_mul_of_nonneg_left h₁.2 hb)⟩

private lemma linear_balance_convex_comb {N : ℕ} {x₀ x₁ : Fin N → ℝ} {L₀ L₁ L a b : ℝ}
    (hx₀ : ∑ i, x₀ i - L₀ = 0) (hx₁ : ∑ i, x₁ i - L₁ = 0)
    (hL : a * L₀ + b * L₁ = L) :
    ∑ i, (a * x₀ i + b * x₁ i) - L = 0 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sub_eq_zero.mp hx₀, sub_eq_zero.mp hx₁, hL, sub_self]

private lemma sum_sub_lHat_sub_eq {N : ℕ} (x lHat ω : Fin N → ℝ) :
    ∑ i, x i - ∑ i, (lHat i - ω i) = ∑ i, (x i + ω i) - ∑ i, lHat i := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma prob_add_inner_le_le_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι]
    {ω : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hprob : P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} ≤ 1 - ε) :
    c ≤ b + ProbabilityTheory.gaussianProjStd S q *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫) := by fun_prop
  have hevent : {ω' : Ω | b + ⟪q, ω ω'⟫ ≤ c} = {ω' : Ω | (fun x ↦ ⟪q, x⟫) (ω ω') ≤ c - b} := by
    ext ω'; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let v : ℝ≥0 := (⟪q, S.toEuclideanLin q⟫).toNNReal
  let ν : Measure ℝ :=
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x ↦ ⟪q, x⟫)
  have hν : ν = ProbabilityTheory.gaussianReal 0 v := by
    simpa [ν, v, inner_zero_right] using
      TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ ι) q hS
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 v) (c - b) ≤ 1 - ε := by
    rw [← hν]
    have hmap : P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} = ProbabilityTheory.cdf ν (c - b) := by
      rw [hevent, hω.measureReal_eq (p := fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫ ≤ c - b)
        (measurableSet_Iic.preimage hcont.measurable), ProbabilityTheory.cdf_eq_real,
        MeasureTheory.map_measureReal_apply hcont.measurable measurableSet_Iic]
      rfl
    rwa [← hmap]
  have hnonneg := (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right q
  have hstd : ProbabilityTheory.gaussianProjStd S q = √(v : ℝ) := by
    rw [ProbabilityTheory.gaussianProjStd_apply, ProbabilityTheory.gaussianProjVar_apply,
      Real.coe_toNNReal _ hnonneg]
  by_cases hv : v = 0
  · have hstd0 : ProbabilityTheory.gaussianProjStd S q = 0 := by rw [hstd, hv]; simp
    rw [hstd0, zero_mul, add_zero]
    by_contra hlt
    push Not at hlt
    have hcdf0 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 0) (c - b) ≤ 1 - ε := by
      simpa [hv] using hcdf
    rw [TauCeti.Probability.cdf_gaussianReal_zero] at hcdf0
    simp [sub_nonneg.mpr hlt.le] at hcdf0; linarith [hε.1]
  · by_contra hlt
    push Not at hlt
    have hq_eq : (ProbabilityTheory.gaussianReal 0 v).quantile (1 - ε) =
        ProbabilityTheory.gaussianProjStd S q *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by
      rw [← hν, EuclideanSpace.quantile_map_inner_multivariateGaussian 0 q hS h1ε,
        inner_zero_right, zero_add, ProbabilityTheory.gaussianProjStd_apply,
        ProbabilityTheory.gaussianProjVar_apply]
    have hq_lt : (ProbabilityTheory.gaussianReal 0 v).quantile (1 - ε) < c - b := by
      rw [hq_eq]; linarith
    have hle_cdf := (MeasureTheory.Measure.quantile_le_iff (ProbabilityTheory.gaussianReal 0 v)
      h1ε.1 h1ε.2).mp le_rfl
    have hlt_cdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv hq_lt
    linarith

private lemma prob_le_add_inner_le_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι]
    {ω : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hprob : P.real {ω' | c ≤ b + ⟪q, ω ω'⟫} ≤ 1 - ε) :
    b ≤ c + ProbabilityTheory.gaussianProjStd S q *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) := by
  have hevent : {ω' : Ω | c ≤ b + ⟪q, ω ω'⟫} = {ω' : Ω | (-b) + ⟪-q, ω ω'⟫ ≤ -c} := by
    ext ω'; simp only [Set.mem_ofPred_eq, inner_neg_left]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hevent] at hprob
  have h := prob_add_inner_le_le_of_hasLaw hS hω (-q) (-b) (-c) hε hprob
  rw [ProbabilityTheory.gaussianProjStd_neg] at h; linarith

namespace PowerGrid

/-! ### Section 1: Deterministic UC Constraint Screening -/

section DeterministicScreening

variable {N M T : ℕ} (G : PowerGrid N M)

/-- Continuous LP relaxation domain of the single-step deterministic UC screening problem,
relaxing binary commitments `u i ∈ {0, 1}` to `0 ≤ u i ≤ 1`. -/
def detScreeningDomain (lHat : Fin N → ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {ux | (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
    (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
    ∑ i, ux.2 i - ∑ i, lHat i = 0}

/-- Definitional expansion of `PowerGrid.detScreeningDomain`. -/
theorem detScreeningDomain_def (lHat : Fin N → ℝ) :
    G.detScreeningDomain lHat =
      {ux | (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
        (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
        ∑ i, ux.2 i - ∑ i, lHat i = 0} := by
  rfl

/-- Membership characterization for `PowerGrid.detScreeningDomain`. -/
@[grind =]
theorem mem_detScreeningDomain_iff {lHat : Fin N → ℝ} {ux : (Fin N → ℝ) × (Fin N → ℝ)} :
    ux ∈ G.detScreeningDomain lHat ↔
      (∀ i, 0 ≤ ux.1 i ∧ ux.1 i ≤ 1) ∧
      (∀ i, ux.1 i * G.genMin i ≤ ux.2 i ∧ ux.2 i ≤ ux.1 i * G.genMax i) ∧
      ∑ i, ux.2 i - ∑ i, lHat i = 0 :=
  Iff.rfl

/-- The deterministic UC screening domain `detScreeningDomain` is convex. -/
theorem convex_detScreeningDomain (lHat : Fin N → ℝ) :
    Convex ℝ (G.detScreeningDomain lHat) := by
  intro ux₀ hux₀ ux₁ hux₁ a b ha hb hab
  rw [mem_detScreeningDomain_iff] at hux₀ hux₁ ⊢
  refine ⟨fun i ↦ unit_interval_convex_comb (hux₀.1 i) (hux₁.1 i) ha hb hab, fun i ↦ ?_, ?_⟩
  · change (a * ux₀.1 i + b * ux₁.1 i) * G.genMin i ≤ a * ux₀.2 i + b * ux₁.2 i ∧
      a * ux₀.2 i + b * ux₁.2 i ≤ (a * ux₀.1 i + b * ux₁.1 i) * G.genMax i
    exact gen_bounds_convex_comb (hux₀.2.1 i) (hux₁.2.1 i) ha hb
  · change ∑ i, (a * ux₀.2 i + b * ux₁.2 i) - ∑ i, lHat i = 0
    exact linear_balance_convex_comb hux₀.2.2 hux₁.2.2 (by rw [← add_mul, hab, one_mul])

/-- Every binary commitment-dispatch pair in `singleStepDetBaseFeasible` belongs to the
relaxed screening domain `detScreeningDomain`. -/
theorem singleStepDetBaseFeasible_subset_detScreeningDomain (lHat : Fin N → ℝ) :
    G.singleStepDetBaseFeasible lHat ⊆ G.detScreeningDomain lHat := by
  intro ux hux
  rw [mem_singleStepDetBaseFeasible_iff] at hux
  rw [mem_detScreeningDomain_iff]
  refine ⟨fun i ↦ ?_, hux.2.1, hux.2.2⟩
  rcases hux.1 i with hu | hu <;> rw [hu] <;> norm_num

/-- DC line flow on line `j` as an affine functional on `(u, x)`. -/
def detFlowPairAffine (lHat : Fin N → ℝ) (j : Fin M) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →ᵃ[ℝ] ℝ where
  toFun ux := G.lineFlow ux.2 lHat j
  linear :=
    { toFun := fun v ↦ (G.lineFlowAffine lHat j).linear v.2
      map_add' := fun u v ↦ (G.lineFlowAffine lHat j).linear.map_add u.2 v.2
      map_smul' := fun c v ↦ (G.lineFlowAffine lHat j).linear.map_smul c v.2 }
  map_vadd' p v := by
    simpa only [vadd_eq_add, Prod.snd_add, lineFlowAffine_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using (G.lineFlowAffine lHat j).map_vadd p.2 v.2

/-- Function-level definitional expansion of `PowerGrid.detFlowPairAffine`. -/
theorem detFlowPairAffine_def (lHat : Fin N → ℝ) (j : Fin M) :
    (G.detFlowPairAffine lHat j : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun ux ↦ G.lineFlow ux.2 lHat j := by rfl

/-- Pointwise evaluation formula for `PowerGrid.detFlowPairAffine`. -/
@[simp, grind =]
theorem detFlowPairAffine_apply (lHat : Fin N → ℝ) (j : Fin M)
    (ux : (Fin N → ℝ) × (Fin N → ℝ)) :
    G.detFlowPairAffine lHat j ux = G.lineFlow ux.2 lHat j := by rfl

/-- Index set of non-redundant transmission lines identified by deterministic UC screening. -/
noncomputable def detScreenedActiveSet (lHat : Fin N → ℝ) : Finset (Fin M) :=
  Optimization.screenedActiveSet (G.detScreeningDomain lHat)
    (G.detFlowPairAffine lHat) G.flowLimit

/-- Definitional expansion of `PowerGrid.detScreenedActiveSet`. -/
theorem detScreenedActiveSet_def (lHat : Fin N → ℝ) :
    G.detScreenedActiveSet lHat = Optimization.screenedActiveSet
      (G.detScreeningDomain lHat) (G.detFlowPairAffine lHat) G.flowLimit := by rfl

/-- Membership characterization for `PowerGrid.detScreenedActiveSet`. -/
@[grind =]
theorem mem_detScreenedActiveSet_iff {lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.detScreenedActiveSet lHat ↔
      ¬ (∀ ux ∈ G.detScreeningDomain lHat,
        (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
          G.lineFlow ux.2 lHat k ≤ G.flowLimit k) →
        -G.flowLimit j < G.lineFlow ux.2 lHat j ∧
          G.lineFlow ux.2 lHat j < G.flowLimit j) := by
  rw [detScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff]
  simp only [detFlowPairAffine_apply]

/-- Existential witness characterization for `PowerGrid.detScreenedActiveSet`. -/
theorem mem_detScreenedActiveSet_iff_exists {lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.detScreenedActiveSet lHat ↔
      ∃ ux ∈ G.detScreeningDomain lHat,
        (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
          G.lineFlow ux.2 lHat k ≤ G.flowLimit k) ∧
        (G.lineFlow ux.2 lHat j ≤ -G.flowLimit j ∨
          G.flowLimit j ≤ G.lineFlow ux.2 lHat j) := by
  rw [detScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [detFlowPairAffine_apply]

/-- Index set of actual active transmission lines in single-step deterministic UC. -/
noncomputable def detRealActiveSet (lHat : Fin N → ℝ) : Finset (Fin M) :=
  Optimization.screenedActiveSet (G.singleStepDetBaseFeasible lHat)
    (G.detFlowPairAffine lHat) G.flowLimit

/-- Definitional expansion of `PowerGrid.detRealActiveSet`. -/
theorem detRealActiveSet_def (lHat : Fin N → ℝ) :
    G.detRealActiveSet lHat = Optimization.screenedActiveSet
      (G.singleStepDetBaseFeasible lHat) (G.detFlowPairAffine lHat) G.flowLimit := by rfl

/-- Membership characterization for `PowerGrid.detRealActiveSet`. -/
@[grind =]
theorem mem_detRealActiveSet_iff {lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.detRealActiveSet lHat ↔
      ¬ (∀ ux ∈ G.singleStepDetBaseFeasible lHat,
        (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
          G.lineFlow ux.2 lHat k ≤ G.flowLimit k) →
        -G.flowLimit j < G.lineFlow ux.2 lHat j ∧
          G.lineFlow ux.2 lHat j < G.flowLimit j) := by
  rw [detRealActiveSet_def, Optimization.mem_screenedActiveSet_iff]
  simp only [detFlowPairAffine_apply]

/-- Existential witness characterization for `PowerGrid.detRealActiveSet`. -/
theorem mem_detRealActiveSet_iff_exists {lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.detRealActiveSet lHat ↔
      ∃ ux ∈ G.singleStepDetBaseFeasible lHat,
        (∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow ux.2 lHat k ∧
          G.lineFlow ux.2 lHat k ≤ G.flowLimit k) ∧
        (G.lineFlow ux.2 lHat j ≤ -G.flowLimit j ∨
          G.flowLimit j ≤ G.lineFlow ux.2 lHat j) := by
  rw [detRealActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [detFlowPairAffine_apply]

/-- Every actual active line of single-step deterministic UC belongs to the LP-screened
active set `detScreenedActiveSet`. -/
theorem detRealActiveSet_subset_detScreenedActiveSet (lHat : Fin N → ℝ) :
    G.detRealActiveSet lHat ⊆ G.detScreenedActiveSet lHat :=
  Optimization.screenedActiveSet_mono_domain
    (G.singleStepDetBaseFeasible_subset_detScreeningDomain lHat)

/-- **Single-Step Deterministic Screening Invariance**: whenever the relaxed screening system is
feasible and `S` contains `detScreenedActiveSet lHat`, dropping all line constraints outside `S`
leaves the single-step deterministic UC feasible region unchanged. -/
theorem singleStepDet_screening_invariance {lHat : Fin N → ℝ} {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.detScreeningDomain lHat)
      (G.detFlowPairAffine lHat) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.detScreenedActiveSet lHat ⊆ S) :
    G.singleStepDetReducedFeasible lHat S = G.singleStepDetFeasible lHat := by
  have hpull := Optimization.pullback_feasible_eq_of_subset
    (P := G.singleStepDetBaseFeasible lHat) (g := fun ux j ↦ G.lineFlow ux.2 lHat j)
    (Q := G.detScreeningDomain lHat) (f := G.detFlowPairAffine lHat)
    (b := G.flowLimit) (π := id)
    (fun ux hux ↦ ⟨G.singleStepDetBaseFeasible_subset_detScreeningDomain lHat hux, fun _ ↦ rfl⟩)
    (G.convex_detScreeningDomain lHat) hne hsub
  ext ux
  rw [mem_singleStepDetReducedFeasible_iff, mem_singleStepDetFeasible_iff]
  simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hpull ux

/-- **Single-Step Deterministic Optimal Cost Invariance**: retaining any line subset
`S ⊇ G.detScreenedActiveSet lHat` preserves the exact optimal single-step UC cost. -/
theorem singleStepDet_screening_optVal_eq {lHat : Fin N → ℝ} {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.detScreeningDomain lHat)
      (G.detFlowPairAffine lHat) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.detScreenedActiveSet lHat ⊆ S) :
    sInf ((fun ux ↦ G.singleStepDetCost ux.2) '' G.singleStepDetReducedFeasible lHat S) =
      G.singleStepDetOptVal lHat := by
  rw [G.singleStepDet_screening_invariance hne hsub, singleStepDetOptVal_def]

/-- **Multi-Step Deterministic Screening Invariance**: across horizon `T` with arbitrary temporal
constraints `temporalSet`, if each period `t` has a nonempty relaxed screening region and
`G.detScreenedActiveSet (lHat t) ⊆ S t`, then `detReducedFeasible` equals `detFeasible`. -/
theorem det_multistep_screening_invariance {lHat : Fin T → Fin N → ℝ}
    (temporalSet : Set (Fin T → Fin N → ℝ)) {S : Fin T → Finset (Fin M)}
    (hne : ∀ t, (Optimization.symmBoxFeasible (G.detScreeningDomain (lHat t))
      (G.detFlowPairAffine (lHat t)) G.flowLimit Finset.univ).Nonempty)
    (hsub : ∀ t, G.detScreenedActiveSet (lHat t) ⊆ S t) :
    G.detReducedFeasible lHat temporalSet S = G.detFeasible lHat temporalSet := by
  have hstep : ∀ t, Optimization.symmBoxFeasible (G.detScreeningDomain (lHat t))
      (G.detFlowPairAffine (lHat t)) G.flowLimit (S t) = Optimization.symmBoxFeasible
      (G.detScreeningDomain (lHat t)) (G.detFlowPairAffine (lHat t)) G.flowLimit Finset.univ :=
    fun t ↦ Optimization.symmBoxFeasible_eq_univ_of_subset
      (G.convex_detScreeningDomain (lHat t)) (hne t) (hsub t)
  ext ux
  rw [mem_detReducedFeasible_iff, mem_detFeasible_iff]
  refine ⟨fun ⟨hbase, hS⟩ ↦ ⟨hbase, fun t j ↦ ?_⟩,
    fun ⟨hbase, hall⟩ ↦ ⟨hbase, fun t j _ ↦ hall t j⟩⟩
  rw [mem_detBaseFeasible_iff] at hbase
  have hsingle : (ux.1 t, ux.2 t) ∈ G.singleStepDetBaseFeasible (lHat t) := by
    rw [mem_singleStepDetBaseFeasible_iff]
    exact ⟨fun i ↦ hbase.1 t i, fun i ↦ hbase.2.1 t i, hbase.2.2.1 t⟩
  have hmemS : (ux.1 t, ux.2 t) ∈ Optimization.symmBoxFeasible
      (G.detScreeningDomain (lHat t)) (G.detFlowPairAffine (lHat t)) G.flowLimit (S t) := by
    rw [Optimization.mem_symmBoxFeasible_iff]
    exact ⟨G.singleStepDetBaseFeasible_subset_detScreeningDomain (lHat t) hsingle,
      fun k hk ↦ hS t k hk⟩
  have hmemUniv := hstep t ▸ hmemS
  rw [Optimization.mem_symmBoxFeasible_iff] at hmemUniv
  exact hmemUniv.2 j (Finset.mem_univ j)

/-- **Multi-Step Deterministic Optimal Cost Invariance**: periodwise screening preserves the exact
optimal multi-step UC cost over any temporal constraint set `temporalSet`. -/
theorem det_multistep_screening_optVal_eq {lHat : Fin T → Fin N → ℝ}
    (temporalSet : Set (Fin T → Fin N → ℝ)) {S : Fin T → Finset (Fin M)}
    (hne : ∀ t, (Optimization.symmBoxFeasible (G.detScreeningDomain (lHat t))
      (G.detFlowPairAffine (lHat t)) G.flowLimit Finset.univ).Nonempty)
    (hsub : ∀ t, G.detScreenedActiveSet (lHat t) ⊆ S t) :
    sInf ((fun ux ↦ G.detCost ux.2) '' G.detReducedFeasible lHat temporalSet S) =
      G.detOptVal lHat temporalSet := by
  rw [G.det_multistep_screening_invariance temporalSet hne hsub, detOptVal_def]

end DeterministicScreening

/-! ### Section 2: Robust UC Constraint Screening -/

section RobustScreening

variable {N M : ℕ} (G : PowerGrid N M)

private lemma convex_roDomain_of_linear
    (F : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (hF : ∀ x₀ x₁ ω₀ ω₁ a b i,
      F (a • x₀ + b • x₁) (a • ω₀ + b • ω₁) i = a * F x₀ ω₀ i + b * F x₁ ω₁ i)
    (β₁ β₂ lHat : Fin N → ℝ) :
    Convex ℝ {uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
      (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
      uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
      (∀ i, uxω.1 i * G.genMin i ≤ F uxω.2.1 uxω.2.2 i ∧
        F uxω.2.1 uxω.2.2 i ≤ uxω.1 i * G.genMax i) ∧
      ∑ i, F uxω.2.1 uxω.2.2 i - ∑ i, (lHat i - uxω.2.2 i) = 0} := by
  intro z₀ hz₀ z₁ hz₁ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hz₀ hz₁ ⊢
  refine ⟨fun i ↦ unit_interval_convex_comb (hz₀.1 i) (hz₁.1 i) ha hb hab,
    convex_boxUncertaintySet β₁ β₂ lHat hz₀.2.1 hz₁.2.1 ha hb hab, fun i ↦ ?_, ?_⟩
  · change (a * z₀.1 i + b * z₁.1 i) * G.genMin i ≤
        F (a • z₀.2.1 + b • z₁.2.1) (a • z₀.2.2 + b • z₁.2.2) i ∧
      F (a • z₀.2.1 + b • z₁.2.1) (a • z₀.2.2 + b • z₁.2.2) i ≤
        (a * z₀.1 i + b * z₁.1 i) * G.genMax i
    rw [hF]
    exact gen_bounds_convex_comb (hz₀.2.2.1 i) (hz₁.2.2.1 i) ha hb
  · change ∑ i, F (a • z₀.2.1 + b • z₁.2.1) (a • z₀.2.2 + b • z₁.2.2) i -
      ∑ i, (lHat i - (a * z₀.2.2 i + b * z₁.2.2 i)) = 0
    simp_rw [hF]
    rw [sum_sub_lHat_sub_eq]
    have hcomb :
        (fun i ↦ a * F z₀.2.1 z₀.2.2 i + b * F z₁.2.1 z₁.2.2 i +
          (a * z₀.2.2 i + b * z₁.2.2 i)) =
        fun i ↦ a * (F z₀.2.1 z₀.2.2 i + z₀.2.2 i) + b * (F z₁.2.1 z₁.2.2 i + z₁.2.2 i) := by
      funext i
      ring
    rw [hcomb]
    exact linear_balance_convex_comb
      ((sum_sub_lHat_sub_eq _ _ _).symm.trans hz₀.2.2.2)
      ((sum_sub_lHat_sub_eq _ _ _).symm.trans hz₁.2.2.2)
      (by rw [← add_mul, hab, one_mul])

/-- Intermediate robust UC screening domain over triples `(u, x, ω)` enforcing the affine
generation recourse policy `G.recourseDispatch x ω` across `boxUncertaintySet β₁ β₂ lHat`. -/
def roRecourseScreeningDomain (β₁ β₂ lHat : Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {uxω | (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
    uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
    (∀ i, uxω.1 i * G.genMin i ≤ G.recourseDispatch uxω.2.1 uxω.2.2 i ∧
      G.recourseDispatch uxω.2.1 uxω.2.2 i ≤ uxω.1 i * G.genMax i) ∧
    ∑ i, G.recourseDispatch uxω.2.1 uxω.2.2 i - ∑ i, (lHat i - uxω.2.2 i) = 0}

/-- Definitional expansion of `PowerGrid.roRecourseScreeningDomain`. -/
theorem roRecourseScreeningDomain_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.roRecourseScreeningDomain β₁ β₂ lHat =
      {uxω | (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
        uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
        (∀ i, uxω.1 i * G.genMin i ≤ G.recourseDispatch uxω.2.1 uxω.2.2 i ∧
          G.recourseDispatch uxω.2.1 uxω.2.2 i ≤ uxω.1 i * G.genMax i) ∧
        ∑ i, G.recourseDispatch uxω.2.1 uxω.2.2 i - ∑ i, (lHat i - uxω.2.2 i) = 0} := by
  rfl

/-- Membership characterization for `PowerGrid.roRecourseScreeningDomain`. -/
@[grind =]
theorem mem_roRecourseScreeningDomain_iff {β₁ β₂ lHat : Fin N → ℝ}
    {uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)} :
    uxω ∈ G.roRecourseScreeningDomain β₁ β₂ lHat ↔
      (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
      uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
      (∀ i, uxω.1 i * G.genMin i ≤ G.recourseDispatch uxω.2.1 uxω.2.2 i ∧
        G.recourseDispatch uxω.2.1 uxω.2.2 i ≤ uxω.1 i * G.genMax i) ∧
      ∑ i, G.recourseDispatch uxω.2.1 uxω.2.2 i - ∑ i, (lHat i - uxω.2.2 i) = 0 :=
  Iff.rfl

/-- The recourse-based robust screening domain `roRecourseScreeningDomain` is convex. -/
theorem convex_roRecourseScreeningDomain (β₁ β₂ lHat : Fin N → ℝ) :
    Convex ℝ (G.roRecourseScreeningDomain β₁ β₂ lHat) := by
  rw [roRecourseScreeningDomain_def]
  refine G.convex_roDomain_of_linear G.recourseDispatch (fun x₀ x₁ ω₀ ω₁ a b i ↦ ?_) β₁ β₂ lHat
  simp only [recourseDispatch_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Relaxed LP domain of the robust UC screening model over triples `(u, x', ω)` with
independent dispatch variable `x'` replacing the affine recourse law. -/
def roScreeningDomain (β₁ β₂ lHat : Fin N → ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {uxω | (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
    uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
    (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
    ∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0}

/-- Definitional expansion of `PowerGrid.roScreeningDomain`. -/
theorem roScreeningDomain_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.roScreeningDomain β₁ β₂ lHat =
      {uxω | (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
        uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
        (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
        ∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0} := by
  rfl

/-- Membership characterization for `PowerGrid.roScreeningDomain`. -/
@[grind =]
theorem mem_roScreeningDomain_iff {β₁ β₂ lHat : Fin N → ℝ}
    {uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)} :
    uxω ∈ G.roScreeningDomain β₁ β₂ lHat ↔
      (∀ i, 0 ≤ uxω.1 i ∧ uxω.1 i ≤ 1) ∧
      uxω.2.2 ∈ boxUncertaintySet β₁ β₂ lHat ∧
      (∀ i, uxω.1 i * G.genMin i ≤ uxω.2.1 i ∧ uxω.2.1 i ≤ uxω.1 i * G.genMax i) ∧
      ∑ i, uxω.2.1 i - ∑ i, (lHat i - uxω.2.2 i) = 0 :=
  Iff.rfl

/-- The relaxed robust UC screening domain `roScreeningDomain` is convex. -/
theorem convex_roScreeningDomain (β₁ β₂ lHat : Fin N → ℝ) :
    Convex ℝ (G.roScreeningDomain β₁ β₂ lHat) := by
  rw [roScreeningDomain_def]
  exact G.convex_roDomain_of_linear (fun x _ ↦ x) (fun _ _ _ _ _ _ _ ↦ rfl) β₁ β₂ lHat

/-- Realized DC line flow on line `j` as an affine functional on `(u, x', ω)`. -/
def roFlowAffine (lHat : Fin N → ℝ) (j : Fin M) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →ᵃ[ℝ] ℝ where
  toFun uxω := G.lineFlow uxω.2.1 (lHat - uxω.2.2) j
  linear :=
    { toFun := fun v ↦ ∑ i, G.ptdf i j * (v.2.1 i + v.2.2 i)
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, lineFlow_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.sub_apply]; ring

/-- Function-level definitional expansion of `PowerGrid.roFlowAffine`. -/
theorem roFlowAffine_def (lHat : Fin N → ℝ) (j : Fin M) :
    (G.roFlowAffine lHat j : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun uxω ↦ G.lineFlow uxω.2.1 (lHat - uxω.2.2) j := by
  rfl

/-- Pointwise evaluation formula for `PowerGrid.roFlowAffine`. -/
@[simp, grind =]
theorem roFlowAffine_apply (lHat : Fin N → ℝ) (j : Fin M)
    (uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    G.roFlowAffine lHat j uxω = G.lineFlow uxω.2.1 (lHat - uxω.2.2) j := by
  rfl

/-- Realized DC line flow under affine recourse as an affine functional on `(u, x, ω)`. -/
def roRecourseFlowAffine (lHat : Fin N → ℝ) (j : Fin M) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →ᵃ[ℝ] ℝ where
  toFun uxω := G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j
  linear :=
    { toFun := fun v ↦
        ∑ i, G.ptdf i j * (G.recourseDispatch v.2.1 v.2.2 i + v.2.2 i)
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [G.recourseDispatch_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
            Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [G.recourseDispatch_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, ← Finset.mul_sum]; ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, lineFlow_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [G.recourseDispatch_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.sub_apply, Finset.sum_add_distrib]; ring

/-- Function-level definitional expansion of `PowerGrid.roRecourseFlowAffine`. -/
theorem roRecourseFlowAffine_def (lHat : Fin N → ℝ) (j : Fin M) :
    (G.roRecourseFlowAffine lHat j : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun uxω ↦ G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j := by rfl

/-- Pointwise evaluation formula for `PowerGrid.roRecourseFlowAffine`. -/
@[simp, grind =]
theorem roRecourseFlowAffine_apply (lHat : Fin N → ℝ) (j : Fin M)
    (uxω : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    G.roRecourseFlowAffine lHat j uxω =
      G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j := by rfl

/-- Screened active line set of the recourse-coupled robust UC screening formulation. -/
noncomputable def roRecourseScreenedActiveSet (β₁ β₂ lHat : Fin N → ℝ) : Finset (Fin M) :=
  Optimization.screenedActiveSet (G.roRecourseScreeningDomain β₁ β₂ lHat)
    (G.roRecourseFlowAffine lHat) G.flowLimit

/-- Definitional expansion of `PowerGrid.roRecourseScreenedActiveSet`. -/
theorem roRecourseScreenedActiveSet_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.roRecourseScreenedActiveSet β₁ β₂ lHat = Optimization.screenedActiveSet
      (G.roRecourseScreeningDomain β₁ β₂ lHat) (G.roRecourseFlowAffine lHat) G.flowLimit := by rfl

/-- Membership characterization for `PowerGrid.roRecourseScreenedActiveSet`. -/
@[grind =]
theorem mem_roRecourseScreenedActiveSet_iff {β₁ β₂ lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.roRecourseScreenedActiveSet β₁ β₂ lHat ↔
      ¬ (∀ uxω ∈ G.roRecourseScreeningDomain β₁ β₂ lHat,
        (∀ k ≠ j,
          -G.flowLimit k ≤ G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) k ∧
            G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) k ≤
              G.flowLimit k) →
        -G.flowLimit j < G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j ∧
          G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j <
            G.flowLimit j) := by
  rw [roRecourseScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff]
  simp only [roRecourseFlowAffine_apply]

/-- Existential witness characterization for `PowerGrid.roRecourseScreenedActiveSet`. -/
theorem mem_roRecourseScreenedActiveSet_iff_exists {β₁ β₂ lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.roRecourseScreenedActiveSet β₁ β₂ lHat ↔
      ∃ uxω ∈ G.roRecourseScreeningDomain β₁ β₂ lHat,
        (∀ k ≠ j,
          -G.flowLimit k ≤ G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) k ∧
            G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) k ≤
              G.flowLimit k) ∧
        (G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j ≤ -G.flowLimit j ∨
          G.flowLimit j ≤ G.lineFlow (G.recourseDispatch uxω.2.1 uxω.2.2) (lHat - uxω.2.2) j) := by
  rw [roRecourseScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [roRecourseFlowAffine_apply]

/-- Screened active line set of the relaxed robust UC screening formulation. -/
noncomputable def roScreenedActiveSet (β₁ β₂ lHat : Fin N → ℝ) : Finset (Fin M) :=
  Optimization.screenedActiveSet (G.roScreeningDomain β₁ β₂ lHat)
    (G.roFlowAffine lHat) G.flowLimit

/-- Definitional expansion of `PowerGrid.roScreenedActiveSet`. -/
theorem roScreenedActiveSet_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.roScreenedActiveSet β₁ β₂ lHat = Optimization.screenedActiveSet
      (G.roScreeningDomain β₁ β₂ lHat) (G.roFlowAffine lHat) G.flowLimit := by rfl

/-- Membership characterization for `PowerGrid.roScreenedActiveSet`. -/
@[grind =]
theorem mem_roScreenedActiveSet_iff {β₁ β₂ lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.roScreenedActiveSet β₁ β₂ lHat ↔
      ¬ (∀ uxω ∈ G.roScreeningDomain β₁ β₂ lHat,
        (∀ k ≠ j,
          -G.flowLimit k ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ∧
            G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ≤ G.flowLimit k) →
        -G.flowLimit j < G.lineFlow uxω.2.1 (lHat - uxω.2.2) j ∧
          G.lineFlow uxω.2.1 (lHat - uxω.2.2) j < G.flowLimit j) := by
  rw [roScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff]
  simp only [roFlowAffine_apply]

/-- Existential witness characterization for `PowerGrid.roScreenedActiveSet`. -/
theorem mem_roScreenedActiveSet_iff_exists {β₁ β₂ lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.roScreenedActiveSet β₁ β₂ lHat ↔
      ∃ uxω ∈ G.roScreeningDomain β₁ β₂ lHat,
        (∀ k ≠ j,
          -G.flowLimit k ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ∧
            G.lineFlow uxω.2.1 (lHat - uxω.2.2) k ≤ G.flowLimit k) ∧
        (G.lineFlow uxω.2.1 (lHat - uxω.2.2) j ≤ -G.flowLimit j ∨
          G.flowLimit j ≤ G.lineFlow uxω.2.1 (lHat - uxω.2.2) j) := by
  rw [roScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [roFlowAffine_apply]

/-- Actual active transmission lines of the robust UC model. -/
noncomputable def roRealActiveSet (β₁ β₂ lHat : Fin N → ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ ux ∈ G.robustBaseFeasible β₁ β₂ lHat, ∃ ω ∈ boxUncertaintySet β₁ β₂ lHat,
      (∀ ω' ∈ boxUncertaintySet β₁ β₂ lHat, ∀ k ≠ j,
        -G.flowLimit k ≤ G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ∧
          G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ≤ G.flowLimit k) ∧
      (G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ -G.flowLimit j ∨
        G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j)

/-- Definitional expansion of `PowerGrid.roRealActiveSet`. -/
theorem roRealActiveSet_def (β₁ β₂ lHat : Fin N → ℝ) :
    G.roRealActiveSet β₁ β₂ lHat =
      (by classical exact Finset.univ.filter fun j ↦
        ∃ ux ∈ G.robustBaseFeasible β₁ β₂ lHat, ∃ ω ∈ boxUncertaintySet β₁ β₂ lHat,
          (∀ ω' ∈ boxUncertaintySet β₁ β₂ lHat, ∀ k ≠ j,
            -G.flowLimit k ≤ G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ∧
              G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ≤ G.flowLimit k) ∧
          (G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ -G.flowLimit j ∨
            G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j)) := by rfl

/-- Membership characterization for `PowerGrid.roRealActiveSet`. -/
@[grind =]
theorem mem_roRealActiveSet_iff {β₁ β₂ lHat : Fin N → ℝ} {j : Fin M} :
    j ∈ G.roRealActiveSet β₁ β₂ lHat ↔
      ∃ ux ∈ G.robustBaseFeasible β₁ β₂ lHat, ∃ ω ∈ boxUncertaintySet β₁ β₂ lHat,
        (∀ ω' ∈ boxUncertaintySet β₁ β₂ lHat, ∀ k ≠ j,
          -G.flowLimit k ≤ G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ∧
            G.lineFlow (G.recourseDispatch ux.2 ω') (lHat - ω') k ≤ G.flowLimit k) ∧
        (G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j ≤ -G.flowLimit j ∨
          G.flowLimit j ≤ G.lineFlow (G.recourseDispatch ux.2 ω) (lHat - ω) j) := by
  classical
  rw [roRealActiveSet_def]
  simp

/-- Relaxing the affine recourse law to an independent dispatch variable `x'` enlarges the
screened active line set: `roRecourseScreenedActiveSet ⊆ roScreenedActiveSet`. -/
theorem roRecourseScreenedActiveSet_subset_roScreenedActiveSet (β₁ β₂ lHat : Fin N → ℝ) :
    G.roRecourseScreenedActiveSet β₁ β₂ lHat ⊆ G.roScreenedActiveSet β₁ β₂ lHat := by
  refine Optimization.screenedActiveSet_subset_of_proj
    (π := fun uxω ↦ (uxω.1, G.recourseDispatch uxω.2.1 uxω.2.2, uxω.2.2)) ?_
  intro uxω huxω
  rw [mem_roRecourseScreeningDomain_iff] at huxω
  rw [mem_roScreeningDomain_iff]
  exact ⟨⟨huxω.1, huxω.2.1, huxω.2.2.1, huxω.2.2.2⟩, fun _ ↦ rfl⟩

private lemma robustBaseFeasible_lift_mem_roScreeningDomain {β₁ β₂ lHat : Fin N → ℝ}
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} (hux : ux ∈ G.robustBaseFeasible β₁ β₂ lHat)
    {ω : Fin N → ℝ} (hω : ω ∈ boxUncertaintySet β₁ β₂ lHat) :
    (ux.1, G.recourseDispatch ux.2 ω, ω) ∈ G.roScreeningDomain β₁ β₂ lHat := by
  rw [mem_robustBaseFeasible_iff] at hux
  rw [mem_roScreeningDomain_iff]
  refine ⟨fun i ↦ ?_, hω, (hux.2 ω hω).1, (hux.2 ω hω).2⟩
  rcases hux.1 i with hu | hu <;> rw [hu] <;> norm_num

/-- **Robust Screening Active-Set Inclusion**: every actual active line of the robust UC model
belongs to the relaxed robust screened active set `roScreenedActiveSet`. -/
theorem roRealActiveSet_subset_roScreenedActiveSet (β₁ β₂ lHat : Fin N → ℝ) :
    G.roRealActiveSet β₁ β₂ lHat ⊆ G.roScreenedActiveSet β₁ β₂ lHat := by
  intro j hj
  rw [mem_roRealActiveSet_iff] at hj
  rw [mem_roScreenedActiveSet_iff_exists]
  rcases hj with ⟨ux, hux, ω, hω, hother, hviol⟩
  exact ⟨(ux.1, G.recourseDispatch ux.2 ω, ω),
    G.robustBaseFeasible_lift_mem_roScreeningDomain hux hω,
    fun k hk ↦ hother ω hω k hk, hviol⟩

/-- **Robust UC Screening Feasibility Invariance**: whenever the relaxed robust screening system
is feasible and `S` contains `roScreenedActiveSet β₁ β₂ lHat`, retaining only the line limits
in `S` leaves the robust UC feasible region unchanged. -/
theorem robust_screening_invariance {β₁ β₂ lHat : Fin N → ℝ} {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.roScreeningDomain β₁ β₂ lHat)
      (G.roFlowAffine lHat) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.roScreenedActiveSet β₁ β₂ lHat ⊆ S) :
    G.robustReducedFeasible β₁ β₂ lHat S = G.robustFeasible β₁ β₂ lHat := by
  have hpull := Optimization.family_pullback_feasible_eq_of_subset
    (P := G.robustBaseFeasible β₁ β₂ lHat) (α := ↥(boxUncertaintySet β₁ β₂ lHat))
    (g := fun ω ux j ↦ G.lineFlow (G.recourseDispatch ux.2 ω.1) (lHat - ω.1) j)
    (Q := G.roScreeningDomain β₁ β₂ lHat) (f := G.roFlowAffine lHat) (b := G.flowLimit)
    (π := fun ω ux ↦ (ux.1, G.recourseDispatch ux.2 ω.1, ω.1))
    (fun ω ux hux ↦ ⟨G.robustBaseFeasible_lift_mem_roScreeningDomain hux ω.2, fun _ ↦ rfl⟩)
    (G.convex_roScreeningDomain β₁ β₂ lHat) hne hsub
  ext ux
  rw [mem_robustReducedFeasible_iff, mem_robustFeasible_iff]
  have hiff := Set.ext_iff.mp hpull ux
  simpa only [Set.mem_ofPred_eq, Subtype.forall] using hiff

/-- **Robust UC Optimal Cost Invariance**: retaining any line subset
`S ⊇ G.roScreenedActiveSet β₁ β₂ lHat` preserves the exact worst-case optimal robust UC cost. -/
theorem robust_screening_optVal_eq {β₁ β₂ lHat : Fin N → ℝ} {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.roScreeningDomain β₁ β₂ lHat)
      (G.roFlowAffine lHat) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.roScreenedActiveSet β₁ β₂ lHat ⊆ S) :
    sInf ((fun ux ↦ G.robustWorstCaseCost β₁ β₂ lHat ux.2) ''
      G.robustReducedFeasible β₁ β₂ lHat S) = G.robustOptVal β₁ β₂ lHat := by
  rw [G.robust_screening_invariance hne hsub, robustOptVal_def]

/-- Whenever forecast error `ω` belongs to `boxUncertaintySet β₁ β₂ lHat`, every line active in
deterministic screening at realized load `lHat - ω` is also active in robust screening:
`detScreenedActiveSet (lHat - ω) ⊆ roScreenedActiveSet β₁ β₂ lHat`. -/
theorem detScreenedActiveSet_subset_roScreenedActiveSet {β₁ β₂ lHat ω : Fin N → ℝ}
    (hω : ω ∈ boxUncertaintySet β₁ β₂ lHat) :
    G.detScreenedActiveSet (lHat - ω) ⊆ G.roScreenedActiveSet β₁ β₂ lHat := by
  refine Optimization.screenedActiveSet_subset_of_proj
    (π := fun ux ↦ (ux.1, ux.2, ω)) ?_
  intro ux hux
  rw [mem_detScreeningDomain_iff] at hux
  rw [mem_roScreeningDomain_iff]
  refine ⟨⟨hux.1, hω, hux.2.1, ?_⟩, fun k ↦ ?_⟩
  · simpa only [Pi.sub_apply] using hux.2.2
  · simp only [detFlowPairAffine_apply, roFlowAffine_apply]

/-- Whenever forecast error `ω` belongs to `boxUncertaintySet β₁ β₂ lHat`, every actual active
line of single-step deterministic UC at realized load `lHat - ω` belongs to
`roScreenedActiveSet β₁ β₂ lHat`. -/
theorem detRealActiveSet_subset_roScreenedActiveSet {β₁ β₂ lHat ω : Fin N → ℝ}
    (hω : ω ∈ boxUncertaintySet β₁ β₂ lHat) :
    G.detRealActiveSet (lHat - ω) ⊆ G.roScreenedActiveSet β₁ β₂ lHat :=
  (G.detRealActiveSet_subset_detScreenedActiveSet (lHat - ω)).trans
    (G.detScreenedActiveSet_subset_roScreenedActiveSet hω)

/-- **Deterministic UC Invariance under Robust Screening (`Testing 3`)**: for any forecast error
`ω ∈ boxUncertaintySet β₁ β₂ lHat`, whenever the relaxed deterministic screening region at realized
load `lHat - ω` is nonempty and `G.roScreenedActiveSet β₁ β₂ lHat ⊆ S`, dropping all lines outside
`S` preserves the single-step deterministic UC feasible region at `lHat - ω` identically. -/
theorem det_using_roScreening_invariance {β₁ β₂ lHat ω : Fin N → ℝ} {S : Finset (Fin M)}
    (hω : ω ∈ boxUncertaintySet β₁ β₂ lHat)
    (hne : (Optimization.symmBoxFeasible (G.detScreeningDomain (lHat - ω))
      (G.detFlowPairAffine (lHat - ω)) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.roScreenedActiveSet β₁ β₂ lHat ⊆ S) :
    G.singleStepDetReducedFeasible (lHat - ω) S = G.singleStepDetFeasible (lHat - ω) :=
  G.singleStepDet_screening_invariance hne
    fun _ hj ↦ hsub (G.detScreenedActiveSet_subset_roScreenedActiveSet hω hj)

/-- **Deterministic UC Optimal Cost Invariance under Robust Screening (`Testing 3`)**: for any
forecast error `ω ∈ boxUncertaintySet β₁ β₂ lHat`, retaining
`S ⊇ G.roScreenedActiveSet β₁ β₂ lHat` preserves the exact optimal single-step deterministic UC
cost at realized load `lHat - ω`. -/
theorem det_using_roScreening_optVal_eq {β₁ β₂ lHat ω : Fin N → ℝ} {S : Finset (Fin M)}
    (hω : ω ∈ boxUncertaintySet β₁ β₂ lHat)
    (hne : (Optimization.symmBoxFeasible (G.detScreeningDomain (lHat - ω))
      (G.detFlowPairAffine (lHat - ω)) G.flowLimit Finset.univ).Nonempty)
    (hsub : G.roScreenedActiveSet β₁ β₂ lHat ⊆ S) :
    sInf ((fun ux ↦ G.singleStepDetCost ux.2) ''
      G.singleStepDetReducedFeasible (lHat - ω) S) = G.singleStepDetOptVal (lHat - ω) := by
  rw [G.det_using_roScreening_invariance hω hne hsub, singleStepDetOptVal_def]

end RobustScreening

/-! ### Section 3: Repaired Chance-Constrained UC Screening -/

section ChanceConstrainedScreening

variable {N M : ℕ} (G : PowerGrid N M)

/-- Convex LP domain of the repaired chance-constrained UC screening model over triples
`(u, x, r)` with reserve margins `r i ≥ |G.participation i| * G.totalMismatchStd S_cov *
Φ⁻¹(1 - εx)` tightening nominal generation limits. -/
def ccScreeningDomain (S_cov : Matrix (Fin N) (Fin N) ℝ) (lHat : Fin N → ℝ) (εx : ℝ) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {uxr | (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
    (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
      uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
    (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
    ∑ i, uxr.2.1 i - ∑ i, lHat i = 0}

/-- Definitional expansion of `PowerGrid.ccScreeningDomain`. -/
theorem ccScreeningDomain_def (S_cov : Matrix (Fin N) (Fin N) ℝ) (lHat : Fin N → ℝ) (εx : ℝ) :
    G.ccScreeningDomain S_cov lHat εx =
      {uxr | (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
        (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
          uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
        (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
        ∑ i, uxr.2.1 i - ∑ i, lHat i = 0} := by
  rfl

/-- Membership characterization for `PowerGrid.ccScreeningDomain`. -/
@[grind =]
theorem mem_ccScreeningDomain_iff {S_cov : Matrix (Fin N) (Fin N) ℝ} {lHat : Fin N → ℝ} {εx : ℝ}
    {uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)} :
    uxr ∈ G.ccScreeningDomain S_cov lHat εx ↔
      (∀ i, 0 ≤ uxr.1 i ∧ uxr.1 i ≤ 1) ∧
      (∀ i, uxr.1 i * G.genMin i + uxr.2.2 i ≤ uxr.2.1 i ∧
        uxr.2.1 i ≤ uxr.1 i * G.genMax i - uxr.2.2 i) ∧
      (∀ i, |G.participation i| * G.totalMismatchStd S_cov *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ uxr.2.2 i) ∧
      ∑ i, uxr.2.1 i - ∑ i, lHat i = 0 :=
  Iff.rfl

/-- The chance-constrained UC screening domain `ccScreeningDomain` is convex. -/
theorem convex_ccScreeningDomain (S_cov : Matrix (Fin N) (Fin N) ℝ) (lHat : Fin N → ℝ) (εx : ℝ) :
    Convex ℝ (G.ccScreeningDomain S_cov lHat εx) := by
  intro z₀ hz₀ z₁ hz₁ a b ha hb hab
  rw [mem_ccScreeningDomain_iff] at hz₀ hz₁ ⊢
  refine ⟨fun i ↦ unit_interval_convex_comb (hz₀.1 i) (hz₁.1 i) ha hb hab,
    fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · change (a * z₀.1 i + b * z₁.1 i) * G.genMin i + (a * z₀.2.2 i + b * z₁.2.2 i) ≤
        a * z₀.2.1 i + b * z₁.2.1 i ∧
      a * z₀.2.1 i + b * z₁.2.1 i ≤
        (a * z₀.1 i + b * z₁.1 i) * G.genMax i - (a * z₀.2.2 i + b * z₁.2.2 i)
    have h0 := (hz₀.2.1 i).1; have h1 := (hz₁.2.1 i).1
    have h2 := (hz₀.2.1 i).2; have h3 := (hz₁.2.1 i).2
    constructor <;> nlinarith
  · change |G.participation i| * G.totalMismatchStd S_cov *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx) ≤ a * z₀.2.2 i + b * z₁.2.2 i
    calc
      _ = a * _ + b * _ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * z₀.2.2 i + b * z₁.2.2 i :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₀.2.2.1 i) ha)
          (mul_le_mul_of_nonneg_left (hz₁.2.2.1 i) hb)
  · change ∑ i, (a * z₀.2.1 i + b * z₁.2.1 i) - ∑ i, lHat i = 0
    exact linear_balance_convex_comb hz₀.2.2.2 hz₁.2.2.2 (by rw [← add_mul, hab, one_mul])

/-- Nominal DC line flow on line `j` as an affine functional on `(u, x, r)`. -/
def ccFlowTripleAffine (lHat : Fin N → ℝ) (j : Fin M) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →ᵃ[ℝ] ℝ where
  toFun uxr := G.lineFlow uxr.2.1 lHat j
  linear :=
    { toFun := fun v ↦ (G.lineFlowAffine lHat j).linear v.2.1
      map_add' := fun u v ↦ (G.lineFlowAffine lHat j).linear.map_add u.2.1 v.2.1
      map_smul' := fun c v ↦ (G.lineFlowAffine lHat j).linear.map_smul c v.2.1 }
  map_vadd' p v := by
    simpa only [vadd_eq_add, Prod.snd_add, Prod.fst_add, lineFlowAffine_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using (G.lineFlowAffine lHat j).map_vadd p.2.1 v.2.1

/-- Function-level definitional expansion of `PowerGrid.ccFlowTripleAffine`. -/
theorem ccFlowTripleAffine_def (lHat : Fin N → ℝ) (j : Fin M) :
    (G.ccFlowTripleAffine lHat j : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ) =
      fun uxr ↦ G.lineFlow uxr.2.1 lHat j := by rfl

/-- Pointwise evaluation formula for `PowerGrid.ccFlowTripleAffine`. -/
@[simp, grind =]
theorem ccFlowTripleAffine_apply (lHat : Fin N → ℝ) (j : Fin M)
    (uxr : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    G.ccFlowTripleAffine lHat j uxr = G.lineFlow uxr.2.1 lHat j := by rfl

/-- Screened active line set of the repaired chance-constrained UC screening model. -/
noncomputable def ccScreenedActiveSet (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (lHat : Fin N → ℝ) (εx εf : ℝ) : Finset (Fin M) :=
  Optimization.screenedActiveSet (G.ccScreeningDomain S_cov lHat εx)
    (G.ccFlowTripleAffine lHat) (G.ccEffectiveFlowLimit S_cov εf)

/-- Definitional expansion of `PowerGrid.ccScreenedActiveSet`. -/
theorem ccScreenedActiveSet_def (S_cov : Matrix (Fin N) (Fin N) ℝ)
    (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.ccScreenedActiveSet S_cov lHat εx εf = Optimization.screenedActiveSet
      (G.ccScreeningDomain S_cov lHat εx) (G.ccFlowTripleAffine lHat)
      (G.ccEffectiveFlowLimit S_cov εf) := by rfl

/-- Membership characterization for `PowerGrid.ccScreenedActiveSet`. -/
@[grind =]
theorem mem_ccScreenedActiveSet_iff {S_cov : Matrix (Fin N) (Fin N) ℝ}
    {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccScreenedActiveSet S_cov lHat εx εf ↔
      ¬ (∀ uxr ∈ G.ccScreeningDomain S_cov lHat εx,
        (∀ k ≠ j,
          -G.ccEffectiveFlowLimit S_cov εf k ≤ G.lineFlow uxr.2.1 lHat k ∧
            G.lineFlow uxr.2.1 lHat k ≤ G.ccEffectiveFlowLimit S_cov εf k) →
        -G.ccEffectiveFlowLimit S_cov εf j < G.lineFlow uxr.2.1 lHat j ∧
          G.lineFlow uxr.2.1 lHat j < G.ccEffectiveFlowLimit S_cov εf j) := by
  rw [ccScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff]
  simp only [ccFlowTripleAffine_apply]

/-- Existential witness characterization for `PowerGrid.ccScreenedActiveSet`. -/
theorem mem_ccScreenedActiveSet_iff_exists {S_cov : Matrix (Fin N) (Fin N) ℝ}
    {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccScreenedActiveSet S_cov lHat εx εf ↔
      ∃ uxr ∈ G.ccScreeningDomain S_cov lHat εx,
        (∀ k ≠ j,
          -G.ccEffectiveFlowLimit S_cov εf k ≤ G.lineFlow uxr.2.1 lHat k ∧
            G.lineFlow uxr.2.1 lHat k ≤ G.ccEffectiveFlowLimit S_cov εf k) ∧
        (G.lineFlow uxr.2.1 lHat j ≤ -G.ccEffectiveFlowLimit S_cov εf j ∨
          G.ccEffectiveFlowLimit S_cov εf j ≤ G.lineFlow uxr.2.1 lHat j) := by
  rw [ccScreenedActiveSet_def, Optimization.mem_screenedActiveSet_iff_exists]
  simp only [ccFlowTripleAffine_apply]

/-- Actual active transmission lines of chance-constrained UC, defined directly via
`G.ccBaseFeasible P ω lHat εx` and the two-sided transmission line chance constraints. -/
noncomputable def ccRealActiveSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    ¬ (∀ ux ∈ G.ccBaseFeasible P ω lHat εx,
      (∀ k ≠ j,
        P.real {ω' | -G.flowLimit k ≤
          G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k} ≥ 1 - εf ∧
        P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k ≤
          G.flowLimit k} ≥ 1 - εf) →
      1 - εf < P.real {ω' | -G.flowLimit j ≤
        G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ∧
      1 - εf < P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
        G.flowLimit j})

/-- Definitional expansion of `PowerGrid.ccRealActiveSet`. -/
theorem ccRealActiveSet_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : Ω → EuclideanSpace ℝ (Fin N)) (lHat : Fin N → ℝ) (εx εf : ℝ) :
    G.ccRealActiveSet P ω lHat εx εf =
      (by classical exact Finset.univ.filter fun j ↦
        ¬ (∀ ux ∈ G.ccBaseFeasible P ω lHat εx,
          (∀ k ≠ j,
            P.real {ω' | -G.flowLimit k ≤
              G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k} ≥ 1 - εf ∧
            P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k ≤
              G.flowLimit k} ≥ 1 - εf) →
          1 - εf < P.real {ω' | -G.flowLimit j ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ∧
          1 - εf < P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
            G.flowLimit j})) := by rfl

/-- Membership characterization for `PowerGrid.ccRealActiveSet`. -/
@[grind =]
theorem mem_ccRealActiveSet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccRealActiveSet P ω lHat εx εf ↔
      ¬ (∀ ux ∈ G.ccBaseFeasible P ω lHat εx,
        (∀ k ≠ j,
          P.real {ω' | -G.flowLimit k ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k} ≥ 1 - εf ∧
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k ≤
            G.flowLimit k} ≥ 1 - εf) →
        1 - εf < P.real {ω' | -G.flowLimit j ≤
          G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ∧
        1 - εf < P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
          G.flowLimit j}) := by
  classical
  rw [ccRealActiveSet_def]
  simp

/-- Existential witness characterization for `PowerGrid.ccRealActiveSet`. -/
theorem mem_ccRealActiveSet_iff_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {lHat : Fin N → ℝ} {εx εf : ℝ} {j : Fin M} :
    j ∈ G.ccRealActiveSet P ω lHat εx εf ↔
      ∃ ux ∈ G.ccBaseFeasible P ω lHat εx,
        (∀ k ≠ j,
          P.real {ω' | -G.flowLimit k ≤
            G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k} ≥ 1 - εf ∧
          P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') k ≤
            G.flowLimit k} ≥ 1 - εf) ∧
        (P.real {ω' | -G.flowLimit j ≤
          G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j} ≤ 1 - εf ∨
         P.real {ω' | G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j ≤
          G.flowLimit j} ≤ 1 - εf) := by
  rw [mem_ccRealActiveSet_iff]
  push Not
  simp only [imp_iff_not_or, not_lt]

private lemma ccBaseFeasible_lift_mem_ccScreeningDomain {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    {lHat : Fin N → ℝ} {εx : ℝ} (hεx : εx ∈ Set.Ioo 0 1)
    {ux : (Fin N → ℝ) × (Fin N → ℝ)} (hux : ux ∈ G.ccBaseFeasible P ω lHat εx) :
    (ux.1, ux.2, fun i ↦ |G.participation i| * G.totalMismatchStd S_cov *
      (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)) ∈
      G.ccScreeningDomain S_cov lHat εx := by
  rw [mem_ccBaseFeasible_iff] at hux
  rw [mem_ccScreeningDomain_iff]
  have hprob : IsProbabilityMeasure P := hω.isProbabilityMeasure
  have hneΩ : Nonempty Ω := by
    by_contra hnot
    have hempty : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hnot)
    have h1 : P Set.univ = 1 := measure_univ
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hneΩ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ le_rfl, ?_⟩
  · rcases hux.1 i with hu | hu <;> rw [hu] <;> norm_num
  · exact (G.ccGenChance_iff hS hω ux.1 ux.2 hεx i).mp (hux.2.1 i)
  · exact (G.recourse_balance_eq hsum ux.2 lHat (ω ω₀)).symm.trans (hux.2.2 ω₀)

/-- **Repaired CC-UC Screening Active-Set Inclusion**: under `∑ i, G.participation i = 1` and
centered Gaussian forecast errors with covariance `S_cov`, every actual active line of the
chance-constrained UC model belongs to `G.ccScreenedActiveSet S_cov lHat εx εf`. -/
theorem ccRealActiveSet_subset_ccScreenedActiveSet {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    (lHat : Fin N → ℝ) {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (hεf : εf ∈ Set.Ioo 0 1) :
    G.ccRealActiveSet P ω lHat εx εf ⊆ G.ccScreenedActiveSet S_cov lHat εx εf := by
  intro j hj
  rw [mem_ccRealActiveSet_iff_exists] at hj
  rw [mem_ccScreenedActiveSet_iff_exists]
  rcases hj with ⟨ux, hux, hother, hviol⟩
  let r : Fin N → ℝ := fun i ↦ |G.participation i| * G.totalMismatchStd S_cov *
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)
  refine ⟨(ux.1, ux.2, r),
    G.ccBaseFeasible_lift_mem_ccScreeningDomain hsum hS hω hεx hux, fun k hk ↦ ?_, ?_⟩
  · rw [← abs_le]
    exact (G.ccFlowChance_iff hS hω ux.2 lHat hεf k).mp (hother k hk)
  · have hflow : ∀ ω',
        G.lineFlow (G.recourseDispatch ux.2 (ω ω')) (lHat - ω ω') j =
          G.lineFlow ux.2 lHat j + ⟪G.ccFlowDir j, ω ω'⟫ :=
      fun ω' ↦ G.ccLineFlow_eq_add_inner ux.2 lHat (ω ω') j
    simp_rw [hflow] at hviol
    rcases hviol with hlo | hhi
    · have h := prob_le_add_inner_le_of_hasLaw hS hω (G.ccFlowDir j)
        (G.lineFlow ux.2 lHat j) (-G.flowLimit j) hεf hlo
      rw [← ccFlowStd_apply] at h
      left
      rw [ccEffectiveFlowLimit_apply]
      linarith
    · have h := prob_add_inner_le_le_of_hasLaw hS hω (G.ccFlowDir j)
        (G.lineFlow ux.2 lHat j) (G.flowLimit j) hεf hhi
      rw [← ccFlowStd_apply] at h
      right
      rw [ccEffectiveFlowLimit_apply]
      linarith

/-- **Repaired CC-UC Screening Feasibility Invariance**: when `∑ i, G.participation i = 1`,
forecast errors follow `N(0, S_cov)`, the relaxed CC screening region is nonempty, and
`G.ccScreenedActiveSet S_cov lHat εx εf ⊆ S`, dropping all line chance constraints outside `S`
leaves the chance-constrained UC feasible region unchanged. -/
theorem cc_screening_invariance {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    {lHat : Fin N → ℝ} {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (hεf : εf ∈ Set.Ioo 0 1)
    {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.ccScreeningDomain S_cov lHat εx)
      (G.ccFlowTripleAffine lHat) (G.ccEffectiveFlowLimit S_cov εf) Finset.univ).Nonempty)
    (hsub : G.ccScreenedActiveSet S_cov lHat εx εf ⊆ S) :
    G.ccReducedFeasible P ω lHat εx εf S = G.ccFeasible P ω lHat εx εf := by
  let r : Fin N → ℝ := fun i ↦ |G.participation i| * G.totalMismatchStd S_cov *
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εx)
  have hpull := Optimization.pullback_feasible_eq_of_subset
    (P := G.ccBaseFeasible P ω lHat εx) (g := fun ux j ↦ G.lineFlow ux.2 lHat j)
    (Q := G.ccScreeningDomain S_cov lHat εx) (f := G.ccFlowTripleAffine lHat)
    (b := G.ccEffectiveFlowLimit S_cov εf) (π := fun ux ↦ (ux.1, ux.2, r))
    (fun ux hux ↦ ⟨G.ccBaseFeasible_lift_mem_ccScreeningDomain hsum hS hω hεx hux, fun _ ↦ rfl⟩)
    (G.convex_ccScreeningDomain S_cov lHat εx) hne hsub
  ext ux
  rw [mem_ccReducedFeasible_def_iff, mem_ccFeasible_iff]
  have hiff := Set.ext_iff.mp hpull ux
  simp only [Set.mem_ofPred_eq, ← abs_le] at hiff
  simp_rw [G.ccFlowChance_iff hS hω ux.2 lHat hεf]
  exact hiff

/-- **Repaired CC-UC Optimal Cost Invariance**: retaining any line subset
`S ⊇ G.ccScreenedActiveSet S_cov lHat εx εf` preserves the exact expected optimal cost of
chance-constrained UC. -/
theorem cc_screening_optVal_eq {Ω : Type*} [MeasurableSpace Ω]
    (hsum : ∑ i, G.participation i = 1) {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ (Fin N)} {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef)
    (hω : ProbabilityTheory.HasLaw ω (ProbabilityTheory.multivariateGaussian 0 S_cov) P)
    {lHat : Fin N → ℝ} {εx εf : ℝ} (hεx : εx ∈ Set.Ioo 0 1) (hεf : εf ∈ Set.Ioo 0 1)
    {S : Finset (Fin M)}
    (hne : (Optimization.symmBoxFeasible (G.ccScreeningDomain S_cov lHat εx)
      (G.ccFlowTripleAffine lHat) (G.ccEffectiveFlowLimit S_cov εf) Finset.univ).Nonempty)
    (hsub : G.ccScreenedActiveSet S_cov lHat εx εf ⊆ S) :
    sInf ((fun ux ↦ G.ccExpectedCost P ω ux.2) '' G.ccReducedFeasible P ω lHat εx εf S) =
      G.ccOptVal P ω lHat εx εf := by
  rw [G.cc_screening_invariance hsum hS hω hεx hεf hne hsub, ccOptVal_def]

end ChanceConstrainedScreening

/-! ### Section 4: Nested Screening Regions and Benchmark Comparisons -/

section NestedScreeningRegions

variable {N M : ℕ} (G : PowerGrid N M)

/-- **CC-to-Deterministic Screening Feasible Projection**: for risk levels `εx, εf ∈ (0, 1/2]`
and positive-semidefinite covariance `S_cov`, projecting any triple `(u, x, r)` from the CC
screening feasible region onto `(u, x)` yields a point in the deterministic screening feasible
region. -/
theorem ccScreening_proj_mem_detScreening {S_cov : Matrix (Fin N) (Fin N) ℝ}
    (hS : S_cov.PosSemidef) {lHat : Fin N → ℝ} {εx εf : ℝ}
    (hεx : εx ∈ Set.Ioc 0 (1 / 2)) (hεf : εf ∈ Set.Ioc 0 (1 / 2))
    {u x r : Fin N → ℝ}
    (hmem : (u, x, r) ∈ Optimization.symmBoxFeasible
      (G.ccScreeningDomain S_cov lHat εx) (G.ccFlowTripleAffine lHat)
      (G.ccEffectiveFlowLimit S_cov εf) Finset.univ) :
    (u, x) ∈ Optimization.symmBoxFeasible
      (G.detScreeningDomain lHat) (G.detFlowPairAffine lHat) G.flowLimit Finset.univ := by
  rw [Optimization.mem_symmBoxFeasible_iff, mem_ccScreeningDomain_iff] at hmem
  rw [Optimization.mem_symmBoxFeasible_iff, mem_detScreeningDomain_iff]
  have hq_x := ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub_nonneg hεx
  have hq_f := ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub_nonneg hεf
  have hmismatch_nonneg : 0 ≤ G.totalMismatchStd S_cov := by
    rw [totalMismatchStd_apply, ProbabilityTheory.gaussianProjStd_apply]
    exact Real.sqrt_zero ▸ Real.sqrt_le_sqrt
      (ProbabilityTheory.gaussianProjVar_nonneg hS (oneEuclideanVec N))
  refine ⟨⟨hmem.1.1, fun i ↦ ?_, hmem.1.2.2.2⟩, fun j _ ↦ ?_⟩
  · have hr_nonneg : 0 ≤ r i :=
      le_trans (mul_nonneg (mul_nonneg (abs_nonneg _) hmismatch_nonneg) hq_x) (hmem.1.2.2.1 i)
    exact ⟨by linarith [(hmem.1.2.1 i).1], by linarith [(hmem.1.2.1 i).2]⟩
  · have hflowstd_nonneg : 0 ≤ G.ccFlowStd S_cov j := by
      rw [ccFlowStd_apply, ProbabilityTheory.gaussianProjStd_apply]
      exact Real.sqrt_zero ▸ Real.sqrt_le_sqrt
        (ProbabilityTheory.gaussianProjVar_nonneg hS (G.ccFlowDir j))
    have hmargin : 0 ≤ G.ccFlowStd S_cov j *
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - εf) :=
      mul_nonneg hflowstd_nonneg hq_f
    have hj := hmem.2 j (Finset.mem_univ j)
    simp only [ccFlowTripleAffine_apply, ccEffectiveFlowLimit_apply] at hj
    simp only [detFlowPairAffine_apply]
    exact ⟨by linarith, by linarith⟩

/-- **Deterministic-to-Robust Screening Feasible Embedding**: whenever zero forecast error lies
in `boxUncertaintySet β₁ β₂ lHat`, embedding any pair `(u, x)` from the deterministic screening
feasible region as `(u, x, 0)` yields a point in the robust screening feasible region. -/
theorem detScreening_embed_mem_roScreening {β₁ β₂ lHat : Fin N → ℝ}
    (h0 : (0 : Fin N → ℝ) ∈ boxUncertaintySet β₁ β₂ lHat)
    {u x : Fin N → ℝ}
    (hmem : (u, x) ∈ Optimization.symmBoxFeasible
      (G.detScreeningDomain lHat) (G.detFlowPairAffine lHat) G.flowLimit Finset.univ) :
    (u, x, 0) ∈ Optimization.symmBoxFeasible
      (G.roScreeningDomain β₁ β₂ lHat) (G.roFlowAffine lHat) G.flowLimit Finset.univ := by
  rw [Optimization.mem_symmBoxFeasible_iff, mem_detScreeningDomain_iff] at hmem
  rw [Optimization.mem_symmBoxFeasible_iff, mem_roScreeningDomain_iff]
  refine ⟨⟨hmem.1.1, h0, hmem.1.2.1, ?_⟩, fun j hj ↦ ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using hmem.1.2.2
  · simpa only [detFlowPairAffine_apply, roFlowAffine_apply, sub_zero] using hmem.2 j hj

end NestedScreeningRegions

end PowerGrid

section ScreeningComparisonWitnesses

private lemma std_normal_quantile_one_sub :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - ε) = 1 := by
  intro ε
  have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hcdf_lt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  rw [show (1 : ℝ) - ε = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 by ring]
  exact MeasureTheory.Measure.quantile_cdf (ProbabilityTheory.gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    ⟨hcdf_pos, hcdf_lt⟩

private lemma twoBusGrid_genMin : twoBusGrid.genMin = ![0, 0] := rfl
private lemma twoBusGrid_genMax : twoBusGrid.genMax = ![8, 8] := rfl
private lemma twoBusGrid_ptdf : twoBusGrid.ptdf = Matrix.of ![![1], ![0]] := rfl
private lemma twoBusGrid_flowLimit : twoBusGrid.flowLimit = ![3] := rfl
private lemma twoBusGrid_participation : twoBusGrid.participation = ![1 / 2, 1 / 2] := rfl
private lemma twoBusForecast_eq : twoBusForecast = ![5, 5] := rfl
private lemma twoBusBetaLo_eq : twoBusBetaLo = ![2 / 5, 2 / 5] := rfl
private lemma twoBusBetaHi_eq : twoBusBetaHi = ![8 / 5, 8 / 5] := rfl

/-- **Two-Bus Screening Comparison Witness**: on `twoBusGrid` with `twoBusForecast = ![5, 5]`
and confidence level `1 - ε = Φ(1)`:
- Line `0` is retained by deterministic screening (`0 ∈ detScreenedActiveSet`), attaining `3`;
- Line `0` is retained by robust screening (`0 ∈ roScreenedActiveSet`), attaining `6`;
- Over the CC screening feasible region, the nominal flow on line `0` is bounded above by
  `3 - √2 / 2 < 3 = twoBusGrid.flowLimit 0`. -/
theorem twoBus_screening_comparison_witness :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    (0 ∈ twoBusGrid.detScreenedActiveSet twoBusForecast ∧
      (![1, 1], ![8, 2]) ∈ twoBusGrid.detScreeningDomain twoBusForecast ∧
      twoBusGrid.lineFlow ![8, 2] twoBusForecast 0 = 3) ∧
    (0 ∈ twoBusGrid.roScreenedActiveSet twoBusBetaLo twoBusBetaHi twoBusForecast ∧
      (![1, 1], ![8, 2], ![3, -3]) ∈
        twoBusGrid.roScreeningDomain twoBusBetaLo twoBusBetaHi twoBusForecast ∧
      twoBusGrid.lineFlow ![8, 2] (twoBusForecast - ![3, -3]) 0 = 6) ∧
    (∀ u x r : Fin 2 → ℝ,
      (u, x, r) ∈ Optimization.symmBoxFeasible
        (twoBusGrid.ccScreeningDomain 1 twoBusForecast ε)
        (twoBusGrid.ccFlowTripleAffine twoBusForecast)
        (twoBusGrid.ccEffectiveFlowLimit 1 ε) Finset.univ →
      twoBusGrid.lineFlow x twoBusForecast 0 ≤ 3 - √2 / 2) ∧
    (3 - √2 / 2 < twoBusGrid.flowLimit 0 ∧ twoBusGrid.flowLimit 0 = 3) := by
  intro ε
  have hdet_dom : (![1, 1], ![8, 2]) ∈ twoBusGrid.detScreeningDomain twoBusForecast := by
    rw [PowerGrid.mem_detScreeningDomain_iff, twoBusForecast_eq]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, by norm_num [Fin.sum_univ_two]⟩
    rw [twoBusGrid_genMin, twoBusGrid_genMax]; fin_cases i <;> norm_num
  have hdet_flow : twoBusGrid.lineFlow ![8, 2] twoBusForecast 0 = 3 := by
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusForecast_eq]; norm_num [Fin.sum_univ_two]
  have hdet_act : (0 : Fin 1) ∈ twoBusGrid.detScreenedActiveSet twoBusForecast := by
    rw [PowerGrid.mem_detScreenedActiveSet_iff_exists]
    refine ⟨(![1, 1], ![8, 2]), hdet_dom, fun k hk ↦ absurd (Subsingleton.elim k 0) hk,
      Or.inr ?_⟩
    rw [hdet_flow, twoBusGrid_flowLimit]; norm_num
  have hro_dom : (![1, 1], ![8, 2], ![3, -3]) ∈
      twoBusGrid.roScreeningDomain twoBusBetaLo twoBusBetaHi twoBusForecast := by
    rw [PowerGrid.mem_roScreeningDomain_iff, mem_boxUncertaintySet_iff, twoBusForecast_eq]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_,
      by norm_num [Fin.sum_univ_two]⟩
    · rw [twoBusBetaLo_eq, twoBusBetaHi_eq]; fin_cases i <;> norm_num
    · rw [twoBusGrid_genMin, twoBusGrid_genMax]; fin_cases i <;> norm_num
  have hro_flow : twoBusGrid.lineFlow ![8, 2] (twoBusForecast - ![3, -3]) 0 = 6 := by
    rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusForecast_eq]; norm_num [Fin.sum_univ_two]
  have hro_act : (0 : Fin 1) ∈
      twoBusGrid.roScreenedActiveSet twoBusBetaLo twoBusBetaHi twoBusForecast := by
    rw [PowerGrid.mem_roScreenedActiveSet_iff_exists]
    refine ⟨(![1, 1], ![8, 2], ![3, -3]), hro_dom,
      fun k hk ↦ absurd (Subsingleton.elim k 0) hk, Or.inr ?_⟩
    rw [hro_flow, twoBusGrid_flowLimit]; norm_num
  have hmismatch : twoBusGrid.totalMismatchStd 1 = √2 := by
    rw [twoBusGrid.totalMismatchStd_apply, ProbabilityTheory.gaussianProjStd_apply,
      ProbabilityTheory.gaussianProjVar_eq_sum]
    simp only [oneEuclideanVec_apply, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  have hcc_bound : ∀ u x r : Fin 2 → ℝ,
      (u, x, r) ∈ Optimization.symmBoxFeasible
        (twoBusGrid.ccScreeningDomain 1 twoBusForecast ε)
        (twoBusGrid.ccFlowTripleAffine twoBusForecast)
        (twoBusGrid.ccEffectiveFlowLimit 1 ε) Finset.univ →
      twoBusGrid.lineFlow x twoBusForecast 0 ≤ 3 - √2 / 2 := by
    intro u x r hmem
    rw [Optimization.mem_symmBoxFeasible_iff, PowerGrid.mem_ccScreeningDomain_iff] at hmem
    have hu0 := (hmem.1.1 0).2; have hx0 := (hmem.1.2.1 0).2; have hr0 := hmem.1.2.2.1 0
    rw [hmismatch, std_normal_quantile_one_sub, twoBusGrid_participation] at hr0
    norm_num at hr0
    rw [twoBusGrid_genMax] at hx0; norm_num at hx0
    have hflow0 : twoBusGrid.lineFlow x twoBusForecast 0 = x 0 - 5 := by
      rw [PowerGrid.lineFlow_apply, twoBusGrid_ptdf, twoBusForecast_eq]; simp [Fin.sum_univ_two]
    linarith
  have hlim : twoBusGrid.flowLimit 0 = 3 := by rw [twoBusGrid_flowLimit]; rfl
  have hlt : 3 - √2 / 2 < twoBusGrid.flowLimit 0 := by
    rw [hlim]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨⟨hdet_act, hdet_dom, hdet_flow⟩, ⟨hro_act, hro_dom, hro_flow⟩, hcc_bound, hlt, hlim⟩

/-- **Nonzero-Error `Testing 3` Witness on `twoBusGrid`**: for the nonzero forecast error
`ω = ![1, -1]` in `boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast` (realized load
`twoBusForecast - ω = ![4, 6]`), the deterministic screening active set at `twoBusForecast - ω`
is contained in `roScreenedActiveSet`, and retaining only `roScreenedActiveSet` preserves both the
single-step deterministic UC feasible region and optimal cost at `twoBusForecast - ω`. -/
theorem twoBus_det_using_roScreening_witness :
    let ω : Fin 2 → ℝ := ![1, -1]
    let S := twoBusGrid.roScreenedActiveSet twoBusBetaLo twoBusBetaHi twoBusForecast
    ω ≠ 0 ∧
      ω ∈ boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast ∧
      (Optimization.symmBoxFeasible (twoBusGrid.detScreeningDomain (twoBusForecast - ω))
        (twoBusGrid.detFlowPairAffine (twoBusForecast - ω))
        twoBusGrid.flowLimit Finset.univ).Nonempty ∧
      twoBusGrid.detScreenedActiveSet (twoBusForecast - ω) ⊆ S ∧
      twoBusGrid.singleStepDetReducedFeasible (twoBusForecast - ω) S =
        twoBusGrid.singleStepDetFeasible (twoBusForecast - ω) ∧
      sInf ((fun ux ↦ twoBusGrid.singleStepDetCost ux.2) ''
        twoBusGrid.singleStepDetReducedFeasible (twoBusForecast - ω) S) =
        twoBusGrid.singleStepDetOptVal (twoBusForecast - ω) := by
  intro ω S
  have hne0 : ω ≠ 0 := fun h ↦ by have h0 := congrFun h 0; revert h0; norm_num [ω]
  have hω : ω ∈ boxUncertaintySet twoBusBetaLo twoBusBetaHi twoBusForecast := by
    rw [mem_boxUncertaintySet_iff, twoBusBetaLo_eq, twoBusBetaHi_eq, twoBusForecast_eq]
    intro i; fin_cases i <;> norm_num [ω]
  have hne : (Optimization.symmBoxFeasible (twoBusGrid.detScreeningDomain (twoBusForecast - ω))
      (twoBusGrid.detFlowPairAffine (twoBusForecast - ω))
      twoBusGrid.flowLimit Finset.univ).Nonempty := by
    refine ⟨(![1, 1], ![4, 6]), Optimization.mem_symmBoxFeasible_iff.mpr ⟨?_, fun j _ ↦ ?_⟩⟩
    · rw [PowerGrid.mem_detScreeningDomain_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, by
        rw [twoBusForecast_eq]; norm_num [ω, Fin.sum_univ_two]⟩
      rw [twoBusGrid_genMin, twoBusGrid_genMax]; fin_cases i <;> norm_num
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [PowerGrid.detFlowPairAffine_apply, PowerGrid.lineFlow_apply, twoBusGrid_ptdf,
        twoBusGrid_flowLimit, twoBusForecast_eq]
      norm_num [ω, Fin.sum_univ_two]
  exact ⟨hne0, hω, hne, twoBusGrid.detScreenedActiveSet_subset_roScreenedActiveSet hω,
    twoBusGrid.det_using_roScreening_invariance hω hne Finset.Subset.rfl,
    twoBusGrid.det_using_roScreening_optVal_eq hω hne Finset.Subset.rfl⟩

/-- Three-bus, two-line radial power grid (`0 — 1 — 2`) with reference bus `2` and AGC
participation on buses `0` and `1`, exhibiting zero line-flow variance on line `1` alongside
positive total mismatch variance. -/
noncomputable def threeBusGrid : PowerGrid 3 2 where
  cost := ![5, 3, 1]
  genMin := ![0, 0, 0]
  genMax := ![4, 4, 4]
  ptdf := Matrix.of ![![1, 1], ![0, 1], ![0, 0]]
  flowLimit := ![3, 6]
  participation := ![1 / 2, 1 / 2, 0]

private lemma threeBusGrid_genMin : threeBusGrid.genMin = ![0, 0, 0] := rfl
private lemma threeBusGrid_genMax : threeBusGrid.genMax = ![4, 4, 4] := rfl
private lemma threeBusGrid_ptdf : threeBusGrid.ptdf = Matrix.of ![![1, 1], ![0, 1], ![0, 0]] := rfl
private lemma threeBusGrid_flowLimit : threeBusGrid.flowLimit = ![3, 6] := rfl
private lemma threeBusGrid_participation : threeBusGrid.participation = ![1 / 2, 1 / 2, 0] := rfl

/-- `threeBusGrid` satisfies all physical `IsPowerGrid` invariants. -/
instance : IsPowerGrid threeBusGrid where
  genMin_le_genMax i := by rw [threeBusGrid_genMin, threeBusGrid_genMax]; fin_cases i <;> norm_num
  flowLimit_nonneg j := by rw [threeBusGrid_flowLimit]; fin_cases j <;> norm_num
  sum_participation := by rw [threeBusGrid_participation]; norm_num [Fin.sum_univ_three]

/-- Nominal forecasted net demand vector `![1, 1, 6]` on `threeBusGrid`. -/
def threeBusForecast : Fin 3 → ℝ := ![1, 1, 6]

/-- Positive-semidefinite forecast error covariance `diag(1, 1, 0)` on `threeBusGrid`. -/
noncomputable def threeBusCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

private lemma threeBusCov_posSemidef : threeBusCov.PosSemidef := by
  have hmul : threeBusCovᴴ * threeBusCov = threeBusCov := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [threeBusCov, Matrix.mul_apply, Fin.sum_univ_three]
  exact hmul ▸ Matrix.posSemidef_conjTranspose_mul_self threeBusCov

private lemma threeBus_lineFlow_zero (x : Fin 3 → ℝ) :
    threeBusGrid.lineFlow x threeBusForecast 0 = x 0 - 1 := by
  simp [PowerGrid.lineFlow_apply, threeBusGrid_ptdf, threeBusForecast, Fin.sum_univ_three]

private lemma threeBus_lineFlow_one (x : Fin 3 → ℝ) :
    threeBusGrid.lineFlow x threeBusForecast 1 = x 0 + x 1 - 2 := by
  simp [PowerGrid.lineFlow_apply, threeBusGrid_ptdf, threeBusForecast, Fin.sum_univ_three]; ring

private lemma threeBusCov_projVar (q : EuclideanSpace ℝ (Fin 3)) :
    ProbabilityTheory.gaussianProjVar threeBusCov q = q 0 ^ 2 + q 1 ^ 2 := by
  rw [ProbabilityTheory.gaussianProjVar_eq_sum]; simp [threeBusCov, Fin.sum_univ_three]; ring

private lemma threeBus_cov_stds :
    threeBusGrid.ccFlowStd threeBusCov 1 = 0 ∧
      threeBusGrid.ccFlowStd threeBusCov 0 = √2 / 2 ∧
      threeBusGrid.totalMismatchStd threeBusCov = √2 := by
  have hd : threeBusGrid.ccFlowDir 1 0 = 0 ∧ threeBusGrid.ccFlowDir 1 1 = 0 ∧
      threeBusGrid.ccFlowDir 0 0 = 1 / 2 ∧ threeBusGrid.ccFlowDir 0 1 = -1 / 2 := by
    simp [PowerGrid.ccFlowDir_apply, threeBusGrid_ptdf, threeBusGrid_participation,
      Fin.sum_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [threeBusGrid.ccFlowStd_apply, ProbabilityTheory.gaussianProjStd_apply, threeBusCov_projVar,
      hd.1, hd.2.1]; norm_num
  · rw [threeBusGrid.ccFlowStd_apply, ProbabilityTheory.gaussianProjStd_apply, threeBusCov_projVar,
      hd.2.2.1, hd.2.2.2, show (1 / 2 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 = 1 / 2 by norm_num,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp; norm_num
  · rw [threeBusGrid.totalMismatchStd_apply, ProbabilityTheory.gaussianProjStd_apply,
      threeBusCov_projVar]
    simp only [oneEuclideanVec_apply]; norm_num

/-- **Strict CC-Screening Subset Witness on `threeBusGrid`**: on `threeBusGrid` with covariance
`threeBusCov = diag(1, 1, 0)` and `ε = 1 - Φ(1)`:
- Line `1` has zero flow variance (`ccFlowStd = 0`) while `totalMismatchStd = √2 > 0`;
- Both lines `{0, 1}` are active in deterministic screening (`1 ∈ detScreenedActiveSet`);
- Reserve tightening strictly reduces the maximum reachable flow on line `1` below `6`, so
  `1 ∉ ccScreenedActiveSet` and `ccScreenedActiveSet ⊂ detScreenedActiveSet`. -/
theorem threeBus_strict_cc_screening_witness :
    let ε : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    IsPowerGrid threeBusGrid ∧
      threeBusCov.PosSemidef ∧
      threeBusGrid.ccFlowStd threeBusCov 1 = 0 ∧
      0 < threeBusGrid.totalMismatchStd threeBusCov ∧
      (Optimization.symmBoxFeasible
        (threeBusGrid.ccScreeningDomain threeBusCov threeBusForecast ε)
        (threeBusGrid.ccFlowTripleAffine threeBusForecast)
        (threeBusGrid.ccEffectiveFlowLimit threeBusCov ε) Finset.univ).Nonempty ∧
      threeBusGrid.ccScreenedActiveSet threeBusCov threeBusForecast ε ε ⊂
        threeBusGrid.detScreenedActiveSet threeBusForecast ∧
      (1 : Fin 2) ∈ threeBusGrid.detScreenedActiveSet threeBusForecast ∧
      (1 : Fin 2) ∉ threeBusGrid.ccScreenedActiveSet threeBusCov threeBusForecast ε ε := by
  intro ε
  obtain ⟨hflowStd1, hflowStd0, hmismatch⟩ := threeBus_cov_stds
  have hmismatch_pos : 0 < threeBusGrid.totalMismatchStd threeBusCov := by
    rw [hmismatch]; exact Real.sqrt_pos.mpr (by norm_num)
  have hq := std_normal_quantile_one_sub
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : √2 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let uW : Fin 3 → ℝ := ![1, 1, 1]
  let xW : Fin 3 → ℝ := ![4 - √2 / 2, 4 - √2 / 2, √2]
  let rW : Fin 3 → ℝ := ![√2 / 2, √2 / 2, 0]
  have hcc_dom : (uW, xW, rW) ∈
      threeBusGrid.ccScreeningDomain threeBusCov threeBusForecast ε := by
    rw [PowerGrid.mem_ccScreeningDomain_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [uW], fun i ↦ ?_, fun i ↦ ?_, by
      simp [xW, threeBusForecast, Fin.sum_univ_three]; ring⟩
    · rw [threeBusGrid_genMin, threeBusGrid_genMax]
      fin_cases i <;> simp [uW, xW, rW] <;> linarith
    · rw [hmismatch, hq, threeBusGrid_participation]
      fin_cases i <;> simp [rW] <;> linarith
  have hcc_ne : (Optimization.symmBoxFeasible
      (threeBusGrid.ccScreeningDomain threeBusCov threeBusForecast ε)
      (threeBusGrid.ccFlowTripleAffine threeBusForecast)
      (threeBusGrid.ccEffectiveFlowLimit threeBusCov ε) Finset.univ).Nonempty := by
    refine ⟨(uW, xW, rW), Optimization.mem_symmBoxFeasible_iff.mpr ⟨hcc_dom, fun k _ ↦ ?_⟩⟩
    rw [PowerGrid.ccFlowTripleAffine_apply, PowerGrid.ccEffectiveFlowLimit_apply, hq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hflowStd0, threeBus_lineFlow_zero]
      change -(3 - √2 / 2 * 1) ≤ (4 - √2 / 2) - 1 ∧ (4 - √2 / 2) - 1 ≤ 3 - √2 / 2 * 1
      constructor <;> linarith
    · rw [hflowStd1, threeBus_lineFlow_one]
      change -(6 - 0 * 1) ≤ (4 - √2 / 2) + (4 - √2 / 2) - 2 ∧
        (4 - √2 / 2) + (4 - √2 / 2) - 2 ≤ 6 - 0 * 1
      constructor <;> linarith
  have hdet_dom : (![1, 1, 1], ![4, 4, 0]) ∈
      threeBusGrid.detScreeningDomain threeBusForecast := by
    rw [PowerGrid.mem_detScreeningDomain_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by rw [threeBusGrid_genMin, threeBusGrid_genMax]; fin_cases i <;> norm_num,
      by norm_num [threeBusForecast, Fin.sum_univ_three]⟩
  have hdet_f0 : threeBusGrid.lineFlow ![4, 4, 0] threeBusForecast 0 = 3 := by
    rw [threeBus_lineFlow_zero]; norm_num
  have hdet_f1 : threeBusGrid.lineFlow ![4, 4, 0] threeBusForecast 1 = 6 := by
    rw [threeBus_lineFlow_one]; norm_num
  have h0_det : (0 : Fin 2) ∈ threeBusGrid.detScreenedActiveSet threeBusForecast := by
    rw [PowerGrid.mem_detScreenedActiveSet_iff_exists]
    refine ⟨(![1, 1, 1], ![4, 4, 0]), hdet_dom, fun k hk ↦ ?_,
      Or.inr (by rw [hdet_f0]; norm_num [threeBusGrid_flowLimit])⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hk
    · rw [hdet_f1]; norm_num [threeBusGrid_flowLimit]
  have h1_det : (1 : Fin 2) ∈ threeBusGrid.detScreenedActiveSet threeBusForecast := by
    rw [PowerGrid.mem_detScreenedActiveSet_iff_exists]
    refine ⟨(![1, 1, 1], ![4, 4, 0]), hdet_dom, fun k hk ↦ ?_,
      Or.inr (by rw [hdet_f1]; norm_num [threeBusGrid_flowLimit])⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hdet_f0]; norm_num [threeBusGrid_flowLimit]
    · exact absurd rfl hk
  have h1_not_cc : (1 : Fin 2) ∉
      threeBusGrid.ccScreenedActiveSet threeBusCov threeBusForecast ε ε := by
    rw [PowerGrid.mem_ccScreenedActiveSet_iff_exists]
    rintro ⟨uxr, huxr, _, hviol⟩
    rw [PowerGrid.mem_ccScreeningDomain_iff] at huxr
    obtain ⟨hu, hx, hr, _⟩ := huxr
    have hu0 := (hu 0).2; have hu1 := (hu 1).2
    have hx0 := hx 0; have hx1 := hx 1; have hr0 := hr 0; have hr1 := hr 1
    rw [hmismatch, hq, threeBusGrid_participation] at hr0 hr1
    rw [threeBusGrid_genMin, threeBusGrid_genMax] at hx0 hx1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hr0 hr1 hx0 hx1
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hr0 hr1
    rw [PowerGrid.ccEffectiveFlowLimit_apply, hflowStd1, hq, zero_mul, sub_zero,
      threeBus_lineFlow_one] at hviol
    change uxr.2.1 0 + uxr.2.1 1 - 2 ≤ -6 ∨ 6 ≤ uxr.2.1 0 + uxr.2.1 1 - 2 at hviol
    rcases hviol with hlo | hhi <;> nlinarith
  have hssub : threeBusGrid.ccScreenedActiveSet threeBusCov threeBusForecast ε ε ⊂
      threeBusGrid.detScreenedActiveSet threeBusForecast :=
    (Finset.ssubset_iff_of_subset fun j hj ↦ by
      fin_cases j; exacts [h0_det, absurd hj h1_not_cc]).mpr ⟨(1 : Fin 2), h1_det, h1_not_cc⟩
  exact ⟨inferInstance, threeBusCov_posSemidef, hflowStd1, hmismatch_pos, hcc_ne, hssub,
    h1_det, h1_not_cc⟩

end ScreeningComparisonWitnesses

end Papers.arxiv_2408_05185
