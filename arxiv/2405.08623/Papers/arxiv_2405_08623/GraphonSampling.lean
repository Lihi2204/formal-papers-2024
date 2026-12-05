module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_08623.DiscretizationError

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stochastic Graph Sampling and `L²((0, 1])` Graphon Concentration

Ambient-dimension Matrix Bernstein concentration, stochastic Bernoulli graph sampling from a
symmetric graphon (including an explicit product-measure inhabitation construction), and the
high-probability `L²((0, 1])` operator-norm bound between a piecewise Lipschitz graphon and its
sampled step graph for Allmeier and Gast (`arXiv:2405.08623v1`).

## Main declarations

- **Ambient-dimension Matrix Bernstein**: `ambient_matrix_bernstein_norm`.
- **Stochastic graph sampling**: `UpperTriIdx`, `IsStochasticGraphSample`,
  `IsLooplessStochasticGraphSample`, `CanonicalGraphSampleSpace`, `canonicalGraphSampleMatrix`,
  `canonicalGraphSampleMeasure`, `isLooplessStochasticGraphSample_canonical`,
  `exists_looplessStochasticGraphSample`.
- **Graphon-to-sampled-graph `L²` operator-norm bounds**:
  `measureReal_kernelL2OpNorm_gt_graphonPsi_le`,
  `one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi`,
  `one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi_of_isGraphon`,
  `measureReal_kernelL2OpNorm_gt_graphonPsiHighProb_le`,
  `one_sub_two_div_le_measureReal_kernelL2OpNorm_le_graphonPsiHighProb`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 3.2:
  `UpperTriIdx`, `IsStochasticGraphSample`, `IsLooplessStochasticGraphSample`,
  `canonicalGraphSampleMatrix`, `canonicalGraphSampleMeasure`.
- `arXiv:2405.08623v1`, Section 3.3 and Avella-Medina et al. (2018), Theorem 1:
  `ambient_matrix_bernstein_norm`, `measureReal_kernelL2OpNorm_gt_graphonPsi_le`,
  `one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi`,
  `one_sub_two_div_le_measureReal_kernelL2OpNorm_le_graphonPsiHighProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal

/-! ### 1. Ambient-Dimension Matrix Bernstein Tail Bound -/

private lemma isSymm_finsetSum_local {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma trace_exp_smul_eq_sum_eigenvalues {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ j : d, Real.exp (θ * hA.eigenvalues j) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcA : (θ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  rw [← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma norm_exp_le_of_isSymm_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  refine (?_ : |hH.eigenvalues j| ≤ ‖A‖).trans hAr
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j

private lemma integrable_trace_exp_smul_sum {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) (s_idx : Finset ι) {b : ℝ} (_hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (NormedSpace.exp (θ • ∑ i ∈ s_idx, Z i ω)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hYm : AEMeasurable (fun ω ↦ θ • ∑ i ∈ s_idx, Z i ω) μ :=
    (Finset.aemeasurable_fun_sum s_idx fun i _ ↦ hZ_meas i).const_smul θ
  have hc : Continuous fun M : Matrix d d ℝ ↦ (NormedSpace.exp M).trace := by
    have htr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
      change Continuous fun M : Matrix d d ℝ ↦ ∑ j : d, M j j; fun_prop
    exact htr.comp NormedSpace.exp_continuous
  have hYs : ∀ᵐ ω ∂μ, (θ • ∑ i ∈ s_idx, Z i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_symm] with ω hω
    exact (isSymm_finsetSum_local hω).smul θ
  have hYb : ∀ᵐ ω ∂μ, ‖θ • ∑ i ∈ s_idx, Z i ω‖ ≤ θ * ((s_idx.card : ℝ) * b) := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_bdd] with ω hω
    rw [norm_smul, Real.norm_of_nonneg hθ]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le s_idx _).trans ?_) hθ
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hω
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * ((s_idx.card : ℝ) * b))) ?_
  filter_upwards [hYs, hYb] with ω hs hbd
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_isSymm_local hs hbd) (Nat.cast_nonneg _))

private lemma ambient_matrix_bernstein_lambdaMax {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef) (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  by_cases hV0 : V = 0
  · subst hV0
    have h0 := Matrix.intrinsic_matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean
      hZ_bdd hV hV_le hs.le (Or.inl hs)
    simp only [Matrix.intrinsicDim_zero, mul_zero, zero_mul] at h0
    exact h0.trans (by positivity)
  · have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
    set D : ℝ := ‖V‖ + b * s / 3
    have hD : 0 < D := by positivity
    set θ : ℝ := s / D
    have hθ : 0 < θ := div_pos hs hD
    have hθb : θ * b < 3 := by
      rw [show θ * b = s * b / D by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hD]
      dsimp only [D]; linarith
    set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
    have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
    let Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s_idx, Z i ω
    have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
      filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_symm] with ω hω
      exact isSymm_finsetSum_local hω
    have hexp_int := integrable_trace_exp_smul_sum hZ_meas s_idx hb hZ_symm hZ_bdd hθ.le
    have hmgf_sub := Matrix.integral_trace_exp_sum_sub_one_le_intrinsicDim hZ_ind hZ_meas
      hZ_symm hZ_mean hZ_bdd hV hV_le hθ.le hθb
    have hsub_eq : ∫ ω, (NormedSpace.exp (θ • Y ω) - 1).trace ∂μ =
        (∫ ω, (NormedSpace.exp (θ • Y ω)).trace ∂μ) - (Fintype.card d : ℝ) := by
      have hcongr : (fun ω ↦ (NormedSpace.exp (θ • Y ω) - 1).trace) =
          fun ω ↦ (NormedSpace.exp (θ • Y ω)).trace - (1 : Matrix d d ℝ).trace :=
        funext fun _ ↦ Matrix.trace_sub _ _
      rw [hcongr, integral_sub hexp_int (integrable_const _), integral_const, probReal_univ,
        one_smul, Matrix.trace_one]
    have hmgf : ∫ ω, (NormedSpace.exp (θ • Y ω)).trace ∂μ ≤
        (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
      have hcard := mul_le_mul_of_nonneg_right hV.intrinsicDim_le_card
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hg hVn.le)))
      linarith [hmgf_sub, hsub_eq]
    let f : Ω → ℝ := fun ω ↦ (NormedSpace.exp (θ • Y ω)).trace
    have hf_nn : 0 ≤ᵐ[μ] f := by
      filter_upwards [hYs] with ω hω
      change 0 ≤ (NormedSpace.exp (θ • Y ω)).trace
      rw [trace_exp_smul_eq_sum_eigenvalues (Matrix.isHermitian_iff_isSymm.mpr hω) θ]
      exact Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hsub_set : {ω | s ≤ (Y ω).lambdaMax} ⊆
        {ω | Real.exp (θ * s) ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦ by
      by_cases hsy : (Y ω).IsSymm
      · left
        have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
        obtain ⟨j₀, hj₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
        have hs_le : s ≤ hH.eigenvalues j₀ := by
          linarith [hj₀, show s ≤ (Y ω).lambdaMax from hω]
        change Real.exp (θ * s) ≤ (NormedSpace.exp (θ • Y ω)).trace
        rw [trace_exp_smul_eq_sum_eigenvalues hH θ]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hθ.le)).trans
          (Finset.single_le_sum (f := fun j : d ↦ Real.exp (θ * hH.eigenvalues j))
            (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ j₀))
      · exact Or.inr hsy
    have hnull : μ.real {ω | ¬ (Y ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    have hmeas_le : μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ μ.real {ω | Real.exp (θ * s) ≤ f ω} := by
      linarith [measureReal_mono hsub_set (measure_ne_top μ _),
        measureReal_union_le (μ := μ) {ω | Real.exp (θ * s) ≤ f ω} {ω | ¬ (Y ω).IsSymm}]
    have hmarkov : Real.exp (θ * s) * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
        (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) :=
      (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_nonneg _)).trans
        ((mul_meas_ge_le_integral_of_nonneg hf_nn hexp_int _).trans hmgf)
    have h1sub : 1 - θ * b / 3 = ‖V‖ / D := by
      dsimp only [θ, D]; field_simp [hD.ne']; ring
    have hexp_alg : g * ‖V‖ - θ * s = -(s ^ 2 / 2) / D := by
      dsimp only [g]; rw [h1sub]; dsimp only [θ]; field_simp [hD.ne', hVn.ne']; ring
    have hdiv : μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
        (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) / Real.exp (θ * s) :=
      (le_div_iff₀' (Real.exp_pos (θ * s))).mpr hmarkov
    exact hdiv.trans_eq (by rw [mul_div_assoc, ← Real.exp_sub, hexp_alg])

/-- Ambient-dimension Matrix Bernstein tail inequality for independent centered bounded symmetric
random matrices under `Matrix.Norms.L2Operator`. -/
theorem ambient_matrix_bernstein_norm {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef) (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have hpos := ambient_matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd
    hV hV_le hs
  have hneg := ambient_matrix_bernstein_lambdaMax (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg) hb
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    hV (by simpa only [neg_sq] using hV_le) hs
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s_idx, Z i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_symm] with ω hω
    exact isSymm_finsetSum_local hω
  have hsub : {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ⊆
      ({ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ∪
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax}) ∪
        {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (∑ i ∈ s_idx, Z i ω).IsSymm
    · left
      change s ≤ ‖∑ i ∈ s_idx, Z i ω‖ at hω
      change s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax ∨ s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax
      rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff, ← Finset.sum_neg_distrib] at hω
      exact hω
    · exact Or.inr hsy
  have hnull : μ.real {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsSymm} = 0 := by
    simp [Measure.real, ae_iff.mp hYs]
  have hunion : μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} +
        μ.real {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} := by
    linarith [measureReal_mono hsub (measure_ne_top μ _),
      measureReal_union_le (μ := μ) ({ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ∪
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax}) {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsSymm},
      measureReal_union_le (μ := μ) {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax}
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax}]
  linarith

/-! ### 2. Stochastic Graph Sampling and Canonical Product-Measure Inhabitation -/

/-- Strict upper-triangular index pairs `(k, l) ∈ Fin N × Fin N` with `k < l`. -/
abbrev UpperTriIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Stochastic graph sampling of a kernel `G` on `N` vertices: `A : Ω → Matrix (Fin N) (Fin N) ℝ`
is a symmetric measurable random adjacency matrix with `[0, 1]`-valued diagonal entries and
mutually independent `{0, 1}`-valued upper-triangular entries of mean
`G (gridPoint N k) (gridPoint N l)` for `k < l`. -/
def IsStochasticGraphSample (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) : Prop :=
  (∀ ω k l, A ω l k = A ω k l) ∧
  (∀ k l, Measurable (fun ω ↦ A ω k l)) ∧
  (∀ ω k, A ω k k ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ ω, ∀ p : UpperTriIdx N, A ω p.1.1 p.1.2 = 0 ∨ A ω p.1.1 p.1.2 = 1) ∧
  ProbabilityTheory.iIndepFun (fun (p : UpperTriIdx N) ω ↦ A ω p.1.1 p.1.2) P ∧
  (∀ p : UpperTriIdx N, ∫ ω, A ω p.1.1 p.1.2 ∂P = G (gridPoint N p.1.1) (gridPoint N p.1.2))

/-- Unapplied definitional equality for `IsStochasticGraphSample`. -/
theorem isStochasticGraphSample_def (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsStochasticGraphSample G N A P =
      ((∀ ω k l, A ω l k = A ω k l) ∧
       (∀ k l, Measurable (fun ω ↦ A ω k l)) ∧
       (∀ ω k, A ω k k ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ ω, ∀ p : UpperTriIdx N, A ω p.1.1 p.1.2 = 0 ∨ A ω p.1.1 p.1.2 = 1) ∧
       ProbabilityTheory.iIndepFun (fun (p : UpperTriIdx N) ω ↦ A ω p.1.1 p.1.2) P ∧
       (∀ p : UpperTriIdx N,
         ∫ ω, A ω p.1.1 p.1.2 ∂P = G (gridPoint N p.1.1) (gridPoint N p.1.2))) := by rfl

/-- Equivalence characterization of `IsStochasticGraphSample`. -/
@[simp, grind =]
theorem isStochasticGraphSample_iff (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsStochasticGraphSample G N A P ↔
      (∀ ω k l, A ω l k = A ω k l) ∧
      (∀ k l, Measurable (fun ω ↦ A ω k l)) ∧
      (∀ ω k, A ω k k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, ∀ p : UpperTriIdx N, A ω p.1.1 p.1.2 = 0 ∨ A ω p.1.1 p.1.2 = 1) ∧
      ProbabilityTheory.iIndepFun (fun (p : UpperTriIdx N) ω ↦ A ω p.1.1 p.1.2) P ∧
      (∀ p : UpperTriIdx N,
        ∫ ω, A ω p.1.1 p.1.2 ∂P = G (gridPoint N p.1.1) (gridPoint N p.1.2)) := by rfl

/-- Marginal edge probability `P.real {ω | A ω k l = 1} = G (gridPoint N k) (gridPoint N l)` for
every upper-triangular pair `p : UpperTriIdx N`. -/
theorem IsStochasticGraphSample.measureReal_eq_one {G : ℝ → ℝ → ℝ} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {A : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hS : IsStochasticGraphSample G N A P) (p : UpperTriIdx N) :
    P.real {ω | A ω p.1.1 p.1.2 = 1} = G (gridPoint N p.1.1) (gridPoint N p.1.2) := by
  rcases (isStochasticGraphSample_iff G N A P).mp hS with ⟨_, hmeas, _, hbin, _, hint⟩
  have hm : MeasurableSet {ω | A ω p.1.1 p.1.2 = 1} :=
    (hmeas p.1.1 p.1.2) (measurableSet_singleton 1)
  have heq : (fun ω ↦ A ω p.1.1 p.1.2) =
      ({ω | A ω p.1.1 p.1.2 = 1}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases hbin ω p with h | h <;> simp [h]
  have h1 := hint p
  rw [heq, integral_indicator_const _ hm, smul_eq_mul, mul_one] at h1
  exact h1

/-- Loopless stochastic graph sampling (`IsStochasticGraphSample` with zero diagonal
`∀ ω k, A ω k k = 0`). -/
def IsLooplessStochasticGraphSample (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) : Prop :=
  IsStochasticGraphSample G N A P ∧ ∀ ω k, A ω k k = 0

/-- Unapplied definitional equality for `IsLooplessStochasticGraphSample`. -/
theorem isLooplessStochasticGraphSample_def (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsLooplessStochasticGraphSample G N A P =
      (IsStochasticGraphSample G N A P ∧ ∀ ω k, A ω k k = 0) := by rfl

/-- Equivalence characterization of `IsLooplessStochasticGraphSample`. -/
@[simp, grind =]
theorem isLooplessStochasticGraphSample_iff (G : ℝ → ℝ → ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (A : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsLooplessStochasticGraphSample G N A P ↔
      IsStochasticGraphSample G N A P ∧ ∀ ω k, A ω k k = 0 := by rfl

/-- Every loopless stochastic graph sample is a stochastic graph sample. -/
theorem IsLooplessStochasticGraphSample.isStochasticGraphSample {G : ℝ → ℝ → ℝ} {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (h : IsLooplessStochasticGraphSample G N A P) : IsStochasticGraphSample G N A P :=
  ((isLooplessStochasticGraphSample_iff G N A P).mp h).1

/-- Canonical finite product sample space `UpperTriIdx N → Bool` for loopless Bernoulli graph
sampling on `N` vertices. -/
abbrev CanonicalGraphSampleSpace (N : ℕ) : Type := UpperTriIdx N → Bool

/-- Canonical symmetric loopless `{0, 1}` adjacency matrix associated with an upper-triangular
boolean configuration `ω : CanonicalGraphSampleSpace N`. -/
def canonicalGraphSampleMatrix (N : ℕ) (ω : CanonicalGraphSampleSpace N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun k l ↦
    if hkl : k < l then (if ω ⟨(k, l), hkl⟩ then 1 else 0)
    else if hlk : l < k then (if ω ⟨(l, k), hlk⟩ then 1 else 0)
    else 0

/-- Unapplied definitional equality for `canonicalGraphSampleMatrix`. -/
theorem canonicalGraphSampleMatrix_def (N : ℕ) :
    canonicalGraphSampleMatrix N = fun ω k l ↦
      if hkl : k < l then (if ω ⟨(k, l), hkl⟩ then 1 else 0)
      else if hlk : l < k then (if ω ⟨(l, k), hlk⟩ then 1 else 0)
      else 0 := by rfl

/-- Entrywise evaluation of `canonicalGraphSampleMatrix`. -/
@[simp, grind =]
theorem canonicalGraphSampleMatrix_apply (N : ℕ) (ω : CanonicalGraphSampleSpace N)
    (k l : Fin N) :
    canonicalGraphSampleMatrix N ω k l =
      if hkl : k < l then (if ω ⟨(k, l), hkl⟩ then 1 else 0)
      else if hlk : l < k then (if ω ⟨(l, k), hlk⟩ then 1 else 0)
      else 0 := by rfl

/-- Canonical product Bernoulli probability measure on `CanonicalGraphSampleSpace N` induced by a
kernel `G : ℝ → ℝ → ℝ` (clamped via `Set.projIcc 0 1`). -/
def canonicalGraphSampleMeasure (G : ℝ → ℝ → ℝ) (N : ℕ) :
    Measure (CanonicalGraphSampleSpace N) :=
  Measure.pi fun p : UpperTriIdx N ↦
    ProbabilityTheory.bernoulliMeasure true false
      (Set.projIcc (0 : ℝ) 1 zero_le_one (G (gridPoint N p.1.1) (gridPoint N p.1.2)))

/-- Unapplied definitional equality for `canonicalGraphSampleMeasure`. -/
theorem canonicalGraphSampleMeasure_def (G : ℝ → ℝ → ℝ) (N : ℕ) :
    canonicalGraphSampleMeasure G N =
      Measure.pi fun p : UpperTriIdx N ↦
        ProbabilityTheory.bernoulliMeasure true false
          (Set.projIcc (0 : ℝ) 1 zero_le_one (G (gridPoint N p.1.1) (gridPoint N p.1.2))) := by rfl

/-- `canonicalGraphSampleMeasure G N` is a probability measure for every `G` and `N`. -/
instance instIsProbabilityMeasureCanonicalGraphSampleMeasure (G : ℝ → ℝ → ℝ) (N : ℕ) :
    IsProbabilityMeasure (canonicalGraphSampleMeasure G N) := by
  rw [canonicalGraphSampleMeasure_def]; infer_instance

/-- Canonical product-measure inhabitation: whenever `G (gridPoint N k) (gridPoint N l) ∈ [0, 1]`
for all `k < l`, `(canonicalGraphSampleMatrix N, canonicalGraphSampleMeasure G N)` forms a loopless
stochastic graph sample of `G`. -/
theorem isLooplessStochasticGraphSample_canonical {G : ℝ → ℝ → ℝ} {N : ℕ}
    (hG01 : ∀ p : UpperTriIdx N, G (gridPoint N p.1.1) (gridPoint N p.1.2) ∈ Set.Icc (0 : ℝ) 1) :
    IsLooplessStochasticGraphSample G N (canonicalGraphSampleMatrix N)
      (canonicalGraphSampleMeasure G N) := by
  rw [isLooplessStochasticGraphSample_iff, isStochasticGraphSample_iff]
  let bitToReal : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hbit_meas : Measurable bitToReal := Measurable.of_discrete
  have hupper_eq : (fun (p : UpperTriIdx N) (ω : CanonicalGraphSampleSpace N) ↦
      canonicalGraphSampleMatrix N ω p.1.1 p.1.2) = fun p ω ↦ bitToReal (ω p) := by
    ext p ω; simp [canonicalGraphSampleMatrix_apply, p.2, bitToReal]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ω k l
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hnot : ¬ l < k := hkl.asymm
      simp [canonicalGraphSampleMatrix_apply, hkl, hnot]
    · simp [canonicalGraphSampleMatrix_apply]
    · have hnot : ¬ k < l := hlk.asymm
      simp [canonicalGraphSampleMatrix_apply, hlk, hnot]
  · intro k l
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have heq : (fun ω ↦ canonicalGraphSampleMatrix N ω k l) =
          bitToReal ∘ fun ω : CanonicalGraphSampleSpace N ↦ ω ⟨(k, l), hkl⟩ := by
        ext ω; simp [canonicalGraphSampleMatrix_apply, hkl, bitToReal]
      rw [heq]; exact hbit_meas.comp (measurable_pi_apply _)
    · simp [canonicalGraphSampleMatrix_apply]
    · have hnot : ¬ k < l := hlk.asymm
      have heq : (fun ω ↦ canonicalGraphSampleMatrix N ω k l) =
          bitToReal ∘ fun ω : CanonicalGraphSampleSpace N ↦ ω ⟨(l, k), hlk⟩ := by
        ext ω; simp [canonicalGraphSampleMatrix_apply, hnot, hlk, bitToReal]
      rw [heq]; exact hbit_meas.comp (measurable_pi_apply _)
  · intro ω k; simp [canonicalGraphSampleMatrix_apply]
  · intro ω p
    simp only [canonicalGraphSampleMatrix_apply, p.2, ↓reduceDIte]
    cases ω p <;> simp
  · rw [hupper_eq, canonicalGraphSampleMeasure_def]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ bitToReal) (fun _ ↦ hbit_meas)
  · intro p
    have hcongr : (fun ω ↦ canonicalGraphSampleMatrix N ω p.1.1 p.1.2) =
        fun ω : CanonicalGraphSampleSpace N ↦ bitToReal (ω p) := congrFun hupper_eq p
    rw [hcongr, canonicalGraphSampleMeasure_def]
    let μs : UpperTriIdx N → Measure Bool := fun i ↦
      ProbabilityTheory.bernoulliMeasure true false
        (Set.projIcc (0 : ℝ) 1 zero_le_one (G (gridPoint N i.1.1) (gridPoint N i.1.2)))
    have hmap : ∫ ω, bitToReal (ω p) ∂Measure.pi μs = ∫ b, bitToReal b ∂(μs p) := by
      rw [← (MeasureTheory.measurePreserving_eval μs p).map_eq,
        integral_map (measurable_pi_apply p).aemeasurable hbit_meas.aestronglyMeasurable]
    rw [hmap, ProbabilityTheory.integral_bernoulliMeasure]
    simp [bitToReal, Set.projIcc_of_mem zero_le_one (hG01 p)]
  · intro ω k; simp [canonicalGraphSampleMatrix_apply]

/-- Existential inhabitation of `IsLooplessStochasticGraphSample` for any `[0, 1]`-valued weight
graphon `G` and any system size `N`. -/
theorem exists_looplessStochasticGraphSample {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : Ω → Matrix (Fin N) (Fin N) ℝ),
      IsLooplessStochasticGraphSample G N A P := by
  have hIcc := ((isWeightGraphon_def G).mp hG).2
  refine ⟨CanonicalGraphSampleSpace N, inferInstance, canonicalGraphSampleMeasure G N,
    inferInstance, canonicalGraphSampleMatrix N,
    isLooplessStochasticGraphSample_canonical fun p ↦
      hIcc _ (gridPoint_mem_Ioc p.1.1) _ (gridPoint_mem_Ioc p.1.2)⟩

/-! ### 3. High-Probability `L²((0, 1])` Graphon Sampling Bound -/

private lemma twenty_le_of_isLargeEnoughN {K_G : ℕ} {P : IocPartition K_G} {L_G : ℝ}
    {G : ℝ → ℝ → ℝ} {δ : ℝ} {N : ℕ} (hLarge : IsLargeEnoughN P L_G G δ N) :
    20 ≤ N := by
  rcases (isLargeEnoughN_def P L_G G δ N).mp hLarge with ⟨hN_pos, hδ_exp, _, _, hN_exp⟩
  have hlt_exp : (N : ℝ) < Real.exp ((N : ℝ) / 5 - 1) := by
    have hmul : (N : ℝ) * Real.exp (-(N : ℝ) / 5) * Real.exp ((N : ℝ) / 5) <
        Real.exp (-1) * Real.exp ((N : ℝ) / 5) :=
      mul_lt_mul_of_pos_right (hN_exp.trans hδ_exp) (Real.exp_pos _)
    have hzero : -(N : ℝ) / 5 + (N : ℝ) / 5 = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    exact hmul.trans_eq (by ring_nf)
  by_contra hlt20
  push Not at hlt20
  by_cases hle5 : N ≤ 5
  · have hN_le5 : (N : ℝ) ≤ 5 := by exact_mod_cast hle5
    have hexp_le1 : Real.exp ((N : ℝ) / 5 - 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h1_leN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  · have h6 : 6 ≤ N := by omega
    have h19 : N ≤ 19 := by omega
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow1 : (N : ℝ) ^ 5 < (Real.exp ((N : ℝ) / 5 - 1)) ^ 5 :=
      pow_lt_pow_left₀ hlt_exp (Nat.cast_nonneg N) (by norm_num)
    have hpow2 : (Real.exp ((N : ℝ) / 5 - 1)) ^ 5 = (Real.exp 1) ^ (N - 5) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      rw [Nat.cast_sub (by omega : 5 ≤ N)]
      push_cast; ring
    have hpow3 : (Real.exp 1) ^ (N - 5) ≤ (2.72 : ℝ) ^ (N - 5) :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) he.le (N - 5)
    have hpow4 : (2.72 : ℝ) ^ (N - 5) ≤ (N : ℝ) ^ 5 := by
      interval_cases N <;> norm_num
    linarith

private lemma log_two_mul_div_bounds_of_isLargeEnoughN {K_G : ℕ} {P : IocPartition K_G}
    {L_G : ℝ} {G : ℝ → ℝ → ℝ} {δ : ℝ} {N : ℕ} (hG : IsWeightGraphon G)
    (hLip : IsPiecewiseLipschitzOn P L_G G) (hLarge : IsLargeEnoughN P L_G G δ N) :
    4 < Real.log (2 * (N : ℝ) / δ) ∧ Real.log (2 * (N : ℝ) / δ) < (N : ℝ) := by
  have h20 : 20 ≤ N := twenty_le_of_isLargeEnoughN hLarge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := hLarge.pos_delta
  rcases (isLargeEnoughN_def P L_G G δ N).mp hLarge with ⟨_, hδ_exp, _, hsup_lt, _⟩
  refine ⟨?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h20
    have hinv : Real.exp 1 < δ⁻¹ := by
      rw [Real.exp_neg, lt_inv_comm₀ hδ_pos (Real.exp_pos 1)] at hδ_exp
      exact hδ_exp
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have he3 : (Real.exp 1) ^ 3 < 40 :=
      (pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num)).trans (by norm_num)
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 3 * Real.exp 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    calc Real.exp 4 = (Real.exp 1) ^ 3 * Real.exp 1 := hexp4
      _ < 40 * Real.exp 1 := mul_lt_mul_of_pos_right he3 (Real.exp_pos 1)
      _ ≤ (2 * (N : ℝ)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg 1)
      _ < (2 * (N : ℝ)) * δ⁻¹ := mul_lt_mul_of_pos_left hinv (by positivity)
      _ = 2 * (N : ℝ) / δ := (div_eq_mul_inv _ _).symm
  · have hIcc := ((isWeightGraphon_def G).mp hG).2
    have hL : 0 ≤ L_G := ((isPiecewiseLipschitzOn_def P L_G G).mp hLip).1
    have hne : ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1).Nonempty :=
      (Set.nonempty_Ioc.mpr zero_lt_one).image _
    have hsup_le1 : sSup ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) ≤ 1 := by
      refine csSup_le hne ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      by_cases hint : Integrable (fun v ↦ G u v) unitIocMeasure
      · exact (integral_mono_ae hint (integrable_const (1 : ℝ))
          (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ (hIcc u hu v hv).2)).trans_eq (by simp)
      · rw [integral_undef hint]; norm_num
    have hdiv_lt1 : Real.log (2 * (N : ℝ) / δ) / (N : ℝ) < 1 := by
      have hnonneg : 0 ≤ (2 * (K_G : ℝ) + 3 * L_G) / (N : ℝ) := by positivity
      linarith [hsup_lt.trans_le hsup_le1]
    exact (div_lt_one hN_pos).mp hdiv_lt1

private def symEdgeBasis {N : ℕ} (p : UpperTriIdx N) : Matrix (Fin N) (Fin N) ℝ :=
  fun k l ↦ if (k = p.1.1 ∧ l = p.1.2) ∨ (k = p.1.2 ∧ l = p.1.1) then 1 else 0

private lemma symEdgeBasis_isSymm {N : ℕ} (p : UpperTriIdx N) : (symEdgeBasis p).IsSymm := by
  ext k l
  dsimp only [symEdgeBasis, Matrix.transpose_apply]
  exact if_congr (by tauto) rfl rfl

private lemma symEdgeBasis_sq {N : ℕ} (p : UpperTriIdx N) :
    (symEdgeBasis p) ^ 2 =
      Matrix.diagonal (fun k : Fin N ↦ if k = p.1.1 ∨ k = p.1.2 then (1 : ℝ) else 0) := by
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  ext k l
  rw [sq, Matrix.mul_apply]
  by_cases hk1 : k = p.1.1
  · subst hk1
    rw [Finset.sum_eq_single p.1.2]
    · by_cases hl : l = p.1.1
      · subst hl; simp [symEdgeBasis, hne]
      · simp [symEdgeBasis, hne, hne.symm, hl, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
    · intro m _ hm; simp [symEdgeBasis, hne, hm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hk2 : k = p.1.2
    · subst hk2
      rw [Finset.sum_eq_single p.1.1]
      · by_cases hl : l = p.1.2
        · subst hl; simp [symEdgeBasis, hne]
        · simp [symEdgeBasis, hne, hne.symm, hl, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
      · intro m _ hm; simp [symEdgeBasis, hne.symm, hm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero fun m _ ↦ by simp [symEdgeBasis, hk1, hk2]]
      by_cases hkl : k = l
      · subst hkl; simp [hk1, hk2]
      · simp [Matrix.diagonal_apply_ne _ hkl]

private lemma norm_symEdgeBasis_le_one {N : ℕ} (p : UpperTriIdx N) :
    ‖symEdgeBasis p‖ ≤ 1 := by
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hstar : star (symEdgeBasis p) = symEdgeBasis p := by
    ext k l
    simp only [Matrix.star_apply, star_trivial]
    exact congr_fun₂ (symEdgeBasis_isSymm p) k l
  have hsq_norm : ‖symEdgeBasis p‖ ^ 2 = ‖(symEdgeBasis p) ^ 2‖ := by
    rw [sq, sq, ← CStarRing.norm_star_mul_self, hstar]
  have hdiag_le : ‖(symEdgeBasis p) ^ 2‖ ≤ 1 := by
    rw [symEdgeBasis_sq p, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    split_ifs <;> simp
  exact le_of_sq_le_sq (by linarith [hsq_norm, hdiag_le]) zero_le_one

private lemma card_upperTriIdx_incident_le {N : ℕ} (k : Fin N) :
    (Finset.univ.filter fun p : UpperTriIdx N ↦ k = p.1.1 ∨ k = p.1.2).card ≤ N := by
  classical
  let inc : Finset (UpperTriIdx N) :=
    Finset.univ.filter fun p : UpperTriIdx N ↦ k = p.1.1 ∨ k = p.1.2
  let ψ : {p // p ∈ inc} → Fin N := fun x ↦ if x.1.1.1 = k then x.1.1.2 else x.1.1.1
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hx_or : k = x.1.1.1 ∨ k = x.1.1.2 := (Finset.mem_filter.mp x.2).2
    have hy_or : k = y.1.1.1 ∨ k = y.1.1.2 := (Finset.mem_filter.mp y.2).2
    have hx_pair : (x.1.1.1, x.1.1.2) = (min k (ψ x), max k (ψ x)) := by
      rcases hx_or with hxk | hxk
      · have hlt : k < x.1.1.2 := hxk ▸ x.1.2
        simp [ψ, hxk.symm, min_eq_left hlt.le, max_eq_right hlt.le]
      · have hlt : x.1.1.1 < k := hxk ▸ x.1.2
        simp [ψ, hxk.symm, hlt.ne, min_eq_right hlt.le, max_eq_left hlt.le]
    have hy_pair : (y.1.1.1, y.1.1.2) = (min k (ψ y), max k (ψ y)) := by
      rcases hy_or with hyk | hyk
      · have hlt : k < y.1.1.2 := hyk ▸ y.1.2
        simp [ψ, hyk.symm, min_eq_left hlt.le, max_eq_right hlt.le]
      · have hlt : y.1.1.1 < k := hyk ▸ y.1.2
        simp [ψ, hyk.symm, hlt.ne, min_eq_right hlt.le, max_eq_left hlt.le]
    apply Subtype.ext; apply Subtype.ext
    change (x.1.1.1, x.1.1.2) = (y.1.1.1, y.1.1.2)
    rw [hx_pair, hy_pair, hxy]
  calc inc.card = Fintype.card {p // p ∈ inc} := (Fintype.card_coe inc).symm
    _ ≤ Fintype.card (Fin N) := Fintype.card_le_of_injective ψ hψ_inj
    _ = N := Fintype.card_fin N

/-- Core measurable event bound: there exists a measurable bad event `E_bad` of probability at most
`δ` outside which `‖|G - G^N‖| ≤ graphonPsi K_G L_G δ N`. -/
private lemma exists_measurable_bad_event_graphonPsi {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ} {P : IocPartition K_G}
    {L_G δ : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G) (hLarge : IsLargeEnoughN P L_G G δ N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    ∃ E_bad : Set Ω, MeasurableSet E_bad ∧ P_prob.real E_bad ≤ δ ∧
      ∀ ω ∉ E_bad,
        kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v) ≤
          graphonPsi K_G L_G δ N := by
  have h20 : 20 ≤ N := twenty_le_of_isLargeEnoughN hLarge
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hδ_pos : 0 < δ := hLarge.pos_delta
  have h2K_le : 2 * K_G ≤ N := by have := hLarge.two_mul_succ_lt; omega
  rcases log_two_mul_div_bounds_of_isLargeEnoughN hG hLip hLarge with ⟨hL_gt4, hL_ltN⟩
  rcases (isStochasticGraphSample_iff G N A P_prob).mp hSample with
    ⟨hA_symm, hA_meas, hA_diag, hA_bin, hA_indep, hA_int⟩
  have hIcc := ((isWeightGraphon_def G).mp hG).2
  let q : UpperTriIdx N → ℝ := fun p ↦ G (gridPoint N p.1.1) (gridPoint N p.1.2)
  let Z : UpperTriIdx N → Ω → Matrix (Fin N) (Fin N) ℝ :=
    fun p ω ↦ (A ω p.1.1 p.1.2 - q p) • symEdgeBasis p
  let diagDiff : Ω → Matrix (Fin N) (Fin N) ℝ :=
    fun ω ↦ Matrix.diagonal fun k ↦ A ω k k - G (gridPoint N k) (gridPoint N k)
  let L : ℝ := Real.log (2 * (N : ℝ) / δ)
  let s_tot : ℝ := Real.sqrt (4 * (N : ℝ) * L)
  let s' : ℝ := s_tot - 1
  have hs_sq : s_tot ^ 2 = 4 * (N : ℝ) * L := Real.sq_sqrt (by positivity)
  have hs'_pos : 0 < s' := by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h20
    have hsq_gt : (17 : ℝ) ^ 2 < s_tot ^ 2 := by nlinarith
    have h17 : 17 < s_tot := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_gt
    dsimp only [s']; linarith
  have hs_lt_2N : s_tot < 2 * (N : ℝ) := by
    have hsq_lt : s_tot ^ 2 < (2 * (N : ℝ)) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hZ_meas_m (p : UpperTriIdx N) : Measurable (Z p) := by
    have hc : Continuous fun x : ℝ ↦ (x - q p) • symEdgeBasis p := by fun_prop
    exact hc.measurable.comp (hA_meas p.1.1 p.1.2)
  have hsum_meas : Measurable (fun ω ↦ ∑ p : UpperTriIdx N, Z p ω) :=
    Finset.measurable_sum Finset.univ fun p _ ↦ hZ_meas_m p
  let E_bad : Set Ω := {ω | s' ≤ ‖∑ p : UpperTriIdx N, Z p ω‖}
  have hE_meas : MeasurableSet E_bad :=
    (continuous_norm.measurable.comp hsum_meas) measurableSet_Ici
  have hZ_indep : iIndepFun Z P_prob :=
    hA_indep.comp (fun p x ↦ (x - q p) • symEdgeBasis p)
      (fun p ↦ (by fun_prop : Continuous fun x : ℝ ↦ (x - q p) • symEdgeBasis p).measurable)
  have hZ_symm : ∀ p ∈ (Finset.univ : Finset (UpperTriIdx N)), ∀ᵐ ω ∂P_prob, (Z p ω).IsSymm :=
    fun p _ ↦ Filter.Eventually.of_forall fun ω ↦ (symEdgeBasis_isSymm p).smul _
  have hZ_bdd : ∀ p ∈ (Finset.univ : Finset (UpperTriIdx N)), ∀ᵐ ω ∂P_prob, ‖Z p ω‖ ≤ 1 := by
    intro p _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Z]
    rw [norm_smul, Real.norm_eq_abs]
    have hqp : q p ∈ Set.Icc (0 : ℝ) 1 :=
      hIcc _ (gridPoint_mem_Ioc p.1.1) _ (gridPoint_mem_Ioc p.1.2)
    have hA01 : A ω p.1.1 p.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hA_bin ω p with h | h <;> simp [h]
    have habs : |A ω p.1.1 p.1.2 - q p| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hA01.2, hqp.1], by linarith [hqp.2, hA01.1]⟩
    exact (mul_le_mul habs (norm_symEdgeBasis_le_one p) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hA_int_p (p : UpperTriIdx N) : Integrable (fun ω ↦ A ω p.1.1 p.1.2) P_prob := by
    refine Integrable.of_bound (hA_meas p.1.1 p.1.2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases hA_bin ω p with h | h <;> simp [h]
  have hZ_mean : ∀ p ∈ (Finset.univ : Finset (UpperTriIdx N)), ∫ ω, Z p ω ∂P_prob = 0 := by
    intro p _
    dsimp only [Z]
    rw [integral_smul_const, integral_sub (hA_int_p p) (integrable_const (q p)),
      hA_int p, integral_const, probReal_univ, one_smul, sub_self, zero_smul]
  let V : Matrix (Fin N) (Fin N) ℝ := ((N : ℝ) / 4) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hV_psd : V.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hV_norm : ‖V‖ = (N : ℝ) / 4 := by
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) / 4),
      ← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one, mul_one]
  have hV_le : ∑ p ∈ (Finset.univ : Finset (UpperTriIdx N)), ∫ ω, (Z p ω) ^ 2 ∂P_prob ≤ V := by
    let v : UpperTriIdx N → ℝ := fun p ↦ ∫ ω, (A ω p.1.1 p.1.2 - q p) ^ 2 ∂P_prob
    have hv_le (p : UpperTriIdx N) : v p ≤ 1 / 4 := by
      have hsq_eq : (fun ω ↦ (A ω p.1.1 p.1.2 - q p) ^ 2) =
          fun ω ↦ A ω p.1.1 p.1.2 * (1 - 2 * q p) + (q p) ^ 2 := by
        ext ω
        have hA2 : (A ω p.1.1 p.1.2) ^ 2 = A ω p.1.1 p.1.2 := by
          rcases hA_bin ω p with h | h <;> simp [h]
        linear_combination hA2
      dsimp only [v]
      rw [hsq_eq, integral_add ((hA_int_p p).mul_const _) (integrable_const _),
        integral_mul_const, hA_int p, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg (q p - 1 / 2)]
    have hZ2_int (p : UpperTriIdx N) :
        ∫ ω, (Z p ω) ^ 2 ∂P_prob =
          Matrix.diagonal fun k ↦ if k = p.1.1 ∨ k = p.1.2 then v p else 0 := by
      have hfun : (fun ω ↦ (Z p ω) ^ 2) =
          fun ω ↦ ((A ω p.1.1 p.1.2 - q p) ^ 2) •
            Matrix.diagonal (fun k : Fin N ↦ if k = p.1.1 ∨ k = p.1.2 then (1 : ℝ) else 0) := by
        ext ω k l; dsimp only [Z]; rw [smul_pow, symEdgeBasis_sq p]
      rw [hfun, integral_smul_const]
      ext k l
      by_cases hkl : k = l
      · subst hkl; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        split_ifs <;> simp [v]
      · simp [Matrix.diagonal_apply_ne _ hkl]
    have hsum_diag :
        ∑ p : UpperTriIdx N, ∫ ω, (Z p ω) ^ 2 ∂P_prob =
          Matrix.diagonal fun k ↦
            ∑ p : UpperTriIdx N, if k = p.1.1 ∨ k = p.1.2 then v p else 0 := by
      simp_rw [hZ2_int]; ext k l
      rw [Matrix.sum_apply]
      by_cases hkl : k = l
      · subst hkl; simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hkl]
    rw [hsum_diag, Matrix.le_iff]
    have hdiff_eq : V - Matrix.diagonal
        (fun k ↦ ∑ p : UpperTriIdx N, if k = p.1.1 ∨ k = p.1.2 then v p else 0) =
        Matrix.diagonal fun k ↦
          (N : ℝ) / 4 - ∑ p : UpperTriIdx N, if k = p.1.1 ∨ k = p.1.2 then v p else 0 := by
      ext k l
      by_cases hkl : k = l
      · subst hkl; simp [V, Matrix.diagonal_apply_eq]
      · simp [V, Matrix.one_apply_ne hkl, Matrix.diagonal_apply_ne _ hkl]
    rw [hdiff_eq]
    refine Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr ?_
    calc ∑ p : UpperTriIdx N, (if k = p.1.1 ∨ k = p.1.2 then v p else 0)
        ≤ ∑ p : UpperTriIdx N, (if k = p.1.1 ∨ k = p.1.2 then (1 / 4 : ℝ) else 0) :=
          Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact hv_le p; exact le_rfl]
      _ = ((Finset.univ.filter fun p : UpperTriIdx N ↦ k = p.1.1 ∨ k = p.1.2).card : ℝ) *
            (1 / 4) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_upperTriIdx_incident_le k)
            (by norm_num)
      _ = (N : ℝ) / 4 := by ring
  have hbern := ambient_matrix_bernstein_norm hZ_indep (fun p ↦ (hZ_meas_m p).aemeasurable)
    zero_le_one hZ_symm hZ_mean hZ_bdd hV_psd hV_le hs'_pos
  have hprob_le : P_prob.real E_bad ≤ δ := by
    have hratio : L ≤ (s' ^ 2 / 2) / (‖V‖ + 1 * s' / 3) := by
      rw [hV_norm, one_mul, le_div_iff₀ (by positivity : 0 < (N : ℝ) / 4 + s' / 3)]
      dsimp only [s']
      nlinarith [hs_sq, mul_lt_mul_of_pos_left hs_lt_2N (by linarith : 0 < 4 * L + 12),
        mul_pos hNr_pos (by linarith : 0 < 13 * L - 24)]
    have hexp_le : Real.exp (-(s' ^ 2 / 2) / (‖V‖ + 1 * s' / 3)) ≤ (2 * (N : ℝ) / δ)⁻¹ := by
      have hlog_exp : (2 * (N : ℝ) / δ)⁻¹ = Real.exp (-L) := by
        dsimp only [L]
        rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * (N : ℝ) / δ)]
      rw [neg_div, hlog_exp]
      exact Real.exp_le_exp.mpr (neg_le_neg hratio)
    calc P_prob.real E_bad
        ≤ 2 * (Fintype.card (Fin N) : ℝ) *
            Real.exp (-(s' ^ 2 / 2) / (‖V‖ + 1 * s' / 3)) := hbern
      _ ≤ 2 * (N : ℝ) * (2 * (N : ℝ) / δ)⁻¹ := by
          rw [Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ := by field_simp [hNr_pos.ne', hδ_pos.ne']
  refine ⟨E_bad, hE_meas, hprob_le, fun ω hω_good ↦ ?_⟩
  have hsum_lt : ‖∑ p : UpperTriIdx N, Z p ω‖ < s' := not_le.mp hω_good
  have hdecomp : A ω - detSampleMatrix G N = (∑ p : UpperTriIdx N, Z p ω) + diagDiff ω := by
    ext k l
    simp only [Matrix.sub_apply, detSampleMatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      diagDiff]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [Matrix.diagonal_apply_ne _ hkl.ne, add_zero, Finset.sum_eq_single ⟨(k, l), hkl⟩]
      · simp [Z, q, symEdgeBasis]
      · intro p _ hp
        have h1 : ¬ (k = p.1.1 ∧ l = p.1.2) := fun ⟨h1, h2⟩ ↦
          hp (Subtype.ext (Prod.ext h1.symm h2.symm))
        have h2 : ¬ (k = p.1.2 ∧ l = p.1.1) := fun ⟨h1, h2⟩ ↦ by
          have := p.2; subst h1; subst h2; exact hkl.asymm this
        simp [Z, symEdgeBasis, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.diagonal_apply_eq]
      have h0 : ∑ p : UpperTriIdx N, Z p ω k k = 0 := Finset.sum_eq_zero fun p _ ↦ by
        have hne : p.1.1 ≠ p.1.2 := p.2.ne
        have h1 : ¬ (k = p.1.1 ∧ k = p.1.2) := fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)
        have h2 : ¬ (k = p.1.2 ∧ k = p.1.1) := fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1)
        simp [Z, symEdgeBasis, h1, h2]
      rw [h0, zero_add]
    · rw [Matrix.diagonal_apply_ne _ hlk.ne', add_zero, Finset.sum_eq_single ⟨(l, k), hlk⟩]
      · have hsymG : G (gridPoint N l) (gridPoint N k) = G (gridPoint N k) (gridPoint N l) :=
          ((isSymmKernelOnIoc_def G).mp hSymm) _ (gridPoint_mem_Ioc l) _ (gridPoint_mem_Ioc k)
        simp [Z, q, symEdgeBasis, hA_symm ω l k, hsymG]
      · intro p _ hp
        have h1 : ¬ (k = p.1.1 ∧ l = p.1.2) := fun ⟨h1, h2⟩ ↦ by
          have := p.2; subst h1; subst h2; exact hlk.asymm this
        have h2 : ¬ (k = p.1.2 ∧ l = p.1.1) := fun ⟨h1, h2⟩ ↦
          hp (Subtype.ext (Prod.ext h2.symm h1.symm))
        simp [Z, symEdgeBasis, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag_norm : ‖diagDiff ω‖ ≤ 1 := by
    dsimp only [diagDiff]
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have h1 := hA_diag ω k
    have h2 := hIcc _ (gridPoint_mem_Ioc k) _ (gridPoint_mem_Ioc k)
    exact ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
  have hmat_norm : ‖A ω - detSampleMatrix G N‖ ≤ s_tot := by
    rw [hdecomp]
    calc ‖(∑ p : UpperTriIdx N, Z p ω) + diagDiff ω‖
        ≤ ‖∑ p : UpperTriIdx N, Z p ω‖ + ‖diagDiff ω‖ := norm_add_le _ _
      _ ≤ s' + 1 := add_le_add hsum_lt.le hdiag_norm
      _ = s_tot := sub_add_cancel s_tot 1
  have hstoch_op :
      kernelL2OpNorm (fun u v ↦ matrixStepKernel (A ω) u v - detSampleKernel G N u v) ≤
        Real.sqrt (4 * L / (N : ℝ)) := by
    have hker_eq : (fun u v ↦ matrixStepKernel (A ω) u v - detSampleKernel G N u v) =
        matrixStepKernel (A ω - detSampleMatrix G N) := by
      ext u v; rw [detSampleKernel_def, matrixStepKernel_sub, Pi.sub_apply, Pi.sub_apply]
    have hsqrt_eq : (N : ℝ)⁻¹ * s_tot = Real.sqrt (4 * L / (N : ℝ)) := by
      dsimp only [s_tot]
      rw [show 4 * L / (N : ℝ) = (4 * (N : ℝ) * L) / (N : ℝ) ^ 2 by
        field_simp [hNr_pos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hNr_pos.le,
        div_eq_inv_mul]
    rw [hker_eq, kernelL2OpNorm_matrixStepKernel hN_pos]
    exact (mul_le_mul_of_nonneg_left hmat_norm (inv_nonneg.mpr hNr_pos.le)).trans_eq hsqrt_eq
  have hdet_op := kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon hG hLip hN_pos h2K_le
  have hdiff_ker : (fun u v ↦ G u v - matrixStepKernel (A ω) u v) =
      fun u v ↦ (G u v - detSampleKernel G N u v) -
        (matrixStepKernel (A ω) u v - detSampleKernel G N u v) := by
    ext u v; ring
  rw [hdiff_ker, graphonPsi_def]
  have htri := kernelL2OpNorm_sub_le
    (hG.isBoundedKernelOnIoc.sub (isBoundedKernelOnIoc_detSampleKernel G N))
    ((isBoundedKernelOnIoc_matrixStepKernel (A ω)).sub (isBoundedKernelOnIoc_detSampleKernel G N))
  dsimp only [L] at hstoch_op
  linarith

/-- Upper tail bound `P_prob.real {ω | ψ_{δ, G}(N) < ‖|G - G^N(ω)‖|} ≤ δ` for a stochastically
sampled symmetric piecewise Lipschitz `[0, 1]`-valued weight graphon under `IsLargeEnoughN`. -/
theorem measureReal_kernelL2OpNorm_gt_graphonPsi_le {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ} {P : IocPartition K_G}
    {L_G δ : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G) (hLarge : IsLargeEnoughN P L_G G δ N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    P_prob.real
        {ω | graphonPsi K_G L_G δ N <
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v)} ≤ δ := by
  rcases exists_measurable_bad_event_graphonPsi hG hSymm hLip hLarge hSample with
    ⟨E_bad, _, hprob, hgood⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans hprob
  by_contra hnot
  exact not_le_of_gt hω (hgood ω hnot)

/-- With probability at least `1 - δ`, the `L²((0, 1])` operator-norm distance between a symmetric
piecewise Lipschitz weight graphon `G` and its stochastic sample `matrixStepKernel (A ω)` is at
most `graphonPsi K_G L_G δ N` whenever `IsLargeEnoughN P L_G G δ N`. -/
theorem one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ} {P : IocPartition K_G}
    {L_G δ : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G) (hLarge : IsLargeEnoughN P L_G G δ N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    1 - δ ≤
      P_prob.real
        {ω | kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v) ≤
          graphonPsi K_G L_G δ N} := by
  rcases exists_measurable_bad_event_graphonPsi hG hSymm hLip hLarge hSample with
    ⟨E_bad, hE_meas, hprob, hgood⟩
  have hcompl : P_prob.real E_badᶜ = 1 - P_prob.real E_bad := by
    rw [measureReal_compl hE_meas, probReal_univ]
  calc 1 - δ ≤ 1 - P_prob.real E_bad := sub_le_sub_left hprob 1
    _ = P_prob.real E_badᶜ := hcompl.symm
    _ ≤ P_prob.real
          {ω | kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v) ≤
            graphonPsi K_G L_G δ N} := measureReal_mono hgood

/-- `(0, 1]`-valued `IsGraphon` specialization of
`one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi`. -/
theorem one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi_of_isGraphon {Ω : Type*}
    [MeasurableSpace Ω] {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ}
    {P : IocPartition K_G} {L_G δ : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hG : IsGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G) (hLarge : IsLargeEnoughN P L_G G δ N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    1 - δ ≤
      P_prob.real
        {ω | kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v) ≤
          graphonPsi K_G L_G δ N} :=
  one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi hG.isWeightGraphon hSymm hLip hLarge hSample

/-- High-probability (`δ = 2 / N`) upper tail bound against `graphonPsiHighProb K_G L_G N`. -/
theorem measureReal_kernelL2OpNorm_gt_graphonPsiHighProb_le {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ} {P : IocPartition K_G}
    {L_G : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G)
    (hLarge : IsLargeEnoughN P L_G G (2 / (N : ℝ)) N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    P_prob.real
        {ω | graphonPsiHighProb K_G L_G N <
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v)} ≤
      2 / (N : ℝ) := by
  have hN : 0 < N := ((isLargeEnoughN_def P L_G G (2 / (N : ℝ)) N).mp hLarge).1
  rw [← graphonPsi_two_div_eq K_G L_G hN]
  exact measureReal_kernelL2OpNorm_gt_graphonPsi_le hG hSymm hLip hLarge hSample

/-- High-probability (`δ = 2 / N`) concentration bound: with probability at least `1 - 2 / N`,
`‖|G - G^N(ω)‖| ≤ graphonPsiHighProb K_G L_G N` under `IsLargeEnoughN P L_G G (2 / N) N`. -/
theorem one_sub_two_div_le_measureReal_kernelL2OpNorm_le_graphonPsiHighProb {Ω : Type*}
    [MeasurableSpace Ω] {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {K_G : ℕ}
    {P : IocPartition K_G} {L_G : ℝ} {G : ℝ → ℝ → ℝ} {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P L_G G)
    (hLarge : IsLargeEnoughN P L_G G (2 / (N : ℝ)) N)
    (hSample : IsStochasticGraphSample G N A P_prob) :
    1 - 2 / (N : ℝ) ≤
      P_prob.real
        {ω | kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel (A ω) u v) ≤
          graphonPsiHighProb K_G L_G N} := by
  have hN : 0 < N := ((isLargeEnoughN_def P L_G G (2 / (N : ℝ)) N).mp hLarge).1
  rw [← graphonPsi_two_div_eq K_G L_G hN]
  exact one_sub_le_measureReal_kernelL2OpNorm_le_graphonPsi hG hSymm hLip hLarge hSample

end Papers.arxiv_2405_08623
