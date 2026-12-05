module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Yilun Cai, "Insights into
   Weighted Sum Sampling Approaches for Multi-Criteria Decision Making Problems",
   arXiv:2410.03931, https://arxiv.org/abs/2410.03931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_03931.Scalarisation
public import Papers.arxiv_2410_03931.UniformAndDirichlet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structured Latin Hypercube Sampling, Adaptive Subdivision, and Weighted-Sum Guarantees

This module formalizes under standard Lean axioms the Latin hypercube sampling (LHS), structured
Latin hypercube sampling (SLHS), and structured adaptive subdivision methods for weighted-sum
multi-criteria decision making from Aled Williams and Yilun Cai, *Insights into Weighted Sum
Sampling Approaches for Multi-Criteria Decision Making Problems* (`arXiv:2410.03931`), together
with end-to-end Pareto efficiency and weak efficiency guarantees connecting the weight-sampling
schemes to weighted-sum scalarisation:

- **Coordinate weight normalisation and Latin hypercube pairing**: `normaliseWeights` and
  `normalisePair` bridged to `TauCeti.Probability.dirichletNormalize`, scale invariance, standard
  and interior simplex membership, LHS shuffle sample and pair counts (`lhsSamplesPerShuffle`,
  `lhsTotalSampleCount`, `lhsPairCount`), and distinct-subinterval sum positivity (`1 / d ≤ a + b`).
- **Bi-objective SLHS interval pairing and post-normalisation invariance**: `IsSLHSPaired`
  (`a₁ + b₂ = 1 ∧ a₂ + b₁ = 1`), the strict ordered-subinterval post-normalisation theorem
  `post_normalise_mem_Icc`, generalized post-normalisation invariance for even-depth complementary
  pairs (`slhs_even_pair_mem_uniformSubinterval`, including the adjacent middle pair at
  `k = d / 2 - 1`) and odd-depth self-paired middle subintervals
  (`slhs_odd_middle_mem_uniformSubinterval`), and complete verification of the depth-`4` worked
  example (`exampleOnePair1_properties`, `exampleOnePair2_properties`,
  `exampleOnePair1_ne_exampleOnePair2`).
- **Higher-dimensional SLHS (`p ≥ 3`), non-invariance contrast, and midpoint-deviation bounds**:
  `intervalMidpoint`, `IsMidpointSumClose`, explicit counterexamples at `p = 3` (`δ = 1 / 8`) and
  `p = 4` (`δ = 0`) showing that post-normalisation samples need not remain in their grouped
  uniform subintervals, sharp pre-normalisation sum bounds `1 ± (δ + p / (2 d))`, endpoint
  sharpness, reciprocal normalisation-factor bounds, and coordinatewise post-normalisation drift
  bounds.
- **Structured adaptive subdivision and redundancy stopping**: `ShouldSubdivide` using the
  Euclidean `ℓ_2`-norm on `EuclideanSpace ℝ (Fin p)`, `ShouldTerminate` for the nondominated-to-
  searched ratio `N / D < ρ`, and iterative `d`-ary adaptive subinterval width `1 / d ^ r`.
- **End-to-end WSM efficiency guarantees**: weak and strict Pareto efficiency and nondominance
  theorems for uniform increment grids, Dirichlet random sampling (almost surely strictly Pareto
  efficient on `TauCeti.Probability.dirichletMeasure α`), bi-objective SLHS (even and odd depth),
  and higher-dimensional SLHS under midpoint-sum closeness.

## Main declarations

- `Papers.arxiv_2410_03931.normaliseWeights`, `Papers.arxiv_2410_03931.normalisePair`,
  `Papers.arxiv_2410_03931.lhsSamplesPerShuffle`, `Papers.arxiv_2410_03931.lhsPairCount`.
- `Papers.arxiv_2410_03931.IsSLHSPaired`, `Papers.arxiv_2410_03931.post_normalise_mem_Icc`,
  `Papers.arxiv_2410_03931.post_normalise_mem_Icc_of_pos_add`,
  `Papers.arxiv_2410_03931.slhs_even_pair_mem_uniformSubinterval`,
  `Papers.arxiv_2410_03931.slhs_odd_middle_mem_uniformSubinterval`,
  `Papers.arxiv_2410_03931.exampleOnePair1_properties`,
  `Papers.arxiv_2410_03931.exampleOnePair2_properties`,
  `Papers.arxiv_2410_03931.exampleOnePair1_ne_exampleOnePair2`.
- `Papers.arxiv_2410_03931.intervalMidpoint`, `Papers.arxiv_2410_03931.IsMidpointSumClose`,
  `Papers.arxiv_2410_03931.exists_slhs_three_not_mem_uniformSubinterval`,
  `Papers.arxiv_2410_03931.exists_slhs_four_zero_delta_not_mem_uniformSubinterval`,
  `Papers.arxiv_2410_03931.sum_mem_Icc_of_isMidpointSumClose`,
  `Papers.arxiv_2410_03931.sum_mem_Icc_of_isMidpointSumClose_width_inv`,
  `Papers.arxiv_2410_03931.sum_mem_Icc_of_mem_uniformSubinterval`,
  `Papers.arxiv_2410_03931.sum_eq_lower_bound_at_left_endpoints`,
  `Papers.arxiv_2410_03931.sum_eq_upper_bound_at_right_endpoints`,
  `Papers.arxiv_2410_03931.inv_sum_mem_Icc_of_isMidpointSumClose_width_inv`,
  `Papers.arxiv_2410_03931.abs_normaliseWeights_sub_le_of_isMidpointSumClose_width_inv`.
- `Papers.arxiv_2410_03931.ShouldSubdivide`, `Papers.arxiv_2410_03931.ShouldTerminate`,
  `Papers.arxiv_2410_03931.adaptiveSubintervalWidth`.
- `Papers.arxiv_2410_03931.isLinearWeaklyEfficient_of_mem_uniformWeightGrid`,
  `Papers.arxiv_2410_03931.isLinearEfficient_of_mem_intSimplexGrid_pos`,
  `Papers.arxiv_2410_03931.ae_mem_posStdSimplexSet_dirichletMeasure`,
  `Papers.arxiv_2410_03931.ae_dirichletMeasure_isLinearEfficient`,
  `Papers.arxiv_2410_03931.isLinearWeaklyEfficient_slhs_even_pair`,
  `Papers.arxiv_2410_03931.isLinearEfficient_slhs_even_interior_pair`,
  `Papers.arxiv_2410_03931.isLinearEfficient_slhs_odd_middle`,
  `Papers.arxiv_2410_03931.isLinearWeaklyEfficient_slhs_multi`,
  `Papers.arxiv_2410_03931.isLinearEfficient_slhs_multi_pos`.

## Source correspondence

Anchored to `main.tex` (Sections 1 and 3, lines 122–134, 308–548,
and 673–758):

- Section 3.1 (LHS sampling, shuffles, and normalisation, lines 309–318) and Section 3.2 (LHS
  extension, lines 673–674): `normaliseWeights`, `normaliseWeights_eq_dirichletNormalize`,
  `normaliseWeights_const_mul`, `sum_normaliseWeights`, `normaliseWeights_mem_stdSimplexSet`,
  `normaliseWeights_mem_posStdSimplexSet`, `normalisePair`, `lhsSamplesPerShuffle`,
  `even_lhsSamplesPerShuffle`, `lhsTotalSampleCount`, `lhsPairCount`, `two_mul_lhsPairCount`,
  `lhsPairCount_of_even`, `lhsPairCount_of_odd`, `inv_le_add_of_mem_uniformSubinterval_lt`,
  `add_pos_of_mem_uniformSubinterval_lt`,
  `normalisePair_mem_stdSimplexSet_of_mem_uniformSubinterval_lt`.
- Section 3.1 (`\label{SLHS_property}`, Example 1, Lemma 2 `\label{Lemma_post_normalise}`, and
  `\label{bounding_lemma}`, lines 368–493): `IsSLHSPaired`, `IsSLHSPaired.symm`,
  `IsSLHSPaired.width_eq`, `isSLHSPaired_uniformSubinterval`, `add_pos_of_ordered_subintervals`,
  `post_normalise_mem_Icc`, `post_normalise_mem_Icc_of_pos_add`,
  `slhs_even_pair_mem_uniformSubinterval`, `slhs_odd_middle_mem_uniformSubinterval`,
  `exampleOnePair1_properties`, `exampleOnePair2_properties`, `exampleOnePair1_ne_exampleOnePair2`.
- Section 3.2 (`\label{0_1_d_division}`, contrast with `p = 2`, and
  pre- and post-normalisation bounds, lines 677–746): `intervalMidpoint`,
  `abs_sub_intervalMidpoint_le`,
  `intervalMidpoint_uniformSubinterval`, `IsMidpointSumClose`,
  `exists_slhs_three_not_mem_uniformSubinterval`,
  `exists_slhs_four_zero_delta_not_mem_uniformSubinterval`, `sum_mem_Icc_of_isMidpointSumClose`,
  `sum_mem_Icc_of_isMidpointSumClose_width_inv`, `sum_mem_Icc_of_mem_uniformSubinterval`,
  `sum_eq_lower_bound_at_left_endpoints`, `sum_eq_upper_bound_at_right_endpoints`,
  `sum_pos_of_isMidpointSumClose_width_inv`,
  `normaliseWeights_mem_stdSimplexSet_of_isMidpointSumClose_width_inv`,
  `inv_sum_mem_Icc_of_isMidpointSumClose_width_inv`,
  `abs_normaliseWeights_sub_le_of_isMidpointSumClose_width_inv`.
- Section 3.1 and Section 3.2 (Structured adaptive approach, lines 536–547, 749–754):
  `ShouldSubdivide`, `shouldSubdivide_comm`, `not_shouldSubdivide_self`,
  `ShouldSubdivide.mono_left`, `shouldSubdivide_add_right`, `ShouldTerminate`,
  `not_shouldTerminate_zero_threshold`, `not_shouldTerminate_of_no_redundancy`,
  `shouldTerminate_one_iff`, `shouldTerminate_one_iff_of_le`, `ShouldTerminate.mono_left`,
  `adaptiveSubintervalWidth`, `adaptiveSubintervalWidth_succ`, `adaptiveSubintervalWidth_pos`,
  `adaptiveSubinterval_width_eq`.
- End-to-end WSM guarantees linking Sections 1.3 and 3:
  `isLinearWeaklyEfficient_of_mem_uniformWeightGrid`,
  `isLinearEfficient_of_mem_intSimplexGrid_pos`,
  `ae_mem_posStdSimplexSet_dirichletMeasure`, `ae_dirichletMeasure_isLinearEfficient`,
  `isLinearWeaklyEfficient_slhs_even_pair`, `isLinearEfficient_slhs_even_interior_pair`,
  `isLinearEfficient_slhs_odd_middle`, `isLinearWeaklyEfficient_slhs_multi`,
  `isLinearEfficient_slhs_multi_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03931

open MeasureTheory

/-! ### Coordinate weight normalisation and Latin hypercube sampling counts -/

/-- Coordinate weight normalisation `i ↦ w i / ∑ j, w j` scaling a real weight tuple `w : Fin p → ℝ`
so that its coordinates sum to `1` whenever `∑ j, w j ≠ 0`. -/
noncomputable def normaliseWeights {p : ℕ} (w : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ w i / ∑ j, w j

/-- Definitional unfolding of `normaliseWeights`. -/
theorem normaliseWeights_def {p : ℕ} (w : Fin p → ℝ) :
    normaliseWeights w = fun i ↦ w i / ∑ j, w j := by
  rfl

/-- Coordinatewise evaluation of `normaliseWeights w` at criterion `i : Fin p`. -/
@[simp, grind =]
theorem normaliseWeights_apply {p : ℕ} (w : Fin p → ℝ) (i : Fin p) :
    normaliseWeights w i = w i / ∑ j, w j := by
  rfl

/-- Coordinatewise bridge identifying `normaliseWeights w i` with
`TauCeti.Probability.dirichletNormalize w i`. -/
theorem normaliseWeights_eq_dirichletNormalize {p : ℕ} (w : Fin p → ℝ) (i : Fin p) :
    normaliseWeights w i = TauCeti.Probability.dirichletNormalize w i := by
  rw [normaliseWeights_apply, TauCeti.Probability.dirichletNormalize_apply]

/-- Scaling every coordinate of `w` by a nonzero constant `c ≠ 0` leaves `normaliseWeights`
unchanged. -/
theorem normaliseWeights_const_mul {p : ℕ} {c : ℝ} (hc : c ≠ 0) (w : Fin p → ℝ) :
    normaliseWeights (fun i ↦ c * w i) = normaliseWeights w := by
  ext i
  simp only [normaliseWeights_eq_dirichletNormalize,
    TauCeti.Probability.dirichletNormalize_const_mul hc]

/-- Whenever the coordinate sum `∑ j, w j` is nonzero, the normalised weights sum to `1`. -/
theorem sum_normaliseWeights {p : ℕ} {w : Fin p → ℝ} (hw : ∑ j, w j ≠ 0) :
    ∑ i, normaliseWeights w i = 1 := by
  simp_rw [normaliseWeights_eq_dirichletNormalize]
  exact TauCeti.Probability.sum_dirichletNormalize hw

/-- Normalising a nonnegative weight vector with strictly positive coordinate sum yields a valid
standard-simplex weight vector in `Multiobjective.stdSimplexSet p`. -/
theorem normaliseWeights_mem_stdSimplexSet {p : ℕ} {w : Fin p → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ j, w j) :
    normaliseWeights w ∈ Multiobjective.stdSimplexSet p := by
  rw [Multiobjective.mem_stdSimplexSet_iff]
  refine ⟨fun i ↦ ?_, sum_normaliseWeights hw_pos.ne'⟩
  rw [normaliseWeights_apply]
  exact div_nonneg (hw_nn i) hw_pos.le

/-- Normalising a strictly positive weight vector for `0 < p` yields an interior simplex weight
vector in `posStdSimplexSet p`. -/
theorem normaliseWeights_mem_posStdSimplexSet {p : ℕ} (hp : 0 < p) {w : Fin p → ℝ}
    (hw_pos : ∀ i, 0 < w i) :
    normaliseWeights w ∈ posStdSimplexSet p := by
  have hsum : 0 < ∑ j, w j := Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  rw [mem_posStdSimplexSet_iff]
  refine ⟨normaliseWeights_mem_stdSimplexSet (fun i ↦ (hw_pos i).le) hsum, fun i ↦ ?_⟩
  rw [normaliseWeights_apply]
  exact div_pos (hw_pos i) hsum

/-- Bi-objective pair normalisation `(a, b) ↦ (a / (a + b), b / (a + b))`. -/
noncomputable def normalisePair (a b : ℝ) : Fin 2 → ℝ :=
  ![a / (a + b), b / (a + b)]

/-- Definitional unfolding of `normalisePair`. -/
theorem normalisePair_def (a b : ℝ) :
    normalisePair a b = ![a / (a + b), b / (a + b)] := by
  rfl

/-- `normalisePair a b` coincides with `normaliseWeights ![a, b]`. -/
theorem normalisePair_eq_normaliseWeights (a b : ℝ) :
    normalisePair a b = normaliseWeights ![a, b] := by
  ext i
  fin_cases i <;> simp [normalisePair_def, normaliseWeights_apply, Fin.sum_univ_two]

/-- First coordinate of `normalisePair a b`. -/
@[simp, grind =]
theorem normalisePair_zero (a b : ℝ) :
    normalisePair a b 0 = a / (a + b) := by
  rfl

/-- Second coordinate of `normalisePair a b`. -/
@[simp, grind =]
theorem normalisePair_one (a b : ℝ) :
    normalisePair a b 1 = b / (a + b) := by
  rfl

/-- If `a + b ≠ 0`, the coordinates of `normalisePair a b` sum to `1`. -/
theorem sum_normalisePair {a b : ℝ} (hab : a + b ≠ 0) :
    ∑ i, normalisePair a b i = 1 := by
  rw [normalisePair_eq_normaliseWeights]
  apply sum_normaliseWeights
  simpa [Fin.sum_univ_two] using hab

/-- For nonnegative `a, b` with `0 < a + b`, `normalisePair a b` belongs to
`Multiobjective.stdSimplexSet 2`. -/
theorem normalisePair_mem_stdSimplexSet {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    normalisePair a b ∈ Multiobjective.stdSimplexSet 2 := by
  rw [normalisePair_eq_normaliseWeights]
  refine normaliseWeights_mem_stdSimplexSet (fun i ↦ ?_) (by simpa [Fin.sum_univ_two] using hab)
  fin_cases i <;> assumption

/-- For strictly positive `a, b`, `normalisePair a b` belongs to `posStdSimplexSet 2`. -/
theorem normalisePair_mem_posStdSimplexSet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    normalisePair a b ∈ posStdSimplexSet 2 := by
  rw [normalisePair_eq_normaliseWeights]
  refine normaliseWeights_mem_posStdSimplexSet (by decide) fun i ↦ ?_
  fin_cases i <;> assumption

/-- Number of scalar weight samples drawn per shuffle in the bi-objective LHS procedure at depth
`d`: equals `d` when `d` is even, and `d + 1` when `d` is odd (by sampling twice from the middle
subinterval). -/
def lhsSamplesPerShuffle (d : ℕ) : ℕ :=
  if Even d then d else d + 1

/-- Definitional unfolding of `lhsSamplesPerShuffle`. -/
theorem lhsSamplesPerShuffle_def (d : ℕ) :
    lhsSamplesPerShuffle d = if Even d then d else d + 1 := by
  rfl

/-- For even depth `d`, each LHS shuffle draws `d` samples. -/
theorem lhsSamplesPerShuffle_of_even {d : ℕ} (hd : Even d) :
    lhsSamplesPerShuffle d = d := by
  rw [lhsSamplesPerShuffle_def, ite_eq_left hd]

/-- For odd depth `d`, each LHS shuffle draws `d + 1` samples. -/
theorem lhsSamplesPerShuffle_of_odd {d : ℕ} (hd : Odd d) :
    lhsSamplesPerShuffle d = d + 1 := by
  rw [lhsSamplesPerShuffle_def, ite_eq_right (Nat.not_even_iff_odd.mpr hd)]

/-- `lhsSamplesPerShuffle d` is always an even natural number, guaranteeing exact adjacent pairing
without leftover samples. -/
theorem even_lhsSamplesPerShuffle (d : ℕ) : Even (lhsSamplesPerShuffle d) := by
  rw [lhsSamplesPerShuffle_def]
  split_ifs with hd
  · exact hd
  · exact (Nat.not_even_iff_odd.mp hd).add_odd odd_one

/-- Total number of scalar LHS samples across `s` shuffles at depth `d`. -/
def lhsTotalSampleCount (d s : ℕ) : ℕ :=
  s * lhsSamplesPerShuffle d

/-- Definitional unfolding of `lhsTotalSampleCount`. -/
theorem lhsTotalSampleCount_def (d s : ℕ) :
    lhsTotalSampleCount d s = s * lhsSamplesPerShuffle d := by
  rfl

/-- Evaluation of `lhsTotalSampleCount d s`. -/
@[simp, grind =]
theorem lhsTotalSampleCount_apply (d s : ℕ) :
    lhsTotalSampleCount d s = s * lhsSamplesPerShuffle d := by
  rfl

/-- Number of bi-objective weight pairs formed across `s` LHS shuffles at depth `d`. -/
def lhsPairCount (d s : ℕ) : ℕ :=
  s * lhsSamplesPerShuffle d / 2

/-- Definitional unfolding of `lhsPairCount`. -/
theorem lhsPairCount_def (d s : ℕ) :
    lhsPairCount d s = s * lhsSamplesPerShuffle d / 2 := by
  rfl

/-- Pairing adjacent weights across `s` LHS shuffles partitions all `s * lhsSamplesPerShuffle d`
drawn scalar weights into `lhsPairCount d s` pairs with zero remainder. -/
theorem two_mul_lhsPairCount (d s : ℕ) :
    2 * lhsPairCount d s = s * lhsSamplesPerShuffle d := by
  rw [lhsPairCount_def]
  obtain ⟨m, hm⟩ := even_lhsSamplesPerShuffle d
  rw [hm, ← two_mul, mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- For even depth `d`, `s` LHS shuffles generate `s * d / 2` weight pairs. -/
theorem lhsPairCount_of_even {d : ℕ} (hd : Even d) (s : ℕ) :
    lhsPairCount d s = s * d / 2 := by
  rw [lhsPairCount_def, lhsSamplesPerShuffle_of_even hd]

/-- For odd depth `d`, `s` LHS shuffles generate `s * (d + 1) / 2` weight pairs. -/
theorem lhsPairCount_of_odd {d : ℕ} (hd : Odd d) (s : ℕ) :
    lhsPairCount d s = s * (d + 1) / 2 := by
  rw [lhsPairCount_def, lhsSamplesPerShuffle_of_odd hd]

/-- Any two samples `a ∈ uniformSubinterval d j₁` and `b ∈ uniformSubinterval d j₂` drawn from
distinct uniform subintervals `j₁ < j₂` at positive depth `d` satisfy `1 / d ≤ a + b`. -/
theorem inv_le_add_of_mem_uniformSubinterval_lt {d j₁ j₂ : ℕ} (hd : 0 < d) (hj : j₁ < j₂)
    {a b : ℝ} (ha : a ∈ uniformSubinterval d j₁) (hb : b ∈ uniformSubinterval d j₂) :
    1 / (d : ℝ) ≤ a + b := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_uniformSubinterval_iff] at ha hb
  have ha_nn : 0 ≤ a := (div_nonneg (Nat.cast_nonneg j₁) hd_pos.le).trans ha.1
  have hj₂ : (1 : ℝ) ≤ j₂ := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hj)
  have hb_lo : 1 / (d : ℝ) ≤ b := (div_le_div_of_nonneg_right hj₂ hd_pos.le).trans hb.1
  linarith

/-- Any two samples drawn from distinct uniform subintervals `j₁ < j₂` at positive depth `d` have
strictly positive sum `0 < a + b`. -/
theorem add_pos_of_mem_uniformSubinterval_lt {d j₁ j₂ : ℕ} (hd : 0 < d) (hj : j₁ < j₂)
    {a b : ℝ} (ha : a ∈ uniformSubinterval d j₁) (hb : b ∈ uniformSubinterval d j₂) :
    0 < a + b :=
  (div_pos one_pos (Nat.cast_pos.mpr hd)).trans_le
    (inv_le_add_of_mem_uniformSubinterval_lt hd hj ha hb)

/-- Any two samples drawn from distinct uniform subintervals `j₁ < j₂` at positive depth `d`
normalise to a valid standard-simplex weight pair in `Multiobjective.stdSimplexSet 2`. -/
theorem normalisePair_mem_stdSimplexSet_of_mem_uniformSubinterval_lt {d j₁ j₂ : ℕ}
    (hd : 0 < d) (hj : j₁ < j₂) {a b : ℝ}
    (ha : a ∈ uniformSubinterval d j₁) (hb : b ∈ uniformSubinterval d j₂) :
    normalisePair a b ∈ Multiobjective.stdSimplexSet 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ha0 : 0 ≤ a :=
    (div_nonneg (Nat.cast_nonneg j₁) hd_pos.le).trans (mem_uniformSubinterval_iff.mp ha).1
  have hb0 : 0 ≤ b :=
    (div_nonneg (Nat.cast_nonneg j₂) hd_pos.le).trans (mem_uniformSubinterval_iff.mp hb).1
  exact normalisePair_mem_stdSimplexSet ha0 hb0
    (add_pos_of_mem_uniformSubinterval_lt hd hj ha hb)

/-! ### Bi-objective SLHS pairing, post-normalisation invariance, and worked example -/

/-- Complementary SLHS interval-pairing relation `a₁ + b₂ = 1 ∧ a₂ + b₁ = 1` between two closed
intervals `[a₁, a₂]` and `[b₁, b₂]`. -/
def IsSLHSPaired (a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  a₁ + b₂ = 1 ∧ a₂ + b₁ = 1

/-- Definitional unfolding of `IsSLHSPaired`. -/
theorem isSLHSPaired_def (a₁ a₂ b₁ b₂ : ℝ) :
    IsSLHSPaired a₁ a₂ b₁ b₂ = (a₁ + b₂ = 1 ∧ a₂ + b₁ = 1) := by
  rfl

/-- Logical characterization of `IsSLHSPaired`. -/
@[simp, grind =]
theorem isSLHSPaired_iff {a₁ a₂ b₁ b₂ : ℝ} :
    IsSLHSPaired a₁ a₂ b₁ b₂ ↔ a₁ + b₂ = 1 ∧ a₂ + b₁ = 1 :=
  Iff.rfl

/-- Symmetry of the SLHS interval-pairing relation under swapping `[a₁, a₂]` and `[b₁, b₂]`. -/
theorem IsSLHSPaired.symm {a₁ a₂ b₁ b₂ : ℝ} (h : IsSLHSPaired a₁ a₂ b₁ b₂) :
    IsSLHSPaired b₁ b₂ a₁ a₂ := by
  rw [isSLHSPaired_iff] at h ⊢
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Any two SLHS-paired intervals `[a₁, a₂]` and `[b₁, b₂]` have identical width
`b₂ - b₁ = a₂ - a₁`. -/
theorem IsSLHSPaired.width_eq {a₁ a₂ b₁ b₂ : ℝ} (h : IsSLHSPaired a₁ a₂ b₁ b₂) :
    b₂ - b₁ = a₂ - a₁ := by
  rw [isSLHSPaired_iff] at h
  linarith

/-- In the uniform depth-`d` partition of `[0, 1]`, the `k`-th subinterval `[k / d, (k + 1) / d]`
and the `(d - 1 - k)`-th subinterval `[(d - 1 - k) / d, (d - k) / d]` (`k < d`) satisfy
`IsSLHSPaired`. -/
theorem isSLHSPaired_uniformSubinterval {d k : ℕ} (hd : 0 < d) (hk : k < d) :
    IsSLHSPaired ((k : ℝ) / d) (((k + 1 : ℕ) : ℝ) / d)
      (((d - 1 - k : ℕ) : ℝ) / d) (((d - k : ℕ) : ℝ) / d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [isSLHSPaired_iff]
  have h1 : k + (d - k) = d := by omega
  have h2 : (k + 1) + (d - 1 - k) = d := by omega
  constructor
  · rw [← add_div, ← Nat.cast_add, h1, div_self hd_ne]
  · rw [← add_div, ← Nat.cast_add, h2, div_self hd_ne]

/-- Under strict subinterval ordering `0 ≤ a₁ < a₂ < b₁`, any `a ∈ [a₁, a₂]` and `b ∈ [b₁, b₂]`
satisfy `0 < a + b`. -/
theorem add_pos_of_ordered_subintervals {a₁ a₂ b₁ b₂ a b : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (hab : a₂ < b₁)
    (ha : a ∈ Set.Icc a₁ a₂) (hb : b ∈ Set.Icc b₁ b₂) :
    0 < a + b := by
  rw [Set.mem_Icc] at ha hb
  linarith

/-- Post-normalisation subinterval invariance for strictly ordered SLHS subintervals `[a₁, a₂]` and
`[b₁, b₂]` of `[0, 1]`: if `0 ≤ a₁ < a₂ < b₁ < b₂ ≤ 1` with `a₁ + b₂ = 1` and `a₂ + b₁ = 1`, then
any `a ∈ [a₁, a₂]` and `b ∈ [b₁, b₂]` satisfy `a / (a + b) ∈ [a₁, a₂]` and
`b / (a + b) ∈ [b₁, b₂]`. -/
theorem post_normalise_mem_Icc {a₁ a₂ b₁ b₂ a b : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (hab : a₂ < b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ ≤ 1)
    (hsum₁ : a₁ + b₂ = 1) (hsum₂ : a₂ + b₁ = 1)
    (ha : a ∈ Set.Icc a₁ a₂) (hb : b ∈ Set.Icc b₁ b₂) :
    a / (a + b) ∈ Set.Icc a₁ a₂ ∧ b / (a + b) ∈ Set.Icc b₁ b₂ := by
  obtain ⟨ha_lo, ha_hi⟩ := Set.mem_Icc.mp ha
  obtain ⟨hb_lo, hb_hi⟩ := Set.mem_Icc.mp hb
  have ha0 : 0 ≤ a := ha₁.trans ha_lo
  have hb₁_pos : 0 < b₁ := ha₁.trans_lt (ha₁₂.trans hab)
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans hb₁₂
  have hb_le_one : b ≤ 1 := hb_hi.trans hb₂
  have hpos : 0 < a + b := by linarith [hb_le_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hpos]
    rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
    · simpa using ha0
    · nlinarith
  · rw [div_le_iff₀ hpos]
    have ha₂_pos : 0 < a₂ := ha₁.trans_lt ha₁₂
    nlinarith [ha₂_pos]
  · rw [le_div_iff₀ hpos]
    nlinarith [hb₁_pos]
  · rw [div_le_iff₀ hpos]
    nlinarith [hb₂_pos, hb₂]

/-- Generalized post-normalisation subinterval invariance: for any nonnegative left endpoints
`0 ≤ a₁`, `0 ≤ b₁`, complementary endpoints `IsSLHSPaired a₁ a₂ b₁ b₂`, and samples
`a ∈ [a₁, a₂]`, `b ∈ [b₁, b₂]` with `0 < a + b`, the normalised coordinates `a / (a + b)` and
`b / (a + b)` remain in `[a₁, a₂]` and `[b₁, b₂]`, respectively, and `normalisePair a b` belongs
to `Multiobjective.stdSimplexSet 2`. -/
theorem post_normalise_mem_Icc_of_pos_add {a₁ a₂ b₁ b₂ a b : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hpair : IsSLHSPaired a₁ a₂ b₁ b₂)
    (ha : a ∈ Set.Icc a₁ a₂) (hb : b ∈ Set.Icc b₁ b₂) (hpos : 0 < a + b) :
    (a / (a + b) ∈ Set.Icc a₁ a₂ ∧ b / (a + b) ∈ Set.Icc b₁ b₂) ∧
      normalisePair a b ∈ Multiobjective.stdSimplexSet 2 := by
  rw [isSLHSPaired_iff] at hpair
  obtain ⟨hsum₁, hsum₂⟩ := hpair
  obtain ⟨ha_lo, ha_hi⟩ := Set.mem_Icc.mp ha
  obtain ⟨hb_lo, hb_hi⟩ := Set.mem_Icc.mp hb
  have ha0 : 0 ≤ a := ha₁.trans ha_lo
  have hb0 : 0 ≤ b := hb₁.trans hb_lo
  have hb₂_nn : 0 ≤ b₂ := hb₁.trans (hb_lo.trans hb_hi)
  have ha₂_nn : 0 ≤ a₂ := ha₁.trans (ha_lo.trans ha_hi)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, normalisePair_mem_stdSimplexSet ha0 hb0 hpos⟩
  · rw [le_div_iff₀ hpos]
    nlinarith [hb₂_nn]
  · rw [div_le_iff₀ hpos]
    nlinarith [ha₂_nn]
  · rw [le_div_iff₀ hpos]
    nlinarith [ha₂_nn]
  · rw [div_le_iff₀ hpos]
    nlinarith [hb₂_nn]

/-- Even-depth SLHS post-normalisation invariance (covering all `k < d / 2`, including the adjacent
middle subinterval pair at `k = d / 2 - 1` where the inner endpoints coincide at `1 / 2`): for any
even `d > 0`, `k < d / 2`, `a ∈ uniformSubinterval d k`, and
`b ∈ uniformSubinterval d (d - 1 - k)`, one has `1 / 2 ≤ a + b`, `0 < a + b`, both normalised
coordinates remain in their paired uniform subintervals, and `normalisePair a b` lies in
`Multiobjective.stdSimplexSet 2`. -/
theorem slhs_even_pair_mem_uniformSubinterval {d k : ℕ} (heven : Even d) (hd : 0 < d)
    (hk : k < d / 2) {a b : ℝ} (ha : a ∈ uniformSubinterval d k)
    (hb : b ∈ uniformSubinterval d (d - 1 - k)) :
    (1 : ℝ) / 2 ≤ a + b ∧
      0 < a + b ∧
      a / (a + b) ∈ uniformSubinterval d k ∧
      b / (a + b) ∈ uniformSubinterval d (d - 1 - k) ∧
      normalisePair a b ∈ Multiobjective.stdSimplexSet 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm_pos : 0 < m := by omega
  have hk_lt_m : k < m := by omega
  have hd_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have ha_mem := mem_uniformSubinterval_iff.mp ha
  have hb_mem := mem_uniformSubinterval_iff.mp hb
  have hsum_idx : m ≤ k + (m + m - 1 - k) := by omega
  have hsum_lo : (1 : ℝ) / 2 ≤ a + b := by
    have hlo : (((k + (m + m - 1 - k) : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) ≤ a + b := by
      rw [Nat.cast_add, add_div]
      linarith [ha_mem.1, hb_mem.1]
    refine le_trans ?_ hlo
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd_pos]
    have hcast : ((m + m : ℕ) : ℝ) ≤ ((k + (m + m - 1 - k) : ℕ) : ℝ) * 2 := by
      exact_mod_cast (by omega : m + m ≤ (k + (m + m - 1 - k)) * 2)
    linarith
  have hpos : 0 < a + b := by linarith
  have hpair : IsSLHSPaired ((k : ℝ) / ((m + m : ℕ) : ℝ))
      (((k + 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      (((m + m - 1 - k : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      (((m + m - k : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) :=
    isSLHSPaired_uniformSubinterval hd (by omega)
  have hsub_succ : m + m - 1 - k + 1 = m + m - k := by omega
  have hb_Icc : b ∈ Set.Icc (((m + m - 1 - k : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      (((m + m - k : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) := by
    rw [← hsub_succ, Set.mem_Icc]
    exact hb_mem
  have ha_Icc : a ∈ Set.Icc ((k : ℝ) / ((m + m : ℕ) : ℝ))
      (((k + 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) :=
    Set.mem_Icc.mpr ha_mem
  have ha₁ : 0 ≤ (k : ℝ) / ((m + m : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hd_pos.le
  have hb₁ : 0 ≤ ((m + m - 1 - k : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hd_pos.le
  obtain ⟨⟨ha_norm, hb_norm⟩, hsimp⟩ :=
    post_normalise_mem_Icc_of_pos_add ha₁ hb₁ hpair ha_Icc hb_Icc hpos
  refine ⟨hsum_lo, hpos, mem_uniformSubinterval_iff.mpr (Set.mem_Icc.mp ha_norm), ?_, hsimp⟩
  rw [mem_uniformSubinterval_iff, hsub_succ]
  exact Set.mem_Icc.mp hb_norm

/-- Odd-depth SLHS middle-subinterval post-normalisation invariance: for any odd depth `d ≥ 3` and
any two samples `a, b ∈ uniformSubinterval d (d / 2)` drawn from the self-paired middle subinterval
`[(d - 1) / (2 d), (d + 1) / (2 d)]`, one has `0 < a + b`, both normalised coordinates remain in
`uniformSubinterval d (d / 2)`, and `normalisePair a b` lies in the interior simplex
`posStdSimplexSet 2`. -/
theorem slhs_odd_middle_mem_uniformSubinterval {d : ℕ} (hodd : Odd d) (hd : 3 ≤ d)
    {a b : ℝ} (ha : a ∈ uniformSubinterval d (d / 2))
    (hb : b ∈ uniformSubinterval d (d / 2)) :
    0 < a + b ∧
      a / (a + b) ∈ uniformSubinterval d (d / 2) ∧
      b / (a + b) ∈ uniformSubinterval d (d / 2) ∧
      normalisePair a b ∈ posStdSimplexSet 2 := by
  obtain ⟨m, rfl⟩ := hodd
  have hm_pos : 1 ≤ m := by omega
  have hd_pos_nat : 0 < 2 * m + 1 := by omega
  have hd_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at ha hb ⊢
  have ha_mem := mem_uniformSubinterval_iff.mp ha
  have hb_mem := mem_uniformSubinterval_iff.mp hb
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have ha_pos : 0 < a := (div_pos hm_real_pos hd_pos).trans_le ha_mem.1
  have hb_pos : 0 < b := (div_pos hm_real_pos hd_pos).trans_le hb_mem.1
  have hpos : 0 < a + b := add_pos ha_pos hb_pos
  have hpair_raw := isSLHSPaired_uniformSubinterval hd_pos_nat (show m < 2 * m + 1 by omega)
  have hidx1 : 2 * m + 1 - 1 - m = m := by omega
  have hidx2 : 2 * m + 1 - m = m + 1 := by omega
  rw [hidx1, hidx2] at hpair_raw
  have ha_Icc : a ∈ Set.Icc ((m : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
      (((m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) :=
    Set.mem_Icc.mpr ha_mem
  have hb_Icc : b ∈ Set.Icc ((m : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
      (((m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) :=
    Set.mem_Icc.mpr hb_mem
  have hm_div_nn : 0 ≤ (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := (div_pos hm_real_pos hd_pos).le
  obtain ⟨⟨ha_norm, hb_norm⟩, -⟩ :=
    post_normalise_mem_Icc_of_pos_add hm_div_nn hm_div_nn hpair_raw ha_Icc hb_Icc hpos
  exact ⟨hpos, mem_uniformSubinterval_iff.mpr (Set.mem_Icc.mp ha_norm),
    mem_uniformSubinterval_iff.mpr (Set.mem_Icc.mp hb_norm),
    normalisePair_mem_posStdSimplexSet ha_pos hb_pos⟩

/-- First worked bi-objective SLHS sample pair at `p = 2, d = 4`: `(0.06637717, 0.843031)` drawn
from `uniformSubinterval 4 0 = [0, 1 / 4]` and `uniformSubinterval 4 3 = [3 / 4, 1]`. -/
noncomputable def exampleOnePair1 : Fin 2 → ℝ :=
  normalisePair (6637717 / 10 ^ 8) (843031 / 10 ^ 6)

/-- Second worked bi-objective SLHS sample pair at `p = 2, d = 4`: `(0.3932133, 0.7270519)` drawn
from `uniformSubinterval 4 1 = [1 / 4, 1 / 2]` and `uniformSubinterval 4 2 = [1 / 2, 3 / 4]`. -/
noncomputable def exampleOnePair2 : Fin 2 → ℝ :=
  normalisePair (3932133 / 10 ^ 7) (7270519 / 10 ^ 7)

/-- Complete verification of the first worked SLHS pair at `p = 2, d = 4`: pre- and
post-normalisation subinterval membership, interior simplex membership, and 3-decimal-place
rounding to `(0.073, 0.927)` within `5 * 10⁻⁴`. -/
theorem exampleOnePair1_properties :
    ((6637717 : ℝ) / 10 ^ 8) ∈ uniformSubinterval 4 0 ∧
      ((843031 : ℝ) / 10 ^ 6) ∈ uniformSubinterval 4 3 ∧
      exampleOnePair1 0 ∈ uniformSubinterval 4 0 ∧
      exampleOnePair1 1 ∈ uniformSubinterval 4 3 ∧
      exampleOnePair1 ∈ posStdSimplexSet 2 ∧
      |exampleOnePair1 0 - 73 / 10 ^ 3| < 5 / 10 ^ 4 ∧
      |exampleOnePair1 1 - 927 / 10 ^ 3| < 5 / 10 ^ 4 := by
  have ha : ((6637717 : ℝ) / 10 ^ 8) ∈ uniformSubinterval 4 0 := by
    rw [mem_uniformSubinterval_iff]
    norm_num
  have hb : ((843031 : ℝ) / 10 ^ 6) ∈ uniformSubinterval 4 3 := by
    rw [mem_uniformSubinterval_iff]
    norm_num
  have hslhs := slhs_even_pair_mem_uniformSubinterval (d := 4) (k := 0)
    (by decide) (by decide) (by decide) ha hb
  refine ⟨ha, hb, hslhs.2.2.1, hslhs.2.2.2.1, ?_, ?_, ?_⟩
  · exact normalisePair_mem_posStdSimplexSet (by norm_num) (by norm_num)
  · rw [exampleOnePair1, normalisePair_zero, abs_lt]
    norm_num
  · rw [exampleOnePair1, normalisePair_one, abs_lt]
    norm_num

/-- Complete verification of the second worked SLHS pair at `p = 2, d = 4`: pre- and
post-normalisation subinterval membership across the adjacent middle intervals `[1 / 4, 1 / 2]` and
`[1 / 2, 3 / 4]`, interior simplex membership, and 4-decimal-place rounding to `(0.3510, 0.6490)`
within `5 * 10⁻⁵`. -/
theorem exampleOnePair2_properties :
    ((3932133 : ℝ) / 10 ^ 7) ∈ uniformSubinterval 4 1 ∧
      ((7270519 : ℝ) / 10 ^ 7) ∈ uniformSubinterval 4 2 ∧
      exampleOnePair2 0 ∈ uniformSubinterval 4 1 ∧
      exampleOnePair2 1 ∈ uniformSubinterval 4 2 ∧
      exampleOnePair2 ∈ posStdSimplexSet 2 ∧
      |exampleOnePair2 0 - 3510 / 10 ^ 4| < 5 / 10 ^ 5 ∧
      |exampleOnePair2 1 - 6490 / 10 ^ 4| < 5 / 10 ^ 5 := by
  have ha : ((3932133 : ℝ) / 10 ^ 7) ∈ uniformSubinterval 4 1 := by
    rw [mem_uniformSubinterval_iff]
    norm_num
  have hb : ((7270519 : ℝ) / 10 ^ 7) ∈ uniformSubinterval 4 2 := by
    rw [mem_uniformSubinterval_iff]
    norm_num
  have hslhs := slhs_even_pair_mem_uniformSubinterval (d := 4) (k := 1)
    (by decide) (by decide) (by decide) ha hb
  refine ⟨ha, hb, hslhs.2.2.1, hslhs.2.2.2.1, ?_, ?_, ?_⟩
  · exact normalisePair_mem_posStdSimplexSet (by norm_num) (by norm_num)
  · rw [exampleOnePair2, normalisePair_zero, abs_lt]
    norm_num
  · rw [exampleOnePair2, normalisePair_one, abs_lt]
    norm_num

/-- The two normalised weight pairs produced in the `p = 2, d = 4` worked SLHS example are
distinct. -/
theorem exampleOnePair1_ne_exampleOnePair2 :
    exampleOnePair1 ≠ exampleOnePair2 := by
  intro h
  have h0 : exampleOnePair1 0 = exampleOnePair2 0 := congrFun h 0
  rw [exampleOnePair1, exampleOnePair2, normalisePair_zero, normalisePair_zero] at h0
  norm_num at h0

/-! ### Higher-dimensional SLHS (`p ≥ 3`), non-invariance contrast, and sum/drift bounds -/

/-- Midpoint `(a + b) / 2` of a closed interval `[a, b]`. -/
noncomputable def intervalMidpoint (a b : ℝ) : ℝ :=
  (a + b) / 2

/-- Definitional unfolding of `intervalMidpoint`. -/
theorem intervalMidpoint_def (a b : ℝ) :
    intervalMidpoint a b = (a + b) / 2 := by
  rfl

/-- Evaluation formula for `intervalMidpoint a b`. -/
@[simp, grind =]
theorem intervalMidpoint_apply (a b : ℝ) :
    intervalMidpoint a b = (a + b) / 2 := by
  rfl

/-- Whenever `a ≤ b`, `intervalMidpoint a b` lies in `Set.Icc a b`. -/
theorem intervalMidpoint_mem_Icc {a b : ℝ} (hab : a ≤ b) :
    intervalMidpoint a b ∈ Set.Icc a b := by
  rw [Set.mem_Icc, intervalMidpoint_apply]
  exact ⟨by linarith, by linarith⟩

/-- Every point `x ∈ [a, b]` deviates from `intervalMidpoint a b` by at most the half-width
`(b - a) / 2`. -/
theorem abs_sub_intervalMidpoint_le {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x - intervalMidpoint a b| ≤ (b - a) / 2 := by
  obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hx
  rw [intervalMidpoint_apply, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- At positive depth `d`, the midpoint of `uniformSubinterval d k` equals `(2 * k + 1) / (2 * d)`.
-/
theorem intervalMidpoint_uniformSubinterval {d : ℕ} (hd : 0 < d) (k : ℕ) :
    intervalMidpoint ((k : ℝ) / d) (((k + 1 : ℕ) : ℝ) / d) =
      (2 * (k : ℝ) + 1) / (2 * (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [intervalMidpoint_apply]
  push_cast
  field_simp
  ring

/-- Midpoint-sum closeness condition `1 - δ ≤ ∑ k, intervalMidpoint (a k) (b k) ≤ 1 + δ` governing
the selection of `p` subintervals `[a_k, b_k]` in `p`-objective SLHS. -/
def IsMidpointSumClose {p : ℕ} (a b : Fin p → ℝ) (δ : ℝ) : Prop :=
  1 - δ ≤ ∑ k, intervalMidpoint (a k) (b k) ∧
    ∑ k, intervalMidpoint (a k) (b k) ≤ 1 + δ

/-- Definitional unfolding of `IsMidpointSumClose`. -/
theorem isMidpointSumClose_def {p : ℕ} (a b : Fin p → ℝ) (δ : ℝ) :
    IsMidpointSumClose a b δ =
      (1 - δ ≤ ∑ k, intervalMidpoint (a k) (b k) ∧
        ∑ k, intervalMidpoint (a k) (b k) ≤ 1 + δ) := by
  rfl

/-- Logical characterization of `IsMidpointSumClose`. -/
@[simp, grind =]
theorem isMidpointSumClose_iff {p : ℕ} {a b : Fin p → ℝ} {δ : ℝ} :
    IsMidpointSumClose a b δ ↔
      1 - δ ≤ ∑ k, intervalMidpoint (a k) (b k) ∧
        ∑ k, intervalMidpoint (a k) (b k) ≤ 1 + δ :=
  Iff.rfl

/-- Equivalent absolute-value characterization `|(∑ k, m_k) - 1| ≤ δ` of `IsMidpointSumClose`. -/
theorem isMidpointSumClose_iff_abs_le {p : ℕ} {a b : Fin p → ℝ} {δ : ℝ} :
    IsMidpointSumClose a b δ ↔ |(∑ k, intervalMidpoint (a k) (b k)) - 1| ≤ δ := by
  rw [isMidpointSumClose_iff, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Contrast with `p = 2` at `p = 3` (`d = 4`, `δ = 1 / 8`): there exist `3` uniform subintervals
(`idx = ![0, 1, 1]`) satisfying `IsMidpointSumClose` with `δ = 1 / 8` and samples
`w = ![1 / 4, 1 / 4, 1 / 4]` drawn from those subintervals whose normalised first coordinate
`normaliseWeights w 0 = 1 / 3` escapes `uniformSubinterval 4 0 = [0, 1 / 4]`. -/
theorem exists_slhs_three_not_mem_uniformSubinterval :
    ∃ (idx : Fin 3 → ℕ) (w : Fin 3 → ℝ),
      (∀ k, idx k < 4) ∧
      IsMidpointSumClose (fun k ↦ (idx k : ℝ) / 4) (fun k ↦ ((idx k + 1 : ℕ) : ℝ) / 4) (1 / 8) ∧
      (∀ k, w k ∈ uniformSubinterval 4 (idx k)) ∧
      normaliseWeights w ∈ Multiobjective.stdSimplexSet 3 ∧
      normaliseWeights w 0 ∉ uniformSubinterval 4 (idx 0) := by
  refine ⟨![0, 1, 1], ![1 / 4, 1 / 4, 1 / 4], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · rw [isMidpointSumClose_iff, Fin.sum_univ_three]
    norm_num [intervalMidpoint_apply]
  · intro k
    fin_cases k <;> { rw [mem_uniformSubinterval_iff]; norm_num }
  · refine normaliseWeights_mem_stdSimplexSet (fun i ↦ by fin_cases i <;> norm_num) ?_
    rw [Fin.sum_univ_three]
    norm_num
  · rw [mem_uniformSubinterval_iff, normaliseWeights_apply, Fin.sum_univ_three]
    norm_num

/-- Sharp contrast with `p = 2` even when `δ = 0` (`p = 4`, `d = 4`, exact midpoint sum `= 1`):
there exist `4` uniform subintervals (`idx = ![0, 0, 1, 1]`) whose midpoints sum to `1` (`δ = 0`)
and samples `w = ![1 / 4, 0, 1 / 4, 1 / 4]` drawn from those subintervals such that
`normaliseWeights w 0 = 1 / 3 ∉ uniformSubinterval 4 0 = [0, 1 / 4]`. -/
theorem exists_slhs_four_zero_delta_not_mem_uniformSubinterval :
    ∃ (idx : Fin 4 → ℕ) (w : Fin 4 → ℝ),
      (∀ k, idx k < 4) ∧
      IsMidpointSumClose (fun k ↦ (idx k : ℝ) / 4) (fun k ↦ ((idx k + 1 : ℕ) : ℝ) / 4) 0 ∧
      (∀ k, w k ∈ uniformSubinterval 4 (idx k)) ∧
      normaliseWeights w ∈ Multiobjective.stdSimplexSet 4 ∧
      normaliseWeights w 0 ∉ uniformSubinterval 4 (idx 0) := by
  refine ⟨![0, 0, 1, 1], ![1 / 4, 0, 1 / 4, 1 / 4], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · rw [isMidpointSumClose_iff, Fin.sum_univ_four]
    norm_num [intervalMidpoint_apply]
  · intro k
    fin_cases k <;> { rw [mem_uniformSubinterval_iff]; norm_num }
  · refine normaliseWeights_mem_stdSimplexSet (fun i ↦ by fin_cases i <;> norm_num) ?_
    rw [Fin.sum_univ_four]
    norm_num
  · rw [mem_uniformSubinterval_iff, normaliseWeights_apply, Fin.sum_univ_four]
    norm_num

/-- General pre-normalisation sum bounds for `p` subintervals `[a_k, b_k]` satisfying
`IsMidpointSumClose a b δ`: any tuple `w` with `w k ∈ [a_k, b_k]` satisfies
`1 - δ - ∑ k, (b k - a k) / 2 ≤ ∑ k, w k ≤ 1 + δ + ∑ k, (b k - a k) / 2`. -/
theorem sum_mem_Icc_of_isMidpointSumClose {p : ℕ} {a b w : Fin p → ℝ} {δ : ℝ}
    (hmid : IsMidpointSumClose a b δ) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) :
    1 - δ - ∑ k, (b k - a k) / 2 ≤ ∑ k, w k ∧
      ∑ k, w k ≤ 1 + δ + ∑ k, (b k - a k) / 2 := by
  obtain ⟨hmid_lo, hmid_hi⟩ := isMidpointSumClose_iff.mp hmid
  have hdev : ∀ k : Fin p, |w k - intervalMidpoint (a k) (b k)| ≤ (b k - a k) / 2 :=
    fun k ↦ abs_sub_intervalMidpoint_le (hw k)
  have hsum_abs :
      |∑ k, (w k - intervalMidpoint (a k) (b k))| ≤ ∑ k, (b k - a k) / 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hdev k)
  rw [Finset.sum_sub_distrib, abs_le] at hsum_abs
  exact ⟨by linarith [hsum_abs.1], by linarith [hsum_abs.2]⟩

/-- Equal-width `1 / d` pre-normalisation sum bounds: if `0 < d`, `IsMidpointSumClose a b δ`, every
selected subinterval has width `b k - a k = 1 / d`, and `w k ∈ [a_k, b_k]`, then
`1 - (δ + p / (2 * d)) ≤ ∑ k, w k ≤ 1 + (δ + p / (2 * d))`. -/
theorem sum_mem_Icc_of_isMidpointSumClose_width_inv {p d : ℕ} (hd : 0 < d)
    {a b w : Fin p → ℝ} {δ : ℝ} (hmid : IsMidpointSumClose a b δ)
    (hwidth : ∀ k, b k - a k = 1 / (d : ℝ)) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) :
    1 - (δ + (p : ℝ) / (2 * (d : ℝ))) ≤ ∑ k, w k ∧
      ∑ k, w k ≤ 1 + (δ + (p : ℝ) / (2 * (d : ℝ))) := by
  have hgen := sum_mem_Icc_of_isMidpointSumClose hmid hw
  have hhalf : (∑ k : Fin p, (b k - a k) / 2) = (p : ℝ) / (2 * (d : ℝ)) := by
    simp only [hwidth, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
  rw [hhalf] at hgen
  exact ⟨by linarith [hgen.1], by linarith [hgen.2]⟩

/-- Direct specialization of the pre-normalisation sum bounds to uniform depth-`d` subintervals
`uniformSubinterval d (idx k)`. -/
theorem sum_mem_Icc_of_mem_uniformSubinterval {p d : ℕ} (hd : 0 < d)
    {idx : Fin p → ℕ} {w : Fin p → ℝ} {δ : ℝ}
    (hmid : IsMidpointSumClose (fun k ↦ (idx k : ℝ) / d)
      (fun k ↦ ((idx k + 1 : ℕ) : ℝ) / d) δ)
    (hw : ∀ k, w k ∈ uniformSubinterval d (idx k)) :
    1 - (δ + (p : ℝ) / (2 * (d : ℝ))) ≤ ∑ k, w k ∧
      ∑ k, w k ≤ 1 + (δ + (p : ℝ) / (2 * (d : ℝ))) := by
  refine sum_mem_Icc_of_isMidpointSumClose_width_inv hd hmid
    (fun k ↦ uniformSubinterval_width hd (idx k))
    fun k ↦ Set.mem_Icc.mpr (mem_uniformSubinterval_iff.mp (hw k))

/-- Lower-bound sharpness: when `∑ k, intervalMidpoint (a k) (b k) = 1 - δ` and every subinterval
has width `1 / d` (`0 < d`), sampling the left endpoints `a` achieves the exact lower bound
`∑ k, a k = 1 - (δ + p / (2 * d))`. -/
theorem sum_eq_lower_bound_at_left_endpoints {p d : ℕ} (hd : 0 < d) {a b : Fin p → ℝ} {δ : ℝ}
    (hmid_eq : ∑ k, intervalMidpoint (a k) (b k) = 1 - δ)
    (hwidth : ∀ k, b k - a k = 1 / (d : ℝ)) :
    ∑ k, a k = 1 - (δ + (p : ℝ) / (2 * (d : ℝ))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hleft : ∀ k : Fin p, a k = intervalMidpoint (a k) (b k) - (1 / (d : ℝ)) / 2 := fun k ↦ by
    have hk := hwidth k
    rw [intervalMidpoint_apply]
    linarith
  calc
    ∑ k, a k = ∑ k, (intervalMidpoint (a k) (b k) - (1 / (d : ℝ)) / 2) :=
      Finset.sum_congr rfl fun k _ ↦ hleft k
    _ = (∑ k, intervalMidpoint (a k) (b k)) - ∑ _ : Fin p, (1 / (d : ℝ)) / 2 :=
      Finset.sum_sub_distrib _ _
    _ = 1 - (δ + (p : ℝ) / (2 * (d : ℝ))) := by
      rw [hmid_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

/-- Upper-bound sharpness: when `∑ k, intervalMidpoint (a k) (b k) = 1 + δ` and every subinterval
has width `1 / d` (`0 < d`), sampling the right endpoints `b` achieves the exact upper bound
`∑ k, b k = 1 + (δ + p / (2 * d))`. -/
theorem sum_eq_upper_bound_at_right_endpoints {p d : ℕ} (hd : 0 < d) {a b : Fin p → ℝ} {δ : ℝ}
    (hmid_eq : ∑ k, intervalMidpoint (a k) (b k) = 1 + δ)
    (hwidth : ∀ k, b k - a k = 1 / (d : ℝ)) :
    ∑ k, b k = 1 + (δ + (p : ℝ) / (2 * (d : ℝ))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hright : ∀ k : Fin p, b k = intervalMidpoint (a k) (b k) + (1 / (d : ℝ)) / 2 := fun k ↦ by
    have hk := hwidth k
    rw [intervalMidpoint_apply]
    linarith
  calc
    ∑ k, b k = ∑ k, (intervalMidpoint (a k) (b k) + (1 / (d : ℝ)) / 2) :=
      Finset.sum_congr rfl fun k _ ↦ hright k
    _ = (∑ k, intervalMidpoint (a k) (b k)) + ∑ _ : Fin p, (1 / (d : ℝ)) / 2 :=
      Finset.sum_add_distrib
    _ = 1 + (δ + (p : ℝ) / (2 * (d : ℝ))) := by
      rw [hmid_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

/-- Whenever `δ + p / (2 * d) < 1`, any `w` sampled from equal-width `1 / d` subintervals satisfying
`IsMidpointSumClose a b δ` has strictly positive coordinate sum `0 < ∑ k, w k`. -/
theorem sum_pos_of_isMidpointSumClose_width_inv {p d : ℕ} (hd : 0 < d)
    {a b w : Fin p → ℝ} {δ : ℝ} (hclose : δ + (p : ℝ) / (2 * (d : ℝ)) < 1)
    (hmid : IsMidpointSumClose a b δ) (hwidth : ∀ k, b k - a k = 1 / (d : ℝ))
    (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) :
    0 < ∑ k, w k := by
  have hlo := (sum_mem_Icc_of_isMidpointSumClose_width_inv hd hmid hwidth hw).1
  linarith

/-- Under `δ + p / (2 * d) < 1` and nonnegative left endpoints `0 ≤ a k`, normalising any `w`
sampled from `[a_k, b_k]` yields a valid standard-simplex weight vector in
`Multiobjective.stdSimplexSet p`. -/
theorem normaliseWeights_mem_stdSimplexSet_of_isMidpointSumClose_width_inv
    {p d : ℕ} (hd : 0 < d) {a b w : Fin p → ℝ} {δ : ℝ}
    (hclose : δ + (p : ℝ) / (2 * (d : ℝ)) < 1)
    (hmid : IsMidpointSumClose a b δ) (hwidth : ∀ k, b k - a k = 1 / (d : ℝ))
    (ha : ∀ k, 0 ≤ a k) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) :
    normaliseWeights w ∈ Multiobjective.stdSimplexSet p :=
  normaliseWeights_mem_stdSimplexSet (fun k ↦ (ha k).trans (Set.mem_Icc.mp (hw k)).1)
    (sum_pos_of_isMidpointSumClose_width_inv hd hclose hmid hwidth hw)

/-- Two-sided bounds on the normalisation factor `1 / ∑ k, w k` under `0 ≤ δ` and
`δ + p / (2 * d) < 1`. -/
theorem inv_sum_mem_Icc_of_isMidpointSumClose_width_inv {p d : ℕ} (hd : 0 < d)
    {a b w : Fin p → ℝ} {δ : ℝ} (hclose : δ + (p : ℝ) / (2 * (d : ℝ)) < 1)
    (hmid : IsMidpointSumClose a b δ) (hwidth : ∀ k, b k - a k = 1 / (d : ℝ))
    (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) :
    1 / (1 + (δ + (p : ℝ) / (2 * (d : ℝ)))) ≤ 1 / ∑ k, w k ∧
      1 / ∑ k, w k ≤ 1 / (1 - (δ + (p : ℝ) / (2 * (d : ℝ)))) := by
  obtain ⟨hlo, hhi⟩ := sum_mem_Icc_of_isMidpointSumClose_width_inv hd hmid hwidth hw
  have hlow_pos : 0 < 1 - (δ + (p : ℝ) / (2 * (d : ℝ))) := sub_pos.mpr hclose
  have hsum_pos : 0 < ∑ k, w k := hlow_pos.trans_le hlo
  exact ⟨one_div_le_one_div_of_le hsum_pos hhi, one_div_le_one_div_of_le hlow_pos hlo⟩

/-- Coordinatewise post-normalisation drift bound: under `δ + p / (2 * d) < 1` and `0 ≤ a k`, every
normalised coordinate `normaliseWeights w i` remains within
`w i * ((δ + p / (2 * d)) / (1 - (δ + p / (2 * d))))` of its original sampled value `w i`. -/
theorem abs_normaliseWeights_sub_le_of_isMidpointSumClose_width_inv {p d : ℕ} (hd : 0 < d)
    {a b w : Fin p → ℝ} {δ : ℝ} (hclose : δ + (p : ℝ) / (2 * (d : ℝ)) < 1)
    (hmid : IsMidpointSumClose a b δ) (hwidth : ∀ k, b k - a k = 1 / (d : ℝ))
    (ha : ∀ k, 0 ≤ a k) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k)) (i : Fin p) :
    |normaliseWeights w i - w i| ≤
      w i * ((δ + (p : ℝ) / (2 * (d : ℝ))) / (1 - (δ + (p : ℝ) / (2 * (d : ℝ))))) := by
  set ε : ℝ := δ + (p : ℝ) / (2 * (d : ℝ))
  obtain ⟨hlo, hhi⟩ := sum_mem_Icc_of_isMidpointSumClose_width_inv hd hmid hwidth hw
  have h1ε : 0 < 1 - ε := sub_pos.mpr hclose
  have hS : 0 < ∑ k, w k := h1ε.trans_le hlo
  have hwi : 0 ≤ w i := (ha i).trans (Set.mem_Icc.mp (hw i)).1
  have habs_S : |1 - ∑ k, w k| ≤ ε := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans habs_S
  have heq : normaliseWeights w i - w i = w i * ((1 - ∑ k, w k) / ∑ k, w k) := by
    rw [normaliseWeights_apply]
    field_simp [hS.ne']
  rw [heq, abs_mul, abs_of_nonneg hwi, abs_div, abs_of_pos hS]
  refine mul_le_mul_of_nonneg_left ?_ hwi
  calc
    |1 - ∑ k, w k| / ∑ k, w k ≤ ε / ∑ k, w k :=
      div_le_div_of_nonneg_right habs_S hS.le
    _ ≤ ε / (1 - ε) := div_le_div_of_nonneg_left hε_nn h1ε hlo

/-! ### Structured adaptive subdivision and redundancy stopping criteria -/

/-- Adaptive Euclidean `ℓ_2`-gap subdivision criterion: an interval whose endpoints yield
nondominated objective vectors `n₁, n₂ ∈ EuclideanSpace ℝ (Fin p)` is subdivided if and only if
`τ < ‖n₁ - n₂‖`. -/
def ShouldSubdivide {p : ℕ} (τ : ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin p)) : Prop :=
  τ < ‖n₁ - n₂‖

/-- Definitional unfolding of `ShouldSubdivide`. -/
theorem shouldSubdivide_def {p : ℕ} (τ : ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin p)) :
    ShouldSubdivide τ n₁ n₂ = (τ < ‖n₁ - n₂‖) := by
  rfl

/-- Logical characterization of `ShouldSubdivide`. -/
@[simp, grind =]
theorem shouldSubdivide_iff {p : ℕ} {τ : ℝ} {n₁ n₂ : EuclideanSpace ℝ (Fin p)} :
    ShouldSubdivide τ n₁ n₂ ↔ τ < ‖n₁ - n₂‖ :=
  Iff.rfl

/-- Symmetry of `ShouldSubdivide` in the two endpoint nondominated points `n₁` and `n₂`. -/
theorem shouldSubdivide_comm {p : ℕ} (τ : ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin p)) :
    ShouldSubdivide τ n₁ n₂ ↔ ShouldSubdivide τ n₂ n₁ := by
  rw [shouldSubdivide_iff, shouldSubdivide_iff, norm_sub_rev]

/-- When `0 ≤ τ` and both interval endpoints map to the same nondominated point `n`, the interval
is not subdivided. -/
theorem not_shouldSubdivide_self {p : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (n : EuclideanSpace ℝ (Fin p)) :
    ¬ ShouldSubdivide τ n n := by
  rw [shouldSubdivide_iff, sub_self, norm_zero]
  exact not_lt_of_ge hτ

/-- Anti-monotonicity of `ShouldSubdivide` in the gap tolerance threshold `τ`. -/
theorem ShouldSubdivide.mono_left {p : ℕ} {τ₁ τ₂ : ℝ} {n₁ n₂ : EuclideanSpace ℝ (Fin p)}
    (hτ : τ₁ ≤ τ₂) (h : ShouldSubdivide τ₂ n₁ n₂) :
    ShouldSubdivide τ₁ n₁ n₂ :=
  hτ.trans_lt h

/-- Translation invariance of `ShouldSubdivide` under shifting objective space by `v`. -/
theorem shouldSubdivide_add_right {p : ℕ} (τ : ℝ) (n₁ n₂ v : EuclideanSpace ℝ (Fin p)) :
    ShouldSubdivide τ (n₁ + v) (n₂ + v) ↔ ShouldSubdivide τ n₁ n₂ := by
  rw [shouldSubdivide_iff, shouldSubdivide_iff, add_sub_add_right_eq_sub]

/-- Redundancy-based adaptive termination criterion: after searching `numSearched > 0` intervals
and discovering `numNondominated` distinct nondominated points, the search terminates when the
discovery ratio `numNondominated / numSearched` falls strictly below `ρ`. -/
def ShouldTerminate (ρ : ℝ) (numNondominated numSearched : ℕ) : Prop :=
  0 < numSearched ∧ (numNondominated : ℝ) / (numSearched : ℝ) < ρ

/-- Definitional unfolding of `ShouldTerminate`. -/
theorem shouldTerminate_def (ρ : ℝ) (numNondominated numSearched : ℕ) :
    ShouldTerminate ρ numNondominated numSearched =
      (0 < numSearched ∧ (numNondominated : ℝ) / (numSearched : ℝ) < ρ) := by
  rfl

/-- Logical characterization of `ShouldTerminate`. -/
@[simp, grind =]
theorem shouldTerminate_iff {ρ : ℝ} {numNondominated numSearched : ℕ} :
    ShouldTerminate ρ numNondominated numSearched ↔
      0 < numSearched ∧ (numNondominated : ℝ) / (numSearched : ℝ) < ρ :=
  Iff.rfl

/-- At redundancy threshold `ρ = 0`, `ShouldTerminate` never triggers because
`numNondominated / numSearched ≥ 0`. -/
theorem not_shouldTerminate_zero_threshold (numNondominated numSearched : ℕ) :
    ¬ ShouldTerminate 0 numNondominated numSearched := by
  rw [shouldTerminate_iff]
  rintro ⟨_, hlt⟩
  exact not_lt_of_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlt

/-- When `ρ ≤ 1` and every searched interval yields a distinct nondominated point
(`numNondominated = numSearched`), `ShouldTerminate` does not trigger. -/
theorem not_shouldTerminate_of_no_redundancy {ρ : ℝ} (hρ : ρ ≤ 1)
    {numNondominated numSearched : ℕ} (heq : numNondominated = numSearched) :
    ¬ ShouldTerminate ρ numNondominated numSearched := by
  rw [shouldTerminate_iff]
  rintro ⟨hpos, hlt⟩
  have hne : (numSearched : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [heq, div_self hne] at hlt
  linarith

/-- At the maximal threshold `ρ = 1` with `0 < numSearched`,
`ShouldTerminate 1 numNondominated numSearched` holds if and only if
`numNondominated < numSearched`. -/
theorem shouldTerminate_one_iff {numNondominated numSearched : ℕ}
    (hpos : 0 < numSearched) :
    ShouldTerminate 1 numNondominated numSearched ↔ numNondominated < numSearched := by
  have hpos_real : (0 : ℝ) < numSearched := Nat.cast_pos.mpr hpos
  rw [shouldTerminate_iff, and_iff_right hpos, div_lt_one hpos_real]
  exact_mod_cast Iff.rfl

/-- Under the counting invariant `numNondominated ≤ numSearched` and `0 < numSearched`,
`ShouldTerminate 1 numNondominated numSearched` holds if and only if
`numNondominated ≠ numSearched` (at least one searched subinterval was redundant). -/
theorem shouldTerminate_one_iff_of_le {numNondominated numSearched : ℕ}
    (hle : numNondominated ≤ numSearched) (hpos : 0 < numSearched) :
    ShouldTerminate 1 numNondominated numSearched ↔ numNondominated ≠ numSearched := by
  rw [shouldTerminate_one_iff hpos]
  exact Nat.lt_iff_le_and_ne.trans (and_iff_right hle)

/-- Monotonicity of `ShouldTerminate` in the redundancy parameter `ρ`. -/
theorem ShouldTerminate.mono_left {ρ₁ ρ₂ : ℝ} {numNondominated numSearched : ℕ}
    (hρ : ρ₁ ≤ ρ₂) (h : ShouldTerminate ρ₁ numNondominated numSearched) :
    ShouldTerminate ρ₂ numNondominated numSearched :=
  ⟨h.1, h.2.trans_le hρ⟩

/-- Subinterval width `(1 : ℝ) / (d : ℝ) ^ r` after `r` rounds of `d`-ary equal subdivision of
`[0, 1]`. -/
noncomputable def adaptiveSubintervalWidth (d r : ℕ) : ℝ :=
  (1 : ℝ) / (d : ℝ) ^ r

/-- Definitional unfolding of `adaptiveSubintervalWidth`. -/
theorem adaptiveSubintervalWidth_def (d r : ℕ) :
    adaptiveSubintervalWidth d r = (1 : ℝ) / (d : ℝ) ^ r := by
  rfl

/-- Evaluation formula for `adaptiveSubintervalWidth`. -/
@[simp, grind =]
theorem adaptiveSubintervalWidth_apply (d r : ℕ) :
    adaptiveSubintervalWidth d r = (1 : ℝ) / (d : ℝ) ^ r := by
  rfl

/-- Initial width `adaptiveSubintervalWidth d 0 = 1` before subdivision, and depth-`1` width
`adaptiveSubintervalWidth d 1 = 1 / d`. -/
theorem adaptiveSubintervalWidth_zero_and_one (d : ℕ) :
    adaptiveSubintervalWidth d 0 = 1 ∧ adaptiveSubintervalWidth d 1 = 1 / (d : ℝ) := by
  simp

/-- Subdividing a level-`r` adaptive subinterval into `d` equal parts divides its width by `d`. -/
theorem adaptiveSubintervalWidth_succ (d r : ℕ) :
    adaptiveSubintervalWidth d (r + 1) = adaptiveSubintervalWidth d r / (d : ℝ) := by
  rw [adaptiveSubintervalWidth_def, adaptiveSubintervalWidth_def, pow_succ, div_div]

/-- For `0 < d`, `adaptiveSubintervalWidth d r` is strictly positive at every refinement level `r`.
-/
theorem adaptiveSubintervalWidth_pos {d : ℕ} (hd : 0 < d) (r : ℕ) :
    0 < adaptiveSubintervalWidth d r :=
  div_pos one_pos (pow_pos (Nat.cast_pos.mpr hd) r)

/-- Exact width of any `k`-th subinterval `[a + k * (b - a) / d, a + (k + 1) * (b - a) / d]`
formed by dividing `[a, b]` into `d` equal parts (`0 < d`), instantiated recursively to
`adaptiveSubintervalWidth d (r + 1)` when `b - a = adaptiveSubintervalWidth d r`. -/
theorem adaptiveSubinterval_width_eq {d : ℕ} (hd : 0 < d) {a b : ℝ} (k r : ℕ)
    (hab : b - a = adaptiveSubintervalWidth d r) :
    (a + ((k + 1 : ℕ) : ℝ) * (b - a) / d) - (a + (k : ℝ) * (b - a) / d) =
      adaptiveSubintervalWidth d (r + 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hab, adaptiveSubintervalWidth_succ]
  push_cast
  field_simp
  ring

/-! ### End-to-end weighted-sum efficiency guarantees across all sampling schemes -/

/-- Uniform increment grid WSM guarantee: for any `w ∈ uniformWeightGrid p d hd` (`0 < d`) and any
minimizer `xStar ∈ X` of `linearWeightedSum w c` over `X`, `xStar` is linear weakly Pareto efficient
and `linearObj c xStar` is weakly nondominated. -/
theorem isLinearWeaklyEfficient_of_mem_uniformWeightGrid {n p d : ℕ} (hd : 0 < d)
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {w : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hw : w ∈ uniformWeightGrid p d hd) (hxStar : xStar ∈ X)
    (hmin : IsMinOn (linearWeightedSum w c) X xStar) :
    IsLinearWeaklyEfficient X c xStar ∧
      IsWeaklyNondominatedPoint X c (linearObj c xStar) := by
  have hw_simp := mem_stdSimplexSet_of_mem_uniformWeightGrid hd hw
  have hweak := isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet hxStar hw_simp hmin
  exact ⟨hweak, hweak.isWeaklyNondominatedPoint⟩

/-- Interior uniform increment grid WSM guarantee: for `k ∈ intSimplexGrid p d` (`0 < d`) with
strictly positive integer coordinates `∀ i, 0 < k i`, the grid weight `i ↦ k i / d` lies in
`posStdSimplexSet p`, so every minimizer `xStar ∈ X` of `linearWeightedSum (fun i ↦ k i / d) c` is
strictly Pareto efficient (`IsLinearEfficient`) with nondominated image (`IsNondominatedPoint`). -/
theorem isLinearEfficient_of_mem_intSimplexGrid_pos {n p d : ℕ} (hd : 0 < d)
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {k : Fin p → ℕ} {xStar : Fin n → ℝ}
    (hk : k ∈ intSimplexGrid p d) (hk_pos : ∀ i, 0 < k i) (hxStar : xStar ∈ X)
    (hmin : IsMinOn (linearWeightedSum (fun i ↦ (k i : ℝ) / d) c) X xStar) :
    (fun i ↦ (k i : ℝ) / d) ∈ posStdSimplexSet p ∧
      IsLinearEfficient X c xStar ∧
      IsNondominatedPoint X c (linearObj c xStar) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_grid : (fun i ↦ (k i : ℝ) / d) ∈ uniformWeightGrid p d hd :=
    (mem_uniformWeightGrid_iff hd).mpr ⟨k, mem_intSimplexGrid_iff.mp hk, rfl⟩
  have hw_pos : (fun i ↦ (k i : ℝ) / d) ∈ posStdSimplexSet p :=
    mem_posStdSimplexSet_iff.mpr
      ⟨mem_stdSimplexSet_of_mem_uniformWeightGrid hd hw_grid,
        fun i ↦ div_pos (Nat.cast_pos.mpr (hk_pos i)) hd_pos⟩
  have heff := isLinearEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw_pos hmin
  exact ⟨hw_pos, heff, heff.isNondominatedPoint⟩

/-- Almost every weight vector drawn from `TauCeti.Probability.dirichletMeasure α` lies in the
interior simplex `posStdSimplexSet p`. -/
theorem ae_mem_posStdSimplexSet_dirichletMeasure {p : ℕ} (α : Fin p → ℝ) :
    ∀ᵐ w ∂TauCeti.Probability.dirichletMeasure α,
      (fun i ↦ w i) ∈ posStdSimplexSet p := by
  filter_upwards [ae_mem_stdSimplexSet_dirichletMeasure α,
    TauCeti.Probability.ae_pos_dirichletMeasure (a := α)] with w hw_simp hw_pos
  exact mem_posStdSimplexSet_iff.mpr ⟨hw_simp, hw_pos⟩

/-- Dirichlet random sampling WSM guarantee: for `0 < p` and positive concentration parameters
`∀ i, 0 < α i`, `TauCeti.Probability.dirichletMeasure α` is a probability measure under which,
almost surely, every feasible minimizer `xStar ∈ X` of `linearWeightedSum (fun i ↦ w i) c` on `X`
is strictly Pareto efficient (`IsLinearEfficient X c xStar`) with nondominated image
`IsNondominatedPoint X c (linearObj c xStar)`. -/
theorem ae_dirichletMeasure_isLinearEfficient {n p : ℕ} (hp : 0 < p)
    {α : Fin p → ℝ} (hα : ∀ i, 0 < α i) (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ) :
    IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) ∧
      ∀ᵐ w ∂TauCeti.Probability.dirichletMeasure α,
        (fun i ↦ w i) ∈ posStdSimplexSet p ∧
          ∀ xStar ∈ X, IsMinOn (linearWeightedSum (fun i ↦ w i) c) X xStar →
            IsLinearEfficient X c xStar ∧ IsNondominatedPoint X c (linearObj c xStar) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine ⟨TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα, ?_⟩
  filter_upwards [ae_mem_posStdSimplexSet_dirichletMeasure α] with w hw_pos
  refine ⟨hw_pos, fun xStar hxStar hmin ↦ ?_⟩
  have heff := isLinearEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw_pos hmin
  exact ⟨heff, heff.isNondominatedPoint⟩

/-- Bi-objective even-depth SLHS WSM weak-efficiency guarantee: for even `d > 0`, `k < d / 2`,
`a ∈ uniformSubinterval d k`, and `b ∈ uniformSubinterval d (d - 1 - k)`, every feasible minimizer
`xStar ∈ X` of `linearWeightedSum (normalisePair a b) c` is linear weakly Pareto efficient with
weakly nondominated objective vector. -/
theorem isLinearWeaklyEfficient_slhs_even_pair {n d k : ℕ} (heven : Even d) (hd : 0 < d)
    (hk : k < d / 2) {a b : ℝ} (ha : a ∈ uniformSubinterval d k)
    (hb : b ∈ uniformSubinterval d (d - 1 - k)) {X : Set (Fin n → ℝ)}
    {c : Fin 2 → Fin n → ℝ} {xStar : Fin n → ℝ} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (linearWeightedSum (normalisePair a b) c) X xStar) :
    IsLinearWeaklyEfficient X c xStar ∧
      IsWeaklyNondominatedPoint X c (linearObj c xStar) := by
  have hw := (slhs_even_pair_mem_uniformSubinterval heven hd hk ha hb).2.2.2.2
  have hweak := isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet hxStar hw hmin
  exact ⟨hweak, hweak.isWeaklyNondominatedPoint⟩

/-- Bi-objective even-depth interior SLHS WSM strict-efficiency guarantee: whenever `1 ≤ k` and
`k < d / 2` (`Even d`, `0 < d`), every pair `a ∈ uniformSubinterval d k`,
`b ∈ uniformSubinterval d (d - 1 - k)` satisfies `a > 0` and `b > 0` deterministically, so every
feasible minimizer `xStar ∈ X` of `linearWeightedSum (normalisePair a b) c` is strictly Pareto
efficient (`IsLinearEfficient`) with nondominated image (`IsNondominatedPoint`). -/
theorem isLinearEfficient_slhs_even_interior_pair {n d k : ℕ} (heven : Even d) (hd : 0 < d)
    (hk_pos : 1 ≤ k) (hk : k < d / 2) {a b : ℝ} (ha : a ∈ uniformSubinterval d k)
    (hb : b ∈ uniformSubinterval d (d - 1 - k)) {X : Set (Fin n → ℝ)}
    {c : Fin 2 → Fin n → ℝ} {xStar : Fin n → ℝ} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (linearWeightedSum (normalisePair a b) c) X xStar) :
    normalisePair a b ∈ posStdSimplexSet 2 ∧
      IsLinearEfficient X c xStar ∧
      IsNondominatedPoint X c (linearObj c xStar) := by
  obtain ⟨m, rfl⟩ := heven
  have hd_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have ha_pos : 0 < a :=
    (div_pos (Nat.cast_pos.mpr hk_pos) hd_pos).trans_le (mem_uniformSubinterval_iff.mp ha).1
  have hb_idx_pos : 0 < m + m - 1 - k := by omega
  have hb_pos : 0 < b :=
    (div_pos (Nat.cast_pos.mpr hb_idx_pos) hd_pos).trans_le (mem_uniformSubinterval_iff.mp hb).1
  have hw_pos := normalisePair_mem_posStdSimplexSet ha_pos hb_pos
  have heff := isLinearEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw_pos hmin
  exact ⟨hw_pos, heff, heff.isNondominatedPoint⟩

/-- Bi-objective odd-depth middle-interval SLHS WSM strict-efficiency guarantee: for odd `d ≥ 3`
and any `a, b ∈ uniformSubinterval d (d / 2)`, every feasible minimizer `xStar ∈ X` of
`linearWeightedSum (normalisePair a b) c` is strictly Pareto efficient with nondominated image. -/
theorem isLinearEfficient_slhs_odd_middle {n d : ℕ} (hodd : Odd d) (hd : 3 ≤ d)
    {a b : ℝ} (ha : a ∈ uniformSubinterval d (d / 2))
    (hb : b ∈ uniformSubinterval d (d / 2)) {X : Set (Fin n → ℝ)}
    {c : Fin 2 → Fin n → ℝ} {xStar : Fin n → ℝ} (hxStar : xStar ∈ X)
    (hmin : IsMinOn (linearWeightedSum (normalisePair a b) c) X xStar) :
    IsLinearEfficient X c xStar ∧
      IsNondominatedPoint X c (linearObj c xStar) := by
  have hw_pos := (slhs_odd_middle_mem_uniformSubinterval hodd hd ha hb).2.2.2
  have heff := isLinearEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw_pos hmin
  exact ⟨heff, heff.isNondominatedPoint⟩

/-- Multi-objective SLHS WSM weak-efficiency guarantee: under `0 < d`, `δ + p / (2 * d) < 1`,
`IsMidpointSumClose a b δ`, equal width `b k - a k = 1 / d`, and `0 ≤ a k`, every feasible
minimizer `xStar ∈ X` of `linearWeightedSum (normaliseWeights w) c` for `w k ∈ [a_k, b_k]` is
linear weakly Pareto efficient with weakly nondominated objective vector. -/
theorem isLinearWeaklyEfficient_slhs_multi {n p d : ℕ} (hd : 0 < d)
    {a b w : Fin p → ℝ} {δ : ℝ} (hclose : δ + (p : ℝ) / (2 * (d : ℝ)) < 1)
    (hmid : IsMidpointSumClose a b δ) (hwidth : ∀ k, b k - a k = 1 / (d : ℝ))
    (ha : ∀ k, 0 ≤ a k) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k))
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (linearWeightedSum (normaliseWeights w) c) X xStar) :
    IsLinearWeaklyEfficient X c xStar ∧
      IsWeaklyNondominatedPoint X c (linearObj c xStar) := by
  have hw_simp :=
    normaliseWeights_mem_stdSimplexSet_of_isMidpointSumClose_width_inv hd hclose hmid hwidth ha hw
  have hweak := isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet hxStar hw_simp hmin
  exact ⟨hweak, hweak.isWeaklyNondominatedPoint⟩

/-- Multi-objective interior SLHS WSM strict-efficiency guarantee: for `0 < p` and strictly positive
left endpoints `∀ k, 0 < a k`, every sample tuple `w` with `w k ∈ [a_k, b_k]` normalises into
`posStdSimplexSet p`, so every feasible minimizer `xStar ∈ X` of
`linearWeightedSum (normaliseWeights w) c` is strictly Pareto efficient with nondominated image. -/
theorem isLinearEfficient_slhs_multi_pos {n p : ℕ} (hp : 0 < p)
    {a b w : Fin p → ℝ} (ha : ∀ k, 0 < a k) (hw : ∀ k, w k ∈ Set.Icc (a k) (b k))
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (linearWeightedSum (normaliseWeights w) c) X xStar) :
    normaliseWeights w ∈ posStdSimplexSet p ∧
      IsLinearEfficient X c xStar ∧
      IsNondominatedPoint X c (linearObj c xStar) := by
  have hw_pos := normaliseWeights_mem_posStdSimplexSet hp
    (fun k ↦ (ha k).trans_le (Set.mem_Icc.mp (hw k)).1)
  have heff := isLinearEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw_pos hmin
  exact ⟨hw_pos, heff, heff.isNondominatedPoint⟩

end Papers.arxiv_2410_03931
